// SPDX-License-Identifier: Apache-2.0
//! Tours of a metric: the double tree (within twice the optimum), Christofides' algorithm (within
//! 3/2 of it), and 2-opt (a local optimum, never longer than the tour it starts from).
//!
//! An instance is a table of integer distances between the points `0, …, n - 1`, symmetric, zero
//! on the diagonal and non-negative; the methods' ratios need the triangle inequality too, which
//! [`DistanceTable::is_metric`] checks and the methods assume. A tour starts and ends at the depot,
//! point 0, and visits every other point once.
//!
//! Both tree methods start from the Paths chapter's minimum spanning tree, by
//! [`kruskal`](fn@crate::paths::kruskal) on the complete graph whose links `(i, j)`, `i < j`, are
//! numbered in label order; its edges are numbered in the order Kruskal adds them. Each then walks
//! a multigraph on the points, every point of it of even degree, and shortcuts the walk to a tour.
//!
//! [`euler_tour`] walks each edge of such a multigraph once from the depot, by Hierholzer's
//! method: walk along unused edges until stuck, taking the lowest-numbered unused edge at the
//! current point; then back up to the last point on the walk that still has an unused edge, walk
//! again from there, and splice the new closed walk in at that point. [`shortcut`] keeps each
//! point's first visit and closes the tour at the depot, which by the triangle inequality
//! lengthens nothing.
//!
//! The multigraph walked:
//!
//! - **double tree**: every tree edge twice, the second copies numbered after all first copies;
//! - **Christofides**: the tree edges and a minimum-weight perfect matching on the tree's
//!   odd-degree vertices, the matching edges numbered after the tree edges by their smaller
//!   endpoint. The matching is Edmonds' weighted matching algorithm, from
//!   [`matching`](mod@crate::approx::matching).
//!
//! The double tree's tour costs at most twice the tree, and the tree at most an optimal tour,
//! since an optimal tour without its last edge is a spanning tree (Williamson and Shmoys, *The
//! Design of Approximation Algorithms*, §2.4; Vazirani, *Approximation Algorithms*, §3.2; the
//! walk's conventions as Jungnickel, *Graphs, Networks and Algorithms*, p. 42). Christofides' tour
//! costs at most the tree plus the matching, and the matching at most half an optimal tour, since
//! that tour shortcut to the odd-degree vertices splits into two perfect matchings (Williamson and
//! Shmoys, Theorem 2.13, p. 46).
//!
//! [`two_opt`] repeats the best improving 2-opt step (remove two tour edges, reconnect the two
//! paths the other way) until none improves, ties to the lowest pair of positions `(i, j)` (Moore
//! and Mertens, *The Nature of Computation*, p. 415).
//!
//! **Against the Python, and how fast.** The Python runs Hierholzer's algorithm as it is stated,
//! splicing each new walk into a list; this module runs it with one stack of points and a pointer
//! per point to its next unused edge, which gives the same walk (backing up pops the stack to that
//! point, and the points popped are the walk's end, in order) in time proportional to the edges.
//! The bench is `cargo bench -p algodesign --bench approx -- tour`.
//!
//! Lean counterpart: `AlgoDesign.Approx.Tour` (`Tour/Basic.lean`, `Tour/Euler.lean`,
//! `Tour/DoubleTree.lean`, `Tour/Christofides.lean`, `Tour/TwoOpt.lean`).

use super::matching::min_weight_matching;
use super::ApproxError;
use crate::graphs::Graph;
use crate::paths::{kruskal, LinkNetwork};

/// A table of integer distances between the points `0, …, n - 1`: symmetric, zero on the
/// diagonal, non-negative.
///
/// Lean: `Tour.DistanceTable`.
///
/// # Examples
///
/// ```
/// use algodesign::approx::tour::DistanceTable;
///
/// let d = DistanceTable::new(&[vec![0, 3, 4], vec![3, 0, 5], vec![4, 5, 0]]).unwrap();
/// assert_eq!((d.n(), d.get(1, 2)), (3, 5));
/// assert!(d.is_metric());
/// ```
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DistanceTable {
    /// The number of points.
    n: usize,
    /// Row after row.
    d: Vec<i64>,
}

impl DistanceTable {
    /// The table with the given rows.
    ///
    /// Cost: one pass over the table.
    ///
    /// # Errors
    ///
    /// [`ApproxError::DistanceTable`] at the first row whose length is not the number of rows
    /// (at its column `min(length, n)`), and otherwise at the first entry, row by row, where the
    /// table is not symmetric, not zero on the diagonal, or negative; [`ApproxError::NoPoints`]
    /// for no rows.
    pub fn new(rows: &[Vec<i64>]) -> Result<DistanceTable, ApproxError> {
        let n = rows.len();
        if n == 0 {
            return Err(ApproxError::NoPoints);
        }
        if let Some((i, row)) = rows.iter().enumerate().find(|(_, row)| row.len() != n) {
            return Err(ApproxError::DistanceTable {
                row: i,
                col: row.len().min(n),
            });
        }
        for (i, row) in rows.iter().enumerate() {
            for (j, &x) in row.iter().enumerate() {
                if x < 0 || x != rows[j][i] || (i == j && x != 0) {
                    return Err(ApproxError::DistanceTable { row: i, col: j });
                }
            }
        }
        Ok(DistanceTable {
            n,
            d: rows.concat(),
        })
    }

    /// The number of points.
    #[must_use]
    pub fn n(&self) -> usize {
        self.n
    }

    /// The distance between `i` and `j`.
    ///
    /// # Panics
    ///
    /// If `i` or `j` is not a point.
    #[must_use]
    pub fn get(&self, i: usize, j: usize) -> i64 {
        assert!(i < self.n && j < self.n, "a point outside the table");
        self.d[i * self.n + j]
    }

    /// Whether every distance is at most the distance through any third point (the triangle
    /// inequality), which the methods' ratios need. `O(n³)`: for tests and checks, not for the
    /// methods.
    ///
    /// Lean: `Tour.DistanceTable.Metric`.
    #[must_use]
    pub fn is_metric(&self) -> bool {
        (0..self.n).all(|i| {
            (0..self.n).all(|j| {
                (0..self.n).all(|k| {
                    i128::from(self.get(i, j))
                        <= i128::from(self.get(i, k)) + i128::from(self.get(k, j))
                })
            })
        })
    }

    /// The cost of a walk or tour: the distances between consecutive points.
    ///
    /// Lean: `Tour.walkCost`.
    ///
    /// # Panics
    ///
    /// If two consecutive points of `walk` are not both points of the table. A walk of one point
    /// has no consecutive pair, so it costs 0 and is not checked.
    #[must_use]
    pub fn cost(&self, walk: &[usize]) -> i128 {
        walk.windows(2)
            .map(|w| i128::from(self.get(w[0], w[1])))
            .sum()
    }
}

/// A tour found by a tree method, with what it was made from: the tree, the matching (empty for
/// the double tree), the numbered edges walked, the walk and the tour.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Tour {
    /// The minimum spanning tree's edges, `(i, j)` with `i < j`, in the order Kruskal adds them.
    pub tree: Vec<(usize, usize)>,
    /// The matching's edges, by their smaller endpoint (Christofides only).
    pub matching: Vec<(usize, usize)>,
    /// The multigraph walked: edge `k + 1` is `edges[k]`.
    pub edges: Vec<(usize, usize)>,
    /// The walk's points, from the depot back to it.
    pub walk: Vec<usize>,
    /// The number of each edge walked, in order.
    pub walk_edges: Vec<usize>,
    /// The tour: each point's first visit on the walk, then the depot again.
    pub tour: Vec<usize>,
    /// The tour's cost.
    pub cost: i128,
}

/// The minimum spanning tree of the complete graph on the table's points, by the Paths
/// chapter's Kruskal: links `(i, j)`, `i < j`, numbered in label order; the tree edges in the
/// order Kruskal adds them.
///
/// Lean: `Tour.tree`, `Paths.Kruskal.kruskal`.
///
/// # Panics
///
/// If the table has more than `u32::MAX` points, or more links than a graph can hold.
#[must_use]
pub fn spanning_tree(d: &DistanceTable) -> Vec<(usize, usize)> {
    let n = d.n;
    let point = |x: usize| u32::try_from(x).expect("a point that fits u32");
    let mut links = Vec::with_capacity(n * n.saturating_sub(1) / 2);
    let mut cost = Vec::with_capacity(links.capacity());
    for i in 0..n {
        for j in i + 1..n {
            links.push((point(i), point(j)));
            cost.push(d.get(i, j));
        }
    }
    let net = LinkNetwork::new(Graph::new(n, &links).expect("a complete graph"), cost)
        .expect("one cost per link");
    kruskal(&net)
        .into_iter()
        .map(|id| {
            let (a, b) = links[id as usize];
            (a as usize, b as usize)
        })
        .collect()
}

/// A walk of a multigraph: its points and the numbers of its edges.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Walk {
    /// The points, from the start.
    pub points: Vec<usize>,
    /// The number of each edge walked, edge `k + 1` being `edges[k]`.
    pub edges: Vec<usize>,
}

/// Hierholzer's algorithm from `start` on the multigraph whose edge `k + 1` is `edges[k]`: walk
/// along unused edges until stuck, taking the lowest-numbered unused edge at the current point;
/// back up to the last point on the walk with an unused edge, walk again from there, and splice
/// the new walk in.
///
/// The multigraph must have every point of even degree and no edge from a point to itself
/// (`Tour.EvenDegrees` and `Tour.NoLoops`). Then the walk uses each edge at most once, ends at
/// `start`, and visits every point the edges join to `start`; on a connected multigraph it walks
/// every edge once. Otherwise the points need not form a walk.
///
/// Cost: `O(n + m)` for `m` edges.
///
/// Lean: `Tour.hierholzer`, `Tour.hierholzer_trail`, `Tour.hierholzer_closed`,
/// `Tour.hierholzer_covers`.
///
/// # Panics
///
/// If an edge names a point at or above `n`, or `start >= n`; in a debug build, also if a point
/// has odd degree or an edge is a loop.
///
/// # Examples
///
/// ```
/// use algodesign::approx::tour::euler_tour;
///
/// // A triangle 0-1-2 and a second triangle 0-3-4, from 0: the lowest edge first.
/// let w = euler_tour(5, &[(0, 1), (1, 2), (0, 2), (0, 3), (3, 4), (0, 4)], 0);
/// assert_eq!(w.points, vec![0, 1, 2, 0, 3, 4, 0]);
/// assert_eq!(w.edges, vec![1, 2, 3, 4, 5, 6]);
/// ```
#[must_use]
pub fn euler_tour(n: usize, edges: &[(usize, usize)], start: usize) -> Walk {
    assert!(start < n, "the start is not a point");
    let mut at: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (k, &(a, b)) in edges.iter().enumerate() {
        at[a].push(k);
        if b != a {
            at[b].push(k);
        }
    }
    debug_assert!(
        edges.iter().all(|&(a, b)| a != b) && at.iter().all(|e| e.len() % 2 == 0),
        "a point of odd degree, or a loop"
    );
    let mut next = vec![0usize; n];
    let mut used = vec![false; edges.len()];
    let mut stack = vec![(start, 0usize)];
    let mut points = Vec::with_capacity(edges.len() + 1);
    let mut walked = Vec::with_capacity(edges.len());
    while let Some(&(v, _)) = stack.last() {
        while next[v] < at[v].len() && used[at[v][next[v]]] {
            next[v] += 1;
        }
        if let Some(&k) = at[v].get(next[v]) {
            used[k] = true;
            let (a, b) = edges[k];
            stack.push((if a == v { b } else { a }, k + 1));
        } else {
            let (v, k) = stack.pop().expect("a point on the stack");
            points.push(v);
            if k > 0 {
                walked.push(k);
            }
        }
    }
    points.reverse();
    walked.reverse();
    Walk {
        points,
        edges: walked,
    }
}

/// Each point's first visit on `walk`, then the walk's first point again: the shortcut, which by
/// the triangle inequality is no longer than the walk when the walk is closed.
///
/// Lean: `Tour.shortcut`, `Tour.shortcut_cost_le`.
///
/// # Examples
///
/// ```
/// use algodesign::approx::tour::shortcut;
///
/// assert_eq!(shortcut(&[0, 1, 2, 1, 3, 1, 0]), vec![0, 1, 2, 3, 0]);
/// ```
#[must_use]
pub fn shortcut(walk: &[usize]) -> Vec<usize> {
    let mut seen = vec![false; walk.iter().max().map_or(0, |&m| m + 1)];
    let mut tour = Vec::new();
    for &v in walk {
        if !seen[v] {
            seen[v] = true;
            tour.push(v);
        }
    }
    if let Some(&first) = walk.first() {
        tour.push(first);
    }
    tour
}

/// The tour from a multigraph on the table's points: Hierholzer's walk from the depot, then the
/// shortcut.
fn tour_of(
    d: &DistanceTable,
    tree: Vec<(usize, usize)>,
    matching: Vec<(usize, usize)>,
    edges: Vec<(usize, usize)>,
) -> Tour {
    let walk = euler_tour(d.n, &edges, 0);
    let tour = shortcut(&walk.points);
    let cost = d.cost(&tour);
    Tour {
        tree,
        matching,
        edges,
        walk: walk.points,
        walk_edges: walk.edges,
        tour,
        cost,
    }
}

/// **The double tree**: the minimum spanning tree with every edge twice (the second copies after
/// all first copies), Hierholzer's walk from the depot, and its shortcut. On a metric it costs at
/// most twice an optimal tour.
///
/// Cost: `O(n² log n)` for the tree; the walk and the shortcut `O(n)`.
///
/// Lean: `Tour.doubleTree`, `Tour.doubleTree_le_twice`.
///
/// # Examples
///
/// ```
/// use algodesign::approx::tour::{double_tree, DistanceTable};
///
/// let d = DistanceTable::new(&[vec![0, 3, 4], vec![3, 0, 5], vec![4, 5, 0]]).unwrap();
/// let t = double_tree(&d);
/// assert_eq!(t.tree, vec![(0, 1), (0, 2)]);
/// assert_eq!(t.walk, vec![0, 1, 0, 2, 0]);
/// assert_eq!((t.tour, t.cost), (vec![0, 1, 2, 0], 12));
/// ```
#[must_use]
pub fn double_tree(d: &DistanceTable) -> Tour {
    let tree = spanning_tree(d);
    let edges = [tree.as_slice(), tree.as_slice()].concat();
    tour_of(d, tree, Vec::new(), edges)
}

/// **Christofides' algorithm**: the minimum spanning tree, a minimum-weight perfect matching on its
/// odd-degree vertices (numbered after the tree edges, by their smaller point), Hierholzer's walk
/// from the depot, and its shortcut. On a metric it costs at most 3/2 of an optimal tour.
///
/// Cost: `O(n² log n)` for the tree, `O(k³)` for the matching on `k` odd-degree vertices.
///
/// Lean: `Tour.christofidesWith` on this matching, `Tour.christofides` on the reference one,
/// `Tour.ChristofidesMatchingBound` and `Tour.ChristofidesWithinThreeHalves` (argued, not proved).
///
/// # Examples
///
/// ```
/// use algodesign::approx::tour::{christofides, DistanceTable};
///
/// let d = DistanceTable::new(&[vec![0, 3, 4], vec![3, 0, 5], vec![4, 5, 0]]).unwrap();
/// let t = christofides(&d);
/// assert_eq!(t.matching, vec![(1, 2)]);
/// assert_eq!((t.tour, t.cost), (vec![0, 1, 2, 0], 12));
/// ```
#[must_use]
pub fn christofides(d: &DistanceTable) -> Tour {
    let tree = spanning_tree(d);
    let mut degree = vec![0usize; d.n];
    for &(a, b) in &tree {
        degree[a] += 1;
        degree[b] += 1;
    }
    let odd: Vec<usize> = (0..d.n).filter(|&v| degree[v] % 2 == 1).collect();
    let (_, matching) = min_weight_matching(d, &odd);
    let edges = [tree.as_slice(), matching.as_slice()].concat();
    tour_of(d, tree, matching, edges)
}

/// 2-opt's answer: the tour, each move made, and the tour's cost.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TwoOpt {
    /// The tour at the end, from the start's first point back to it.
    pub tour: Vec<usize>,
    /// Each move made: the positions `(i, j)` and the gain.
    pub moves: Vec<(usize, usize, i128)>,
    /// The tour's cost.
    pub cost: i128,
}

/// **2-opt**: from the closed tour `tour`, repeat the best improving 2-opt step until none
/// improves. A 2-opt step at positions `i < j` (not `0` and the last together) removes the edges
/// after positions `i` and `j` and reverses the points between; its gain is the cost it saves. The
/// best is the largest gain, a tie going to the lowest `(i, j)`. The result is a local optimum: no
/// 2-opt step improves it. It never costs more than `tour`, so it keeps the factor of the tour it
/// starts from: 2 from the double tree, 3/2 from Christofides'.
///
/// Cost: `O(n²)` per move; the number of moves is bounded by the start's cost, since each saves
/// at least 1.
///
/// Lean: `Tour.twoOpt`, `Tour.twoOpt_le`, `Tour.doubleTree_twoOpt_le_twice`,
/// `Tour.christofides_twoOpt_le_threeHalves` (given the 3/2), `Tour.TwoOptLocal` (tested, not
/// proved).
///
/// # Errors
///
/// [`ApproxError::NotATour`] if `tour` does not start and end at the same point and visit every
/// point of the table once in between.
///
/// # Examples
///
/// ```
/// use algodesign::approx::tour::{two_opt, DistanceTable};
///
/// // Four corners of a 1 by 2 rectangle; the crossing tour 0 2 1 3 0 uncrosses in one move.
/// let d = DistanceTable::new(&[
///     vec![0, 1, 3, 2],
///     vec![1, 0, 2, 3],
///     vec![3, 2, 0, 1],
///     vec![2, 3, 1, 0],
/// ])
/// .unwrap();
/// let t = two_opt(&d, &[0, 2, 1, 3, 0]).unwrap();
/// assert_eq!((t.tour, t.moves, t.cost), (vec![0, 1, 2, 3, 0], vec![(0, 2, 4)], 6));
/// ```
pub fn two_opt(d: &DistanceTable, tour: &[usize]) -> Result<TwoOpt, ApproxError> {
    let n = d.n;
    let mut seen = vec![false; n];
    let is_tour = tour.len() == n + 1
        && tour.first() == tour.last()
        && tour[..n]
            .iter()
            .all(|&v| v < n && !std::mem::replace(&mut seen[v], true));
    if !is_tour {
        return Err(ApproxError::NotATour);
    }
    let mut t = tour[..n].to_vec();
    let mut moves = Vec::new();
    loop {
        let mut best: Option<(usize, usize, i128)> = None;
        for i in 0..n.saturating_sub(1) {
            for j in i + 2..n {
                if i == 0 && j == n - 1 {
                    continue;
                }
                let (a, b, c, e) = (t[i], t[i + 1], t[j], t[(j + 1) % n]);
                let gain = i128::from(d.get(a, b)) + i128::from(d.get(c, e))
                    - i128::from(d.get(a, c))
                    - i128::from(d.get(b, e));
                if gain > 0 && best.is_none_or(|(_, _, g)| gain > g) {
                    best = Some((i, j, gain));
                }
            }
        }
        let Some((i, j, gain)) = best else { break };
        t[i + 1..=j].reverse();
        moves.push((i, j, gain));
    }
    t.push(t[0]);
    let cost = d.cost(&t);
    Ok(TwoOpt {
        tour: t,
        moves,
        cost,
    })
}

#[cfg(test)]
#[path = "unit_tests/tour.rs"]
mod tests;

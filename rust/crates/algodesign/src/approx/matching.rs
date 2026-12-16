// SPDX-License-Identifier: Apache-2.0
//! A minimum-weight perfect matching on some points of a distance table, by Edmonds' weighted
//! matching algorithm: the matching that
//! [Christofides' algorithm](crate::approx::tour::christofides) adds on the tree's odd-degree
//! vertices.
//!
//! The matching is Edmonds' weighted matching algorithm as Korte and Vygen, *Combinatorial
//! Optimization* (6th ed.), §11.3, p. 288, state it. It is primal-dual. It keeps a dual value on
//! every point and on every blossom (an odd set of points held together by a cycle of tight
//! edges, treated as one point), no edge costs less than the duals of the sets it leaves, and the
//! matching uses tight edges only. Every unmatched point is the root of an alternating tree. Each
//! step changes the duals by the most they allow, up on the outer sets and down on the inner
//! ones, and then makes one move: a tree grows by a tight edge, a tight edge inside one tree
//! closes a cycle into a blossom, a tight edge between two trees enlarges the matching, or an
//! inner blossom whose dual has fallen to 0 is unpacked into its parts. Once every point is
//! matched, the duals prove that no perfect matching costs less. With the least slack from the
//! outer points kept per point and per blossom, a step costs `O(k)` and the whole run `O(k³)`
//! (Theorem 11.11, p. 295). The costs are taken four times, so every dual stays an integer. The
//! tie rule: when several moves are possible at once, an unpack goes first, then a grow, then an
//! edge between outer points; among unpacks the blossom with the lowest base, among grows the
//! lowest point outside the trees and then the lowest outer point, among edges between outer
//! points the lowest pair.
//!
//! **Against the Python, and how fast.** The matching makes the Python's moves with the Python's
//! choices, so the two return the same pairs. It keeps its duals in `i64` when the table's entries
//! bound every value it can reach below `i64::MAX`, and in `i128` otherwise; it lists and flips
//! blossoms with an explicit stack, since they nest up to `k / 2` deep; and it keeps the least
//! slack from each outer blossom to every point in one flat `k` by `k` array, a row per outer
//! blossom, whose rows a new blossom merges entry by entry. After an augmentation the Python
//! recomputes every least slack from scratch, `O(k²)` each time, as Korte and Vygen's step 2
//! does; this module repairs, from the rows, only the least slacks that named a point of the two
//! trees that left the forest. The bench is `cargo bench -p algodesign --bench approx --
//! tour/matching`.
//!
//! Lean counterpart: `AlgoDesign.Approx.Tour.IsMinMatching` and `Tour.minMatching`, in
//! `Tour/Christofides.lean`.

use super::tour::DistanceTable;

/// A minimum-weight perfect matching on the points `odd` (sorted, an even number of them), by
/// Edmonds' weighted matching algorithm: its total and its pairs, each `(a, b)` with `a < b`, by
/// their smaller point. Ties go to the lowest number wherever there is a choice.
///
/// Cost: `O(k³)` time and `O(k²)` space for `k` points.
///
/// Lean: `Tour.IsMinMatching` (tested, not proved, for this algorithm); the reference matching
/// `Tour.minMatching` meets it (`Tour.minMatching_isMinMatching`).
///
/// # Panics
///
/// If `odd` has an odd number of points, or a point outside the table.
///
/// # Examples
///
/// ```
/// use algodesign::approx::matching::min_weight_matching;
/// use algodesign::approx::tour::DistanceTable;
///
/// let d = DistanceTable::new(&[
///     vec![0, 1, 3, 2],
///     vec![1, 0, 2, 3],
///     vec![3, 2, 0, 1],
///     vec![2, 3, 1, 0],
/// ])
/// .unwrap();
/// assert_eq!(min_weight_matching(&d, &[0, 1, 2, 3]), (2, vec![(0, 1), (2, 3)]));
/// ```
#[must_use]
pub fn min_weight_matching(d: &DistanceTable, odd: &[usize]) -> (i128, Vec<(usize, usize)>) {
    assert!(
        odd.len() % 2 == 0,
        "a perfect matching needs an even number of points"
    );
    let k = odd.len();
    let distance = |u: usize, w: usize| d.get(odd[u], odd[w]);
    let largest = odd
        .iter()
        .flat_map(|&a| odd.iter().map(move |&b| d.get(a, b)))
        .max()
        .unwrap_or(0);
    let mate = if fits_i64(k, largest) {
        Blossoms::<i64>::new(k, distance).run()
    } else {
        Blossoms::<i128>::new(k, distance).run()
    };
    let mut pairs: Vec<(usize, usize)> = (0..k)
        .filter(|&v| v < mate[v])
        .map(|v| (odd[v].min(odd[mate[v]]), odd[v].max(odd[mate[v]])))
        .collect();
    pairs.sort_unstable();
    let total = pairs.iter().map(|&(a, b)| i128::from(d.get(a, b))).sum();
    (total, pairs)
}

/// Whether every value of a run on `k` points whose largest distance is `largest` fits `i64`.
/// The duals' changes add up to at most the optimum, `k / 2` times the largest cost, and every
/// value the run keeps is a sum of fewer than `(k + 5)²` costs at most, each four times a
/// distance; a further factor 4 is margin.
fn fits_i64(k: usize, largest: i64) -> bool {
    let k = k as u128 + 5;
    k * k * 16 * u128::from(largest.unsigned_abs()) <= i64::MAX as u128
}

/// The integers a run keeps its duals in.
trait Dual:
    Copy
    + Ord
    + std::fmt::Debug
    + std::ops::Add<Output = Self>
    + std::ops::Sub<Output = Self>
    + std::ops::AddAssign
    + std::ops::SubAssign
    + From<i64>
{
    /// Above every value a run reaches: no key yet.
    const NONE: Self;
    /// Half of an even value.
    fn half(self) -> Self;
}

impl Dual for i64 {
    const NONE: i64 = i64::MAX;
    fn half(self) -> i64 {
        debug_assert!(self % 2 == 0, "an odd value halved");
        self / 2
    }
}

impl Dual for i128 {
    const NONE: i128 = i128::MAX;
    fn half(self) -> i128 {
        debug_assert!(self % 2 == 0, "an odd value halved");
        self / 2
    }
}

const NO: usize = usize::MAX;
const FREE: u8 = 0;
const OUTER: u8 = 1;
const INNER: u8 = 2;

/// Edmonds' weighted matching algorithm on the complete graph on `k` vertices, as Korte and
/// Vygen §11.3 state it, with the same steps and the same choices as the Python's `_Blossoms`.
///
/// Vertices are `0, …, k - 1`; a blossom of more than one vertex is a number from `k` to
/// `2k - 1` and holds its sub-blossoms as a cycle, the one with the base first: `links[b][i]`
/// is the edge from `children[b][i]` to the next. The costs are four times the distances, so
/// that every dual and every `ε` is an integer. `zeta[v]` is the dual of `v` plus the duals of
/// the blossoms holding it; `delta` is the sum of all `ε` so far. `best2[v]` (a vertex that is
/// not outer), a row per outer top blossom (to every vertex outside it) and `best3[b]` (the
/// least pair from the outer top blossom `b`) keep the least slacks from the outer vertices,
/// each as `cost - (zeta - delta)` of its outer end, which stays fixed while that end is outer.
/// After an augmentation, where the Python recomputes them all as Korte and Vygen's step 2
/// does, this repairs from the rows only those that named a vertex of the two trees that left.
struct Blossoms<T> {
    k: usize,
    cost: Vec<T>,
    parent: Vec<usize>,
    children: Vec<Vec<usize>>,
    links: Vec<Vec<(usize, usize)>>,
    base: Vec<usize>,
    z: Vec<T>,
    zeta: Vec<T>,
    delta: T,
    top: Vec<usize>,
    /// The label of each top blossom.
    label: Vec<u8>,
    /// The label of each vertex's top blossom.
    vlabel: Vec<u8>,
    root: Vec<usize>,
    attach: Vec<(usize, usize)>,
    mate: Vec<usize>,
    unused: Vec<usize>,
    unmatched: usize,
    best2: Vec<(T, u32)>,
    /// `k` rows of `k` keys; `row_of[b]` is the row of the outer top blossom `b`.
    row_key: Vec<T>,
    row_from: Vec<u32>,
    row_of: Vec<usize>,
    unused_rows: Vec<usize>,
    best3: Vec<(T, u32, u32)>,
    /// The flips still to make, kept between calls.
    work: Vec<(usize, usize)>,
    /// Inner blossoms unpacked.
    #[cfg(test)]
    unpacks: usize,
    /// Whether each augmentation's repair is checked against a recomputation from scratch.
    #[cfg(test)]
    check_repair: bool,
}

impl<T: Dual> Blossoms<T> {
    /// Every vertex outer, alone in its tree, its dual half its cheapest edge.
    fn new(k: usize, distance: impl Fn(usize, usize) -> i64) -> Blossoms<T> {
        assert!(u32::try_from(k).is_ok(), "more points than u32 numbers");
        let mut cost = Vec::with_capacity(k * k);
        for u in 0..k {
            for w in 0..k {
                let c = T::from(distance(u, w));
                cost.push(c + c + c + c);
            }
        }
        let mut z: Vec<T> = (0..k)
            .map(|v| {
                (0..k)
                    .filter(|&u| u != v)
                    .map(|u| cost[v * k + u])
                    .min()
                    .map_or(T::from(0), Dual::half)
            })
            .collect();
        let zeta = z.clone();
        z.resize(2 * k, T::from(0));
        let mut label = vec![OUTER; k];
        label.resize(2 * k, FREE);
        let mut root: Vec<usize> = (0..k).collect();
        root.resize(2 * k, NO);
        let mut base: Vec<usize> = (0..k).collect();
        base.resize(2 * k, NO);
        Blossoms {
            k,
            cost,
            parent: vec![NO; 2 * k],
            children: vec![Vec::new(); 2 * k],
            links: vec![Vec::new(); 2 * k],
            base,
            z,
            zeta,
            delta: T::from(0),
            top: (0..k).collect(),
            label,
            vlabel: vec![OUTER; k],
            root,
            attach: vec![(NO, NO); 2 * k],
            mate: vec![NO; k],
            unused: (k..2 * k).rev().collect(),
            unmatched: k,
            best2: vec![(T::NONE, 0); k],
            row_key: vec![T::NONE; k * k],
            row_from: vec![0; k * k],
            row_of: vec![NO; 2 * k],
            unused_rows: (0..k).rev().collect(),
            best3: vec![(T::NONE, 0, 0); 2 * k],
            work: Vec::new(),
            #[cfg(test)]
            unpacks: 0,
            #[cfg(test)]
            check_repair: false,
        }
    }

    /// The matching: each vertex's mate.
    fn run(mut self) -> Vec<usize> {
        self.solve();
        self.mate
    }

    fn solve(&mut self) {
        if self.k == 0 {
            return;
        }
        self.recompute();
        while self.unmatched > 0 {
            self.step();
        }
    }

    /// The vertices of blossom `b`.
    fn leaves(&self, b: usize) -> Vec<usize> {
        let mut out = Vec::new();
        let mut stack = vec![b];
        while let Some(c) = stack.pop() {
            if c < self.k {
                out.push(c);
            } else {
                stack.extend_from_slice(&self.children[c]);
            }
        }
        out
    }

    fn is_top(&self, b: usize) -> bool {
        self.parent[b] == NO && self.base[b] != NO
    }

    /// Label the top blossom `b` and its vertices.
    fn set_label(&mut self, b: usize, l: u8) {
        self.label[b] = l;
        for v in self.leaves(b) {
            self.vlabel[v] = l;
        }
    }

    /// `zeta[v] - delta`, fixed while `v` is outer.
    fn fixed(&self, v: usize) -> T {
        self.zeta[v] - self.delta
    }

    /// A row of no keys for the outer top blossom `b`.
    fn new_row(&mut self, b: usize) -> usize {
        let r = self
            .unused_rows
            .pop()
            .expect("a row for every outer blossom");
        self.row_key[r * self.k..(r + 1) * self.k].fill(T::NONE);
        self.row_of[b] = r;
        r
    }

    fn drop_row(&mut self, b: usize) {
        self.unused_rows.push(self.row_of[b]);
        self.row_of[b] = NO;
        self.best3[b] = (T::NONE, 0, 0);
    }

    /// The least slacks from every outer vertex, from scratch.
    fn recompute(&mut self) {
        let k = self.k;
        self.best2.fill((T::NONE, 0));
        self.best3.fill((T::NONE, 0, 0));
        self.row_of.fill(NO);
        self.unused_rows = (0..k).rev().collect();
        for b in 0..2 * k {
            if self.is_top(b) && self.label[b] == OUTER {
                self.new_row(b);
            }
        }
        let fixed: Vec<T> = (0..k).map(|v| self.fixed(v)).collect();
        for u in 0..k {
            if self.vlabel[u] != OUTER {
                continue;
            }
            let a = self.top[u];
            let ra = self.row_of[a] * k;
            let from = u as u32;
            for w in 0..k {
                let t = self.top[w];
                if t == a {
                    continue;
                }
                let key = self.cost[u * k + w] - fixed[u];
                if (key, from) < (self.row_key[ra + w], self.row_from[ra + w]) {
                    self.row_key[ra + w] = key;
                    self.row_from[ra + w] = from;
                }
                if self.vlabel[w] != OUTER {
                    let best = &mut self.best2[w];
                    if (key, from) < *best {
                        *best = (key, from);
                    }
                    continue;
                }
                if u < w {
                    let pair = (key - fixed[w], from, w as u32);
                    if pair < self.best3[a] {
                        self.best3[a] = pair;
                    }
                    if pair < self.best3[t] {
                        self.best3[t] = pair;
                    }
                }
            }
        }
    }

    /// The least pair from the outer top blossom `b` to an outer vertex outside it, read off its
    /// row.
    fn best3_from_row(&self, b: usize) -> (T, u32, u32) {
        let r = self.row_of[b] * self.k;
        let mut best3 = (T::NONE, 0, 0);
        for v in 0..self.k {
            let (key, x) = (self.row_key[r + v], self.row_from[r + v]);
            if key != T::NONE && self.top[v] != b && self.vlabel[v] == OUTER {
                let vv = v as u32;
                let pair = (key - self.fixed(v), x.min(vv), x.max(vv));
                if pair < best3 {
                    best3 = pair;
                }
            }
        }
        best3
    }

    /// Label the top blossom `b` outer, with its least pair so far `best3` (its row already
    /// set); its vertices `new` have just become outer.
    fn make_outer(&mut self, b: usize, best3: (T, u32, u32), new: &[usize]) {
        let k = self.k;
        self.label[b] = OUTER;
        self.best3[b] = best3;
        for &v in new {
            self.vlabel[v] = OUTER;
        }
        let rb = self.row_of[b] * k;
        for &v in new {
            let fv = self.fixed(v);
            let vv = v as u32;
            for u in 0..k {
                let t = self.top[u];
                if t == b {
                    continue;
                }
                let c = self.cost[v * k + u];
                if (c - fv, vv) < (self.row_key[rb + u], self.row_from[rb + u]) {
                    self.row_key[rb + u] = c - fv;
                    self.row_from[rb + u] = vv;
                }
                if self.vlabel[u] != OUTER {
                    let best = &mut self.best2[u];
                    if (c - fv, vv) < *best {
                        *best = (c - fv, vv);
                    }
                    continue;
                }
                let fu = self.fixed(u);
                let uu = u as u32;
                let rt = self.row_of[t] * k + v;
                if (c - fu, uu) < (self.row_key[rt], self.row_from[rt]) {
                    self.row_key[rt] = c - fu;
                    self.row_from[rt] = uu;
                }
                let pair = (c - fv - fu, vv.min(uu), vv.max(uu));
                if pair < self.best3[b] {
                    self.best3[b] = pair;
                }
                if pair < self.best3[t] {
                    self.best3[t] = pair;
                }
            }
        }
    }

    /// One dual change and the step it makes possible (Korte and Vygen's steps 3 and 4), with
    /// the Python's order among candidates that reach the same `ε`.
    fn step(&mut self) {
        let k = self.k;
        let mut unpack: Option<(T, usize, usize)> = None;
        for b in k..2 * k {
            if self.is_top(b) && self.label[b] == INNER {
                let key = (self.z[b], self.base[b], b);
                if unpack.is_none_or(|x| key < x) {
                    unpack = Some(key);
                }
            }
        }
        let mut grow: Option<(T, usize, u32)> = None;
        for w in 0..k {
            let (key, u) = self.best2[w];
            if self.vlabel[w] == FREE && key != T::NONE {
                let cand = (key - self.delta - self.zeta[w], w, u);
                if grow.is_none_or(|x| cand < x) {
                    grow = Some(cand);
                }
            }
        }
        let edge = self.best3.iter().copied().min().filter(|e| e.0 != T::NONE);
        let mut eps = T::NONE;
        if let Some(x) = unpack {
            eps = eps.min(x.0);
        }
        if let Some(x) = grow {
            eps = eps.min(x.0);
        }
        if let Some(e) = edge {
            eps = eps.min((e.0 - self.delta - self.delta).half());
        }
        assert!(eps != T::NONE, "a step with nothing to do");
        if eps > T::from(0) {
            for b in 0..2 * k {
                if self.is_top(b) {
                    match self.label[b] {
                        OUTER => self.z[b] += eps,
                        INNER => self.z[b] -= eps,
                        _ => {}
                    }
                }
            }
            for v in 0..k {
                match self.vlabel[v] {
                    OUTER => self.zeta[v] += eps,
                    INNER => self.zeta[v] -= eps,
                    _ => {}
                }
            }
            self.delta += eps;
        }
        if let Some((_, _, b)) = unpack.filter(|x| x.0 == eps) {
            self.unpack(b);
        } else if let Some((_, w, u)) = grow.filter(|x| x.0 == eps) {
            self.grow(w, u as usize);
        } else {
            let (_, u, w) = edge.expect("an edge between outer vertices");
            let (u, w) = (u as usize, w as usize);
            if self.root[self.top[u]] == self.root[self.top[w]] {
                self.shrink(u, w);
            } else {
                self.augment(u, w);
            }
        }
    }

    /// The free blossom of `w` becomes inner below the outer vertex `u`, and the blossom
    /// matched to it becomes outer.
    fn grow(&mut self, w: usize, u: usize) {
        let y = self.top[w];
        let m = self.top[self.mate[self.base[y]]];
        self.set_label(y, INNER);
        self.attach[y] = (w, u);
        self.root[y] = self.root[self.top[u]];
        self.root[m] = self.root[y];
        self.new_row(m);
        let new = self.leaves(m);
        self.make_outer(m, (T::NONE, 0, 0), &new);
    }

    /// The tree edge from the top blossom `b` to its parent: `(in b, in the parent)`.
    fn up(&self, b: usize) -> (usize, usize) {
        if self.label[b] == INNER {
            self.attach[b]
        } else {
            (self.base[b], self.mate[self.base[b]])
        }
    }

    /// The top blossoms from `b` up to the root of its tree.
    fn to_root(&self, b: usize) -> Vec<usize> {
        let mut path = vec![b];
        loop {
            let last = path[path.len() - 1];
            if self.label[last] != INNER && self.mate[self.base[last]] == NO {
                return path;
            }
            path.push(self.top[self.up(last).1]);
        }
    }

    /// The edge `{u, w}` closes a cycle in one tree: its blossoms become one outer blossom,
    /// based where the two paths to the root meet.
    fn shrink(&mut self, u: usize, w: usize) {
        let k = self.k;
        let mut xs = self.to_root(self.top[u]);
        let mut on_xs = vec![false; 2 * k];
        for &x in &xs {
            on_xs[x] = true;
        }
        let mut ys = vec![self.top[w]];
        while !on_xs[ys[ys.len() - 1]] {
            ys.push(self.top[self.up(ys[ys.len() - 1]).1]);
        }
        let meet = ys[ys.len() - 1];
        let at = xs.iter().position(|&x| x == meet).expect("the paths meet");
        xs.truncate(at + 1);
        let mut kids = vec![meet];
        let mut links = Vec::with_capacity(xs.len() + ys.len());
        for &x in xs[..at].iter().rev() {
            kids.push(x);
            let (c, p) = self.up(x);
            links.push((p, c));
        }
        links.push((u, w));
        for &y in &ys[..ys.len() - 1] {
            kids.push(y);
            links.push(self.up(y));
        }
        let b = self.unused.pop().expect("a free blossom number");
        let mut new = Vec::new();
        let r = self.new_row(b) * k;
        for &c in &kids {
            self.parent[c] = b;
            if self.label[c] == INNER {
                new.extend(self.leaves(c));
            } else {
                let rc = self.row_of[c] * k;
                for i in 0..k {
                    let entry = (self.row_key[rc + i], self.row_from[rc + i]);
                    if entry < (self.row_key[r + i], self.row_from[r + i]) {
                        self.row_key[r + i] = entry.0;
                        self.row_from[r + i] = entry.1;
                    }
                }
                self.drop_row(c);
            }
        }
        self.base[b] = self.base[meet];
        self.root[b] = self.root[meet];
        self.z[b] = T::from(0);
        self.children[b] = kids;
        self.links[b] = links;
        for v in self.leaves(b) {
            self.top[v] = b;
        }
        for &v in &new {
            self.vlabel[v] = OUTER;
        }
        let best3 = self.best3_from_row(b);
        self.make_outer(b, best3, &new);
    }

    /// The inner blossom `b`, its dual zero, gives way to its sub-blossoms: those on the even
    /// path from the one entered to the base alternate inner and outer, the rest leave the
    /// forest (Korte and Vygen's step 8).
    fn unpack(&mut self, b: usize) {
        let (y, x) = self.attach[b];
        let kids = std::mem::take(&mut self.children[b]);
        let links = std::mem::take(&mut self.links[b]);
        let n = kids.len();
        let j = self.child_holding(b, y, &kids);
        // The path from the entered sub-blossom to the base, and the edges along it, each from
        // the sub-blossom before to the one after.
        let (path, steps): (Vec<usize>, Vec<(usize, usize)>) = if j % 2 == 0 {
            (
                (0..=j).rev().collect(),
                (1..=j)
                    .rev()
                    .map(|i| (links[i - 1].1, links[i - 1].0))
                    .collect(),
            )
        } else {
            ((j..=n).collect(), (j..n).map(|i| links[i]).collect())
        };
        for &c in &kids {
            self.parent[c] = NO;
            self.label[c] = FREE;
            for v in self.leaves(c) {
                self.top[v] = c;
                self.vlabel[v] = FREE;
            }
        }
        self.base[b] = NO;
        self.label[b] = FREE;
        self.unused.push(b);
        let root = self.root[b];
        self.set_label(kids[j], INNER);
        self.attach[kids[j]] = (y, x);
        self.root[kids[j]] = root;
        for i in 1..path.len() {
            let c = kids[path[i] % n];
            self.root[c] = root;
            if i % 2 == 1 {
                self.new_row(c);
                let new = self.leaves(c);
                self.make_outer(c, (T::NONE, 0, 0), &new);
            } else {
                self.set_label(c, INNER);
                self.attach[c] = (steps[i - 1].1, steps[i - 1].0);
            }
        }
        #[cfg(test)]
        {
            self.unpacks += 1;
        }
    }

    /// The position in `kids`, the sub-blossoms of `b`, of the one holding the vertex `v`.
    fn child_holding(&self, b: usize, v: usize, kids: &[usize]) -> usize {
        let mut c = v;
        while self.parent[c] != b {
            c = self.parent[c];
        }
        kids.iter().position(|&x| x == c).expect("a sub-blossom")
    }

    /// The edge `{u, w}` joins two trees: the matching grows along the path between their
    /// roots, and both trees leave the forest.
    fn augment(&mut self, u: usize, w: usize) {
        let k = self.k;
        let roots = (self.root[self.top[u]], self.root[self.top[w]]);
        self.augment_to_root(u, w);
        self.augment_to_root(w, u);
        let mut left = vec![false; k];
        for b in 0..2 * k {
            if self.is_top(b)
                && self.label[b] != FREE
                && (self.root[b] == roots.0 || self.root[b] == roots.1)
            {
                if self.label[b] == OUTER {
                    for v in self.leaves(b) {
                        left[v] = true;
                    }
                    self.drop_row(b);
                }
                self.set_label(b, FREE);
                self.root[b] = NO;
            }
        }
        self.unmatched -= 2;
        if self.unmatched == 0 {
            return;
        }
        // Each row holds every vertex's least slack to its blossom, so a least slack that named
        // a vertex of the two trees is found again among the rows of the outer blossoms left.
        let outer: Vec<usize> = (0..2 * k)
            .filter(|&b| self.is_top(b) && self.label[b] == OUTER)
            .collect();
        for &a in &outer {
            let (key, lo, hi) = self.best3[a];
            if key != T::NONE && (left[lo as usize] || left[hi as usize]) {
                self.best3[a] = self.best3_from_row(a);
            }
        }
        for v in 0..k {
            let (key, from) = self.best2[v];
            if self.vlabel[v] != OUTER && (left[v] || key == T::NONE || left[from as usize]) {
                self.best2[v] = outer
                    .iter()
                    .map(|&a| {
                        let r = self.row_of[a] * k + v;
                        (self.row_key[r], self.row_from[r])
                    })
                    .min()
                    .unwrap_or((T::NONE, 0));
            }
        }
        #[cfg(test)]
        if self.check_repair {
            self.assert_repaired();
        }
    }

    /// The repaired least slacks are those a recomputation from scratch finds.
    #[cfg(test)]
    fn assert_repaired(&mut self) {
        let k = self.k;
        let kept = |b: &Self| {
            let best2: Vec<_> = (0..k)
                .map(|v| (b.vlabel[v] != OUTER).then_some(b.best2[v]))
                .collect();
            let best3: Vec<_> = (0..2 * k)
                .map(|a| (b.is_top(a) && b.label[a] == OUTER).then_some(b.best3[a]))
                .collect();
            (best2, best3)
        };
        let repaired = kept(self);
        self.recompute();
        assert_eq!(repaired, kept(self), "a least slack the repair missed");
    }

    /// Match `s` to `w` and flip the path from `s` to the root of its tree.
    fn augment_to_root(&mut self, mut s: usize, mut w: usize) {
        loop {
            let bs = self.top[s];
            let t = self.mate[self.base[bs]];
            self.flip(bs, s);
            self.mate[s] = w;
            if t == NO {
                return;
            }
            let bt = self.top[t];
            let (y, x) = self.attach[bt];
            self.flip(bt, y);
            self.mate[y] = x;
            s = x;
            w = y;
        }
    }

    /// Make `v` the base of blossom `b`: the even path around the cycle from the sub-blossom
    /// holding `v` to the base swaps its matched and unmatched edges, and so does every
    /// sub-blossom on it (Korte and Vygen's BLOSSOMPATH, Proposition 11.6). An explicit stack,
    /// since blossoms nest up to `k / 2` deep.
    fn flip(&mut self, b: usize, v: usize) {
        let mut work = std::mem::take(&mut self.work);
        work.push((b, v));
        while let Some((b, v)) = work.pop() {
            if b < self.k {
                continue;
            }
            let i = self.child_holding(b, v, &self.children[b]);
            let n = self.children[b].len();
            let swapped = if i % 2 == 0 {
                (0..i / 2).map(|h| 2 * h).collect::<Vec<_>>()
            } else {
                (i + 1..n).step_by(2).collect()
            };
            for m in swapped {
                let (p, q) = self.links[b][m];
                work.push((self.children[b][m], p));
                work.push((self.children[b][(m + 1) % n], q));
                self.mate[p] = q;
                self.mate[q] = p;
            }
            work.push((self.children[b][i], v));
            self.children[b].rotate_left(i);
            self.links[b].rotate_left(i);
            self.base[b] = v;
        }
        self.work = work;
    }
}

#[cfg(test)]
#[path = "unit_tests/matching.rs"]
mod tests;

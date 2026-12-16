// SPDX-License-Identifier: Apache-2.0
//! Slow references for the tests: each answer from its definition, correct by inspection.
//!
//! Only in test builds and under the `unchecked` feature.

use super::primal_dual::WeightedGraph;
use super::set_cover::Instance;
use super::tour::{DistanceTable, Walk};
use crate::lp::Fraction;

/// The harmonic number `H(d) = 1 + 1/2 + … + 1/d`, 0 for `d = 0`.
///
/// # Panics
///
/// If a sum does not fit a [`Fraction`] (beyond `d` of about 80).
#[must_use]
pub fn harmonic(d: usize) -> Fraction {
    (1..=d).fold(Fraction::ZERO, |sum, k| {
        let k = i128::try_from(k).expect("a small index");
        sum.checked_add(Fraction::new(1, k).expect("1/k"))
            .expect("a harmonic number that fits")
    })
}

/// The least cost of a cover, by trying every subset of the sets, and one subset reaching it,
/// the first in the order of the subsets as binary numbers; `None` when no subset covers every
/// element.
///
/// # Panics
///
/// If the instance has more than 20 sets, or a sum does not fit a [`Fraction`].
#[must_use]
pub fn optimal_cover(instance: &Instance) -> Option<(Fraction, Vec<usize>)> {
    let m = instance.m();
    assert!(m <= 20, "trying every subset of {m} sets is too slow");
    let mut best: Option<(Fraction, Vec<usize>)> = None;
    for mask in 0u32..(1 << m) {
        let sets: Vec<usize> = (0..m).filter(|&j| mask >> j & 1 == 1).collect();
        let mut covered = vec![false; instance.n()];
        for &j in &sets {
            for &e in instance.set(j) {
                covered[e] = true;
            }
        }
        if covered.iter().all(|&c| c) {
            let cost = sets.iter().fold(Fraction::ZERO, |sum, &j| {
                sum.checked_add(instance.cost(j)).expect("a cost that fits")
            });
            if best.as_ref().is_none_or(|(least, _)| cost < *least) {
                best = Some((cost, sets));
            }
        }
    }
    best
}

/// The least weight of a vertex cover, by trying every subset of the vertices, and the first
/// subset reaching it in the order of the subsets as binary numbers.
///
/// # Panics
///
/// If the graph has more than 20 vertices, or a sum does not fit a [`Fraction`].
#[must_use]
pub fn optimal_vertex_cover(graph: &WeightedGraph) -> (Fraction, Vec<usize>) {
    let n = graph.n();
    assert!(n <= 20, "trying every subset of {n} vertices is too slow");
    let mut best: Option<(Fraction, Vec<usize>)> = None;
    for mask in 0u32..(1 << n) {
        let inside = |v: usize| mask >> v & 1 == 1;
        if graph.edges().iter().all(|&(u, v)| inside(u) || inside(v)) {
            let cover: Vec<usize> = (0..n).filter(|&v| inside(v)).collect();
            let weight = cover.iter().fold(Fraction::ZERO, |sum, &v| {
                sum.checked_add(graph.weight(v))
                    .expect("a weight that fits")
            });
            if best.as_ref().is_none_or(|(least, _)| weight < *least) {
                best = Some((weight, cover));
            }
        }
    }
    best.expect("all vertices always cover")
}

/// The least cost of a tour from point 0, by trying every order of the other points, and the
/// first tour reaching it in the order the permutations are tried (lexicographic).
///
/// # Panics
///
/// If the table has more than 10 points.
#[must_use]
pub fn optimal_tour(d: &DistanceTable) -> (i128, Vec<usize>) {
    let n = d.n();
    assert!(n <= 10, "trying every order of {n} points is too slow");
    let mut rest: Vec<usize> = (1..n).collect();
    let mut best: Option<(i128, Vec<usize>)> = None;
    loop {
        let mut tour = vec![0];
        tour.extend(&rest);
        tour.push(0);
        let cost = d.cost(&tour);
        if best.as_ref().is_none_or(|(least, _)| cost < *least) {
            best = Some((cost, tour));
        }
        // The next permutation in lexicographic order, or the end.
        let Some(i) = (1..rest.len()).rev().find(|&i| rest[i - 1] < rest[i]) else {
            break;
        };
        let j = (i..rest.len())
            .rev()
            .find(|&j| rest[j] > rest[i - 1])
            .expect("a larger one");
        rest.swap(i - 1, j);
        rest[i..].reverse();
    }
    best.expect("one tour at least")
}

/// The least total of a perfect matching on the points `points`, by trying every matching: the
/// first point paired with each other in turn.
///
/// # Panics
///
/// If `points` has an odd number of points.
#[must_use]
pub fn optimal_matching(d: &DistanceTable, points: &[usize]) -> i128 {
    match points {
        [] => 0,
        [_] => panic!("an odd number of points has no perfect matching"),
        [a, rest @ ..] => (0..rest.len())
            .map(|k| {
                let mut others = rest.to_vec();
                let b = others.remove(k);
                i128::from(d.get(*a, b)) + optimal_matching(d, &others)
            })
            .min()
            .expect("at least one partner"),
    }
}

/// A minimum-weight perfect matching on the points `points` (sorted, an even number) and its
/// total, by dynamic programming over their subsets: the lowest unmatched point is paired with
/// each other unmatched point in increasing order, the first least total kept; its pairs by their
/// smaller point. The Lean's reference matching `minMatching` makes the same choices.
///
/// # Panics
///
/// If `points` has an odd number of points or more than 20, or a point outside the table.
#[must_use]
pub fn matching_by_subsets(d: &DistanceTable, points: &[usize]) -> (i128, Vec<(usize, usize)>) {
    let k = points.len();
    assert!(
        k % 2 == 0,
        "a perfect matching needs an even number of points"
    );
    assert!(k <= 20, "trying every subset of {k} points is too slow");
    let full = (1usize << k) - 1;
    // best[mask]: the least total pairing the points of `mask`; partner[mask]: the partner of its
    // lowest point in that pairing.
    let mut best = vec![i128::MAX; full + 1];
    let mut partner = vec![0usize; full + 1];
    best[0] = 0;
    for mask in 1..=full {
        if mask.count_ones() % 2 == 1 {
            continue;
        }
        let i = mask.trailing_zeros() as usize;
        for j in i + 1..k {
            if mask >> j & 1 == 1 {
                let rest = best[mask & !(1 << i) & !(1 << j)];
                let total = rest + i128::from(d.get(points[i], points[j]));
                if total < best[mask] {
                    best[mask] = total;
                    partner[mask] = j;
                }
            }
        }
    }
    let mut pairs = Vec::with_capacity(k / 2);
    let mut mask = full;
    while mask != 0 {
        let i = mask.trailing_zeros() as usize;
        let j = partner[mask];
        pairs.push((points[i], points[j]));
        mask &= !(1 << i) & !(1 << j);
    }
    pairs.sort_unstable();
    (best[full], pairs)
}

/// Hierholzer's algorithm as it is stated: walk from `start` along unused edges, the
/// lowest-numbered first, until stuck; then, while some point on the walk has an unused edge, take
/// the last such point, walk from it until stuck, and splice that walk in at it.
///
/// # Panics
///
/// If an edge names a point at or above `n`.
#[must_use]
pub fn euler_tour_spliced(n: usize, edges: &[(usize, usize)], start: usize) -> Walk {
    let mut used = vec![false; edges.len()];
    let free = |used: &[bool], v: usize| {
        (0..edges.len()).find(|&k| !used[k] && (edges[k].0 == v || edges[k].1 == v))
    };
    let walk = |used: &mut Vec<bool>, from: usize| {
        let (mut points, mut numbers, mut v) = (vec![from], Vec::new(), from);
        while let Some(k) = free(used, v) {
            used[k] = true;
            v = if edges[k].0 == v {
                edges[k].1
            } else {
                edges[k].0
            };
            points.push(v);
            numbers.push(k + 1);
        }
        (points, numbers)
    };
    assert!(
        edges.iter().all(|&(a, b)| a < n && b < n),
        "an edge outside"
    );
    let (mut points, mut numbers) = walk(&mut used, start);
    while let Some(p) = (0..points.len())
        .rev()
        .find(|&p| free(&used, points[p]).is_some())
    {
        let (more, more_numbers) = walk(&mut used, points[p]);
        points.splice(p..=p, more);
        numbers.splice(p..p, more_numbers);
    }
    Walk {
        points,
        edges: numbers,
    }
}

/// The largest value of a packing whose weight fits `capacity`, by trying every subset of the
/// items.
///
/// # Panics
///
/// If there are more than 20 items, or a sum does not fit a [`Fraction`].
#[must_use]
pub fn optimal_packing(values: &[Fraction], weights: &[Fraction], capacity: Fraction) -> Fraction {
    let n = values.len();
    assert!(n <= 20, "trying every subset of {n} items is too slow");
    let add = |a: Fraction, b: Fraction| a.checked_add(b).expect("a sum that fits");
    (0u32..(1 << n))
        .filter_map(|mask| {
            let items: Vec<usize> = (0..n).filter(|&i| mask >> i & 1 == 1).collect();
            let weight = items
                .iter()
                .fold(Fraction::ZERO, |s, &i| add(s, weights[i]));
            (weight <= capacity)
                .then(|| items.iter().fold(Fraction::ZERO, |s, &i| add(s, values[i])))
        })
        .max()
        .expect("the empty packing fits")
}

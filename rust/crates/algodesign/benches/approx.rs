// SPDX-License-Identifier: Apache-2.0
//! Criterion benchmarks for `algodesign::approx`: one group per module, each on seeded inputs
//! built once outside the timing, each call's answer used so no call can be optimized away.
//!
//! **`set_cover`.** 2000 elements and 1000 sets of 20 elements drawn uniformly, plus each element
//! in set `element mod 1000` so every element is covered, costs from 1 to 100: `lazy_queue` is
//! `greedy_set_cover`, `plain_loop` is `greedy_set_cover_with_comparisons`, the same cover.
//!
//! **`lp_rounding`.** 30 elements and 20 sets of 4 elements, built the same way, costs from 1 to
//! 10: `cover_lp` solves the covering LP alone (`solve_cover_lp`); `threshold` and `randomized`
//! solve it and round it (`lp_rounding`, `randomized_rounding` with seed 1).
//!
//! **`primal_dual`.** `vertices`: `primal_dual_vertex_cover` on 10^5 vertices of weight 1 to
//! 100 and 5 · 10^5 edges drawn uniformly; `sets`: `primal_dual_set_cover` on the `set_cover`
//! instance.
//!
//! **`multiplicative_weights`.** 100 options and 10^4 rounds of costs drawn in `[-1, 1]`, at the
//! tuned rate: `hedge` runs them in one call, keeping every round's distribution; `rounds` runs
//! them on a `State`, one `State::round` each.
//!
//! **`tour`.** 200 points on a 1000 by 1000 grid, at L1 distance (a metric): `double_tree`,
//! `christofides`, and `two_opt` from the double tree's tour; `matching`, Edmonds' matching on the
//! minimum spanning tree's odd-degree vertices; `euler_tour`, Hierholzer's walk of a random tree
//! on 10^5 points with every edge twice.
//!
//! **`knapsack_fptas`.** 200 items of value 1 to 1000 and weight 1 to 100, capacity half the total
//! weight: `knapsack_fptas` at `eps_1_2` and `eps_1_10`.
//!
//! Run: `cargo bench -p algodesign --bench approx`, or one group: `cargo bench -p algodesign
//! --bench approx -- set_cover`.

// `criterion_group!` expands to a public function it does not document (as in `structures.rs`).
#![allow(missing_docs)]

use algodesign::approx::knapsack_fptas::knapsack_fptas;
use algodesign::approx::matching::min_weight_matching;
use algodesign::approx::multiplicative_weights::State;
use algodesign::approx::primal_dual::{primal_dual_vertex_cover, WeightedGraph};
use algodesign::approx::tour::{
    christofides, double_tree, euler_tour, spanning_tree, two_opt, DistanceTable,
};
use algodesign::approx::{
    greedy_set_cover, greedy_set_cover_with_comparisons, hedge, lp_rounding, primal_dual_set_cover,
    randomized_rounding, solve_cover_lp, tuned_rate, Instance,
};
use algodesign::lp::Fraction;
use criterion::{criterion_group, criterion_main, BatchSize, Criterion};
use std::hint::black_box;
use std::time::Duration;

/// SplitMix64 (Vigna's `splitmix64.c`), the generator the library and its tests use; repeated
/// here because `algodesign`'s own copy is crate-private.
struct SplitMix64(u64);

impl SplitMix64 {
    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    /// A draw below `k`.
    fn below(&mut self, k: usize) -> usize {
        (self.next_u64() % k as u64) as usize
    }

    /// A draw from `lo` to `hi`, both included.
    fn int(&mut self, lo: i64, hi: i64) -> i64 {
        lo + (self.next_u64() % (hi - lo + 1) as u64) as i64
    }

    /// A draw in `[-1, 1]`.
    fn unit(&mut self) -> f64 {
        (self.next_u64() >> 11) as f64 / (1u64 << 52) as f64 - 1.0
    }
}

fn group<'a>(
    c: &'a mut Criterion,
    name: &str,
) -> criterion::BenchmarkGroup<'a, criterion::measurement::WallTime> {
    let mut g = c.benchmark_group(name);
    g.sample_size(10);
    g.measurement_time(Duration::from_secs(5));
    g
}

/// `n` elements and `m` sets of `size` elements drawn uniformly, plus each element `e` in set
/// `e mod m`, costs from 1 to `top`.
fn cover_instance(n: usize, m: usize, size: usize, top: i64, seed: u64) -> Instance {
    let mut r = SplitMix64(seed);
    let mut sets: Vec<Vec<usize>> = (0..m)
        .map(|_| (0..size).map(|_| r.below(n)).collect())
        .collect();
    for e in 0..n {
        sets[e % m].push(e);
    }
    let costs = (0..m).map(|_| Fraction::from(r.int(1, top))).collect();
    Instance::new(n, &sets, costs).expect("a set cover instance")
}

fn bench_set_cover(c: &mut Criterion) {
    let instance = cover_instance(2000, 1000, 20, 100, 0xA990_0001);
    let mut g = group(c, "set_cover");
    g.bench_function("lazy_queue", |b| {
        b.iter(|| greedy_set_cover(black_box(&instance)).expect("a cover"));
    });
    g.bench_function("plain_loop", |b| {
        b.iter(|| greedy_set_cover_with_comparisons(black_box(&instance)).expect("a cover"));
    });
    g.finish();
}

fn bench_lp_rounding(c: &mut Criterion) {
    let instance = cover_instance(30, 20, 4, 10, 0xA990_0002);
    let mut g = group(c, "lp_rounding");
    g.bench_function("cover_lp", |b| {
        b.iter(|| solve_cover_lp(black_box(&instance)).expect("an LP optimum"));
    });
    g.bench_function("threshold", |b| {
        b.iter(|| lp_rounding(black_box(&instance)).expect("a cover"));
    });
    g.bench_function("randomized", |b| {
        b.iter(|| randomized_rounding(black_box(&instance), 1).expect("a cover"));
    });
    g.finish();
}

fn bench_primal_dual(c: &mut Criterion) {
    let mut r = SplitMix64(0xA990_0003);
    let n = 100_000;
    let weights = (0..n).map(|_| Fraction::from(r.int(1, 100))).collect();
    let edges: Vec<(usize, usize)> = (0..5 * n).map(|_| (r.below(n), r.below(n))).collect();
    let graph = WeightedGraph::new(weights, &edges).expect("a weighted graph");
    let instance = cover_instance(2000, 1000, 20, 100, 0xA990_0001);
    let mut g = group(c, "primal_dual");
    g.bench_function("vertices", |b| {
        b.iter(|| primal_dual_vertex_cover(black_box(&graph)).expect("a cover"));
    });
    g.bench_function("sets", |b| {
        b.iter(|| primal_dual_set_cover(black_box(&instance)).expect("a cover"));
    });
    g.finish();
}

fn bench_multiplicative_weights(c: &mut Criterion) {
    let (n, rounds) = (100, 10_000);
    let mut r = SplitMix64(0xA990_0004);
    let costs: Vec<Vec<f64>> = (0..rounds)
        .map(|_| (0..n).map(|_| r.unit()).collect())
        .collect();
    let eta = tuned_rate(n, rounds);
    let start = State::start(n, eta).expect("a finite rate");
    let mut g = group(c, "multiplicative_weights");
    g.bench_function("hedge", |b| {
        b.iter(|| hedge(black_box(&costs), eta).expect("costs in range").total);
    });
    g.bench_function("rounds", |b| {
        b.iter_batched_ref(
            || start.clone(),
            |s| {
                costs
                    .iter()
                    .map(|row| s.round(black_box(row)).expect("costs in range"))
                    .sum::<f64>()
            },
            BatchSize::LargeInput,
        );
    });
    g.finish();
}

fn bench_tour(c: &mut Criterion) {
    let mut r = SplitMix64(0xA990_0005);
    let points: Vec<(i64, i64)> = (0..200).map(|_| (r.int(0, 999), r.int(0, 999))).collect();
    let rows: Vec<Vec<i64>> = points
        .iter()
        .map(|&(x, y)| {
            points
                .iter()
                .map(|&(u, v)| (x - u).abs() + (y - v).abs())
                .collect()
        })
        .collect();
    let d = DistanceTable::new(&rows).expect("a distance table");
    let start = double_tree(&d).tour;
    let mut degree = vec![0usize; d.n()];
    for (a, b) in spanning_tree(&d) {
        degree[a] += 1;
        degree[b] += 1;
    }
    let odd: Vec<usize> = (0..d.n()).filter(|&v| degree[v] % 2 == 1).collect();
    // A random tree on 10^5 points, each point after the first hung under an earlier one, and
    // every edge twice: every degree is even.
    let n = 100_000;
    let tree: Vec<(usize, usize)> = (1..n).map(|v| (r.below(v), v)).collect();
    let doubled = [tree.as_slice(), tree.as_slice()].concat();
    let mut g = group(c, "tour");
    g.bench_function("double_tree", |b| {
        b.iter(|| double_tree(black_box(&d)).cost)
    });
    g.bench_function("christofides", |b| {
        b.iter(|| christofides(black_box(&d)).cost)
    });
    g.bench_function("two_opt", |b| {
        b.iter(|| two_opt(black_box(&d), &start).expect("a tour").cost);
    });
    g.bench_function("matching", |b| {
        b.iter(|| min_weight_matching(black_box(&d), &odd).0);
    });
    g.bench_function("euler_tour", |b| {
        b.iter(|| euler_tour(n, black_box(&doubled), 0).points.len());
    });
    g.finish();
}

fn bench_knapsack_fptas(c: &mut Criterion) {
    let mut r = SplitMix64(0xA990_0006);
    let values: Vec<i64> = (0..200).map(|_| r.int(1, 1000)).collect();
    let weights: Vec<i64> = (0..200).map(|_| r.int(1, 100)).collect();
    let capacity = Fraction::from(weights.iter().sum::<i64>() / 2);
    let values: Vec<Fraction> = values.into_iter().map(Fraction::from).collect();
    let weights: Vec<Fraction> = weights.into_iter().map(Fraction::from).collect();
    let mut g = group(c, "knapsack_fptas");
    for (name, den) in [("eps_1_2", 2), ("eps_1_10", 10)] {
        let eps = Fraction::new(1, den).expect("a fraction");
        g.bench_function(name, |b| {
            b.iter(|| {
                knapsack_fptas(black_box(&values), &weights, capacity, eps)
                    .expect("a packing")
                    .value
            });
        });
    }
    g.finish();
}

criterion_group!(
    benches,
    bench_set_cover,
    bench_lp_rounding,
    bench_primal_dual,
    bench_multiplicative_weights,
    bench_tour,
    bench_knapsack_fptas
);
criterion_main!(benches);

use super::*;
use crate::approx::naive;
use crate::rng::SplitMix64;
use proptest::prelude::*;

/// Edmonds' algorithm run to the end on the complete graph on `n` points.
fn run(n: usize, w: impl Fn(usize, usize) -> i64) -> Blossoms<i128> {
    let mut b = Blossoms::<i128>::new(n, w);
    b.solve();
    b
}

/// The dual certificate of the run's matching: every point matched; every blossom of more than
/// one point odd, with a dual of at least 0; every edge's slack (its cost less the duals of the
/// sets it leaves) at least 0, and 0 on every matched edge; and every blossom with a positive
/// dual holding as many matched edges as its points allow. With these the matching is a
/// minimum-weight perfect matching (Korte and Vygen, Theorem 11.10).
fn certified(b: &Blossoms<i128>) -> bool {
    let k = b.k;
    if (0..k).any(|v| b.mate[v] == NO || b.mate[b.mate[v]] != v) {
        return false;
    }
    let mut sets: Vec<(Vec<bool>, i128)> = (0..k)
        .map(|v| ((0..k).map(|u| u == v).collect(), b.z[v]))
        .collect();
    for c in k..2 * k {
        if b.base[c] == NO {
            continue;
        }
        let points = b.leaves(c);
        if points.len() % 2 == 0 || b.z[c] < 0 {
            return false;
        }
        let mut inside = vec![false; k];
        for &v in &points {
            inside[v] = true;
        }
        let matched = points.iter().filter(|&&v| inside[b.mate[v]]).count() / 2;
        if b.z[c] > 0 && matched != points.len() / 2 {
            return false;
        }
        sets.push((inside, b.z[c]));
    }
    (0..k).all(|u| {
        (u + 1..k).all(|v| {
            let crossing: i128 = sets.iter().filter(|s| s.0[u] != s.0[v]).map(|s| s.1).sum();
            let slack = b.cost[u * k + v] - crossing;
            slack >= 0 && (b.mate[u] != v || slack == 0)
        })
    })
}

/// `n` points, the entries above the diagonal drawn row by row below `bound`.
fn drawn(seed: u64, n: usize, bound: u64) -> Vec<Vec<i64>> {
    let mut rng = SplitMix64::new(seed);
    let above: Vec<i64> = (0..n * n.saturating_sub(1) / 2)
        .map(|_| i64::try_from(rng.next_u64() % bound).unwrap())
        .collect();
    // Entry (a, b), a < b, is the draw numbered a n - a (a + 1) / 2 + (b - a - 1).
    (0..n)
        .map(|i| {
            (0..n)
                .map(|j| {
                    let (a, b) = (i.min(j), i.max(j));
                    if a == b {
                        0
                    } else {
                        above[a * n - a * (a + 1) / 2 + b - a - 1]
                    }
                })
                .collect()
        })
        .collect()
}

#[test]
fn the_duals_certify_the_matching_on_random_tables_up_to_120_points() {
    for seed in 0..60u64 {
        let n = 2 + 2 * (seed as usize % 60);
        let bound = [4, 50, 1_000_000][seed as usize % 3];
        let rows = drawn(seed, n, bound);
        let b = run(n, |i, j| rows[i][j]);
        assert!(certified(&b), "seed {seed}, {n} points");
    }
}

#[test]
fn the_duals_certify_the_matching_on_points_in_the_plane() {
    for seed in 0..6u64 {
        let n = 100 + 4 * seed as usize;
        let mut rng = SplitMix64::new(seed);
        let xy: Vec<(i64, i64)> = (0..n)
            .map(|_| {
                let x = i64::try_from(rng.next_u64() % 1000).unwrap();
                (x, i64::try_from(rng.next_u64() % 1000).unwrap())
            })
            .collect();
        let b = run(n, |i, j| {
            (xy[i].0 - xy[j].0).abs() + (xy[i].1 - xy[j].1).abs()
        });
        assert!(certified(&b), "seed {seed}");
    }
}

#[test]
fn an_inner_blossom_is_unpacked_between_two_augmentations() {
    // The first of seeds 0 to 399 on six points with entries below 10 on which a blossom labeled
    // inner reaches a dual of 0 and is unpacked (the Python's test runs the same table).
    let rows = drawn(271, 6, 10);
    assert_eq!(
        rows,
        vec![
            vec![0, 5, 1, 0, 9, 2],
            vec![5, 0, 2, 4, 5, 4],
            vec![1, 2, 0, 0, 3, 6],
            vec![0, 4, 0, 0, 3, 6],
            vec![9, 5, 3, 3, 0, 5],
            vec![2, 4, 6, 6, 5, 0],
        ]
    );
    let b = run(6, |i, j| rows[i][j]);
    assert_eq!(b.unpacks, 1);
    assert!(certified(&b));
    assert_eq!(b.mate, vec![5, 4, 3, 2, 1, 0]);
    let mut worse = b;
    worse.mate = vec![1, 0, 3, 2, 5, 4];
    assert!(!certified(&worse));
    let unpacked = (0..400)
        .filter(|&seed| {
            let rows = drawn(seed, 6, 10);
            run(6, |i, j| rows[i][j]).unpacks > 0
        })
        .count();
    assert_eq!(unpacked, 1);
}

#[test]
fn the_repair_after_each_augmentation_is_a_recomputation() {
    for seed in 0..40u64 {
        let n = 2 + 2 * (seed as usize % 30);
        let rows = drawn(seed, n, [4, 60, 1_000_000][seed as usize % 3]);
        let mut b = Blossoms::<i64>::new(n, |i, j| rows[i][j]);
        b.check_repair = true;
        b.solve();
        assert!(b.mate.iter().all(|&m| m != NO), "seed {seed}");
    }
}

#[test]
fn the_i64_and_i128_runs_agree() {
    for seed in 0..40u64 {
        let n = 2 + 2 * (seed as usize % 25);
        let rows = drawn(seed, n, [4, 1000][seed as usize % 2]);
        let narrow = Blossoms::<i64>::new(n, |i, j| rows[i][j]).run();
        let wide = Blossoms::<i128>::new(n, |i, j| rows[i][j]).run();
        assert_eq!(narrow, wide, "seed {seed}");
    }
}

#[test]
fn entries_too_large_for_i64_duals_run_in_i128() {
    assert!(fits_i64(120, 1_000_000));
    assert!(!fits_i64(4, i64::MAX));
    let big = i64::MAX / 2;
    let d = DistanceTable::new(&[
        vec![0, big, 1, big],
        vec![big, 0, big, 1],
        vec![1, big, 0, big],
        vec![big, 1, big, 0],
    ])
    .unwrap();
    assert_eq!(
        min_weight_matching(&d, &[0, 1, 2, 3]),
        (2, vec![(0, 2), (1, 3)])
    );
}

#[test]
#[should_panic(expected = "an even number of points")]
fn an_odd_number_of_points_is_refused() {
    let d = DistanceTable::new(&[vec![0, 1, 1], vec![1, 0, 1], vec![1, 1, 0]]).unwrap();
    let _ = min_weight_matching(&d, &[0, 1, 2]);
}

/// Random tables of up to 14 points: on a line, in the plane (Manhattan distances), with entries
/// in [20, 40] (all metric), or with entries from 0 to `w` for a small `w` (not always metric,
/// and full of ties).
fn matching_tables() -> impl Strategy<Value = DistanceTable> {
    (
        1usize..=7,
        prop::collection::vec(0i64..=40, 2 * 14 + 14 * 14),
        0u8..4,
        1i64..=3,
    )
        .prop_map(|(half, raw, shape, w)| {
            let n = 2 * half;
            let rows: Vec<Vec<i64>> = (0..n)
                .map(|i| {
                    (0..n)
                        .map(|j| {
                            let entry = raw[28 + i.min(j) * 14 + i.max(j)];
                            match shape {
                                _ if i == j => 0,
                                0 => (raw[i] - raw[j]).abs(),
                                1 => (raw[i] - raw[j]).abs() + (raw[14 + i] - raw[14 + j]).abs(),
                                2 => 20 + entry % 21,
                                _ => entry % (w + 1),
                            }
                        })
                        .collect()
                })
                .collect();
            DistanceTable::new(&rows).unwrap()
        })
}

proptest! {
    // Lean: IsMinMatching
    #[test]
    fn the_matching_is_a_least_perfect_matching(d in matching_tables()) {
        let points: Vec<usize> = (0..d.n()).collect();
        let (total, pairs) = min_weight_matching(&d, &points);
        let mut seen: Vec<usize> = pairs.iter().flat_map(|&(a, b)| [a, b]).collect();
        seen.sort_unstable();
        prop_assert_eq!(seen, points.clone());
        prop_assert!(pairs.iter().all(|&(a, b)| a < b) && pairs.windows(2).all(|p| p[0] < p[1]));
        let summed: i128 = pairs.iter().map(|&(a, b)| i128::from(d.get(a, b))).sum();
        prop_assert_eq!(total, summed);
        prop_assert_eq!(total, naive::matching_by_subsets(&d, &points).0);
        prop_assert!(certified(&run(d.n(), |i, j| d.get(i, j))));
    }
}

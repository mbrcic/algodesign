use super::*;
use crate::approx::naive;
use proptest::prelude::*;

#[test]
fn many_odd_points_are_matched() {
    // The star from point 0: every perfect matching on its 42 odd-degree vertices costs 41, and
    // the pairs on these ties are the Python's.
    let n = 42;
    let rows: Vec<Vec<i64>> = (0..n)
        .map(|i| {
            (0..n)
                .map(|j| {
                    if i == j {
                        0
                    } else if i == 0 || j == 0 {
                        1
                    } else {
                        2
                    }
                })
                .collect()
        })
        .collect();
    let t = christofides(&DistanceTable::new(&rows).unwrap());
    assert_eq!(t.matching.len(), 21);
    assert_eq!(t.matching[..3], [(0, 41), (1, 40), (2, 39)]);
}

fn table(rows: &[&[i64]]) -> DistanceTable {
    DistanceTable::new(&rows.iter().map(|r| r.to_vec()).collect::<Vec<_>>()).unwrap()
}

/// The fresh double-tree instance: A to E.
fn five() -> DistanceTable {
    table(&[
        &[0, 28, 40, 23, 27],
        &[28, 0, 36, 26, 38],
        &[40, 36, 0, 20, 22],
        &[23, 26, 20, 0, 25],
        &[27, 38, 22, 25, 0],
    ])
}

/// The fresh Christofides instance: A to F.
fn six() -> DistanceTable {
    table(&[
        &[0, 32, 37, 33, 29, 30],
        &[32, 0, 23, 21, 20, 22],
        &[37, 23, 0, 39, 24, 28],
        &[33, 21, 39, 0, 38, 36],
        &[29, 20, 24, 38, 0, 27],
        &[30, 22, 28, 36, 27, 0],
    ])
}

/// The fresh 2-opt instance: A to F.
fn two_opt_table() -> DistanceTable {
    table(&[
        &[0, 25, 33, 23, 28, 20],
        &[25, 0, 35, 38, 39, 36],
        &[33, 35, 0, 32, 22, 40],
        &[23, 38, 32, 0, 29, 26],
        &[28, 39, 22, 29, 0, 24],
        &[20, 36, 40, 26, 24, 0],
    ])
}

// Lean: AlgoDesignTests.Approx.Tour, the fresh double tree
#[test]
fn fresh_double_tree_takes_edge_1_at_d_before_edge_4() {
    let t = double_tree(&five());
    assert_eq!(t.tree, vec![(2, 3), (2, 4), (0, 3), (1, 3)]);
    assert_eq!(t.walk, vec![0, 3, 2, 4, 2, 3, 1, 3, 0]);
    assert_eq!(t.walk_edges, vec![3, 1, 2, 6, 5, 4, 8, 7]);
    assert_eq!(t.tour, vec![0, 3, 2, 4, 1, 0]);
    assert_eq!(t.cost, 131);
}

// Lean: AlgoDesignTests.Approx.Tour, the fresh Christofides instance
#[test]
fn fresh_christofides_backs_up_to_b_and_splices_a_detour() {
    let t = christofides(&six());
    assert_eq!(t.tree, vec![(1, 4), (1, 3), (1, 5), (1, 2), (0, 4)]);
    assert_eq!(t.matching, vec![(0, 3), (2, 5)]);
    assert_eq!(t.walk, vec![0, 4, 1, 5, 2, 1, 3, 0]);
    assert_eq!(t.walk_edges, vec![5, 1, 3, 7, 4, 2, 6]);
    assert_eq!(t.tour, vec![0, 4, 1, 5, 2, 3, 0]);
    assert_eq!(t.cost, 171);
}

// Lean: AlgoDesignTests.Approx.Tour, the fresh 2-opt instance
#[test]
fn fresh_two_opt_takes_the_larger_gain_and_needs_a_second_step() {
    let t = two_opt(&two_opt_table(), &[0, 1, 2, 3, 4, 5, 0]).unwrap();
    assert_eq!(t.moves, vec![(2, 4, 8), (3, 5, 2)]);
    assert_eq!(t.tour, vec![0, 1, 2, 4, 5, 3, 0]);
    assert_eq!(t.cost, 155);
}

#[test]
fn one_and_two_points() {
    let one = table(&[&[0]]);
    let t = double_tree(&one);
    assert_eq!((t.tour, t.cost), (vec![0, 0], 0));
    assert_eq!(christofides(&one).tour, vec![0, 0]);
    let two = table(&[&[0, 7], &[7, 0]]);
    assert_eq!(double_tree(&two).walk, vec![0, 1, 0]);
    let c = christofides(&two);
    assert_eq!(
        (c.matching, c.tour, c.cost),
        (vec![(0, 1)], vec![0, 1, 0], 14)
    );
    assert_eq!(two_opt(&two, &[0, 1, 0]).unwrap().moves, vec![]);
}

#[test]
fn a_table_that_is_no_distance_table_is_refused() {
    assert_eq!(DistanceTable::new(&[]), Err(ApproxError::NoPoints));
    assert_eq!(
        DistanceTable::new(&[vec![0, 1], vec![2, 0]]),
        Err(ApproxError::DistanceTable { row: 0, col: 1 })
    );
    assert_eq!(
        DistanceTable::new(&[vec![1]]),
        Err(ApproxError::DistanceTable { row: 0, col: 0 })
    );
    assert_eq!(
        DistanceTable::new(&[vec![0, -1], vec![-1, 0]]),
        Err(ApproxError::DistanceTable { row: 0, col: 1 })
    );
    assert_eq!(
        DistanceTable::new(&[vec![0, 1], vec![1]]),
        Err(ApproxError::DistanceTable { row: 1, col: 1 })
    );
    // A short last row is found before the symmetry test of an earlier row would read it.
    assert_eq!(
        DistanceTable::new(&[vec![0, 1, 2], vec![1, 0, 3], vec![2]]),
        Err(ApproxError::DistanceTable { row: 2, col: 1 })
    );
    // An empty last row.
    assert_eq!(
        DistanceTable::new(&[vec![0, 1, 1], vec![1, 0, 1], vec![]]),
        Err(ApproxError::DistanceTable { row: 2, col: 0 })
    );
    // A short row is reported before an earlier asymmetry.
    assert_eq!(
        DistanceTable::new(&[vec![0, 1, 2], vec![9, 0, 3], vec![2, 3]]),
        Err(ApproxError::DistanceTable { row: 2, col: 2 })
    );
}

#[test]
fn two_opt_refuses_what_is_no_tour() {
    let d = five();
    assert_eq!(two_opt(&d, &[0, 1, 2, 3, 4]), Err(ApproxError::NotATour));
    assert_eq!(two_opt(&d, &[0, 1, 1, 3, 4, 0]), Err(ApproxError::NotATour));
    assert_eq!(two_opt(&d, &[0, 1, 2, 3, 9, 0]), Err(ApproxError::NotATour));
}

/// Random metric tables: points on a line or in the plane with integer coordinates, distances
/// rounded up, or random entries in [20, 40] (always metric).
fn metrics() -> impl Strategy<Value = DistanceTable> {
    (
        1usize..9,
        prop::collection::vec(0i64..=40, 81),
        any::<bool>(),
    )
        .prop_map(|(n, raw, band)| {
            let rows: Vec<Vec<i64>> = (0..n)
                .map(|i| {
                    (0..n)
                        .map(|j| {
                            if i == j {
                                0
                            } else if band {
                                20 + raw[i.min(j) * 9 + i.max(j)] % 21
                            } else {
                                (raw[i] - raw[j]).abs()
                            }
                        })
                        .collect()
                })
                .collect();
            DistanceTable::new(&rows).unwrap()
        })
}

/// Random multigraphs every point of which has even degree: closed walks from point 0.
fn even_multigraphs() -> impl Strategy<Value = (usize, Vec<(usize, usize)>)> {
    (1usize..8).prop_flat_map(|n| {
        prop::collection::vec(prop::collection::vec(0..n, 1..7), 1..4).prop_map(move |walks| {
            let mut edges = Vec::new();
            for w in walks {
                let mut prev = 0;
                for &v in w.iter().chain(std::iter::once(&0)) {
                    if v != prev {
                        edges.push((prev.min(v), prev.max(v)));
                    }
                    prev = v;
                }
            }
            (n, edges)
        })
    })
}

proptest! {
    // Lean: hierholzer_trail, hierholzer_closed
    #[test]
    fn the_stack_walk_is_the_spliced_walk_and_an_euler_tour((n, edges) in even_multigraphs()) {
        let w = euler_tour(n, &edges, 0);
        prop_assert_eq!(&w, &naive::euler_tour_spliced(n, &edges, 0));
        let mut numbers = w.edges.clone();
        numbers.sort_unstable();
        prop_assert_eq!(numbers, (1..=edges.len()).collect::<Vec<_>>());
        prop_assert_eq!(w.points.first(), w.points.last());
        for (k, pair) in w.edges.iter().zip(w.points.windows(2)) {
            let (a, b) = edges[k - 1];
            prop_assert!((pair[0], pair[1]) == (a, b) || (pair[0], pair[1]) == (b, a));
        }
    }

    // Lean: doubleTree_le_twice, ChristofidesWithinThreeHalves
    #[test]
    fn the_tree_tours_are_within_their_ratios(d in metrics()) {
        prop_assert!(d.is_metric());
        let (opt, _) = naive::optimal_tour(&d);
        let tree_cost: i128 = spanning_tree(&d).iter()
            .map(|&(a, b)| i128::from(d.get(a, b))).sum();
        prop_assert!(tree_cost <= opt);
        let dt = double_tree(&d);
        let ch = christofides(&d);
        for t in [&dt, &ch] {
            let mut seen = t.tour[..d.n()].to_vec();
            seen.sort_unstable();
            prop_assert_eq!(seen, (0..d.n()).collect::<Vec<_>>());
            prop_assert_eq!((t.tour[0], t.tour[d.n()]), (0, 0));
            prop_assert!(t.cost <= d.cost(&t.walk));
            prop_assert_eq!(t.cost, d.cost(&t.tour));
        }
        prop_assert!(dt.cost <= 2 * opt);
        prop_assert!(2 * ch.cost <= 3 * opt);
        let matched: i128 = ch.matching.iter().map(|&(a, b)| i128::from(d.get(a, b))).sum();
        let odd: Vec<usize> = (0..d.n())
            .filter(|&v| ch.tree.iter().filter(|&&(a, b)| a == v || b == v).count() % 2 == 1)
            .collect();
        prop_assert_eq!(matched, naive::optimal_matching(&d, &odd));
        prop_assert!(2 * matched <= opt);
    }

    // Lean: TwoOptLocal
    #[test]
    fn two_opt_ends_at_a_local_optimum_no_worse_than_its_start(d in metrics()) {
        let start = double_tree(&d).tour;
        let t = two_opt(&d, &start).unwrap();
        prop_assert!(t.cost <= d.cost(&start));
        let n = d.n();
        for i in 0..n.saturating_sub(1) {
            for j in i + 2..n {
                if i == 0 && j == n - 1 {
                    continue;
                }
                let mut moved = t.tour[..n].to_vec();
                moved[i + 1..=j].reverse();
                moved.push(moved[0]);
                prop_assert!(d.cost(&moved) >= t.cost);
            }
        }
        let gains: i128 = t.moves.iter().map(|m| m.2).sum();
        prop_assert_eq!(d.cost(&start) - gains, t.cost);
    }
}

#[test]
#[cfg(debug_assertions)]
#[should_panic(expected = "a point of odd degree, or a loop")]
fn euler_tour_on_odd_degrees_is_a_broken_contract_in_a_debug_build() {
    // Points 1 and 2 have degree 1: the points [0, 1, 2] that would come back are no walk.
    let _ = euler_tour(4, &[(2, 0), (1, 0)], 0);
}

#[test]
#[cfg(debug_assertions)]
#[should_panic(expected = "a point of odd degree, or a loop")]
fn euler_tour_on_a_loop_is_a_broken_contract_in_a_debug_build() {
    let _ = euler_tour(2, &[(0, 1), (0, 1), (1, 1)], 0);
}

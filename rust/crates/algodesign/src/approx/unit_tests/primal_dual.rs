use super::*;
use crate::approx::naive;
use proptest::prelude::*;

fn f(v: &[i64]) -> Vec<Fraction> {
    v.iter().map(|&k| Fraction::from(k)).collect()
}

/// Weights A 5, B 7, C 6, D 4, E 3, F 6; edges AE, AB, CE, AF, CF, EF, AD.
fn fresh() -> WeightedGraph {
    let edges = [(0, 4), (0, 1), (2, 4), (0, 5), (2, 5), (4, 5), (0, 3)];
    WeightedGraph::new(f(&[5, 7, 6, 4, 3, 6]), &edges).unwrap()
}

/// What each vertex's edges pay under the prices.
fn paid(graph: &WeightedGraph, prices: &[Fraction]) -> Vec<Fraction> {
    let mut paid = vec![Fraction::ZERO; graph.n()];
    for (&(u, v), &p) in graph.edges().iter().zip(prices) {
        paid[u] = paid[u].checked_add(p).unwrap();
        if v != u {
            paid[v] = paid[v].checked_add(p).unwrap();
        }
    }
    paid
}

// Lean: AlgoDesignTests.Approx.PrimalDual, the fresh instance
#[test]
fn fresh_instance_covers_e_a_c_f_with_both_ends_of_cf_entering() {
    let answer = primal_dual_vertex_cover(&fresh()).unwrap();
    assert_eq!(answer.cover, vec![4, 0, 2, 5]);
    assert_eq!(answer.prices, f(&[3, 2, 0, 0, 6, 0, 0]));
    assert_eq!(answer.weight, Fraction::from(20));
}

// Lean: AlgoDesignTests.Approx.PrimalDual, one edge whose endpoints weigh 5
#[test]
fn one_raise_makes_both_ends_tight_and_the_bound_is_met_with_equality() {
    let g = WeightedGraph::new(f(&[5, 5]), &[(0, 1)]).unwrap();
    let answer = primal_dual_vertex_cover(&g).unwrap();
    assert_eq!(
        (answer.cover, answer.weight),
        (vec![0, 1], Fraction::from(10))
    );
    assert_eq!(naive::optimal_vertex_cover(&g).0, Fraction::from(5));
}

// Lean: AlgoDesignTests.Approx.PrimalDual, the star
#[test]
fn the_star_in_ascending_leaf_weight_costs_118_with_prices_61() {
    let edges = [(0, 6), (0, 5), (0, 4), (0, 3), (0, 2), (0, 1)];
    let g = WeightedGraph::new(f(&[61, 60, 30, 20, 15, 12, 10]), &edges).unwrap();
    let answer = primal_dual_vertex_cover(&g).unwrap();
    assert_eq!(answer.cover, vec![6, 5, 4, 3, 0]);
    assert_eq!(answer.weight, Fraction::from(118));
    assert_eq!(answer.prices, f(&[10, 12, 15, 20, 4, 0]));
}

// Lean: AlgoDesignTests.Approx.PrimalDual, the loop
#[test]
fn a_loop_raises_its_price_once_until_its_vertex_is_tight() {
    let g = WeightedGraph::new(f(&[3, 1]), &[(0, 0), (0, 1)]).unwrap();
    let answer = primal_dual_vertex_cover(&g).unwrap();
    assert_eq!((answer.cover, answer.prices), (vec![0], f(&[3, 0])));
}

#[test]
fn an_edge_outside_the_vertices_is_refused() {
    assert_eq!(
        WeightedGraph::new(f(&[1, 1]), &[(0, 1), (1, 2)]),
        Err(ApproxError::Vertex { edge: 1, vertex: 2 })
    );
}

#[test]
fn no_edges_give_an_empty_cover() {
    let g = WeightedGraph::new(f(&[1, 2]), &[]).unwrap();
    let answer = primal_dual_vertex_cover(&g).unwrap();
    assert!(answer.cover.is_empty() && answer.prices.is_empty());
    assert_eq!(answer.weight, Fraction::ZERO);
}

#[test]
fn a_negative_weight_still_runs_and_its_price_is_negative() {
    let g = WeightedGraph::new(f(&[-2, 3]), &[(0, 1)]).unwrap();
    let answer = primal_dual_vertex_cover(&g).unwrap();
    assert_eq!((answer.cover, answer.prices), (vec![0], f(&[-2])));
}

/// Weights 0 to 10 in halves, and up to 12 edges on up to 7 vertices, loops included.
fn graphs() -> impl Strategy<Value = WeightedGraph> {
    (1usize..8).prop_flat_map(|n| {
        (
            prop::collection::vec(0i64..=20, n),
            prop::collection::vec((0..n, 0..n), 0..13),
        )
            .prop_map(|(w, edges)| {
                let weights = w
                    .iter()
                    .map(|&k| Fraction::new(i128::from(k), 2).unwrap())
                    .collect();
                WeightedGraph::new(weights, &edges).unwrap()
            })
    })
}

proptest! {
    // Lean: primalDual_covers, primalDual_pricesFeasible, primalDual_le_twice
    #[test]
    fn the_cover_is_a_cover_within_twice_the_optimum_with_feasible_prices(g in graphs()) {
        let answer = primal_dual_vertex_cover(&g).unwrap();
        let inside = |v: usize| answer.cover.contains(&v);
        prop_assert!(g.edges().iter().all(|&(u, v)| inside(u) || inside(v)));
        prop_assert_eq!(answer.prices.len(), g.edges().len());
        prop_assert!(answer.prices.iter().all(|&p| p >= Fraction::ZERO));
        let paid = paid(&g, &answer.prices);
        prop_assert!((0..g.n()).all(|v| paid[v] <= g.weight(v)));
        prop_assert!(answer.cover.iter().all(|&v| paid[v] == g.weight(v)));
        let mut seen = answer.cover.clone();
        seen.sort_unstable();
        seen.dedup();
        prop_assert_eq!(seen.len(), answer.cover.len());
        let sum = answer.prices.iter().fold(Fraction::ZERO, |s, &p| s.checked_add(p).unwrap());
        let two = Fraction::from(2);
        prop_assert!(answer.weight <= two.checked_mul(sum).unwrap());
        let (opt, _) = naive::optimal_vertex_cover(&g);
        prop_assert!(sum <= opt);
        prop_assert!(answer.weight <= two.checked_mul(opt).unwrap());
    }
}

/// Streets 10, 12, 15, 20, 30, 60 as elements 0 to 5; set 0 the plaza zone, all six, at 61; sets
/// 1 to 6 the solo zones, one street each, at the street's number.
fn plaza() -> Instance {
    let mut sets = vec![(0..6).collect::<Vec<_>>()];
    sets.extend((0..6).map(|k| vec![k]));
    Instance::new(6, &sets, f(&[61, 10, 12, 15, 20, 30, 60])).unwrap()
}

/// The 8-street permit map: streets 1 to 8 as elements 0 to 7; zones P1 to P5.
fn permits() -> Instance {
    let streets: [&[usize]; 5] = [&[1, 6, 8], &[1, 3, 5], &[2, 4, 5], &[1, 6, 7, 8], &[2, 7]];
    let sets: Vec<Vec<usize>> = streets
        .iter()
        .map(|zone| zone.iter().map(|s| s - 1).collect())
        .collect();
    Instance::new(8, &sets, f(&[3, 3, 10, 12, 4])).unwrap()
}

fn frequency(instance: &Instance) -> usize {
    (0..instance.n())
        .map(|e| instance.containing(e).len())
        .max()
        .unwrap_or(1)
}

fn times(k: usize, a: Fraction) -> Fraction {
    Fraction::from(i64::try_from(k).unwrap())
        .checked_mul(a)
        .unwrap()
}

/// What each set's elements pay under the prices.
fn set_paid(instance: &Instance, prices: &[Fraction]) -> Vec<Fraction> {
    (0..instance.m())
        .map(|i| {
            instance
                .set(i)
                .iter()
                .fold(Fraction::ZERO, |s, &u| s.checked_add(prices[u]).unwrap())
        })
        .collect()
}

#[test]
fn the_plaza_buys_four_solo_zones_then_the_plaza_for_118_with_prices_61() {
    let answer = primal_dual_set_cover(&plaza()).unwrap();
    assert_eq!(answer.chosen, vec![1, 2, 3, 4, 0]);
    assert_eq!(answer.prices, f(&[10, 12, 15, 20, 4, 0]));
    let sum = answer
        .prices
        .iter()
        .fold(Fraction::ZERO, |s, &p| s.checked_add(p).unwrap());
    assert_eq!(
        (answer.cost, sum),
        (Fraction::from(118), Fraction::from(61))
    );
}

#[test]
fn the_square_prices_its_first_street_and_buys_two_zones() {
    let square = Instance::new(3, &[vec![0, 1], vec![1, 2], vec![0, 2]], f(&[1, 1, 1])).unwrap();
    let answer = primal_dual_set_cover(&square).unwrap();
    assert_eq!(
        (answer.chosen, answer.prices, answer.cost),
        (vec![0, 2], f(&[1, 0, 0]), Fraction::from(2))
    );
}

#[test]
fn the_permit_map_buys_p1_p2_p5_p3_within_f_times_the_optimum() {
    let instance = permits();
    let answer = primal_dual_set_cover(&instance).unwrap();
    assert_eq!(answer.chosen, vec![0, 1, 4, 2]);
    assert_eq!(answer.prices, f(&[3, 4, 0, 6, 0, 0, 0, 0]));
    assert_eq!(answer.cost, Fraction::from(20));
    let (opt, _) = naive::optimal_cover(&instance).unwrap();
    assert!(answer.cost <= times(frequency(&instance), opt));
}

#[test]
fn an_element_in_no_set_is_named_for_set_cover() {
    let instance = Instance::new(3, &[vec![0], vec![2]], f(&[1, 1])).unwrap();
    assert_eq!(
        primal_dual_set_cover(&instance),
        Err(ApproxError::Uncovered { element: 1 })
    );
}

#[test]
fn a_negative_cost_still_runs_and_its_price_is_negative() {
    let instance = Instance::new(1, &[vec![0], vec![0]], f(&[2, -1])).unwrap();
    let answer = primal_dual_set_cover(&instance).unwrap();
    assert_eq!(
        (answer.chosen, answer.prices, answer.cost),
        (vec![1], f(&[-1]), Fraction::from(-1))
    );
}

/// Up to 6 elements and 6 sets, costs 0 to 10 in halves; every element in some set.
fn instances() -> impl Strategy<Value = Instance> {
    (0usize..7, 1usize..7).prop_flat_map(|(n, m)| {
        (
            prop::collection::vec(prop::collection::vec(0..n.max(1), 0..=n), m),
            prop::collection::vec(0..m, n),
            prop::collection::vec(0i64..=20, m),
        )
            .prop_map(move |(mut sets, homes, costs)| {
                if n == 0 {
                    sets.iter_mut().for_each(Vec::clear);
                }
                for (e, &home) in homes.iter().enumerate() {
                    sets[home].push(e);
                }
                let costs = costs
                    .iter()
                    .map(|&c| Fraction::new(i128::from(c), 2).unwrap())
                    .collect();
                Instance::new(n, &sets, costs).unwrap()
            })
    })
}

proptest! {
    // Lean: PrimalDualSetCover.covers, PrimalDualSetCover.pricesFeasible,
    // PrimalDualSetCover.le_f_opt
    #[test]
    fn the_set_cover_is_a_cover_within_f_times_the_optimum_with_feasible_prices(
        instance in instances(),
    ) {
        let answer = primal_dual_set_cover(&instance).unwrap();
        let mut covered = vec![false; instance.n()];
        for &i in &answer.chosen {
            for &e in instance.set(i) {
                covered[e] = true;
            }
        }
        prop_assert!(covered.iter().all(|&c| c));
        prop_assert_eq!(answer.prices.len(), instance.n());
        prop_assert!(answer.prices.iter().all(|&p| p >= Fraction::ZERO));
        let paid = set_paid(&instance, &answer.prices);
        prop_assert!((0..instance.m()).all(|i| paid[i] <= instance.cost(i)));
        prop_assert!(answer.chosen.iter().all(|&i| paid[i] == instance.cost(i)));
        let mut seen = answer.chosen.clone();
        seen.sort_unstable();
        seen.dedup();
        prop_assert_eq!(seen.len(), answer.chosen.len());
        let cost = answer
            .chosen
            .iter()
            .fold(Fraction::ZERO, |s, &i| s.checked_add(instance.cost(i)).unwrap());
        prop_assert_eq!(answer.cost, cost);
        let sum = answer.prices.iter().fold(Fraction::ZERO, |s, &p| s.checked_add(p).unwrap());
        let fr = frequency(&instance);
        prop_assert!(answer.cost <= times(fr, sum));
        let (opt, _) = naive::optimal_cover(&instance).unwrap();
        prop_assert!(sum <= opt);
        prop_assert!(answer.cost <= times(fr, opt));
    }
}

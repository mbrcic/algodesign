use super::*;
use crate::flows::{min_cost_flow, naive};
use crate::graphs::Digraph;
use proptest::prelude::*;

/// A network and its costs from arrows `(tail, head, capacity, cost)`.
fn priced(n: usize, arrows: &[(u32, u32, u64, i64)], s: u32, t: u32) -> (Network, Vec<i64>) {
    let ends: Vec<(u32, u32)> = arrows.iter().map(|&(a, b, _, _)| (a, b)).collect();
    let capacity = arrows.iter().map(|&(_, _, c, _)| c).collect();
    let cost = arrows.iter().map(|&(_, _, _, k)| k).collect();
    let net = Network::new(Digraph::new(n, &ends).unwrap(), capacity, s, t).unwrap();
    (net, cost)
}

/// s = 0, a = 1, b = 2, t = 3; capacities 3, 3, 3, 3, 4 and costs 4, 4, 2, 4, 3.
fn fresh() -> (Network, Vec<i64>) {
    priced(
        4,
        &[
            (0, 1, 3, 4),
            (0, 2, 3, 4),
            (1, 2, 3, 2),
            (1, 3, 3, 4),
            (2, 3, 4, 3),
        ],
        0,
        3,
    )
}

/// The Flow chapter's vehicles: the source 0; the flats Juan 1, Tomás 2, Anita 3, Daniel 4; the
/// van 5, the car 6; the sink 7.
fn vehicles() -> (Network, Vec<i64>) {
    priced(
        8,
        &[
            (0, 1, 1, 0),
            (0, 2, 1, 0),
            (0, 3, 1, 0),
            (0, 4, 1, 0),
            (1, 5, 1, 1),
            (1, 6, 1, 100),
            (2, 5, 1, 1),
            (2, 6, 1, 100),
            (3, 5, 1, 3),
            (3, 6, 1, 2),
            (4, 5, 1, 10),
            (4, 6, 1, 5),
            (5, 7, 3, 0),
            (6, 7, 1, 0),
        ],
        0,
        7,
    )
}

/// A flow's cost: each arrow's cost times its amount, summed.
fn cost_of(cost: &[i64], flow: &[u64]) -> i64 {
    cost.iter().zip(flow).map(|(&c, &x)| c * x as i64).sum()
}

#[test]
fn the_fresh_flow_meets_the_bound_29() {
    // Lean: FlowBound.lowerBound_le, FlowBound.flowCost_eq_iff
    let (net, cost) = fresh();
    let flow = [1, 3, 0, 1, 3];
    let b = flow_bound(&net, &cost, &[0, 4, 5, 8], 4, &flow).unwrap();
    assert_eq!(
        b,
        FlowBound {
            bound: 29,
            complementary_slackness: true
        }
    );
    assert_eq!(cost_of(&cost, &flow), 29);
}

#[test]
fn zero_potentials_bound_the_fresh_flow_by_0_only() {
    // Lean: FlowBound.flowCost_eq_iff
    let (net, cost) = fresh();
    let b = flow_bound(&net, &cost, &[0; 4], 4, &[1, 3, 0, 1, 3]).unwrap();
    assert_eq!(
        b,
        FlowBound {
            bound: 0,
            complementary_slackness: false
        }
    );
}

#[test]
fn the_vehicles_potentials_give_the_bound_10() {
    // Lean: FlowBound.minCostFlow_meets_lowerBound
    let (net, cost) = vehicles();
    let answer = min_cost_flow(&net, &cost, 4).unwrap();
    assert_eq!(answer.potentials, [0, 5, 5, 3, 0, 6, 5, 6]);
    let b = flow_bound(&net, &cost, &answer.potentials, 4, &answer.flow).unwrap();
    assert_eq!((b.bound, answer.cost), (10, 10));
    assert!(b.complementary_slackness);
}

#[test]
fn a_negative_cost_still_bounds() {
    // s → t directly at cost -2, or s → a → t at cost 1 + 1; two units, one per route.
    let (net, cost) = priced(3, &[(0, 2, 1, -2), (0, 1, 1, 1), (1, 2, 1, 1)], 0, 2);
    // Potentials s 0, a 1, t 2: reduced costs -4, 0, 0, so the bound is 2 · 2 - 4 = 0.
    let b = flow_bound(&net, &cost, &[0, 1, 2], 2, &[1, 1, 1]).unwrap();
    assert_eq!(
        b,
        FlowBound {
            bound: 0,
            complementary_slackness: true
        }
    );
    assert_eq!(cost_of(&cost, &[1, 1, 1]), 0);
}

#[test]
fn lengths_are_checked() {
    let (net, cost) = fresh();
    let flow = [1u64, 3, 0, 1, 3];
    let pi = [0, 4, 5, 8];
    let short = flow_bound(&net, &cost[..4], &pi, 4, &flow).unwrap_err();
    assert_eq!(
        short,
        LpError::Shape {
            what: "costs",
            index: 4
        }
    );
    assert_eq!(short.to_string(), "4 costs: one per arrow needed");
    let e = flow_bound(&net, &cost, &pi[..3], 4, &flow).unwrap_err();
    assert_eq!(e.to_string(), "3 potentials: one per vertex needed");
    let e = flow_bound(&net, &cost, &pi, 4, &flow[..2]).unwrap_err();
    assert_eq!(e.to_string(), "2 amounts: one per arrow needed");
}

#[test]
fn a_bound_past_i64_is_refused() {
    let (net, cost) = priced(2, &[(0, 1, u64::MAX, i64::MIN)], 0, 1);
    // u64::MAX · (i64::MAX - i64::MIN) does not fit an i128; with the arrow's term the bound is
    // -2^63 · u64::MAX, which does not fit an i64.
    let e = flow_bound(&net, &cost, &[i64::MIN, i64::MAX], u64::MAX, &[0]);
    assert_eq!(e, Err(LpError::TooLarge));
    // 2 · i64::MAX fits an i128 but not an i64.
    let e = flow_bound(&net, &[0], &[0, i64::MAX], 2, &[0]);
    assert_eq!(e, Err(LpError::TooLarge));
    // The reduced cost i64::MIN - i64::MAX times u64::MAX does not fit an i128, nor an i64.
    let e = flow_bound(&net, &cost, &[0, i64::MAX], 0, &[0]);
    assert_eq!(e, Err(LpError::TooLarge));
}

#[test]
fn a_bound_whose_terms_cancel_past_i128_is_answered() {
    // capacity = amount = 2^63 + 1, potentials at the i64 extremes: the first term,
    // amount · (2^64 - 1), does not fit an i128, and the arrow's term cancels it.
    let c = (1u64 << 63) + 1;
    let (net, cost) = priced(2, &[(0, 1, c, 0)], 0, 1);
    let b = flow_bound(&net, &cost, &[i64::MIN, i64::MAX], c, &[c]).unwrap();
    assert_eq!(
        b,
        FlowBound {
            bound: 0,
            complementary_slackness: true
        }
    );
}

/// A tiny priced network: few arrows of capacity up to 2, so trying every flow stays quick; costs
/// from `costs`.
fn tiny(costs: std::ops::Range<i64>) -> impl Strategy<Value = (Network, Vec<i64>, u64, Vec<i64>)> {
    (2usize..=5).prop_flat_map(move |n| {
        let m = n as u32;
        (
            prop::collection::vec((0..m, 0..m, 0u64..3, costs.clone()), 0..7),
            0..m,
            1..m,
            0u64..6,
            prop::collection::vec(-8i64..9, n),
        )
            .prop_map(move |(arrows, s, k, amount, pi)| {
                let (net, cost) = priced(n, &arrows, s, (s + k) % m);
                (net, cost, amount, pi)
            })
    })
}

/// A number at the ends of `i64`, near 0, or anywhere.
fn extreme() -> impl Strategy<Value = i64> {
    prop_oneof![
        Just(i64::MIN),
        Just(i64::MAX),
        (i64::MIN..i64::MIN + 3),
        (i64::MAX - 3..i64::MAX),
        -3i64..4,
        any::<i64>(),
    ]
}

/// A capacity or an amount at the ends of `u64`, near 0, near `2^63`, or anywhere.
fn extreme_u64() -> impl Strategy<Value = u64> {
    prop_oneof![
        Just(u64::MAX),
        0u64..4,
        ((1u64 << 63) - 2..(1u64 << 63) + 3),
        any::<u64>(),
    ]
}

proptest! {
    #[test]
    fn the_bound_is_exact_or_too_large_at_the_extremes(
        arrows in prop::collection::vec((0u32..3, 0u32..3, extreme_u64(), extreme()), 0..6),
        pi in prop::collection::vec(extreme(), 3),
        amount in extreme_u64(),
    ) {
        use num_bigint::BigInt;
        // Capacities leaving the source that add up past u64::MAX make no network.
        let ends: Vec<(u32, u32)> = arrows.iter().map(|&(a, b, _, _)| (a, b)).collect();
        let capacity: Vec<u64> = arrows.iter().map(|&(_, _, c, _)| c).collect();
        let net = Network::new(Digraph::new(3, &ends).unwrap(), capacity, 0, 2);
        prop_assume!(net.is_ok());
        let net = net.unwrap();
        let cost: Vec<i64> = arrows.iter().map(|&(_, _, _, k)| k).collect();
        let flow: Vec<u64> = (0..net.arrow_count()).map(|i| net.arrow_capacity(i)).collect();
        let mut exact = BigInt::from(amount) * (BigInt::from(pi[2]) - BigInt::from(pi[0]));
        for &(u, v, capacity, c) in &arrows {
            let reduced = BigInt::from(c) + BigInt::from(pi[u as usize]) - BigInt::from(pi[v as usize]);
            if reduced < BigInt::from(0) {
                exact += reduced * BigInt::from(capacity);
            }
        }
        match flow_bound(&net, &cost, &pi, amount, &flow) {
            Ok(b) => prop_assert_eq!(BigInt::from(b.bound), exact),
            Err(e) => {
                prop_assert_eq!(e, LpError::TooLarge);
                prop_assert!(i64::try_from(exact).is_err());
            }
        }
    }

    #[test]
    fn the_cheapest_flows_potentials_give_its_cost((net, cost, amount, _) in tiny(0..6)) {
        // Lean: FlowBound.minCostFlow_meets_lowerBound
        let answer = min_cost_flow(&net, &cost, amount).unwrap();
        let b = flow_bound(&net, &cost, &answer.potentials, answer.value, &answer.flow).unwrap();
        prop_assert_eq!(b.bound, answer.cost);
        prop_assert!(b.complementary_slackness);
    }

    #[test]
    fn any_potentials_bound_the_cheapest_cost((net, cost, amount, pi) in tiny(0..6)) {
        // Lean: FlowBound.lowerBound_le, FlowBound.flowCost_eq_iff
        let answer = min_cost_flow(&net, &cost, amount).unwrap();
        let b = flow_bound(&net, &cost, &pi, answer.value, &answer.flow).unwrap();
        prop_assert!(b.bound <= answer.cost);
        prop_assert_eq!(b.bound == answer.cost, b.complementary_slackness);
    }

    #[test]
    fn with_negative_costs_any_potentials_bound_every_flow(
        (net, cost, amount, pi) in tiny(-5..6)
    ) {
        // Lean: FlowBound.lowerBound_le
        if let Some(best) = naive::cheapest_cost(&net, &cost, amount) {
            let flow = vec![0u64; net.arrow_count()];
            let b = flow_bound(&net, &cost, &pi, amount, &flow).unwrap();
            prop_assert!(b.bound <= best);
        }
    }
}

#[test]
fn a_running_sum_past_i128_is_not_wrapped() {
    // s = 0, t = 1, a = 2: s → a and a → s at cost i64::MIN with capacity u64::MAX, a → t at cost
    // i64::MIN + 5 with capacity 2. With zero potentials the bound is -2^128 + 10, which does not
    // fit an i64; a wrapped sum would read 10, above the cost -2^64 + 5 of the flow s → a → t.
    let (net, cost) = priced(
        3,
        &[
            (0, 2, u64::MAX, i64::MIN),
            (2, 0, u64::MAX, i64::MIN),
            (2, 1, 2, i64::MIN + 5),
        ],
        0,
        1,
    );
    let e = flow_bound(&net, &cost, &[0, 0, 0], 1, &[0, 0, 0]);
    assert_eq!(e, Err(LpError::TooLarge));
}

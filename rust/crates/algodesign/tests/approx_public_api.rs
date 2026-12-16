// SPDX-License-Identifier: Apache-2.0
//! The approximation module driven from outside the crate, through its public API only, as a
//! reader's program would use it: cover the plaza and the small square by greedy, by LP rounding
//! and by primal-dual pricing, walk greedy one step at a time, run multiplicative weights round by
//! round, build tours of a metric, and pack a knapsack; and each method's refusals.

use std::error::Error;

use algodesign::approx::knapsack_fptas::knapsack_fptas;
use algodesign::approx::lp_rounding::trials_per_batch;
use algodesign::approx::matching::min_weight_matching;
use algodesign::approx::multiplicative_weights::State as Weights;
use algodesign::approx::primal_dual::{primal_dual_vertex_cover, WeightedGraph};
use algodesign::approx::set_cover::{State, Step};
use algodesign::approx::tour::{christofides, double_tree, two_opt, DistanceTable};
use algodesign::approx::{
    greedy_set_cover, greedy_set_cover_with_comparisons, hedge, lp_rounding, primal_dual_set_cover,
    randomized_rounding, solve_cover_lp, tuned_rate, ApproxError, Instance,
};
use algodesign::lp::Fraction;

/// Integers as fractions.
fn f(v: &[i64]) -> Vec<Fraction> {
    v.iter().map(|&k| Fraction::from(k)).collect()
}

/// The sum of some fractions.
fn sum(v: &[Fraction]) -> Result<Fraction, ApproxError> {
    v.iter().try_fold(Fraction::ZERO, |s, &x| {
        s.checked_add(x).ok_or(ApproxError::TooLarge)
    })
}

/// Streets 10, 12, 15, 20, 30, 60 as elements 0 to 5; set 0 the plaza zone, all six, at 61; sets
/// 1 to 6 the solo zones, one street each, at the street's number.
fn plaza() -> Result<Instance, ApproxError> {
    let mut sets = vec![(0..6).collect::<Vec<_>>()];
    sets.extend((0..6).map(|k| vec![k]));
    Instance::new(6, &sets, f(&[61, 10, 12, 15, 20, 30, 60]))
}

/// Three streets around a small square, and three zones of cost 1, each covering two.
fn square() -> Result<Instance, ApproxError> {
    Instance::new(3, &[vec![0, 1], vec![1, 2], vec![0, 2]], f(&[1, 1, 1]))
}

/// Three points: distances 3, 4 and 5.
fn triangle() -> Result<DistanceTable, ApproxError> {
    DistanceTable::new(&[vec![0, 3, 4], vec![3, 0, 5], vec![4, 5, 0]])
}

/// The four corners of a 1 by 2 rectangle.
fn rectangle() -> Result<DistanceTable, ApproxError> {
    DistanceTable::new(&[
        vec![0, 1, 3, 2],
        vec![1, 0, 2, 3],
        vec![3, 2, 0, 1],
        vec![2, 3, 1, 0],
    ])
}

#[test]
fn greedy_buys_every_solo_zone_at_the_plaza_and_rounding_the_plaza_zone(
) -> Result<(), Box<dyn Error>> {
    let plaza = plaza()?;
    // Each solo zone undercuts the plaza zone's current rate: 10 < 61/6, ..., 60 < 61/1.
    let greedy = greedy_set_cover(&plaza)?;
    assert_eq!(greedy.chosen, vec![1, 2, 3, 4, 5, 6]);
    assert_eq!(greedy.cost, Fraction::from(147));
    assert_eq!(sum(&greedy.prices)?, greedy.cost);
    // The plain loop gives the same cover.
    let (plain, compared) = greedy_set_cover_with_comparisons(&plaza)?;
    assert_eq!(plain, greedy);
    assert_eq!(compared, 7 + 6 + 5 + 4 + 3 + 2);
    // The LP takes the plaza zone alone, and threshold rounding buys it.
    let (x, lp_value) = solve_cover_lp(&plaza)?;
    assert_eq!(
        (x, lp_value),
        (f(&[1, 0, 0, 0, 0, 0, 0]), Fraction::from(61))
    );
    let rounded = lp_rounding(&plaza)?;
    assert_eq!(
        (rounded.chosen, rounded.cost),
        (vec![0], Fraction::from(61))
    );
    // Primal-dual pricing buys four solo zones, then the plaza zone; its prices sum to 61.
    let priced = primal_dual_set_cover(&plaza)?;
    assert_eq!(priced.chosen, vec![1, 2, 3, 4, 0]);
    assert_eq!(priced.prices, f(&[10, 12, 15, 20, 4, 0]));
    assert_eq!(
        (priced.cost, sum(&priced.prices)?),
        (Fraction::from(118), Fraction::from(61))
    );
    Ok(())
}

#[test]
fn the_small_square_rounds_to_all_three_zones_or_by_coins_to_two() -> Result<(), Box<dyn Error>> {
    let square = square()?;
    let half = Fraction::new(1, 2)?;
    let rounded = lp_rounding(&square)?;
    assert_eq!(
        (rounded.x, rounded.lp_value),
        (vec![half; 3], Fraction::new(3, 2)?)
    );
    assert_eq!(
        (rounded.chosen, rounded.cost),
        (vec![0, 1, 2], Fraction::from(3))
    );
    // Two trials a batch for three elements: e^2 ≥ 6 > e^1.
    assert_eq!(trials_per_batch(3), 2);
    let drawn = randomized_rounding(&square, 1)?;
    assert_eq!((drawn.chosen, drawn.cost), (vec![0, 1], Fraction::from(2)));
    // The same seed draws the same cover.
    assert_eq!(
        randomized_rounding(&square, 1)?,
        randomized_rounding(&square, 1)?
    );
    Ok(())
}

#[test]
fn a_reader_walks_greedy_and_checks_every_state() -> Result<(), Box<dyn Error>> {
    // Elements 0 to 3: {0, 1, 2} for 3 (1 per element), {2, 3} for 1 (1/2), {3} for 1 (1).
    let instance = Instance::new(4, &[vec![0, 1, 2], vec![2, 3], vec![3]], f(&[3, 1, 1]))?;
    let mut s = State::start(&instance)?;
    let mut steps = Vec::new();
    loop {
        let step = s.step()?;
        assert_eq!(s.check_valid()?, None);
        steps.push(step);
        if step == Step::Done {
            break;
        }
        assert!(steps.len() <= instance.m(), "more steps than sets");
    }
    assert_eq!(
        steps,
        vec![
            Step::Take {
                set: 1,
                compared: 3
            },
            Step::Take {
                set: 0,
                compared: 2
            },
            Step::Done
        ]
    );
    assert_eq!(s.chosen(), &[1, 0]);
    Ok(())
}

#[test]
fn the_cover_on_seven_elements_ties_to_the_lower_set() -> Result<(), Box<dyn Error>> {
    // The third step ties at 5 per element between set 0 and set 4.
    let sets = [
        vec![3, 6],
        vec![0, 1, 5],
        vec![0, 4, 5],
        vec![1, 2],
        vec![4, 5, 6],
    ];
    let cover = greedy_set_cover(&Instance::new(7, &sets, f(&[10, 11, 4, 8, 5]))?)?;
    assert_eq!(
        (cover.chosen, cover.cost),
        (vec![2, 3, 0], Fraction::from(22))
    );
    assert_eq!(cover.prices[0], Fraction::new(4, 3)?);
    Ok(())
}

#[test]
fn primal_dual_vertex_cover_takes_both_tight_endpoints() -> Result<(), Box<dyn Error>> {
    let g = WeightedGraph::new(f(&[5, 5]), &[(0, 1)])?;
    let answer = primal_dual_vertex_cover(&g)?;
    assert_eq!(answer.cover, vec![0, 1]);
    assert_eq!(
        (answer.prices, answer.weight),
        (f(&[5]), Fraction::from(10))
    );
    Ok(())
}

#[test]
fn multiplicative_weights_round_by_round_and_in_one_call() -> Result<(), Box<dyn Error>> {
    let costs = [
        vec![0.0, 1.0, -1.0],
        vec![1.0, -1.0, 0.0],
        vec![-1.0, 0.0, 1.0],
    ];
    let eta = 2f64.ln();
    let run = hedge(&costs, eta)?;
    // Expected costs 0, 1/7 and 3/7.
    assert!((run.total - 4.0 / 7.0).abs() < 1e-12);
    let mut s = Weights::start(3, eta)?;
    assert_eq!(s.distribution(), &[1.0 / 3.0; 3]);
    for (round, row) in costs.iter().enumerate() {
        assert_eq!(s.distribution(), run.distributions[round].as_slice());
        let expected = s.round(row)?;
        assert_eq!(expected, run.expected[round]);
        assert_eq!(s.check_valid(), None);
    }
    assert_eq!(s.past_costs(), &[0.0, 0.0, 0.0]);
    assert!((tuned_rate(4, 100) - (4f64.ln() / 100.0).sqrt()).abs() < 1e-15);
    Ok(())
}

#[test]
fn tours_of_a_small_metric() -> Result<(), Box<dyn Error>> {
    let d = triangle()?;
    assert!(d.is_metric());
    let twice = double_tree(&d);
    assert_eq!(twice.tree, vec![(0, 1), (0, 2)]);
    assert_eq!(twice.walk, vec![0, 1, 0, 2, 0]);
    assert_eq!((twice.tour, twice.cost), (vec![0, 1, 2, 0], 12));
    let c = christofides(&d);
    assert_eq!(c.matching, vec![(1, 2)]);
    assert_eq!((c.tour, c.cost), (vec![0, 1, 2, 0], 12));
    let r = rectangle()?;
    assert_eq!(
        min_weight_matching(&r, &[0, 1, 2, 3]),
        (2, vec![(0, 1), (2, 3)])
    );
    // The crossing tour uncrosses in one move.
    let t = two_opt(&r, &[0, 2, 1, 3, 0])?;
    assert_eq!(
        (t.tour, t.moves, t.cost),
        (vec![0, 1, 2, 3, 0], vec![(0, 2, 4)], 6)
    );
    Ok(())
}

#[test]
fn the_fptas_drops_the_heavy_item_and_packs_within_one_half() -> Result<(), Box<dyn Error>> {
    // Item 4 is too heavy; K = 1/2 · 56 / 4 = 7; the table keeps items 0, 1, 2 (value 81).
    let p = knapsack_fptas(
        &f(&[11, 56, 14, 16, 77]),
        &f(&[2, 3, 4, 5, 14]),
        Fraction::from(10),
        Fraction::new(1, 2)?,
    )?;
    assert_eq!(
        (p.items, p.value, p.weight),
        (vec![0, 1, 2], Fraction::from(81), Fraction::from(9))
    );
    assert_eq!(p.scale, Fraction::from(7));
    Ok(())
}

#[test]
fn each_method_refuses_what_is_not_its_input() -> Result<(), Box<dyn Error>> {
    let one = f(&[1]);
    assert_eq!(
        Instance::new(2, &[vec![0]], f(&[1, 1])),
        Err(ApproxError::Costs { sets: 1, costs: 2 })
    );
    assert_eq!(
        Instance::new(2, &[vec![0, 5]], one.clone()),
        Err(ApproxError::Element { set: 0, element: 5 })
    );
    let uncovered = Instance::new(3, &[vec![0, 1]], one.clone())?;
    assert_eq!(
        greedy_set_cover(&uncovered),
        Err(ApproxError::Uncovered { element: 2 })
    );
    assert_eq!(
        lp_rounding(&uncovered),
        Err(ApproxError::Uncovered { element: 2 })
    );
    let negative = Instance::new(1, &[vec![0]], f(&[-1]))?;
    assert_eq!(
        solve_cover_lp(&negative),
        Err(ApproxError::NegativeCost { set: 0 })
    );
    assert_eq!(
        WeightedGraph::new(f(&[1, 1]), &[(0, 2)]),
        Err(ApproxError::Vertex { edge: 0, vertex: 2 })
    );
    assert_eq!(
        hedge(&[vec![0.0, 2.0]], 1.0),
        Err(ApproxError::CostOutOfRange { option: 1 })
    );
    assert_eq!(hedge(&[vec![0.0]], f64::NAN), Err(ApproxError::Rate));
    let mut s = Weights::start(2, 1.0)?;
    assert_eq!(
        s.round(&[0.0]),
        Err(ApproxError::CostCount {
            options: 2,
            costs: 1
        })
    );
    assert_eq!(DistanceTable::new(&[]), Err(ApproxError::NoPoints));
    assert_eq!(
        DistanceTable::new(&[vec![0, 1, 2], vec![1, 0, 3], vec![2]]),
        Err(ApproxError::DistanceTable { row: 2, col: 1 })
    );
    assert_eq!(
        two_opt(&triangle()?, &[0, 1, 2]),
        Err(ApproxError::NotATour)
    );
    assert_eq!(
        knapsack_fptas(&one, &[], Fraction::from(1), Fraction::from(1)),
        Err(ApproxError::Items {
            values: 1,
            weights: 0
        })
    );
    assert_eq!(
        knapsack_fptas(&f(&[-1]), &one, Fraction::from(1), Fraction::from(1)),
        Err(ApproxError::Negative)
    );
    assert_eq!(
        knapsack_fptas(&one, &one, Fraction::from(1), Fraction::ZERO),
        Err(ApproxError::Epsilon)
    );
    let tiny = Fraction::new(1, 1 << 40)?;
    assert_eq!(
        knapsack_fptas(&f(&[5, 7]), &f(&[1, 1]), Fraction::from(2), tiny),
        Err(ApproxError::TooLarge)
    );
    assert_eq!(
        ApproxError::Uncovered { element: 2 }.to_string(),
        "element 2 lies in no set, so no cover exists"
    );
    Ok(())
}

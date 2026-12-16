use super::*;
use crate::lp::duality::{check, check_farkas, check_ray, Certificate, Verdict};
use crate::lp::naive;
use crate::lp::simplex::{simplex, Outcome as BoxOutcome};
use crate::rng::SplitMix64;
use proptest::prelude::*;

/// Integers as fractions.
fn f(v: &[i64]) -> Vec<Fraction> {
    v.iter().map(|&k| Fraction::from(k)).collect()
}

/// Fractions from their text, `"1/2"`.
fn t(v: &[&str]) -> Vec<Fraction> {
    v.iter().map(|s| s.parse().unwrap()).collect()
}

/// The problem with integer rows, right-hand sides and objective.
fn problem(rows: &[&[i64]], b: &[i64], c: &[i64]) -> Problem {
    let rows: Vec<Vec<Fraction>> = rows.iter().map(|r| f(r)).collect();
    Problem::new(&rows, f(b), f(c)).unwrap()
}

/// The chapter's roastery: maximize 7a + 6b subject to 2a + b ≤ 8, 3a + 4b ≤ 17.
fn roastery() -> Problem {
    problem(&[&[2, 1], &[3, 4]], &[8, 17], &[7, 6])
}

/// The roastery with one more constraint, `row · x ≤ rhs`.
fn roastery_and(row: &[i64], rhs: Fraction) -> Problem {
    let rows = [f(&[2, 1]), f(&[3, 4]), f(row)];
    Problem::new(
        &rows,
        vec![Fraction::from(8), Fraction::from(17), rhs],
        f(&[7, 6]),
    )
    .unwrap()
}

/// The number of bases, `C(n + m, m)`.
fn bases(p: &Problem) -> usize {
    let (m, n) = (p.m(), p.n());
    (1..=m).fold(1usize, |acc, i| acc * (n + i) / i)
}

/// `a + b · c`, for the small numbers of the tests.
fn add_mul(a: Fraction, b: Fraction, c: Fraction) -> Fraction {
    a.checked_add(b.checked_mul(c).unwrap()).unwrap()
}

/// Whether the tableau is equivalent to the problem: every row is the starting tableau's
/// constraint rows weighted by the row's entries under the slack columns, the objective row adding
/// the starting objective row once; and each basic column is the unit column of its row.
fn sound(t: &Tableau, p: &Problem) -> bool {
    let start = Tableau::start(p).unwrap();
    let (m, n, w) = (t.m, t.n, t.width());
    let equivalent = (0..=m).all(|r| {
        (0..=w).all(|k| {
            let base = if r == 0 {
                start.value(0, k)
            } else {
                Fraction::ZERO
            };
            let sum = (0..m).fold(base, |s, i| {
                add_mul(s, t.value(r, n + i), start.value(i + 1, k))
            });
            t.value(r, k) == sum
        })
    });
    let unit = t
        .basis
        .iter()
        .enumerate()
        .all(|(i, &v)| (0..=m).all(|r| t.value(r, v) == Fraction::from(i64::from(r == i + 1))));
    equivalent && unit
}

/// How a run ended, for the counts of the sweep.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
enum Exit {
    Optimal,
    /// A primal pivot's column with no positive entry.
    UnboundedPrimal,
    /// A dual pivot's row with no negative entry.
    InfeasibleDual,
    /// A criss-cross pivot's row with no negative entry.
    InfeasibleCrissCross,
}

/// A run one step at a time, every tableau checked: equivalent to the problem, and once every
/// right-hand side (or, after the criss-cross pivots, every objective-row entry) is non-negative,
/// so it stays. More pivots than twice the bases fails the test instead of hanging.
fn run(p: &Problem) -> Result<(Outcome, Trace, Exit), LpError> {
    let mut r = Run::start(p)?;
    let cap = 2 * bases(p);
    let (mut primal, mut dual) = (false, false);
    loop {
        assert!(sound(&r.t, p), "the tableau after {:?}", r.trace.rules());
        let now_primal = r.t.lowest_negative_row().is_none();
        let now_dual = r.t.lowest_negative_column().is_none() && !r.crossing;
        assert!(!primal || now_primal, "a primal feasible tableau lost it");
        assert!(!dual || now_dual, "a dual feasible tableau lost it");
        (primal, dual) = (now_primal, now_dual);
        let crossing = !now_primal && (r.crossing || r.t.lowest_negative_column().is_some());
        if let Some(outcome) = r.step()? {
            let exit = match &outcome {
                Outcome::Optimal { .. } => Exit::Optimal,
                Outcome::Unbounded { .. } => Exit::UnboundedPrimal,
                Outcome::Infeasible { .. } if crossing => Exit::InfeasibleCrissCross,
                Outcome::Infeasible { .. } => Exit::InfeasibleDual,
            };
            return Ok((outcome, r.trace, exit));
        }
        assert!(r.trace.pivots() <= cap, "more pivots than twice the bases");
    }
}

/// Every certificate checked: an optimum by [`check`] and the vertex oracle, a ray by
/// [`check_ray`] and [`naive::ray_unbounded`], Farkas weights by [`check_farkas`] and
/// [`naive::farkas`]; and the kind of answer the oracle's: no vertex means infeasible, a vertex
/// but no dual vertex means unbounded.
fn certified(p: &Problem, outcome: &Outcome) {
    let feasible = !naive::vertices(p).is_empty();
    let dual_feasible = !naive::vertices(&naive::dual(p)).is_empty();
    match outcome {
        Outcome::Optimal { x, y, value, .. } => {
            assert!(feasible && dual_feasible);
            assert_eq!(naive::value(p, x), *value);
            assert_eq!(Some(*value), naive::best_value(p));
            let certificate = Certificate::new(p, x.clone(), y.clone()).unwrap();
            assert_eq!(check(&certificate), Ok(Verdict::Pass));
        }
        Outcome::Unbounded { x, ray } => {
            assert!(feasible && !dual_feasible);
            assert_eq!(check_ray(p, x, ray), Ok(true));
            assert!(naive::ray_unbounded(p, x, ray));
        }
        Outcome::Infeasible { y } => {
            assert!(!feasible);
            assert_eq!(check_farkas(p, y), Ok(true));
            assert!(naive::farkas(p, y));
        }
    }
}

// -- The chapter's problems ---------------------------------------------------------------------

#[test]
fn the_roastery_is_the_box_simplexs_run() {
    let p = roastery();
    let (outcome, trace, _) = run(&p).unwrap();
    assert_eq!(trace.rules(), [Rule::Primal, Rule::Primal]);
    let Ok(BoxOutcome::Optimal { x, y, value, basis }) = simplex(&p) else {
        panic!("optimal")
    };
    assert_eq!(outcome, Outcome::Optimal { x, y, value, basis });
    certified(&p, &outcome);
}

#[test]
fn the_wholesalers_order_ends_at_three_and_a_half_one() {
    // At the origin the order a ≥ 3.5 is broken and the objective row has negative entries, so
    // the run starts with criss-cross: the order's slack leaves and a enters, and one primal pivot
    // reaches the optimum of the chapter's dual pivot.
    let p = roastery_and(&[-1, 0], "-7/2".parse().unwrap());
    let (outcome, trace, exit) = run(&p).unwrap();
    assert_eq!(trace.rules(), [Rule::CrissCross, Rule::Primal]);
    assert_eq!(exit, Exit::Optimal);
    let Outcome::Optimal { x, y, value, basis } = &outcome else {
        panic!("optimal")
    };
    assert_eq!(
        (x, y, *value, basis),
        (
            &t(&["7/2", "1"]),
            &f(&[6, 0, 5]),
            "61/2".parse().unwrap(),
            &vec![1, 3, 0]
        )
    );
    certified(&p, &outcome);
}

#[test]
fn the_monday_order_takes_one_criss_cross_pivot_then_two_primal() {
    // a ≥ 2: the order's slack s3 leaves and a enters, at (2, 0), the objective row carried along
    // as z - 6 x2 - 7 s3 = 14; two primal pivots then reach (3, 2) with z = 33.
    let p = roastery_and(&[-1, 0], Fraction::from(-2));
    let mut r = Run::start(&p).unwrap();
    assert_eq!(r.step().unwrap(), None);
    assert_eq!(r.trace.rules(), [Rule::CrissCross]);
    assert_eq!(
        (r.t.point(), r.t.basis.clone()),
        (f(&[2, 0]), vec![2, 3, 0])
    );
    let row: Vec<Fraction> = (0..6).map(|k| r.t.value(0, k)).collect();
    assert_eq!(row, f(&[0, -6, 0, 0, -7, 14]));
    let (outcome, trace, exit) = run(&p).unwrap();
    assert_eq!(
        trace.rules(),
        [Rule::CrissCross, Rule::Primal, Rule::Primal]
    );
    assert_eq!(exit, Exit::Optimal);
    let Outcome::Optimal { x, value, .. } = &outcome else {
        panic!("optimal")
    };
    assert_eq!((x, *value), (&f(&[3, 2]), Fraction::from(33)));
    certified(&p, &outcome);
}

#[test]
fn an_order_of_five_ends_at_the_chapters_row() {
    // a ≥ 5: one criss-cross pivot lets a in for the order's slack, and the first bean's row reads
    // x2 + s1 + 2 s3 = -2, with no negative entry: the weights (1, 0, 2).
    let p = roastery_and(&[-1, 0], Fraction::from(-5));
    let (outcome, trace, exit) = run(&p).unwrap();
    assert_eq!(trace.rules(), [Rule::CrissCross]);
    assert_eq!(exit, Exit::InfeasibleCrissCross);
    assert_eq!(outcome, Outcome::Infeasible { y: f(&[1, 0, 2]) });
    certified(&p, &outcome);
}

#[test]
fn six_batches_in_all_are_proved_infeasible() {
    // a + b ≥ 6: the beans allow at most 5. Two criss-cross pivots find the weights (1, 1, 5).
    let p = roastery_and(&[-1, -1], Fraction::from(-6));
    let (outcome, trace, _) = run(&p).unwrap();
    assert_eq!(outcome, Outcome::Infeasible { y: f(&[1, 1, 5]) });
    assert_eq!(trace.rules(), [Rule::CrissCross, Rule::CrissCross]);
    certified(&p, &outcome);
}

#[test]
fn the_criss_cross_pivots_go_on_until_every_right_hand_side_is_non_negative() {
    // maximize a - 4b subject to 2a - 2b ≤ -4 and -2a + b ≤ 0. After the first criss-cross pivot
    // the objective row has no negative entry while a right-hand side is still negative; the
    // criss-cross pivots do not consult the objective row, so the next pivot is criss-cross too,
    // not a dual pivot.
    let p = problem(&[&[2, -2], &[-2, 1]], &[-4, 0], &[1, -4]);
    let mut r = Run::start(&p).unwrap();
    assert_eq!(r.step().unwrap(), None);
    assert!(r.t.lowest_negative_column().is_none() && r.t.lowest_negative_row().is_some());
    let (outcome, trace, exit) = run(&p).unwrap();
    assert_eq!(trace.rules(), [Rule::CrissCross, Rule::CrissCross]);
    assert_eq!(exit, Exit::Optimal);
    assert_eq!(
        outcome,
        Outcome::Optimal {
            x: f(&[2, 4]),
            y: t(&["7/2", "3"]),
            value: Fraction::from(-14),
            basis: vec![1, 0]
        }
    );
    certified(&p, &outcome);
}

#[test]
fn the_roasterys_dual_is_solved_by_dual_pivots() {
    // The dual of the roastery in standard form: maximize -8y1 - 17y2 subject to -2y1 - 3y2 ≤ -7,
    // -y1 - 4y2 ≤ -6. The objective row starts non-negative, so every pivot is a dual pivot.
    let p = naive::dual(&roastery());
    let (outcome, trace, _) = run(&p).unwrap();
    assert_eq!(trace.rules(), [Rule::Dual, Rule::Dual]);
    let Outcome::Optimal { x, y, value, .. } = &outcome else {
        panic!("optimal")
    };
    assert_eq!(
        (x, y, *value),
        (&f(&[2, 1]), &f(&[3, 2]), Fraction::from(-33))
    );
    certified(&p, &outcome);
}

#[test]
fn a_column_with_no_positive_entry_in_a_primal_pivot_gives_a_ray() {
    // maximize a + b subject to a - b ≤ 1, as the box simplex finds it.
    let p = problem(&[&[1, -1]], &[1], &[1, 1]);
    let (outcome, trace, exit) = run(&p).unwrap();
    assert_eq!(
        (trace.rules(), exit),
        (&[Rule::Primal][..], Exit::UnboundedPrimal)
    );
    assert_eq!(
        outcome,
        Outcome::Unbounded {
            x: f(&[1, 0]),
            ray: f(&[1, 1])
        }
    );
    certified(&p, &outcome);
}

#[test]
fn a_criss_cross_pivot_then_a_ray() {
    // maximize a subject to -a ≤ -1: the criss-cross pivot lets a in at a = 1, and a's slack's
    // column then has no positive entry: a ray.
    let p = problem(&[&[-1]], &[-1], &[1]);
    let (outcome, trace, exit) = run(&p).unwrap();
    assert_eq!(trace.rules(), [Rule::CrissCross]);
    assert_eq!(exit, Exit::UnboundedPrimal);
    assert_eq!(
        outcome,
        Outcome::Unbounded {
            x: f(&[1]),
            ray: f(&[1])
        }
    );
    certified(&p, &outcome);
}

#[test]
fn a_criss_cross_row_can_prove_infeasibility() {
    // maximize a subject to b ≥ 1 and b ≤ 0: b enters, and the second row reads s1 + s2 = -1 with
    // no negative entry.
    let p = problem(&[&[0, -1], &[0, 1]], &[-1, 0], &[1, 0]);
    let (outcome, trace, exit) = run(&p).unwrap();
    assert_eq!(trace.rules(), [Rule::CrissCross]);
    assert_eq!(exit, Exit::InfeasibleCrissCross);
    assert_eq!(outcome, Outcome::Infeasible { y: f(&[1, 1]) });
    certified(&p, &outcome);
}

#[test]
fn no_variables_or_no_constraints() {
    // No variables: a negative right-hand side is its own proof, the weight 1 on its row.
    let none: [&[i64]; 2] = [&[], &[]];
    let p = problem(&none, &[3, -1], &[]);
    assert_eq!(solve(&p), Ok(Outcome::Infeasible { y: f(&[0, 1]) }));
    certified(&p, &solve(&p).unwrap());
    let p = problem(&none, &[3, 0], &[]);
    certified(&p, &solve(&p).unwrap());
    // No constraints: unbounded along the first variable with a positive coefficient, or optimal
    // at the origin.
    let p = problem(&[], &[], &[-1, 2]);
    assert_eq!(
        solve(&p),
        Ok(Outcome::Unbounded {
            x: f(&[0, 0]),
            ray: f(&[0, 1])
        })
    );
    let p = problem(&[], &[], &[-1, 0]);
    certified(&p, &solve(&p).unwrap());
}

#[test]
fn a_quotient_too_large_is_reported_not_wrapped() {
    // -a/K ≤ -K with K about 2^126: the dual pivot divides -K by -1/K.
    let k = i128::MAX / 2;
    let row = vec![Fraction::new(-1, k).unwrap()];
    let p = Problem::new(&[row], vec![Fraction::new(-k, 1).unwrap()], f(&[-1])).unwrap();
    assert_eq!(solve(&p), Err(LpError::TooLarge));
}

// -- The rules choose by variable index, never by row --------------------------------------------

/// A tableau of one objective row and three constraint rows over two decision variables and
/// three slacks, with the basis given: the rows need not be equivalent to a problem here.
fn tableau(basis: Vec<usize>, rows: &[&[i64]]) -> Tableau {
    Tableau {
        n: 2,
        m: 3,
        cells: rows
            .iter()
            .flat_map(|r| r.iter().map(|&k| i128::from(k)))
            .collect(),
        den: 1,
        scale: Scale::none(),
        basis,
    }
}

#[test]
fn the_lowest_basic_variable_leaves_not_the_first_row() {
    // Rows 1 and 3 have negative values; row 3's basic variable, x1 (variable 0), is lower than
    // row 1's, s1 (variable 2).
    let tab = tableau(
        vec![2, 3, 0],
        &[
            &[0, 1, 0, 0, 1, 0],
            &[0, -1, 1, 0, 1, -2],
            &[0, 1, 0, 1, 0, 4],
            &[1, -1, 0, 0, 1, -1],
        ],
    );
    assert_eq!(tab.lowest_negative_row(), Some(2));
    assert_eq!(tab.primal_leaving(1), Some(1));
}

#[test]
fn a_tie_in_the_dual_ratio_goes_to_the_lowest_index() {
    // Row 1: x2 and s3 tie at ratio 1; x2 (variable 1) enters.
    let tab = tableau(
        vec![2, 3, 0],
        &[
            &[0, 2, 0, 0, 1, 0],
            &[0, -2, 1, 0, -1, -2],
            &[0, 1, 0, 1, 0, 4],
            &[1, 1, 0, 0, 1, 1],
        ],
    );
    assert_eq!(tab.dual_entering(0), Some(1));
    assert_eq!(tab.lowest_negative_in_row(0), Some(1));
}

#[test]
fn a_tie_in_the_primal_ratio_goes_to_the_lowest_basic_variable() {
    // Column x2: rows 1 (s1, ratio 2) and 3 (x1, ratio 2) tie; x1's row leaves.
    let tab = tableau(
        vec![2, 3, 0],
        &[
            &[0, -1, 0, 0, 1, 0],
            &[0, 1, 1, 0, 0, 2],
            &[0, -1, 0, 1, 0, 4],
            &[1, 2, 0, 0, 1, 4],
        ],
    );
    assert_eq!(tab.primal_leaving(1), Some(2));
}

// -- Degenerate problems -------------------------------------------------------------------------

/// The LP on which ties by row position cycle (the box simplex's tests).
fn row_tie_cycler() -> Problem {
    problem(
        &[
            &[-2, 4, 3, 0, -3],
            &[-4, 0, -1, 1, -2],
            &[-1, 2, 4, 1, -2],
            &[3, 4, 0, -3, 3],
        ],
        &[0, 0, 0, 2],
        &[0, 0, 2, -1, 1],
    )
}

/// Vanderbei's example on which the largest coefficient cycles (*Linear Programming*, 5th ed.,
/// pp. 29–30).
fn largest_coefficient_cycler() -> Problem {
    let rows = [
        t(&["1/2", "-7/2", "-2", "4"]),
        t(&["1/2", "-1", "-1/2", "1/2"]),
        f(&[1, 0, 0, 0]),
    ];
    Problem::new(&rows, f(&[0, 0, 1]), f(&[1, -2, 0, -2])).unwrap()
}

#[test]
fn the_cyclers_and_their_duals_finish() {
    // The cyclers start primal feasible; their duals start dual feasible and degenerate.
    for p in [row_tie_cycler(), largest_coefficient_cycler()] {
        for q in [naive::dual(&p), p] {
            let (outcome, _, _) = run(&q).unwrap();
            certified(&q, &outcome);
        }
    }
}

// -- Random problems -----------------------------------------------------------------------------

/// A random problem of 0 to 4 constraints and 0 to 4 variables, every entry a half of a small
/// integer of either sign.
fn lp() -> impl Strategy<Value = Problem> {
    (0usize..=4, 0usize..=4).prop_flat_map(|(m, n)| {
        let half = |lo: i64, hi: i64| (lo..=hi).prop_map(|k| Fraction::new(k.into(), 2).unwrap());
        (
            prop::collection::vec(prop::collection::vec(half(-6, 6), n), m),
            prop::collection::vec(half(-8, 8), m),
            prop::collection::vec(half(-6, 6), n),
        )
            .prop_map(|(rows, b, c)| Problem::new(&rows, b, c).unwrap())
    })
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(512))]

    #[test]
    fn every_answer_is_certified_and_the_oracles(p in lp()) {
        let (outcome, trace, _) = run(&p).unwrap();
        certified(&p, &outcome);
        prop_assert_eq!(solve_with_trace(&p), Ok((outcome, trace)));
    }
}

/// The sweep's problem number `k`: 0 to 4 constraints and variables, coefficients in -3..=3,
/// right-hand sides and objective coefficients in -4..=4, from SplitMix64 seeded with `k`. The
/// Python's sweep draws the same problems.
fn sweep_problem(k: u64) -> Problem {
    let mut r = SplitMix64::new(k);
    let mut draw = |lo: i64, hi: i64| {
        let span = (hi - lo + 1) as u64;
        Fraction::from(lo + (r.next_u64() % span) as i64)
    };
    let (m, n) = (draw(0, 4).num() as usize, draw(0, 4).num() as usize);
    let rows: Vec<Vec<Fraction>> = (0..m)
        .map(|_| (0..n).map(|_| draw(-3, 3)).collect())
        .collect();
    let b = (0..m).map(|_| draw(-4, 4)).collect();
    let c = (0..n).map(|_| draw(-4, 4)).collect();
    Problem::new(&rows, b, c).unwrap()
}

/// The sweep's size.
const SWEEP: u64 = 4000;

#[test]
fn the_sweep_reaches_every_exit_and_counts_every_rule() {
    // Every way out is reached, and the counts are the Python's to the last pivot: the same
    // problems, the same answers, the same rules. The digest folds each problem's way out and
    // the rule of each of its pivots, in order, into 64-bit FNV-1a, so the Python's equal digest
    // means the same path on every problem, not only the same totals.
    let mut exits = std::collections::BTreeMap::new();
    let mut rules = [0usize; 3];
    let mut digest: u64 = 0xcbf2_9ce4_8422_2325;
    let mut fold = |c: u64| digest = (digest ^ c).wrapping_mul(0x0100_0000_01b3);
    let order = [Rule::Primal, Rule::Dual, Rule::CrissCross];
    for k in 0..SWEEP {
        let p = sweep_problem(k);
        let (outcome, trace, exit) = run(&p).unwrap();
        certified(&p, &outcome);
        fold(255);
        fold(exit as u64);
        for rule in trace.rules() {
            fold(order.iter().position(|r| r == rule).unwrap() as u64);
        }
        *exits.entry(exit).or_insert(0usize) += 1;
        for (count, rule) in rules.iter_mut().zip(order) {
            *count += trace.count(rule);
        }
    }
    let exits: Vec<(Exit, usize)> = exits.into_iter().collect();
    assert_eq!(
        exits,
        [
            (Exit::Optimal, 1270),
            (Exit::UnboundedPrimal, 1299),
            (Exit::InfeasibleDual, 825),
            (Exit::InfeasibleCrissCross, 606),
        ]
    );
    assert_eq!(rules, [765, 428, 1430]);
    assert_eq!(digest, 2_104_384_431_055_916_900);
}

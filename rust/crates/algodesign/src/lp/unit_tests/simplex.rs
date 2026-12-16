use super::*;
use crate::lp::duality::{check, Certificate, Verdict};
use crate::lp::naive;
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

/// The number of bases, `C(n + m, m)`: Bland's rule never visits one twice, so no run pivots
/// more often than this.
fn bases(p: &Problem) -> usize {
    let (m, n) = (p.m(), p.n());
    (1..=m).fold(1usize, |acc, i| acc * (n + i) / i)
}

/// A run of the method through `start` and `step`: every state from the start on, the steps,
/// and the outcome.
struct Run<'a> {
    states: Vec<State<'a>>,
    steps: Vec<Step>,
    outcome: Outcome,
}

/// Runs the method one step at a time, checking every state, and fails the test if it pivots
/// more often than there are bases: a run that cycles fails instead of hanging.
fn run(p: &Problem) -> Result<Run<'_>, LpError> {
    let mut s = match State::start(p) {
        Ok(s) => s,
        Err(rows) => {
            return Ok(Run {
                states: Vec::new(),
                steps: Vec::new(),
                outcome: Outcome::InfeasibleOrigin { rows },
            })
        }
    };
    let mut states = vec![s.clone()];
    let mut steps = Vec::new();
    assert_eq!(s.check_valid(), Ok(None), "the start");
    loop {
        let step = s.step()?;
        steps.push(step);
        match step {
            Step::Optimal => {
                let outcome = Outcome::Optimal {
                    x: s.point(),
                    y: s.prices(),
                    value: s.value(),
                    basis: s.basis().to_vec(),
                };
                return Ok(Run {
                    states,
                    steps,
                    outcome,
                });
            }
            Step::Unbounded { entering } => {
                let outcome = Outcome::Unbounded {
                    x: s.point(),
                    ray: s.ray(entering),
                };
                return Ok(Run {
                    states,
                    steps,
                    outcome,
                });
            }
            Step::Pivot { .. } => {
                assert_eq!(s.check_valid(), Ok(None), "after pivot {}", steps.len());
                states.push(s.clone());
                assert!(
                    steps.len() <= bases(p),
                    "more pivots than bases: the run cycles"
                );
            }
        }
    }
}

/// The (entering, leaving) pair of every pivot of a run.
fn pivots(r: &Run<'_>) -> Vec<(usize, usize)> {
    r.steps
        .iter()
        .filter_map(|s| match *s {
            Step::Pivot { entering, leaving } => Some((entering, leaving)),
            _ => None,
        })
        .collect()
}

/// The tableau of a state, row by row.
fn tableau(s: &State<'_>) -> Vec<Vec<Fraction>> {
    (0..=s.problem().m()).map(|r| s.row(r)).collect()
}

/// A state's tableau, flat, as fractions: the parts `State::from_parts` takes.
fn cells(s: &State<'_>) -> Vec<Fraction> {
    (0..s.tableau.len()).map(|k| s.cell(k)).collect()
}

/// A tableau from rows of fraction texts.
fn rows(v: &[&[&str]]) -> Vec<Vec<Fraction>> {
    v.iter().map(|r| t(r)).collect()
}

// -- The traced cases --------------------------------------------------------------------------

/// The roastery: maximize 7a + 6b subject to 2a + b ≤ 8, 3a + 4b ≤ 17.
fn roastery() -> Problem {
    problem(&[&[2, 1], &[3, 4]], &[8, 17], &[7, 6])
}

#[test]
fn the_roastery_pivots_twice_to_three_two() {
    // The chapter's main trace, every tableau.
    let p = roastery();
    let r = run(&p).unwrap();
    assert_eq!(pivots(&r), [(0, 2), (1, 3)]);
    let tableaus: Vec<_> = r.states.iter().map(tableau).collect();
    assert_eq!(
        tableaus,
        [
            rows(&[
                &["-7", "-6", "0", "0", "0"],
                &["2", "1", "1", "0", "8"],
                &["3", "4", "0", "1", "17"]
            ]),
            rows(&[
                &["0", "-5/2", "7/2", "0", "28"],
                &["1", "1/2", "1/2", "0", "4"],
                &["0", "5/2", "-3/2", "1", "5"],
            ]),
            rows(&[
                &["0", "0", "2", "1", "33"],
                &["1", "0", "4/5", "-1/5", "3"],
                &["0", "1", "-3/5", "2/5", "2"],
            ]),
        ]
    );
    let bases: Vec<_> = r.states.iter().map(|s| s.basis().to_vec()).collect();
    assert_eq!(bases, [vec![2, 3], vec![0, 3], vec![0, 1]]);
    let points: Vec<_> = r.states.iter().map(State::point).collect();
    assert_eq!(points, [f(&[0, 0]), f(&[4, 0]), f(&[3, 2])]);
    assert_eq!(
        r.outcome,
        Outcome::Optimal {
            x: f(&[3, 2]),
            y: f(&[2, 1]),
            value: Fraction::from(33),
            basis: vec![0, 1],
        }
    );
}

#[test]
fn the_roasters_hours_tie_leaves_s2_and_keeps_s3_basic_at_zero() {
    // The chapter's tie case: a + b ≤ 5 added, all three constraints tight at (3, 2).
    let p = problem(&[&[2, 1], &[3, 4], &[1, 1]], &[8, 17, 5], &[7, 6]);
    let r = run(&p).unwrap();
    assert_eq!(pivots(&r), [(0, 2), (1, 3)]);
    assert_eq!(r.states[1].row(3), t(&["0", "1/2", "-1/2", "0", "1", "1"]));
    assert_eq!(
        tableau(&r.states[2]),
        rows(&[
            &["0", "0", "2", "1", "0", "33"],
            &["1", "0", "4/5", "-1/5", "0", "3"],
            &["0", "1", "-3/5", "2/5", "0", "2"],
            &["0", "0", "-1/5", "-1/5", "1", "0"],
        ])
    );
    assert_eq!(r.states[2].basis(), [0, 1, 4]);
    let Outcome::Optimal { x, y, .. } = r.outcome else {
        panic!("{:?}", r.outcome)
    };
    assert_eq!((x, y), (f(&[3, 2]), f(&[2, 1, 0])));
}

#[test]
fn the_pilot_trace_ties_s2_with_x1_and_x1_leaves() {
    // pilot-s4-simplex: maximize x1 + 6x2 subject to 2x1 ≤ 9, x1 + 2x2 ≤ 6, x1 + x2 ≤ 3.
    let p = problem(&[&[2, 0], &[1, 2], &[1, 1]], &[9, 6, 3], &[1, 6]);
    let r = run(&p).unwrap();
    // Pivot 1: x1 enters, ratios s1 9/2, s2 6, s3 3; s3 leaves.
    // Pivot 2: x2 enters, ratios s1 -, s2 3, x1 3; the tie goes to x1, not to s2's row.
    assert_eq!(pivots(&r), [(0, 4), (1, 0)]);
    assert_eq!(
        tableau(&r.states[0]),
        rows(&[
            &["-1", "-6", "0", "0", "0", "0"],
            &["2", "0", "1", "0", "0", "9"],
            &["1", "2", "0", "1", "0", "6"],
            &["1", "1", "0", "0", "1", "3"],
        ])
    );
    assert_eq!(
        tableau(&r.states[1]),
        rows(&[
            &["0", "-5", "0", "0", "1", "3"],
            &["0", "-2", "1", "0", "-2", "3"],
            &["0", "1", "0", "1", "-1", "3"],
            &["1", "1", "0", "0", "1", "3"],
        ])
    );
    assert_eq!(
        tableau(&r.states[2]),
        rows(&[
            &["5", "0", "0", "0", "6", "18"],
            &["2", "0", "1", "0", "0", "9"],
            &["-1", "0", "0", "1", "-2", "0"],
            &["1", "1", "0", "0", "1", "3"],
        ])
    );
    // basic: s1 = 3, s2 = 3, x1 = 3; x = (3, 0); z = 3 + 5x2 - 1s3
    assert_eq!(r.states[1].basis(), [2, 3, 0]);
    assert_eq!(r.states[1].point(), f(&[3, 0]));
    assert_eq!(r.states[1].value(), Fraction::from(3));
    // basic: s1 = 9, s2 = 0, x2 = 3; x = (0, 3); z = 18 - 5x1 - 6s3
    assert_eq!(r.states[2].basis(), [2, 3, 1]);
    assert_eq!(r.states[2].point(), f(&[0, 3]));
    assert_eq!(
        r.outcome,
        Outcome::Optimal {
            x: f(&[0, 3]),
            y: f(&[0, 0, 6]),
            value: Fraction::from(18),
            basis: vec![2, 3, 1],
        }
    );
}

#[test]
fn the_fresh_trace_ties_s1_with_x1_and_x1_leaves() {
    // fresh-s4-simplex: maximize 6x1 + 5x2 subject to 2x1 + 2x2 ≤ 6, 3x1 ≤ 14, 3x1 + x2 ≤ 3.
    let p = problem(&[&[2, 2], &[3, 0], &[3, 1]], &[6, 14, 3], &[6, 5]);
    let r = run(&p).unwrap();
    // Pivot 1: x1 enters, ratios s1 3, s2 14/3, s3 1; s3 leaves.
    // Pivot 2: x2 enters, ratios s1 3, s2 -, x1 3; the tie goes to x1, not to the first row's s1.
    assert_eq!(pivots(&r), [(0, 4), (1, 0)]);
    assert_eq!(
        tableau(&r.states[0]),
        rows(&[
            &["-6", "-5", "0", "0", "0", "0"],
            &["2", "2", "1", "0", "0", "6"],
            &["3", "0", "0", "1", "0", "14"],
            &["3", "1", "0", "0", "1", "3"],
        ])
    );
    assert_eq!(
        tableau(&r.states[1]),
        rows(&[
            &["0", "-3", "0", "0", "2", "6"],
            &["0", "4/3", "1", "0", "-2/3", "4"],
            &["0", "-1", "0", "1", "-1", "11"],
            &["1", "1/3", "0", "0", "1/3", "1"],
        ])
    );
    assert_eq!(
        tableau(&r.states[2]),
        rows(&[
            &["9", "0", "0", "0", "5", "15"],
            &["-4", "0", "1", "0", "-2", "0"],
            &["3", "0", "0", "1", "0", "14"],
            &["3", "1", "0", "0", "1", "3"],
        ])
    );
    // basic: s1 = 4, s2 = 11, x1 = 1; x = (1, 0); z = 6 + 3x2 - 2s3
    assert_eq!(r.states[1].basis(), [2, 3, 0]);
    assert_eq!(r.states[1].point(), f(&[1, 0]));
    // basic: s1 = 0, s2 = 14, x2 = 3; x = (0, 3); z = 15 - 9x1 - 5s3
    assert_eq!(r.states[2].basis(), [2, 3, 1]);
    assert_eq!(r.states[2].prev(), Fraction::from(6));
    assert_eq!(
        r.outcome,
        Outcome::Optimal {
            x: f(&[0, 3]),
            y: f(&[0, 0, 5]),
            value: Fraction::from(15),
            basis: vec![2, 3, 1],
        }
    );
}

#[test]
fn the_traced_optima_pass_the_certificate_check() {
    // Lean: `Ops.CertifiedOptimum`
    for p in [
        roastery(),
        problem(&[&[2, 1], &[3, 4], &[1, 1]], &[8, 17, 5], &[7, 6]),
        problem(&[&[2, 0], &[1, 2], &[1, 1]], &[9, 6, 3], &[1, 6]),
        problem(&[&[2, 2], &[3, 0], &[3, 1]], &[6, 14, 3], &[6, 5]),
    ] {
        // The stepped run first, so a run that cycles fails before `simplex` could loop.
        let outcome = run(&p).unwrap().outcome;
        assert_eq!(simplex(&p), Ok(outcome.clone()));
        let Outcome::Optimal { x, y, .. } = outcome else {
            panic!("optimal")
        };
        assert_eq!(
            check(&Certificate::new(&p, x, y).unwrap()),
            Ok(Verdict::Pass)
        );
    }
}

// -- The other outcomes ------------------------------------------------------------------------

#[test]
fn a_column_with_no_positive_entry_gives_a_ray() {
    // Lean: `Ops.RayUnbounded`. maximize x1 + x2 subject to x1 - x2 ≤ 1.
    let p = problem(&[&[1, -1]], &[1], &[1, 1]);
    let r = run(&p).unwrap();
    assert_eq!(
        r.steps,
        [
            Step::Pivot {
                entering: 0,
                leaving: 2
            },
            Step::Unbounded { entering: 1 }
        ]
    );
    let unbounded = Outcome::Unbounded {
        x: f(&[1, 0]),
        ray: f(&[1, 1]),
    };
    assert_eq!(r.outcome, unbounded);
    assert!(naive::ray_unbounded(&p, &f(&[1, 0]), &f(&[1, 1])));
    assert_eq!(simplex_with_pivots(&p), Ok((unbounded, 1)));
}

#[test]
fn a_row_too_large_for_integers_is_refused_though_its_fractions_fit() {
    // maximize x subject to x ≤ 0 and 2^-100 x ≤ 2^100. Scaled to integers over 2^100, the
    // second row's right-hand side is 2^200: the start does not fit, though every fraction of the
    // run would.
    let tiny = Fraction::new(1, 1 << 100).unwrap();
    let huge = Fraction::new(1 << 100, 1).unwrap();
    let rows = [f(&[1]), vec![tiny]];
    let p = Problem::new(&rows, vec![Fraction::ZERO, huge], f(&[1])).unwrap();
    assert_eq!(simplex(&p), Err(LpError::TooLarge));
}

#[test]
fn the_chapters_unbounded_blend_grows_along_its_ray() {
    // maximize 7a + 6b subject to 2a - b ≤ 8, 3a - 2b ≤ 17.
    let p = problem(&[&[2, -1], &[3, -2]], &[8, 17], &[7, 6]);
    let Outcome::Unbounded { x, ray } = run(&p).unwrap().outcome else {
        panic!("unbounded")
    };
    assert!(naive::ray_unbounded(&p, &x, &ray));
}

#[test]
fn a_negative_right_hand_side_names_its_rows() {
    // Lean: `Ops.ReportsInfeasibleOrigin`. x1 + x2 ≤ 2, x1 ≤ -1: row 1.
    let p = problem(&[&[1, 1], &[1, 0]], &[2, -1], &[1, 1]);
    assert_eq!(State::start(&p), Err(vec![1]));
    assert_eq!(
        simplex_with_pivots(&p),
        Ok((Outcome::InfeasibleOrigin { rows: vec![1] }, 0))
    );
    // The chapter's minimum order, -b ≤ -2: feasible solutions exist, the origin is not one.
    let q = problem(&[&[2, 1], &[3, 4], &[0, -1]], &[8, 17, -2], &[7, 6]);
    assert_eq!(simplex(&q), Ok(Outcome::InfeasibleOrigin { rows: vec![2] }));
    let r = problem(&[&[1], &[1], &[1]], &[-1, 0, -3], &[1]);
    assert_eq!(State::start(&r), Err(vec![0, 2]));
}

#[test]
fn no_constraint_means_unbounded_or_the_origin() {
    let none: &[&[i64]] = &[];
    let p = problem(none, &[], &[1, 0]);
    assert_eq!(
        simplex_with_pivots(&p),
        Ok((
            Outcome::Unbounded {
                x: f(&[0, 0]),
                ray: f(&[1, 0])
            },
            0
        ))
    );
    let q = problem(none, &[], &[-1, 0]);
    assert_eq!(
        simplex(&q),
        Ok(Outcome::Optimal {
            x: f(&[0, 0]),
            y: vec![],
            value: Fraction::ZERO,
            basis: vec![],
        })
    );
}

#[test]
fn a_quotient_too_large_is_reported_not_wrapped() {
    // x / 2^100 ≤ 2^100: the pivot row's right-hand side becomes 2^200.
    let big = 1i128 << 100;
    let p = Problem::new(
        &[vec![Fraction::new(1, big).unwrap()]],
        vec![Fraction::new(big, 1).unwrap()],
        f(&[1]),
    )
    .unwrap();
    assert_eq!(simplex(&p), Err(LpError::TooLarge));
    let mut s = State::start(&p).unwrap();
    assert_eq!(s.step(), Err(LpError::TooLarge));
}

// -- The rule, at every pivot ------------------------------------------------------------------

#[test]
fn a_tie_goes_to_the_lowest_variable_not_the_first_row() {
    // The fresh trace's second pivot ties s1 (variable 2, row 1) with x1 (variable 0, row 3). A
    // rule that takes the first row would remove s1 and end at another basis.
    let p = problem(&[&[2, 2], &[3, 0], &[3, 1]], &[6, 14, 3], &[6, 5]);
    let mut s = State::start(&p).unwrap();
    s.step().unwrap();
    assert_eq!(
        s.step(),
        Ok(Step::Pivot {
            entering: 1,
            leaving: 0
        })
    );
    assert_eq!(s.row(1), f(&[-4, 0, 1, 0, -2, 0]));
}

/// An LP on which a tie by row position cycles in exact arithmetic: maximize
/// 2x₃ − x₄ + x₅ over four constraints, three of them with right-hand side 0.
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

#[test]
fn ties_by_variable_stop_where_ties_by_row_cycle() {
    // Pivot 3 removes x1 (variable 0) where a tie by row position removes the slack of row 1 and
    // goes round six degenerate pivots for ever. Bland's rule finds the LP unbounded after 5.
    let p = row_tie_cycler();
    let r = run(&p).unwrap();
    assert_eq!(pivots(&r), [(2, 5), (0, 7), (4, 0), (1, 8), (5, 1)]);
    assert_eq!(r.steps.last(), Some(&Step::Unbounded { entering: 3 }));
    let Outcome::Unbounded { x, ray } = r.outcome else {
        panic!("unbounded")
    };
    assert_eq!(x, t(&["0", "0", "1/3", "0", "2/3"]));
    assert_eq!(ray, t(&["0", "0", "1/4", "1", "1"]));
    assert!(naive::ray_unbounded(&p, &x, &ray));
}

/// Vanderbei's example (*Linear Programming*, 5th ed., pp. 29–30): with the largest coefficient
/// entering it cycles through six degenerate pivots. maximize x1 − 2x2 − 2x4 subject to
/// x1/2 − 7x2/2 − 2x3 + 4x4 ≤ 0, x1/2 − x2 − x3/2 + x4/2 ≤ 0, x1 ≤ 1.
fn largest_coefficient_cycler() -> Problem {
    let rows = [
        t(&["1/2", "-7/2", "-2", "4"]),
        t(&["1/2", "-1", "-1/2", "1/2"]),
        f(&[1, 0, 0, 0]),
    ];
    Problem::new(&rows, f(&[0, 0, 1]), f(&[1, -2, 0, -2])).unwrap()
}

#[test]
fn the_lowest_index_enters_where_the_largest_coefficient_cycles() {
    // The first five pivots are the cycle's; at the sixth the largest coefficient would let the
    // second slack in and return to the start, where Bland's rule lets x1 in.
    let p = largest_coefficient_cycler();
    let r = run(&p).unwrap();
    assert_eq!(
        pivots(&r),
        [(0, 4), (1, 5), (2, 0), (3, 1), (4, 2), (0, 3), (2, 6)]
    );
    assert_eq!(
        r.outcome,
        Outcome::Optimal {
            x: f(&[1, 0, 1, 0]),
            y: f(&[0, 0, 1]),
            value: Fraction::from(1),
            basis: vec![4, 0, 2],
        }
    );
}

#[test]
fn a_degenerate_pivot_keeps_the_value() {
    // Lean: `ValueNeverDecreases`. In the cycler every pivot but the last is degenerate.
    let p = largest_coefficient_cycler();
    let r = run(&p).unwrap();
    for s in &r.states[1..r.states.len() - 1] {
        assert_eq!((s.prev(), s.value()), (Fraction::ZERO, Fraction::ZERO));
    }
    let last = r.states.last().unwrap();
    assert_eq!(
        (last.prev(), last.value()),
        (Fraction::ZERO, Fraction::from(1))
    );
}

// -- The pieces, each failing alone ------------------------------------------------------------

#[test]
fn a_raised_previous_value_breaks_only_invariant_3() {
    // Lean: `ValueNeverDecreases`
    let p = roastery();
    let s = State::start(&p).unwrap();
    let broken = State::from_parts(&p, s.basis.clone(), cells(&s), Fraction::from(1));
    assert!(broken.is_basic_feasible());
    assert_eq!(broken.is_equivalent_to_problem(), Ok(true));
    assert!(!broken.is_value_never_decreases());
    assert!(broken.is_well_formed());
    assert_eq!(
        broken.check_valid(),
        Ok(Some("invariant 3 (value_never_decreases)"))
    );
    assert_eq!(broken.is_valid(), Ok(false));
}

#[test]
fn a_changed_right_hand_side_breaks_only_invariant_2() {
    // Lean: `EquivalentToProblem`. After pivot 1 the a row reads 4; 5 is no weighting of the
    // starting rows.
    let p = roastery();
    let mut s = State::start(&p).unwrap();
    s.step().unwrap();
    let mut tableau = cells(&s);
    tableau[2 * 5 - 1] = Fraction::from(5);
    let broken = State::from_parts(&p, s.basis.clone(), tableau, s.prev);
    assert!(broken.is_basic_feasible());
    assert_eq!(broken.is_equivalent_to_problem(), Ok(false));
    assert!(broken.is_value_never_decreases());
    assert!(broken.is_well_formed());
    assert_eq!(
        broken.check_valid(),
        Ok(Some("invariant 2 (equivalent_to_problem)"))
    );
}

#[test]
fn a_pivot_off_the_least_ratio_breaks_only_invariant_1() {
    // Lean: `BasicFeasible`. a enters on s2's row (ratio 17/3) instead of s1's (ratio 4): the
    // tableau is still a weighting of the start, but s1's right-hand side turns negative.
    let p = roastery();
    let tableau = [
        t(&["0", "10/3", "0", "7/3", "119/3"]),
        t(&["0", "-5/3", "1", "-2/3", "-10/3"]),
        t(&["1", "4/3", "0", "1/3", "17/3"]),
    ]
    .concat();
    let broken = State::from_parts(&p, vec![2, 0], tableau, Fraction::ZERO);
    assert!(!broken.is_basic_feasible());
    assert_eq!(broken.is_equivalent_to_problem(), Ok(true));
    assert!(broken.is_value_never_decreases());
    assert!(broken.is_well_formed());
    assert_eq!(
        broken.check_valid(),
        Ok(Some("invariant 1 (basic_feasible)"))
    );
}

#[test]
fn a_basis_that_repeats_or_misses_breaks_invariant_1() {
    // Lean: `BasicFeasible`
    let p = roastery();
    let s = State::start(&p).unwrap();
    for basis in [vec![2, 2], vec![2, 4], vec![0, 3]] {
        let broken = State::from_parts(&p, basis, cells(&s), Fraction::ZERO);
        assert_eq!(
            broken.check_valid(),
            Ok(Some("invariant 1 (basic_feasible)"))
        );
    }
}

#[test]
fn a_basis_too_long_or_a_tableau_too_long_breaks_only_well_formed() {
    // Lean: `WellFormed`
    let p = roastery();
    let s = State::start(&p).unwrap();
    let long_basis = State::from_parts(&p, vec![2, 3, 0], cells(&s), Fraction::ZERO);
    let mut tableau = cells(&s);
    tableau.push(Fraction::from(7));
    let long_tableau = State::from_parts(&p, s.basis.clone(), tableau, Fraction::ZERO);
    for broken in [long_basis, long_tableau] {
        assert!(broken.is_basic_feasible());
        assert_eq!(broken.is_equivalent_to_problem(), Ok(true));
        assert!(broken.is_value_never_decreases());
        assert!(!broken.is_well_formed());
        assert_eq!(
            broken.check_valid(),
            Ok(Some("not in the box (well_formed)"))
        );
    }
}

#[test]
fn a_tableau_too_short_is_judged_without_panicking() {
    let p = roastery();
    let s = State::start(&p).unwrap();
    let short = State::from_parts(&p, vec![], cells(&s)[..5].to_vec(), Fraction::ZERO);
    assert_eq!(
        short.check_valid(),
        Ok(Some("invariant 1 (basic_feasible)"))
    );
    assert_eq!(short.point(), f(&[0, 0]));
    assert_eq!(short.prices(), f(&[0, 0]));
}

// -- Random small problems ---------------------------------------------------------------------

/// A random problem of 1 to 4 constraints and 1 to 4 variables, entries halves of small integers,
/// right-hand sides from `lowest` up.
fn lp(lowest: i64) -> impl Strategy<Value = Problem> {
    (1usize..=4, 1usize..=4).prop_flat_map(move |(m, n)| {
        let half = |lo: i64, hi: i64| (lo..=hi).prop_map(|k| Fraction::new(k.into(), 2).unwrap());
        (
            prop::collection::vec(prop::collection::vec(half(-6, 6), n), m),
            prop::collection::vec(half(lowest, 8), m),
            prop::collection::vec(half(-6, 6), n),
        )
            .prop_map(|(rows, b, c)| Problem::new(&rows, b, c).unwrap())
    })
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(512))]

    #[test]
    fn every_state_is_valid_and_every_answer_holds(p in lp(0)) {
        // Lean: `Ops.CertifiedOptimum`, `Ops.RayUnbounded`, `Ops.startValid`, `Ops.stepKeeps`
        let r = run(&p).unwrap();
        let count = pivots(&r).len();
        prop_assert!(count <= bases(&p));
        prop_assert_eq!(simplex_with_pivots(&p), Ok((r.outcome.clone(), count)));
        let dual_has_a_vertex = !naive::vertices(&naive::dual(&p)).is_empty();
        match r.outcome {
            Outcome::Optimal { x, y, value, basis } => {
                prop_assert_eq!(&basis, r.states.last().unwrap().basis());
                prop_assert_eq!(naive::value(&p, &x), value);
                prop_assert_eq!(Some(value), naive::best_value(&p));
                prop_assert_eq!(check(&Certificate::new(&p, x, y).unwrap()), Ok(Verdict::Pass));
                prop_assert!(dual_has_a_vertex);
            }
            Outcome::Unbounded { x, ray } => {
                prop_assert!(naive::ray_unbounded(&p, &x, &ray));
                prop_assert!(!dual_has_a_vertex);
            }
            Outcome::InfeasibleOrigin { .. } => prop_assert!(false, "the origin is feasible"),
        }
    }

    #[test]
    fn a_negative_right_hand_side_is_reported_exactly(p in lp(-4)) {
        // Lean: `Ops.ReportsInfeasibleOrigin`
        let negative: Vec<usize> =
            (0..p.m()).filter(|&i| p.b()[i] < Fraction::ZERO).collect();
        match State::start(&p) {
            Err(rows) => {
                prop_assert!(!rows.is_empty());
                prop_assert_eq!(rows, negative);
            }
            Ok(s) => {
                prop_assert!(negative.is_empty());
                prop_assert_eq!(s.check_valid(), Ok(None));
            }
        }
    }
}

#[test]
fn a_basis_naming_the_right_hand_side_breaks_invariant_1() {
    // Lean: `BasicFeasible`. With one row, the right-hand-side column (0; 1) is a unit column,
    // so only the range test refuses it.
    let p = problem(&[&[1]], &[1], &[0]);
    let s = State::start(&p).unwrap();
    let broken = State::from_parts(&p, vec![2], cells(&s), Fraction::ZERO);
    assert!(!broken.is_basic_feasible());
    assert_eq!(
        broken.check_valid(),
        Ok(Some("invariant 1 (basic_feasible)"))
    );
}

#[test]
fn a_variable_named_twice_takes_its_first_rows_value() {
    // Lean: `State.point`. The roastery's start rows have right-hand sides 8 and 17.
    let p = roastery();
    let s = State::start(&p).unwrap();
    let twice = State::from_parts(&p, vec![0, 0], cells(&s), Fraction::ZERO);
    assert_eq!(twice.point(), f(&[8, 0]));
}

// -- The integers under the fractions ----------------------------------------------------------

#[test]
fn a_start_whose_integers_do_not_fit_shows_the_problem_and_refuses_to_step() {
    // x / 2^100 ≤ 2^100: scaled to integers, the row reads 1, 2^100, 2^200.
    let big = 1i128 << 100;
    let tiny = Fraction::new(1, big).unwrap();
    let huge = Fraction::new(big, 1).unwrap();
    let p = Problem::new(&[vec![tiny]], vec![huge], f(&[1])).unwrap();
    let mut s = State::start(&p).unwrap();
    assert_eq!(s.row(0), f(&[-1, 0, 0]));
    assert_eq!(s.row(1), vec![tiny, Fraction::from(1), huge]);
    assert_eq!(s.check_valid(), Ok(None));
    assert_eq!(s.step(), Err(LpError::TooLarge));
}

#[test]
fn fractional_data_starts_from_each_row_scaled_by_its_own_denominator() {
    // Row denominators: the objective 2, the constraints 3 and 4 (with their right-hand sides).
    // Each row times its own: the objective -1, -2; the first constraint 1, 3 | 1 | 2.
    let p = Problem::new(
        &[t(&["1/3", "1"]), t(&["1/2", "1/4"])],
        t(&["2/3", "1"]),
        t(&["1/2", "1"]),
    )
    .unwrap();
    let s = State::start(&p).unwrap();
    assert_eq!(s.den, 1);
    assert_eq!(s.tableau[..5], [-1, -2, 0, 0, 0]);
    assert_eq!(s.tableau[5..10], [1, 3, 1, 0, 2]);
    assert_eq!(s.row(0), t(&["-1/2", "-1", "0", "0", "0"]));
    assert_eq!(s.row(1), t(&["1/3", "1", "1", "0", "2/3"]));
    assert_eq!(s.check_valid(), Ok(None));
}

/// The product of the least common denominators of the problem's rows, the objective's
/// included, or `None` if it does not fit an `i128`: the denominator a start over one common
/// denominator for the whole tableau would need.
fn product_of_row_denominators(p: &Problem) -> Option<i128> {
    let lcd = |row: &[Fraction]| {
        row.iter().try_fold(1i128, |l, v| {
            let g = crate::lp::fraction::gcd(l.unsigned_abs(), v.den().unsigned_abs()) as i128;
            (l / g).checked_mul(v.den())
        })
    };
    let mut d = lcd(p.c())?;
    for i in 0..p.m() {
        let mut row = p.row(i).to_vec();
        row.push(p.b()[i]);
        d = d.checked_mul(lcd(&row)?)?;
    }
    Some(d)
}

/// The run's optimum passes the certificate check, and so does the generalized method's.
fn assert_certified_optimum(p: &Problem) {
    let Ok(Outcome::Optimal { x, y, .. }) = simplex(p) else {
        panic!("an optimum")
    };
    assert_eq!(
        check(&Certificate::new(p, x, y).unwrap()),
        Ok(Verdict::Pass)
    );
    let Ok(crate::lp::general::Outcome::Optimal { x, y, .. }) = crate::lp::general::solve(p) else {
        panic!("the generalized method's optimum")
    };
    assert_eq!(
        check(&Certificate::new(p, x, y).unwrap()),
        Ok(Verdict::Pass)
    );
}

#[test]
fn decimal_data_whose_row_denominators_multiply_past_128_bits_starts_and_answers() {
    // Twenty rows in hundredths, each with an entry of denominator 100 (10i + 1 is prime to
    // 100): their denominators multiply to 100^20 = 10^40, past 128 bits, so one common
    // denominator for the whole starting tableau would not fit; each row scaled by its own 100
    // starts from integers over 1.
    let rows: Vec<Vec<Fraction>> = (1..=20)
        .map(|i| {
            vec![
                Fraction::new(10 * i + 1, 100).unwrap(),
                Fraction::new(i, 100).unwrap(),
            ]
        })
        .collect();
    let b: Vec<Fraction> = (1..=20)
        .map(|i| Fraction::new(1000 + 7 * i, 100).unwrap())
        .collect();
    let p = Problem::new(&rows, b, t(&["3/2", "1"])).unwrap();
    assert_eq!(product_of_row_denominators(&p), None);
    let s = State::start(&p).unwrap();
    assert_eq!(s.den, 1);
    assert_eq!(s.form, Form::Exact);
    assert_certified_optimum(&p);
}

#[test]
fn a_shop_in_cents_with_thirty_constraints_answers_exactly() {
    // Four products priced in cents, thirty stock limits in hundredths of a unit: each row's
    // denominator is 100, and their product, 100^31 with the objective's, is far past 128 bits.
    let price = t(&["499/100", "349/100", "225/100", "1299/100"]);
    let rows: Vec<Vec<Fraction>> = (0..30i128)
        .map(|i| {
            (0..4i128)
                .map(|j| Fraction::new(1 + (17 * i + 31 * j) % 251, 100).unwrap())
                .collect()
        })
        .collect();
    let b: Vec<Fraction> = (0..30i128)
        .map(|i| Fraction::new(5000 + (97 * i) % 1999, 100).unwrap())
        .collect();
    let p = Problem::new(&rows, b, price).unwrap();
    assert_eq!(product_of_row_denominators(&p), None);
    let (outcome, pivots) = simplex_with_pivots(&p).unwrap();
    assert!(matches!(outcome, Outcome::Optimal { .. }));
    assert!(pivots > 0);
    assert_certified_optimum(&p);
    // Every state of the run is the box's fractions, pivot by pivot.
    let mut s = State::start(&p).unwrap();
    let stride = p.n() + p.m() + 1;
    loop {
        let before = cells(&s);
        match s.step().unwrap() {
            Step::Pivot { entering, .. } => {
                let i = s.basis.iter().position(|&v| v == entering).unwrap();
                assert_eq!(
                    cells(&s),
                    pivot_on_fractions(&before, stride, i + 1, entering)
                );
                assert_eq!(s.check_valid(), Ok(None));
            }
            _ => break,
        }
    }
}

/// The pivot as the box states it, on fractions: the pivot row divided by its entry, then
/// subtracted from every other row times that row's entry in column `e`.
fn pivot_on_fractions(cells: &[Fraction], stride: usize, r: usize, e: usize) -> Vec<Fraction> {
    let mut out = cells.to_vec();
    let entry = cells[r * stride + e];
    let new: Vec<Fraction> = cells[r * stride..(r + 1) * stride]
        .iter()
        .map(|v| v.checked_div(entry).unwrap())
        .collect();
    for (index, row) in out.chunks_exact_mut(stride).enumerate() {
        if index == r {
            row.copy_from_slice(&new);
        } else {
            let factor = row[e];
            for (v, &q) in row.iter_mut().zip(&new) {
                *v = v.checked_mul_sub(factor, q).unwrap();
            }
        }
    }
    out
}

/// Problems with fractional data of mixed denominators (2, 3, 10, 100 and 1), right-hand sides
/// at least 0.
fn decimal_lp() -> impl Strategy<Value = Problem> {
    (1usize..=5, 1usize..=4).prop_flat_map(|(m, n)| {
        let value = |lo: i64, hi: i64| {
            (lo..=hi, prop::sample::select(vec![1i64, 2, 3, 10, 100]))
                .prop_map(|(k, d)| Fraction::new(k.into(), d.into()).unwrap())
        };
        (
            prop::collection::vec(prop::collection::vec(value(-300, 300), n), m),
            prop::collection::vec(value(0, 900), m),
            prop::collection::vec(value(-300, 300), n),
        )
            .prop_map(|(rows, b, c)| Problem::new(&rows, b, c).unwrap())
    })
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(512))]

    #[test]
    fn decimal_data_runs_on_the_fractions_of_the_box(p in decimal_lp()) {
        // Each row scaled by its own denominator: every state reads as the box's pivot on
        // fractions, and every state is valid.
        let mut s = State::start(&p).unwrap();
        let stride = p.n() + p.m() + 1;
        prop_assert_eq!(s.check_valid(), Ok(None));
        loop {
            let before = cells(&s);
            match s.step() {
                Ok(Step::Pivot { entering, .. }) => {
                    let i = s.basis.iter().position(|&v| v == entering).unwrap();
                    prop_assert_eq!(cells(&s), pivot_on_fractions(&before, stride, i + 1, entering));
                    prop_assert_eq!(s.check_valid(), Ok(None));
                }
                Ok(_) | Err(_) => break,
            }
        }
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(256))]

    #[test]
    fn a_state_from_its_parts_steps_as_the_run_does(p in lp(0)) {
        // Over the least common denominator the integers are not the run's, and a pivot on them
        // is done on fractions: it must reach the run's next state all the same.
        let r = run(&p).unwrap();
        for (k, s) in r.states.iter().enumerate() {
            let mut copy = State::from_parts(&p, s.basis.clone(), cells(s), s.prev);
            prop_assert_eq!(copy.form, Form::Rescaled);
            prop_assert_eq!(copy.step(), Ok(r.steps[k]));
            if let Some(next) = r.states.get(k + 1) {
                prop_assert_eq!(&copy, next);
            }
        }
    }

    #[test]
    fn a_broken_state_pivots_to_the_fractions_of_the_box(
        p in lp(0),
        pick in any::<prop::sample::Index>(),
        entry in any::<prop::sample::Index>(),
        change in (-6i128..=6).prop_filter("not 0", |k| *k != 0),
    ) {
        // A state of the run with one entry changed by a third: integers that no pivot reaches.
        let r = run(&p).unwrap();
        let s = &r.states[pick.index(r.states.len())];
        let mut parts = cells(s);
        let k = entry.index(parts.len());
        parts[k] = parts[k].checked_add(Fraction::new(change, 3).unwrap()).unwrap();
        let mut broken = State::from_parts(&p, s.basis.clone(), parts.clone(), s.prev);
        if let Ok(Step::Pivot { entering, leaving }) = broken.step() {
            let stride = p.n() + p.m() + 1;
            let i = s.basis.iter().position(|&v| v == leaving).unwrap();
            let want = pivot_on_fractions(&parts, stride, i + 1, entering);
            prop_assert_eq!(cells(&broken), want);
        }
    }
}

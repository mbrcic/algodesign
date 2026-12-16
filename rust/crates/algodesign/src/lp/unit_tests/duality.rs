use super::*;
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

/// The roastery: maximize 7a + 6b subject to 2a + b ≤ 8, 3a + 4b ≤ 17; optimum (3, 2), value 33,
/// prices (2, 1).
fn roastery() -> Problem {
    Problem::new(&[f(&[2, 1]), f(&[3, 4])], f(&[8, 17]), f(&[7, 6])).unwrap()
}

fn verdict(p: &Problem, x: Vec<Fraction>, y: Vec<Fraction>) -> (Verdict, usize) {
    check_with_reads(&Certificate::new(p, x, y).unwrap()).unwrap()
}

#[test]
fn the_roastery_optimum_passes_after_four_reads() {
    // Lean: `AlgoDesignTests.LP` example `check good = ⟨true, 4⟩`
    let p = roastery();
    assert_eq!(verdict(&p, f(&[3, 2]), f(&[2, 1])), (Verdict::Pass, 4));
    let good = Certificate::new(&p, f(&[3, 2]), f(&[2, 1])).unwrap();
    assert_eq!(check(&good), Ok(Verdict::Pass));
}

#[test]
fn the_pass_adds_up_both_sides() {
    // Lean: `AlgoDesignTests.LP` example `pass good = ⟨[8, 17], [7, 6], 4⟩`
    let p = roastery();
    let good = Certificate::new(&p, f(&[3, 2]), f(&[2, 1])).unwrap();
    let sums = pass::<true>(&good).unwrap();
    assert_eq!(
        sums,
        Sums {
            lhs: f(&[8, 17]),
            weighted: f(&[7, 6]),
            reads: 4
        }
    );
}

#[test]
fn a_price_too_low_fails_dual_feasibility_at_variable_0() {
    // Lean: `AlgoDesignTests.LP` examples `check lowPrice = ⟨false, 4⟩` and
    // `¬ DualConstraintsHold lowPrice` (at variable 0).
    // Column a weighs 2·2 + 3·0 = 4 < 7, zero-based variable 0 (the first); column b also fails,
    // 2 < 6, but the first failure is reported.
    let p = roastery();
    assert_eq!(
        verdict(&p, f(&[3, 2]), f(&[2, 0])),
        (Verdict::Fail(Failure::NotDualFeasible(0)), 4)
    );
}

#[test]
fn the_prices_weigh_the_columns_not_the_rows() {
    // Lean: `AlgoDesignTests.LP` examples `check atFour = ⟨false, 4⟩` and
    // `check hours = ⟨true, 6⟩`.
    // The roastery's matrix is not symmetric, so Aᵀy and Ay differ. At the optimum the prices
    // weigh the columns to (7, 6) = c, while the rows would give (5, 10), short of 7.
    let p = roastery();
    let good = Certificate::new(&p, f(&[3, 2]), f(&[2, 1])).unwrap();
    assert_eq!(pass::<true>(&good).unwrap().weighted, f(&[7, 6]));
    let rows: Vec<_> = (0..2).map(|i| naive::lhs(&p, good.y(), i)).collect();
    assert_eq!(rows, f(&[5, 10]));
    assert_eq!(check(&good), Ok(Verdict::Pass));
    // At the vertex (4, 0) the prices (7/2, 0) weigh the rows to (7, 21/2) ≥ c, and both values
    // are 28: weighing rows, every test would pass. The columns weigh (7, 7/2), and 7/2 < 6.
    let at_four = Certificate::new(&p, f(&[4, 0]), t(&["7/2", "0"])).unwrap();
    let rows: Vec<_> = (0..2).map(|i| naive::lhs(&p, at_four.y(), i)).collect();
    assert_eq!(rows, t(&["7", "21/2"]));
    assert_eq!(naive::value(&p, at_four.x()), Fraction::from(28));
    assert_eq!(naive::dual_value(&p, at_four.y()), Fraction::from(28));
    assert_eq!(pass::<true>(&at_four).unwrap().weighted, t(&["7", "7/2"]));
    assert_eq!(
        check_with_reads(&at_four),
        Ok((Verdict::Fail(Failure::NotDualFeasible(1)), 4))
    );
    // Three constraints and two variables: the roaster's hours, a + b ≤ 5, added. The prices
    // (2, 1, 0) weigh the two columns; weighing rows would need one price per variable.
    let rows = [f(&[2, 1]), f(&[3, 4]), f(&[1, 1])];
    let hours = Problem::new(&rows, f(&[8, 17, 5]), f(&[7, 6])).unwrap();
    let cert = Certificate::new(&hours, f(&[3, 2]), f(&[2, 1, 0])).unwrap();
    assert_eq!(
        pass::<true>(&cert).unwrap(),
        Sums {
            lhs: f(&[8, 17, 5]),
            weighted: f(&[7, 6]),
            reads: 6
        }
    );
    assert_eq!(check_with_reads(&cert), Ok((Verdict::Pass, 6)));
}

#[test]
fn an_infeasible_solution_fails_at_constraint_0() {
    // Lean: `AlgoDesignTests.LP` examples `check infeasible = ⟨false, 4⟩` and
    // `¬ SolutionFeasible infeasible` (at row 0).
    // Row 0 reads 2·4 + 1 = 9 > 8 (zero-based constraint 0, the first); row 1 reads 16 ≤ 17.
    let p = roastery();
    assert_eq!(
        verdict(&p, f(&[4, 1]), f(&[2, 1])),
        (Verdict::Fail(Failure::Constraint(0)), 4)
    );
}

#[test]
fn every_other_failure_is_reported() {
    let p = roastery();
    let fail = |x: &[i64], y: &[i64]| verdict(&p, f(x), f(y)).0.failure();
    assert_eq!(fail(&[-1, 0], &[2, 1]), Some(Failure::NegativeValue(0)));
    assert_eq!(fail(&[3, 2], &[-1, 3]), Some(Failure::NegativePrice(0)));
    // Feasible and dual feasible, but 0 is not 33.
    assert_eq!(fail(&[0, 0], &[2, 1]), Some(Failure::ValuesDiffer));
    // Infeasible and a negative price: the rows come first.
    assert_eq!(fail(&[4, 1], &[-1, 3]), Some(Failure::Constraint(0)));
}

#[test]
fn the_trace_script_certificates_give_their_verdicts() {
    // `fresh-s2-check`: maximize 2x1 + x2 subject to x1 + x2 ≤ 6, 3x1 + x2 ≤ 12, x1 ≤ 5.
    let p = Problem::new(
        &[f(&[1, 1]), f(&[3, 1]), f(&[1, 0])],
        f(&[6, 12, 5]),
        f(&[2, 1]),
    );
    let p = p.unwrap();
    assert_eq!(
        verdict(&p, f(&[3, 3]), t(&["1/2", "1/2", "0"])),
        (Verdict::Pass, 6)
    );
    // `pilot-s2-check-pass` and `pilot-s2-check-fail`: maximize 3x1 + 4x2 subject to
    // 2x1 + x2 ≤ 10, x1 + 3x2 ≤ 15, x2 ≤ 6.
    let p = Problem::new(
        &[f(&[2, 1]), f(&[1, 3]), f(&[0, 1])],
        f(&[10, 15, 6]),
        f(&[3, 4]),
    );
    let p = p.unwrap();
    assert_eq!(verdict(&p, f(&[3, 4]), f(&[1, 1, 0])), (Verdict::Pass, 6));
    // The trace's "variable 2: weighted column 2 >= 4: NO", zero-based variable 1; the values
    // also differ (25 against 20), but dual feasibility is tested first.
    assert_eq!(
        verdict(&p, f(&[3, 4]), f(&[2, 0, 0])),
        (Verdict::Fail(Failure::NotDualFeasible(1)), 6)
    );
}

#[test]
fn shapes_are_checked_on_construction() {
    let shape = |what, index| LpError::Shape { what, index };
    assert_eq!(
        Problem::new(&[f(&[1, 2]), f(&[1])], f(&[1, 1]), f(&[1, 1])).map(|_| ()),
        Err(shape("row", 1))
    );
    assert_eq!(
        Problem::new(&[f(&[1, 2])], f(&[1, 1]), f(&[1, 1])).map(|_| ()),
        Err(shape("right-hand sides", 2))
    );
    let p = roastery();
    assert_eq!(
        Certificate::new(&p, f(&[1]), f(&[1, 1])).map(|_| ()),
        Err(shape("values", 1))
    );
    assert_eq!(
        Certificate::new(&p, f(&[1, 1]), f(&[1, 1, 1])).map(|_| ()),
        Err(shape("prices", 3))
    );
}

#[test]
fn no_constraints_and_no_variables() {
    // maximize x with no constraint: no prices can bound it.
    let p = Problem::new(&[], vec![], f(&[1])).unwrap();
    assert_eq!(
        verdict(&p, f(&[0]), vec![]),
        (Verdict::Fail(Failure::NotDualFeasible(0)), 0)
    );
    // No variables: passes when the prices are not negative and bᵀy = 0.
    let p = Problem::new(&[vec![], vec![]], f(&[0, 3]), vec![]).unwrap();
    assert_eq!(verdict(&p, vec![], f(&[5, 0])), (Verdict::Pass, 0));
    assert_eq!(
        verdict(&p, vec![], f(&[0, 1])),
        (Verdict::Fail(Failure::ValuesDiffer), 0)
    );
}

#[test]
fn numbers_too_large_are_an_error_not_a_wrong_verdict() {
    let max = Fraction::new(i128::MAX, 1).unwrap();
    let p = Problem::new(&[vec![max]], vec![max], vec![Fraction::ZERO]).unwrap();
    let c = Certificate::new(&p, f(&[2]), f(&[0])).unwrap();
    assert_eq!(check(&c), Err(LpError::TooLarge));
    assert_eq!(check_with_reads(&c), Err(LpError::TooLarge));
}

#[test]
fn an_early_failure_skips_the_objective_values() {
    // cᵀx would overflow, but row 0 already fails: 2 > 0.
    let max = Fraction::new(i128::MAX, 1).unwrap();
    let p = Problem::new(&[f(&[1])], f(&[0]), vec![max]).unwrap();
    assert_eq!(
        verdict(&p, f(&[2]), f(&[1])),
        (Verdict::Fail(Failure::Constraint(0)), 1)
    );
}

#[test]
fn the_box_invariants_are_labelled_in_order() {
    let p = roastery();
    let cert = |x: &[i64], y: &[i64]| Certificate::new(&p, f(x), f(y)).unwrap();
    assert_eq!(cert(&[3, 2], &[2, 1]).check_valid(), Ok(None));
    assert_eq!(cert(&[3, 2], &[2, 1]).is_valid(), Ok(true));
    // Valid, though not optimal: the values differ, which is no invariant.
    assert_eq!(cert(&[0, 0], &[2, 1]).is_valid(), Ok(true));
    let label = |x: &[i64], y: &[i64]| cert(x, y).check_valid().unwrap();
    assert_eq!(
        label(&[4, 1], &[2, 1]),
        Some("invariant 1 (solution_feasible)")
    );
    assert_eq!(
        label(&[-1, 0], &[2, 1]),
        Some("invariant 1 (solution_feasible)")
    );
    assert_eq!(
        label(&[3, 2], &[-1, 3]),
        Some("invariant 2 (prices_non_negative)")
    );
    assert_eq!(
        label(&[3, 2], &[2, 0]),
        Some("invariant 3 (dual_constraints_hold)")
    );
    // Each piece reads its own part: a negative price breaks only invariant 2.
    let broken = cert(&[3, 2], &[-1, 7]);
    assert_eq!(broken.is_solution_feasible(), Ok(true));
    assert_eq!(broken.is_dual_constraints_hold(), Ok(true));
    assert!(!broken.is_prices_non_negative());
    assert_eq!(broken.is_valid(), Ok(false));
}

#[test]
fn an_invariant_too_large_to_sum_is_an_error() {
    let max = Fraction::new(i128::MAX, 1).unwrap();
    let p = Problem::new(&[vec![max]], vec![max], vec![Fraction::ZERO]).unwrap();
    let c = Certificate::new(&p, f(&[2]), f(&[2])).unwrap();
    assert_eq!(c.is_solution_feasible(), Err(LpError::TooLarge));
    assert_eq!(c.is_dual_constraints_hold(), Err(LpError::TooLarge));
    assert_eq!(c.check_valid(), Err(LpError::TooLarge));
    assert_eq!(c.is_valid(), Err(LpError::TooLarge));
}

/// A certificate's parts, before the problem is built.
#[derive(Debug, Clone)]
struct Case {
    rows: Vec<Vec<Fraction>>,
    b: Vec<Fraction>,
    c: Vec<Fraction>,
    x: Vec<Fraction>,
    y: Vec<Fraction>,
}

fn small() -> impl Strategy<Value = Fraction> {
    (-4i128..=4, 1i128..=2).prop_map(|(n, d)| Fraction::new(n, d).unwrap())
}

fn non_negative() -> impl Strategy<Value = Fraction> {
    (0i128..=3, 1i128..=2).prop_map(|(n, d)| Fraction::new(n, d).unwrap())
}

/// A certificate that passes by construction, then perhaps one entry changed. With `A`, `x ≥ 0`
/// and `y ≥ 0` drawn, `b = A x + s` and `c = Aᵀ y − r` for slacks `s, r ≥ 0` that are 0 where
/// the price, or the value, is positive: then `bᵀy = cᵀx` (complementary slackness).
fn case() -> impl Strategy<Value = (Case, bool)> {
    (1usize..=3, 1usize..=3)
        .prop_flat_map(|(m, n)| {
            (
                prop::collection::vec(prop::collection::vec(small(), n), m),
                prop::collection::vec(non_negative(), n),
                prop::collection::vec(non_negative(), m),
                prop::collection::vec(non_negative(), m),
                prop::collection::vec(non_negative(), n),
                prop::option::of((0usize..5, 0usize..9, small())),
            )
        })
        .prop_map(|(rows, x, y, s, r, change)| {
            let (m, n) = (rows.len(), x.len());
            let add = |a: Fraction, b: Fraction| a.checked_add(b).unwrap();
            let mul = |a: Fraction, b: Fraction| a.checked_mul(b).unwrap();
            let zero = Fraction::ZERO;
            let b: Vec<Fraction> = (0..m)
                .map(|i| {
                    let lhs = (0..n).fold(zero, |acc, j| add(acc, mul(rows[i][j], x[j])));
                    add(lhs, if y[i] > zero { zero } else { s[i] })
                })
                .collect();
            let c: Vec<Fraction> = (0..n)
                .map(|j| {
                    let w = (0..m).fold(zero, |acc, i| add(acc, mul(rows[i][j], y[i])));
                    w.checked_sub(if x[j] > zero { zero } else { r[j] })
                        .unwrap()
                })
                .collect();
            let mut case = Case { rows, b, c, x, y };
            let changed = change.is_some_and(|(_, _, d)| d != zero);
            if let Some((what, k, d)) = change {
                let entry = match what {
                    0 => &mut case.rows[k % m][k / m % n],
                    1 => &mut case.b[k % m],
                    2 => &mut case.c[k % n],
                    3 => &mut case.x[k % n],
                    _ => &mut case.y[k % m],
                };
                *entry = add(*entry, d);
            }
            (case, changed)
        })
}

/// A problem of small entries, any signs.
fn problem() -> impl Strategy<Value = Problem> {
    (1usize..=3, 1usize..=3).prop_flat_map(|(m, n)| {
        (
            prop::collection::vec(prop::collection::vec(small(), n), m),
            prop::collection::vec(small(), m),
            prop::collection::vec(small(), n),
        )
            .prop_map(|(rows, b, c)| Problem::new(&rows, b, c).unwrap())
    })
}

proptest! {
    #[test]
    fn check_passes_exactly_when_the_four_tests_pass((case, changed) in case()) {
        // Lean: `Duality.check_pass_iff`, `Duality.check_reads`
        let p = Problem::new(&case.rows, case.b.clone(), case.c.clone()).unwrap();
        let cert = Certificate::new(&p, case.x.clone(), case.y.clone()).unwrap();
        let (v, reads) = check_with_reads(&cert).unwrap();
        prop_assert_eq!(check(&cert), Ok(v));
        prop_assert_eq!(reads, p.m() * p.n());
        prop_assert_eq!(v.failure(), naive::first_failure(&cert));
        prop_assert_eq!(v.passed(), v.failure().is_none());
        // Lean: `Duality.check_certifies`; each piece is its test computed apart
        let rows = (0..p.m()).all(|i| naive::lhs(&p, cert.x(), i) <= p.b()[i]);
        let values = cert.x().iter().all(|&v| v >= Fraction::ZERO);
        prop_assert_eq!(cert.is_solution_feasible(), Ok(rows && values));
        prop_assert_eq!(
            cert.is_prices_non_negative(),
            cert.y().iter().all(|&v| v >= Fraction::ZERO)
        );
        let columns = (0..p.n()).all(|j| naive::weighted(&p, cert.y(), j) >= p.c()[j]);
        prop_assert_eq!(cert.is_dual_constraints_hold(), Ok(columns));
        if v.passed() {
            prop_assert_eq!(cert.is_valid(), Ok(true));
        }
        if !changed {
            prop_assert_eq!(v, Verdict::Pass);
        }
    }

    #[test]
    fn a_pass_beats_every_vertex((case, _) in case()) {
        // Lean: `Duality.noneBetter`
        let p = Problem::new(&case.rows, case.b.clone(), case.c.clone()).unwrap();
        let cert = Certificate::new(&p, case.x.clone(), case.y.clone()).unwrap();
        if check(&cert).unwrap().passed() {
            let value = naive::value(&p, cert.x());
            prop_assert!(naive::feasible(&p, cert.x()));
            for vertex in naive::vertices(&p) {
                prop_assert!(naive::value(&p, &vertex) <= value);
            }
            prop_assert_eq!(naive::best_value(&p), Some(value));
        }
    }

    #[test]
    fn the_best_vertex_and_the_best_dual_vertex_pass(p in problem()) {
        // Lean: `Duality.pricesExist`
        let primal = naive::vertices(&p);
        let d = naive::dual(&p);
        let dual = naive::vertices(&d);
        if let (Some(x), Some(y)) = (
            primal.iter().max_by_key(|x| naive::value(&p, x)),
            dual.iter().max_by_key(|y| naive::value(&d, y)),
        ) {
            let cert = Certificate::new(&p, x.clone(), y.clone()).unwrap();
            prop_assert_eq!(check(&cert), Ok(Verdict::Pass));
        }
    }
}

// -- The ray and the Farkas weights --------------------------------------------------------------

#[test]
fn a_ray_passes_and_each_broken_test_fails_it() {
    // maximize a + b subject to a - b ≤ 1: from (1, 0) along (1, 1).
    let p = Problem::new(&[f(&[1, -1])], f(&[1]), f(&[1, 1])).unwrap();
    assert_eq!(check_ray(&p, &f(&[1, 0]), &f(&[1, 1])), Ok(true));
    // x infeasible, x negative, the ray negative, the ray leaving the row, the objective flat.
    assert_eq!(check_ray(&p, &f(&[2, 0]), &f(&[1, 1])), Ok(false));
    assert_eq!(check_ray(&p, &f(&[0, -1]), &f(&[1, 1])), Ok(false));
    assert_eq!(check_ray(&p, &f(&[1, 0]), &f(&[-1, 2])), Ok(false));
    assert_eq!(check_ray(&p, &f(&[1, 0]), &f(&[2, 1])), Ok(false));
    let flat = Problem::new(&[f(&[1, -1])], f(&[1]), f(&[1, -1])).unwrap();
    assert_eq!(check_ray(&flat, &f(&[1, 0]), &f(&[1, 1])), Ok(false));
}

#[test]
fn farkas_weights_pass_and_each_broken_test_fails_them() {
    // The roastery and a + b ≥ 6: the weights (1, 1, 5) add up to 0 ≤ -5.
    let rows = [f(&[2, 1]), f(&[3, 4]), f(&[-1, -1])];
    let p = Problem::new(&rows, f(&[8, 17, -6]), f(&[7, 6])).unwrap();
    assert_eq!(check_farkas(&p, &f(&[1, 1, 5])), Ok(true));
    assert_eq!(check_farkas(&p, &t(&["1/5", "1/5", "1"])), Ok(true));
    // A weight negative, a column below 0, bᵀy not negative.
    assert_eq!(check_farkas(&p, &f(&[-1, 2, 5])), Ok(false));
    assert_eq!(check_farkas(&p, &f(&[1, 1, 6])), Ok(false));
    assert_eq!(check_farkas(&p, &f(&[1, 1, 4])), Ok(false));
    assert_eq!(check_farkas(&p, &f(&[0, 0, 0])), Ok(false));
}

#[test]
fn the_ray_and_the_weights_must_have_the_problems_shape() {
    let p = roastery();
    let shape = |what, index| Err(LpError::Shape { what, index });
    assert_eq!(check_ray(&p, &f(&[0]), &f(&[1, 1])), shape("values", 1));
    assert_eq!(check_ray(&p, &f(&[0, 0]), &f(&[1, 1, 1])), shape("ray", 3));
    assert_eq!(check_farkas(&p, &f(&[1])), shape("weights", 1));
    assert_eq!(
        LpError::Shape {
            what: "ray",
            index: 3
        }
        .to_string(),
        "3 ray: one per variable needed"
    );
    assert_eq!(
        LpError::Shape {
            what: "weights",
            index: 1
        }
        .to_string(),
        "1 weights: one per constraint needed"
    );
}

proptest! {
    #[test]
    fn the_ray_and_farkas_checks_agree_with_their_definitions(
        p in problem(),
        x in prop::collection::vec(small(), 3),
        d in prop::collection::vec(small(), 3),
        y in prop::collection::vec(non_negative(), 3),
    ) {
        let (x, d, y) = (&x[..p.n()], &d[..p.n()], &y[..p.m()]);
        prop_assert_eq!(check_ray(&p, x, d), Ok(naive::ray_unbounded(&p, x, d)));
        prop_assert_eq!(check_farkas(&p, y), Ok(naive::farkas(&p, y)));
    }
}

/// `±i128::MAX` and small integers as fractions.
fn big_ints(v: &[i128]) -> Vec<Fraction> {
    v.iter().map(|&k| Fraction::new(k, 1).unwrap()).collect()
}

#[test]
fn a_certificate_passes_though_a_running_sum_outgrows_128_bits() {
    use crate::lp::{general, simplex};
    // maximize x0 + x1 + x2 subject to M·x0 + M·x1 - M·x2 ≤ M and each x ≤ 1, M = i128::MAX: at
    // the optimum (1, 1, 1), row 0's sum reaches 2M before it comes back to M. The prices 0, 1, 1,
    // 1 prove it. The simplex methods' integer tableau outgrows 128 bits here, so they refuse.
    let m = i128::MAX;
    let rows = [
        big_ints(&[m, m, -m]),
        f(&[1, 0, 0]),
        f(&[0, 1, 0]),
        f(&[0, 0, 1]),
    ];
    let p = Problem::new(&rows, big_ints(&[m, 1, 1, 1]), f(&[1, 1, 1])).unwrap();
    assert_eq!(simplex(&p), Err(LpError::TooLarge));
    assert_eq!(general::solve(&p), Err(LpError::TooLarge));
    assert_eq!(
        verdict(&p, f(&[1, 1, 1]), f(&[0, 1, 1, 1])),
        (Verdict::Pass, 12)
    );
    // A fourth variable in the objective and in no constraint: a ray from (1, 1, 1, 0).
    let rows: Vec<Vec<Fraction>> = rows.iter().map(|r| [r.clone(), f(&[0])].concat()).collect();
    let p = Problem::new(&rows, big_ints(&[m, 1, 1, 1]), f(&[1, 1, 1, 1])).unwrap();
    assert_eq!(
        check_ray(&p, &f(&[1, 1, 1, 0]), &f(&[0, 0, 0, 1])),
        Ok(true)
    );
}

#[test]
fn farkas_weights_and_a_ray_pass_though_a_running_sum_outgrows_128_bits() {
    use crate::lp::general;
    let m = i128::MAX;
    // bᵀy at y = (1, 0, M, 0, 1) runs through -1 - M, below every i128, to -1.
    let rows = [
        big_ints(&[0, 0, -m]),
        big_ints(&[0, 0, m]),
        f(&[-1, 1, 0]),
        f(&[-1, 0, 1]),
        big_ints(&[m, -1, m]),
    ];
    let p = Problem::new(&rows, big_ints(&[-1, 1, -1, 0, m]), f(&[0, 0, 2])).unwrap();
    assert_eq!(check_farkas(&p, &big_ints(&[1, 0, m, 0, 1])), Ok(true));
    // The generalized method's integer tableau outgrows 128 bits on both problems here, so it
    // refuses.
    assert_eq!(general::solve(&p), Err(LpError::TooLarge));
    // Row 1 at x = (1, 3, 2) runs through -3M before it comes back to -M.
    let rows = [f(&[1, 0, 0]), big_ints(&[0, -m, m]), f(&[1, 0, -1])];
    let p = Problem::new(&rows, big_ints(&[1, -m, -1]), f(&[0, 1, 0])).unwrap();
    let ray = vec![Fraction::ZERO, Fraction::new(1, m).unwrap(), Fraction::ZERO];
    assert_eq!(check_ray(&p, &f(&[1, 3, 2]), &ray), Ok(true));
    assert_eq!(general::solve(&p), Err(LpError::TooLarge));
}

#[test]
fn a_sum_is_refused_only_when_a_partial_sum_reaches_512_bits() {
    // The reciprocals of 2^e - 1 for exponents that share no factor, then their negatives: the
    // sum is 0, but its denominator on the way is their product, 499 bits for four, 612 for five.
    let d: Vec<i128> = [127, 126, 125, 121, 113]
        .iter()
        .map(|&e| i128::MAX >> (127 - e))
        .collect();
    let row = |k: usize| -> Vec<Fraction> {
        let up = d[..k].iter().map(|&x| Fraction::new(1, x).unwrap());
        up.clone()
            .chain(up.map(|v| Fraction::ZERO.checked_sub(v).unwrap()))
            .collect()
    };
    let feasible = |k: usize| {
        let p = Problem::new(&[row(k)], f(&[0]), vec![Fraction::ZERO; 2 * k]).unwrap();
        Certificate::new(&p, vec![Fraction::from(1); 2 * k], f(&[0]))
            .unwrap()
            .is_solution_feasible()
    };
    assert_eq!(feasible(4), Ok(true));
    assert_eq!(feasible(5), Err(LpError::TooLarge));
}

#[test]
fn a_negative_value_is_reported_before_a_negative_price() {
    // Both constraints hold at (-1, 0); the value test comes first in test 1, the price test is
    // test 2.
    let p = roastery();
    assert_eq!(
        verdict(&p, f(&[-1, 0]), f(&[-1, 3])),
        (Verdict::Fail(Failure::NegativeValue(0)), 4)
    );
}

#[test]
fn a_negative_weight_alone_fails_the_farkas_check() {
    // -x ≤ 1 holds at x = 0. The weight -1 gives the column 1 and bᵀy = -1, so only the sign test
    // catches it, on the first weight and on the last.
    let p = Problem::new(&[f(&[-1])], f(&[1]), f(&[1])).unwrap();
    assert_eq!(check_farkas(&p, &f(&[-1])), Ok(false));
    let p = Problem::new(&[f(&[0]), f(&[-1])], f(&[1, 1]), f(&[1])).unwrap();
    assert_eq!(check_farkas(&p, &f(&[0, -1])), Ok(false));
}

#[test]
fn rows_whose_products_outgrow_128_bits_get_their_exact_verdict() {
    let q = |n: i128, d: i128| Fraction::new(n, d).unwrap();
    let zero = Fraction::ZERO;
    // Row 0 at x = (2^-56, 2^100) is 2^-56 + 2^200 > 1, too large to hold: no pass.
    let p = Problem::new(&[vec![q(1, 1), q(1 << 100, 1)]], f(&[1]), f(&[0, 0])).unwrap();
    let c = Certificate::new(&p, vec![q(1, 1 << 56), q(1 << 100, 1)], vec![zero]).unwrap();
    assert_eq!(check(&c), Err(LpError::TooLarge));
    // Row 0 at x = (1/3, -2^64) is 1/3 - (2^64/3) · 2^64 = -(2^128 - 1)/3, within 1.
    let p = Problem::new(&[vec![q(1, 1), q(1 << 64, 3)]], f(&[1]), f(&[0, 0])).unwrap();
    let c = Certificate::new(&p, vec![q(1, 3), q(-(1 << 64), 1)], vec![zero]).unwrap();
    assert_eq!(check(&c), Ok(Verdict::Fail(Failure::NegativeValue(1))));
    // Row 0 at x = (1, -(p + r)/r) is 1/p - (p + r)/(p·r) = -1/r, within 1.
    let (pr, r) = ((1i128 << 61) - 1, (1i128 << 89) - 1);
    let p = Problem::new(&[vec![q(1, pr), q(1, pr)]], f(&[1]), f(&[0, 0])).unwrap();
    let c = Certificate::new(&p, vec![q(1, 1), q(-(pr + r), r)], vec![zero]).unwrap();
    assert_eq!(check(&c), Ok(Verdict::Fail(Failure::NegativeValue(1))));
}

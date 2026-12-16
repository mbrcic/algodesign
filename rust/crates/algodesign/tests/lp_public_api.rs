// SPDX-License-Identifier: Apache-2.0
//! The LP module driven from outside the crate, through its public API only, as a reader's
//! program would use it: solve, certify the answer, and walk the method one pivot at a time; then
//! bound a cheapest flow of the Flow chapter by its node potentials.

use std::error::Error;

use algodesign::flows::{min_cost_flow, Network};
use algodesign::graphs::Digraph;
use algodesign::lp::simplex::{State, Step};
use algodesign::lp::{
    check, flow_bound, simplex, simplex_with_pivots, Certificate, Fraction, LpError, Outcome,
    Problem, Verdict,
};

/// Integers as fractions.
fn f(v: &[i64]) -> Vec<Fraction> {
    v.iter().map(|&k| Fraction::from(k)).collect()
}

/// The roastery: maximize 7a + 6b subject to 2a + b ≤ 8, 3a + 4b ≤ 17.
fn roastery() -> Result<Problem, LpError> {
    Problem::new(&[f(&[2, 1]), f(&[3, 4])], f(&[8, 17]), f(&[7, 6]))
}

#[test]
fn the_simplex_answer_passes_the_certificate_check() -> Result<(), Box<dyn Error>> {
    let p = roastery()?;
    let (outcome, pivots) = simplex_with_pivots(&p)?;
    assert_eq!(pivots, 2);
    let Outcome::Optimal { x, y, value, basis } = outcome else {
        return Err("expected an optimum".into());
    };
    assert_eq!((value, basis), (Fraction::from(33), vec![0, 1]));
    assert_eq!(check(&Certificate::new(&p, x, y)?)?, Verdict::Pass);
    Ok(())
}

#[test]
fn a_reader_walks_the_method_and_checks_every_state() -> Result<(), Box<dyn Error>> {
    let p = roastery()?;
    let mut s = State::start(&p).map_err(|rows| format!("infeasible origin {rows:?}"))?;
    let mut values = vec![s.value()];
    // C(4, 2) = 6 bases: Bland's rule visits none twice, so the run ends within 6 pivots.
    while let Step::Pivot { .. } = s.step()? {
        assert_eq!(s.check_valid()?, None);
        assert!(s.prev() <= s.value());
        values.push(s.value());
        assert!(values.len() <= 7, "more pivots than bases");
    }
    assert_eq!(values, f(&[0, 28, 33]));
    assert_eq!((s.point(), s.prices()), (f(&[3, 2]), f(&[2, 1])));
    Ok(())
}

#[test]
fn the_other_two_answers() -> Result<(), Box<dyn Error>> {
    let unbounded = Problem::new(&[f(&[1, -1])], f(&[1]), f(&[1, 1]))?;
    assert_eq!(
        simplex(&unbounded)?,
        Outcome::Unbounded {
            x: f(&[1, 0]),
            ray: f(&[1, 1])
        }
    );
    let refused = Problem::new(&[f(&[1, 1]), f(&[1, 0])], f(&[2, -1]), f(&[1, 1]))?;
    assert_eq!(
        simplex(&refused)?,
        Outcome::InfeasibleOrigin { rows: vec![1] }
    );
    Ok(())
}

#[test]
fn a_number_too_large_says_to_use_a_solver() -> Result<(), Box<dyn Error>> {
    let big = 1i128 << 100;
    let p = Problem::new(
        &[vec![Fraction::new(1, big)?]],
        vec![Fraction::new(big, 1)?],
        f(&[1]),
    )?;
    let err = simplex(&p).expect_err("2^200 does not fit");
    assert_eq!(err, LpError::TooLarge);
    assert_eq!(
        err.to_string(),
        "too large for exact arithmetic: use a solver"
    );
    Ok(())
}

#[test]
fn the_cheapest_flows_potentials_bound_it_exactly() -> Result<(), Box<dyn Error>> {
    // s = 0, a = 1, b = 2, t = 3; capacities 3, 3, 3, 3, 4 and costs 4, 4, 2, 4, 3; four units.
    let g = Digraph::new(4, &[(0, 1), (0, 2), (1, 2), (1, 3), (2, 3)])?;
    let net = Network::new(g, vec![3u64, 3, 3, 3, 4], 0, 3)?;
    let cost = [4, 4, 2, 4, 3];
    let answer = min_cost_flow(&net, &cost, 4)?;
    let b = flow_bound(&net, &cost, &answer.potentials, answer.value, &answer.flow)?;
    assert_eq!((b.bound, answer.cost), (29, 29));
    assert!(b.complementary_slackness);
    Ok(())
}

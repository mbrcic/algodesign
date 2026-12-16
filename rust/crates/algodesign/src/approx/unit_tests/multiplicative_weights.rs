use super::*;
use proptest::prelude::*;

/// Three options, four rounds of costs in {-1, 0, 1}.
fn four_rounds() -> Vec<Vec<f64>> {
    vec![
        vec![0.0, 1.0, -1.0],
        vec![1.0, -1.0, 0.0],
        vec![-1.0, 0.0, 1.0],
        vec![1.0, 1.0, -1.0],
    ]
}

fn near(a: f64, b: f64) -> bool {
    (a - b).abs() < 1e-12
}

// Lean: AlgoDesignTests.Approx.MultiplicativeWeights, the four rounds with e^(-eta) = 1/2
#[test]
fn hedge_with_eta_ln_2_reports_the_exact_distributions() {
    let run = hedge(&four_rounds(), 2f64.ln()).unwrap();
    let want = [
        [1.0 / 3.0, 1.0 / 3.0, 1.0 / 3.0],
        [2.0 / 7.0, 1.0 / 7.0, 4.0 / 7.0],
        [1.0 / 7.0, 2.0 / 7.0, 4.0 / 7.0],
        [1.0 / 3.0, 1.0 / 3.0, 1.0 / 3.0],
    ];
    for (got, want) in run.distributions.iter().zip(&want) {
        assert!(got.iter().zip(want).all(|(&a, &b)| near(a, b)), "{got:?}");
    }
    let expected = [0.0, 1.0 / 7.0, 3.0 / 7.0, 1.0 / 3.0];
    assert!(run
        .expected
        .iter()
        .zip(&expected)
        .all(|(&a, &b)| near(a, b)));
    assert!(near(run.total, 19.0 / 21.0));
    // The linear update w (1 - eta c), not this method, gives about 1.1146.
    assert!((run.total - 1.1146).abs() > 0.1);
}

#[test]
fn every_state_of_a_run_is_valid_and_the_weights_follow_the_past_costs() {
    let mut s = State::start(3, 2f64.ln()).unwrap();
    assert_eq!(s.check_valid(), None);
    for row in four_rounds() {
        s.round(&row).unwrap();
        assert_eq!(s.check_valid(), None);
    }
    // Every option's past cost is 1, 1, -1: weights 1/2, 1/2, 2.
    assert_eq!(s.past_costs(), &[1.0, 1.0, -1.0]);
    assert!(near(s.weights()[0], 0.5) && near(s.weights()[2], 2.0));
}

// Lean: refusesOutOfRange
#[test]
fn a_cost_outside_the_range_is_refused_and_the_state_kept() {
    let mut s = State::start(2, 0.5).unwrap();
    let before = s.clone();
    assert_eq!(
        s.round(&[0.0, 1.5]),
        Err(ApproxError::CostOutOfRange { option: 1 })
    );
    assert_eq!(
        s.round(&[f64::NAN, 0.0]),
        Err(ApproxError::CostOutOfRange { option: 0 })
    );
    assert_eq!(
        s.round(&[0.0]),
        Err(ApproxError::CostCount {
            options: 2,
            costs: 1
        })
    );
    assert_eq!(s, before);
    assert_eq!(s.round(&[-1.0, 1.0]).map(|c| c == 0.0), Ok(true));
}

#[test]
fn a_rate_that_is_not_a_number_is_refused() {
    assert_eq!(State::start(2, f64::NAN), Err(ApproxError::Rate));
    assert_eq!(State::start(2, f64::INFINITY), Err(ApproxError::Rate));
    assert!(State::start(2, -0.5).is_ok());
}

#[test]
fn no_options_and_no_rounds_answer_zero() {
    let mut s = State::start(0, 1.0).unwrap();
    assert_eq!(s.round(&[]), Ok(0.0));
    assert_eq!(s.check_valid(), None);
    let run = hedge(&[], 1.0).unwrap();
    assert_eq!((run.total, run.expected.len()), (0.0, 0));
    assert_eq!(tuned_rate(0, 10), 0.0);
}

#[test]
fn each_piece_fails_alone_on_a_state_built_from_its_parts() {
    let eta = 2f64.ln();
    // past costs 1 and 0: weights 1/2 and 1, distribution 1/3 and 2/3.
    let good = State::from_parts(
        eta,
        vec![1.0, 0.0],
        vec![0.5, 1.0],
        vec![1.0 / 3.0, 2.0 / 3.0],
    );
    assert_eq!(good.check_valid(), None);
    let weight = State::from_parts(
        eta,
        vec![1.0, 0.0],
        vec![1.0, 2.0],
        vec![1.0 / 3.0, 2.0 / 3.0],
    );
    assert!(!weight.is_weights_from_past_cost() && weight.is_distribution_is_normalized());
    assert_eq!(
        weight.check_valid(),
        Some("invariant 1 (weights_from_past_cost)")
    );
    let dist = State::from_parts(eta, vec![1.0, 0.0], vec![0.5, 1.0], vec![0.5, 0.5]);
    assert!(dist.is_weights_from_past_cost() && !dist.is_distribution_is_normalized());
    assert_eq!(
        dist.check_valid(),
        Some("invariant 2 (distribution_is_normalized)")
    );
    let short = State::from_parts(eta, vec![1.0, 0.0], vec![0.5], vec![1.0]);
    assert!(!short.is_weights_from_past_cost());
}

#[test]
fn a_part_off_by_one_in_ten_million_fails_its_piece() {
    // 1e-7 relative is 100 times TOLERANCE: a check within 1e-6 or 1e-3 would pass these states.
    let eta = 2f64.ln();
    let off = 1.0 + 1e-7;
    let thirds = vec![1.0 / 3.0, 2.0 / 3.0];
    let weight = State::from_parts(eta, vec![1.0, 0.0], vec![0.5 * off, 1.0], thirds.clone());
    assert!(!weight.is_weights_from_past_cost());
    assert_eq!(
        weight.check_valid(),
        Some("invariant 1 (weights_from_past_cost)")
    );
    let share = vec![off / 3.0, 2.0 / 3.0];
    let dist = State::from_parts(eta, vec![1.0, 0.0], vec![0.5, 1.0], share);
    assert!(dist.is_weights_from_past_cost() && !dist.is_distribution_is_normalized());
    assert_eq!(
        dist.check_valid(),
        Some("invariant 2 (distribution_is_normalized)")
    );
    // 1e-12 relative is within TOLERANCE.
    let near = State::from_parts(eta, vec![1.0, 0.0], vec![0.5 * (1.0 + 1e-12), 1.0], thirds);
    assert_eq!(near.check_valid(), None);
}

#[test]
fn the_pieces_answer_on_infinite_and_zero_parts() {
    let eta = 2f64.ln();
    // e^(eta * 2000) is past the largest f64: a stored weight of 5 is not it.
    let huge = State::from_parts(eta, vec![-2000.0], vec![5.0], vec![1.0]);
    assert!(!huge.is_weights_from_past_cost());
    let infinite = State::from_parts(eta, vec![-2000.0], vec![f64::INFINITY], vec![1.0]);
    assert!(infinite.is_weights_from_past_cost());
    // Every weight 0: every share would be 0/0.
    let zero = State::from_parts(eta, vec![0.0, 0.0], vec![0.0, 0.0], vec![0.5, 0.5]);
    assert!(!zero.is_weights_from_past_cost() && !zero.is_distribution_is_normalized());
}

#[test]
fn weights_leave_the_range_of_f64_and_the_distribution_stays_exact() {
    // eta times the past cost passes 745: both weights are 0, the distribution still even.
    let mut s = State::start(2, 100.0).unwrap();
    for _ in 0..8 {
        s.round(&[1.0, 1.0]).unwrap();
    }
    assert_eq!(s.weights(), vec![0.0, 0.0]);
    assert_eq!(s.distribution(), &[0.5, 0.5]);
    assert_eq!(s.check_valid(), None);
    // Past -709 the weights are infinite: the distribution is still the shares.
    let mut s = State::start(3, 1.0).unwrap();
    for _ in 0..1_000 {
        s.round(&[-1.0, -1.0, 0.0]).unwrap();
    }
    assert_eq!(s.weights()[0], f64::INFINITY);
    assert_eq!(s.distribution(), &[0.5, 0.5, 0.0]);
    assert_eq!(s.check_valid(), None);
}

#[test]
fn a_negative_rate_puts_the_weight_on_the_costliest_option_without_overflow() {
    let mut s = State::start(2, -1.0).unwrap();
    for _ in 0..1_000 {
        s.round(&[1.0, 0.0]).unwrap();
    }
    assert_eq!(s.weights(), vec![f64::INFINITY, 1.0]);
    assert_eq!(s.distribution(), &[1.0, 0.0]);
    assert_eq!(s.check_valid(), None);
    // A rate of 0 keeps the distribution even, whatever the costs.
    let mut s = State::start(4, 0.0).unwrap();
    s.round(&[1.0, -1.0, 0.5, 0.0]).unwrap();
    assert_eq!(s.distribution(), &[0.25; 4]);
}

#[test]
fn a_state_a_run_reaches_is_valid_even_where_eta_times_a_past_cost_overflows() {
    // At the largest finite rate every weight is 0 or infinite after one round: the check
    // judges the shares from the past costs, as the round computes them, not from the weights.
    for (eta, costs) in [
        (f64::MAX, [1.0, 1.0]),
        (f64::MAX, [1.0, 0.5]),
        (f64::MIN, [1.0, 1.0]),
        (f64::MIN, [-1.0, 0.5]),
    ] {
        let mut s = State::start(2, eta).unwrap();
        for _ in 0..2 {
            s.round(&costs).unwrap();
            assert_eq!(s.check_valid(), None, "eta {eta}, costs {costs:?}");
        }
    }
    let mut s = State::start(2, f64::MAX).unwrap();
    s.round(&[1.0, 1.0]).unwrap();
    s.round(&[1.0, 1.0]).unwrap();
    assert_eq!(s.distribution(), &[0.5, 0.5]);
}

/// The distribution `e^(-eta · past)` normalized, computed in exact terms from the past costs
/// with every exponent measured from the least, in `f64` only at the end.
fn exact_shares(eta: f64, past: &[f64]) -> Vec<f64> {
    let least = past.iter().copied().fold(f64::INFINITY, f64::min);
    let raw: Vec<f64> = past.iter().map(|&p| (-eta * (p - least)).exp()).collect();
    let total: f64 = raw.iter().sum();
    raw.iter().map(|&r| r / total).collect()
}

#[test]
fn a_long_run_whose_best_weight_is_subnormal_keeps_its_distribution() {
    // The best option's past cost grows past 745 / eta, so every weight is subnormal or 0, and
    // the distribution is still the normalized weights.
    let eta = 0.5;
    let mut s = State::start(3, eta).unwrap();
    for t in 0..4_000 {
        let c = [0.5, 0.75, if t % 2 == 0 { 1.0 } else { 0.5 }];
        s.round(&c).unwrap();
    }
    assert!(s.weights().iter().all(|&w| w < f64::MIN_POSITIVE));
    let want = exact_shares(eta, s.past_costs());
    for (d, w) in s.distribution().iter().zip(&want) {
        assert!((d - w).abs() <= 1e-12 * w.max(1e-300), "{d} against {w}");
    }
    assert_eq!(s.check_valid(), None);
}

proptest! {
    // Lean: regretWithinRate
    #[test]
    fn the_regret_is_within_the_bound_and_every_state_valid(
        n in 1usize..6,
        eta in 0.01f64..2.0,
        rows in prop::collection::vec(prop::collection::vec(-1.0f64..=1.0, 6), 0..40),
    ) {
        let costs: Vec<Vec<f64>> = rows.iter().map(|r| r[..n].to_vec()).collect();
        let mut s = State::start(n, eta).unwrap();
        let mut total = 0.0;
        for row in &costs {
            total += s.round(row).unwrap();
            prop_assert_eq!(s.check_valid(), None);
        }
        #[allow(clippy::cast_precision_loss)]
        let bound = (n as f64).ln() / eta + eta * costs.len() as f64;
        for i in 0..n {
            let best: f64 = costs.iter().map(|r| r[i]).sum();
            prop_assert!(total <= best + bound + 1e-9);
        }
    }

    // Lean: tunedRegret
    #[test]
    fn with_the_tuned_rate_the_regret_is_within_two_root_t_ln_n(
        n in 1usize..6,
        rows in prop::collection::vec(prop::collection::vec(-1.0f64..=1.0, 6), 1..40),
    ) {
        let costs: Vec<Vec<f64>> = rows.iter().map(|r| r[..n].to_vec()).collect();
        let run = hedge(&costs, tuned_rate(n, costs.len())).unwrap();
        #[allow(clippy::cast_precision_loss)]
        let bound = 2.0 * (costs.len() as f64 * (n as f64).ln()).sqrt();
        for i in 0..n {
            let best: f64 = costs.iter().map(|r| r[i]).sum();
            prop_assert!(run.total <= best + bound + 1e-9);
        }
    }
}

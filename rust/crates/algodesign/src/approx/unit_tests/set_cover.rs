use super::*;
use crate::approx::naive;
use proptest::prelude::*;

/// Integers as fractions.
fn f(v: &[i64]) -> Vec<Fraction> {
    v.iter().map(|&k| Fraction::from(k)).collect()
}

/// The fraction `a/b`.
fn q(a: i128, b: i128) -> Fraction {
    Fraction::new(a, b).unwrap()
}

/// Seven elements, five sets; the third step ties at 5 per element between sets 0 and 4.
fn fresh() -> Instance {
    let sets = [
        vec![3, 6],
        vec![0, 1, 5],
        vec![0, 4, 5],
        vec![1, 2],
        vec![4, 5, 6],
    ];
    Instance::new(7, &sets, f(&[10, 11, 4, 8, 5])).unwrap()
}

/// The vertex cover of a star as a set cover: six edges, the centre (set 0) on every edge, leaf
/// `e + 1` on edge `e`.
fn star() -> Instance {
    let mut sets = vec![(0..6).collect::<Vec<_>>()];
    sets.extend((0..6).map(|e| vec![e]));
    Instance::new(6, &sets, f(&[61, 60, 30, 20, 15, 12, 10])).unwrap()
}

/// Runs the method one step at a time, requiring every state to keep every piece and the kept
/// counts to equal their recomputation from the chosen sets; the steps and the last state.
fn run(instance: &Instance) -> (Vec<Step>, State<'_>) {
    let mut s = State::start(instance).unwrap();
    let mut steps = Vec::new();
    loop {
        assert_eq!(s.check_valid(), Ok(None), "after {steps:?}");
        let recomputed = State::from_parts(instance, s.chosen().to_vec(), s.prices().to_vec());
        assert_eq!(s, recomputed, "a kept count drifted after {steps:?}");
        let step = s.step().unwrap();
        steps.push(step);
        if step == Step::Done {
            return (steps, s);
        }
        assert!(steps.len() <= instance.m(), "more steps than sets");
    }
}

// Lean: AlgoDesignTests.Approx, the fresh instance
#[test]
fn fresh_instance_takes_sets_2_3_0_with_the_tie_to_the_lowest_index() {
    let instance = fresh();
    let (steps, s) = run(&instance);
    assert_eq!(
        steps,
        vec![
            Step::Take {
                set: 2,
                compared: 5
            },
            Step::Take {
                set: 3,
                compared: 4
            },
            Step::Take {
                set: 0,
                compared: 3
            },
            Step::Done,
        ]
    );
    let prices: Vec<Fraction> = s.prices().iter().map(|p| p.unwrap()).collect();
    let expected = vec![
        q(4, 3),
        q(4, 1),
        q(4, 1),
        q(5, 1),
        q(4, 3),
        q(4, 3),
        q(5, 1),
    ];
    assert_eq!(prices, expected);
    let cover = greedy_set_cover(&instance).unwrap();
    assert_eq!(
        (cover.chosen, cover.prices, cover.cost),
        (vec![2, 3, 0], expected, q(22, 1))
    );
    assert_eq!(naive::optimal_cover(&instance).unwrap().0, q(22, 1));
    assert_eq!(greedy_set_cover_with_comparisons(&instance).unwrap().1, 12);
}

// Lean: AlgoDesignTests.Approx, the star
#[test]
fn star_takes_the_six_leaves_cheapest_first_within_the_bound() {
    let instance = star();
    let cover = greedy_set_cover(&instance).unwrap();
    assert_eq!(cover.chosen, vec![6, 5, 4, 3, 2, 1]);
    assert_eq!(cover.cost, q(147, 1));
    let (opt, sets) = naive::optimal_cover(&instance).unwrap();
    assert_eq!((opt, sets), (q(61, 1), vec![0]));
    assert_eq!(instance.max_size(), 6);
    let bound = naive::harmonic(6).checked_mul(opt).unwrap();
    assert_eq!(bound, q(2989, 20));
    assert!(cover.cost <= bound);
}

// Lean: AlgoDesignTests.Approx, `lonely`; Lean: start_reports
#[test]
fn an_element_in_no_set_is_reported_lowest_first() {
    let instance = Instance::new(5, &[vec![0, 1], vec![3]], f(&[1, 1])).unwrap();
    assert_eq!(
        State::start(&instance),
        Err(ApproxError::Uncovered { element: 2 })
    );
    assert_eq!(
        greedy_set_cover(&instance),
        Err(ApproxError::Uncovered { element: 2 })
    );
}

// Lean: AlgoDesignTests.Approx, `negative`
#[test]
fn with_negative_costs_the_method_runs_and_the_bound_fails() {
    let instance = Instance::new(2, &[vec![0, 1], vec![0, 1]], f(&[-2, -3])).unwrap();
    let cover = greedy_set_cover(&instance).unwrap();
    assert_eq!((cover.chosen, cover.cost), (vec![1], q(-3, 1)));
    let both = q(-5, 1);
    assert!(cover.cost > naive::harmonic(2).checked_mul(both).unwrap());
}

// Lean: AlgoDesignTests.Approx, `skewed`
#[test]
fn skewed_prices_break_invariant_1_alone() {
    let instance = Instance::new(2, &[vec![0, 1], vec![0]], vec![q(2, 1), q(6, 5)]).unwrap();
    let s = State::from_parts(
        &instance,
        vec![0],
        vec![Some(q(2, 1)), Some(Fraction::ZERO)],
    );
    assert_eq!(s.is_prices_sum_to_cost(), Ok(false));
    assert_eq!(s.is_most_cost_effective(), Ok(true));
    assert_eq!(
        s.check_valid(),
        Ok(Some("invariant 1 (prices_sum_to_cost)"))
    );
}

#[test]
fn each_piece_has_a_state_that_breaks_it_alone() {
    let instance = fresh();
    let third = q(4, 3);
    let honest = vec![
        Some(third),
        None,
        None,
        None,
        Some(third),
        Some(third),
        None,
    ];
    let s = State::from_parts(&instance, vec![2], honest.clone());
    assert_eq!(s.check_valid(), Ok(None));
    // a covered element without its price: invariant 1 alone
    let mut missing = honest.clone();
    missing[0] = None;
    let s = State::from_parts(&instance, vec![2], missing);
    assert_eq!(
        s.check_valid(),
        Ok(Some("invariant 1 (prices_sum_to_cost)"))
    );
    assert_eq!(s.is_most_cost_effective(), Ok(true));
    // set 0 first, its elements priced at their share, 5 each: invariant 2 alone
    let mut first = vec![None; 7];
    first[3] = Some(q(5, 1));
    first[6] = Some(q(5, 1));
    let s = State::from_parts(&instance, vec![0], first);
    assert_eq!(
        s.check_valid(),
        Ok(Some("invariant 2 (most_cost_effective)"))
    );
    assert_eq!(s.is_prices_sum_to_cost(), Ok(true));
    // the same total split otherwise, not each element's share: invariant 1 alone
    let mut split = honest;
    split[0] = Some(q(2, 1));
    split[4] = Some(q(2, 3));
    let s = State::from_parts(&instance, vec![2], split);
    assert_eq!(
        s.check_valid(),
        Ok(Some("invariant 1 (prices_sum_to_cost)"))
    );
    assert_eq!(s.is_most_cost_effective(), Ok(true));
}

#[test]
fn instances_refuse_a_missing_cost_and_an_element_out_of_range() {
    assert_eq!(
        Instance::new(2, &[vec![0], vec![1]], f(&[1])),
        Err(ApproxError::Costs { sets: 2, costs: 1 })
    );
    assert_eq!(
        Instance::new(2, &[vec![0], vec![2]], f(&[1, 1])),
        Err(ApproxError::Element { set: 1, element: 2 })
    );
    let twice = Instance::new(2, &[vec![1, 0, 1]], f(&[1])).unwrap();
    assert_eq!(twice.set(0), &[0, 1]);
}

#[test]
fn no_elements_needs_no_set() {
    let instance = Instance::new(0, &[vec![], vec![]], f(&[1, 2])).unwrap();
    let (steps, _) = run(&instance);
    assert_eq!(steps, vec![Step::Done]);
    let cover = greedy_set_cover(&instance).unwrap();
    assert_eq!((cover.chosen, cover.cost), (vec![], Fraction::ZERO));
}

#[test]
fn a_cost_per_element_too_large_is_an_error() {
    let huge = Fraction::new(1, i128::MAX).unwrap();
    let instance = Instance::new(2, &[vec![0, 1]], vec![huge]).unwrap();
    assert_eq!(greedy_set_cover(&instance), Err(ApproxError::TooLarge));
}

#[test]
fn the_plain_loop_may_refuse_as_too_large_where_the_queue_answers() {
    // After set 0, the plain loop computes set 2's cost per newly covered element,
    // 3/(2 (2^126 + 1)), whose denominator does not fit an i128; the queue never recomputes
    // that key, since set 1 at 0 per element comes first. Where both answer, both take the same
    // sets.
    let tiny = q(3, (1i128 << 126) + 1);
    let costs = vec![Fraction::ZERO, Fraction::ZERO, tiny];
    let instance = Instance::new(3, &[vec![0], vec![1, 2], vec![0, 1, 2]], costs).unwrap();
    let cover = greedy_set_cover(&instance).unwrap();
    assert_eq!((cover.chosen, cover.cost), (vec![0, 1], Fraction::ZERO));
    assert_eq!(
        greedy_set_cover_with_comparisons(&instance),
        Err(ApproxError::TooLarge)
    );
}

/// Instances of up to 6 elements and 7 sets, costs halves from 0 to 10, each element placed in
/// one set at least unless `holes` is set.
fn instances(holes: bool) -> impl Strategy<Value = Instance> {
    (0usize..=6, 1usize..=7).prop_flat_map(move |(n, m)| {
        let sets = prop::collection::vec(prop::collection::vec(0..n.max(1), 0..=n), m);
        let costs = prop::collection::vec(0i64..=20, m);
        let homes = prop::collection::vec(0..m, n);
        (sets, costs, homes).prop_map(move |(mut sets, costs, homes)| {
            if n == 0 {
                sets.iter_mut().for_each(Vec::clear);
            }
            if !holes {
                for (e, &j) in homes.iter().enumerate() {
                    sets[j].push(e);
                }
            }
            let costs = costs.iter().map(|&c| q(i128::from(c), 2)).collect();
            Instance::new(n, &sets, costs).unwrap()
        })
    })
}

proptest! {
    // Lean: contract (coversWithinRatio, pricesBoundOpt, oneStepPerSet, comparesRemaining)
    #[test]
    fn every_run_is_valid_and_within_the_bound(instance in instances(false)) {
        let (steps, s) = run(&instance);
        let m = instance.m();
        for (k, step) in steps.iter().enumerate() {
            if let Step::Take { compared, .. } = step {
                prop_assert_eq!(*compared, m - k);
            }
        }
        let cover = greedy_set_cover(&instance).unwrap();
        prop_assert_eq!(&cover.chosen, &s.chosen().to_vec());
        prop_assert!(s.prices().iter().all(Option::is_some));
        let total = cover.prices.iter().fold(Fraction::ZERO, |a, &p| a.checked_add(p).unwrap());
        prop_assert_eq!(total, cover.cost);
        let h = naive::harmonic(instance.max_size());
        let (opt, _) = naive::optimal_cover(&instance).unwrap();
        prop_assert!(cover.cost <= h.checked_mul(opt).unwrap());
        for j in 0..m {
            let paid = instance.set(j).iter()
                .fold(Fraction::ZERO, |a, &e| a.checked_add(cover.prices[e]).unwrap());
            prop_assert!(paid <= h.checked_mul(instance.cost(j)).unwrap());
        }
    }

    // Lean: reportsUncovered
    #[test]
    fn the_start_refuses_exactly_the_lowest_element_in_no_set(instance in instances(true)) {
        let lonely = (0..instance.n())
            .find(|&e| (0..instance.m()).all(|j| !instance.set(j).contains(&e)));
        match (lonely, State::start(&instance)) {
            (Some(element), Err(err)) => prop_assert_eq!(err, ApproxError::Uncovered { element }),
            (None, Ok(_)) => {}
            (lonely, start) => prop_assert!(false, "{lonely:?} against {start:?}"),
        }
    }
}

/// How many steps of the plain loop on `instance` find two or more sets tied for the least cost
/// per newly covered element.
fn tie_steps(instance: &Instance) -> usize {
    let mut s = State::start(instance).unwrap();
    let mut ties = 0;
    loop {
        let priced: Vec<bool> = s.prices().iter().map(Option::is_some).collect();
        let keys: Vec<Fraction> = (0..instance.m())
            .filter(|j| !s.chosen().contains(j))
            .filter_map(|j| {
                let new = instance.set(j).iter().filter(|&&e| !priced[e]).count();
                (new > 0).then(|| per_element(instance.cost(j), new).unwrap())
            })
            .collect();
        if let Some(&least) = keys.iter().min() {
            ties += usize::from(keys.iter().filter(|&&k| k == least).count() > 1);
        }
        if s.step().unwrap() == Step::Done {
            return ties;
        }
    }
}

/// A number below `k` drawn from `rng`.
fn below(rng: &mut crate::rng::SplitMix64, k: usize) -> usize {
    usize::try_from(rng.next_u64() % k as u64).unwrap()
}

/// The agreement corpus: the lazy queue of `greedy_set_cover` against the plain loop of
/// `greedy_set_cover_with_comparisons` on many small instances, sets of 1 to 3 elements and costs
/// from 0 to 4 in halves, so that keys tie often and the lowest index decides; then instances
/// with negative costs, which the plain loop answers, and with denominators near the fraction's
/// limit, where the queue may answer what the plain loop finds too large but never the reverse.
#[test]
fn the_lazy_queue_takes_the_plain_loops_sets_and_prices() {
    let mut rng = crate::rng::SplitMix64::new(0x5E7C_0FE2);
    let (mut equal, mut ties, mut negative, mut refused, mut only_lazy) = (0, 0, 0, 0, 0);
    for case in 0..20_000 {
        let n = below(&mut rng, 9);
        let m = 1 + below(&mut rng, 8);
        let mut sets = vec![Vec::new(); m];
        for set in &mut sets {
            for _ in 0..1 + below(&mut rng, 3) {
                if n > 0 {
                    set.push(below(&mut rng, n));
                }
            }
        }
        for e in 0..n {
            sets[below(&mut rng, m)].push(e);
        }
        let mut costs = Vec::with_capacity(m);
        for _ in 0..m {
            let k = i128::try_from(below(&mut rng, 9)).unwrap();
            costs.push(match case % 10 {
                9 => q(k - 4, 2),
                8 => q(1 + k, 1 << (100 + below(&mut rng, 27))),
                _ => q(k, 2),
            });
        }
        let instance = Instance::new(n, &sets, costs).unwrap();
        let plain = greedy_set_cover_with_comparisons(&instance).map(|(cover, _)| cover);
        let lazy = greedy_set_cover(&instance);
        match (&plain, &lazy) {
            (Ok(p), Ok(l)) => {
                assert_eq!(p, l, "instance {case}: {instance:?}");
                equal += 1;
                negative += usize::from((0..m).any(|j| instance.cost(j) < Fraction::ZERO));
                if case % 10 < 8 {
                    ties += tie_steps(&instance);
                }
            }
            (Err(p), Err(l)) => {
                assert_eq!(p, l, "instance {case}: {instance:?}");
                refused += 1;
            }
            (Err(ApproxError::TooLarge), Ok(_)) => only_lazy += 1,
            _ => panic!("instance {case}: plain {plain:?}, lazy {lazy:?}"),
        }
    }
    assert_eq!(
        (equal, ties, negative, refused, only_lazy),
        (19_872, 4_343, 1_667, 128, 0)
    );
}

use super::*;
use crate::approx::naive;
use proptest::prelude::*;

fn f(v: &[i64]) -> Vec<Fraction> {
    v.iter().map(|&k| Fraction::from(k)).collect()
}

fn half() -> Fraction {
    Fraction::new(1, 2).unwrap()
}

/// Streets 10, 12, 15, 20, 30, 60 as elements 0 to 5; set 0 the plaza zone, all six, at 61; sets
/// 1 to 6 the solo zones, one street each, at the street's number.
fn plaza() -> Instance {
    let mut sets = vec![(0..6).collect::<Vec<_>>()];
    sets.extend((0..6).map(|k| vec![k]));
    Instance::new(6, &sets, f(&[61, 10, 12, 15, 20, 30, 60])).unwrap()
}

/// Three streets around a small square, and three zones of cost 1, each covering two.
fn square() -> Instance {
    Instance::new(3, &[vec![0, 1], vec![1, 2], vec![0, 2]], f(&[1, 1, 1])).unwrap()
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

fn covers(instance: &Instance, chosen: &[usize]) -> bool {
    let mut covered = vec![false; instance.n()];
    for &i in chosen {
        for &e in instance.set(i) {
            covered[e] = true;
        }
    }
    covered.iter().all(|&c| c)
}

fn times(k: usize, a: Fraction) -> Fraction {
    Fraction::from(i64::try_from(k).unwrap())
        .checked_mul(a)
        .unwrap()
}

#[test]
fn the_plaza_lp_takes_the_plaza_zone_alone_and_rounding_buys_it_at_61() {
    let answer = lp_rounding(&plaza()).unwrap();
    assert_eq!(answer.x, f(&[1, 0, 0, 0, 0, 0, 0]));
    assert_eq!(answer.lp_value, Fraction::from(61));
    assert_eq!((answer.chosen, answer.cost), (vec![0], Fraction::from(61)));
}

#[test]
fn the_square_lp_is_one_half_on_every_zone_and_rounding_takes_all_three() {
    let answer = lp_rounding(&square()).unwrap();
    assert_eq!(answer.x, vec![half(); 3]);
    assert_eq!(answer.lp_value, Fraction::new(3, 2).unwrap());
    assert_eq!(frequency(&square()), 2);
    assert_eq!(
        (answer.chosen, answer.cost),
        (vec![0, 1, 2], Fraction::from(3))
    );
}

#[test]
fn the_permit_map_rounds_to_p1_p2_p3_p5_at_the_optimum() {
    let instance = permits();
    let (opt, _) = naive::optimal_cover(&instance).unwrap();
    assert_eq!((opt, frequency(&instance)), (Fraction::from(20), 3));
    let answer = lp_rounding(&instance).unwrap();
    assert!(covers(&instance, &answer.chosen));
    assert!(answer.lp_value <= opt);
    assert!(answer.cost <= times(frequency(&instance), answer.lp_value));
    assert_eq!(
        (answer.chosen, answer.cost, answer.lp_value),
        (vec![0, 1, 2, 4], Fraction::from(20), Fraction::from(20))
    );
    let drawn = randomized_rounding(&instance, 0).unwrap();
    assert!(covers(&instance, &drawn.chosen));
    assert!(drawn.cost <= times(2 * trials_per_batch(8), opt));
}

#[test]
fn the_square_randomized_cover_takes_two_zones_for_each_seed_shown() {
    let chosen: Vec<Vec<usize>> = (0..5)
        .map(|seed| randomized_rounding(&square(), seed).unwrap().chosen)
        .collect();
    assert_eq!(
        chosen,
        vec![vec![1, 2], vec![0, 1], vec![1, 2], vec![0, 1], vec![0, 1]]
    );
}

#[test]
fn the_square_with_seed_22_returns_the_covering_batch_alone() {
    // Seed 22's first batch leaves a street uncovered and takes a zone the covering batch does
    // not: the answer is the covering batch, not the union of every batch drawn.
    let answer = randomized_rounding(&square(), 22).unwrap();
    assert_eq!(
        (answer.chosen, answer.cost),
        (vec![0, 1], Fraction::from(2))
    );
}

#[test]
fn no_element_gives_the_empty_cover() {
    let instance = Instance::new(0, &[vec![]], f(&[2])).unwrap();
    assert!(lp_rounding(&instance).unwrap().chosen.is_empty());
    let answer = randomized_rounding(&instance, 7).unwrap();
    assert!(answer.chosen.is_empty());
    assert_eq!(
        (answer.cost, answer.lp_value),
        (Fraction::ZERO, Fraction::ZERO)
    );
    assert_eq!(trials_per_batch(0), 0);
}

#[test]
fn an_element_in_no_set_is_named() {
    let instance = Instance::new(3, &[vec![0], vec![2]], f(&[1, 1])).unwrap();
    assert_eq!(
        solve_cover_lp(&instance),
        Err(ApproxError::Uncovered { element: 1 })
    );
}

#[test]
fn a_negative_cost_is_refused_since_the_lp_is_unbounded() {
    let instance = Instance::new(1, &[vec![0], vec![0]], f(&[1, -1])).unwrap();
    assert_eq!(
        lp_rounding(&instance),
        Err(ApproxError::NegativeCost { set: 1 })
    );
}

#[test]
fn the_floor_table_increases_and_reaches_past_every_usize() {
    assert!(FLOOR_EXP.windows(2).all(|w| w[0] < w[1]));
    assert!(FLOOR_EXP[46] >= 2 * u128::from(u64::MAX));
    assert!(FLOOR_EXP[45] < 2 * u128::from(u64::MAX));
}

#[test]
fn the_floor_table_matches_f64_exp_where_f64_is_exact_enough() {
    // e^k below 2^40 has its fraction part known to far better than 0.01 in f64, and no entry
    // there has its fraction part within 0.03 of an integer.
    for (k, &floor) in FLOOR_EXP.iter().enumerate().take(28) {
        let k = i32::try_from(k).unwrap();
        assert_eq!(
            std::f64::consts::E.powi(k).floor() as u128,
            floor,
            "k = {k}"
        );
    }
}

#[test]
fn trials_per_batch_steps_up_exactly_past_each_floor() {
    for (k, &floor) in FLOOR_EXP.iter().enumerate().skip(1) {
        let last = usize::try_from(floor / 2).unwrap_or(usize::MAX);
        if last == usize::MAX {
            assert_eq!(trials_per_batch(last), k);
            continue;
        }
        assert_eq!(
            (trials_per_batch(last), trials_per_batch(last + 1)),
            (k, k + 1)
        );
    }
}

#[test]
fn the_coin_threshold_is_the_ceiling_of_x_times_two_to_the_64() {
    let two64 = 1u128 << 64;
    assert_eq!(coin_threshold(Fraction::ZERO), 0);
    assert_eq!(coin_threshold(Fraction::from(1)), two64);
    assert_eq!(coin_threshold(Fraction::from(3)), two64);
    assert_eq!(coin_threshold(half()), two64 / 2);
    assert_eq!(coin_threshold(Fraction::new(1, 3).unwrap()), two64 / 3 + 1);
    let tiny = Fraction::new(1, 1i128 << 100).unwrap();
    assert_eq!(coin_threshold(tiny), 1);
    let near_one = Fraction::new(i128::MAX - 1, i128::MAX).unwrap();
    assert_eq!(coin_threshold(near_one), two64);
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
    // Lean: LPRounding.lpRounding_covers, LPRounding.lpRounding_le_f_lp
    #[test]
    fn threshold_rounding_covers_within_f_times_the_lp_value(instance in instances()) {
        let answer = lp_rounding(&instance).unwrap();
        prop_assert!(covers(&instance, &answer.chosen));
        prop_assert!(answer.chosen.windows(2).all(|w| w[0] < w[1]));
        prop_assert_eq!(answer.cost, cost_of(&instance, &answer.chosen).unwrap());
        prop_assert!(answer.cost <= times(frequency(&instance), answer.lp_value));
        prop_assert!(answer.x.iter().all(|&xi| xi >= Fraction::ZERO));
        for e in 0..instance.n() {
            let held = instance
                .containing(e)
                .iter()
                .fold(Fraction::ZERO, |s, &i| s.checked_add(answer.x[i]).unwrap());
            prop_assert!(held >= Fraction::from(1));
        }
        let value = (0..instance.m()).fold(Fraction::ZERO, |s, i| {
            s.checked_mul_add(instance.cost(i), answer.x[i]).unwrap()
        });
        prop_assert_eq!(answer.lp_value, value);
        let (opt, _) = naive::optimal_cover(&instance).unwrap();
        prop_assert!(answer.lp_value <= opt);
    }

    // Lean: RandomizedRounding.returned_covers
    #[test]
    fn randomized_rounding_covers_and_its_seed_reproduces_it(
        instance in instances(),
        seed in any::<u64>(),
    ) {
        let answer = randomized_rounding(&instance, seed).unwrap();
        prop_assert!(covers(&instance, &answer.chosen));
        prop_assert!(answer.chosen.windows(2).all(|w| w[0] < w[1]));
        prop_assert_eq!(answer.cost, cost_of(&instance, &answer.chosen).unwrap());
        prop_assert_eq!(randomized_rounding(&instance, seed).unwrap(), answer);
    }

    #[test]
    fn a_coin_takes_a_draw_exactly_when_u_over_two_to_the_64_is_below_x(
        num in 0i128..1000,
        den in 1i128..1000,
        u in any::<u64>(),
    ) {
        let x = Fraction::new(num, den).unwrap();
        let below = if num >= den {
            true
        } else {
            u128::from(u) * den.unsigned_abs() < num.unsigned_abs() << 64
        };
        prop_assert_eq!(u128::from(u) < coin_threshold(x), below);
    }
}

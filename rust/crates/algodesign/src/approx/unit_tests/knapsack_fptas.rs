use super::*;
use crate::approx::naive;
use proptest::prelude::*;

fn f(v: &[i64]) -> Vec<Fraction> {
    v.iter().map(|&k| Fraction::from(k)).collect()
}

fn half() -> Fraction {
    Fraction::new(1, 2).unwrap()
}

// Lean: AlgoDesignTests.Approx.KnapsackFPTAS, the fresh instance
#[test]
fn fresh_instance_drops_the_heavy_item_and_keeps_the_lighter_of_two_equal_values() {
    let p = knapsack_fptas(
        &f(&[11, 56, 14, 16, 77]),
        &f(&[2, 3, 4, 5, 14]),
        Fraction::from(10),
        half(),
    )
    .unwrap();
    assert_eq!(p.scale, Fraction::from(7));
    assert_eq!(p.items, vec![0, 1, 2]);
    assert_eq!((p.value, p.weight), (Fraction::from(81), Fraction::from(9)));
    // The optimum is 83 (items 0, 1, 3), and 81 >= 83 / 2.
    let opt = naive::optimal_packing(&f(&[11, 56, 14, 16, 77]), &f(&[2, 3, 4, 5, 14]), 10.into());
    assert_eq!(opt, Fraction::from(83));
}

#[test]
fn no_item_fits_and_every_value_zero_give_the_empty_packing() {
    let p = knapsack_fptas(&f(&[5]), &f(&[3]), Fraction::from(2), half()).unwrap();
    assert!(p.items.is_empty() && p.scale == Fraction::ZERO);
    let p = knapsack_fptas(&f(&[0, 0]), &f(&[1, 1]), Fraction::from(2), half()).unwrap();
    assert!(p.items.is_empty() && p.value == Fraction::ZERO);
    let p = knapsack_fptas(&[], &[], Fraction::from(2), half()).unwrap();
    assert!(p.items.is_empty());
}

#[test]
fn bad_inputs_are_refused() {
    let one = f(&[1]);
    assert_eq!(
        knapsack_fptas(&one, &[], Fraction::from(1), half()),
        Err(ApproxError::Items {
            values: 1,
            weights: 0
        })
    );
    assert_eq!(
        knapsack_fptas(&f(&[-1]), &one, Fraction::from(1), half()),
        Err(ApproxError::Negative)
    );
    assert_eq!(
        knapsack_fptas(&one, &one, Fraction::from(-1), half()),
        Err(ApproxError::Negative)
    );
    assert_eq!(
        knapsack_fptas(&one, &one, Fraction::from(1), Fraction::ZERO),
        Err(ApproxError::Epsilon)
    );
}

#[test]
fn a_tiny_epsilon_whose_table_is_too_large_is_refused() {
    let tiny = Fraction::new(1, 1 << 40).unwrap();
    assert_eq!(
        knapsack_fptas(&f(&[5, 7]), &f(&[1, 1]), Fraction::from(2), tiny),
        Err(ApproxError::TooLarge)
    );
}

#[test]
fn a_table_whose_bits_pass_the_memory_limit_is_refused() {
    // 4095 items of value 1 and weight 1, capacity 5000, ε = 9999/10000: each rounded value is
    // ⌊4095 · 10000/9999⌋ = 4095, so the table has 4095² + 1 = 16,769,026 entries, below
    // TABLE_LIMIT, and 4095 · 16,769,026 bits, about eight times MEMORY_LIMIT bytes.
    let ones = f(&[1; 4095]);
    let eps = Fraction::new(9999, 10000).unwrap();
    assert_eq!(
        knapsack_fptas(&ones, &ones, Fraction::from(5000), eps),
        Err(ApproxError::TooLarge)
    );
    // 20 of them at ε = 1: K = 1/20, T = 400 + 1 entries, and all 20 are packed.
    let p = knapsack_fptas(
        &ones[..20],
        &ones[..20],
        Fraction::from(20),
        Fraction::from(1),
    );
    assert_eq!(p.map(|p| p.items.len()), Ok(20));
}

proptest! {
    // Lean: fptas_fits, fptas_value_ge
    #[test]
    fn the_packing_fits_and_is_within_one_minus_epsilon_of_the_optimum(
        items in prop::collection::vec((0i64..=60, 0i64..=12), 0..9),
        capacity in 0i64..=30,
        eps in prop::sample::select(vec![(1, 10), (1, 4), (1, 2), (3, 4), (1, 1), (2, 1)]),
    ) {
        let values: Vec<Fraction> = items.iter().map(|&(v, _)| Fraction::from(v)).collect();
        let weights: Vec<Fraction> = items.iter().map(|&(_, w)| Fraction::from(w)).collect();
        let eps = Fraction::new(eps.0, eps.1).unwrap();
        let cap = Fraction::from(capacity);
        let p = knapsack_fptas(&values, &weights, cap, eps).unwrap();
        prop_assert!(p.weight <= cap);
        prop_assert!(p.items.windows(2).all(|w| w[0] < w[1]));
        let sum = |xs: &[Fraction]| p.items.iter().fold(Fraction::ZERO, |s, &i| s.checked_add(xs[i]).unwrap());
        prop_assert_eq!((sum(&values), sum(&weights)), (p.value, p.weight));
        let opt = naive::optimal_packing(&values, &weights, cap);
        let bound = Fraction::from(1).checked_sub(eps).unwrap().checked_mul(opt).unwrap();
        prop_assert!(p.value >= bound);
    }
}

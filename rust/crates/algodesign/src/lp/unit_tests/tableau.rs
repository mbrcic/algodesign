use super::*;
use num_bigint::BigInt;
use proptest::prelude::*;

fn big(v: I256) -> BigInt {
    (BigInt::from(v.hi) << 128) + BigInt::from(v.lo)
}

/// Integers anywhere: small, near the top or the bottom, or any.
fn anywhere() -> impl Strategy<Value = i128> {
    prop_oneof![
        -1000i128..=1000,
        (i128::MAX - 1000)..=i128::MAX,
        (i128::MIN + 1)..=(i128::MIN + 1000),
        any::<i128>().prop_filter("not i128::MIN", |&v| v != i128::MIN),
    ]
}

#[test]
fn i256_reads_back_and_narrows() {
    assert_eq!(big(I256::from(-1)), BigInt::from(-1));
    assert_eq!(I256::from(i128::MAX).narrow(), Some(i128::MAX));
    assert_eq!(I256::from(i128::MIN).narrow(), None);
    assert_eq!(I256::mul(i128::MAX, 2).narrow(), None);
    assert_eq!(I256::mul(-3, 5).narrow(), Some(-15));
    assert_eq!(big(I256::mul(i128::MIN, i128::MIN)), BigInt::from(1) << 254);
}

#[test]
fn a_negative_pivot_entry_gives_the_same_tableau() {
    // One constraint -x ≤ -2 with the objective x: pivot on the -1, a dual pivot.
    let (mut t, mut d) = (vec![-1, 0, 0, -1, 1, -2], 1);
    pivot(&mut t, &mut d, 3, 1, 0).unwrap();
    // Divided by -1: x - s = 2, and the objective row 0 -1 2.
    assert_eq!((t, d), (vec![0, -1, 2, 1, -1, 2], 1));
    // Over the denominator 2: the row -3/2 x + s ≤ -2, the objective row -x.
    let (mut t, mut d) = (vec![-2, 0, 0, -3, 2, -4], 2);
    pivot(&mut t, &mut d, 3, 1, 0).unwrap();
    assert_eq!(d, 3);
    let read: Vec<Fraction> = t.iter().map(|&v| fraction(v, d)).collect();
    let want: Vec<Fraction> = ["0", "-2/3", "4/3", "1", "-2/3", "4/3"]
        .iter()
        .map(|s| s.parse().unwrap())
        .collect();
    assert_eq!(read, want);
}

#[test]
fn an_entry_past_128_bits_is_refused() {
    // With p = d = 1: (2^127 − 2) − (−1) · 2 does not fit.
    let (mut t, mut d) = (vec![i128::MAX - 1, -1, 0, 2, 1, 1], 1);
    assert_eq!(pivot(&mut t, &mut d, 3, 1, 1), Err(LpError::TooLarge));
}

#[test]
fn a_quotient_past_128_bits_is_refused() {
    assert_eq!(
        Divisor::new(3).exact_wide(I256::mul(3 << 100, 1 << 100)),
        None
    );
    assert_eq!(Divisor::new(1).exact_wide(I256::mul(i128::MAX, 2)), None);
    // i128::MIN fits, but no entry may be it.
    assert_eq!(
        Divisor::new(2).exact_wide(I256::mul(i128::MIN + 1, 2).sub(I256::from(2))),
        None
    );
}

#[test]
fn common_takes_the_least_common_denominator() {
    let v: Vec<Fraction> = ["1/2", "1/3", "-5/6", "2"]
        .iter()
        .map(|s| s.parse().unwrap())
        .collect();
    assert_eq!(common(&v), Some((vec![3, 2, -5, 12], 6)));
    let far = [
        Fraction::new(1, 1 << 100).unwrap(),
        Fraction::new(1, 3i128.pow(40)).unwrap(),
    ];
    assert_eq!(common(&far), None);
}

proptest! {
    #[test]
    fn products_and_differences_agree_with_big_integers(
        a in anywhere(), b in anywhere(), c in anywhere(), e in anywhere()
    ) {
        let (x, y) = (I256::mul(a, b), I256::mul(c, e));
        prop_assert_eq!(big(x), BigInt::from(a) * BigInt::from(b));
        prop_assert_eq!(big(x.sub(y)), BigInt::from(a) * BigInt::from(b) - BigInt::from(c) * BigInt::from(e));
        prop_assert_eq!(x.cmp(&y), big(x).cmp(&big(y)));
        for k in [0u32, 1, 7, 64, 127] {
            prop_assert_eq!(big(x.shr(k)), big(x) >> k);
        }
    }

    #[test]
    fn an_exact_division_is_the_quotient_or_refused(
        q in anywhere(), d in 1i128..=i128::MAX, small in 1i128..=1 << 40
    ) {
        // Any denominator, a small one, and the power of 2 in it.
        for d in [d, small, d & -d] {
            let div = Divisor::new(d);
            let n = I256::mul(q, d);
            prop_assert_eq!(div.exact_wide(n), Some(q));
            if let Some(n) = n.narrow() {
                prop_assert_eq!(div.exact(n), q);
            }
        }
    }

    #[test]
    fn ratios_compare_as_the_fractions(
        a in anywhere(), b in 1i128..=i128::MAX, c in anywhere(), e in 1i128..=i128::MAX
    ) {
        let (x, y) = (Ratio::new(a, b), Ratio::new(c, e));
        let want = (BigInt::from(a) * BigInt::from(e)).cmp(&(BigInt::from(c) * BigInt::from(b)));
        prop_assert_eq!(x.cmp(&y), want);
        prop_assert_eq!(x == y, want.is_eq());
    }
}

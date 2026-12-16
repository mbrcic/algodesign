use super::*;
use num_bigint::BigInt;
use num_rational::BigRational;
use proptest::prelude::*;

fn q(num: i128, den: i128) -> Fraction {
    Fraction::new(num, den).unwrap()
}

fn big(f: Fraction) -> BigRational {
    BigRational::new(BigInt::from(f.num()), BigInt::from(f.den()))
}

/// Whether `f` keeps the type's promise: reduced, `den > 0`, numerator not `i128::MIN`.
fn well_formed(f: Fraction) -> bool {
    f.den() > 0 && f.num() != i128::MIN && gcd(f.num().unsigned_abs(), f.den().unsigned_abs()) == 1
}

/// Whether the exact value `r` is a [`Fraction`]: its reduced parts fit, the numerator not `MIN`.
fn fits(r: &BigRational) -> bool {
    let max = BigInt::from(i128::MAX);
    let min = -max.clone();
    r.numer() >= &min && r.numer() <= &max && r.denom() <= &max
}

#[test]
fn new_reduces_and_moves_the_sign_to_the_numerator() {
    assert_eq!((q(6, 4).num(), q(6, 4).den()), (3, 2));
    assert_eq!((q(3, -6).num(), q(3, -6).den()), (-1, 2));
    assert_eq!((q(-3, -6).num(), q(-3, -6).den()), (1, 2));
    assert_eq!(q(0, -7), Fraction::ZERO);
    assert_eq!(Fraction::new(1, 0), Err(LpError::ZeroDenominator));
}

#[test]
fn new_refuses_what_has_no_negatable_numerator_or_fitting_denominator() {
    assert_eq!(Fraction::new(i128::MIN, 1), Err(LpError::TooLarge));
    assert_eq!(Fraction::new(1, i128::MIN), Err(LpError::TooLarge));
    // Reduced, both fit.
    assert_eq!(q(i128::MIN, 2).num(), i128::MIN / 2);
    assert_eq!(
        (q(2, i128::MIN).num(), q(2, i128::MIN).den()),
        (-1, -(i128::MIN / 2))
    );
    assert_eq!(q(i128::MIN, i128::MIN), q(1, 1));
}

#[test]
fn gcd_is_steins() {
    assert_eq!(gcd(0, 0), 0);
    assert_eq!(gcd(0, 12), 12);
    assert_eq!(gcd(12, 0), 12);
    assert_eq!(gcd(12, 18), 6);
    assert_eq!(gcd(1 << 127, 1 << 100), 1 << 100);
    assert_eq!(gcd(u128::MAX, u128::MAX - 1), 1);
    // Both below 2^64: the 64-bit path.
    assert_eq!(gcd(1 << 63, 3 << 62), 1 << 62);
    assert_eq!(gcd(u128::from(u64::MAX), u128::from(u64::MAX) - 1), 1);
    assert_eq!(gcd64(0, 7), 7);
    assert_eq!(gcd64(u64::MAX, 3), 3);
}

#[test]
fn wide_mul_is_the_full_product() {
    assert_eq!(wide_mul(u128::MAX, u128::MAX), (u128::MAX - 1, 1));
    assert_eq!(wide_mul(1 << 127, 2), (1, 0));
    assert_eq!(wide_mul(3, 5), (0, 15));
}

#[test]
fn overflow_is_none_never_a_wrap() {
    let max = q(i128::MAX, 1);
    assert_eq!(max.checked_add(q(1, 1)), None);
    assert_eq!(max.checked_mul(q(i128::MAX - 1, 1)), None);
    assert_eq!(max.checked_div(q(1, 2)), None);
    // The difference would be i128::MIN, which the type refuses.
    assert_eq!(q(-i128::MAX, 1).checked_sub(q(1, 1)), None);
    // Denominators that multiply past i128::MAX.
    let p = q(1, i128::MAX);
    assert_eq!(p.checked_mul(q(1, 2)), None);
    assert_eq!(p.checked_add(q(1, 2)), None);
    assert_eq!(q(1, 1).checked_div(Fraction::ZERO), None);
}

#[test]
fn cross_reduction_keeps_products_that_fit() {
    // (MAX / 3) · (3 / MAX) would overflow multiplied straight; reduced first it is 1.
    let big_third = q(i128::MAX / 3 * 3, 7);
    let back = q(7, i128::MAX / 3 * 3);
    assert_eq!(big_third.checked_mul(back), Some(q(1, 1)));
    assert_eq!(big_third.checked_div(big_third), Some(q(1, 1)));
}

#[test]
fn comparison_is_exact_near_the_top() {
    // x/(x-1) = 1 + 1/(x-1) is below (x-1)/(x-2) = 1 + 1/(x-2); the cross products overflow.
    let x = i128::MAX;
    let a = q(x, x - 1);
    let b = q(x - 1, x - 2);
    assert!(a < b);
    assert!(q(-x, x - 1) > q(-(x - 1), x - 2));
    assert!(q(-x, x - 1) < q(1, x));
    assert_eq!(a.cmp(&a), Ordering::Equal);
}

#[test]
fn printing_and_parsing() {
    assert_eq!(q(3, 2).to_string(), "3/2");
    assert_eq!(q(-3, 2).to_string(), "-3/2");
    assert_eq!(q(4, 2).to_string(), "2");
    assert_eq!("6/4".parse(), Ok(q(3, 2)));
    assert_eq!("-7".parse(), Ok(q(-7, 1)));
    assert_eq!("1/-2".parse(), Ok(q(-1, 2)));
    assert_eq!("3/0".parse::<Fraction>(), Err(LpError::ZeroDenominator));
    for bad in ["", "abc", "1/", "/2", "1/2/3", "1.5", " 1/2"] {
        assert_eq!(bad.parse::<Fraction>(), Err(LpError::Parse), "{bad:?}");
    }
    let huge = format!("{}0", i128::MAX);
    assert_eq!(huge.parse::<Fraction>(), Err(LpError::TooLarge));
    assert_eq!(
        i128::MIN.to_string().parse::<Fraction>(),
        Err(LpError::TooLarge)
    );
    assert_eq!(Fraction::from(i64::MIN), q(i128::from(i64::MIN), 1));
}

/// Small values: a numerator in -30..=30 and a denominator in 1..=12.
fn small() -> impl Strategy<Value = Fraction> {
    (-30i128..=30, 1i128..=12).prop_map(|(n, d)| q(n, d))
}

/// Values anywhere: small, near the top or the bottom, or any pair that reduces to a fraction.
fn anywhere() -> impl Strategy<Value = Fraction> {
    let part = prop_oneof![
        -1000i128..=1000,
        (i128::MAX - 1000)..=i128::MAX,
        (-i128::MAX)..=(-i128::MAX + 1000),
        any::<i128>(),
    ];
    (part.clone(), part).prop_filter_map("a fraction", |(n, d)| Fraction::new(n, d).ok())
}

/// Values whose parts lie near 2^64, of either sign.
fn middling() -> impl Strategy<Value = Fraction> {
    let part = prop_oneof![
        (1i128 << 60)..=(1i128 << 68),
        -(1i128 << 68)..=-(1i128 << 60)
    ];
    (part, (1i128 << 60)..=(1i128 << 68))
        .prop_filter_map("a fraction", |(n, d)| Fraction::new(n, d).ok())
}

/// Values whose parts lie at the edge of 64 bits, `i64::MIN` among them: the 64-bit path and the
/// path past it.
fn edge64() -> impl Strategy<Value = Fraction> {
    let (top, bottom) = (i128::from(i64::MAX), i128::from(i64::MIN));
    let part = prop_oneof![
        (top - 1000)..=(top + 1000),
        (bottom - 1000)..=(bottom + 1000),
        -1000i128..=1000,
    ];
    (part.clone(), part).prop_filter_map("a fraction", |(n, d)| Fraction::new(n, d).ok())
}

#[test]
fn a_sum_that_fits_is_not_refused() {
    // (2^126 + 1)/2 twice is 2^126 + 1, though 2 · (2^126 + 1) does not fit.
    let h = q((1 << 126) + 1, 2);
    assert_eq!(h.checked_add(h), Some(q((1 << 126) + 1, 1)));
    assert_eq!(
        h.checked_sub(q(-((1 << 126) + 1), 2)),
        Some(q((1 << 126) + 1, 1))
    );
}

#[test]
fn v_minus_a_product_that_does_not_fit_can_fit() {
    // With the primes p = 2^61 - 1 and r = 2^89 - 1: 1/p · (p + r)/r = 1/r + 1/p, whose
    // denominator p·r does not fit, and 1/p minus it is -1/r.
    let (p, r) = ((1i128 << 61) - 1, (1i128 << 89) - 1);
    let (v, b) = (q(1, p), q(p + r, r));
    assert_eq!(v.checked_mul(b), None);
    assert_eq!(v.checked_mul_sub(v, b), Some(q(-1, r)));
    assert_eq!(q(-1, r).checked_mul_add(v, b), Some(q(1, p)));
}

proptest! {
    #[test]
    fn small_arithmetic_agrees_with_cross_multiplication(a in small(), b in small()) {
        let (x, y, z, w) = (a.num(), a.den(), b.num(), b.den());
        let sum = a.checked_add(b).unwrap();
        prop_assert_eq!(sum.num() * y * w, (x * w + z * y) * sum.den());
        let diff = a.checked_sub(b).unwrap();
        prop_assert_eq!(diff.num() * y * w, (x * w - z * y) * diff.den());
        let product = a.checked_mul(b).unwrap();
        prop_assert_eq!(product.num() * y * w, x * z * product.den());
        if z != 0 {
            let quotient = a.checked_div(b).unwrap();
            prop_assert_eq!(quotient.num() * y * z, x * w * quotient.den());
        }
        prop_assert_eq!(a.cmp(&b), (x * w).cmp(&(z * y)));
        for r in [sum, diff, product] {
            prop_assert!(well_formed(r));
        }
    }

    #[test]
    fn small_arithmetic_laws(a in small(), b in small(), c in small()) {
        let add = |u: Fraction, v: Fraction| u.checked_add(v).unwrap();
        let mul = |u: Fraction, v: Fraction| u.checked_mul(v).unwrap();
        prop_assert_eq!(add(a, b), add(b, a));
        prop_assert_eq!(mul(a, b), mul(b, a));
        prop_assert_eq!(add(add(a, b), c), add(a, add(b, c)));
        prop_assert_eq!(mul(mul(a, b), c), mul(a, mul(b, c)));
        prop_assert_eq!(mul(a, add(b, c)), add(mul(a, b), mul(a, c)));
        prop_assert_eq!(a.checked_sub(a), Some(Fraction::ZERO));
        prop_assert_eq!(add(a.checked_sub(b).unwrap(), b), a);
        if b != Fraction::ZERO {
            prop_assert_eq!(mul(a.checked_div(b).unwrap(), b), a);
        }
    }

    #[test]
    fn arithmetic_anywhere_is_exact_or_none(a in anywhere(), b in anywhere(), c in anywhere()) {
        let (x, y, z) = (big(a), big(b), big(c));
        let ops: [(Option<Fraction>, BigRational); 5] = [
            (a.checked_add(b), &x + &y),
            (a.checked_sub(b), &x - &y),
            (a.checked_mul(b), &x * &y),
            (a.checked_mul_add(b, c), &x + &y * &z),
            (a.checked_mul_sub(b, c), &x - &y * &z),
        ];
        for (got, exact) in ops {
            match got {
                Some(r) => {
                    prop_assert!(well_formed(r));
                    prop_assert_eq!(big(r), exact);
                }
                // None only when the result does not fit.
                None => prop_assert!(!fits(&exact)),
            }
        }
        if b != Fraction::ZERO {
            let exact = &x / &y;
            match a.checked_div(b) {
                Some(r) => {
                    prop_assert!(well_formed(r));
                    prop_assert_eq!(big(r), exact);
                }
                None => prop_assert!(!fits(&exact)),
            }
        }
        prop_assert_eq!(a.cmp(&b), x.cmp(&y));
        prop_assert_eq!(a == b, x == y);
    }

    #[test]
    fn arithmetic_at_the_edge_of_64_bits_is_exact(a in edge64(), b in edge64(), c in edge64()) {
        let (x, y, z) = (big(a), big(b), big(c));
        let ops: [(Option<Fraction>, BigRational); 5] = [
            (a.checked_add(b), &x + &y),
            (a.checked_sub(b), &x - &y),
            (a.checked_mul(b), &x * &y),
            (a.checked_mul_add(b, c), &x + &y * &z),
            (a.checked_mul_sub(b, c), &x - &y * &z),
        ];
        for (got, exact) in ops {
            match got {
                Some(r) => {
                    prop_assert!(well_formed(r));
                    prop_assert_eq!(big(r), exact);
                }
                None => prop_assert!(!fits(&exact)),
            }
        }
        prop_assert_eq!(a.cmp(&b), x.cmp(&y));
    }

    #[test]
    fn middling_arithmetic_is_exact_or_none(a in middling(), b in middling(), c in middling()) {
        // Parts near 2^64: the products inside a sum and the product inside v ± b·c outgrow
        // 128 bits, while the results often fit.
        let (x, y, z) = (big(a), big(b), big(c));
        let ops: [(Option<Fraction>, BigRational); 4] = [
            (a.checked_add(b), &x + &y),
            (a.checked_sub(b), &x - &y),
            (a.checked_mul_add(b, c), &x + &y * &z),
            (a.checked_mul_sub(b, c), &x - &y * &z),
        ];
        for (got, exact) in ops {
            match got {
                Some(r) => {
                    prop_assert!(well_formed(r));
                    prop_assert_eq!(big(r), exact);
                }
                None => prop_assert!(!fits(&exact)),
            }
        }
    }

    #[test]
    fn printing_then_parsing_gives_the_value_back(a in anywhere()) {
        prop_assert_eq!(a.to_string().parse::<Fraction>(), Ok(a));
    }
}

/// A wide value from its limbs, lowest first.
fn wide_of<const L: usize>(v: &[u64]) -> Wide<L> {
    let mut limbs = [0u64; L];
    limbs[..v.len()].copy_from_slice(v);
    Wide(limbs)
}

/// A wide value as a big integer.
fn big_wide<const L: usize>(w: &Wide<L>) -> BigInt {
    w.0.iter()
        .rev()
        .fold(BigInt::from(0), |acc, &x| (acc << 64) + BigInt::from(x))
}

/// Whether a partial sum, in lowest terms, has a part of 512 bits or more.
fn past_512_bits(r: &BigRational) -> bool {
    let limit = BigInt::from(1) << 512;
    r.numer() >= &limit || r.numer() <= &-limit.clone() || r.denom() >= &limit
}

/// Factors anywhere, near 2^64, or integers near the top.
fn factor() -> impl Strategy<Value = Fraction> {
    prop_oneof![
        anywhere(),
        middling(),
        ((i128::MAX - 1000)..=i128::MAX, any::<bool>())
            .prop_map(|(n, negative)| q(if negative { -n } else { n }, 1)),
    ]
}

#[test]
fn a_sum_whose_denominator_reaches_512_bits_is_refused_though_it_comes_back() {
    // 2^e - 1 for exponents that share no factor: pairwise coprime, so the sum of the first k
    // reciprocals has their product as its denominator, 499 bits for four and 612 for five.
    let d: Vec<i128> = [127, 126, 125, 121, 113]
        .iter()
        .map(|&e| i128::MAX >> (127 - e))
        .collect();
    let one = q(1, 1);
    let up_and_down = |k: usize| {
        let mut terms = d[..k]
            .iter()
            .map(|&x| q(1, x))
            .chain(d[..k].iter().map(|&x| q(-1, x)));
        terms
            .try_fold(ExactSum::ZERO, |sum, t| sum.mul_add(t, one))
            .map(ExactSum::value)
    };
    assert_eq!(up_and_down(4), Some(Some(Fraction::ZERO)));
    assert_eq!(up_and_down(5), None);
}

proptest! {
    #[test]
    fn wide_division_shifts_and_gcd_agree_with_big_integers(
        a in prop::collection::vec(any::<u64>(), 0..=15),
        d in prop::collection::vec(any::<u64>(), 1..=15),
        k in 0usize..64,
        far in 0usize..1100,
    ) {
        let (x, y) = (wide_of::<16>(&a), wide_of::<16>(&d));
        prop_assume!(y != Wide::ZERO);
        let (bx, by) = (big_wide(&x), big_wide(&y));
        prop_assert_eq!(big_wide(&x.div(&y)), &bx / &by);
        prop_assert_eq!(big_wide(&x.shl(k)), &bx << k);
        prop_assert_eq!(big_wide(&x.shr(far)), &bx >> far);
        prop_assert_eq!(x.bits() as u64, bx.bits());
        // gcd(x, y) is y over the reduced denominator of x/y.
        let g = &by / BigRational::new(bx.clone(), by.clone()).denom();
        prop_assert_eq!(big_wide(&wide_gcd(x, y)), g.clone());
        prop_assert_eq!(big_wide(&wide_gcd(y, x)), g);
        prop_assert_eq!(x.resize::<8>().is_some(), a.len() <= 8 || a[8..].iter().all(|&v| v == 0));
    }

    #[test]
    fn an_exact_sum_is_exact_until_a_part_reaches_512_bits(
        terms in prop::collection::vec((factor(), factor()), 1..8)
    ) {
        let mut sum = Some(ExactSum::ZERO);
        let mut exact = BigRational::from_integer(BigInt::from(0));
        let mut refused = false;
        for (a, b) in terms {
            exact += big(a) * big(b);
            sum = sum.and_then(|s| s.mul_add(a, b));
            // A step fails exactly when its partial sum reaches 512 bits, and stays failed.
            refused |= past_512_bits(&exact);
            prop_assert_eq!(sum.is_none(), refused);
        }
        if let Some(s) = sum {
            match s.value() {
                Some(r) => {
                    prop_assert!(well_formed(r));
                    prop_assert_eq!(big(r), exact);
                }
                None => prop_assert!(!fits(&exact)),
            }
        }
    }
}

#[test]
fn a_sum_past_2_to_256_is_refused_not_cut_to_its_low_limbs() {
    // 2^-56 + 2^100 · 2^100: the numerator 1 + 2^256 does not fit, and its low limbs alone would
    // read as 1.
    let r = q(1, 1 << 56).checked_mul_add(q(1 << 100, 1), q(1 << 100, 1));
    assert_eq!(r, None);
}

#[test]
fn wide_division_reads_every_limb() {
    // 2^300 + 7 sets limb 4; by 3 the division runs 64 bits at a time, by 2^100 + 7 bit by bit.
    let x = Wide::<8>::from(7).add(&Wide::from(1).shl(300));
    let bx = big_wide(&x);
    for d in [3u128, (1 << 100) + 7] {
        let (quotient, remainder) = x.div_rem(d);
        assert_eq!(big_wide(&quotient), &bx / BigInt::from(d));
        assert_eq!(BigInt::from(remainder), &bx % BigInt::from(d));
    }
}

#[test]
fn a_borrow_runs_through_an_equal_limb() {
    // 1/3 - (2^64/3) · 2^64 = -(2^128 - 1)/3: the subtraction inside borrows through a limb that
    // equals the one below it.
    let r = q(1, 3).checked_mul_sub(q(1 << 64, 3), q(1 << 64, 1));
    assert_eq!(
        r,
        Some(q(-113_427_455_640_312_821_154_458_202_477_256_070_485, 1))
    );
}

#[test]
fn a_negative_second_factor_gives_the_product_its_sign() {
    // The mirror of v_minus_a_product_that_does_not_fit_can_fit: 1/p + 1/p · (-(p + r)/r) = -1/r,
    // with the product outgrowing 128 bits.
    let (p, r) = ((1i128 << 61) - 1, (1i128 << 89) - 1);
    assert_eq!(
        q(1, p).checked_mul_add(q(1, p), q(-(p + r), r)),
        Some(q(-1, r))
    );
}

#[test]
fn a_product_past_128_bits_is_cross_reduced_before_it_is_added() {
    // a = ((2^127 + 1)/3)/2 and b = 6 share the factor 2 across: a · b = 2^127 + 1 does not fit,
    // and -(2^126 + 2) plus it is 2^126 - 1, reduced.
    let a = q((i128::MAX / 3) + 1, 2);
    let r = q(-((1 << 126) + 2), 1).checked_mul_add(a, q(6, 1)).unwrap();
    assert_eq!(r, q((1 << 126) - 1, 1));
    assert_eq!(Fraction::new(r.num(), r.den()), Ok(r));
    assert!(well_formed(r));
}

// SPDX-License-Identifier: Apache-2.0
//! The duality certificate: a solution of a linear program and one dual price per constraint,
//! checked in one pass over the constraint matrix.
//!
//! A problem is in standard form: maximize `cᵀx` subject to `A x ≤ b` and `x ≥ 0`. Weighting
//! the constraints by prices `y ≥ 0` with `Aᵀ y ≥ c` and adding them bounds every feasible
//! objective value by `bᵀy`; a feasible solution that reaches the bound is optimal. The check
//! reads each entry `a` of row `i` and column `j` once, adding `a · x_j` to row `i`'s left-hand
//! side and `a · y_i` to column `j`'s weighted sum, then runs the four tests in order and reports
//! the first that fails (Vanderbei, *Linear Programming*, 5th ed., p. 69).
//!
//! **Sums past 128 bits.** Every sum the checks add up, a row's left-hand side, a column's
//! weighted sum or a dot product such as `cᵀx`, adds its products in order. A partial sum can
//! outgrow a [`Fraction`] while the whole sum fits, as `M + M - M` does for `M = i128::MAX`. When
//! one does, the sum is added up again exactly (for [`check`], the whole pass), its partial sums kept
//! in lowest terms on integers of up to 512 bits. So a check reports [`LpError::TooLarge`] only
//! when a sum it computes does not fit a [`Fraction`], or when one of that sum's partial sums, in
//! lowest terms, has a numerator or a denominator of `2^512` or more. The second needs fractions
//! with many different large denominators: when every number is an integer, a partial sum of `k`
//! products of numbers below `2^127` stays below `k · 2^254`.
//!
//! Lean counterpart: `AlgoDesign.LP.Duality` (`Duality/Spec.lean`, `Duality/Check.lean`).

use super::fraction::{ExactSum, Fraction};
use super::LpError;

/// A linear program in standard form: maximize `cᵀx` subject to `A x ≤ b` and `x ≥ 0`, with
/// `m` constraints and `n` variables, the matrix `A` stored row by row.
///
/// Lean: `Duality.Problem`, with the lengths of `WellFormed` holding by construction.
///
/// # Examples
///
/// ```
/// use algodesign::lp::{Fraction, Problem};
///
/// // maximize 7a + 6b subject to 2a + b ≤ 8, 3a + 4b ≤ 17
/// let f = |v: &[i64]| v.iter().map(|&k| Fraction::from(k)).collect::<Vec<_>>();
/// let p = Problem::new(&[f(&[2, 1]), f(&[3, 4])], f(&[8, 17]), f(&[7, 6])).unwrap();
/// assert_eq!((p.m(), p.n()), (2, 2));
/// ```
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Problem {
    /// The number of constraints.
    m: usize,
    /// The number of variables.
    n: usize,
    /// The constraint matrix, row by row, `m · n` entries.
    a: Vec<Fraction>,
    /// The right-hand sides, one per constraint.
    b: Vec<Fraction>,
    /// The objective coefficients, one per variable.
    c: Vec<Fraction>,
}

impl Problem {
    /// The problem with constraint matrix `rows`, right-hand sides `b` and objective `c`; the
    /// number of variables is `c.len()`.
    ///
    /// # Errors
    ///
    /// [`LpError::Shape`] naming the first row whose length is not `c.len()`, or the right-hand
    /// sides when there is not one per row.
    pub fn new(
        rows: &[Vec<Fraction>],
        b: Vec<Fraction>,
        c: Vec<Fraction>,
    ) -> Result<Self, LpError> {
        let (m, n) = (rows.len(), c.len());
        if let Some(index) = rows.iter().position(|row| row.len() != n) {
            return Err(LpError::Shape { what: "row", index });
        }
        if b.len() != m {
            return Err(LpError::Shape {
                what: "right-hand sides",
                index: b.len(),
            });
        }
        let a = rows.concat();
        Ok(Problem { m, n, a, b, c })
    }

    /// The number of constraints.
    #[must_use]
    pub fn m(&self) -> usize {
        self.m
    }

    /// The number of variables.
    #[must_use]
    pub fn n(&self) -> usize {
        self.n
    }

    /// Row `i` of the constraint matrix.
    ///
    /// # Panics
    ///
    /// If `i >= m`.
    #[must_use]
    pub fn row(&self, i: usize) -> &[Fraction] {
        assert!(i < self.m, "row {i} out of range 0..{}", self.m);
        &self.a[i * self.n..(i + 1) * self.n]
    }

    /// The right-hand sides, one per constraint.
    #[must_use]
    pub fn b(&self) -> &[Fraction] {
        &self.b
    }

    /// The objective coefficients, one per variable.
    #[must_use]
    pub fn c(&self) -> &[Fraction] {
        &self.c
    }
}

/// A problem, a solution `x` with one value per variable, and dual prices `y` with one per
/// constraint.
///
/// Lean: `Duality.Certificate`, with `WellFormed` holding by construction.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Certificate<'a> {
    /// The problem.
    problem: &'a Problem,
    /// The solution, one value per variable.
    x: Vec<Fraction>,
    /// The dual prices, one per constraint.
    y: Vec<Fraction>,
}

impl<'a> Certificate<'a> {
    /// The certificate of solution `x` and prices `y` for `problem`.
    ///
    /// # Errors
    ///
    /// [`LpError::Shape`] with `"values"` if `x` does not have one value per variable, or
    /// `"prices"` if `y` does not have one price per constraint.
    pub fn new(problem: &'a Problem, x: Vec<Fraction>, y: Vec<Fraction>) -> Result<Self, LpError> {
        if x.len() != problem.n {
            return Err(LpError::Shape {
                what: "values",
                index: x.len(),
            });
        }
        if y.len() != problem.m {
            return Err(LpError::Shape {
                what: "prices",
                index: y.len(),
            });
        }
        Ok(Certificate { problem, x, y })
    }

    /// The problem.
    #[must_use]
    pub fn problem(&self) -> &'a Problem {
        self.problem
    }

    /// The solution, one value per variable.
    #[must_use]
    pub fn x(&self) -> &[Fraction] {
        &self.x
    }

    /// The dual prices, one per constraint.
    #[must_use]
    pub fn y(&self) -> &[Fraction] {
        &self.y
    }

    /// Box invariant 1: the solution satisfies every constraint, and no variable is negative.
    /// Each row's left-hand side is summed along the row.
    ///
    /// Lean: `SolutionFeasible`.
    ///
    /// # Errors
    ///
    /// [`LpError::TooLarge`] if a left-hand side does not fit a [`Fraction`], or a partial sum of
    /// one reaches 512 bits (see the module doc).
    pub fn is_solution_feasible(&self) -> Result<bool, LpError> {
        let p = self.problem;
        for i in 0..p.m {
            if dot(p.row(i), &self.x)? > p.b[i] {
                return Ok(false);
            }
        }
        Ok(self.x.iter().all(|&v| v >= Fraction::ZERO))
    }

    /// Box invariant 2: no dual price is negative.
    ///
    /// Lean: `PricesNonNegative`.
    #[must_use]
    pub fn is_prices_non_negative(&self) -> bool {
        self.y.iter().all(|&v| v >= Fraction::ZERO)
    }

    /// Box invariant 3: the dual constraints hold: for each variable, its constraint
    /// coefficients weighted by the prices add up to at least its objective coefficient. Each
    /// column's weighted sum is summed down the column.
    ///
    /// Lean: `DualConstraintsHold`.
    ///
    /// # Errors
    ///
    /// [`LpError::TooLarge`] if a weighted sum does not fit a [`Fraction`], or a partial sum of one
    /// reaches 512 bits (see the module doc).
    pub fn is_dual_constraints_hold(&self) -> Result<bool, LpError> {
        let p = self.problem;
        for j in 0..p.n {
            let column: Vec<Fraction> = (0..p.m).map(|i| p.a[i * p.n + j]).collect();
            if dot(&column, &self.y)? < p.c[j] {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// The Lean `Valid`: all three of the box's invariants.
    ///
    /// # Errors
    ///
    /// As [`Certificate::check_valid`].
    pub fn is_valid(&self) -> Result<bool, LpError> {
        Ok(self.check_valid()?.is_none())
    }

    /// The first of the box's invariants the certificate breaks, by its label, or `None`. Where
    /// the other structures answer `Result<(), &str>`, this one can also run out of numbers, so
    /// the label sits inside the arithmetic's `Result`.
    ///
    /// # Errors
    ///
    /// [`LpError::TooLarge`] if a sum an invariant needs does not fit a [`Fraction`], or a partial
    /// sum of one reaches 512 bits (see the module doc).
    pub fn check_valid(&self) -> Result<Option<&'static str>, LpError> {
        Ok(if !self.is_solution_feasible()? {
            Some("invariant 1 (solution_feasible)")
        } else if !self.is_prices_non_negative() {
            Some("invariant 2 (prices_non_negative)")
        } else if !self.is_dual_constraints_hold()? {
            Some("invariant 3 (dual_constraints_hold)")
        } else {
            None
        })
    }
}

/// The verdict of a check: the certificate passes, or the first of the four tests fails.
///
/// Lean: `Duality.Verdict.pass`; the Lean verdict is pass or fail, and the failure is the first
/// test of `Duality.check` that is false.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Verdict {
    /// All four tests hold: the solution is optimal.
    Pass,
    /// A test fails; the first one, in the check's order.
    Fail(Failure),
}

impl Verdict {
    /// Whether the certificate passes.
    #[must_use]
    pub fn passed(self) -> bool {
        self == Verdict::Pass
    }

    /// The first test that fails, or `None` on a pass.
    #[must_use]
    pub fn failure(self) -> Option<Failure> {
        match self {
            Verdict::Pass => None,
            Verdict::Fail(failure) => Some(failure),
        }
    }
}

/// The first test a certificate fails, in the order the check runs them. Indices count from 0:
/// `Constraint(0)` is the first constraint.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Failure {
    /// Constraint `i`'s left-hand side exceeds its right-hand side.
    Constraint(usize),
    /// Variable `j`'s value is negative.
    NegativeValue(usize),
    /// Constraint `i`'s price is negative.
    NegativePrice(usize),
    /// Variable `j`'s weighted column is below its objective coefficient.
    NotDualFeasible(usize),
    /// The objective value `cᵀx` is not the dual objective value `bᵀy`.
    ValuesDiffer,
}

/// What the pass over the constraint matrix adds up.
#[derive(Debug, Clone, PartialEq, Eq)]
struct Sums {
    /// Each row's left-hand side, `A x`.
    lhs: Vec<Fraction>,
    /// Each column's weighted sum, `Aᵀ y`.
    weighted: Vec<Fraction>,
    /// How many entries were read; counted only when `COUNT` is set.
    reads: usize,
}

/// One pass over the constraint matrix, rows outside, columns inside: entry `a` of row `i` and
/// column `j` adds `a · x_j` to row `i`'s left-hand side and `a · y_i` to column `j`'s weighted
/// sum (Lean `Duality.pass`).
fn pass<const COUNT: bool>(t: &Certificate<'_>) -> Result<Sums, LpError> {
    let p = t.problem;
    let mut lhs = vec![Fraction::ZERO; p.m];
    let mut weighted = vec![Fraction::ZERO; p.n];
    let mut reads = 0;
    for (i, (&price, row_lhs)) in t.y.iter().zip(&mut lhs).enumerate() {
        let row = &p.a[i * p.n..(i + 1) * p.n];
        for ((&a, &value), column) in row.iter().zip(&t.x).zip(&mut weighted) {
            *row_lhs = mul_add(*row_lhs, a, value)?;
            *column = mul_add(*column, a, price)?;
            if COUNT {
                reads += 1;
            }
        }
    }
    Ok(Sums {
        lhs,
        weighted,
        reads,
    })
}

/// The pass again, for when a sum of [`pass`] outgrew a [`Fraction`] on its way: every sum is an
/// [`ExactSum`], so one that fits at the end is answered.
fn exact_pass<const COUNT: bool>(t: &Certificate<'_>) -> Result<Sums, LpError> {
    let p = t.problem;
    let mut lhs = vec![ExactSum::ZERO; p.m];
    let mut weighted = vec![ExactSum::ZERO; p.n];
    let mut reads = 0;
    for (i, (&price, row_lhs)) in t.y.iter().zip(&mut lhs).enumerate() {
        let row = &p.a[i * p.n..(i + 1) * p.n];
        for ((&a, &value), column) in row.iter().zip(&t.x).zip(&mut weighted) {
            *row_lhs = row_lhs.mul_add(a, value).ok_or(LpError::TooLarge)?;
            *column = column.mul_add(a, price).ok_or(LpError::TooLarge)?;
        }
        if COUNT {
            reads += row.len();
        }
    }
    Ok(Sums {
        lhs: values(lhs)?,
        weighted: values(weighted)?,
        reads,
    })
}

/// The pass, then the four tests in order, the first that fails reported (Lean `Duality.check`).
fn run<const COUNT: bool>(t: &Certificate<'_>) -> Result<(Verdict, usize), LpError> {
    let p = t.problem;
    let s = pass::<COUNT>(t).or_else(|_| exact_pass::<COUNT>(t))?;
    let fail = |failure| Ok((Verdict::Fail(failure), s.reads));
    // 1. Every row within its right-hand side, then every value at least 0.
    if let Some(i) = (0..p.m).find(|&i| s.lhs[i] > p.b[i]) {
        return fail(Failure::Constraint(i));
    }
    if let Some(j) = t.x.iter().position(|&v| v < Fraction::ZERO) {
        return fail(Failure::NegativeValue(j));
    }
    // 2. Every price at least 0.
    if let Some(i) = t.y.iter().position(|&v| v < Fraction::ZERO) {
        return fail(Failure::NegativePrice(i));
    }
    // 3. Every column's weighted sum at least its objective coefficient.
    if let Some(j) = (0..p.n).find(|&j| p.c[j] > s.weighted[j]) {
        return fail(Failure::NotDualFeasible(j));
    }
    // 4. The two objective values equal.
    if dot(&p.c, &t.x)? != dot(&p.b, &t.y)? {
        return fail(Failure::ValuesDiffer);
    }
    Ok((Verdict::Pass, s.reads))
}

/// Checks the certificate: passes exactly when the solution satisfies every constraint with no
/// value negative, no price is negative, every variable's weighted column is at least its
/// objective coefficient, and the two objective values are equal. Then the solution is optimal.
///
/// Cost: one pass over the constraint matrix, two multiplications and two additions per entry;
/// then `2m + 2n` comparisons and two dot products, run only when the first three tests hold. No
/// allocation beyond the two vectors of sums. A sum that outgrows 128 bits on its way costs a
/// second, exact pass (see the module doc).
///
/// Lean: `Duality.check`, `Duality.check_pass_iff`, `Duality.noneBetter`.
///
/// # Errors
///
/// [`LpError::TooLarge`] if a sum the check computes (a left-hand side, a weighted sum, `cᵀx` or
/// `bᵀy`) does not fit a [`Fraction`], or a partial sum of one reaches 512 bits (see the module
/// doc).
///
/// # Examples
///
/// ```
/// use algodesign::lp::{check, Certificate, Failure, Fraction, Problem, Verdict};
///
/// let f = |v: &[i64]| v.iter().map(|&k| Fraction::from(k)).collect::<Vec<_>>();
/// let p = Problem::new(&[f(&[2, 1]), f(&[3, 4])], f(&[8, 17]), f(&[7, 6])).unwrap();
/// let optimum = Certificate::new(&p, f(&[3, 2]), f(&[2, 1])).unwrap();
/// assert_eq!(check(&optimum), Ok(Verdict::Pass));
/// let infeasible = Certificate::new(&p, f(&[4, 1]), f(&[2, 1])).unwrap();
/// assert_eq!(check(&infeasible), Ok(Verdict::Fail(Failure::Constraint(0))));
/// ```
pub fn check(t: &Certificate<'_>) -> Result<Verdict, LpError> {
    run::<false>(t).map(|(verdict, _)| verdict)
}

/// [`check`], also returning how many entries of the constraint matrix it read: `m · n`, each once.
/// After a pass that outgrew 128 bits, the count is that of the exact pass run again.
///
/// Lean: `Duality.check_reads`, `Duality.onePass`.
///
/// # Errors
///
/// As [`check`].
pub fn check_with_reads(t: &Certificate<'_>) -> Result<(Verdict, usize), LpError> {
    run::<true>(t)
}

/// Checks a ray of unboundedness: passes exactly when `x` is feasible (every row within its
/// right-hand side, no value negative), no value of `ray` is negative, every row's left-hand side
/// at `ray` is at most 0, and the objective value at `ray` is positive. Then every point
/// `x + t · ray` with `t ≥ 0` is feasible and its objective value grows by `cᵀray` per unit of
/// `t`, so no objective value is the largest.
///
/// Cost: one pass over the constraint matrix, two multiplications and two additions per entry,
/// then one dot product.
///
/// # Errors
///
/// [`LpError::Shape`] with `"values"` or `"ray"` if `x` or `ray` does not have one value per
/// variable; [`LpError::TooLarge`] if a sum it computes does not fit a [`Fraction`], or a partial
/// sum of one reaches 512 bits (see the module doc).
///
/// # Examples
///
/// ```
/// use algodesign::lp::{check_ray, Fraction, Problem};
///
/// // maximize a + b subject to a - b ≤ 1: from (1, 0), the direction (1, 1) never leaves.
/// let f = |v: &[i64]| v.iter().map(|&k| Fraction::from(k)).collect::<Vec<_>>();
/// let p = Problem::new(&[f(&[1, -1])], f(&[1]), f(&[1, 1])).unwrap();
/// assert_eq!(check_ray(&p, &f(&[1, 0]), &f(&[1, 1])), Ok(true));
/// assert_eq!(check_ray(&p, &f(&[1, 0]), &f(&[1, 0])), Ok(false));
/// ```
pub fn check_ray(p: &Problem, x: &[Fraction], ray: &[Fraction]) -> Result<bool, LpError> {
    for (what, v) in [("values", x), ("ray", ray)] {
        if v.len() != p.n {
            return Err(LpError::Shape {
                what,
                index: v.len(),
            });
        }
    }
    let zero = Fraction::ZERO;
    if x.iter().chain(ray).any(|&v| v < zero) {
        return Ok(false);
    }
    for i in 0..p.m {
        let row = &p.a[i * p.n..(i + 1) * p.n];
        if dot(row, x)? > p.b[i] || dot(row, ray)? > zero {
            return Ok(false);
        }
    }
    Ok(dot(&p.c, ray)? > zero)
}

/// Checks a proof of infeasibility, Farkas' lemma's weights: passes exactly when no weight in `y`
/// is negative, every column weighted by `y` adds up to at least 0, and `bᵀy` is negative. Adding
/// the constraints with these weights gives `(Aᵀ y)ᵀ x ≤ bᵀy < 0`, whose left side is never
/// negative when `x ≥ 0`, so no solution is feasible.
///
/// Cost: one pass over the constraint matrix, one multiplication and one addition per entry, then
/// one dot product.
///
/// # Errors
///
/// [`LpError::Shape`] with `"weights"` if `y` does not have one weight per constraint;
/// [`LpError::TooLarge`] if a sum it computes does not fit a [`Fraction`], or a partial sum of one
/// reaches 512 bits (see the module doc).
///
/// # Examples
///
/// ```
/// use algodesign::lp::{check_farkas, Fraction, Problem};
///
/// // 2a + b ≤ 8 and 3a + 4b ≤ 17 leave no room for a + b ≥ 6, written -a - b ≤ -6:
/// // the weights (1, 1, 5) add up to 0a + 0b ≤ -5.
/// let f = |v: &[i64]| v.iter().map(|&k| Fraction::from(k)).collect::<Vec<_>>();
/// let rows = [f(&[2, 1]), f(&[3, 4]), f(&[-1, -1])];
/// let p = Problem::new(&rows, f(&[8, 17, -6]), f(&[7, 6])).unwrap();
/// assert_eq!(check_farkas(&p, &f(&[1, 1, 5])), Ok(true));
/// assert_eq!(check_farkas(&p, &f(&[1, 1, 4])), Ok(false));
/// ```
pub fn check_farkas(p: &Problem, y: &[Fraction]) -> Result<bool, LpError> {
    if y.len() != p.m {
        return Err(LpError::Shape {
            what: "weights",
            index: y.len(),
        });
    }
    let zero = Fraction::ZERO;
    if y.iter().any(|&v| v < zero) {
        return Ok(false);
    }
    let weighted = weighted_columns(p, y).or_else(|_| exact_weighted_columns(p, y))?;
    Ok(weighted.iter().all(|&v| v >= zero) && dot(&p.b, y)? < zero)
}

/// Each column of the constraint matrix weighted by `y`, `Aᵀ y`, summed row by row.
fn weighted_columns(p: &Problem, y: &[Fraction]) -> Result<Vec<Fraction>, LpError> {
    let mut weighted = vec![Fraction::ZERO; p.n];
    for (i, &weight) in y.iter().enumerate() {
        let row = &p.a[i * p.n..(i + 1) * p.n];
        for (sum, &a) in weighted.iter_mut().zip(row) {
            *sum = mul_add(*sum, a, weight)?;
        }
    }
    Ok(weighted)
}

/// [`weighted_columns`] again, every sum an [`ExactSum`].
fn exact_weighted_columns(p: &Problem, y: &[Fraction]) -> Result<Vec<Fraction>, LpError> {
    let mut weighted = vec![ExactSum::ZERO; p.n];
    for (i, &weight) in y.iter().enumerate() {
        let row = &p.a[i * p.n..(i + 1) * p.n];
        for (sum, &a) in weighted.iter_mut().zip(row) {
            *sum = sum.mul_add(a, weight).ok_or(LpError::TooLarge)?;
        }
    }
    values(weighted)
}

/// `v + a · b`, or [`LpError::TooLarge`].
fn mul_add(v: Fraction, a: Fraction, b: Fraction) -> Result<Fraction, LpError> {
    v.checked_mul_add(a, b).ok_or(LpError::TooLarge)
}

/// The dot product of two vectors of the same length, or [`LpError::TooLarge`]. A partial sum
/// that does not fit sends the whole sum to [`ExactSum`].
fn dot(u: &[Fraction], v: &[Fraction]) -> Result<Fraction, LpError> {
    u.iter()
        .zip(v)
        .try_fold(Fraction::ZERO, |sum, (&a, &b)| mul_add(sum, a, b))
        .or_else(|_| {
            u.iter()
                .zip(v)
                .try_fold(ExactSum::ZERO, |sum, (&a, &b)| sum.mul_add(a, b))
                .and_then(ExactSum::value)
                .ok_or(LpError::TooLarge)
        })
}

/// The value of every sum, or [`LpError::TooLarge`] if one does not fit a [`Fraction`].
fn values(sums: Vec<ExactSum>) -> Result<Vec<Fraction>, LpError> {
    sums.into_iter()
        .map(ExactSum::value)
        .collect::<Option<_>>()
        .ok_or(LpError::TooLarge)
}

#[cfg(test)]
#[path = "unit_tests/duality.rs"]
mod tests;

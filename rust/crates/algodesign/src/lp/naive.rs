// SPDX-License-Identifier: Apache-2.0
//! Slow references that are correct by inspection, for the tests to compare the check and the
//! simplex method against.
//! Built only for the tests and behind the `unchecked` feature, so they are not part of the
//! library's interface. Every function panics if a number outgrows a [`Fraction`]: they are for
//! small problems.

use super::duality::{Certificate, Failure, Problem};
use super::fraction::Fraction;

/// `a + b`.
fn add(a: Fraction, b: Fraction) -> Fraction {
    a.checked_add(b).expect("small numbers")
}

/// `a · b`.
fn mul(a: Fraction, b: Fraction) -> Fraction {
    a.checked_mul(b).expect("small numbers")
}

/// `a - b`.
fn sub(a: Fraction, b: Fraction) -> Fraction {
    a.checked_sub(b).expect("small numbers")
}

/// The objective value `cᵀx`.
///
/// Lean: `Problem.value`.
///
/// # Panics
///
/// If `x` does not have one value per variable.
#[must_use]
pub fn value(p: &Problem, x: &[Fraction]) -> Fraction {
    assert_eq!(x.len(), p.n(), "one value per variable");
    (0..p.n()).fold(Fraction::ZERO, |s, j| add(s, mul(p.c()[j], x[j])))
}

/// The dual objective value `bᵀy`.
///
/// Lean: `Problem.dualValue`.
///
/// # Panics
///
/// If `y` does not have one price per constraint.
#[must_use]
pub fn dual_value(p: &Problem, y: &[Fraction]) -> Fraction {
    assert_eq!(y.len(), p.m(), "one price per constraint");
    (0..p.m()).fold(Fraction::ZERO, |s, i| add(s, mul(p.b()[i], y[i])))
}

/// Constraint `i`'s left-hand side at `x`, summed along its row.
///
/// Lean: `Problem.lhs`.
#[must_use]
pub fn lhs(p: &Problem, x: &[Fraction], i: usize) -> Fraction {
    (0..p.n()).fold(Fraction::ZERO, |s, j| add(s, mul(p.row(i)[j], x[j])))
}

/// Variable `j`'s column weighted by `y`, summed down the column.
///
/// Lean: `Problem.weighted`.
#[must_use]
pub fn weighted(p: &Problem, y: &[Fraction], j: usize) -> Fraction {
    (0..p.m()).fold(Fraction::ZERO, |s, i| add(s, mul(p.row(i)[j], y[i])))
}

/// The first test the certificate fails, each computed from its definition, row by row and
/// column by column; `None` if all four hold.
///
/// Lean: `SolutionFeasible`, `PricesNonNegative`, `DualConstraintsHold`, and
/// `value x = dualValue y`, in the order of `Duality.check`.
#[must_use]
pub fn first_failure(t: &Certificate<'_>) -> Option<Failure> {
    let (p, x, y) = (t.problem(), t.x(), t.y());
    let zero = Fraction::ZERO;
    if let Some(i) = (0..p.m()).find(|&i| lhs(p, x, i) > p.b()[i]) {
        return Some(Failure::Constraint(i));
    }
    if let Some(j) = (0..p.n()).find(|&j| x[j] < zero) {
        return Some(Failure::NegativeValue(j));
    }
    if let Some(i) = (0..p.m()).find(|&i| y[i] < zero) {
        return Some(Failure::NegativePrice(i));
    }
    if let Some(j) = (0..p.n()).find(|&j| weighted(p, y, j) < p.c()[j]) {
        return Some(Failure::NotDualFeasible(j));
    }
    if value(p, x) != dual_value(p, y) {
        return Some(Failure::ValuesDiffer);
    }
    None
}

/// Whether `x` satisfies every constraint and has no negative value.
///
/// Lean: `Problem.Feasible`.
#[must_use]
pub fn feasible(p: &Problem, x: &[Fraction]) -> bool {
    x.len() == p.n()
        && (0..p.m()).all(|i| lhs(p, x, i) <= p.b()[i])
        && x.iter().all(|&v| v >= Fraction::ZERO)
}

/// Whether `d` is a ray of unboundedness from `x`: `x` is feasible, `d` has one value per
/// variable, no value of `d` is negative, every row's left-hand side at `d` is at most 0, and the
/// objective value at `d` is positive. Then every point `x + t · d` with `t ≥ 0` is feasible and
/// its objective value grows by `cᵀd` per unit of `t`, row by row from the definitions.
///
/// Lean: `Ops.RayUnbounded`.
#[must_use]
pub fn ray_unbounded(p: &Problem, x: &[Fraction], d: &[Fraction]) -> bool {
    feasible(p, x)
        && d.len() == p.n()
        && d.iter().all(|&v| v >= Fraction::ZERO)
        && (0..p.m()).all(|i| lhs(p, d, i) <= Fraction::ZERO)
        && value(p, d) > Fraction::ZERO
}

/// Whether `y` proves that no solution is feasible: `y` has one weight per constraint, no weight
/// is negative, every column weighted by `y` adds up to at least 0, and `bᵀy` is negative, column
/// by column from the definitions (Farkas' lemma).
#[must_use]
pub fn farkas(p: &Problem, y: &[Fraction]) -> bool {
    y.len() == p.m()
        && y.iter().all(|&v| v >= Fraction::ZERO)
        && (0..p.n()).all(|j| weighted(p, y, j) >= Fraction::ZERO)
        && dual_value(p, y) < Fraction::ZERO
}

/// Every vertex of the feasible region, by trying every choice of `n` of the `m + n` constraints
/// (the rows, then `x_j ≥ 0`) as equations: a choice whose equations have one solution, and that
/// solution feasible, gives a vertex. Each vertex once, in the order first found. Exponential;
/// for problems of a handful of rows and variables.
///
/// # Panics
///
/// If `m + n > 16`.
#[must_use]
pub fn vertices(p: &Problem) -> Vec<Vec<Fraction>> {
    let (m, n) = (p.m(), p.n());
    assert!(m + n <= 16, "a small problem");
    let mut found: Vec<Vec<Fraction>> = Vec::new();
    for mask in 0u32..1 << (m + n) {
        if mask.count_ones() as usize != n {
            continue;
        }
        // One equation per chosen constraint: row i as a_i · x = b_i, or x_j = 0.
        let mut eq: Vec<Vec<Fraction>> = (0..m + n)
            .filter(|&k| mask >> k & 1 == 1)
            .map(|k| {
                let mut e = vec![Fraction::ZERO; n + 1];
                if k < m {
                    e[..n].copy_from_slice(p.row(k));
                    e[n] = p.b()[k];
                } else {
                    e[k - m] = Fraction::from(1);
                }
                e
            })
            .collect();
        if let Some(x) = solve(&mut eq, n) {
            if feasible(p, &x) && !found.contains(&x) {
                found.push(x);
            }
        }
    }
    found
}

/// The one solution of `n` equations in `n` unknowns, each row the coefficients then the
/// right-hand side, by Gauss–Jordan elimination; `None` if there is not exactly one.
fn solve(eq: &mut [Vec<Fraction>], n: usize) -> Option<Vec<Fraction>> {
    for col in 0..n {
        let pivot = (col..n).find(|&r| eq[r][col] != Fraction::ZERO)?;
        eq.swap(col, pivot);
        let lead = eq[col][col];
        for v in &mut eq[col] {
            *v = v.checked_div(lead).expect("small numbers");
        }
        let pivot_row = eq[col].clone();
        for (r, row) in eq.iter_mut().enumerate() {
            let factor = row[col];
            if r != col && factor != Fraction::ZERO {
                for (v, &p) in row.iter_mut().zip(&pivot_row) {
                    *v = sub(*v, mul(factor, p));
                }
            }
        }
    }
    Some(eq.iter().map(|e| e[n]).collect())
}

/// The largest objective value over the vertices, or `None` if there is no vertex.
#[must_use]
pub fn best_value(p: &Problem) -> Option<Fraction> {
    vertices(p).iter().map(|x| value(p, x)).max()
}

/// The dual of `p`, in standard form: maximize `-bᵀy` subject to `-Aᵀ y ≤ -c` and `y ≥ 0`.
/// Its vertices are the vertices of the dual feasible region.
#[must_use]
pub fn dual(p: &Problem) -> Problem {
    let neg = |v: Fraction| Fraction::ZERO.checked_sub(v).expect("small numbers");
    let rows: Vec<Vec<Fraction>> = (0..p.n())
        .map(|j| (0..p.m()).map(|i| neg(p.row(i)[j])).collect())
        .collect();
    let b = p.c().iter().map(|&v| neg(v)).collect();
    let c = p.b().iter().map(|&v| neg(v)).collect();
    Problem::new(&rows, b, c).expect("the dual's shape follows the problem's")
}

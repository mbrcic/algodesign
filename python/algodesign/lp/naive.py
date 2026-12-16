# SPDX-License-Identifier: Apache-2.0
"""Slow references that are correct by inspection, for the tests to compare the check and the
simplex method against: each test of the check computed from its definition, the test of an
unbounded ray, and every vertex of a small linear program, found by trying every choice of `n` of
its `m + n` constraints as equations. The check and the simplex method never use them. Sixteen
constraints make 65,536 choices, so `vertices` is for problems of a handful of rows and variables.
"""

from __future__ import annotations

from collections.abc import Sequence
from fractions import Fraction
from itertools import combinations

from .duality import Certificate, Failure, Problem, dot


def value(p: Problem, x: Sequence[Fraction]) -> Fraction:
    """The objective value `cᵀx` (Lean `Problem.value`)."""
    return dot(p.c, x)


def dual_value(p: Problem, y: Sequence[Fraction]) -> Fraction:
    """The dual objective value `bᵀy` (Lean `Problem.dualValue`)."""
    return dot(p.b, y)


def lhs(p: Problem, x: Sequence[Fraction], i: int) -> Fraction:
    """Constraint `i`'s left-hand side at `x`, summed along its row (Lean `Problem.lhs`)."""
    return dot(p.A[i], x)


def weighted(p: Problem, y: Sequence[Fraction], j: int) -> Fraction:
    """Variable `j`'s column weighted by `y`, summed down the column (Lean `Problem.weighted`)."""
    return dot([row[j] for row in p.A], y)


def first_failure(cert: Certificate) -> Failure | None:
    """The first test the certificate fails, each computed from its definition, row by row and
    column by column; `None` if all four hold (Lean `SolutionFeasible`, `PricesNonNegative`,
    `DualConstraintsHold` and `value x = dualValue y`, in the order of `Duality.check`)."""
    p, x, y = cert.problem, cert.x, cert.y
    m, n = len(p.A), len(p.c)
    for i in range(m):
        if lhs(p, x, i) > p.b[i]:
            return Failure("Constraint", i)
    for j in range(n):
        if x[j] < 0:
            return Failure("NegativeValue", j)
    for i in range(m):
        if y[i] < 0:
            return Failure("NegativePrice", i)
    for j in range(n):
        if weighted(p, y, j) < p.c[j]:
            return Failure("NotDualFeasible", j)
    if value(p, x) != dual_value(p, y):
        return Failure("ValuesDiffer")
    return None


def feasible(p: Problem, x: Sequence[Fraction]) -> bool:
    """Whether `x` satisfies every constraint and has no negative value (Lean
    `Problem.Feasible`)."""
    return (len(x) == len(p.c) and all(lhs(p, x, i) <= p.b[i] for i in range(len(p.A)))
            and all(v >= 0 for v in x))


def ray_unbounded(p: Problem, x: list[Fraction], d: list[Fraction]) -> bool:
    """Whether `d` is a ray of unboundedness from `x`: `x` is feasible, `d` has one value per
    variable, no value of `d` is negative, every row's left-hand side at `d` is at most 0, and the
    objective value at `d` is positive. Then every point `x + t · d` with `t ≥ 0` is feasible and
    its objective value grows by `cᵀd` per unit of `t` (Lean `Ops.RayUnbounded`)."""
    return (feasible(p, x) and len(d) == len(p.c) and all(v >= 0 for v in d)
            and all(lhs(p, d, i) <= 0 for i in range(len(p.A))) and value(p, d) > 0)


def farkas(p: Problem, y: list[Fraction]) -> bool:
    """Whether `y` proves that no solution is feasible: one weight per constraint, no weight
    negative, every column weighted by `y` at least 0, and `bᵀy` negative, column by column from
    the definitions (Farkas' lemma; Lean `Problem.FarkasWeights`)."""
    return (len(y) == len(p.A) and all(v >= 0 for v in y)
            and all(weighted(p, y, j) >= 0 for j in range(len(p.c))) and dual_value(p, y) < 0)


def solve(equations: list[list[Fraction]], n: int) -> list[Fraction] | None:
    """The one solution of `n` equations in `n` unknowns, each row the coefficients then the
    right-hand side, by Gauss-Jordan elimination; `None` if there is not exactly one."""
    eq = [list(row) for row in equations]
    for col in range(n):
        pivot = next((r for r in range(col, n) if eq[r][col] != 0), None)
        if pivot is None:
            return None
        eq[col], eq[pivot] = eq[pivot], eq[col]
        lead = eq[col][col]
        eq[col] = [v / lead for v in eq[col]]
        for r in range(n):
            factor = eq[r][col]
            if r != col and factor != 0:
                eq[r] = [v - factor * w for v, w in zip(eq[r], eq[col], strict=True)]
    return [row[n] for row in eq]


def vertices(p: Problem) -> list[list[Fraction]]:
    """Every vertex of the feasible region, by trying every choice of `n` of the `m + n`
    constraints (the rows, then `x[j] ≥ 0`) as equations: a choice whose equations have one
    solution, and that solution feasible, gives a vertex. Each vertex once, in the order first
    found. Exponential; for problems of a handful of rows and variables."""
    m, n = len(p.A), len(p.c)
    found: list[list[Fraction]] = []
    for chosen in combinations(range(m + n), n):
        # One equation per chosen constraint: row k as A[k] · x = b[k], or x[k - m] = 0.
        equations = [[*p.A[k], p.b[k]] if k < m
                     else [Fraction(int(j == k - m)) for j in range(n)] + [Fraction(0)]
                     for k in chosen]
        x = solve(equations, n)
        if x is not None and feasible(p, x) and x not in found:
            found.append(x)
    return found


def best_value(p: Problem) -> Fraction | None:
    """The largest objective value over the vertices, or `None` if there is no vertex."""
    return max((value(p, x) for x in vertices(p)), default=None)


def dual(p: Problem) -> Problem:
    """The dual of `p`, in standard form: maximize `-bᵀy` subject to `-Aᵀ y ≤ -c` and `y ≥ 0`.
    Its vertices are the vertices of the dual feasible region."""
    rows = [[-row[j] for row in p.A] for j in range(len(p.c))]
    return Problem(rows, [-v for v in p.c], [-v for v in p.b])

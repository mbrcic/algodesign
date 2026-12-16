# SPDX-License-Identifier: Apache-2.0
"""The duality certificate: a solution of a linear program and one dual price per constraint,
checked in one pass over the constraint matrix.

A problem is in standard form: maximize `cᵀx` subject to `A x ≤ b` and `x ≥ 0`. Weighting the
constraints by prices `y ≥ 0` with `Aᵀ y ≥ c` and adding them bounds every feasible objective value
by `bᵀy`. So a feasible solution whose objective value reaches `bᵀy` is optimal, and anyone can
see it without solving anything: the certificate is the solution and the prices.

The check reads each entry `a` of row `i` and column `j` once, rows outside and columns inside,
adding `a · x[j]` to row `i`'s left-hand side and `a · y[i]` to column `j`'s weighted sum. Then it
runs four tests, in this order: every row within its right-hand side and no value negative, no
price negative, every column's weighted sum at least its objective coefficient, and the two
objective values equal. It passes when all four hold; a fail names the first test that fails, with
its constraint or variable counted from 0 (Vanderbei, *Linear Programming*, 5th ed. (2020), p. 69).

The numbers are `fractions.Fraction`, exact: a check within a tolerance can pass a solution that is
far from optimal. A solver's floating-point answer is made exact first, each value the nearest
fraction with a bounded denominator (`rationalize`), and the exact check then decides. `Problem`
and `Certificate` take an `int` as a `Fraction` and refuse any other kind, a `float` among them,
with `TypeError`.

The Rust differs here: its fraction is a pair of 128-bit integers, so a number whose reduced form
does not fit ends the check with an error, "too large for exact arithmetic: use a solver", where
the Python's `Fraction` grows as far as it needs to and always answers.

`check_ray` and `check_farkas` check the certificates of the other two answers a problem can
have: a ray along which the objective value grows without limit, and weights that prove no
solution feasible (Lean `checkRay`, `checkFarkas` in `Duality/RayFarkas.lean`, proved sound by
`checkRay_unbounded` and `checkFarkas_infeasible`).

The Lean statements behind this module, in `lean/AlgoDesign/LP/Duality/` (specification:
`Duality/Spec.lean`): the check passes exactly when the four tests hold, `check_pass_iff`; it reads
each entry once, `check_reads`; a pass proves the solution optimal, `noneBetter`; every optimal
solution has prices that pass, `pricesExist`; together, the box's contract, `contract`.
"""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass
from fractions import Fraction


def dot(u: Sequence[Fraction], v: Sequence[Fraction]) -> Fraction:
    """The sum of `u[k] · v[k]` over the positions of two sequences of the same length."""
    return sum((a * b for a, b in zip(u, v, strict=True)), Fraction(0))


def exact(name: str, values: Sequence[Fraction]) -> tuple[Fraction, ...]:
    """A tuple of the same numbers, each a `Fraction`, an `int` made one. Any other kind raises
    `TypeError` naming its place, `name[k]`. A `float` is not exact: rounding can hide a large gap,
    and `inf` or `nan` passes every test. A `bool` is not a number here. A tuple cannot be changed
    after this check, so a `float` cannot be put in later."""
    converted: list[Fraction] = []
    for k, v in enumerate(values):
        if isinstance(v, bool) or not isinstance(v, int | Fraction):
            raise TypeError(f"{name}[{k}] is a {type(v).__name__}, not an int or a Fraction")
        converted.append(Fraction(v))
    return tuple(converted)


@dataclass(frozen=True)
class Problem:
    """A linear program in standard form: maximize `cᵀx` subject to `A x ≤ b` and `x ≥ 0`.

    `A` has one row per constraint, each with one coefficient per variable; `b` one right-hand side
    per constraint; `c` one objective coefficient per variable. A list of the wrong length raises
    `ValueError` naming it (Lean `Duality.Problem`, with the lengths of `WellFormed`). The problem
    keeps its own copies as tuples, every number a `Fraction` (`exact`).
    """

    A: Sequence[Sequence[Fraction]]
    b: Sequence[Fraction]
    c: Sequence[Fraction]

    def __post_init__(self) -> None:
        object.__setattr__(self, "A", tuple(exact(f"A[{i}]", row) for i, row in enumerate(self.A)))
        object.__setattr__(self, "b", exact("b", self.b))
        object.__setattr__(self, "c", exact("c", self.c))
        for i, row in enumerate(self.A):
            if len(row) != len(self.c):
                raise ValueError(f"row {i} does not have one coefficient per variable")
        if len(self.b) != len(self.A):
            raise ValueError(f"{len(self.b)} right-hand sides: one per constraint needed")


@dataclass(frozen=True)
class Certificate:
    """A problem, a solution `x` with one value per variable, and dual prices `y` with one per
    constraint; a list of the wrong length raises `ValueError` (Lean `Duality.Certificate`). The
    certificate keeps its own copies of `x` and `y` as tuples, every number a `Fraction` (`exact`).

    The three `is_` methods are the box's invariants, each computed from its definition, row by
    row or column by column; `check_valid` names the first that fails. A certificate the check
    passes satisfies all three (Lean `Duality.check_certifies`).
    """

    problem: Problem
    x: Sequence[Fraction]
    y: Sequence[Fraction]

    def __post_init__(self) -> None:
        object.__setattr__(self, "x", exact("x", self.x))
        object.__setattr__(self, "y", exact("y", self.y))
        if len(self.x) != len(self.problem.c):
            raise ValueError(f"{len(self.x)} values: one per variable needed")
        if len(self.y) != len(self.problem.A):
            raise ValueError(f"{len(self.y)} prices: one per constraint needed")

    def is_solution_feasible(self) -> bool:
        """Box invariant 1: the solution satisfies every constraint, and no variable is negative
        (Lean `SolutionFeasible`)."""
        p = self.problem
        rows = all(dot(row, self.x) <= p.b[i] for i, row in enumerate(p.A))
        return rows and all(value >= 0 for value in self.x)

    def is_prices_non_negative(self) -> bool:
        """Box invariant 2: no dual price is negative (Lean `PricesNonNegative`)."""
        return all(price >= 0 for price in self.y)

    def is_dual_constraints_hold(self) -> bool:
        """Box invariant 3: the dual constraints hold: for each variable, its constraint
        coefficients weighted by the prices add up to at least its objective coefficient (Lean
        `DualConstraintsHold`)."""
        p = self.problem
        columns = [[row[j] for row in p.A] for j in range(len(p.c))]
        return all(dot(column, self.y) >= p.c[j] for j, column in enumerate(columns))

    def check_valid(self) -> str | None:
        """The first of the box's invariants the certificate breaks, or `None`."""
        if not self.is_solution_feasible():
            return "invariant 1 (solution_feasible)"
        if not self.is_prices_non_negative():
            return "invariant 2 (prices_non_negative)"
        if not self.is_dual_constraints_hold():
            return "invariant 3 (dual_constraints_hold)"
        return None

    def is_valid(self) -> bool:
        """The Lean `Valid`: all three of the box's invariants."""
        return self.check_valid() is None


@dataclass(frozen=True)
class Failure:
    """The first test a certificate fails: `"Constraint"` or `"NegativePrice"` with the
    constraint's index, `"NegativeValue"` or `"NotDualFeasible"` with the variable's, or
    `"ValuesDiffer"` with none. Indices count from 0."""

    test: str
    index: int | None = None


@dataclass(frozen=True)
class Verdict:
    """The verdict of a check: no failure, so the solution is optimal, or the first that fails
    (Lean `Duality.Verdict.pass`, which says only pass or fail)."""

    failure: Failure | None

    @property
    def passed(self) -> bool:
        """Whether all four tests hold."""
        return self.failure is None


@dataclass(frozen=True)
class Sums:
    """What the pass over the constraint matrix adds up (Lean `Duality.Sums`)."""

    lhs: list[Fraction]
    weighted: list[Fraction]
    reads: int


def one_pass(cert: Certificate) -> Sums:
    """Each row's left-hand side `A x` and each column's weighted sum `Aᵀ y`, in one pass over
    the constraint matrix, rows outside and columns inside, counting the entries read (Lean
    `Duality.pass`). Cost: two multiplications and two additions per entry."""
    p, x, y = cert.problem, cert.x, cert.y
    lhs = [Fraction(0)] * len(p.A)
    weighted = [Fraction(0)] * len(p.c)
    reads = 0
    for i, row in enumerate(p.A):
        for j, a in enumerate(row):
            lhs[i] += a * x[j]
            weighted[j] += a * y[i]
            reads += 1
    return Sums(lhs, weighted, reads)


def check(cert: Certificate) -> Verdict:
    """The verdict on the certificate: it passes exactly when the solution satisfies every
    constraint with no value negative, no price is negative, every variable's weighted column is
    at least its objective coefficient, and the two objective values are equal; then the solution
    is optimal.

    One pass adds up both sides, then the four tests run in order and the first that fails is the
    verdict. Cost: the pass, then at most `2m + 2n` comparisons and two dot products, the dot
    products only when the first three tests hold; no lists beyond the two of sums.
    """
    p, x, y = cert.problem, cert.x, cert.y
    s = one_pass(cert)
    # 1. Every row within its right-hand side, then every value at least 0.
    for i in range(len(p.A)):
        if s.lhs[i] > p.b[i]:
            return Verdict(Failure("Constraint", i))
    for j, value in enumerate(x):
        if value < 0:
            return Verdict(Failure("NegativeValue", j))
    # 2. Every price at least 0.
    for i, price in enumerate(y):
        if price < 0:
            return Verdict(Failure("NegativePrice", i))
    # 3. Every column's weighted sum at least its objective coefficient.
    for j in range(len(p.c)):
        if s.weighted[j] < p.c[j]:
            return Verdict(Failure("NotDualFeasible", j))
    # 4. The two objective values equal.
    if dot(p.c, x) != dot(p.b, y):
        return Verdict(Failure("ValuesDiffer"))
    return Verdict(None)


def check_with_reads(cert: Certificate) -> tuple[Verdict, int]:
    """The verdict on the certificate, as `check` gives it, and how many entries of the
    constraint matrix the check read: `m · n`, each once.

    The same four tests as `check`, written out again with the count beside each verdict; the
    tests compare the two on every certificate, so neither can drift from the other.
    """
    p, x, y = cert.problem, cert.x, cert.y
    s = one_pass(cert)
    for i in range(len(p.A)):
        if s.lhs[i] > p.b[i]:
            return Verdict(Failure("Constraint", i)), s.reads
    for j, value in enumerate(x):
        if value < 0:
            return Verdict(Failure("NegativeValue", j)), s.reads
    for i, price in enumerate(y):
        if price < 0:
            return Verdict(Failure("NegativePrice", i)), s.reads
    for j in range(len(p.c)):
        if s.weighted[j] < p.c[j]:
            return Verdict(Failure("NotDualFeasible", j)), s.reads
    if dot(p.c, x) != dot(p.b, y):
        return Verdict(Failure("ValuesDiffer")), s.reads
    return Verdict(None), s.reads


def check_ray(problem: Problem, x: Sequence[Fraction], ray: Sequence[Fraction]) -> bool:
    """Whether `ray` is a ray of unboundedness from `x`: `x` is feasible (every row within its
    right-hand side, no value negative), no value of `ray` is negative, every row's left-hand side
    at `ray` is at most 0, and the objective value at `ray` is positive. Then every point
    `x + t · ray` with `t ≥ 0` is feasible and its objective value grows by `cᵀray` per unit of
    `t`, so no objective value is the largest.

    The lists are taken as `Problem` takes its own (`exact`); a list of the wrong length raises
    `ValueError`. Cost: two dot products per row, then one more.
    """
    p = problem
    x, ray = exact("x", x), exact("ray", ray)
    if len(x) != len(p.c):
        raise ValueError(f"{len(x)} values: one per variable needed")
    if len(ray) != len(p.c):
        raise ValueError(f"{len(ray)} ray: one per variable needed")
    if any(v < 0 for v in x + ray):
        return False
    if any(dot(row, x) > p.b[i] or dot(row, ray) > 0 for i, row in enumerate(p.A)):
        return False
    return dot(p.c, ray) > 0


def check_farkas(problem: Problem, y: Sequence[Fraction]) -> bool:
    """Whether `y` proves that no solution is feasible (Farkas' lemma): no weight is negative,
    every column weighted by `y` adds up to at least 0, and `bᵀy` is negative. Adding the
    constraints with these weights gives `(Aᵀ y)ᵀ x ≤ bᵀy < 0`, whose left side is never negative
    when `x ≥ 0`.

    The list is taken as `Problem` takes its own (`exact`); a list of the wrong length raises
    `ValueError`. Cost: one product and one sum per entry of the constraint matrix, then one dot
    product.
    """
    p = problem
    y = exact("y", y)
    if len(y) != len(p.A):
        raise ValueError(f"{len(y)} weights: one per constraint needed")
    if any(v < 0 for v in y):
        return False
    columns = [[row[j] for row in p.A] for j in range(len(p.c))]
    return all(dot(column, y) >= 0 for column in columns) and dot(p.b, y) < 0


def rationalize(value: float, max_denominator: int) -> Fraction:
    """The fraction nearest to `value` whose denominator is at most `max_denominator`.

    A solver answers in floating point, `2.9999999999` for 3; the check needs exact numbers, and
    accepting a float within a tolerance can hide a large error. So each value is made exact
    first, and the exact check decides: if the nearest small fractions are not optimal, the answer
    is not certified. Cost: a continued fraction, a few steps per digit of the denominator.
    """
    return Fraction(value).limit_denominator(max_denominator)

# SPDX-License-Identifier: Apache-2.0
"""The duality certificate check: the roastery's optimum and two certificates that fail, the
certificates of the chapter's traces, every kind of failure, the shapes, and on random small
certificates the check against each test computed from its definition and a pass against every
vertex. The same tests as the Rust's, one for one, and beside them the kinds of number a problem
and a certificate take, which the Rust's types settle."""

from __future__ import annotations

from collections.abc import Sequence
from fractions import Fraction

import pytest
from hypothesis import HealthCheck, given, settings
from hypothesis import strategies as st

from algodesign.lp import (
    Certificate,
    Failure,
    Problem,
    Sums,
    Verdict,
    check,
    check_farkas,
    check_ray,
    check_with_reads,
    naive,
    one_pass,
    rationalize,
)


def f(values: list[int]) -> list[Fraction]:
    """Integers as fractions."""
    return [Fraction(v) for v in values]


def t(values: list[str]) -> list[Fraction]:
    """Fractions from their text, `"1/2"`."""
    return [Fraction(v) for v in values]


def roastery() -> Problem:
    """Maximize 7a + 6b subject to 2a + b ≤ 8, 3a + 4b ≤ 17; optimum (3, 2), value 33, prices
    (2, 1)."""
    return Problem([f([2, 1]), f([3, 4])], f([8, 17]), f([7, 6]))


def verdict(p: Problem, x: Sequence[Fraction], y: Sequence[Fraction]) -> tuple[Verdict, int]:
    return check_with_reads(Certificate(p, x, y))


PASS = Verdict(None)


def test_the_roastery_optimum_passes_after_four_reads() -> None:
    # Lean: `AlgoDesignTests.LP` example `check good = ⟨true, 4⟩`
    p = roastery()
    assert verdict(p, f([3, 2]), f([2, 1])) == (PASS, 4)
    good = Certificate(p, f([3, 2]), f([2, 1]))
    assert check(good) == PASS
    assert check(good).passed


def test_the_pass_adds_up_both_sides() -> None:
    # Lean: `AlgoDesignTests.LP` example `pass good = ⟨[8, 17], [7, 6], 4⟩`
    good = Certificate(roastery(), f([3, 2]), f([2, 1]))
    assert one_pass(good) == Sums(f([8, 17]), f([7, 6]), 4)


def test_a_price_too_low_fails_dual_feasibility_at_variable_0() -> None:
    # Lean: `AlgoDesignTests.LP` examples `check lowPrice = ⟨false, 4⟩` and
    # `¬ DualConstraintsHold lowPrice` (at variable 0).
    # Column a weighs 2·2 + 3·0 = 4 < 7, variable 0 (the first); column b also fails, 2 < 6, but
    # the first failure is reported.
    assert verdict(roastery(), f([3, 2]), f([2, 0])) == (Verdict(Failure("NotDualFeasible", 0)), 4)


def test_the_prices_weigh_the_columns_not_the_rows() -> None:
    # Lean: `AlgoDesignTests.LP` examples `check atFour = ⟨false, 4⟩` and
    # `check hours = ⟨true, 6⟩`.
    # The roastery's matrix is not symmetric, so Aᵀy and Ay differ. At the optimum the prices
    # weigh the columns to (7, 6) = c, while the rows would give (5, 10), short of 7.
    p = roastery()
    good = Certificate(p, f([3, 2]), f([2, 1]))
    assert one_pass(good).weighted == f([7, 6])
    assert [naive.lhs(p, good.y, i) for i in range(2)] == f([5, 10])
    assert check(good) == PASS
    # At the vertex (4, 0) the prices (7/2, 0) weigh the rows to (7, 21/2) ≥ c, and both values
    # are 28: weighing rows, every test would pass. The columns weigh (7, 7/2), and 7/2 < 6.
    at_four = Certificate(p, f([4, 0]), t(["7/2", "0"]))
    assert [naive.lhs(p, at_four.y, i) for i in range(2)] == t(["7", "21/2"])
    assert naive.value(p, at_four.x) == naive.dual_value(p, at_four.y) == Fraction(28)
    assert one_pass(at_four).weighted == t(["7", "7/2"])
    assert verdict(p, at_four.x, at_four.y) == (Verdict(Failure("NotDualFeasible", 1)), 4)
    # Three constraints and two variables: the roaster's hours, a + b ≤ 5, added. The prices
    # (2, 1, 0) weigh the two columns; weighing rows would need one price per variable.
    hours = Problem([f([2, 1]), f([3, 4]), f([1, 1])], f([8, 17, 5]), f([7, 6]))
    cert = Certificate(hours, f([3, 2]), f([2, 1, 0]))
    assert one_pass(cert) == Sums(f([8, 17, 5]), f([7, 6]), 6)
    assert verdict(hours, cert.x, cert.y) == (PASS, 6)


def test_an_infeasible_solution_fails_at_constraint_0() -> None:
    # Lean: `AlgoDesignTests.LP` examples `check infeasible = ⟨false, 4⟩` and
    # `¬ SolutionFeasible infeasible` (at row 0).
    # Row 0 reads 2·4 + 1 = 9 > 8 (constraint 0, the first); row 1 reads 16 ≤ 17.
    assert verdict(roastery(), f([4, 1]), f([2, 1])) == (Verdict(Failure("Constraint", 0)), 4)


def test_every_other_failure_is_reported() -> None:
    p = roastery()

    def fail(x: list[int], y: list[int]) -> Failure | None:
        return verdict(p, f(x), f(y))[0].failure

    assert fail([-1, 0], [2, 1]) == Failure("NegativeValue", 0)
    assert fail([3, 2], [-1, 3]) == Failure("NegativePrice", 0)
    # Feasible and dual feasible, but 0 is not 33.
    assert fail([0, 0], [2, 1]) == Failure("ValuesDiffer")
    # Infeasible and a negative price: the rows come first.
    assert fail([4, 1], [-1, 3]) == Failure("Constraint", 0)


def test_a_negative_value_is_reported_before_a_negative_price() -> None:
    # Every row holds (-2 ≤ 8, -3 ≤ 17), a value and a price are negative: the values come first,
    # in both checks.
    cert = Certificate(roastery(), f([-1, 0]), f([-1, 3]))
    assert check(cert) == Verdict(Failure("NegativeValue", 0))
    assert check_with_reads(cert) == (Verdict(Failure("NegativeValue", 0)), 4)


def test_the_trace_script_certificates_give_their_verdicts() -> None:
    # `fresh-s2-check`: maximize 2x1 + x2 subject to x1 + x2 ≤ 6, 3x1 + x2 ≤ 12, x1 ≤ 5.
    p = Problem([f([1, 1]), f([3, 1]), f([1, 0])], f([6, 12, 5]), f([2, 1]))
    assert verdict(p, f([3, 3]), t(["1/2", "1/2", "0"])) == (PASS, 6)
    # `pilot-s2-check-pass` and `pilot-s2-check-fail`: maximize 3x1 + 4x2 subject to
    # 2x1 + x2 ≤ 10, x1 + 3x2 ≤ 15, x2 ≤ 6.
    p = Problem([f([2, 1]), f([1, 3]), f([0, 1])], f([10, 15, 6]), f([3, 4]))
    assert verdict(p, f([3, 4]), f([1, 1, 0])) == (PASS, 6)
    # The trace's "variable 2: weighted column 2 >= 4: NO", variable 1 counted from 0; the values
    # also differ (25 against 20), but dual feasibility is tested first.
    assert verdict(p, f([3, 4]), f([2, 0, 0])) == (Verdict(Failure("NotDualFeasible", 1)), 6)


def test_shapes_are_checked_on_construction() -> None:
    with pytest.raises(ValueError, match="^row 1 does not have one coefficient per variable$"):
        Problem([f([1, 2]), f([1])], f([1, 1]), f([1, 1]))
    with pytest.raises(ValueError, match="^2 right-hand sides: one per constraint needed$"):
        Problem([f([1, 2])], f([1, 1]), f([1, 1]))
    p = roastery()
    with pytest.raises(ValueError, match="^1 values: one per variable needed$"):
        Certificate(p, f([1]), f([1, 1]))
    with pytest.raises(ValueError, match="^3 prices: one per constraint needed$"):
        Certificate(p, f([1, 1]), f([1, 1, 1]))


def test_a_float_is_refused_on_construction() -> None:
    # Two certificates the check would pass on floats. A fraction times a float is a float, so the
    # dual value 2^80 + 2^26 rounds to 2^80, the objective value, and a gap of 67,108,864 is lost.
    p = Problem([[Fraction(1)]], [Fraction(2**80 + 2**26)], [Fraction(1)])
    with pytest.raises(TypeError, match=r"^x\[0\] is a float, not an int or a Fraction$"):
        Certificate(p, [float(2**80)], [1.0])  # type: ignore[list-item]
    # 0 · inf is nan, and no comparison with nan fails a test, on a problem with no optimum.
    p = Problem([[Fraction(0)]], [Fraction(1)], [Fraction(1)])
    with pytest.raises(TypeError, match=r"^x\[0\] is a float, not an int or a Fraction$"):
        Certificate(p, [float("inf")], [float("inf")])  # type: ignore[list-item]
    with pytest.raises(TypeError, match=r"^y\[1\] is a float, not an int or a Fraction$"):
        Certificate(roastery(), f([3, 2]), [Fraction(2), 1.0])  # type: ignore[list-item]
    with pytest.raises(TypeError, match=r"^A\[1\]\[0\] is a float, not an int or a Fraction$"):
        Problem([f([2, 1]), [0.5, Fraction(4)]], f([8, 17]), f([7, 6]))  # type: ignore[list-item]
    with pytest.raises(TypeError, match=r"^b\[0\] is a float, not an int or a Fraction$"):
        Problem([f([2, 1])], [float("nan")], f([7, 6]))  # type: ignore[list-item]
    with pytest.raises(TypeError, match=r"^c\[1\] is a bool, not an int or a Fraction$"):
        Problem([f([2, 1])], f([8]), [Fraction(7), True])  # type: ignore[list-item]


def test_ints_become_fractions_in_lists_of_their_own() -> None:
    rows, b, c = [[2, 1], [3, 4]], [8, 17], [7, 6]
    p = Problem(rows, b, c)  # type: ignore[arg-type]
    assert p == roastery()
    assert all(type(v) is Fraction for v in [*p.A[0], *p.A[1], *p.b, *p.c])
    x, y = [3, 2], [2, 1]
    cert = Certificate(p, x, y)  # type: ignore[arg-type]
    assert all(type(v) is Fraction for v in [*cert.x, *cert.y])
    assert check(cert) == PASS
    # Changing the lists afterwards changes neither the problem nor the certificate.
    rows[0][0], b[0], c[0], x[0], y[0] = 100, -1, 100, 100, -1
    assert p == roastery()
    assert (cert.x, cert.y) == (tuple(f([3, 2])), tuple(f([2, 1])))
    assert check(cert) == PASS


def test_no_constraints_and_no_variables() -> None:
    # maximize x with no constraint: no prices can bound it.
    p = Problem([], [], f([1]))
    assert verdict(p, f([0]), []) == (Verdict(Failure("NotDualFeasible", 0)), 0)
    # No variables: passes when the prices are not negative and bᵀy = 0.
    p = Problem([[], []], f([0, 3]), [])
    assert verdict(p, [], f([5, 0])) == (PASS, 0)
    assert verdict(p, [], f([0, 1])) == (Verdict(Failure("ValuesDiffer")), 0)


I128_MAX = Fraction(2**127 - 1)


def test_numbers_beyond_128_bits_stay_exact() -> None:
    # The Rust's fraction runs out here and its check reports the number too large; the Python's
    # `Fraction` does not: row 0 reads 2 · (2^127 - 1) > 2^127 - 1.
    p = Problem([[I128_MAX]], [I128_MAX], [Fraction(0)])
    assert verdict(p, f([2]), f([0])) == (Verdict(Failure("Constraint", 0)), 1)


def test_an_early_failure_skips_the_objective_values() -> None:
    # Row 0 already fails, 2 > 0, before cᵀx is computed.
    p = Problem([f([1])], f([0]), [I128_MAX])
    assert verdict(p, f([2]), f([1])) == (Verdict(Failure("Constraint", 0)), 1)


def test_the_box_invariants_are_labelled_in_order() -> None:
    p = roastery()
    assert Certificate(p, f([3, 2]), f([2, 1])).check_valid() is None
    assert Certificate(p, f([3, 2]), f([2, 1])).is_valid()
    # Valid, though not optimal: the values differ, which is no invariant.
    assert Certificate(p, f([0, 0]), f([2, 1])).is_valid()
    assert Certificate(p, f([4, 1]), f([2, 1])).check_valid() == "invariant 1 (solution_feasible)"
    assert Certificate(p, f([-1, 0]), f([2, 1])).check_valid() == "invariant 1 (solution_feasible)"
    assert Certificate(p, f([3, 2]), f([-1, 3])).check_valid() == \
        "invariant 2 (prices_non_negative)"
    assert Certificate(p, f([3, 2]), f([2, 0])).check_valid() == \
        "invariant 3 (dual_constraints_hold)"
    # Each piece reads its own part: a negative price breaks only invariant 2.
    broken = Certificate(p, f([3, 2]), f([-1, 7]))
    assert broken.is_solution_feasible() and broken.is_dual_constraints_hold()
    assert not broken.is_prices_non_negative() and not broken.is_valid()


def test_rationalize_makes_a_solver_answer_exact() -> None:
    assert rationalize(2.9999999999, 1000) == 3
    assert rationalize(0.1, 1000) == Fraction(1, 10)
    assert rationalize(1 / 3, 100) == Fraction(1, 3)
    # The roastery's optimum, as a solver might print it, certified once exact.
    x = [rationalize(v, 1000) for v in (3.0000000002, 1.9999999997)]
    y = [rationalize(v, 1000) for v in (2.0000000001, 0.9999999999)]
    assert check(Certificate(roastery(), x, y)) == PASS
    # A nearby answer is not optimal, and the exact check says so: (3, 2 - 1/1000) is feasible,
    # but its value is 32.994, below 33.
    x = [rationalize(v, 1000) for v in (3.0, 1.999)]
    assert check(Certificate(roastery(), x, y)) == Verdict(Failure("ValuesDiffer"))


def test_rationalize_reaches_the_bound_and_never_passes_it() -> None:
    # The nearest fraction has the largest denominator allowed, or one just past it.
    assert rationalize(0.1, 10) == Fraction(1, 10)
    assert rationalize(0.15, 10) == Fraction(1, 7)
    assert rationalize(1 / 1001, 1000) == Fraction(1, 1000)


def nearest_distance(value: Fraction, max_denominator: int) -> Fraction:
    """The least distance from `value` to a fraction whose denominator is at most
    `max_denominator`, over every such denominator and the two numerators around `value`."""
    distances = []
    for q in range(1, max_denominator + 1):
        low = (value * q).numerator // (value * q).denominator
        distances += [abs(value - Fraction(low, q)), abs(value - Fraction(low + 1, q))]
    return min(distances)


# A value near a small fraction, or anywhere in a range; a tie may go to either nearest fraction,
# so only the distance is compared.
VALUES = st.one_of(
    st.floats(-4, 4),
    st.builds(lambda k, q, jitter: k / q + jitter, st.integers(-40, 40), st.integers(1, 30),
              st.floats(-1e-3, 1e-3)),
)


# Under load one draw can stall past Hypothesis's input-generation time check. The timing checks
# guard the test's speed, not its verdict, so they are off here; the same inputs are drawn.
@settings(deadline=None, suppress_health_check=[HealthCheck.too_slow])
@given(VALUES, st.integers(1, 15))
def test_rationalize_gives_a_nearest_fraction(value: float, max_denominator: int) -> None:
    r = rationalize(value, max_denominator)
    assert r.denominator <= max_denominator
    assert abs(r - Fraction(value)) == nearest_distance(Fraction(value), max_denominator)


# ---------------------------------------------------------------------------------------------
# Random small certificates.
# ---------------------------------------------------------------------------------------------

SMALL = st.builds(Fraction, st.integers(-4, 4), st.integers(1, 2))
NON_NEGATIVE = st.builds(Fraction, st.integers(0, 3), st.integers(1, 2))


@st.composite
def cases(draw: st.DrawFn) -> tuple[Certificate, bool]:
    """A certificate that passes by construction, then perhaps one entry changed, and whether one
    was. With `A`, `x ≥ 0` and `y ≥ 0` drawn, `b = A x + s` and `c = Aᵀ y − r` for slacks
    `s, r ≥ 0` that are 0 where the price, or the value, is positive: then `bᵀy = cᵀx`
    (complementary slackness)."""
    m, n = draw(st.integers(1, 3)), draw(st.integers(1, 3))
    rows = [draw(st.lists(SMALL, min_size=n, max_size=n)) for _ in range(m)]
    x = draw(st.lists(NON_NEGATIVE, min_size=n, max_size=n))
    y = draw(st.lists(NON_NEGATIVE, min_size=m, max_size=m))
    s = draw(st.lists(NON_NEGATIVE, min_size=m, max_size=m))
    r = draw(st.lists(NON_NEGATIVE, min_size=n, max_size=n))
    b = [sum((rows[i][j] * x[j] for j in range(n)), Fraction(0)) + (0 if y[i] > 0 else s[i])
         for i in range(m)]
    c = [sum((rows[i][j] * y[i] for i in range(m)), Fraction(0)) - (0 if x[j] > 0 else r[j])
         for j in range(n)]
    change = draw(st.none() | st.tuples(st.integers(0, 4), st.integers(0, 8), SMALL))
    changed = change is not None and change[2] != 0
    if change is not None:
        what, k, d = change
        if what == 0:
            rows[k % m][k // m % n] += d
        elif what == 1:
            b[k % m] += d
        elif what == 2:
            c[k % n] += d
        elif what == 3:
            x[k % n] += d
        else:
            y[k % m] += d
    return Certificate(Problem(rows, b, c), x, y), changed


@st.composite
def problems(draw: st.DrawFn) -> Problem:
    """A problem of small entries, any signs."""
    m, n = draw(st.integers(1, 3)), draw(st.integers(1, 3))
    rows = [draw(st.lists(SMALL, min_size=n, max_size=n)) for _ in range(m)]
    return Problem(rows, draw(st.lists(SMALL, min_size=m, max_size=m)),
                   draw(st.lists(SMALL, min_size=n, max_size=n)))


# Under load one draw can stall past Hypothesis's input-generation time check. The timing checks
# guard the test's speed, not its verdict, so they are off here; the same inputs are drawn.
@settings(deadline=None, suppress_health_check=[HealthCheck.too_slow])
@given(cases())
def test_check_passes_exactly_when_the_four_tests_pass(case: tuple[Certificate, bool]) -> None:
    # Lean: `Duality.check_pass_iff`, `Duality.check_reads`
    cert, changed = case
    v, reads = check_with_reads(cert)
    assert check(cert) == v
    assert reads == len(cert.problem.A) * len(cert.problem.c)
    assert v.failure == naive.first_failure(cert)
    # Lean: `Duality.check_certifies`; each piece is its test computed apart
    rows = all(naive.lhs(cert.problem, cert.x, i) <= cert.problem.b[i]
               for i in range(len(cert.problem.A)))
    assert cert.is_solution_feasible() == (rows and all(value >= 0 for value in cert.x))
    assert cert.is_prices_non_negative() == all(price >= 0 for price in cert.y)
    assert cert.is_dual_constraints_hold() == all(
        naive.weighted(cert.problem, cert.y, j) >= cert.problem.c[j]
        for j in range(len(cert.problem.c)))
    if v.passed:
        assert cert.is_valid()
    if not changed:
        assert v == PASS


@given(cases())
def test_a_pass_beats_every_vertex(case: tuple[Certificate, bool]) -> None:
    # Lean: `Duality.noneBetter`
    cert, _ = case
    p = cert.problem
    if check(cert).passed:
        value = naive.value(p, cert.x)
        assert naive.feasible(p, cert.x)
        for vertex in naive.vertices(p):
            assert naive.value(p, vertex) <= value
        assert naive.best_value(p) == value


@given(problems())
def test_the_best_vertex_and_the_best_dual_vertex_pass(p: Problem) -> None:
    # Lean: `Duality.pricesExist`
    primal = naive.vertices(p)
    d = naive.dual(p)
    dual = naive.vertices(d)
    if primal and dual:
        x = max(primal, key=lambda v: naive.value(p, v))
        y = max(dual, key=lambda v: naive.value(d, v))
        assert check(Certificate(p, x, y)) == PASS


# ---------------------------------------------------------------------------------------------
# The ray and the Farkas weights.
# ---------------------------------------------------------------------------------------------


def test_a_ray_passes_and_each_broken_test_fails_it() -> None:
    # maximize a + b subject to a - b ≤ 1: from (1, 0) along (1, 1).
    p = Problem([f([1, -1])], f([1]), f([1, 1]))
    assert check_ray(p, f([1, 0]), f([1, 1]))
    # x infeasible, x negative, the ray negative, the ray leaving the row, the objective flat.
    assert not check_ray(p, f([2, 0]), f([1, 1]))
    assert not check_ray(p, f([0, -1]), f([1, 1]))
    assert not check_ray(p, f([1, 0]), f([-1, 2]))
    assert not check_ray(p, f([1, 0]), f([2, 1]))
    flat = Problem([f([1, -1])], f([1]), f([1, -1]))
    assert not check_ray(flat, f([1, 0]), f([1, 1]))


def test_farkas_weights_pass_and_each_broken_test_fails_them() -> None:
    # The roastery and a + b ≥ 6: the weights (1, 1, 5) add up to 0 ≤ -5.
    p = Problem([f([2, 1]), f([3, 4]), f([-1, -1])], f([8, 17, -6]), f([7, 6]))
    assert check_farkas(p, f([1, 1, 5]))
    assert check_farkas(p, t(["1/5", "1/5", "1"]))
    # A weight negative, a column below 0, bᵀy not negative.
    assert not check_farkas(p, f([-1, 2, 5]))
    assert not check_farkas(p, f([1, 1, 6]))
    assert not check_farkas(p, f([1, 1, 4]))
    assert not check_farkas(p, f([0, 0, 0]))


def test_farkas_weights_fail_on_their_sign_alone() -> None:
    # -x ≤ 1 holds at x = 0. The weight -1 makes the column 1 ≥ 0 and bᵀy = -1 < 0: only its sign
    # is wrong. Then the same with the last of two weights.
    assert not check_farkas(Problem([f([-1])], f([1]), f([1])), f([-1]))
    assert not check_farkas(Problem([f([0]), f([-1])], f([1, 1]), f([1])), f([0, -1]))


def test_the_ray_and_the_weights_must_have_the_problems_shape() -> None:
    p = roastery()
    with pytest.raises(ValueError, match="1 values: one per variable needed"):
        check_ray(p, f([0]), f([1, 1]))
    with pytest.raises(ValueError, match="3 ray: one per variable needed"):
        check_ray(p, f([0, 0]), f([1, 1, 1]))
    with pytest.raises(ValueError, match="1 weights: one per constraint needed"):
        check_farkas(p, f([1]))
    # A ray too short raises too, though its negative entry alone would fail it.
    with pytest.raises(ValueError, match="1 ray: one per variable needed"):
        check_ray(Problem([f([1, -1])], f([1]), f([1, 1])), f([1, 0]), f([-1]))


def test_the_ray_and_the_weights_take_only_exact_numbers() -> None:
    p = roastery()
    with pytest.raises(TypeError, match=r"ray\[0\] is a float"):
        check_ray(p, f([0, 0]), [0.5, 1])  # type: ignore[list-item]
    with pytest.raises(TypeError, match=r"y\[1\] is a float"):
        check_farkas(p, [1, float("nan")])  # type: ignore[list-item]
    # ints are taken as fractions
    q = Problem([[1, -1]], [1], [1, 1])  # type: ignore[list-item]
    assert check_ray(q, [1, 0], [1, 1])  # type: ignore[list-item]


@given(problems(), st.lists(SMALL, min_size=3, max_size=3),
       st.lists(SMALL, min_size=3, max_size=3), st.lists(SMALL, min_size=3, max_size=3))
def test_the_ray_and_farkas_checks_agree_with_their_definitions(
    p: Problem, x: list[Fraction], d: list[Fraction], y: list[Fraction],
) -> None:
    n, m = len(p.c), len(p.A)
    assert check_ray(p, x[:n], d[:n]) == naive.ray_unbounded(p, x[:n], d[:n])
    assert check_farkas(p, y[:m]) == naive.farkas(p, y[:m])


def test_a_float_cannot_be_put_in_after_the_type_check() -> None:
    # A list kept by the certificate could take inf after the check of its kinds: 0 * inf is nan,
    # nan fails no comparison, and inf = inf passes the last test, so an unbounded problem would
    # pass. The numbers are kept as tuples, which take no assignment.
    p = Problem([[Fraction(0)]], [Fraction(1)], [Fraction(1)])
    cert = Certificate(p, [Fraction(0)], [Fraction(0)])
    for numbers in (cert.x, cert.y, p.b, p.c, p.A[0]):
        assert isinstance(numbers, tuple)
        with pytest.raises(TypeError):
            numbers[0] = float("inf")  # type: ignore[index]

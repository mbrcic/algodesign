# SPDX-License-Identifier: Apache-2.0
"""Multiplicative weights: the four rounds with η = ln 2 and their exact distributions; every state
valid; costs outside [-1, 1] refused with the state kept; a factor past the largest float raising an
`OverflowError` partway through a round; a learning rate that is not a number; no options; each
piece failing alone; a weight or a share off by a relative 1e-7; the weights leaving the range of a
float, and 400 rounds at η = 2 ending in a `ZeroDivisionError`; a state whose every weight is 0,
judged by its past costs; 100,000 rounds at η = 0.065, where rounding in the past costs breaks
invariant 1's check; and on random rounds the regret within ln n/η + ηT, and within 2√(T ln n) at
the tuned rate. The same tests as the Rust's, one for one, except: where the weights leave the range
of a float, the Python's round raises a `ZeroDivisionError` and the Rust's keeps the exact
distribution, so the Rust also runs a negative rate and a long run of subnormal weights, which the
Python's weights cannot follow; the Python judges the state whose every weight is 0 built from its
parts, the Rust after its run; and only the Python has the `OverflowError`, the 1e-7 states, the 400
rounds and the long drifting run, which test what the Python's float weights add."""

from __future__ import annotations

import copy
import math

import pytest
from hypothesis import given, settings
from hypothesis import strategies as st

from algodesign.approx import hedge, tuned_rate
from algodesign.approx.multiplicative_weights import State

HEDGE = [[0.0, 1.0, -1.0], [1.0, -1.0, 0.0], [-1.0, 0.0, 1.0], [1.0, 1.0, -1.0]]


def near(a: float, b: float) -> bool:
    return abs(a - b) < 1e-12


def test_hedge_with_eta_ln_2_reports_the_exact_distributions() -> None:
    run = hedge(HEDGE, math.log(2))
    want = [[1 / 3, 1 / 3, 1 / 3], [2 / 7, 1 / 7, 4 / 7], [1 / 7, 2 / 7, 4 / 7],
            [1 / 3, 1 / 3, 1 / 3]]
    for got, row in zip(run.distributions, want, strict=True):
        assert all(near(a, b) for a, b in zip(got, row, strict=True)), got
    assert all(near(a, b) for a, b in zip(run.expected, [0, 1 / 7, 3 / 7, 1 / 3], strict=True))
    assert near(run.total, 19 / 21)
    # The linear update w (1 - eta c), not this method, gives about 1.1146.
    assert abs(run.total - 1.1146) > 0.1


def test_every_state_of_a_run_is_valid_and_the_weights_follow_the_past_costs() -> None:
    state = State.start(3, math.log(2))
    assert state.check_valid() is None
    for row in HEDGE:
        state.round(row)
        assert state.check_valid() is None
    assert state.past == [1.0, 1.0, -1.0]
    assert near(state.weights[0], 0.5) and near(state.weights[2], 2.0)


def test_a_cost_outside_the_range_is_refused_and_the_state_kept() -> None:
    state = State.start(2, 0.5)
    before = copy.deepcopy(state)
    for costs in ([0.0, 1.5], [math.nan, 0.0], [0.0]):
        with pytest.raises(ValueError):
            state.round(costs)
    assert state == before
    assert state.round([-1.0, 1.0]) == 0.0


def test_a_rate_that_is_not_a_number_is_refused() -> None:
    for eta in (math.nan, math.inf):
        with pytest.raises(ValueError):
            State.start(2, eta)
    State.start(2, -0.5)
    # The number of options is a natural number, as in the Lean and the Rust.
    with pytest.raises(ValueError, match="the number of options is below 0"):
        State.start(-1, 1.0)


def test_no_options_and_no_rounds_answer_zero() -> None:
    state = State.start(0, 1.0)
    assert state.round([]) == 0.0
    assert state.check_valid() is None
    run = hedge([], 1.0)
    assert (run.total, run.expected) == (0.0, [])
    assert tuned_rate(0, 10) == 0.0


def test_each_piece_fails_alone_on_a_state_built_from_its_parts() -> None:
    eta = math.log(2)
    assert State(eta, [1.0, 0.0], [0.5, 1.0], [1 / 3, 2 / 3]).check_valid() is None
    weight = State(eta, [1.0, 0.0], [1.0, 2.0], [1 / 3, 2 / 3])
    assert not weight.is_weights_from_past_cost() and weight.is_distribution_is_normalized()
    assert weight.check_valid() == "invariant 1 (weights_from_past_cost)"
    dist = State(eta, [1.0, 0.0], [0.5, 1.0], [0.5, 0.5])
    assert dist.is_weights_from_past_cost() and not dist.is_distribution_is_normalized()
    assert dist.check_valid() == "invariant 2 (distribution_is_normalized)"
    assert not State(eta, [1.0, 0.0], [0.5], [1.0]).is_weights_from_past_cost()


def test_the_pieces_answer_on_infinite_and_zero_parts() -> None:
    eta = math.log(2)
    assert not State(eta, [-2000.0], [5.0], [1.0]).is_weights_from_past_cost()
    assert State(eta, [-2000.0], [math.inf], [1.0]).is_weights_from_past_cost()
    zero = State(eta, [0.0, 0.0], [0.0, 0.0], [0.5, 0.5])
    assert not zero.is_weights_from_past_cost() and not zero.is_distribution_is_normalized()


def test_weights_leave_the_range_of_a_float_once_eta_times_the_past_cost_passes_745() -> None:
    state = State.start(2, 100.0)
    for _ in range(7):
        state.round([1.0, 1.0])
    with pytest.raises(ZeroDivisionError):
        state.round([1.0, 1.0])
    assert state.weights[0] == 0.0



def test_a_state_whose_every_weight_is_0_is_judged_by_its_past_costs() -> None:
    # e^(-800) is 0 as a float, but the Lean's weights are e^(-800) each: the distribution is even.
    assert State(1.0, [800.0, 800.0], [0.0, 0.0], [0.5, 0.5]).check_valid() is None
    share = 1 / (1 + math.exp(-1))
    assert State(1.0, [800.0, 801.0], [0.0, 0.0], [share, 1 - share]).check_valid() is None
    assert (State(1.0, [800.0, 800.0], [0.0, 0.0], [1.0, 0.0]).check_valid()
            == "invariant 2 (distribution_is_normalized)")
    # Past -709 the weights are infinite, and the distribution is still the shares.
    infinite = State(1.0, [-1000.0, -1000.0, 0.0], [math.inf, math.inf, 1.0], [0.5, 0.5, 0.0])
    assert infinite.check_valid() is None
    # A negative weight and one that is not a number fail the piece, with no error.
    assert not State(1.0, [0.0, 0.0], [-1.0, 2.0], [-1.0, 2.0]).is_distribution_is_normalized()
    assert not State(1.0, [0.0], [math.nan], [1.0]).is_distribution_is_normalized()


def test_a_long_run_at_a_small_rate_breaks_invariant_1_by_rounding_alone() -> None:
    # The past cost's float sum drifts by about 2e-8; times eta, past a relative 1e-9.
    state = State.start(2, 0.065)
    for _ in range(100_000):
        state.round([0.1, 0.0])
    assert state.check_valid() == "invariant 1 (weights_from_past_cost)"

def test_a_weight_or_a_share_off_by_a_relative_1e_7_is_reported() -> None:
    # Off by 1e-7: a check loosened to a relative 1e-6 or 1e-3 would let both pass.
    eta = math.log(2)
    off = 1 + 1e-7
    assert State(eta, [1.0, 0.0], [0.5 * off, 1.0], [1 / 3, 2 / 3]).check_valid() == (
        "invariant 1 (weights_from_past_cost)")
    assert State(eta, [1.0, 0.0], [0.5, 1.0], [1 / 3 * off, 2 / 3]).check_valid() == (
        "invariant 2 (distribution_is_normalized)")
    # After 1,000 rounds the float rounding is still far below 1e-9.
    state = State.start(3, eta)
    for t in range(1_000):
        state.round(HEDGE[t % 4])
    assert state.check_valid() is None
    weight = copy.deepcopy(state)
    weight.weights[0] *= off
    assert weight.check_valid() == "invariant 1 (weights_from_past_cost)"
    share = copy.deepcopy(state)
    share.dist[0] *= off
    assert share.check_valid() == "invariant 2 (distribution_is_normalized)"


def test_a_factor_past_the_largest_float_raises_partway_through_the_round() -> None:
    state = State.start(2, 1e300)
    with pytest.raises(OverflowError):
        state.round([-1.0, 0.0])
    assert state.past == [-1.0, 0.0] and state.weights == [1.0, 1.0]


def test_a_run_whose_rate_times_past_cost_passes_700_stops_with_zero_division() -> None:
    # Costs inside [-1, 1], but eta times the past cost reaches 800: every weight underflows to 0.
    with pytest.raises(ZeroDivisionError):
        hedge([[1.0, 1.0]] * 400, 2.0)

rows = st.lists(st.lists(st.floats(-1, 1), min_size=6, max_size=6), max_size=40)


@settings(max_examples=200, deadline=None)
@given(st.integers(1, 5), st.floats(0.01, 2.0), rows)
def test_the_regret_is_within_the_bound_and_every_state_valid(
        n: int, eta: float, raw: list[list[float]]) -> None:
    costs = [r[:n] for r in raw]
    state = State.start(n, eta)
    total = 0.0
    for row in costs:
        total += state.round(row)
        assert state.check_valid() is None
    bound = math.log(n) / eta + eta * len(costs)
    for i in range(n):
        assert total <= sum(r[i] for r in costs) + bound + 1e-9


@settings(max_examples=200, deadline=None)
@given(st.integers(1, 5), rows.filter(bool))
def test_with_the_tuned_rate_the_regret_is_within_two_root_t_ln_n(
        n: int, raw: list[list[float]]) -> None:
    costs = [r[:n] for r in raw]
    run = hedge(costs, tuned_rate(n, len(costs)))
    bound = 2 * math.sqrt(len(costs) * math.log(n))
    for i in range(n):
        assert run.total <= sum(r[i] for r in costs) + bound + 1e-9

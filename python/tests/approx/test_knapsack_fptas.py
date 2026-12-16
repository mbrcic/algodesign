# SPDX-License-Identifier: Apache-2.0
"""The knapsack FPTAS: the fresh instance, which drops its heavy item first and keeps the lighter
of two packings of equal rounded value; no item fitting and every value zero; bad inputs; and on
random small instances a packing that fits and is worth at least (1 − ε) times the brute-force
optimum. The same tests as the Rust's, one for one (the Rust's table limit has no Python twin)."""

from __future__ import annotations

from fractions import Fraction

import pytest
from hypothesis import given, settings
from hypothesis import strategies as st

from algodesign.approx import naive
from algodesign.approx.knapsack_fptas import knapsack_fptas


def fractions(values: list[int]) -> list[Fraction]:
    return [Fraction(v) for v in values]


def test_fresh_instance_drops_the_heavy_item_and_keeps_the_lighter_of_two_equal_values() -> None:
    values, weights = fractions([11, 56, 14, 16, 77]), fractions([2, 3, 4, 5, 14])
    p = knapsack_fptas(values, weights, Fraction(10), Fraction(1, 2))
    assert p.scale == 7
    assert p.items == [0, 1, 2]
    assert (p.value, p.weight) == (Fraction(81), Fraction(9))
    assert naive.optimal_packing(values, weights, Fraction(10)) == 83


def test_no_item_fits_and_every_value_zero_give_the_empty_packing() -> None:
    p = knapsack_fptas(fractions([5]), fractions([3]), Fraction(2), Fraction(1, 2))
    assert p.items == [] and p.scale == 0
    p = knapsack_fptas(fractions([0, 0]), fractions([1, 1]), Fraction(2), Fraction(1, 2))
    assert p.items == [] and p.value == 0
    assert knapsack_fptas([], [], Fraction(2), Fraction(1, 2)).items == []


@pytest.mark.parametrize("values,weights,capacity,eps", [
    ([1], [], 1, Fraction(1, 2)), ([-1], [1], 1, Fraction(1, 2)), ([1], [1], -1, Fraction(1, 2)),
    ([1], [1], 1, Fraction(0))])
def test_bad_inputs_are_refused(values: list[int], weights: list[int], capacity: int,
                                eps: Fraction) -> None:
    with pytest.raises(ValueError):
        knapsack_fptas(fractions(values), fractions(weights), Fraction(capacity), eps)


@settings(max_examples=200, deadline=None)
@given(st.lists(st.tuples(st.integers(0, 60), st.integers(0, 12)), max_size=8),
       st.integers(0, 30),
       st.sampled_from([Fraction(1, 10), Fraction(1, 4), Fraction(1, 2), Fraction(3, 4),
                        Fraction(1), Fraction(2)]))
def test_the_packing_fits_and_is_within_one_minus_epsilon_of_the_optimum(
        items: list[tuple[int, int]], capacity: int, eps: Fraction) -> None:
    values, weights = fractions([v for v, _ in items]), fractions([w for _, w in items])
    p = knapsack_fptas(values, weights, Fraction(capacity), eps)
    assert p.weight <= capacity
    assert p.items == sorted(set(p.items))
    assert p.value == sum((values[i] for i in p.items), Fraction(0))
    assert p.weight == sum((weights[i] for i in p.items), Fraction(0))
    assert p.value >= (1 - eps) * naive.optimal_packing(values, weights, Fraction(capacity))

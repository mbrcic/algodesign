# SPDX-License-Identifier: Apache-2.0
"""Set cover by LP rounding: the plaza, whose LP optimum is the plaza zone alone; the small square,
whose LP optimum is 1/2 on every zone and whose threshold rounding takes all three; the 8-street
permit map; randomized rounding on the square with seed 22, which returns its second batch alone;
no element; an element in no set; a negative cost; the number of trials per batch,
decided exactly and checked against `⌊e^k⌋` and `⌈ln 2n⌉`; and on random small instances a cover
within `f` times the LP value, randomized rounding's cover reproduced by its seed, and the LP value
at most the brute-force optimum. The same tests as the Rust's, one for one, except where the two
find `k` and flip a coin differently: the Python checks the floor table against `e^k` to 60
digits, `exp_at_least`, and `⌈ln 2n⌉` on small `n`; the Rust checks its floor table against
`f64` and its integer coin threshold, which have no Python twin; and only the Python pins seed
22's two batches."""

from __future__ import annotations

import decimal
import importlib
import math
from fractions import Fraction

import pytest
from hypothesis import given, settings
from hypothesis import strategies as st

from algodesign._rng import SplitMix64
from algodesign.approx import Instance, naive, randomized_rounding, solve_cover_lp
from algodesign.approx.lp_rounding import exp_at_least, lp_rounding, trials_per_batch

# ⌊e^k⌋ for k = 0, …, 46, the Rust's table; e^46 exceeds 2n for every 64-bit n.
FLOOR_EXP = [
    1, 2, 7, 20, 54, 148, 403, 1096, 2980, 8103, 22026, 59874, 162754, 442413, 1202604, 3269017,
    8886110, 24154952, 65659969, 178482300, 485165195, 1318815734, 3584912846, 9744803446,
    26489122129, 72004899337, 195729609428, 532048240601, 1446257064291, 3931334297144,
    10686474581524, 29048849665247, 78962960182680, 214643579785916, 583461742527454,
    1586013452313430, 4311231547115195, 11719142372802611, 31855931757113756, 86593400423993746,
    235385266837019985, 639843493530054949, 1739274941520501047, 4727839468229346561,
    12851600114359308275, 34934271057485095348, 94961194206024488745,
]


def fractions(values: list[int]) -> list[Fraction]:
    return [Fraction(v) for v in values]


def plaza() -> Instance:
    """Streets 10, 12, 15, 20, 30, 60 as elements 0 to 5; set 0 the plaza zone, all six, at 61;
    sets 1 to 6 the solo zones, one street each, at the street's number."""
    return Instance(6, [set(range(6))] + [{k} for k in range(6)],
                    fractions([61, 10, 12, 15, 20, 30, 60]))


def square() -> Instance:
    """Three streets around a small square, and three zones of cost 1, each covering two."""
    return Instance(3, [{0, 1}, {1, 2}, {0, 2}], fractions([1, 1, 1]))


def permits() -> Instance:
    """The 8-street permit map: streets 1 to 8 as elements 0 to 7; zones P1 to P5."""
    streets = [[1, 6, 8], [1, 3, 5], [2, 4, 5], [1, 6, 7, 8], [2, 7]]
    return Instance(8, [{s - 1 for s in zone} for zone in streets], fractions([3, 3, 10, 12, 4]))


def frequency(instance: Instance) -> int:
    return max((sum(e in s for s in instance.sets) for e in range(instance.n)), default=1)


def covers(instance: Instance, chosen: list[int]) -> bool:
    return set().union(*(instance.sets[i] for i in chosen)) == set(range(instance.n))


def test_the_plaza_lp_takes_the_plaza_zone_alone_and_rounding_buys_it_at_61() -> None:
    answer = lp_rounding(plaza())
    assert answer.x == fractions([1, 0, 0, 0, 0, 0, 0])
    assert answer.lp_value == 61
    assert (answer.chosen, answer.cost) == ([0], Fraction(61))


def test_the_square_lp_is_one_half_on_every_zone_and_rounding_takes_all_three() -> None:
    answer = lp_rounding(square())
    assert answer.x == [Fraction(1, 2)] * 3
    assert answer.lp_value == Fraction(3, 2)
    assert frequency(square()) == 2
    assert (answer.chosen, answer.cost) == ([0, 1, 2], Fraction(3))


def test_the_permit_map_rounds_to_p1_p2_p3_p5_at_the_optimum() -> None:
    instance = permits()
    opt, _ = naive.optimal_cover(instance) or (None, None)
    assert opt == 20 and frequency(instance) == 3
    answer = lp_rounding(instance)
    assert covers(instance, answer.chosen)
    assert answer.lp_value <= opt
    assert answer.cost <= frequency(instance) * answer.lp_value
    assert (answer.chosen, answer.cost, answer.lp_value) == ([0, 1, 2, 4], Fraction(20),
                                                             Fraction(20))
    drawn = randomized_rounding(instance, 0)
    assert covers(instance, drawn.chosen)
    assert drawn.cost <= 2 * trials_per_batch(8) * opt


def test_the_square_randomized_cover_takes_two_zones_for_each_seed_shown() -> None:
    chosen = [randomized_rounding(square(), seed).chosen for seed in range(5)]
    assert chosen == [[1, 2], [0, 1], [1, 2], [0, 1], [0, 1]]



def test_seed_22_returns_the_second_batch_alone_not_the_union_of_both() -> None:
    # Two trials a batch, each set taken when its draw over 2^64 is below 1/2: the first batch
    # takes zone 2 alone and misses street 1; the second takes zones 0 and 1, which cover.
    rng = SplitMix64(22)
    half = Fraction(1, 2)
    batches = [{i for _ in range(2) for i in range(3) if Fraction(rng.next_u64(), 1 << 64) < half}
               for _ in range(2)]
    assert batches == [{2}, {0, 1}]
    assert randomized_rounding(square(), 22).chosen == [0, 1]

def test_no_element_gives_the_empty_cover_and_draws_nothing(
        monkeypatch: pytest.MonkeyPatch) -> None:
    drawn: list[int] = []

    class Counted(SplitMix64):
        def next_u64(self) -> int:
            drawn.append(super().next_u64())
            return drawn[-1]

    monkeypatch.setattr(importlib.import_module("algodesign.approx.lp_rounding"), "SplitMix64",
                        Counted)
    instance = Instance(0, [set()], fractions([2]))
    assert lp_rounding(instance).chosen == []
    answer = randomized_rounding(instance, 7)
    assert (answer.chosen, answer.cost, answer.lp_value) == ([], Fraction(0), Fraction(0))
    assert drawn == []
    randomized_rounding(square(), 7)
    assert drawn  # the count does see draws, on an instance with elements


def test_an_element_in_no_set_is_named() -> None:
    with pytest.raises(ValueError, match="element 1 lies in no set"):
        solve_cover_lp(Instance(3, [{0}, {2}], fractions([1, 1])))


def test_a_negative_cost_is_refused_since_the_lp_is_unbounded() -> None:
    with pytest.raises(ValueError, match="set 1 has a negative cost"):
        lp_rounding(Instance(1, [{0}, {0}], fractions([1, -1])))


def test_the_floor_table_is_floor_of_e_to_the_k() -> None:
    with decimal.localcontext() as context:
        context.prec = 60
        assert FLOOR_EXP == [int(decimal.Decimal(k).exp()) for k in range(47)]
    assert FLOOR_EXP[46] >= 2 * (2**64 - 1)


def test_trials_per_batch_steps_up_exactly_past_each_floor() -> None:
    assert trials_per_batch(0) == 0
    for k in range(1, 47):
        last = FLOOR_EXP[k] // 2  # the largest n with 2n ≤ ⌊e^k⌋
        assert (trials_per_batch(last), trials_per_batch(last + 1)) == (k, k + 1)


def test_trials_per_batch_is_the_ceiling_of_ln_2n_on_small_n() -> None:
    assert all(trials_per_batch(n) == math.ceil(math.log(2 * n)) for n in range(1, 5000))


def test_exp_at_least_decides_e_to_the_k_against_its_floor() -> None:
    for k in range(20):
        assert exp_at_least(k, FLOOR_EXP[k]) and not exp_at_least(k, FLOOR_EXP[k] + 1)


@st.composite
def instances(draw: st.DrawFn) -> Instance:
    """Up to 6 elements and 6 sets, costs 0 to 10 in halves; every element in some set."""
    n = draw(st.integers(0, 6))
    m = draw(st.integers(1, 6))
    sets = [set(draw(st.lists(st.integers(0, n - 1), max_size=n))) if n else set()
            for _ in range(m)]
    for e in range(n):
        if not any(e in s for s in sets):
            sets[draw(st.integers(0, m - 1))].add(e)
    costs = [Fraction(draw(st.integers(0, 20)), 2) for _ in range(m)]
    return Instance(n, sets, costs)


@settings(max_examples=200, deadline=None)
@given(instances())
def test_threshold_rounding_covers_within_f_times_the_lp_value(instance: Instance) -> None:
    answer = lp_rounding(instance)
    assert covers(instance, answer.chosen)
    assert answer.chosen == sorted(set(answer.chosen))
    assert answer.cost == sum((instance.costs[i] for i in answer.chosen), Fraction(0))
    assert answer.cost <= frequency(instance) * answer.lp_value
    assert all(xi >= 0 for xi in answer.x)
    for e in range(instance.n):
        assert sum((x for x, s in zip(answer.x, instance.sets, strict=True) if e in s),
                   Fraction(0)) >= 1
    assert answer.lp_value == sum((c * x for c, x in zip(instance.costs, answer.x, strict=True)),
                                  Fraction(0))
    opt = naive.optimal_cover(instance)
    assert opt is not None and answer.lp_value <= opt[0]


@settings(max_examples=200, deadline=None)
@given(instances(), st.integers(0, 2**64 - 1))
def test_randomized_rounding_covers_and_its_seed_reproduces_it(instance: Instance,
                                                               seed: int) -> None:
    answer = randomized_rounding(instance, seed)
    assert covers(instance, answer.chosen)
    assert answer.chosen == sorted(set(answer.chosen))
    assert answer.cost == sum((instance.costs[i] for i in answer.chosen), Fraction(0))
    assert randomized_rounding(instance, seed) == answer

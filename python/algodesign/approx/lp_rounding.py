# SPDX-License-Identifier: Apache-2.0
"""Set cover by LP rounding: solve the covering LP, then turn its fractional answer into a cover.

The instance is greedy set cover's `Instance`: elements `0, …, n - 1` and sets, each with a cost.
Its LP relaxation gives each set `i` a value `xᵢ ≥ 0` and asks

    minimize Σ cᵢ xᵢ   subject to   Σ_{i : e ∈ Sᵢ} xᵢ ≥ 1 for every element e,   x ≥ 0.

A cover is a solution with every `xᵢ` 0 or 1, so the LP's optimum, the LP value, is at most an
optimal cover's cost. `solve_cover_lp` solves it with the Linear programming chapter's
generalized simplex method (`algodesign.lp.general.solve`), written in standard form as maximize
`−cᵀx` subject to `−A x ≤ −1`, `x ≥ 0`. Two methods round its answer.

**Threshold rounding** (`lp_rounding`; Vazirani, *Approximation Algorithms*, Theorem 14.2,
pp. 119–120). Let `f` be the largest frequency, the most sets any one element lies in, and keep
every set with `xᵢ ≥ 1/f`. Why it covers: an element lies in at most `f` sets and their values add
up to at least 1, so one of them is at least `1/f`. Why it is cheap: every kept set has
`f·xᵢ ≥ 1`, so the cover costs at most `Σ f cᵢ xᵢ = f` times the LP value, and so at most `f`
times an optimal cover.

**Randomized rounding** (`randomized_rounding`; Williamson and Shmoys, *The Design of
Approximation Algorithms*, §1.7, pp. 28–31, and Theorem 1.17, p. 30). A trial takes each set `i`
with probability `min(xᵢ, 1)`; a batch is the union of `k = ⌈ln 2n⌉` trials, and batches are drawn
until one covers every element. Why one batch covers with probability at least 1/2: a trial misses
an element with probability `Π (1 − min(xᵢ, 1))` over the sets holding it, at most `1/e` since
`1 − x ≤ e^(−x)` and their values add up to at least 1; so all `k` trials miss it with probability
at most `e^(−k) ≤ 1/(2n)`, and some element is missed with probability at most
`n · 1/(2n) = 1/2`. Why it is cheap: one trial's expected cost is at most the LP value, so a
batch's is at most `k` times it, and the batch returned, a batch conditioned on covering, at most
`2k` times it, since covering has probability at least 1/2.

Example, the chapter's plaza: streets 0 to 5, set 0 the plaza zone over all six at €61, and sets
1 to 6 the streets' solo zones at €10, €12, €15, €20, €30 and €60. The LP puts 1 on the plaza zone
and 0 on the rest, so both methods buy the plaza zone alone, for €61.

    from fractions import Fraction
    from algodesign.approx import Instance
    from algodesign.approx.lp_rounding import lp_rounding, randomized_rounding

    zones = [set(range(6))] + [{s} for s in range(6)]
    fees = [Fraction(f) for f in (61, 10, 12, 15, 20, 30, 60)]
    plaza = Instance(6, zones, fees)
    lp_rounding(plaza).chosen  # [0]
    lp_rounding(plaza).cost  # 61
    randomized_rounding(plaza, seed=1).chosen  # [0]

Each coin compares exactly: the draw `u`, a 64-bit integer from the seeded SplitMix64, takes set
`i` when `u / 2⁶⁴ < min(xᵢ, 1)`, compared as fractions. So the coin takes a set with probability
`min(xᵢ, 1)` rounded up to a multiple of `2⁻⁶⁴`, which adds at most `k · 2⁻⁶⁴` times the sets'
total cost to a batch's expected cost. These bounds, as the Lean proves them, are for
independent coins; a seeded run draws its coins from one SplitMix64 stream, which makes the run
reproducible but is not independent coins. Every trial draws once for every set, in index
order, so a seed gives the same draws, and the same cover, in both languages. `trials_per_batch`
finds `k` without floating point, as the least `k ≥ 0` with `e^k ≥ 2n`, so that `n = 0` gives no
trial and the empty cover.

The bounds need every cost non-negative, and the LP needs it too: with a negative cost its
minimum is unbounded, so `solve_cover_lp` raises a `ValueError` naming the first such set. An
element that lies in no set makes the LP infeasible and a cover impossible: a `ValueError` names
the lowest such element. Every number is a `fractions.Fraction`, exact. Cost: one LP solve, then
one pass over the sets for threshold rounding, or one draw per set per trial for randomized
rounding, with `k` trials a batch and on average at most 2 batches.

The Rust differs here: it turns each `min(xᵢ, 1)` into the integer threshold `⌈min(xᵢ, 1) · 2⁶⁴⌉`
once, so that a coin is one integer comparison; `trials_per_batch` reads `k` from a table of
`⌊e^k⌋` for `k = 0, …, 46`, where the Python decides `e^k ≥ 2n` from the series of `e^k`; and its
fraction is a pair of 128-bit integers, so a number that outgrows it ends the run with an error,
where the Python's `Fraction` always answers.

The Lean statements behind this module, in `lean/AlgoDesign/Approx/`: the LP value is at most
every cover's cost, `lpCost_le_cover`; threshold rounding covers, `lpRounding_covers`; it costs at
most f times the LP value, `lpRounding_le_f_lp`, and so at most f times an optimal cover,
`lpRounding_le_f_opt`; ⌈ln 2n⌉ is the least k with e^k ≥ 2n, `batchSize_le_iff`; randomized
rounding returns a cover, `returned_covers`; one batch covers with probability at least 1/2,
`succProb_ge_half`; the expected cost of a batch is at most k times the LP value,
`expected_batch_cost_le_lp`; the expected cost of the batch returned is at most 2k times it,
`expected_returned_cost_le`; on average at most 2 batches are drawn, `expected_batches_le_two`.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction

from algodesign._rng import SplitMix64
from algodesign.lp.duality import Problem
from algodesign.lp.general import solve
from algodesign.lp.simplex import Optimal

from .set_cover import Instance


@dataclass(frozen=True)
class Rounding:
    """The answer: the chosen sets in increasing order, the LP's optimal `x` (one value per set),
    the LP value, and the cover's cost."""

    chosen: list[int]
    x: list[Fraction]
    lp_value: Fraction
    cost: Fraction


def solve_cover_lp(instance: Instance) -> tuple[list[Fraction], Fraction]:
    """The covering LP's optimal `x`, one value per set, and its optimum, the LP value. A
    `ValueError` names the lowest element in no set, or the first set with a negative cost."""
    for e in range(instance.n):
        if not any(e in s for s in instance.sets):
            raise ValueError(f"element {e} lies in no set, so no cover exists")
    for i, c in enumerate(instance.costs):
        if c < 0:
            raise ValueError(f"set {i} has a negative cost, so the covering LP is unbounded")
    # maximize −cᵀx subject to −A x ≤ −1: one row per element, −1 under every set holding it
    rows = [[Fraction(-1) if e in s else Fraction(0) for s in instance.sets]
            for e in range(instance.n)]
    outcome = solve(Problem(rows, [Fraction(-1)] * instance.n, [-c for c in instance.costs]))
    assert isinstance(outcome, Optimal)  # the checks above rule out the other two outcomes
    return outcome.x, -outcome.value


def lp_rounding(instance: Instance) -> Rounding:
    """Threshold rounding: every set whose LP value is at least `1/f`, `f` the largest
    frequency; with no element, `f` is taken as 1 and nothing is kept."""
    x, lp_value = solve_cover_lp(instance)
    f = max((sum(e in s for s in instance.sets) for e in range(instance.n)), default=1)
    chosen = [i for i, xi in enumerate(x) if xi >= Fraction(1, f)]
    return Rounding(chosen, x, lp_value, sum((instance.costs[i] for i in chosen), Fraction(0)))


def exp_at_least(k: int, m: int) -> bool:
    """Whether `e^k ≥ m`, for integers `k, m ≥ 0`, decided exactly. The partial sums of
    `e^k = Σ k^j / j!` are lower bounds; a partial sum plus its tail, bounded by a geometric
    series once `j + 1 > k`, is an upper bound. `e^k` is irrational for `k ≥ 1`, so it is never
    `m`, and one of the two bounds settles the question."""
    if k == 0:
        return m <= 1
    total, term, j = Fraction(0), Fraction(1), 0
    while True:
        total += term  # now the sum of k^i / i! over i ≤ j
        j += 1
        term = term * k / j  # k^j / j!, the first term left out
        if total >= m:
            return True
        if j + 1 > k and total + term * (j + 1) / (j + 1 - k) < m:
            return False


def trials_per_batch(n: int) -> int:
    """`⌈ln 2n⌉` trials for `n ≥ 1` elements, and 0 for none: the least `k ≥ 0` with
    `e^k ≥ 2n`."""
    k = 0
    while not exp_at_least(k, 2 * n):
        k += 1
    return k


def randomized_rounding(instance: Instance, seed: int) -> Rounding:
    """Randomized rounding: batches of `k` trials, each taking set `i` with probability
    `min(xᵢ, 1)` from SplitMix64 seeded by `seed`, until a batch's union covers every element;
    that batch, in increasing order."""
    rng = SplitMix64(seed)
    x, lp_value = solve_cover_lp(instance)
    k = trials_per_batch(instance.n)
    while True:
        chosen = set()
        for _ in range(k):
            for i, xi in enumerate(x):
                if Fraction(rng.next_u64(), 1 << 64) < min(xi, Fraction(1)):
                    chosen.add(i)
        if set().union(*(instance.sets[i] for i in chosen)) == set(range(instance.n)):
            return Rounding(sorted(chosen), x, lp_value,
                            sum((instance.costs[i] for i in chosen), Fraction(0)))

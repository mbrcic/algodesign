# SPDX-License-Identifier: Apache-2.0
"""Multiplicative weights: choose among `n` options round after round, each option's cost revealed
only after the choice, and do nearly as well as the best option in hindsight.

The method keeps one weight per option, all 1 at the start, and chooses in proportion to the
weights. After each round it is told every option's cost, a number in `[-1, 1]`, and:

- multiplies each option's weight by `e^(-η · its cost)`, `η` the learning rate;
- divides each weight by the total, which gives the distribution for the next round.

Example, the chapter's forecasts: forecasts 1 to 4 are options 0 to 3, over ten days, each with
cost 1 on a day it was wrong and 0 on a day it was right, and `η = ln 2`, so a wrong day halves a
weight. Your expected total cost, the expected number of days you followed a wrong forecast, is
193/35 up to the floats' rounding.

    import math
    from algodesign.approx import hedge

    days = [[1, 0, 0, 0], [0, 1, 1, 1], [1, 0, 0, 0], [0, 1, 1, 1], [1, 1, 0, 0],
            [1, 1, 0, 0], [0, 0, 1, 1], [1, 0, 1, 0], [0, 0, 1, 1], [0, 1, 1, 0]]
    run = hedge(days, math.log(2))
    run.total  # 193 / 35

Why it works: each weight is then `e^(-η · its total past cost)`, so the best option's weight is
large, and the total weight, which is at least that, shrinks by a known factor whenever your
expected cost is high (Hoeffding's lemma bounds each round's factor). Comparing the two, for a
learning rate `η > 0` your expected total cost over `T` rounds exceeds every option's total by at
most `ln n / η + η T`, and with `η = √(ln n / T)` (`tuned_rate`) by at most `2 √(T ln n)`, so the
average regret per round goes to zero (Arora, Hazan and Kale, "The Multiplicative Weights Update
Method: a Meta-Algorithm and Applications", *Theory of Computing* 8 (2012), the update (2.6),
p. 128, and Theorem 2.3, p. 129). Your expected cost in a round is the round's costs weighted by
the distribution reported before them. A cost outside `[-1, 1]` raises a `ValueError`, and the
state is unchanged.

The numbers are floats, since `e^(-η · cost)` is irrational, and the weights are kept as the method
states them. That limits how long a run can be. Once `η` times an option's total past cost passes
about 700, the weights fall to subnormal floats, which hold only a few bits, or to 0. A weight
multiplied by `e^(-η · cost)` can then come back unchanged, so the distribution freezes; when
every weight is 0, dividing by their total raises a `ZeroDivisionError`, partway through a round
that has changed the state by then. From there on the answers no longer meet the regret bound.
The Rust, which works from the past costs in the log domain (below), has no such limit and is the
one to use for long runs. Once `η` times an option's total past cost falls below about -709, its
weight passes the largest float: it becomes infinite, with no error, and its share is then not a
number. A single factor `e^(-η · cost)` past the largest float raises an `OverflowError`, partway
through a round that has changed the state by then.

The two checks compare within a relative `1e-9` (`math.isclose`), and answer on any state. On
long runs the float sum of an option's past costs drifts by rounding, and `η` times that drift can
pass a relative `1e-9`. The check of invariant 1 then reports a state the method itself reached.
It does from about 100,000 rounds at `η = 0.065` with the costs `[0.1, 0]`, and from about 616,000
rounds at the tuned rate `η = 0.000833` with the costs `[0.3, 0]`. The Rust computes each weight
from its past cost, so its check holds there. Use the Rust for long runs.

`State` is a state of the method, as the Lean's `State`: the learning rate, and for each option its
total past cost, its weight and its share of the distribution. `State.start` and `State.round` run
the method one round at a time, and `hedge` runs them over a list of rounds. The
two `is_` methods are the pieces of the Lean `Valid`; `check_valid` names the first that fails.

The Rust differs here: it keeps only the past costs and the distribution, and computes a weight
when asked. A round computes the distribution from the past costs in the log domain, each share
`e^(-η · (past cost - b))` over their total, `b` the past cost of the heaviest weight, so the
distribution stays exact where this module's weights leave the range of a float. A round
allocates nothing.

The Lean statements behind this module, in `lean/AlgoDesign/Approx/MultiplicativeWeights/`
(specification: `MultiplicativeWeights/Spec.lean`): the start is valid, `start_valid`; every round
keeps it valid, `step_keeps`; your expected total cost exceeds every option's by at most
ln n/η + ηT for η > 0, `regretWithinRate`; with the tuned rate by at most 2√(T ln n),
`tunedRegret`; each round updates all n weights, `updatesAllWeights`; a cost outside [-1, 1] is
refused, `refusesOutOfRange`; together, the box's contract, `contract`. The last five are in
`lean/AlgoDesign/Approx/MultiplicativeWeights.lean`; `start_valid` and `step_keeps` are in
`MultiplicativeWeights/Step.lean`.
"""

from __future__ import annotations

import math
from dataclasses import dataclass

LABELS = (
    "invariant 1 (weights_from_past_cost)",
    "invariant 2 (distribution_is_normalized)",
)

TOLERANCE = 1e-9


@dataclass
class State:
    """A state of the method (Lean `State`): the learning rate `eta`, and for each option its total
    past cost, its weight and its share of the distribution for the next round."""

    eta: float
    past: list[float]
    weights: list[float]
    dist: list[float]

    @staticmethod
    def start(n: int, eta: float) -> State:
        """No past cost, every weight 1, the uniform distribution (Lean `start`). A number of
        options below 0, or a learning rate that is not a finite number, raises a `ValueError`."""
        if n < 0:
            raise ValueError(f"{n} options: the number of options is below 0")
        if not math.isfinite(eta):
            raise ValueError("the learning rate is not a finite number")
        return State(eta, [0.0] * n, [1.0] * n, [1 / n] * n if n else [])

    def round(self, costs: list[float]) -> float:
        """One round (Lean `step`): your expected cost under the current distribution; then each
        cost is added to its option's past cost, each weight multiplied by `e^(-η · cost)`, and
        the distribution becomes the weights divided by their total."""
        if len(costs) != len(self.past):
            raise ValueError(f"{len(costs)} costs for {len(self.past)} options")
        for i, c in enumerate(costs):
            if not -1 <= c <= 1:
                raise ValueError(f"option {i}'s cost lies outside [-1, 1]")
        expected = 0.0
        total = 0.0
        for i, c in enumerate(costs):
            expected += self.dist[i] * c
            self.past[i] += c
            self.weights[i] *= math.exp(-self.eta * c)
            total += self.weights[i]
        self.dist = [w / total for w in self.weights]
        return expected

    def is_weights_from_past_cost(self) -> bool:
        """Box invariant 1: each option's weight is `e^(-η · its total past cost)` (Lean
        `WeightsFromPastCost`)."""
        return len(self.weights) == len(self.past) and all(
            math.isclose(w, _exp(-self.eta * p), rel_tol=TOLERANCE)
            for w, p in zip(self.weights, self.past, strict=True))

    def is_distribution_is_normalized(self) -> bool:
        """Box invariant 2: your distribution is the normalized weights (Lean
        `DistributionIsNormalized`). The Lean's weights are real numbers, so the weights are
        normalized by their logarithms: a weight that is `e^(-η · its past cost)` counts as that
        number even where the float is 0 or infinite, any other as the number held, and a
        negative weight, which has no logarithm, fails the piece; each is divided by the largest
        before the total is taken."""
        logs = [-self.eta * self.past[i]
                if i < len(self.past) and w == _exp(-self.eta * self.past[i]) else _log(w)
                for i, w in enumerate(self.weights)]
        top = max((x for x in logs if not math.isnan(x)), default=-math.inf)
        shares = [math.exp(x - top) for x in logs]  # the largest is 1, or not a number
        total = sum(shares)
        return len(self.dist) == len(shares) and all(
            math.isclose(d, s / total, rel_tol=TOLERANCE)
            for d, s in zip(self.dist, shares, strict=True))

    def check_valid(self) -> str | None:
        """The first piece the state breaks, by its label, or `None`."""
        pieces = (self.is_weights_from_past_cost, self.is_distribution_is_normalized)
        for label, holds in zip(LABELS, pieces, strict=True):
            if not holds():
                return label
        return None

    def is_valid(self) -> bool:
        """The Lean `Valid`: both pieces hold."""
        return self.check_valid() is None


def _exp(x: float) -> float:
    """`e^x`, infinity where it passes the largest float."""
    try:
        return math.exp(x)
    except OverflowError:
        return math.inf


def _log(w: float) -> float:
    """`ln w`: minus infinity for 0, and not a number for a negative weight or one not a number."""
    if w > 0:
        return math.log(w)
    return -math.inf if w == 0 else math.nan


def tuned_rate(n: int, rounds: int) -> float:
    """The learning rate set from the number of options and of rounds, `√(ln n / rounds)`; 0 when
    there are no rounds or no options."""
    if n == 0 or rounds == 0:
        return 0.0
    return math.sqrt(math.log(n) / rounds)


@dataclass(frozen=True)
class Run:
    """The method's run: the distribution reported before each round, your expected cost in each,
    and their total."""

    distributions: list[list[float]]
    expected: list[float]
    total: float


def hedge(costs: list[list[float]], eta: float) -> Run:
    """Multiplicative weights, in the Hedge form, over the rounds `costs`, each a list of every
    option's cost; the number of options is the first round's length."""
    state = State.start(len(costs[0]) if costs else 0, eta)
    distributions, expected = [], []
    total = 0.0
    for row in costs:
        distributions.append(list(state.dist))
        expected.append(state.round(row))
        total += expected[-1]
    return Run(distributions, expected, total)

# SPDX-License-Identifier: Apache-2.0
"""Greedy set cover with dual fitting.

An instance has elements `0, …, n - 1` and sets `0, …, m - 1`, each a set of elements with a cost.
The method starts with nothing chosen and takes one set per step:

- it compares every set not yet chosen, and takes the one with the lowest cost per newly covered
  element, a tie going to the lowest set index;
- each element the set newly covers gets that cost per newly covered element as its price;
- it stops when every element is covered.

Example, the chapter's east quarter: streets 1 to 8 are elements 0 to 7, zones P1 to P5 are sets
0 to 4, and greedy takes P1, P2, P5 and P3 for €20.

    from fractions import Fraction
    from algodesign.approx import Instance, greedy_set_cover

    zones = [{0, 5, 7}, {0, 2, 4}, {1, 3, 4}, {0, 5, 6, 7}, {1, 6}]
    fees = [Fraction(f) for f in (3, 3, 10, 12, 4)]
    cover = greedy_set_cover(Instance(8, zones, fees))
    cover.chosen  # [0, 1, 4, 2]
    cover.cost  # 20

Why the prices matter: they add up to the cover's cost, and each set's elements are priced at most
`H(|S|)` times its cost, `H(k) = 1 + 1/2 + … + 1/k`. So the prices divided by `H(d)`, `d` the
largest set's size, fit under every set's cost: they are dual feasible, and their total is a lower
bound on every cover's cost. The cover therefore costs at most `H(d)` times an optimal one, and the
prices are the certificate (Williamson and Shmoys, *The Design of Approximation Algorithms*,
Algorithm 1.2, p. 25, and Theorem 1.12, pp. 26–27; Kleinberg and Tardos, *Algorithm Design*,
§11.3; the prices are Vazirani's, *Approximation Algorithms*, p. 16; the tie rule is that of
Cormen et al., Exercise 35.3-1). The bound needs every cost non-negative; with a negative cost the
method still runs, and the bound can fail. An element that lies in no set makes a cover impossible:
`State.start` raises a `ValueError` naming the lowest such element.

Every number is a `fractions.Fraction`, exact. Cost: one step per chosen set, each comparing the
sets not yet chosen; here each comparison also finds the set's newly covered elements by a set
difference.

`State` is a state of the method, as the Lean's `State`: the instance, the chosen sets in the order
they were taken, and the prices of the elements that have one. `State.start` and `State.step` run
the method one set at a time, and `greedy_set_cover_with_comparisons` runs them to the end. The
two `is_` methods are the pieces of the Lean `Valid`, each computed from its definition and
answering on any state, broken or not; `check_valid` names the first that fails.

The Rust differs here: it keeps, for each set, how many of its elements are not yet covered, and
lowers those counts when an element is covered, so a step compares the remaining sets without
reading their elements, where the Python takes a set difference for every set at every step. Its
`greedy_set_cover` takes the same sets, in the same order and at the same prices, from a lazy
priority queue when no cost is negative: it keeps the sets by their cost per newly covered
element and recomputes only the key of the set on top; with a negative cost it runs the plain
loop. Its fraction is a pair of 128-bit integers, so a number that outgrows it ends the run with
an error, where the Python's `Fraction` always answers.

The Lean statements behind this module, in `lean/AlgoDesign/Approx/SetCover/` (specification:
`SetCover/Spec.lean`): the start is valid, `start_valid`; every step keeps it valid, `step_keeps`;
a tie goes to the lowest index, `pick_lowest`; the chosen sets cover every element at cost at most
H(d) times an optimal cover, `coversWithinRatio`; the prices sum to the cost and, divided by H(d),
are dual feasible, `pricesBoundOpt`; one step per chosen set, `oneStepPerSet`; each comparing the
sets not yet chosen, `comparesRemaining`; an element in no set is reported, `reportsUncovered`;
together, the box's contract, `contract`.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from fractions import Fraction

LABELS = (
    "invariant 1 (prices_sum_to_cost)",
    "invariant 2 (most_cost_effective)",
)


@dataclass
class Instance:
    """Elements `0, …, n - 1`, and sets, each a set of elements with a cost (Lean `Instance`).

    A `ValueError` names what breaks the shape: a number of elements below 0, a cost missing or
    extra, or a set naming an element outside `0..n`."""

    n: int
    sets: list[set[int]]
    costs: list[Fraction]

    def __post_init__(self) -> None:
        if self.n < 0:
            raise ValueError(f"{self.n} elements: the number of elements is below 0")
        if len(self.costs) != len(self.sets):
            raise ValueError(f"{len(self.costs)} costs for {len(self.sets)} sets")
        for j, s in enumerate(self.sets):
            outside = [e for e in s if not 0 <= e < self.n]
            if outside:
                raise ValueError(f"set {j} names element {min(outside)}, outside the elements")


@dataclass(frozen=True)
class Step:
    """What one step found (Lean `Step`): the set taken and how many sets the step compared, or
    `None` and 0 when no set covers anything new, every element being covered."""

    taken: int | None
    compared: int


@dataclass(frozen=True)
class Cover:
    """The answer: the chosen sets in the order they were taken, each element's price, and the
    cover's cost, which the prices add up to."""

    chosen: list[int]
    prices: list[Fraction]
    cost: Fraction


@dataclass
class State:
    """A state of the method (Lean `State`): the instance, the chosen sets in the order they were
    taken, and the price of each element that has one."""

    instance: Instance
    chosen: list[int] = field(default_factory=list)
    prices: dict[int, Fraction] = field(default_factory=dict)

    @staticmethod
    def start(instance: Instance) -> State:
        """Nothing chosen, no price (Lean `start`). An element in no set makes a cover impossible;
        the lowest one is named in a `ValueError`."""
        for e in range(instance.n):
            if not any(e in s for s in instance.sets):
                raise ValueError(f"element {e} lies in no set, so no cover exists")
        return State(instance)

    def covered_by(self, chosen: list[int]) -> set[int]:
        """The elements the sets `chosen` cover."""
        return set().union(*(self.instance.sets[j] for j in chosen))

    def step(self) -> Step:
        """Take the most cost-effective set not yet chosen, a tie going to the lowest index, and
        price its newly covered elements at its cost per newly covered element (Lean `step`)."""
        covered = self.covered_by(self.chosen)
        if len(covered) == self.instance.n:
            return Step(None, 0)
        best = None
        compared = 0
        for j, s in enumerate(self.instance.sets):
            if j in self.chosen:
                continue
            compared += 1
            new = s - covered
            if new:
                ratio = self.instance.costs[j] / len(new)
                if best is None or ratio < best[1]:
                    best = (j, ratio, new)
        if best is None:
            return Step(None, 0)
        j, ratio, new = best
        self.chosen.append(j)
        for e in new:
            self.prices[e] = ratio
        return Step(j, compared)

    def is_prices_sum_to_cost(self) -> bool:
        """Box invariant 1: every covered element has a price, its set's cost per newly covered
        element when the set was taken; the prices sum to the chosen sets' cost (Lean
        `PricesSumToCost`). A priced element's set is the first chosen set it lies in. A chosen set
        that is not a set of the instance fails the piece."""
        if not self._chosen_are_sets():
            return False
        if not all(e in self.prices for e in self.covered_by(self.chosen)):
            return False
        for e, price in self.prices.items():
            first = [k for k, j in enumerate(self.chosen) if e in self.instance.sets[j]]
            if not first or price != self.ratio_at(first[0], self.chosen[first[0]]):
                return False
        cost = sum((self.instance.costs[j] for j in self.chosen), Fraction(0))
        return sum(self.prices.values(), Fraction(0)) == cost

    def ratio_at(self, k: int, j: int) -> Fraction | None:
        """Set `j`'s cost per element it would newly cover after the first `k` chosen sets, or
        `None` if it would cover nothing new."""
        new = self.instance.sets[j] - self.covered_by(self.chosen[:k])
        return self.instance.costs[j] / len(new) if new else None

    def is_most_cost_effective(self) -> bool:
        """Box invariant 2: each chosen set was the most cost-effective when it was taken: it
        covered something new, and no set that would have covered something new had a lower cost
        per newly covered element (Lean `MostCostEffective`). A chosen set that is not a set of the
        instance fails the piece."""
        if not self._chosen_are_sets():
            return False
        for k, taken in enumerate(self.chosen):
            ratio = self.ratio_at(k, taken)
            others = [r for j in range(len(self.instance.sets))
                      if (r := self.ratio_at(k, j)) is not None]
            if ratio is None or min(others) < ratio:
                return False
        return True

    def _chosen_are_sets(self) -> bool:
        """Whether every chosen set is one of the instance's sets `0, …, m - 1`."""
        return all(0 <= j < len(self.instance.sets) for j in self.chosen)

    def check_valid(self) -> str | None:
        """The first piece the state breaks, by its label, or `None`."""
        pieces = (self.is_prices_sum_to_cost, self.is_most_cost_effective)
        for label, holds in zip(LABELS, pieces, strict=True):
            if not holds():
                return label
        return None

    def is_valid(self) -> bool:
        """The Lean `Valid`: both pieces hold."""
        return self.check_valid() is None


def greedy_set_cover_with_comparisons(instance: Instance) -> tuple[Cover, int]:
    """Greedy set cover, and how many sets its steps compared in all."""
    state = State.start(instance)
    compared = 0
    while (step := state.step()).taken is not None:
        compared += step.compared
    cost = sum((instance.costs[j] for j in state.chosen), Fraction(0))
    prices = [state.prices.get(e, Fraction(0)) for e in range(instance.n)]
    return Cover(state.chosen, prices, cost), compared


def greedy_set_cover(instance: Instance) -> Cover:
    """Greedy set cover: the chosen sets, each element's price, and the cover's cost."""
    return greedy_set_cover_with_comparisons(instance)[0]

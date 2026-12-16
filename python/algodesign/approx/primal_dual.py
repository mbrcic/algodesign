# SPDX-License-Identifier: Apache-2.0
"""Primal-dual vertex cover, within twice the optimum, and primal-dual set cover, within `f` times
it.

A graph has vertices `0, …, n - 1`, each with a weight, and edges in a stated order. Each edge gets
a price (its dual variable), and a vertex is tight when the prices of its edges add up to its
weight. The method takes the edges in order:

- an edge with an endpoint already in the cover gets price 0;
- otherwise its price rises until an endpoint is tight, by the smaller of the two endpoints'
  slacks (weight minus the prices already on its edges), and every endpoint that became tight
  enters the cover, the first endpoint first.

A loop `(u, u)` counts once at `u`, so its price rises until `u` is tight.

Why the cover is within twice the optimum: every price is non-negative and no vertex's prices add
up to more than its weight, so the prices are dual feasible, and by weak duality their sum is at
most an optimal cover's weight. Every cover vertex is tight, so the cover's weight is the sum, over
its vertices, of their edges' prices, and each price is counted at most twice, once per endpoint.
So the cover weighs at most twice the prices' sum (Kleinberg and Tardos, *Algorithm Design*,
§11.4, pp. 618–623, "Let S be the set of all tight nodes", p. 621; Vazirani, *Approximation
Algorithms*, p. 128). The bound needs every weight non-negative; with a negative weight the
method still runs, and the bound can fail.

Set cover (greedy set cover's `Instance`) is priced the same way, an element for an edge and a set
for a vertex: each element gets a price, and a set is tight when the prices of its elements add up
to its cost (Vazirani, *Approximation Algorithms*, Algorithm 15.2 and Theorem 15.3, p. 128;
Kleinberg and Tardos, *Algorithm Design*, §11.4, the pricing method). `primal_dual_set_cover`
takes the elements in increasing order:

- an element already covered keeps price 0;
- otherwise its price rises by the least slack (cost minus the prices of its elements) among the
  sets holding it, and every set holding it that is now tight and not yet chosen is chosen, in
  index order, and covers its elements.

Example, the chapter's plaza: streets 0 to 5, set 0 the plaza zone over all six at €61, and sets
1 to 6 the streets' solo zones at €10, €12, €15, €20, €30 and €60. The run buys four solo zones,
then the plaza zone, for €118, and its prices add up to €61.

    from fractions import Fraction
    from algodesign.approx import Instance, primal_dual_set_cover

    zones = [set(range(6))] + [{s} for s in range(6)]
    fees = [Fraction(f) for f in (61, 10, 12, 15, 20, 30, 60)]
    pricing = primal_dual_set_cover(Instance(6, zones, fees))
    pricing.chosen  # [1, 2, 3, 4, 0]
    pricing.cost  # 118
    pricing.prices  # [10, 12, 15, 20, 4, 0]

Why the cover is within `f` times the optimum, `f` the largest frequency, the most sets any one
element lies in: no price makes a set's prices add up to more than its cost, so the prices are
dual feasible for the covering LP, and their sum is at most an optimal cover's cost. Every chosen
set is tight, so the cover costs the sum, over its sets, of their elements' prices, and each price
is counted at most `f` times, once per set holding its element. So the cover costs at most `f`
times the prices' sum. The bound needs every cost non-negative; with a negative cost the method
still runs, and the bound can fail. An element that lies in no set makes a cover impossible: a
`ValueError` names the lowest such element.

Every number is a `fractions.Fraction`, exact. Cost: for vertex cover, one pass over the edges,
each looking its endpoints up in the cover; for set cover, one pass over the elements, each not
yet covered finding the sets that hold it and computing each one's slack from its elements.

The Rust differs here: it keeps, for each vertex, whether it is in the cover, where the Python
looks through the cover list; for set cover it keeps each set's slack, lowering it when one of its
elements' prices rises, each element's sets, and which sets are chosen and which elements covered,
where the Python recomputes a slack from the set's elements each time and looks through the chosen
list; and its fraction is a pair of 128-bit integers, so a number that outgrows it ends the run
with an error, where the Python's `Fraction` always answers.

The Lean statements behind this module, in `lean/AlgoDesign/Approx/`: the answer is a vertex
cover, `primalDual_covers`; the prices are dual feasible, `primalDual_pricesFeasible`; the cover
weighs at most twice every vertex cover, `primalDual_le_twice`; for set cover, the answer is a
cover, `covers`; the prices are dual feasible, `pricesFeasible`; the cover costs at most f times
every cover, `le_f_opt`.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction

from .set_cover import Instance


@dataclass
class WeightedGraph:
    """Each vertex's weight, and the edges in the stated order (Lean `Instance`). A `ValueError`
    names an edge with a vertex outside `0..n`."""

    weights: list[Fraction]
    edges: list[tuple[int, int]]

    def __post_init__(self) -> None:
        for j, (u, v) in enumerate(self.edges):
            for x in (u, v):
                if not 0 <= x < len(self.weights):
                    raise ValueError(f"edge {j} names vertex {x}, outside the vertices")


@dataclass(frozen=True)
class VertexCover:
    """The answer: the cover in the order its vertices entered, each edge's price, and the cover's
    weight."""

    cover: list[int]
    prices: list[Fraction]
    weight: Fraction


def primal_dual_vertex_cover(graph: WeightedGraph) -> VertexCover:
    """Primal-dual vertex cover (Lean `primalDual`): the edges in order, each raised until an
    endpoint is tight, and every endpoint that became tight entering the cover."""
    paid = [Fraction(0)] * len(graph.weights)
    cover: list[int] = []
    prices: list[Fraction] = []
    for u, v in graph.edges:
        if u in cover or v in cover:
            prices.append(Fraction(0))
            continue
        raise_by = min(graph.weights[u] - paid[u], graph.weights[v] - paid[v])
        ends = [u] if u == v else [u, v]  # a loop counts once
        for x in ends:
            paid[x] += raise_by
        for x in ends:
            if paid[x] == graph.weights[x]:
                cover.append(x)
        prices.append(raise_by)
    weight = sum((graph.weights[x] for x in cover), Fraction(0))
    return VertexCover(cover, prices, weight)


@dataclass(frozen=True)
class SetCoverPricing:
    """The answer for set cover: the chosen sets in the order they were chosen, each element's
    price, and the cover's cost."""

    chosen: list[int]
    prices: list[Fraction]
    cost: Fraction


def slack(instance: Instance, prices: list[Fraction], i: int) -> Fraction:
    """Set `i`'s slack: its cost minus the prices of its elements."""
    return instance.costs[i] - sum((prices[u] for u in instance.sets[i]), Fraction(0))


def primal_dual_set_cover(instance: Instance) -> SetCoverPricing:
    """Primal-dual set cover (Lean `PrimalDualSetCover`): the elements in increasing order, each
    not yet covered raised by the least slack of the sets holding it, and every set that became
    tight chosen."""
    prices = [Fraction(0)] * instance.n
    chosen: list[int] = []
    covered: set[int] = set()
    for e in range(instance.n):
        if e in covered:
            continue
        containing = [i for i, s in enumerate(instance.sets) if e in s]
        if not containing:
            raise ValueError(f"element {e} lies in no set, so no cover exists")
        prices[e] += min(slack(instance, prices, i) for i in containing)
        for i in containing:
            if slack(instance, prices, i) == 0 and i not in chosen:
                chosen.append(i)
                covered |= instance.sets[i]
    return SetCoverPricing(chosen, prices, sum((instance.costs[i] for i in chosen), Fraction(0)))

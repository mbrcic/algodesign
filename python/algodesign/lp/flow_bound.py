# SPDX-License-Identifier: Apache-2.0
"""The min-cost flow lower bound from node potentials, on the Flow chapter's network.

Node potentials `π` put an integer on every vertex; they are the Flow chapter's node potentials.
Arrow `i` from `u` to `v`, with cost `c(u, v)`, has the reduced cost `c(u, v) + π(u) - π(v)`, the
Flow chapter's reduced cost along it. Along a flow the potentials cancel at every vertex but the
source `s` and the sink `t`, so a flow of value `d` costs `d · (π(t) - π(s))` plus each arrow's
reduced cost times its amount. An arrow with a negative reduced cost adds at least its capacity
times it, and any other arrow adds at least zero. So every flow of value `d` costs at least the
bound

    d · (π(t) - π(s)) + the sum, over the arrows with a negative reduced cost, of the capacity
    times the reduced cost,

and exactly the bound under complementary slackness: every arrow with a negative reduced cost is
full and every arrow with a positive reduced cost is empty. On a flow within capacity that is the
Flow chapter's reduced-cost check (`MinCostFlow.is_reduced_costs_non_negative`), so the cheapest
flow's potentials give a bound equal to its cost (Ahuja, Magnanti and Orlin, *Network Flows*,
Theorem 9.5, p. 312; reduced costs pp. 308 and 312, with the opposite sign convention; the bound in
reduced costs, (9.15), p. 313).

The costs and the potentials are any integers, negative ones included. A cost or amount list
without one entry per arrow, or a potential list without one per vertex, raises `ValueError`; a
number that is not an `int` (a `float` or a `bool` among them) raises `TypeError` naming it.
Cost: one pass over the arrows.

The Rust differs here: it sums in 128-bit integers and reports a bound that does not fit a 64-bit
integer as an error, where Python's integers grow as far as they need to.

The Lean statements behind this module, in `lean/AlgoDesign/LP/FlowBound.lean`: every flow of the
demand's value costs at least the bound, `lowerBound_le`; exactly the bound under complementary
slackness, `flowCost_eq_iff`; which is the reduced-cost check,
`complementarySlackness_iff_reducedCostsNonNegative`; so the cheapest flow's potentials meet it,
`minCostFlow_meets_lowerBound`.
"""

from __future__ import annotations

from dataclasses import dataclass

from ..flows.network import Network


@dataclass(frozen=True)
class FlowBound:
    """The bound node potentials give (Lean `lowerBound`), and whether a flow meets complementary
    slackness under them (Lean `ComplementarySlackness`)."""

    bound: int
    complementary_slackness: bool


def require_integer(name: str, value: int) -> None:
    """Raise `TypeError` naming `name` if `value` is not an `int`; a `bool` is not a number
    here."""
    if isinstance(value, bool) or not isinstance(value, int):
        raise TypeError(f"{name} is a {type(value).__name__}, not an int")


def reduced_cost(network: Network, cost: list[int], potentials: list[int], i: int) -> int:
    """Arrow `i`'s cost plus the potential at its tail minus the potential at its head (Lean
    `MinCostFlow.reducedCost` on `.along i`)."""
    u, v = network.arrows[i]
    return cost[i] + potentials[u] - potentials[v]


def flow_bound(network: Network, cost: list[int], potentials: list[int], amount: int,
               flow: list[int]) -> FlowBound:
    """The lower bound `potentials` give on the cost of a flow of value `amount`, arrow `i` costing
    `cost[i]` per unit, and whether `flow` meets complementary slackness under them.

    `flow` must be a flow of the network of value `amount`: no arrow's amount negative or above
    its capacity, as much into every vertex but the source and the sink as out of it, and `amount`
    out of the source (Lean `IsFlow` and `value`, which `flowCost_eq_iff` assumes). Only then does
    complementary slackness say that the flow costs exactly the bound; it is not checked here."""
    arrows = len(network.arrows)
    for what, given, per, needed in (("costs", cost, "arrow", arrows),
                                     ("potentials", potentials, "vertex", network.n),
                                     ("amounts", flow, "arrow", arrows)):
        if len(given) != needed:
            raise ValueError(f"{len(given)} {what}: one per {per} needed")
    require_integer("amount", amount)
    for name, values in (("cost", cost), ("potentials", potentials), ("flow", flow)):
        for k, value in enumerate(values):
            require_integer(f"{name}[{k}]", value)
    s, t = network.source, network.sink
    bound = amount * (potentials[t] - potentials[s])
    slack = True
    for i in range(arrows):
        r = reduced_cost(network, cost, potentials, i)
        if r < 0:
            bound += r * network.capacity[i]
            slack = slack and flow[i] == network.capacity[i]
        elif r > 0:
            slack = slack and flow[i] == 0
    return FlowBound(bound, slack)

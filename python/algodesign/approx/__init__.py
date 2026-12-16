# SPDX-License-Identifier: Apache-2.0
"""The Approximation chapter: `set_cover`, greedy set cover with dual fitting, whose cover costs at
most `H(d)` times an optimal one and whose prices certify that bound. `Instance` is a set cover
instance, `greedy_set_cover` the method, `greedy_set_cover_with_comparisons` the method with the
number of sets its steps compared, and `algodesign.approx.set_cover.State` its state, run one set
at a time. `multiplicative_weights` chooses among options round after round, within
`ln n / η + η T` of the best option in hindsight: `hedge` the method over a list of rounds,
`tuned_rate` the learning rate set from the numbers of options and rounds, and
`algodesign.approx.multiplicative_weights.State` its state, run one round at a time.
`primal_dual` covers the edges of a graph within twice the optimum: `WeightedGraph` its instance,
`primal_dual_vertex_cover` the method; and a set cover instance within `f` times the optimum, `f`
the most sets any element lies in: `primal_dual_set_cover`. `lp_rounding` covers by the LP
relaxation: `solve_cover_lp` solves it, `randomized_rounding` draws batches of `⌈ln 2n⌉` trials
until one covers (expected cost within `2⌈ln 2n⌉` times the LP value), and threshold rounding,
which keeps every set at least `1/f` (within `f` times the optimum), is reached through its
module, `lp_rounding.lp_rounding(instance)`, as the Search chapter's methods are. `tour` finds
tours of a metric: `DistanceTable` the table, `double_tree` within twice the optimum,
`christofides` within 3/2 of it, and `two_opt`, a local optimum; `matching` holds the
minimum-weight perfect matching that `christofides` adds. `knapsack_fptas` packs a knapsack
within `(1 − ε)` of the optimum: `Packing` the answer, the method reached through its module,
`knapsack_fptas.knapsack_fptas(...)`. `naive` holds the slow references the tests compare
against; import it as `algodesign.approx.naive`.
"""

from __future__ import annotations

from . import knapsack_fptas, lp_rounding
from .knapsack_fptas import Packing
from .lp_rounding import Rounding, randomized_rounding, solve_cover_lp
from .multiplicative_weights import hedge, tuned_rate
from .primal_dual import (
    SetCoverPricing,
    VertexCover,
    WeightedGraph,
    primal_dual_set_cover,
    primal_dual_vertex_cover,
)
from .set_cover import Cover, Instance, greedy_set_cover, greedy_set_cover_with_comparisons
from .tour import DistanceTable, christofides, double_tree, two_opt

__all__ = ["Cover", "DistanceTable", "Instance", "Packing", "Rounding", "SetCoverPricing",
           "VertexCover", "WeightedGraph", "christofides", "double_tree", "greedy_set_cover",
           "greedy_set_cover_with_comparisons", "hedge", "knapsack_fptas", "lp_rounding",
           "primal_dual_set_cover", "primal_dual_vertex_cover", "randomized_rounding",
           "solve_cover_lp", "tuned_rate", "two_opt"]

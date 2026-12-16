# SPDX-License-Identifier: Apache-2.0
"""The Linear programming chapter: `duality`, a linear program in standard form (`Problem`), a
solution with one dual price per constraint (`Certificate`), and `check`, which passes exactly when
the prices prove the solution optimal, in one pass over the constraint matrix; `check_with_reads`
also counts the entries read, and `rationalize` makes a solver's floating-point answer exact before
the check; `check_ray` and `check_farkas` check the certificates of the other two answers, a ray
along which the objective value grows without limit and weights that prove no solution feasible.
`simplex` is the simplex method on the tableau with Bland's rule, its state
`algodesign.lp.simplex.State` run one pivot at a time; its answers (`Optimal`, `Unbounded`,
`InfeasibleOrigin`) and `simplex_with_pivots`, which also counts the pivots, are here too, and the
method itself is reached through its module, `simplex.simplex(problem)`, as the Search chapter's
are. `general` is the generalized simplex method, for right-hand sides of any sign: the
tableau's signs pick primal, dual or criss-cross pivots, and every answer, optimal,
unbounded or `Infeasible`, comes with its certificate (`general.solve(problem)`). `flow_bound`
gives the lower bound node potentials put on the cost of a flow of a given value on the Flow
chapter's network, and whether a flow meets complementary slackness, which holds exactly when it
costs the bound (`FlowBound`); it is reached through its module, `flow_bound.flow_bound(...)`,
as `simplex` is. `naive` holds the slow references the tests compare against, among them every
vertex of a small problem; import it as `algodesign.lp.naive`.
"""

from __future__ import annotations

from . import flow_bound, general, simplex
from .duality import (
    Certificate,
    Failure,
    Problem,
    Sums,
    Verdict,
    check,
    check_farkas,
    check_ray,
    check_with_reads,
    one_pass,
    rationalize,
)
from .flow_bound import FlowBound
from .general import Infeasible
from .simplex import InfeasibleOrigin, Optimal, Unbounded, simplex_with_pivots

__all__ = [
    "Certificate", "Failure", "FlowBound", "Infeasible", "InfeasibleOrigin", "Optimal", "Problem",
    "Sums", "Unbounded", "Verdict", "check", "check_farkas", "check_ray", "check_with_reads",
    "flow_bound", "general", "one_pass", "rationalize", "simplex", "simplex_with_pivots",
]

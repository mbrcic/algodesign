# SPDX-License-Identifier: Apache-2.0
"""What the topic packages export, pinned.

Each package's `__all__` is held to a literal list, and every name in it imports from the package.
Every module imports as a module: a function exported under its own module's name (`binary_search`,
`suffix_array`, `lcp`) would replace the module on the package, so `import
algodesign.strings.suffix_array as S` would give the function.
"""

from __future__ import annotations

import importlib
import pkgutil
import types

import pytest

import algodesign.contracts as contracts
import algodesign.flows as flows
import algodesign.geometry as geometry
import algodesign.graphs as graphs
import algodesign.lp as lp
import algodesign.paths as paths
import algodesign.searching as searching
import algodesign.strings as strings

EXPORTS = {
    contracts: {"ball_weighing"},
    flows: {
        "Assignment", "AssignmentStep", "Augmentation", "BlockedGroup", "CapacityScaling", "Dinic",
        "DinicScaling", "EdmondsKarp", "Matching", "MaxFlow", "MinCostFlow", "MinCostRound",
        "Network", "PathRule", "Residual", "assignment", "assignment_with_steps", "max_flow",
        "max_flow_with_rounds", "max_matching", "max_matching_with_rounds", "min_cost_flow",
        "min_cost_flow_with_rounds", "push_relabel",
    },
    geometry: {
        "GaussianProjection", "HNSW", "KDTree", "LSHIndex", "PStable", "RaBitQ", "RangeTree1D",
        "RangeTree2D", "SignCodes", "SimHash", "hull", "orientation", "point", "scan",
    },
    graphs: {
        "BlockCutForest", "Blocks", "Components", "Cycle", "Digraph", "Graph", "Stuck",
        "UndoUnionFind", "UnionFind", "Unsat", "blocks", "check_components", "condensation", "dfs_order", "kosaraju_sharir", "spread",
        "strong_components", "topological_order", "two_sat",
    },
    lp: {
        "Certificate", "Failure", "FlowBound", "Infeasible", "InfeasibleOrigin", "Optimal", "Problem",
        "Sums", "Unbounded", "Verdict", "check", "check_farkas", "check_ray", "check_with_reads",
        "flow_bound", "general", "one_pass", "rationalize", "simplex", "simplex_with_pivots",
    },
    paths: {
        "Distances", "LinkNetwork", "NegativeCycle", "Network", "Packing", "a_star",
        "a_star_with_settled", "bellman_ford", "bellman_ford_with_rounds", "bfs", "dag_paths",
        "dijkstra", "dijkstra_to", "dijkstra_with_settled", "knapsack", "kruskal",
        "kruskal_with_tried", "prim",
    },
    searching: {
        "BST", "BTree", "LLRB", "LSM", "RBTree", "Treap", "binary_search", "sequential_search",
        "workbench",
    },
    strings: {
        "BOOK_BASE", "BOOK_MOD", "SAMPLE", "SENTINEL", "SEPARATOR",
        "BitIndex", "ByteIndex", "Corpus", "FMIndex", "Patricia", "PlainFMIndex", "Quote",
        "Records", "Trie", "backward_search", "bwt", "rabin_karp", "lcp", "parse", "show", "suffix_array",
    },
}


@pytest.mark.parametrize("package", list(EXPORTS), ids=lambda p: p.__name__)
def test_every_exported_name_is_the_one_listed_and_imports_from_the_package(
    package: types.ModuleType,
) -> None:
    assert set(package.__all__) == EXPORTS[package]
    namespace: dict[str, object] = {}
    exec(f"from {package.__name__} import *", namespace)
    assert EXPORTS[package] <= set(namespace)
    for name in package.__all__:
        assert getattr(package, name) is namespace[name]


@pytest.mark.parametrize("package", list(EXPORTS), ids=lambda p: p.__name__)
def test_every_module_imports_as_a_module(package: types.ModuleType) -> None:
    """`import package.module as M` resolves `M` as an attribute of the package, so a function
    bound to that name on the package would be what `M` is. Every module must come back as
    itself, both through `importlib` and through the `import ... as` statement."""
    names = [info.name for info in pkgutil.iter_modules(package.__path__)]
    one_each = {"ball_weighing", "binary_search", "scan", "suffix_array", "union_find", "dijkstra",
                "max_flow", "simplex"}
    assert one_each & set(names)
    for name in names:
        module = importlib.import_module(f"{package.__name__}.{name}")
        namespace: dict[str, object] = {}
        exec(f"import {package.__name__}.{name} as imported", namespace)
        assert namespace["imported"] is module, name
        assert isinstance(module, types.ModuleType)

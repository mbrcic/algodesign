# SPDX-License-Identifier: Apache-2.0
"""The example in each approx module docstring runs as printed: its import lines, its calls, and
every result a comment states. A line `expr  # value` states that `expr` equals `value` (a float
within a relative 1e-12); the other lines run in order. The docstrings are read from the source by
`ast`."""

from __future__ import annotations

import ast
import math
import pathlib
from typing import Any

import pytest

PACKAGE = next(
    parent / "algodesign"
    for parent in pathlib.Path(__file__).resolve().parents
    if (parent / "algodesign").is_dir() and "mutants" not in parent.parts
)

MODULES = ["set_cover", "lp_rounding", "primal_dual", "knapsack_fptas", "multiplicative_weights"]


def example(module: str) -> list[str]:
    """The example's lines: the first block indented by four spaces after the paragraph that
    starts with "Example", without the indent and without its blank lines."""
    source = (PACKAGE / "approx" / f"{module}.py").read_text(encoding="utf-8")
    doc = ast.get_docstring(ast.parse(source))
    assert doc is not None, module
    lines = doc.splitlines()
    start = next(i for i, line in enumerate(lines) if line.startswith("Example"))
    block: list[str] = []
    for line in lines[start:]:
        if line.startswith("    "):
            block.append(line[4:])
        elif block and line.strip():
            break
    return block


@pytest.mark.parametrize("module", MODULES)
def test_the_module_example_runs_as_printed(module: str) -> None:
    namespace: dict[str, Any] = {}
    pending: list[str] = []
    stated = 0
    for line in example(module):
        expr, _, value = line.partition("  # ")
        if not value:
            pending.append(line)
            continue
        exec("\n".join(pending), namespace)
        pending = []
        got, want = eval(expr, namespace), eval(value, namespace)
        if isinstance(want, float):
            assert math.isclose(got, want, rel_tol=1e-12), (module, line, got)
        else:
            assert got == want, (module, line, got)
        stated += 1
    assert not pending, (module, "lines after the last stated result")
    assert stated >= 1, module
    assert any(line.startswith("from algodesign.approx") for line in example(module)), module

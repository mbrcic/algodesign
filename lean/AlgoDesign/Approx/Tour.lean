/-
Copyright (c) 2026 Mario Brcic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Brcic
-/

module

public import AlgoDesign.Approx.Tour.Basic
public import AlgoDesign.Approx.Tour.Shortcut
public import AlgoDesign.Approx.Tour.Euler
public import AlgoDesign.Approx.Tour.TreeBound
public import AlgoDesign.Approx.Tour.DoubleTree
public import AlgoDesign.Approx.Tour.Christofides
public import AlgoDesign.Approx.Tour.TwoOpt

/-! Tours of a metric. The table, tours and the tree in `Tour/Basic.lean`; the shortcut in
`Tour/Shortcut.lean`; Hierholzer's walk in `Tour/Euler.lean`; the tree bound in
`Tour/TreeBound.lean`; the double tree and its ratio in `Tour/DoubleTree.lean`; Christofides'
method and its argued bound in `Tour/Christofides.lean`; 2-opt in `Tour/TwoOpt.lean`. -/

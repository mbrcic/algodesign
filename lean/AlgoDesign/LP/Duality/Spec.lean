/-
Copyright (c) 2026 Mario Brcic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Brcic
-/

module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.Order.Field.Rat

/-!
# The duality certificate: the specification

Sources: the chapter on linear programming, "Can you prove 33 is the maximum?"; Vanderbei,
*Linear Programming*, 5th ed. (2020), p. 69 (the check, almost word for word) and Theorem 5.1,
p. 62 (weak duality); Matoušek and Gärtner, *Understanding and Using Linear Programming* (2006),
§6.1, p. 82 (the dual program) and §6.4 (the Farkas lemma and strong duality).

> **Goal:** Certify that a feasible solution of a linear program is optimal, verifiable by anyone.
>
> **Promise:** Given a solution and a dual price per constraint, the certificate check passes
> exactly when the solution is feasible, the prices are dual feasible, and the two objective values
> are equal. Then no feasible solution does better. Whenever an optimal solution exists, such
> prices exist.
>
> **Idea:** Primal-dual: weighting the constraints by the dual prices and adding them bounds every
> feasible solution's objective value from above; a solution that reaches the bound is optimal.
>
> **Invariants:**
>
> 1. The solution satisfies every constraint, and no variable is negative.
> 2. No dual price is negative.
> 3. The dual constraints hold: for each variable, its constraint coefficients weighted by the
>    prices add up to at least its objective coefficient.
>
> **Cost:** One pass over the constraint matrix.
>
> **Assumes:** Standard form (maximize, constraints ≤, variables non-negative; every LP converts
> to it); in another form the dual sign rules change and a pass proves nothing (a wrong answer).
> Numbers are exact: rounded solver output must be made exact before the check, because small
> tolerances can hide a large error.

A problem (`Problem`) is a linear program in standard form: maximize `cᵀx` subject to
`A x ≤ b` and `x ≥ 0`, with `A` given row by row. A certificate (`Certificate`) is a problem with
a solution `x`, one value per variable, and dual prices `y`, one per constraint. The check
(`Ops.check`) reads the certificate and gives a verdict: pass or fail, and how many entries of
the constraint matrix it read.

The box, field by field. `Contract`, last in this file, is the part Lean checks.

- Goal [required] → the verdict, `Ops.check`, a field of `Ops`.
- Promise [proved] → three parts: `Ops.PassesExactly`, `Ops.NoneBetter`, `Ops.PricesExist`. The
  second is weak duality: the prices weighted into the constraints bound every feasible objective
  value. The third is strong duality, from the Farkas lemma.
- Idea [proved] → that weighting the constraints by the prices bounds every feasible objective
  value is the proof of `Ops.NoneBetter`.
- Invariants [proved] → `Valid`:
  1 [proved] `SolutionFeasible`.
  2 [proved] `PricesNonNegative`.
  3 [proved] `DualConstraintsHold`.
  Not in the box: `WellFormed`, one value per variable and one price per constraint, every row
  as long as the objective; and `Ops.certifies`, a passing verdict certifies the invariants.
- Cost [proved] → `Ops.OnePass`: the check reads each entry of the constraint matrix once.
- Assumes [proved] → standard form and exact numbers are the definition of `Problem` (rows of
  rationals, constraints `≤`, variables `≥ 0`); that every linear program converts to it is
  argued in the text.
-/

@[expose] public section

namespace AlgoDesign.LP.Duality

/-- **A linear program in standard form**: maximize `cᵀx` subject to `A x ≤ b` and `x ≥ 0`. -/
structure Problem where
  /-- The constraint matrix, one row per constraint. -/
  A : List (List ℚ)
  /-- The right-hand sides, one per constraint. -/
  b : List ℚ
  /-- The objective coefficients, one per variable. -/
  c : List ℚ
deriving DecidableEq, Repr

namespace Problem

variable (P : Problem)

/-- The number of constraints. -/
def m : ℕ := P.A.length

/-- The number of variables. -/
def n : ℕ := P.c.length

/-- Entry `(i, j)` of the constraint matrix. -/
def entry (i j : ℕ) : ℚ := (P.A.getD i []).getD j 0

/-- The left-hand side of constraint `i` at the values `x`. -/
def lhs (x : List ℚ) (i : ℕ) : ℚ := ((List.range P.n).map fun j => P.entry i j * x.getD j 0).sum

/-- Variable `j`'s constraint coefficients weighted by the prices `y`. -/
def weighted (y : List ℚ) (j : ℕ) : ℚ :=
  ((List.range P.m).map fun i => P.entry i j * y.getD i 0).sum

/-- The objective value at the values `x`. -/
def value (x : List ℚ) : ℚ := ((List.range P.n).map fun j => P.c.getD j 0 * x.getD j 0).sum

/-- The dual objective value of the prices `y`: the right-hand sides weighted by the prices. -/
def dualValue (y : List ℚ) : ℚ := ((List.range P.m).map fun i => P.b.getD i 0 * y.getD i 0).sum

/-- **A feasible solution**: one value per variable, every constraint satisfied, no value negative.
-/
def Feasible (x : List ℚ) : Prop :=
  x.length = P.n ∧ (∀ i < P.m, P.lhs x i ≤ P.b.getD i 0) ∧ ∀ j < P.n, 0 ≤ x.getD j 0

/-- **An optimal solution**: feasible, and no feasible solution has a higher objective value. -/
def Optimal (x : List ℚ) : Prop :=
  P.Feasible x ∧ ∀ x', P.Feasible x' → P.value x' ≤ P.value x

end Problem

/-- **A certificate**: a problem, a solution, and a dual price per constraint. -/
structure Certificate where
  /-- The problem. -/
  prob : Problem
  /-- The solution, one value per variable. -/
  x : List ℚ
  /-- The dual prices, one per constraint. -/
  y : List ℚ
deriving DecidableEq, Repr

/-- Box invariant 1: the solution satisfies every constraint, and no variable is negative. -/
def SolutionFeasible (t : Certificate) : Prop :=
  (∀ i < t.prob.m, t.prob.lhs t.x i ≤ t.prob.b.getD i 0) ∧ ∀ j < t.prob.n, 0 ≤ t.x.getD j 0

/-- Box invariant 2: no dual price is negative. -/
def PricesNonNegative (t : Certificate) : Prop :=
  ∀ i < t.prob.m, 0 ≤ t.y.getD i 0

/-- Box invariant 3: the dual constraints hold: for each variable, its constraint coefficients
weighted by the prices add up to at least its objective coefficient. -/
def DualConstraintsHold (t : Certificate) : Prop :=
  ∀ j < t.prob.n, t.prob.c.getD j 0 ≤ t.prob.weighted t.y j

/-- Not in the box: one value per variable, one price per constraint, one right-hand side per
constraint, and every row as long as the objective. -/
def WellFormed (t : Certificate) : Prop :=
  t.x.length = t.prob.n ∧ t.y.length = t.prob.m ∧ t.prob.b.length = t.prob.m ∧
    ∀ row ∈ t.prob.A, row.length = t.prob.n

/-- **The verdict of a check**: pass or fail, and how many entries of the constraint matrix it read.
-/
structure Verdict where
  /-- Whether the certificate check passes. -/
  pass : Bool
  /-- How many entries of the constraint matrix the check read. -/
  reads : ℕ
deriving DecidableEq, Repr

/-! ## The contract, the part Lean checks

`Ops` names the procedure the box speaks of; `Contract` is what it owes, one field per box field and
one conjunct per box line. -/

/-- The procedure the box speaks of: the check, and the design's invariants on a certificate. -/
structure Ops where
  /-- The check: read a certificate and give the verdict. -/
  check : Certificate → Verdict
  /-- The design's invariants, on a certificate. -/
  Valid : Certificate → Prop
  /-- A passing verdict certifies the invariants, on every well-formed certificate. -/
  certifies : ∀ t, WellFormed t → (check t).pass = true → Valid t

/-- **The certificate check passes exactly when the solution is feasible, the prices are dual
feasible, and the two objective values are equal**, on every well-formed certificate. -/
def Ops.PassesExactly (o : Ops) : Prop :=
  ∀ t, WellFormed t →
    ((o.check t).pass = true ↔
      SolutionFeasible t ∧ PricesNonNegative t ∧ DualConstraintsHold t ∧
        t.prob.value t.x = t.prob.dualValue t.y)

/-- **Then no feasible solution does better**: when the certificate check passes, the solution is
optimal. -/
def Ops.NoneBetter (o : Ops) : Prop :=
  ∀ t, WellFormed t → (o.check t).pass = true → t.prob.Optimal t.x

/-- **Whenever an optimal solution exists, such prices exist**: for every optimal solution of a
well-formed problem, some dual prices make the certificate check pass. -/
def Ops.PricesExist (o : Ops) : Prop :=
  ∀ P : Problem, P.b.length = P.m → (∀ row ∈ P.A, row.length = P.n) →
    ∀ x, P.Optimal x → ∃ y, y.length = P.m ∧ (o.check ⟨P, x, y⟩).pass = true

/-- **One pass over the constraint matrix**: on every well-formed certificate the check reads each
entry once. -/
def Ops.OnePass (o : Ops) : Prop :=
  ∀ t, WellFormed t → (o.check t).reads = t.prob.m * t.prob.n

/-- **A certificate the check can pass**: the box's three invariants. -/
def Valid (t : Certificate) : Prop :=
  SolutionFeasible t ∧ PricesNonNegative t ∧ DualConstraintsHold t

/-- **The duality certificate's contract**, the part of the design Lean checks, one field per box
field and one conjunct per box line. -/
structure Contract (o : Ops) : Prop where
  -- Goal: Certify that a feasible solution of a linear program is optimal, verifiable by anyone.
  /-- Promise: passes exactly when valid with equal values; then optimal; prices exist. -/
  promise :
    o.PassesExactly ∧          -- passes exactly when feasible, dual feasible, equal values
    o.NoneBetter ∧             -- then no feasible solution does better
    o.PricesExist              -- whenever an optimal solution exists, such prices exist
  -- Idea: Primal-dual: weighting the constraints by the dual prices and adding them bounds every
  -- feasible solution's objective value from above; a solution that reaches the bound is optimal.
  /-- Invariants: the box's three, in box order. -/
  invariants : ∀ t, o.Valid t ↔
    SolutionFeasible t ∧      -- 1. the solution satisfies every constraint, no variable negative
    PricesNonNegative t ∧     -- 2. no dual price is negative
    DualConstraintsHold t     -- 3. the dual constraints hold
  /-- Cost: one pass over the constraint matrix. -/
  cost : o.OnePass            -- each entry read once
  -- Assumes: Standard form (maximize, constraints ≤, variables non-negative; every LP converts to
  -- it); in another form the dual sign rules change and a pass proves nothing (a wrong answer).
  -- Numbers are exact: rounded solver output must be made exact before the check, because small
  -- tolerances can hide a large error.

end AlgoDesign.LP.Duality

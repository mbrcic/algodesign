/-
Copyright (c) 2026 Mario Brcic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Brcic
-/

module

public import AlgoDesign.LP.Duality.Spec

/-!
# The simplex method: the specification

Sources: the chapter on linear programming, the simplex section; Matoušek and Gärtner,
*Understanding and Using Linear Programming* (2006), §5.6–5.8 (the tableau, pivot rules,
Theorem 5.8.1 on Bland's rule, pp. 73–76); Vanderbei, *Linear Programming*, 5th ed. (2020),
Theorem 3.3, p. 34 (Bland's rule) and (5.4) (the dual prices in the final tableau).

> **Goal:** Find an optimal solution with dual prices that certify it (The design 8.1).
>
> **Promise:** Either an optimal solution with dual prices that pass the certificate check, or an
> unbounded ray along which the objective value grows without limit, so no optimal solution
> exists. With Bland's rule the method terminates.
>
> **Idea:** Local search over vertices: start at the origin and pivot to an adjacent basis at least
> as good (a degenerate pivot stays at the same vertex), until no reduced cost is positive. The
> final tableau gives the dual prices.
>
> **Invariants:**
>
> 1. The current solution is a basic feasible solution, a vertex of the feasible region.
> 2. Each tableau is equivalent to the original problem, so its solution and prices are exact.
> 3. The objective value never decreases from one pivot to the next.
>
> **Cost:** One tableau update per pivot. Usually few pivots, but constructed problems need
> exponentially many.
>
> **Assumes:** Standard form (The design 8.1) with every right-hand side non-negative, so the
> origin is feasible. Otherwise the method reports an infeasible origin, though feasible solutions
> may exist.

A problem is the duality certificate's `Duality.Problem`: maximize `cᵀx` subject to `A x ≤ b`,
`x ≥ 0`. With `n` decision variables and `m` constraints, the method adds one slack variable per
constraint, numbered after the decision variables, so the variables are `0, …, n + m - 1`. A state
(`State`) is the tableau: `m + 1` rows of `n + m + 1` numbers, the objective row first
(`z - cᵀx = 0` at the start), then one row per constraint, the right-hand side last; the basis
names the basic variable of each constraint row. The method (`Ops`) starts from a problem and
pivots one step at a time; `Ops.solve` runs it with a bound on the number of steps.

The box, field by field. `Contract`, last in this file, is the part Lean checks.

- Goal [required] → the answer, `Ops.solve`: an optimal solution with its dual prices, an unbounded
  ray, or the rows that make the origin infeasible.
- Promise [proved] → three parts: `Ops.CertifiedOptimum` [proved], the solution and the prices read
  off the final tableau pass the duality certificate's check; `Ops.RayUnbounded` [proved], the
  ray stays feasible and the objective value grows along it, so no optimal solution exists;
  `Ops.Terminates` [proved], under Bland's rule the method stops on every problem it starts.
- Idea [proved] → the dual prices are read off the final tableau (`State.prices`); that a tableau
  with no negative entry in its objective row certifies itself is the proof of
  `Ops.CertifiedOptimum`.
- Invariants [proved] → `Valid`, on each state of the run:
  1 [proved] `BasicFeasible`.
  2 [proved] `EquivalentToProblem`.
  3 [proved] `ValueNeverDecreases`.
  Not in the box: `WellFormed`, the tableau's shape; and `Ops.startValid`, `Ops.stepKeeps`, the
  start is valid and every pivot keeps it valid and records the value it started from.
- Cost [measured] → `Ops.OneUpdatePerPivot` [proved]: a pivot rewrites the tableau once. How many
  pivots: measured (random problems, and Klee–Minty's cube for the exponential case).
- Assumes [proved] → `Ops.ReportsInfeasibleOrigin`: the start refuses exactly the problems with a
  negative right-hand side, and names those rows. Standard form is the definition of
  `Duality.Problem`.
-/

@[expose] public section

namespace AlgoDesign.LP.Simplex

open AlgoDesign.LP.Duality (Problem)

namespace Problem

variable (P : Duality.Problem)

/-- The rows whose right-hand side is negative: at the origin each of them is violated. -/
def negativeRows : List ℕ := (List.range P.m).filter fun i => decide (P.b.getD i 0 < 0)

/-- Every right-hand side is non-negative, so the origin is feasible. -/
def OriginFeasible : Prop := ∀ i < P.m, 0 ≤ P.b.getD i 0

/-- One right-hand side per constraint, and every row as long as the objective. -/
def Shaped : Prop := P.b.length = P.m ∧ ∀ row ∈ P.A, row.length = P.n

/-- Entry `(r, k)` of the starting tableau: the objective row `z - cᵀx = 0` first, then constraint
`i` as row `i + 1`, its slack's column `n + i` holding 1, the right-hand side in column `n + m`. -/
def start (r k : ℕ) : ℚ :=
  if r = 0 then (if k < P.n then -P.c.getD k 0 else 0)
  else if k < P.n then P.entry (r - 1) k
  else if k = P.n + (r - 1) then 1
  else if k = P.n + P.m then P.b.getD (r - 1) 0
  else 0

/-- The point `x + t · d`, one value per decision variable. -/
def along (x d : List ℚ) (t : ℚ) : List ℚ := List.zipWith (fun a e => a + t * e) x d

end Problem

/-- **A state of the method**: the problem, the tableau, its basis, and the objective value
before the last pivot. -/
structure State where
  /-- The problem being solved. -/
  prob : Duality.Problem
  /-- The basic variable of each constraint row, constraint row `i` being tableau row `i + 1`. -/
  basis : List ℕ
  /-- The tableau: `m + 1` rows of `n + m + 1` numbers, the objective row first. -/
  tableau : List (List ℚ)
  /-- The objective value before the last pivot (at the start, the start's own value). -/
  prev : ℚ
deriving DecidableEq, Repr

namespace State

variable (s : State)

/-- The number of variables, decision and slack. -/
def width : ℕ := s.prob.n + s.prob.m

/-- Entry `(r, k)` of the tableau. -/
def entry (r k : ℕ) : ℚ := (s.tableau.getD r []).getD k 0

/-- The right-hand side of tableau row `r`. -/
def rhs (r : ℕ) : ℚ := s.entry r s.width

/-- The objective value at the current solution: the objective row's right-hand side. -/
def value : ℚ := s.rhs 0

/-- **The current solution**: each basic decision variable takes its row's right-hand side, every
other decision variable is zero. -/
def point : List ℚ :=
  (List.range s.prob.n).map fun j => if j ∈ s.basis then s.rhs (s.basis.idxOf j + 1) else 0

/-- **The dual prices**: the objective row's entries under the slack columns. -/
def prices : List ℚ := (List.range s.prob.m).map fun i => s.entry 0 (s.prob.n + i)

/-- **The unbounded ray** when variable `e` would enter and no row limits it: `e` grows by one,
each basic decision variable changes by minus its row's entry in column `e`. -/
def ray (e : ℕ) : List ℚ :=
  (List.range s.prob.n).map fun j =>
    if j = e then 1 else if j ∈ s.basis then -s.entry (s.basis.idxOf j + 1) e else 0

end State

/-- Box invariant 1: the current solution is a basic feasible solution, a vertex of the feasible
region: the basis names different variables, each basic column is the unit column of its row
(zero in the objective row), and no right-hand side of a constraint row is negative. -/
def BasicFeasible (s : State) : Prop :=
  s.basis.Nodup ∧ (∀ v ∈ s.basis, v < s.width) ∧
    (∀ i < s.prob.m, ∀ r ≤ s.prob.m,
      s.entry r (s.basis.getD i 0) = if r = i + 1 then 1 else 0) ∧
    ∀ i < s.prob.m, 0 ≤ s.rhs (i + 1)

/-- Box invariant 2: each tableau is equivalent to the original problem, so its solution and prices
are exact: every row is the starting tableau's constraint rows weighted by the row's entries under
the slack columns, the objective row adding the starting objective row once. -/
def EquivalentToProblem (s : State) : Prop :=
  ∀ r ≤ s.prob.m, ∀ k ≤ s.width,
    s.entry r k = (if r = 0 then Problem.start s.prob 0 k else 0) +
      ((List.range s.prob.m).map fun i =>
        s.entry r (s.prob.n + i) * Problem.start s.prob (i + 1) k).sum

/-- Box invariant 3: the objective value never decreases from one pivot to the next. -/
def ValueNeverDecreases (s : State) : Prop := s.prev ≤ s.value

/-- Not in the box: the problem is shaped, the basis has one variable per constraint, and the
tableau has `m + 1` rows of `n + m + 1` numbers. -/
def WellFormed (s : State) : Prop :=
  Problem.Shaped s.prob ∧ s.basis.length = s.prob.m ∧ s.tableau.length = s.prob.m + 1 ∧
    ∀ row ∈ s.tableau, row.length = s.width + 1

/-- **What one step of the method finds**: the tableau is optimal, a variable `e` would enter and
no row limits it, or the pivot's next state and how many tableau entries it wrote. -/
inductive Step where
  /-- No entry of the objective row is negative. -/
  | optimal
  /-- Variable `e` would enter, and no row limits it. -/
  | unbounded (e : ℕ)
  /-- The next state, and how many tableau entries the pivot wrote. -/
  | pivot (next : State) (writes : ℕ)
deriving Repr

/-- **The method's answer.** -/
inductive Outcome where
  /-- An optimal solution and its dual prices. -/
  | optimal (x y : List ℚ)
  /-- A feasible solution and a ray along which the objective value grows without limit. -/
  | unbounded (x d : List ℚ)
  /-- The origin is infeasible: these rows have a negative right-hand side. -/
  | infeasibleOrigin (rows : List ℕ)
deriving DecidableEq, Repr

/-! ## The contract, the part Lean checks

`Ops` names the procedures the box speaks of; `Contract` is what they owe, one field per box field
and one conjunct per box line. -/

/-- The procedures the box speaks of: the start, one step, and the design's invariants on a state.
-/
structure Ops where
  /-- The start: the first state at the origin, or the rows that make the origin infeasible. -/
  start : Duality.Problem → Except (List ℕ) State
  /-- One step: optimal, unbounded, or the pivot to the next state. -/
  step : State → Step
  /-- The design's invariants, on a state. -/
  Valid : State → Prop
  /-- The start is valid and well formed, on every shaped problem. -/
  startValid : ∀ P s, Problem.Shaped P → start P = .ok s → Valid s ∧ WellFormed s
  /-- Every pivot keeps the state valid and well formed, and records the value it started from. -/
  stepKeeps : ∀ s s' w, Valid s → WellFormed s → step s = .pivot s' w →
    Valid s' ∧ WellFormed s' ∧ s'.prev = s.value

/-- Run the steps from state `s`, at most `fuel` of them; `none` when the bound runs out. -/
def Ops.run (o : Ops) : ℕ → State → Option Outcome
  | 0, _ => none
  | fuel + 1, s =>
    match o.step s with
    | .optimal => some (.optimal s.point s.prices)
    | .unbounded e => some (.unbounded s.point (s.ray e))
    | .pivot s' _ => o.run fuel s'

/-- **The method on a problem**, with at most `fuel` steps. -/
def Ops.solve (o : Ops) (fuel : ℕ) (P : Duality.Problem) : Option Outcome :=
  match o.start P with
  | .error rows => some (.infeasibleOrigin rows)
  | .ok s => o.run fuel s

/-- **An optimal solution with dual prices that pass the certificate check**: whenever the method
returns an optimal solution and prices, they form a well-formed certificate that the duality check
passes: both feasible, and the two objective values equal. -/
def Ops.CertifiedOptimum (o : Ops) : Prop :=
  ∀ P fuel x y, Problem.Shaped P → o.solve fuel P = some (.optimal x y) →
    Duality.WellFormed ⟨P, x, y⟩ ∧ Duality.Valid ⟨P, x, y⟩ ∧ P.value x = P.dualValue y

/-- **Or an unbounded ray along which the objective value grows without limit, so no optimal
solution exists**: whenever the method returns a point and a ray, the point is feasible, every
point along the ray is feasible, the objective value grows by a positive amount per unit, and no
solution is optimal. -/
def Ops.RayUnbounded (o : Ops) : Prop :=
  ∀ P fuel x d, Problem.Shaped P → o.solve fuel P = some (.unbounded x d) →
    P.Feasible x ∧ d.length = P.n ∧ 0 < P.value d ∧
      (∀ t : ℚ, 0 ≤ t → P.Feasible (Problem.along x d t) ∧
        P.value (Problem.along x d t) = P.value x + t * P.value d) ∧
      ∀ x', ¬ P.Optimal x'

/-- **With Bland's rule the method terminates**: on every shaped problem whose origin is feasible,
some number of steps gives an answer. -/
def Ops.Terminates (o : Ops) : Prop :=
  ∀ P, Problem.Shaped P → Problem.OriginFeasible P → ∃ fuel, (o.solve fuel P).isSome

/-- **One tableau update per pivot**: on every valid, well-formed state a pivot writes each entry
of the tableau once. -/
def Ops.OneUpdatePerPivot (o : Ops) : Prop :=
  ∀ s s' w, o.Valid s → WellFormed s → o.step s = .pivot s' w →
    w = (s.prob.m + 1) * (s.width + 1)

/-- **Otherwise the method reports an infeasible origin**: on every shaped problem the start
refuses exactly when some right-hand side is negative, and names those rows. -/
def Ops.ReportsInfeasibleOrigin (o : Ops) : Prop :=
  ∀ P, Problem.Shaped P →
    match o.start P with
    | .error rows => rows = Problem.negativeRows P ∧ rows ≠ []
    | .ok _ => Problem.negativeRows P = []

/-- **A state the method can stand on**: the box's three invariants. -/
def Valid (s : State) : Prop :=
  BasicFeasible s ∧ EquivalentToProblem s ∧ ValueNeverDecreases s

/-- **The simplex method's contract**, the part of the design Lean checks, one field per box field
and one conjunct per box line. -/
structure Contract (o : Ops) : Prop where
  -- Goal: Find an optimal solution with dual prices that certify it (The design 8.1).
  /-- Promise: optimal with passing prices, or an unbounded ray; Bland's rule terminates. -/
  promise :
    o.CertifiedOptimum ∧       -- optimal, with prices that pass the certificate check
    o.RayUnbounded ∧           -- or a ray along which the objective value grows without limit
    o.Terminates               -- with Bland's rule the method terminates
  -- Idea: Local search over vertices: start at the origin and pivot to an adjacent basis at least
  -- as good (a degenerate pivot stays at the same vertex), until no reduced cost is positive. The
  -- final tableau gives the dual prices.
  /-- Invariants: the box's three, in box order. -/
  invariants : ∀ s, o.Valid s ↔
    BasicFeasible s ∧          -- 1. a basic feasible solution, a vertex of the feasible region
    EquivalentToProblem s ∧    -- 2. each tableau is equivalent to the original problem
    ValueNeverDecreases s      -- 3. the objective value never decreases
  /-- Cost: one tableau update per pivot. -/
  cost : o.OneUpdatePerPivot   -- each tableau entry written once per pivot
  -- Cost: usually few pivots, but constructed problems need exponentially many (measured).
  /-- Assumes: a negative right-hand side is reported as an infeasible origin. -/
  assumes : o.ReportsInfeasibleOrigin
  -- Assumes: Standard form (The design 8.1) with every right-hand side non-negative, so the
  -- origin is feasible. Otherwise the method reports an infeasible origin, though feasible
  -- solutions may exist.

end AlgoDesign.LP.Simplex

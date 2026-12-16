/-
Copyright (c) 2026 Mario Brcic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Brcic
-/

module

public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Fintype.BigOperators

/-!
# Greedy set cover: the specification

Sources: the chapter on approximation, "Greedy algorithms"; Williamson and Shmoys, *The Design of
Approximation Algorithms* (2011), Algorithm 1.2, p. 25, and Theorem 1.12, pp. 26–27 (the bound H(d),
by dual fitting); Kleinberg and Tardos, *Algorithm Design* (2006), §11.3, pp. 612–616 ((11.10) and
(11.11)); Vazirani, *Approximation Algorithms* (2001), §2.1, p. 16 (the price of an element); Korte
and Vygen, *Combinatorial Optimization*, Theorem 16.3, p. 425.

> **Goal:** Cover every element with sets, at a cost within a proven approximation ratio of an
> optimal cover.
>
> **Promise:** The chosen sets cover every element at cost at most H(d) × OPT, where OPT is an
> optimal cover's cost, d the largest set's size and H(d) = 1 + 1/2 + … + 1/d. Each element gets
> a price; the prices sum to the cover's cost and, divided by H(d), are dual feasible, so they
> bound OPT from below.
>
> **Idea:** Greedy with dual fitting: take the most cost-effective set (lowest cost per newly
> covered element) and split its cost among those elements as their prices.
>
> **Invariants:**
>
> 1. Every covered element has a price, its set's cost per newly covered element when the set
>    was taken; the prices sum to the chosen sets' cost.
> 2. Each chosen set was the most cost-effective when it was taken.
>
> **Cost:** One step per chosen set, each comparing the remaining sets.
>
> **Assumes:** Every element lies in some set, and every cost is non-negative; otherwise no
> cover exists (the method reports the element), or the H(d) bound fails.

An instance (`Instance`) has elements `0, …, n - 1` and sets `0, …, m - 1`, each set a finite set
of elements with a rational cost. A state of the method (`State`) holds the instance, the sets
chosen so far in the order they were taken, and a price for each element that has one. The method
(`Ops`) starts from an instance and takes one set per step; `Ops.solve` runs it to the end.

The box, field by field. `Contract`, last in this file, is the part Lean checks.

- Goal [required] → the answer, `Ops.solve`: the final state, its chosen sets and their prices,
  or the element no set covers.
- Promise [proved] → two parts: `Ops.CoversWithinRatio`, the chosen sets form a cover whose cost
  is at most H(d) times an optimal cover's (`OptimalCover`, `maxSize`, Mathlib's harmonic
  numbers); `Ops.PricesBoundOpt`, every element has a price, the prices sum to the chosen sets'
  cost, and divided by H(d) they are dual feasible (`DualFeasible`) and at most an optimal
  cover's cost.
- Idea [proved] → the step's set has the least cost per newly covered element (`ratio`), and its
  newly covered elements get that ratio as their price; dual fitting, the prices divided by H(d)
  fitting under every set's cost, is the proof of `Ops.CoversWithinRatio`.
- Invariants [proved] → `Valid`, on each state of the run:
  1 [proved] `PricesSumToCost`.
  2 [proved] `MostCostEffective`.
  Not in the box: `Ops.startValid`, `Ops.stepKeeps`, `Ops.startStores`, `Ops.stepStores`, the
  start is valid for its instance and every step keeps it valid, for the same instance.
- Cost [proved] → `Ops.OneStepPerSet` and `Ops.ComparesRemaining`: a step that does not stop
  takes one more set, after comparing the sets not yet chosen, one each.
- Assumes [proved] → `Ops.ReportsUncovered`: the start refuses exactly the instances where some
  element lies in no set, and names the lowest such element. Non-negative costs
  (`CostsNonNegative`) are the hypothesis of both promise parts; with a negative cost the bound
  can fail.
-/

@[expose] public section

namespace AlgoDesign.Approx.SetCover

open Finset

section Sets

variable {U : Type*} [DecidableEq U] {m : ℕ}
variable (S : Fin m → Finset U) (cost : Fin m → ℚ)

/-- The elements the sets `A` cover. -/
def covered (A : Finset (Fin m)) : Finset U := A.biUnion S

/-- The elements set `j` would newly cover, after the sets `A`. -/
def newly (A : Finset (Fin m)) (j : Fin m) : Finset U := S j \ covered S A

/-- **Cost-effectiveness**: set `j`'s cost per newly covered element, after the sets `A`. -/
def ratio (A : Finset (Fin m)) (j : Fin m) : ℚ := cost j / (newly S A j).card

/-- The sets that would cover at least one new element, after the sets `A`. -/
def cand (A : Finset (Fin m)) : Finset (Fin m) := univ.filter fun j => (newly S A j).Nonempty

/-- The total cost of the sets `A`. -/
def setCost (A : Finset (Fin m)) : ℚ := ∑ j ∈ A, cost j

/-- **A cover**: the sets `A` cover every element. -/
def IsCover [Fintype U] (A : Finset (Fin m)) : Prop := ∀ u : U, ∃ j ∈ A, u ∈ S j

/-- **An optimal cover**: a cover that costs no more than any other; OPT is its cost. -/
def OptimalCover [Fintype U] (A : Finset (Fin m)) : Prop :=
  IsCover S A ∧ ∀ B, IsCover S B → setCost cost A ≤ setCost cost B

/-- **The largest set's size**, `d`. -/
def maxSize : ℕ := univ.sup fun j => (S j).card

/-- **Dual feasible prices** for the covering problem: no price is negative, and the prices of
each set's elements add up to at most its cost. -/
def DualFeasible (y : U → ℚ) : Prop := (∀ u, 0 ≤ y u) ∧ ∀ j, ∑ u ∈ S j, y u ≤ cost j

end Sets

/-- **A set cover instance**: elements `0, …, n - 1`, and sets `0, …, m - 1`, each a set of
elements with a cost. -/
structure Instance where
  /-- The number of elements. -/
  n : ℕ
  /-- The number of sets. -/
  m : ℕ
  /-- Set `j`'s elements. -/
  sets : Fin m → Finset (Fin n)
  /-- Set `j`'s cost. -/
  cost : Fin m → ℚ

namespace Instance

variable (I : Instance)

/-- Every cost is non-negative. -/
def CostsNonNegative : Prop := ∀ j, 0 ≤ I.cost j

/-- The elements that lie in no set, in increasing order. -/
def inNoSet : List ℕ :=
  ((List.finRange I.n).filter fun e => decide (∀ j, e ∉ I.sets j)).map Fin.val

end Instance

/-- **A state of the method**: the instance, the sets chosen so far in the order they were taken,
and a price for each element that has one. -/
structure State where
  /-- The instance being covered. -/
  inst : Instance
  /-- The chosen sets, in the order they were taken. -/
  chosen : List (Fin inst.m)
  /-- Each element's price, `none` while it has none. -/
  price : Fin inst.n → Option ℚ

namespace State

variable (s : State)

/-- The sets taken before position `k` of the chosen sets. -/
def before (k : ℕ) : Finset (Fin s.inst.m) := (s.chosen.take k).toFinset

/-- The elements the chosen sets cover. -/
def coveredNow : Finset (Fin s.inst.n) := covered s.inst.sets s.chosen.toFinset

/-- The chosen sets' cost. -/
def chosenCost : ℚ := (s.chosen.map s.inst.cost).sum

/-- An element's price as a number, 0 while it has none. -/
def priceOf (e : Fin s.inst.n) : ℚ := (s.price e).getD 0

end State

/-- Box invariant 1: every covered element has a price, its set's cost per newly covered element
when the set was taken; the prices sum to the chosen sets' cost. A priced element is one the set at
some position of the chosen sets newly covered, and its price is that set's cost per element it
newly covered then. -/
def PricesSumToCost (s : State) : Prop :=
  (∀ e ∈ s.coveredNow, (s.price e).isSome) ∧
    (∀ e, ∀ p ∈ s.price e, ∃ k, ∃ h : k < s.chosen.length,
      e ∈ newly s.inst.sets (s.before k) s.chosen[k] ∧
        p = ratio s.inst.sets s.inst.cost (s.before k) s.chosen[k]) ∧
    ∑ e, s.priceOf e = s.chosenCost

/-- Box invariant 2: each chosen set was the most cost-effective when it was taken: it covered
some element not covered before it, and no set that would have covered one had a lower cost per
newly covered element. -/
def MostCostEffective (s : State) : Prop :=
  ∀ k (h : k < s.chosen.length), s.chosen[k] ∈ cand s.inst.sets (s.before k) ∧
    ∀ j ∈ cand s.inst.sets (s.before k),
      ratio s.inst.sets s.inst.cost (s.before k) s.chosen[k] ≤
        ratio s.inst.sets s.inst.cost (s.before k) j

/-- **What one step of the method finds**: nothing left to take, or the next state and how many
sets the step compared. -/
inductive Step where
  /-- No set covers an element not yet covered. -/
  | done
  /-- The next state, one set more, and how many sets the step compared. -/
  | take (next : State) (compared : ℕ)

/-! ## The contract, the part Lean checks

`Ops` names the procedures the box speaks of; `Contract` is what they owe, one field per box field
and one conjunct per box line. -/

/-- The procedures the box speaks of: the start, one step, and the design's invariants on a state.
-/
structure Ops where
  /-- The start: the first state, nothing chosen, or an element that lies in no set. -/
  start : Instance → Except ℕ State
  /-- One step: nothing left to take, or the next state and how many sets it compared. -/
  step : State → Step
  /-- The design's invariants, on a state. -/
  Valid : State → Prop
  /-- The start is valid. -/
  startValid : ∀ I s, start I = .ok s → Valid s
  /-- Every step keeps the state valid. -/
  stepKeeps : ∀ s s' c, Valid s → step s = .take s' c → Valid s'
  /-- The start is a state of the instance it was given. -/
  startStores : ∀ I s, start I = .ok s → s.inst = I
  /-- A step keeps the instance. -/
  stepStores : ∀ s s' c, step s = .take s' c → s'.inst = s.inst

/-- Run the steps from state `s`, at most `fuel` of them. -/
def Ops.run (o : Ops) : ℕ → State → State
  | 0, s => s
  | fuel + 1, s =>
    match o.step s with
    | .done => s
    | .take s' _ => o.run fuel s'

/-- **The method on an instance**: the state after at most one step per element (each step covers
at least one element more), or the element the start refuses. -/
def Ops.solve (o : Ops) (I : Instance) : Except ℕ State :=
  match o.start I with
  | .error e => .error e
  | .ok s => .ok (o.run I.n s)

/-- **The chosen sets cover every element at cost at most H(d) × OPT**, where OPT is an optimal
cover's cost, d the largest set's size and H(d) = 1 + 1/2 + … + 1/d: whenever the method answers on
an instance with non-negative costs, the chosen sets form a cover, and their cost is at most H(d)
times every optimal cover's cost. -/
def Ops.CoversWithinRatio (o : Ops) : Prop :=
  ∀ I s, o.solve I = .ok s → s.inst.CostsNonNegative →
    IsCover s.inst.sets s.chosen.toFinset ∧
      ∀ A, OptimalCover s.inst.sets s.inst.cost A →
        s.chosenCost ≤ harmonic (maxSize s.inst.sets) * setCost s.inst.cost A

/-- **Each element gets a price; the prices sum to the cover's cost and, divided by H(d), are dual
feasible, so they bound OPT from below**: whenever the method answers on an instance with
non-negative costs, every element has a price, the prices add up to the chosen sets' cost, the
prices divided by H(d) are dual feasible, and their total is at most every optimal cover's cost. -/
def Ops.PricesBoundOpt (o : Ops) : Prop :=
  ∀ I s, o.solve I = .ok s → s.inst.CostsNonNegative →
    (∀ e, (s.price e).isSome) ∧ ∑ e, s.priceOf e = s.chosenCost ∧
      DualFeasible s.inst.sets s.inst.cost
        (fun e => s.priceOf e / harmonic (maxSize s.inst.sets)) ∧
      ∀ A, OptimalCover s.inst.sets s.inst.cost A →
        ∑ e, s.priceOf e / harmonic (maxSize s.inst.sets) ≤ setCost s.inst.cost A

/-- **One step per chosen set**: every step that does not stop takes one set more. -/
def Ops.OneStepPerSet (o : Ops) : Prop :=
  ∀ s s' c, o.step s = .take s' c → s'.chosen.length = s.chosen.length + 1

/-- **Each comparing the remaining sets**: a step from a valid state compares every set not yet
chosen, once each. -/
def Ops.ComparesRemaining (o : Ops) : Prop :=
  ∀ s s' c, o.Valid s → o.step s = .take s' c → c = s.inst.m - s.chosen.length

/-- **Otherwise no cover exists (the method reports the element)**: the start refuses exactly when
some element lies in no set, and names the lowest such element. -/
def Ops.ReportsUncovered (o : Ops) : Prop :=
  ∀ I, match o.start I with
    | .error e => I.inNoSet.head? = some e
    | .ok _ => I.inNoSet = []

/-- **A state the method can stand on**: the box's two invariants. -/
def Valid (s : State) : Prop :=
  PricesSumToCost s ∧ MostCostEffective s

/-- **Greedy set cover's contract**, the part of the design Lean checks, one field per box field
and one conjunct per box line. -/
structure Contract (o : Ops) : Prop where
  -- Goal: Cover every element with sets, at a cost within a proven approximation ratio of an
  -- optimal cover.
  /-- Promise: a cover within H(d) × OPT; prices that sum to its cost and bound OPT from below. -/
  promise :
    o.CoversWithinRatio ∧      -- the chosen sets cover every element at cost at most H(d) × OPT
    o.PricesBoundOpt           -- the prices sum to the cost and, divided by H(d), bound OPT
  -- Idea: Greedy with dual fitting: take the most cost-effective set (lowest cost per newly
  -- covered element) and split its cost among those elements as their prices.
  /-- Invariants: the box's two, in box order. -/
  invariants : ∀ s, o.Valid s ↔
    PricesSumToCost s ∧        -- 1. covered elements priced at their set's share; sum = cost
    MostCostEffective s        -- 2. each chosen set was the most cost-effective when taken
  /-- Cost: one step per chosen set, each comparing the remaining sets. -/
  cost : o.OneStepPerSet ∧     -- one step per chosen set
    o.ComparesRemaining        -- each comparing the sets not yet chosen
  /-- Assumes: an element that lies in no set is reported. -/
  assumes : o.ReportsUncovered
  -- Assumes: Every element lies in some set, and every cost is non-negative; otherwise no cover
  -- exists (the method reports the element), or the H(d) bound fails.

end AlgoDesign.Approx.SetCover

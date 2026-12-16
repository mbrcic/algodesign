/-
Copyright (c) 2026 Mario Brcic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Brcic
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Multiplicative weights: the specification

Sources: the chapter on approximation, "Hedge and the regret bound"; Arora, Hazan and Kale, "The
Multiplicative Weights Update Method: a Meta-Algorithm and Applications", *Theory of Computing* 8
(2012), the update (2.6), p. 128, and Theorem 2.3, p. 129 (costs in [−1, 1], the bound ln N/η + ηT);
Hoeffding's lemma as in Vershynin, *High-Dimensional Probability*, 2nd ed. (2026), Exercise 2.9,
p. 51.

> **Goal:** Choose repeatedly among N options when each option's cost is revealed only after the
> choice, and over T rounds do nearly as well as the best single option in hindsight.
>
> **Promise:** For any costs in [−1, 1], your expected total cost exceeds the best option's by at
> most ln N/η + ηT; with η set from T and N, by at most 2√(T ln N), so the average regret per
> round goes to zero.
>
> **Idea:** Multiplicative weights: one weight per option, multiplied by e^(−η · its cost) after
> each round; choose in proportion to the weights. The options can be experts, game strategies,
> LP constraints or training examples.
>
> **Invariants:**
>
> 1. Each option's weight is e^(−η · its total past cost).
> 2. Your distribution is the normalized weights.
>
> **Cost:** One weight per option; each round updates all N weights.
>
> **Assumes:** Every option's cost is revealed each round (full information); with only the
> chosen option's cost (bandit feedback), the bound fails. Costs lie in [−1, 1]; larger costs must
> be scaled first, or one round can wipe out a good option.

A state of the method (`State`) holds the number of options N, the learning rate η, and for each
option `0, …, N - 1` its total past cost, its weight and its share of your distribution for the
next round. The method (`Ops`)
starts from the number of options and η, and each round takes every option's cost; `Ops.played`
runs it over a sequence of rounds, and `Ops.yourCost` is your expected total cost: in each round,
the costs weighted by the distribution the method reported before seeing them.

The box, field by field. `Contract`, last in this file, is the part Lean checks.

- Goal [mentioned] → the regret against the best option in hindsight is what the promise bounds;
  "best single option" is read as "every option", which is the same for an upper bound.
- Promise [proved] → two parts: `Ops.RegretWithinRate`, your expected total cost is at most every
  option's total cost (`totalCost`) plus ln N/η + ηT, for every η > 0; `Ops.TunedRegret`, with
  η = √(ln N/T) (`tunedRate`) at most plus 2√(T ln N), whose average over T rounds goes to zero
  (proved beside the contract, tunedRegret_average_tendsto).
- Idea [proved] → the step multiplies each weight by e^(−η · its cost) and normalizes; the regret
  bound tracks the logarithm of the total weight, with Hoeffding's lemma for each round.
- Invariants [proved] → `Valid`, on each state:
  1 [proved] `WeightsFromPastCost`.
  2 [proved] `DistributionIsNormalized`.
  Not in the box: `Ops.startValid`, `Ops.stepKeeps`, `Ops.startStores`, `Ops.stepStores`, the
  start is valid with no past cost and every round keeps it valid, adding the round's costs to the
  past costs, with the same options and η.
- Cost [proved] → `Ops.UpdatesAllWeights`: a round updates all N weights; one weight per option
  is the state's type.
- Assumes [mentioned] → `Ops.RefusesOutOfRange` [proved]: a round refuses exactly the costs
  outside [−1, 1] (`InRange`). Full information is the round's input, every option's cost; with
  only the chosen option's cost the method cannot run. That the bound fails under bandit feedback,
  and that a larger cost can wipe out a good option, is mentioned, not checked.
-/

@[expose] public section

namespace AlgoDesign.Approx.MultiplicativeWeights

open Finset

/-- **A state of the method**: the number of options, the learning rate, and for each option
`i < n` its total past cost, its weight and its share of your distribution for the next round. -/
structure State where
  /-- The number of options, N. -/
  n : ℕ
  /-- The learning rate, η. -/
  eta : ℝ
  /-- Each option's total past cost. -/
  past : ℕ → ℝ
  /-- Each option's weight. -/
  weight : ℕ → ℝ
  /-- Your distribution over the options for the next round. -/
  dist : ℕ → ℝ

/-- **Costs in [−1, 1]**: every one of the `n` options' costs of one round lies in [−1, 1]. -/
def InRange (n : ℕ) (c : ℕ → ℝ) : Prop := ∀ i < n, c i ∈ Set.Icc (-1 : ℝ) 1

/-- **An option's total cost** over the first `T` rounds of the costs `c` (round, option). -/
def totalCost (c : ℕ → ℕ → ℝ) (T i : ℕ) : ℝ := ∑ t ∈ range T, c t i

/-- **The learning rate set from T and N**: η = √(ln N / T). -/
noncomputable def tunedRate (n T : ℕ) : ℝ := Real.sqrt (Real.log n / T)

/-- Box invariant 1: each option's weight is e^(−η · its total past cost). -/
def WeightsFromPastCost (s : State) : Prop :=
  ∀ i < s.n, s.weight i = Real.exp (-s.eta * s.past i)

/-- Box invariant 2: your distribution is the normalized weights. -/
def DistributionIsNormalized (s : State) : Prop :=
  ∀ i < s.n, s.dist i = s.weight i / ∑ j ∈ range s.n, s.weight j

/-! ## The contract, the part Lean checks

`Ops` names the procedures the box speaks of; `Contract` is what they owe, one field per box field
and one conjunct per box line. -/

/-- The procedures the box speaks of: the start, one round, and the design's invariants on a
state. -/
structure Ops where
  /-- The start, for `n` options and learning rate η. -/
  start : ℕ → ℝ → State
  /-- One round, given every option's cost: the next state and how many weights the round
  updated, or nothing when a cost lies outside [−1, 1]. -/
  step : State → (ℕ → ℝ) → Option (State × ℕ)
  /-- The design's invariants, on a state. -/
  Valid : State → Prop
  /-- The start is valid. -/
  startValid : ∀ n η, Valid (start n η)
  /-- Every round keeps the state valid. -/
  stepKeeps : ∀ s c s' k, Valid s → step s c = some (s', k) → Valid s'
  /-- The start has the options and the learning rate it was given, and no past cost. -/
  startStores : ∀ n η, (start n η).n = n ∧ (start n η).eta = η ∧ (start n η).past = 0
  /-- A round keeps the options and the learning rate, and adds its costs to the past costs. -/
  stepStores : ∀ s c s' k, step s c = some (s', k) →
    s'.n = s.n ∧ s'.eta = s.eta ∧ s'.past = s.past + c

/-- The state before round `t` of the costs `c`, from the start with `n` options and learning
rate η, or nothing once a round was refused. -/
def Ops.played (o : Ops) (n : ℕ) (η : ℝ) (c : ℕ → ℕ → ℝ) : ℕ → Option State
  | 0 => some (o.start n η)
  | t + 1 => (o.played n η c t).bind fun s => (o.step s (c t)).map Prod.fst

/-- Your expected cost in round `t`: the round's costs weighted by the distribution the method
reported before seeing them; 0 once a round was refused. -/
def Ops.roundCost (o : Ops) (n : ℕ) (η : ℝ) (c : ℕ → ℕ → ℝ) (t : ℕ) : ℝ :=
  match o.played n η c t with
  | some s => ∑ i ∈ range n, s.dist i * c t i
  | none => 0

/-- **Your expected total cost** over the first `T` rounds. -/
def Ops.yourCost (o : Ops) (n : ℕ) (η : ℝ) (c : ℕ → ℕ → ℝ) (T : ℕ) : ℝ :=
  ∑ t ∈ range T, o.roundCost n η c t

/-- **For any costs in [−1, 1], your expected total cost exceeds the best option's by at most
ln N/η + ηT**: for every learning rate η > 0 and every option, over `T` rounds. -/
def Ops.RegretWithinRate (o : Ops) : Prop :=
  ∀ n η (c : ℕ → ℕ → ℝ) T, 0 < η → (∀ t < T, InRange n (c t)) → ∀ i < n,
    o.yourCost n η c T ≤ totalCost c T i + Real.log n / η + η * T

/-- **With η set from T and N, by at most 2√(T ln N), so the average regret per round goes to
zero**: with η = √(ln N / T), for every option, over `T` rounds. -/
def Ops.TunedRegret (o : Ops) : Prop :=
  ∀ n (c : ℕ → ℕ → ℝ) T, (∀ t < T, InRange n (c t)) → ∀ i < n,
    o.yourCost n (tunedRate n T) c T ≤ totalCost c T i + 2 * Real.sqrt (T * Real.log n)

/-- **Each round updates all N weights**: a round that answers updated all N weights. -/
def Ops.UpdatesAllWeights (o : Ops) : Prop :=
  ∀ s c s' k, o.step s c = some (s', k) → k = s.n

/-- **Costs lie in [−1, 1]; larger costs must be scaled first**: a round refuses exactly the costs
outside [−1, 1]. -/
def Ops.RefusesOutOfRange (o : Ops) : Prop :=
  ∀ s c, o.step s c = none ↔ ¬ InRange s.n c

/-- **A state the method can stand on**: the box's two invariants. -/
def Valid (s : State) : Prop :=
  WeightsFromPastCost s ∧ DistributionIsNormalized s

/-- **Multiplicative weights' contract**, the part of the design Lean checks, one field per box
field and one conjunct per box line. -/
structure Contract (o : Ops) : Prop where
  -- Goal: Choose repeatedly among N options when each option's cost is revealed only after the
  -- choice, and over T rounds do nearly as well as the best single option in hindsight.
  /-- Promise: regret at most ln N/η + ηT; with η set from T and N, at most 2√(T ln N). -/
  promise :
    o.RegretWithinRate ∧       -- your expected total cost exceeds the best's by ≤ ln N/η + ηT
    o.TunedRegret              -- with η = √(ln N / T), by at most 2√(T ln N)
  -- Idea: Multiplicative weights: one weight per option, multiplied by e^(−η · its cost) after
  -- each round; choose in proportion to the weights. The options can be experts, game
  -- strategies, LP constraints or training examples.
  /-- Invariants: the box's two, in box order. -/
  invariants : ∀ s, o.Valid s ↔
    WeightsFromPastCost s ∧    -- 1. each option's weight is e^(−η · its total past cost)
    DistributionIsNormalized s -- 2. your distribution is the normalized weights
  /-- Cost: one weight per option (the state's type); each round updates all N weights. -/
  cost : o.UpdatesAllWeights   -- each round updates all N weights
  /-- Assumes: a cost outside [−1, 1] is refused. -/
  assumes : o.RefusesOutOfRange
  -- Assumes: Every option's cost is revealed each round (full information); with only the
  -- chosen option's cost (bandit feedback), the bound fails. Costs lie in [−1, 1]; larger costs
  -- must be scaled first, or one round can wipe out a good option.

end AlgoDesign.Approx.MultiplicativeWeights

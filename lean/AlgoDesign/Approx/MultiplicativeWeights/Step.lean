/-
Copyright (c) 2026 Mario Brcic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Brcic
-/

module

public import AlgoDesign.Approx.MultiplicativeWeights.Spec

/-!
# Multiplicative weights: the start and one round

`start` gives every option weight 1 and the uniform distribution. `step` refuses a round with a
cost outside [−1, 1]; otherwise it multiplies each option's weight by `e^(-η · its cost)` and
divides each by the total (Arora, Hazan and Kale, the update (2.6), p. 128), and adds the round's
costs to the past costs. `start_valid` and `step_keeps` show the start valid and every round
keeping it valid.
-/

@[expose] public section

namespace AlgoDesign.Approx.MultiplicativeWeights

open Finset

/-- **The start**, for `n` options and learning rate η: no past cost, every weight 1, and the
uniform distribution. -/
noncomputable def start (n : ℕ) (η : ℝ) : State :=
  ⟨n, η, 0, fun _ => 1, fun _ => 1 / n⟩

open Classical in
/-- **One round**: refuse a cost outside [−1, 1]; otherwise multiply each weight by
`e^(-η · its cost)`, normalize, and add the costs to the past costs. The round updates all `n`
weights. -/
noncomputable def step (s : State) (c : ℕ → ℝ) : Option (State × ℕ) :=
  if InRange s.n c then
    let w : ℕ → ℝ := fun i => s.weight i * Real.exp (-s.eta * c i)
    some (⟨s.n, s.eta, s.past + c, w, fun i => w i / ∑ j ∈ range s.n, w j⟩, s.n)
  else none

/-- **The start is valid**: every weight is `e^0 = 1`, and the distribution is `1/n`. -/
theorem start_valid (n : ℕ) (η : ℝ) : Valid (start n η) := by
  refine ⟨fun i _ => ?_, fun i _ => ?_⟩
  · simp [start]
  · simp [start]

/-- **Every round keeps the state valid**: a weight times `e^(-η c)` is `e^(-η · (past + c))`, and
the new distribution is the new weights normalized. -/
theorem step_keeps (s : State) (c : ℕ → ℝ) (s' : State) (k : ℕ) (hv : Valid s)
    (h : step s c = some (s', k)) : Valid s' := by
  unfold step at h
  split at h
  · cases h
    refine ⟨fun i hi => ?_, fun i _ => rfl⟩
    simp only [Pi.add_apply]
    rw [hv.1 i hi, ← Real.exp_add]
    ring_nf
  · cases h

/-- The start has the options and the learning rate it was given, and no past cost. -/
theorem start_stores (n : ℕ) (η : ℝ) :
    (start n η).n = n ∧ (start n η).eta = η ∧ (start n η).past = 0 :=
  ⟨rfl, rfl, rfl⟩

/-- A round keeps the options and the learning rate, and adds its costs to the past costs. -/
theorem step_stores (s : State) (c : ℕ → ℝ) (s' : State) (k : ℕ)
    (h : step s c = some (s', k)) : s'.n = s.n ∧ s'.eta = s.eta ∧ s'.past = s.past + c := by
  unfold step at h
  split at h
  · cases h; exact ⟨rfl, rfl, rfl⟩
  · cases h

/-- **Each round updates all N weights.** -/
theorem step_updates (s : State) (c : ℕ → ℝ) (s' : State) (k : ℕ)
    (h : step s c = some (s', k)) : k = s.n := by
  unfold step at h
  split at h
  · cases h; rfl
  · cases h

/-- **A round refuses exactly the costs outside [−1, 1].** -/
theorem step_refuses (s : State) (c : ℕ → ℝ) : step s c = none ↔ ¬ InRange s.n c := by
  unfold step
  split <;> simp_all

end AlgoDesign.Approx.MultiplicativeWeights

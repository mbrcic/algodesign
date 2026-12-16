/-
Copyright (c) 2026 Mario Brcic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Brcic
-/

module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Tactic.Linarith
public import AlgoDesign.Approx.Stopping.Bracket

/-!
# What the bounds cannot do: time the departure

A run offers `N` blocks of computing at price `c ≥ 0` each. At checkpoint `t` you see the plan
`U t` and the floor `L t`; the plan never gets worse and the opening floor lies below every plan.
Leaving at `t` costs `U t + t · c` (`totalCost`).

A deterministic rule (`Rule`) reads the observations so far and says stop or go on; it stops at the
first checkpoint where it says stop, or at the last (`stopTime`). Its regret on a run is its total
cost minus the total cost of some other checkpoint.

With opening gap `G = U 0 − L 0`, the least worst regret a deterministic rule can promise is
exactly `min (N · c) (G − c)₊`:

* staying to the end never loses more than `N · c` (`stay_regret`), leaving at once never more
  than `(G − c)₊` (`leave_regret`), and the better of the two meets the bound
  (`timing_upper`);
* every rule loses at least that much on some run (`timing_lower`): if it stays to the end on a
  run where nothing improves, it lost `N · c`; if it leaves earlier, the same observations make it
  leave at the same moment on the run where the whole gap closes one block later.

So the bounds price each purchase with certainty (`Bracket.lean`) but cannot tell when the next
block will pay. With an opening gap of 8, blocks of 1 and ten blocks, no deterministic rule
promises less than 7 (`timing_example`).

Sources. No source in the literature states or proves this bound. The nearest is finite-horizon
ski rental under minimax regret, set as an exercise without a solution. The statements and proofs
in this file are this library's own.
-/

@[expose] public section

namespace AlgoDesign.Approx.Stopping

/-- A run seen at checkpoints: plan `U t` and floor `L t`. -/
structure TimingRun where
  U : ℕ → ℚ
  L : ℕ → ℚ

/-- A run is sound when the plan never gets worse and the opening floor lies below every plan. -/
structure TimingRun.Sound (r : TimingRun) : Prop where
  plan_improves : Antitone r.U
  floor_below : ∀ t, r.L 0 ≤ r.U t

/-- What a rule sees at checkpoint `t`: plan and floor at every checkpoint so far. -/
def TimingRun.seen (r : TimingRun) (t : ℕ) : List (ℚ × ℚ) :=
  (List.range (t + 1)).map fun s => (r.U s, r.L s)

/-- A deterministic rule: from what it has seen, stop (`true`) or go on. -/
abbrev Rule := List (ℚ × ℚ) → Bool

/-- The checkpoints where a rule may stop: the last one, or one where it says stop. -/
def StopAt (N : ℕ) (rule : Rule) (r : TimingRun) (t : ℕ) : Prop :=
  t = N ∨ rule (r.seen t) = true

instance (N : ℕ) (rule : Rule) (r : TimingRun) : DecidablePred (StopAt N rule r) := fun _ => by
  unfold StopAt; infer_instance

/-- When the rule stops: the first checkpoint where it says stop, or the last. -/
def stopTime (N : ℕ) (rule : Rule) (r : TimingRun) : ℕ :=
  Nat.find (⟨N, Or.inl rfl⟩ : ∃ t, StopAt N rule r t)

theorem stopTime_le (N : ℕ) (rule : Rule) (r : TimingRun) : stopTime N rule r ≤ N :=
  Nat.find_min' _ (Or.inl rfl)

/-- The total cost for leaving at checkpoint `t` with blocks at price `c`. -/
def totalCost (c : ℚ) (r : TimingRun) (t : ℕ) : ℚ := r.U t + t * c

theorem seen_congr {r r' : TimingRun} {t : ℕ}
    (h : ∀ s ≤ t, r'.U s = r.U s ∧ r'.L s = r.L s) : r'.seen t = r.seen t := by
  unfold TimingRun.seen
  apply List.map_congr_left
  intro s hs
  rw [List.mem_range] at hs
  obtain ⟨h1, h2⟩ := h s (by omega)
  rw [h1, h2]

/-- A rule decides from what it has seen: two runs that agree up to its stop make it stop at the
same checkpoint. -/
theorem stopTime_congr {N : ℕ} {rule : Rule} {r r' : TimingRun}
    (h : ∀ s ≤ stopTime N rule r, r'.U s = r.U s ∧ r'.L s = r.L s) :
    stopTime N rule r' = stopTime N rule r := by
  have key : ∀ m ≤ stopTime N rule r, (StopAt N rule r' m ↔ StopAt N rule r m) := by
    intro m hm
    unfold StopAt
    rw [seen_congr fun s hs => h s (by omega)]
  have hspec : StopAt N rule r (stopTime N rule r) := Nat.find_spec _
  have hspec' : StopAt N rule r' (stopTime N rule r') := Nat.find_spec _
  apply le_antisymm
  · exact Nat.find_min' _ ((key _ le_rfl).2 hspec)
  · by_contra hlt
    rw [not_le] at hlt
    exact Nat.find_min _ hlt ((key _ hlt.le).1 hspec')

/-- Staying to the end loses at most `N · c` against any checkpoint. -/
theorem stay_regret {c : ℚ} (hc : 0 ≤ c) {r : TimingRun} (h : r.Sound) {N s : ℕ}
    (hs : s ≤ N) : totalCost c r N - totalCost c r s ≤ N * c := by
  unfold totalCost
  have := h.plan_improves hs
  have : (s : ℚ) * c ≥ 0 := mul_nonneg (Nat.cast_nonneg s) hc
  linarith

/-- Leaving at once loses at most `(G − c)₊` against any checkpoint. -/
theorem leave_regret {c : ℚ} (hc : 0 ≤ c) {r : TimingRun} (h : r.Sound) (s : ℕ) :
    totalCost c r 0 - totalCost c r s ≤ pos ((r.U 0 - r.L 0) - c) := by
  unfold totalCost
  rcases Nat.eq_zero_or_pos s with hs | hs
  · subst hs; simp [pos_nonneg]
  · have h1 := h.floor_below s
    have h2 : c ≤ (s : ℚ) * c := by
      have : (1 : ℚ) ≤ s := by exact_mod_cast hs
      nlinarith
    have := le_pos ((r.U 0 - r.L 0) - c)
    simp only [Nat.cast_zero, zero_mul, add_zero]
    linarith

/-- The better of staying to the end and leaving at once, chosen from `N`, `c` and the opening
gap. -/
def bestFixedRule (N : ℕ) (c G : ℚ) : Rule := fun _ => decide (pos (G - c) < N * c)

/-- The better fixed rule never loses more than `min (N · c) (G − c)₊`. -/
theorem timing_upper {c : ℚ} (hc : 0 ≤ c) {r : TimingRun} (h : r.Sound) {N s : ℕ}
    (hs : s ≤ N) :
    totalCost c r (stopTime N (bestFixedRule N c (r.U 0 - r.L 0)) r) - totalCost c r s ≤
      min (N * c) (pos ((r.U 0 - r.L 0) - c)) := by
  by_cases hlt : pos ((r.U 0 - r.L 0) - c) < N * c
  · have h0 : stopTime N (bestFixedRule N c (r.U 0 - r.L 0)) r = 0 := by
      unfold stopTime
      rw [Nat.find_eq_iff]
      exact ⟨Or.inr (by simp [bestFixedRule, hlt]), fun m hm => by omega⟩
    rw [h0, min_eq_right hlt.le]
    exact leave_regret hc h s
  · have hN : stopTime N (bestFixedRule N c (r.U 0 - r.L 0)) r = N := by
      unfold stopTime
      rw [Nat.find_eq_iff]
      refine ⟨Or.inl rfl, fun m hm hstop => ?_⟩
      rcases hstop with he | ht
      · omega
      · simp [bestFixedRule, hlt] at ht
    rw [hN, min_eq_left (not_lt.mp hlt)]
    exact stay_regret hc h hs

/-- The run where nothing improves. -/
def flatRun (U0 L0 : ℚ) : TimingRun := ⟨fun _ => U0, fun _ => L0⟩

/-- The run that looks flat up to checkpoint `τ` and closes the whole gap right after it. -/
def jumpRun (U0 L0 : ℚ) (τ : ℕ) : TimingRun :=
  ⟨fun t => if t ≤ τ then U0 else L0, fun _ => L0⟩

theorem flatRun_sound {U0 L0 : ℚ} (h : L0 ≤ U0) : (flatRun U0 L0).Sound :=
  ⟨fun _ _ _ => le_rfl, fun _ => h⟩

theorem jumpRun_sound {U0 L0 : ℚ} (h : L0 ≤ U0) (τ : ℕ) : (jumpRun U0 L0 τ).Sound := by
  refine ⟨fun a b hab => ?_, fun t => ?_⟩
  · simp only [jumpRun]
    split_ifs <;> first | exact le_rfl | exact h | omega
  · simp only [jumpRun]; split_ifs <;> simp [h]

/-- Every deterministic rule loses at least `min (N · c) (G − c)₊` on some sound run that opens
with plan `U0` and floor `L0`. -/
theorem timing_lower {c : ℚ} {U0 L0 : ℚ} (h : L0 ≤ U0) (N : ℕ) (rule : Rule) :
    ∃ r : TimingRun, r.Sound ∧ r.U 0 = U0 ∧ r.L 0 = L0 ∧ ∃ s ≤ N,
      min (N * c) (pos ((U0 - L0) - c)) ≤ totalCost c r (stopTime N rule r) - totalCost c r s := by
  obtain ⟨τ, hτ⟩ : ∃ τ, stopTime N rule (flatRun U0 L0) = τ := ⟨_, rfl⟩
  have hτN : τ ≤ N := hτ ▸ stopTime_le N rule (flatRun U0 L0)
  rcases hτN.lt_or_eq with hlt | heq
  · -- The rule leaves before the end; close the whole gap one block later.
    refine ⟨jumpRun U0 L0 τ, jumpRun_sound h τ, by simp [jumpRun], rfl, ?_⟩
    have hsame : stopTime N rule (jumpRun U0 L0 τ) = τ := by
      have hc' := stopTime_congr (N := N) (rule := rule) (r := flatRun U0 L0)
        (r' := jumpRun U0 L0 τ) fun s hs => by
          rw [hτ] at hs
          simp [jumpRun, flatRun, hs]
      rw [hc', hτ]
    rw [hsame]
    by_cases hg : 0 ≤ (U0 - L0) - c
    · refine ⟨τ + 1, by omega, (min_le_right _ _).trans ?_⟩
      rw [pos_of_nonneg hg]
      simp only [totalCost, jumpRun, le_refl, ite_true, Nat.cast_add, Nat.cast_one,
        show ¬(τ + 1 ≤ τ) by omega, ite_false]
      linarith
    · refine ⟨τ, hτN, (min_le_right _ _).trans ?_⟩
      rw [pos_of_nonpos (by linarith)]
      simp
  · -- The rule stays to the end on the run where nothing improves.
    refine ⟨flatRun U0 L0, flatRun_sound h, rfl, rfl, 0, Nat.zero_le N,
      (min_le_left _ _).trans ?_⟩
    rw [hτ, heq]
    simp [totalCost, flatRun]

/-- An opening gap of 8, blocks of price 1, ten blocks: the bound is 7. -/
theorem timing_example : min ((10 : ℕ) * (1 : ℚ)) (pos ((8 : ℚ) - 0 - 1)) = 7 := by
  norm_num [pos]

end AlgoDesign.Approx.Stopping

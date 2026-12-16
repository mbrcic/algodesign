/-
Copyright (c) 2026 Mario Brcic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Brcic
-/

module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Tactic.Linarith

/-!
# The last-saving rule: stop after a step that saved no more than it cost

A run offers up to `n` steps at price `c` each. Step `i` (counting from 0) saves `Δ i ≥ 0` on
the plan. Leaving after `k` steps costs the starting plan minus the net saving
`∑ i < k, (Δ i − c)` (`netSaving`).

The rule (`lastSavingStop`) buys one step at a time and stops after the first step that saved at
most its price, or after the last step.

* When savings never grow from one step to the next (diminishing returns), a step that saves at
  most `c` is followed only by such steps (`stays_small`). The **myopic rule**, which stops before
  the first step that would save at most its price, is then optimal (`myopic_optimal`). The
  last-saving rule cannot see a step's saving before buying it, so it stops one step after the
  myopic rule at most, and loses at most one price `c` against the best number of steps
  (`lastSaving_regret`); asking it again after it has stopped gives the same answer.
* Without diminishing returns there is no such promise: one empty step followed by a saving of
  10 at price 1 makes the rule lose 9 (`lastSaving_needs_shrinking`).

A rule that books a fixed amount in advance (`Quarter.lean`) cannot use what a step showed; this
rule can, which is why it needs no ceiling on the gap.

Sources. `myopic_optimal` is Hansen and Zilberstein, *Monitoring and control of anytime
algorithms: a dynamic programming approach*, Artificial Intelligence 126 (2001), §3.2, Theorem 1
with Corollary 1 (the marginal value of a step never grows and the marginal cost of time is the
constant `c`), for a run whose next saving is known; its proof is theirs: continue while the next
step pays, and once it does not, no later step pays (`stays_small`, their condition (2)). The same
rule is the one-stage look-ahead rule, optimal in a finite monotone problem (Ferguson, *Optimal
Stopping and Applications*, ch. 5, §5.1, Theorem 1). `lastSaving_regret` adds the one step the
last-saving rule buys past it.
-/

@[expose] public section

namespace AlgoDesign.Approx.Stopping

open Finset

/-- The net saving of the first `k` steps: what they saved minus what they cost. -/
def netSaving (Δ : ℕ → ℚ) (c : ℚ) (k : ℕ) : ℚ := ∑ i ∈ range k, (Δ i - c)

/-- The checkpoints where the rule may stop: the last one, or one right after a step that saved
at most its price. -/
def SavingTrigger (n : ℕ) (Δ : ℕ → ℚ) (c : ℚ) (t : ℕ) : Prop :=
  t = n ∨ (0 < t ∧ Δ (t - 1) ≤ c)

instance (n : ℕ) (Δ : ℕ → ℚ) (c : ℚ) : DecidablePred (SavingTrigger n Δ c) := fun _ => by
  unfold SavingTrigger; infer_instance

/-- The last-saving rule: the number of steps after which it stops. -/
def lastSavingStop (n : ℕ) (Δ : ℕ → ℚ) (c : ℚ) : ℕ :=
  Nat.find (⟨n, Or.inl rfl⟩ : ∃ t, SavingTrigger n Δ c t)

theorem lastSavingStop_le (n : ℕ) (Δ : ℕ → ℚ) (c : ℚ) : lastSavingStop n Δ c ≤ n :=
  Nat.find_min' _ (Or.inl rfl)

/-- With diminishing returns, once a step saves at most `c`, every later step does too. -/
theorem stays_small {Δ : ℕ → ℚ} {c : ℚ} (hΔ : Antitone Δ) {k : ℕ} (hk : Δ k ≤ c) :
    ∀ j, k ≤ j → Δ j ≤ c := fun _ hj => (hΔ hj).trans hk

/-- Before the stop, every step saved more than its price. -/
theorem saving_before {n : ℕ} {Δ : ℕ → ℚ} {c : ℚ} {i : ℕ}
    (hi : i + 1 < lastSavingStop n Δ c) : c < Δ i := by
  have h := Nat.find_min (⟨n, Or.inl rfl⟩ : ∃ t, SavingTrigger n Δ c t) hi
  unfold SavingTrigger at h
  simp only [not_or, not_and, not_le] at h
  simpa using h.2 (Nat.succ_pos i)

theorem netSaving_sub {Δ : ℕ → ℚ} {c : ℚ} {a b : ℕ} (h : a ≤ b) :
    netSaving Δ c b - netSaving Δ c a = ∑ i ∈ Ico a b, (Δ i - c) := by
  unfold netSaving; rw [Finset.sum_Ico_eq_sub _ h]

/-- The checkpoints where the myopic rule stops: the last one, or one whose next step would save
at most its price. -/
def MyopicTrigger (n : ℕ) (Δ : ℕ → ℚ) (c : ℚ) (t : ℕ) : Prop := t = n ∨ Δ t ≤ c

instance (n : ℕ) (Δ : ℕ → ℚ) (c : ℚ) : DecidablePred (MyopicTrigger n Δ c) := fun _ => by
  unfold MyopicTrigger; infer_instance

/-- The myopic rule (Hansen and Zilberstein, Definition 7): continue while the next step saves
more than its price. -/
def myopicStop (n : ℕ) (Δ : ℕ → ℚ) (c : ℚ) : ℕ :=
  Nat.find (⟨n, Or.inl rfl⟩ : ∃ t, MyopicTrigger n Δ c t)

theorem myopicStop_le (n : ℕ) (Δ : ℕ → ℚ) (c : ℚ) : myopicStop n Δ c ≤ n :=
  Nat.find_min' _ (Or.inl rfl)

/-- Before the myopic stop, every step saved more than its price. -/
theorem myopic_before {n : ℕ} {Δ : ℕ → ℚ} {c : ℚ} {i : ℕ} (hi : i < myopicStop n Δ c) :
    c < Δ i := by
  have h := Nat.find_min (⟨n, Or.inl rfl⟩ : ∃ t, MyopicTrigger n Δ c t) hi
  unfold MyopicTrigger at h
  simp only [not_or, not_le] at h
  exact h.2

/-- Hansen and Zilberstein, Theorem 1 with Corollary 1: with diminishing returns the myopic rule
nets at least as much as stopping after any number `s ≤ n` of steps. -/
theorem myopic_optimal {n : ℕ} {Δ : ℕ → ℚ} {c : ℚ} (hΔ : Antitone Δ) {s : ℕ} (hs : s ≤ n) :
    netSaving Δ c s ≤ netSaving Δ c (myopicStop n Δ c) := by
  set μ := myopicStop n Δ c with hμ
  rcases lt_trichotomy s μ with hst | hst | hst
  · -- Every step before the stop pays: continuing was right.
    have hsub := netSaving_sub (Δ := Δ) (c := c) hst.le
    have hpos : 0 ≤ ∑ i ∈ Ico s μ, (Δ i - c) :=
      Finset.sum_nonneg fun i hi => by
        have := myopic_before (n := n) (Δ := Δ) (c := c) (i := i) (by simp at hi; omega)
        linarith
    linarith
  · rw [hst]
  · -- At the stop the next step does not pay, and no later step pays: stopping was right.
    have htrig : MyopicTrigger n Δ c μ :=
      Nat.find_spec (⟨n, Or.inl rfl⟩ : ∃ t, MyopicTrigger n Δ c t)
    rcases htrig with he | hle
    · omega
    · have hsub := netSaving_sub (Δ := Δ) (c := c) hst.le
      have hneg : ∑ i ∈ Ico μ s, (Δ i - c) ≤ 0 :=
        Finset.sum_nonpos fun i hi => by
          rw [Finset.mem_Ico] at hi
          have := stays_small hΔ hle i hi.1
          linarith
      linarith

/-- With diminishing returns, savings that are not negative and a price that is not negative,
the rule's net saving falls short of the net saving after any number `s ≤ n` of steps by at most
one price `c`: it stops at the myopic stop or one step after it. -/
theorem lastSaving_regret {n : ℕ} {Δ : ℕ → ℚ} {c : ℚ} (hΔ : Antitone Δ) (h0 : ∀ i, 0 ≤ Δ i)
    (hc : 0 ≤ c) {s : ℕ} (hs : s ≤ n) :
    netSaving Δ c s - netSaving Δ c (lastSavingStop n Δ c) ≤ c := by
  have hopt := myopic_optimal (c := c) hΔ hs
  set τ := lastSavingStop n Δ c with hτ
  set μ := myopicStop n Δ c with hμ
  -- The myopic rule stops no later than the last-saving rule.
  have hμτ : μ ≤ τ := by
    have htrig : SavingTrigger n Δ c τ :=
      Nat.find_spec (⟨n, Or.inl rfl⟩ : ∃ t, SavingTrigger n Δ c t)
    rcases htrig with he | ⟨hp, hle⟩
    · rw [he]; exact myopicStop_le n Δ c
    · have : μ ≤ τ - 1 := Nat.find_min' _ (Or.inr hle)
      omega
  -- And at most one step earlier.
  have hmtrig : MyopicTrigger n Δ c μ :=
    Nat.find_spec (⟨n, Or.inl rfl⟩ : ∃ t, MyopicTrigger n Δ c t)
  rcases hmtrig with he | hle
  · have : τ ≤ μ := he ▸ lastSavingStop_le n Δ c
    rw [show τ = μ by omega]
    linarith
  · have hτμ : τ ≤ μ + 1 := Nat.find_min' _ (Or.inr ⟨Nat.succ_pos μ, by simpa using hle⟩)
    rcases (show τ = μ ∨ τ = μ + 1 by omega) with h | h
    · rw [h]; linarith
    · rw [h]
      have : netSaving Δ c (μ + 1) = netSaving Δ c μ + (Δ μ - c) := by
        unfold netSaving; rw [Finset.sum_range_succ]
      linarith [h0 μ]

/-- Without diminishing returns there is no such promise: an empty first step and a second step
that saves 10, at price 1, make the rule stop after one step and lose 9 against two steps. -/
theorem lastSaving_needs_shrinking :
    let Δ : ℕ → ℚ := fun i => if i = 1 then 10 else 0
    lastSavingStop 2 Δ 1 = 1 ∧ netSaving Δ 1 2 - netSaving Δ 1 1 = 9 := by
  intro Δ
  constructor
  · unfold lastSavingStop
    rw [Nat.find_eq_iff]
    refine ⟨Or.inr ⟨by norm_num, by simp [Δ]⟩, fun m hm => ?_⟩
    obtain rfl : m = 0 := by omega
    simp [SavingTrigger]
  · simp [netSaving, Δ]; norm_num

end AlgoDesign.Approx.Stopping

/-
Copyright (c) 2026 Mario Brcic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Brcic
-/

module

public import AlgoDesign.Approx.SetCover.Basic

/-!
# Greedy set cover: the bound H(d)

A valid state that covers every element, on an instance with non-negative costs,
meets the box's promise (`covered_bound`): its chosen sets form a cover, every element has a
price, the prices sum to the chosen sets' cost, each set's prices add up to at most
`H(|S|) · cost(S)` (`set_price_le`), so the prices divided by `H(d)` are dual feasible, and by weak
duality the chosen sets cost at most `H(d)` times any cover. This is dual fitting (Williamson and
Shmoys, Theorem 1.12, pp. 26–27; Vazirani, ch. 13, p. 108).

The proof replays the chosen sets (`replay`): box invariant 2 makes the replay a run of greedy
steps, and box invariant 1 makes each stored price the replayed one, so the charging bound of
`Reachable.potential` applies to the stored prices.
-/

@[expose] public section

namespace AlgoDesign.Approx.SetCover

open Finset

variable (s : State)

/-- On a valid state, every covered element's price is its replayed price. -/
lemma priceOf_eq_replay (hv : Valid s) {e : Fin s.inst.n}
    (he : e ∈ s.coveredNow) :
    s.priceOf e = (replay s.inst.sets s.inst.cost s.chosen).price e := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (hv.1.1 e he)
  obtain ⟨k, hk, hnew, hpk⟩ := hv.1.2.1 e p (by simp [hp])
  rw [replay_price s.inst.sets s.inst.cost s.chosen k hk hnew, State.priceOf, hp]
  exact hpk

/-- On a valid state that covers every element, each set's prices add up to at most
`H(|S|) · cost(S)`: the charging bound (Kleinberg and Tardos, (11.10), p. 615). -/
theorem set_price_le (hv : Valid s) (hall : s.coveredNow = univ)
    (hcost : s.inst.CostsNonNegative) (k : Fin s.inst.m) :
    ∑ e ∈ s.inst.sets k, s.priceOf e ≤ harmonic (s.inst.sets k).card * s.inst.cost k := by
  have hR := replay_reachable s.inst.sets s.inst.cost s.chosen hv.2
  have hpot := hR.potential s.inst.sets s.inst.cost hcost k
  have hcov : covered s.inst.sets (replay s.inst.sets s.inst.cost s.chosen).chosen = univ := by
    rw [replay_chosen]; exact hall
  rw [hcov, Finset.inter_univ, Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_univ _),
    Finset.card_empty, harmonic_zero, zero_mul, add_zero] at hpot
  rw [Finset.sum_congr rfl fun e _ => priceOf_eq_replay s hv (by rw [hall]; exact mem_univ e)]
  exact hpot

/-- **The bound on a covering state**: a valid state that covers every element, on an
instance with non-negative costs, has chosen a cover; every element has a price, and the prices sum
to the chosen sets' cost; divided by `H(d)` they are dual feasible, so their total is at most any
cover's cost, and the chosen sets cost at most `H(d)` times any cover. -/
theorem covered_bound (hv : Valid s) (hall : s.coveredNow = univ)
    (hcost : s.inst.CostsNonNegative) :
    IsCover s.inst.sets s.chosen.toFinset ∧ (∀ e, (s.price e).isSome) ∧
      ∑ e, s.priceOf e = s.chosenCost ∧
      DualFeasible s.inst.sets s.inst.cost
        (fun e => s.priceOf e / harmonic (maxSize s.inst.sets)) ∧
      (∀ A, IsCover s.inst.sets A →
        ∑ e, s.priceOf e / harmonic (maxSize s.inst.sets) ≤ setCost s.inst.cost A) ∧
      ∀ A, IsCover s.inst.sets A →
        s.chosenCost ≤ harmonic (maxSize s.inst.sets) * setCost s.inst.cost A := by
  have hmem : ∀ e, e ∈ s.coveredNow := fun e => by rw [hall]; exact mem_univ e
  have hR := replay_reachable s.inst.sets s.inst.cost s.chosen hv.2
  have hnn : ∀ e, 0 ≤ s.priceOf e := fun e => by
    rw [priceOf_eq_replay s hv (hmem e)]
    exact hR.price_nonneg s.inst.sets s.inst.cost hcost e
  -- the prices divided by H(d) are dual feasible
  have hdual : DualFeasible s.inst.sets s.inst.cost
      (fun e => s.priceOf e / harmonic (maxSize s.inst.sets)) := by
    refine ⟨fun e => div_nonneg (hnn e) (harmonic_nonneg' _), fun k => ?_⟩
    rcases Nat.eq_zero_or_pos (s.inst.sets k).card with h0 | hpos
    · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty]; exact hcost k
    have hd : 0 < harmonic (maxSize s.inst.sets) :=
      harmonic_pos (by have := card_le_maxSize s.inst.sets k; omega)
    rw [← Finset.sum_div, div_le_iff₀ hd]
    calc ∑ e ∈ s.inst.sets k, s.priceOf e ≤ harmonic (s.inst.sets k).card * s.inst.cost k :=
          set_price_le s hv hall hcost k
      _ ≤ harmonic (maxSize s.inst.sets) * s.inst.cost k := by
          gcongr
          · exact hcost k
          · exact harmonic_mono (card_le_maxSize s.inst.sets k)
      _ = s.inst.cost k * harmonic (maxSize s.inst.sets) := mul_comm _ _
  have hlow : ∀ A, IsCover s.inst.sets A →
      ∑ e, s.priceOf e / harmonic (maxSize s.inst.sets) ≤ setCost s.inst.cost A :=
    fun A hA => dual_le_cover s.inst.sets s.inst.cost _ hdual A hA
  refine ⟨fun e => ?_, fun e => hv.1.1 e (hmem e), hv.1.2.2, hdual, hlow, fun A hA => ?_⟩
  · have he := hmem e
    simp only [State.coveredNow, covered, Finset.mem_biUnion] at he
    exact he
  · have h := hlow A hA
    rw [← hv.1.2.2]
    rcases (harmonic_nonneg' (maxSize s.inst.sets)).lt_or_eq with hd | hd
    · rw [← Finset.sum_div, div_le_iff₀ hd] at h
      linarith
    · -- `H(d) = 0` means `d = 0`: every set is empty, so there is no element
      have hdz : maxSize s.inst.sets = 0 := by
        by_contra hne; exact (harmonic_pos hne).ne' hd.symm
      have hempty : ∀ e : Fin s.inst.n, False := fun e => by
        have he := hmem e
        simp only [State.coveredNow, covered, Finset.mem_biUnion] at he
        obtain ⟨j, -, hj⟩ := he
        have := card_le_maxSize s.inst.sets j
        rw [hdz, Nat.le_zero, Finset.card_eq_zero] at this
        simp [this] at hj
      have : (univ : Finset (Fin s.inst.n)) = ∅ :=
        Finset.eq_empty_of_forall_notMem fun e _ => hempty e
      rw [this, Finset.sum_empty, ← hd, zero_mul]

end AlgoDesign.Approx.SetCover

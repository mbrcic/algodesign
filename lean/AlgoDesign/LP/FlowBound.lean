/-
Copyright (c) 2026 Mario Brcic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Brcic
-/

module

public import AlgoDesign.Flows.MinCostFlow

/-!
# The min-cost flow lower bound from node potentials

Source: Ahuja, Magnanti and Orlin, *Network Flows* (1993), Theorem 9.5, p. 312, with its reduced
costs (defined on p. 308 and restated on p. 312, there with the opposite sign convention) and the
bound written in them, (9.15), p. 313.

The network is the Flow chapter's cheapest-flow problem (`Flows.MinCostFlow.Problem`): arrows with
capacities and costs, a source `s`, a sink `t` and a demand `d`, the requested amount. **Node
potentials** `π` put a number on every vertex; they are the Flow chapter's node potentials
(`Flows.MinCostFlow.Potentials`). Arrow `i` from `u` to `v` has the **reduced cost**
`c(u, v) + π(u) - π(v)`, the Flow chapter's reduced cost along the arrow
(`Flows.MinCostFlow.reducedCost_along`).

Every flow of value `d` costs at least `d · (π(t) - π(s))` plus, over every arrow with a negative
reduced cost, its capacity times that reduced cost (`lowerBound_le`). Summed along a flow, the
potentials cancel at every vertex but the two ends (`Flows.MinCostFlow.sum_potentials`), so a
flow's cost is `d · (π(t) - π(s))` plus each arrow's reduced cost times its amount; an arrow with a
negative reduced cost adds at least its capacity times it, and any other arrow adds at least zero.

The bound is met exactly under complementary slackness (`flowCost_eq_iff`): every arrow with a
negative reduced cost is full and every arrow with a positive reduced cost is empty. On a flow
within capacity that is the Flow chapter's reduced-cost check, every arrow with residual capacity
having a reduced cost of at least zero (`complementarySlackness_iff_reducedCostsNonNegative`); so
the cheapest flow's answer meets the bound with its own potentials (`minCostFlow_meets_lowerBound`).
A flow that meets the bound for some potentials is the cheapest for its value (`cheapest_of_meets`).

A flow here is the Flow chapter's integer flow, a natural number per arrow, so the bound is proved
for every integer flow of value `d`; the costs and the potentials are any integers, negative ones
included.
-/

@[expose] public section

namespace AlgoDesign.LP.FlowBound

open AlgoDesign.Flows AlgoDesign.Flows.MinCostFlow

/-- **The lower bound** the node potentials `π` give: the demand times the sink's potential less
the source's, plus, over every arrow with a negative reduced cost, its capacity times that reduced
cost. -/
def lowerBound (P : Problem) (π : Potentials) : ℤ :=
  P.amount * (π.at P.net.sink - π.at P.net.source) +
    (P.net.ids.map fun i => min 0 (reducedCost P π (.along i)) * P.net.capOf i).sum

/-- **Complementary slackness**: every arrow with a negative reduced cost is full, and every arrow
with a positive reduced cost is empty. -/
def ComplementarySlackness (P : Problem) (π : Potentials) (f : Flow) : Prop :=
  ∀ i < P.net.g.arrows.length,
    (reducedCost P π (.along i) < 0 → f.on i = P.net.capOf i) ∧
      (0 < reducedCost P π (.along i) → f.on i = 0)

instance (P : Problem) (π : Potentials) (f : Flow) : Decidable (ComplementarySlackness P π f) := by
  unfold ComplementarySlackness; infer_instance

/-- What arrow `i` adds to the flow's cost beyond its share of the bound: its reduced cost times
its amount, less its capacity times the reduced cost when that is negative. -/
def gap (P : Problem) (π : Potentials) (f : Flow) (i : ℕ) : ℤ :=
  reducedCost P π (.along i) * f.on i - min 0 (reducedCost P π (.along i)) * P.net.capOf i

/-- A flow's cost less the bound is the sum of the arrows' gaps. -/
theorem flowCost_sub_lowerBound {P : Problem} (hN : P.net.WellFormed) {f : Flow}
    (hf : IsFlow P.net f) (hv : value P.net f = P.amount) (π : Potentials) :
    P.flowCost f - lowerBound P π = ∑ i ∈ Finset.range P.net.g.arrows.length, gap P π f i := by
  have hs := sum_potentials hN hf fun v => π.at v
  rw [hv] at hs
  rw [flowCost_eq, lowerBound, Network.ids, sum_list_range]
  simp only [gap, Finset.sum_sub_distrib, reducedCost_along]
  have e : ∑ i ∈ Finset.range P.net.g.arrows.length,
      (P.costOf i + π.at (P.net.tail i) - π.at (P.net.head i)) * (f.on i : ℤ) =
      ∑ i ∈ Finset.range P.net.g.arrows.length, P.costOf i * (f.on i : ℤ) +
        ∑ i ∈ Finset.range P.net.g.arrows.length,
          (f.on i : ℤ) * (π.at (P.net.tail i) - π.at (P.net.head i)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, hs]
  ring

/-- Every arrow's gap is at least zero on a flow within capacity. -/
theorem gap_nonneg {P : Problem} {f : Flow} (hf : IsFlow P.net f) (π : Potentials) {i : ℕ}
    (hi : i < P.net.g.arrows.length) : 0 ≤ gap P π f i := by
  have hc : (f.on i : ℤ) ≤ P.net.capOf i := by exact_mod_cast hf.1 i hi
  unfold gap
  rcases le_or_gt 0 (reducedCost P π (.along i)) with h | h
  · rw [min_eq_left h, zero_mul, sub_zero]
    positivity
  · rw [min_eq_right h.le]
    nlinarith

/-- An arrow's gap is zero exactly when complementary slackness holds at it. -/
theorem gap_eq_zero_iff {P : Problem} {f : Flow} (hf : IsFlow P.net f) (π : Potentials) {i : ℕ}
    (hi : i < P.net.g.arrows.length) :
    gap P π f i = 0 ↔
      (reducedCost P π (.along i) < 0 → f.on i = P.net.capOf i) ∧
        (0 < reducedCost P π (.along i) → f.on i = 0) := by
  have hc : (f.on i : ℤ) ≤ P.net.capOf i := by exact_mod_cast hf.1 i hi
  unfold gap
  rcases lt_trichotomy (reducedCost P π (.along i)) 0 with h | h | h
  · rw [min_eq_right h.le, ← mul_sub]
    simp only [h, true_implies, h.not_gt, false_implies, and_true, mul_eq_zero, h.ne,
      false_or, sub_eq_zero]
    exact Int.ofNat_inj
  · simp [h]
  · rw [min_eq_left h.le, zero_mul, sub_zero]
    simp only [h.not_gt, false_implies, h, true_implies, true_and, mul_eq_zero, h.ne',
      false_or]
    exact Int.ofNat_eq_zero

/-- **Every flow of value `d` costs at least the bound**: `d · (π(t) - π(s))` plus, over every
arrow with a negative reduced cost, its capacity times that reduced cost. -/
theorem lowerBound_le {P : Problem} (hN : P.net.WellFormed) {f : Flow} (hf : IsFlow P.net f)
    (hv : value P.net f = P.amount) (π : Potentials) : lowerBound P π ≤ P.flowCost f := by
  have h := flowCost_sub_lowerBound hN hf hv π
  have : 0 ≤ ∑ i ∈ Finset.range P.net.g.arrows.length, gap P π f i :=
    Finset.sum_nonneg fun i hi => gap_nonneg hf π (Finset.mem_range.1 hi)
  linarith

/-- **The bound is met exactly under complementary slackness**: a flow of value `d` costs exactly
the bound when every arrow with a negative reduced cost is full and every arrow with a positive
reduced cost is empty, and only then. -/
theorem flowCost_eq_iff {P : Problem} (hN : P.net.WellFormed) {f : Flow} (hf : IsFlow P.net f)
    (hv : value P.net f = P.amount) (π : Potentials) :
    P.flowCost f = lowerBound P π ↔ ComplementarySlackness P π f := by
  have h := flowCost_sub_lowerBound hN hf hv π
  rw [← sub_eq_zero, h, Finset.sum_eq_zero_iff_of_nonneg
    fun i hi => gap_nonneg hf π (Finset.mem_range.1 hi)]
  unfold ComplementarySlackness
  exact forall_congr' fun i => by
    rw [Finset.mem_range]
    exact imp_congr_right fun hi => gap_eq_zero_iff hf π hi

/-- **Complementary slackness is the Flow chapter's reduced-cost check**: on a flow within
capacity, every arrow with a negative reduced cost is full and every arrow with a positive one is
empty exactly when, under the potentials, every residual arrow with residual capacity has a reduced
cost of at least zero. -/
theorem complementarySlackness_iff_reducedCostsNonNegative {P : Problem} {f : Flow}
    (hf : IsFlow P.net f) (π : Potentials) :
    ComplementarySlackness P π f ↔ ReducedCostsNonNegative ⟨P, f, π⟩ := by
  unfold ReducedCostsNonNegative ComplementarySlackness
  dsimp only
  constructor
  · intro H a ha hr
    cases a with
    | along i =>
      have hc := hf.1 i ha
      dsimp only [ResidualArrow.residualCapacity, ResidualArrow.id] at hr ha hc
      by_contra hneg
      have := (H i ha).1 (by omega)
      omega
    | back i =>
      dsimp only [ResidualArrow.residualCapacity, ResidualArrow.id] at hr ha
      rw [reducedCost_back]
      by_contra hneg
      have := (H i ha).2 (by omega)
      omega
  · intro H i hi
    have hc := hf.1 i hi
    dsimp only at hc
    refine ⟨fun hneg => ?_, fun hpos => ?_⟩
    · by_contra hne
      have := H (.along i) hi (by dsimp only [ResidualArrow.residualCapacity]; omega)
      omega
    · by_contra hne
      have := H (.back i) hi (by dsimp only [ResidualArrow.residualCapacity]; omega)
      rw [reducedCost_back] at this
      omega

/-- **A flow that meets the bound is the cheapest for its value**: every other flow of the same
value costs at least the bound. -/
theorem cheapest_of_meets {P : Problem} (hN : P.net.WellFormed) {f : Flow} {π : Potentials}
    (_hf : IsFlow P.net f) (_hv : value P.net f = P.amount) (heq : P.flowCost f = lowerBound P π) :
    ∀ g, IsFlow P.net g → value P.net g = P.amount → P.flowCost f ≤ P.flowCost g :=
  fun _ hg hgv => heq ▸ lowerBound_le hN hg hgv π

/-- **The cheapest flow's answer meets the bound with its own potentials** when it sends the
requested amount: the Flow chapter's potentials give a bound equal to the answer's cost. -/
theorem minCostFlow_meets_lowerBound {P : Problem} (hP : P.WellFormed) (hc : P.NoArrowBelowZero)
    (hv : value P.net (minCostFlow P).flow = P.amount) :
    P.flowCost (minCostFlow P).flow = lowerBound P (minCostFlow P).potentials := by
  have hfit := fits_answer hP hc
  exact (flowCost_eq_iff hP.1 hfit.1 hv _).2
    ((complementarySlackness_iff_reducedCostsNonNegative hfit.1 _).2 hfit.2)

end AlgoDesign.LP.FlowBound

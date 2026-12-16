import AlgoDesign.LP.Duality
import AlgoDesign.LP.Simplex
import AlgoDesign.LP.FlowBound
import AlgoDesign.Flows.Decide

/-! Regression checks for the linear programming chapter: the duality certificate check on the
roastery (maximize 7a + 6b subject to 2a + b ≤ 8, 3a + 4b ≤ 17, a, b ≥ 0; optimum a = 3, b = 2,
value 33, prices 2 and 1), on three certificates that fail, one of which would pass if the prices
weighed the rows instead of the columns, and on the roastery with a third constraint, and the
strict check on a certificate missing its value; the simplex method with Bland's rule
on four problems, one per answer and one with a tie in the minimum-ratio test; the min-cost flow
lower bound from node potentials on a fresh network and on the Flow chapter's vehicles; the ray
check and the Farkas check, each passing once and failing on a broken certificate. Run with
`lake env lean -DwarningAsError=true AlgoDesignTests/LP.lean`. -/

namespace AlgoDesignTests.LP
open AlgoDesign.LP.Duality

/-- The roastery in standard form. -/
def roastery : Problem := ⟨[[2, 1], [3, 4]], [8, 17], [7, 6]⟩

/-- The optimum with its prices. -/
def good : Certificate := ⟨roastery, [3, 2], [2, 1]⟩

/-- The optimum with a price too low: column a weighs 2 · 2 + 3 · 0 = 4 < 7. -/
def lowPrice : Certificate := ⟨roastery, [3, 2], [2, 0]⟩

/-- An infeasible solution: the first row reads 2 · 4 + 1 = 9 > 8. -/
def infeasible : Certificate := ⟨roastery, [4, 1], [2, 1]⟩

-- the optimum passes, after reading all four entries once
example : check good = ⟨true, 4⟩ := by decide +kernel
-- the pass adds up both sides: rows 8 and 17, columns 7 and 6
example : pass good = ⟨[8, 17], [7, 6], 4⟩ := by decide +kernel
example : WellFormed good ∧ Valid good := by
  unfold WellFormed Valid SolutionFeasible PricesNonNegative DualConstraintsHold
  decide +kernel
-- a price too low fails dual feasibility
example : check lowPrice = ⟨false, 4⟩ := by decide +kernel
example : ¬ DualConstraintsHold lowPrice := fun h =>
  absurd (h 0 (by decide +kernel)) (by decide +kernel)
-- an infeasible solution fails
example : check infeasible = ⟨false, 4⟩ := by decide +kernel
example : ¬ SolutionFeasible infeasible := fun h =>
  absurd (h.1 0 (by decide +kernel)) (by decide +kernel)
-- the contract's promise gives the optimum outright
example : roastery.Optimal [3, 2] :=
  noneBetter good ⟨rfl, rfl, rfl, by decide +kernel⟩ (by decide +kernel)

/-- The vertex (4, 0) with prices (7/2, 0): both values are 28, and the prices weigh the rows to
7 and 21/2, at least 7 and 6, but column b only to 7/2 < 6. -/
def atFour : Certificate := ⟨roastery, [4, 0], [7 / 2, 0]⟩

-- the prices weigh the columns, so the check fails at variable 1
example : check atFour = ⟨false, 4⟩ := by decide +kernel
example : pass atFour = ⟨[8, 12], [7, 7 / 2], 4⟩ := by decide +kernel
example : ¬ DualConstraintsHold atFour := fun h =>
  absurd (h 1 (by decide +kernel)) (by decide +kernel)

/-- The roastery and the roaster's hours, a + b ≤ 5: three constraints and two variables. -/
def roasterysHours : Problem := ⟨[[2, 1], [3, 4], [1, 1]], [8, 17, 5], [7, 6]⟩

/-- The optimum (3, 2) with the prices 2, 1 and 0. -/
def hours : Certificate := ⟨roasterysHours, [3, 2], [2, 1, 0]⟩

-- three prices weigh the two columns to 7 and 6, after reading all six entries once
example : check hours = ⟨true, 6⟩ := by decide +kernel
example : pass hours = ⟨[8, 17, 5], [7, 6], 6⟩ := by decide +kernel

/-- A certificate missing its value: one variable, no value for it. -/
def missingValue : Certificate := ⟨⟨[[1]], [1], [0]⟩, [], [0]⟩

-- the check reads the missing value as 0 and passes; the strict check fails it
example : check missingValue = ⟨true, 1⟩ := by decide +kernel
example : ¬ WellFormed missingValue := by unfold WellFormed; decide +kernel
example : checkStrict missingValue = ⟨false, 1⟩ := by decide +kernel
-- on the optimum the strict check passes, as the check does
example : checkStrict good = ⟨true, 4⟩ := by decide +kernel

/-! The other two certificates. -/

/-- Maximize a + b subject to a - b ≤ 1: from (1, 0) along (1, 1) the value grows without end. -/
def growing : Problem := ⟨[[1, -1]], [1], [1, 1]⟩
example : checkRay growing [1, 0] [1, 1] = true := by decide +kernel
-- (1, 1) is no ray from (2, 0), which is infeasible, nor (2, 1), which leaves the row
example : checkRay growing [2, 0] [1, 1] = false := by decide +kernel
example : checkRay growing [1, 0] [2, 1] = false := by decide +kernel
-- a value missing from the ray fails the check
example : checkRay growing [1, 0] [1] = false := by decide +kernel
example : growing.Unbounded := checkRay_unbounded (x := [1, 0]) (d := [1, 1]) (by decide +kernel)
/-- The roastery and an order of at least 6 batches in all, -a - b ≤ -6. -/
def sixBatches : Problem := ⟨[[2, 1], [3, 4], [-1, -1]], [8, 17, -6], [7, 6]⟩
-- the weights (1, 1, 5) add up to 0a + 0b ≤ -5; (1, 1, 4) leave a positive right-hand side
example : checkFarkas sixBatches [1, 1, 5] = true := by decide +kernel
example : checkFarkas sixBatches [1, 1, 4] = false := by decide +kernel
example : checkFarkas sixBatches [1, 1] = false := by decide +kernel
example (x : List ℚ) : ¬ sixBatches.Feasible x :=
  checkFarkas_infeasible (y := [1, 1, 5]) (by decide +kernel) x
/-- A row longer than the objective, x₀ - x₁ ≤ -1: the Farkas check would read only x₀ ≤ -1. -/
def ragged : Problem := ⟨[[1, -1]], [-1], [0]⟩
-- the weight 1 would prove x₀ ≤ -1 infeasible, yet (0, 1) satisfies x₀ - x₁ ≤ -1: the check fails
example : checkFarkas ragged [1] = false := by decide +kernel
/-- A row longer than the objective, -x₀ + 5x₁ ≤ 0: the ray check would read only -x₀ ≤ 0. -/
def longRow : Problem := ⟨[[-1, 5]], [0], [1]⟩
-- (1) from (0) would be a ray of -x₀ ≤ 0; the check fails on the row's length
example : checkRay longRow [0] [1] = false := by decide +kernel

end AlgoDesignTests.LP

namespace AlgoDesignTests.LP.SimplexMethod
open AlgoDesign.LP
open AlgoDesign.LP.Simplex

/-- Maximize x₁ + 6x₂ subject to 2x₁ ≤ 9, x₁ + 2x₂ ≤ 6, x₁ + x₂ ≤ 3: optimum (0, 3), value 18. -/
def pilot : Duality.Problem := ⟨[[2, 0], [1, 2], [1, 1]], [9, 6, 3], [1, 6]⟩

/-- Maximize 6x₁ + 5x₂ subject to 2x₁ + 2x₂ ≤ 6, 3x₁ ≤ 14, 3x₁ + x₂ ≤ 3: optimum (0, 3), value
15, with a tie in the second pivot's minimum-ratio test. -/
def fresh : Duality.Problem := ⟨[[2, 2], [3, 0], [3, 1]], [6, 14, 3], [6, 5]⟩

/-- Maximize x₁ + x₂ subject to x₁ - x₂ ≤ 1: unbounded along (1, 1) from (1, 0). -/
def unbounded : Duality.Problem := ⟨[[1, -1]], [1], [1, 1]⟩

/-- A negative right-hand side in row 1: the origin is infeasible. -/
def negative : Duality.Problem := ⟨[[1, 1], [1, 0]], [2, -1], [1, 1]⟩

/-- The first state of a run, or an empty state when the origin is infeasible. -/
def startOf (P : Duality.Problem) : State :=
  match start P with
  | .ok s => s
  | .error _ => ⟨P, [], [], 0⟩

/-- The states a run visits, at most `fuel` of them. -/
def states : ℕ → State → List State
  | 0, _ => []
  | fuel + 1, s => s :: match step s with
    | .pivot s' _ => states fuel s'
    | _ => []

/-- The fresh run's state after its first pivot. -/
def afterOne : State := (states 10 (startOf fresh)).getD 1 (startOf fresh)

/-- How many tableau entries the fresh run's first pivot writes. -/
def firstWrites : ℕ :=
  match step (startOf fresh) with
  | .pivot _ w => w
  | _ => 0

-- one problem per answer
example : ops.solve 10 pilot = some (.optimal [0, 3] [0, 0, 6]) := by decide +kernel
example : ops.solve 10 fresh = some (.optimal [0, 3] [0, 0, 5]) := by decide +kernel
example : ops.solve 10 unbounded = some (.unbounded [1, 0] [1, 1]) := by decide +kernel
example : ops.solve 10 negative = some (.infeasibleOrigin [1]) := by decide +kernel
-- the bases of the fresh run: x₁ (variable 0) enters for s₃, then x₂ (variable 1) for x₁
example : (states 10 (startOf fresh)).map State.basis = [[2, 3, 4], [2, 3, 0], [2, 3, 1]] := by
  decide +kernel
-- every state of the fresh run and of the pilot run is valid and well formed
example : ∀ s ∈ states 10 (startOf fresh), Valid s ∧ WellFormed s := by decide +kernel
example : ∀ s ∈ states 10 (startOf pilot), Valid s ∧ WellFormed s := by decide +kernel
-- the tie: after the first pivot of the fresh run, x₂ (variable 1) enters and rows 0 and 2 tie
-- at ratio 3; row 2's basic variable x₁ (variable 0) has the lower index than row 0's s₁
-- (variable 2), so row 2 leaves; a tie rule by row position would pick row 0
example : (states 10 (startOf fresh)).map (fun s => s.entering) = [some 0, some 1, none] := by
  decide +kernel
example : (afterOne.basis, afterOne.ratio 1 0, afterOne.ratio 1 2, afterOne.leaving 1) =
    ([2, 3, 0], 3, 3, some 2) := by
  decide +kernel
-- the pivot writes every entry of the four-by-six tableau once
example : firstWrites = 4 * 6 := by decide +kernel
-- each pivot of the fresh run records the value it started from
example : ((states 10 (startOf fresh)).map State.prev).tail =
    ((states 10 (startOf fresh)).map State.value).dropLast := by
  decide +kernel

end AlgoDesignTests.LP.SimplexMethod

namespace AlgoDesignTests.LP.FlowBound
open AlgoDesign.Flows AlgoDesign.Flows.MinCostFlow AlgoDesign.LP.FlowBound

/-- s = 0, a = 1, b = 2, t = 3; arrows s → a, s → b, a → b, a → t, b → t with capacities 3, 3, 3,
3, 4 and costs 4, 4, 2, 4, 3; send 4 units. -/
def fresh : Problem :=
  ⟨⟨⟨4, [(0, 1), (0, 2), (1, 2), (1, 3), (2, 3)]⟩, [3, 3, 3, 3, 4], 0, 3⟩, [4, 4, 2, 4, 3], 4⟩

/-- A flow of 4: one unit along s → a → t, three along s → b → t. -/
def flow : Flow := [1, 3, 0, 1, 3]

/-- Node potentials: s 0, a 4, b 5, t 8. -/
def potentials : Potentials := [0, 4, 5, 8]

-- the reduced costs: only s → b is negative, -1, so it adds -1 · 3 to 4 · (8 - 0)
example :
    (List.range 5).map (fun i => reducedCost fresh potentials (.along i)) = [0, -1, 1, 0, 0] := by
  decide
example : lowerBound fresh potentials = 29 := by decide
-- the flow is a flow of 4 and costs 29, the bound
example : fresh.net.WellFormed ∧ IsFlow fresh.net flow ∧ value fresh.net flow = 4 := by decide
example : fresh.flowCost flow = 29 := by decide
-- s → b is full and a → b, the one positive arrow, is empty: complementary slackness
example : ComplementarySlackness fresh potentials flow := by decide
example : ReducedCostsNonNegative ⟨fresh, flow, potentials⟩ := by decide
-- so no flow of 4 costs less than 29
example : ∀ g, IsFlow fresh.net g → value fresh.net g = 4 → 29 ≤ fresh.flowCost g :=
  fun g hg hv => lowerBound_le (P := fresh) (by decide) hg hv potentials
-- zero potentials bound it by 0 only: every arrow's reduced cost is its cost, all positive, and
-- the flow uses positive arrows
example : lowerBound fresh [0, 0, 0, 0] = 0 := by decide
example : ¬ ComplementarySlackness fresh [0, 0, 0, 0] flow := by decide

/-- The Flow chapter's vehicles: source 0; flats Juan 1, Tomás 2, Anita 3, Daniel 4; van 5, car 6;
sink 7; four loads. -/
def vehicles : Problem :=
  ⟨⟨⟨8, [(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (2, 5), (2, 6), (3, 5), (3, 6),
      (4, 5), (4, 6), (5, 7), (6, 7)]⟩, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 1], 0, 7⟩,
    [0, 0, 0, 0, 1, 100, 1, 100, 3, 2, 10, 5, 0, 0], 4⟩

-- the cheapest flow costs 10, and its node potentials give the bound 10
example : (minCostFlow vehicles).potentials = [0, 5, 5, 3, 0, 6, 5, 6] := by decide
example : lowerBound vehicles (minCostFlow vehicles).potentials = 10 := by decide
example : vehicles.flowCost (minCostFlow vehicles).flow = 10 := by decide
example : vehicles.flowCost (minCostFlow vehicles).flow =
    lowerBound vehicles (minCostFlow vehicles).potentials :=
  minCostFlow_meets_lowerBound (by unfold Problem.WellFormed; decide)
    (by unfold Problem.NoArrowBelowZero; decide) (by decide)

end AlgoDesignTests.LP.FlowBound

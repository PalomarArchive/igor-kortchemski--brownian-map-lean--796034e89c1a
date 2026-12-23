/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Probability.Uniform
public import BrownianMap.Quadrangulations.FreeTreeEstimates

/-!
# Uniform plane trees with increments

The plane trees with `n` edges and an increment `-1`, `0` or `1` on each edge form a finite type.
The means for the uniform law on this type are the ratios of the sums over the free trees with `n`
edges.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace BrownianMap

/-- Plane trees with `n` edges and an increment on each edge. -/
abbrev IncrementTreeWithEdges (n : ℕ) : Type := {T : IncrementTree // T.numNodes = n}

namespace IncrementTreeWithEdges

private theorem card_ne_zero (n : ℕ) : Nat.card (IncrementTreeWithEdges n) ≠ 0 := by
  rw [IncrementTree.card_numNodes_eq, catalan_eq_centralBinom_div]
  exact mul_ne_zero (by positivity) (Nat.div_pos (Nat.le_of_dvd (Nat.centralBinom_pos n)
    (Nat.succ_dvd_centralBinom n)) n.succ_pos).ne'

/-- There are finitely many trees with `n` edges. -/
instance instFinite (n : ℕ) : Finite (IncrementTreeWithEdges n) :=
  Nat.finite_of_card_ne_zero (card_ne_zero n)

/-- There is a tree with `n` edges. -/
instance instNonempty (n : ℕ) : Nonempty (IncrementTreeWithEdges n) :=
  (Nat.card_ne_zero.1 (card_ne_zero n)).1

/-- The trees with `n` edges carry the discrete measurable space. -/
instance instMeasurableSpace (n : ℕ) : MeasurableSpace (IncrementTreeWithEdges n) := ⊤

/-- The trees with `n` edges carry a discrete measurable space. -/
instance instDiscreteMeasurableSpace (n : ℕ) :
    DiscreteMeasurableSpace (IncrementTreeWithEdges n) :=
  ⟨fun _ => trivial⟩

/-- The mean for the uniform law on the trees with `n` edges is the mean over the free trees with
`n` edges. -/
theorem lintegral_uniformLaw_eq (n : ℕ) (F : IncrementTree → ℝ≥0∞) :
    ∫⁻ T, F T.1 ∂(uniformLaw (IncrementTreeWithEdges n) : Measure (IncrementTreeWithEdges n)) =
      (∑' T : IncrementTree, if T.numNodes = n then T.weight * F T else 0) /
        ∑' T : IncrementTree, if T.numNodes = n then T.weight else 0 := by
  let _ := Fintype.ofFinite (IncrementTreeWithEdges n)
  have hw : (2⁻¹ * 12⁻¹ ^ n : ℝ≥0∞) ≠ 0 := by simp
  have hw' : (2⁻¹ * 12⁻¹ ^ n : ℝ≥0∞) ≠ ∞ :=
    ENNReal.mul_ne_top (by simp) (ENNReal.pow_ne_top (by simp))
  have key (F : IncrementTree → ℝ≥0∞) :
      (∑' T : IncrementTree, if T.numNodes = n then T.weight * F T else 0) =
        2⁻¹ * 12⁻¹ ^ n * ∑ T : IncrementTreeWithEdges n, F T.1 := by
    rw [Finset.mul_sum, ← tsum_fintype (L := .unconditional _)]
    rw [← tsum_subtype_eq_of_support_subset (s := {T : IncrementTree | T.numNodes = n})]
    · refine tsum_congr fun T => ?_
      have hT : T.1.numNodes = n := T.2
      simp only [hT, ite_true, IncrementTree.weight]
    · intro T hT
      by_contra h
      exact hT (ite_eq_right h)
  have key' := key fun _ => 1
  simp only [mul_one, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at key'
  rw [lintegral_uniformLaw, key, key', ENNReal.mul_div_mul_left _ _ hw hw']

end IncrementTreeWithEdges

end BrownianMap

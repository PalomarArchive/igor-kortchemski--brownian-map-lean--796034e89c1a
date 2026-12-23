/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Quadrangulations.LeastCorners
public import BrownianMap.Snake.ScaledCode

/-!
# The rescaled code of a uniform positive tree

A tree with increments is positive if all its labels are positive when the root has label `1`.
`positiveCodeLaw n` is the law of the rescaled contour and labels (relative to the root) of a
uniform positive tree with `n` edges, and `IsPositiveCodeLimit ν` says that `ν` is a limit of these
laws along a sequence of sizes. The means `positiveMean` and `rerootedMean` are integrals for
uniform laws.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal unitInterval

namespace BrownianMap

/-- Plane trees with `n` edges and an increment on each edge, whose labels are positive when the
root has label `1`. -/
abbrev PositiveTreeWithEdges (n : ℕ) : Type := {T : IncrementTreeWithEdges n // T.1.AllPos 1}

namespace PositiveTreeWithEdges

private theorem exists_allPos (n : ℕ) : ∃ T : IncrementTree, T.numNodes = n ∧ T.AllPos 1 := by
  induction n with
  | zero => exact ⟨.nil, by simp⟩
  | succ n ih =>
    obtain ⟨T, hT, hpos⟩ := ih
    exact ⟨.node 0 .nil T, by simp [hT], by simp [hpos]⟩

/-- There is a positive tree with `n` edges: all its increments are `0`. -/
instance instNonempty (n : ℕ) : Nonempty (PositiveTreeWithEdges n) :=
  let ⟨T, hT, hpos⟩ := exists_allPos n
  ⟨⟨⟨T, hT⟩, hpos⟩⟩

/-- The mean for the uniform law on the positive trees with `n` edges is `positiveMean n`. -/
theorem lintegral_uniformLaw_eq (n : ℕ) (F : IncrementTree → ℝ≥0∞) :
    ∫⁻ T, F T.1.1 ∂(uniformLaw (PositiveTreeWithEdges n) : Measure (PositiveTreeWithEdges n)) =
      IncrementTree.positiveMean n F := by
  classical
  let _ := Fintype.ofFinite (PositiveTreeWithEdges n)
  let e : PositiveTreeWithEdges n ≃ {T : IncrementTree | T.numNodes = n ∧ T.AllPos 1} :=
    { toFun := fun T => ⟨T.1.1, T.1.2, T.2⟩
      invFun := fun T => ⟨⟨T.1, T.2.1⟩, T.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have key (F : IncrementTree → ℝ≥0∞) :
      (∑' T : IncrementTree, if T.numNodes = n ∧ T.AllPos 1 then F T else 0) =
        ∑ T : PositiveTreeWithEdges n, F T.1.1 := by
    have h : ∑' T : PositiveTreeWithEdges n, F T.1.1 =
        ∑' T : {T : IncrementTree | T.numNodes = n ∧ T.AllPos 1}, F T.1 :=
      e.tsum_eq fun T => F T.1
    rw [← tsum_fintype (L := .unconditional _), h, tsum_subtype]
    exact tsum_congr fun T => by simp [Set.indicator]
  have key' := key fun _ => 1
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ] at key'
  rw [lintegral_uniformLaw, IncrementTree.positiveMean, key, key']

end PositiveTreeWithEdges

open scoped Classical in
/-- The mean over a uniform tree rerooted at a uniform corner of least label, as an integral. -/
theorem rerootedMean_eq_lintegral (n : ℕ) (F : IncrementTree → ℝ≥0∞) :
    IncrementTree.rerootedMean n F = ∫⁻ T, (T.1.minCorners : ℝ≥0∞)⁻¹ *
      ∑ k ∈ (Finset.range (2 * n)).filter T.1.IsMinCorner, F (IncrementTree.shift^[k] T.1)
        ∂(uniformLaw (IncrementTreeWithEdges n) : Measure (IncrementTreeWithEdges n)) := by
  let _ := Fintype.ofFinite (IncrementTreeWithEdges n)
  have hcard : (Fintype.card (IncrementTreeWithEdges n) : ℝ≥0∞) = 3 ^ n * catalan n := by
    rw [← Nat.card_eq_fintype_card, IncrementTree.card_numNodes_eq]
    push_cast
    rfl
  rw [lintegral_uniformLaw, hcard, IncrementTree.rerootedMean,
    ← tsum_fintype (L := .unconditional _)]
  congr 1
  rw [← tsum_subtype_eq_of_support_subset (s := {T : IncrementTree | T.numNodes = n})]
  · refine tsum_congr fun T => ?_
    have hT : T.1.numNodes = n := T.2
    simp only [hT, ite_true]
  · intro T hT
    by_contra h
    exact hT (ite_eq_right h)

/-- The law of the rescaled contour and labels of a uniform positive tree with `n` edges. The labels
are relative to the root. -/
noncomputable def positiveCodeLaw (n : ℕ) : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ)) :=
  (uniformLaw (PositiveTreeWithEdges n)).map fun T => T.1.scaledCode

/-- A law on pairs of continuous functions that is the limit of the laws of the rescaled codes of
uniform positive trees along a sequence of sizes. -/
def IsPositiveCodeLimit (ν : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))) : Prop :=
  ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k => positiveCodeLaw (φ k)) atTop (𝓝 ν)

end BrownianMap

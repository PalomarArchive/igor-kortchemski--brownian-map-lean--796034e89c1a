/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Quadrangulations.Interpolation
public import BrownianMap.Quadrangulations.PlaneCoding
public import BrownianMap.Quadrangulations.TreeLaw

/-!
# The rescaled code of a uniform tree with increments

A tree with `n` edges and increments is coded by its contour, with heights divided by `√(2 n)`, and
by the labels read along the contour, multiplied by `(9 / (8 n))^{1/4}`. `scaledCodeLaw n` is the
law of this pair of continuous functions for a uniform tree. Its first marginal converges to the law
of the Brownian excursion. `IsScaledCodeLimit μ` says that `μ` is a limit of these laws along a
sequence of sizes.
-/

@[expose] public section

open MeasureTheory Filter Topology BGW BGW.ContinuumTrees
open scoped unitInterval

namespace BrownianMap

namespace IncrementTreeWithEdges

variable {n : ℕ} (T : IncrementTreeWithEdges n)

/-- The contour function of the tree, with time `2 n t` and heights divided by `√(2 n)`. -/
noncomputable def scaledContour : C(I, ℝ) := (√(2 * n))⁻¹ • T.1.plane.contourFunction

/-- The labels along the contour, with time `2 n t` and values multiplied by `(9 / (8 n))^{1/4}`. -/
noncomputable def scaledLabels : C(I, ℝ) :=
  (9 / (8 * n) : ℝ) ^ (1 / 4 : ℝ) •
    interpolate (2 * n) fun i => ((T.1.contourLabels 0).getD i 0 : ℝ)

/-- The rescaled contour and labels of a tree. -/
noncomputable def scaledCode : C(I, ℝ) × C(I, ℝ) := (T.scaledContour, T.scaledLabels)

end IncrementTreeWithEdges

/-- The law of the rescaled contour and labels of a uniform tree with `n` edges and increments. -/
noncomputable def scaledCodeLaw (n : ℕ) : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ)) :=
  (uniformLaw (IncrementTreeWithEdges n)).map IncrementTreeWithEdges.scaledCode

namespace IncrementTreeWithEdges

variable {n : ℕ} (T : IncrementTreeWithEdges n)

/-- The contour function interpolates the heights along the contour. -/
theorem contourFunction_plane :
    T.1.plane.contourFunction =
      interpolate (2 * n) fun i => ((T.1.contourHeights 0).getD i 0 : ℝ) := by
  have key (L : List ℕ) (hL : L.length = 2 * n + 1) (s : I) :
      ∑ i : Fin L.length, (L[i.val] : ℝ) * max 0 (1 - |((L.length - 1 : ℕ) : ℝ) * s - i|) =
        ∑ i ∈ Finset.range (2 * n + 1), (L.getD i 0 : ℝ) * tent (((2 * n : ℕ) : ℝ) * s - i) := by
    rw [← hL, Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h : L.length - 1 = 2 * n := by omega
    rw [List.getD_eq_getElem _ _ i.2, tent, h]
  ext s
  rw [← IncrementTree.contour_plane]
  refine key T.1.plane.contour ?_ s
  rw [IncrementTree.contour_plane, IncrementTree.length_contourHeights, T.2]

/-- At the grid time `i / (2 n)`, the rescaled contour is the height of the corner `i` divided by
`√(2 n)`. -/
theorem scaledContour_apply_of_eq {i : ℕ} (hi : i ≤ 2 * n) {s : I}
    (hs : ((2 * n : ℕ) : ℝ) * s = i) :
    T.scaledContour s = (√(2 * n))⁻¹ * (T.1.contourHeights 0).getD i 0 := by
  rw [scaledContour, contourFunction_plane, ContinuousMap.smul_apply,
    interpolate_apply_of_eq _ hi hs, smul_eq_mul]

/-- At the grid time `i / (2 n)`, the rescaled label is the label of the corner `i` multiplied by
`(9 / (8 n))^{1/4}`. -/
theorem scaledLabels_apply_of_eq {i : ℕ} (hi : i ≤ 2 * n) {s : I} (hs : ((2 * n : ℕ) : ℝ) * s = i) :
    T.scaledLabels s = (9 / (8 * n) : ℝ) ^ (1 / 4 : ℝ) * (T.1.contourLabels 0).getD i 0 := by
  rw [scaledLabels, ContinuousMap.smul_apply, interpolate_apply_of_eq _ hi hs, smul_eq_mul]

/-- The rescaled contour is nonnegative. -/
theorem scaledContour_nonneg (s : I) : 0 ≤ T.scaledContour s :=
  mul_nonneg (by positivity) (T.1.plane.contourFunction_nonneg s)

end IncrementTreeWithEdges

/-- The rescaled contour of a uniform tree converges in law to the Brownian excursion. -/
theorem tendsto_scaledCodeLaw_fst :
    Tendsto (fun n => (scaledCodeLaw n).map Prod.fst) atTop (𝓝 StandardBrownianExcursion.law) := by
  refine tendsto_uniform_contour.congr fun n => ?_
  rw [← IncrementTree.uniformLaw_map_plane, scaledCodeLaw]
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map .of_discrete .of_discrete, Measure.map_map measurable_fst .of_discrete]
  rfl

/-- A law on pairs of continuous functions that is the limit of the laws of the rescaled codes of
uniform trees along a sequence of sizes. -/
def IsScaledCodeLimit (μ : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))) : Prop :=
  ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k => scaledCodeLaw (φ k)) atTop (𝓝 μ)

/-- The first function of a limit of rescaled codes is a Brownian excursion. -/
theorem IsScaledCodeLimit.map_fst {μ : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))}
    (hμ : IsScaledCodeLimit μ) : μ.map Prod.fst = StandardBrownianExcursion.law := by
  obtain ⟨φ, hφ, h⟩ := hμ
  exact tendsto_nhds_unique
    (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h continuous_fst)
    (tendsto_scaledCodeLaw_fst.comp hφ.tendsto_atTop)

end BrownianMap

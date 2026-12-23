/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Snake.Law
public import BrownianMap.Snake.ScaledCode
public import BrownianMap.Snake.CodeLimit
public import BrownianMap.Probability.PathLaws
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-!
# The labelled Brownian excursion, proofs

Existence, from the limits of uniform trees with increments, and uniqueness.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology BGW.ContinuumTrees
open scoped unitInterval

namespace BrownianMap

/-- Two laws of labelled Brownian excursions are equal. -/
theorem IsLabelledExcursionLaw.eq {L L' : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))}
    (h : IsLabelledExcursionLaw L) (h' : IsLabelledExcursionLaw L') : L = L' := by
  obtain ⟨κ, _hκ, hL, hκae⟩ := h
  obtain ⟨κ', _hκ', hL', hκ'ae⟩ := h'
  apply ProbabilityMeasure.toMeasure_injective
  rw [hL, hL']
  have hae : κ =ᵐ[(StandardBrownianExcursion.law : Measure C(I, ℝ))] κ' := by
    filter_upwards [hκae, hκ'ae] with e hκe hκ'e
    exact eq_of_isGaussianProcess hκe.gaussian hκ'e.gaussian hκe.mean hκ'e.mean
      (fun s t => by rw [hκe.covariance, hκ'e.covariance])
  exact Measure.compProd_congr hae

/-- The first function of a labelled Brownian excursion is a Brownian excursion. -/
theorem IsLabelledExcursionLaw.map_fst {L : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))}
    (h : IsLabelledExcursionLaw L) : L.map Prod.fst = StandardBrownianExcursion.law := by
  obtain ⟨κ, hκ, hL, _⟩ := h
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, hL]
  exact Measure.fst_compProd _ _

/-- Each limit of the laws of the rescaled contour and labels of uniform trees is the law of a
labelled Brownian excursion. -/
theorem IsScaledCodeLimit.isLabelledExcursionLaw {μ : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))}
    (h : IsScaledCodeLimit μ) : IsLabelledExcursionLaw μ := by
  have hfst : (μ : Measure (C(I, ℝ) × C(I, ℝ))).fst =
      (StandardBrownianExcursion.law : Measure C(I, ℝ)) := by
    rw [Measure.fst, ← ProbabilityMeasure.toMeasure_map, h.map_fst]
  have hae := IsScaledCodeLimit.ae_isGaussianProcess_condKernel h
  rw [hfst] at hae
  refine ⟨(μ : Measure (C(I, ℝ) × C(I, ℝ))).condKernel, inferInstance, ?_, ?_⟩
  · rw [← hfst]
    exact ((μ : Measure (C(I, ℝ) × C(I, ℝ))).disintegrate
      (μ : Measure (C(I, ℝ) × C(I, ℝ))).condKernel).symm
  · filter_upwards [hae] with e he
    exact ⟨he.1, he.2.1, he.2.2⟩

/-- There is a law of a labelled Brownian excursion. -/
theorem exists_isLabelledExcursionLaw : ∃ L, IsLabelledExcursionLaw L := by
  obtain ⟨μ, hμ⟩ := exists_isScaledCodeLimit
  exact ⟨μ, IsScaledCodeLimit.isLabelledExcursionLaw hμ⟩

/-- The rescaled contour and labels of a uniform tree converge in law to the labelled Brownian
excursion. -/
theorem IsLabelledExcursionLaw.tendsto_scaledCodeLaw
    {L : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))}
    (h : IsLabelledExcursionLaw L) : Tendsto scaledCodeLaw atTop (𝓝 L) := by
  obtain ⟨μ, hμ⟩ := exists_isScaledCodeLimit
  have hμL : μ = L :=
    IsLabelledExcursionLaw.eq (IsScaledCodeLimit.isLabelledExcursionLaw hμ) h
  rw [← hμL]
  exact IsScaledCodeLimit.tendsto hμ

end BrownianMap

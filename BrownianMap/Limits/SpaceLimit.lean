/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Limits.CornerSpace
public import BrownianMap.Limits.TripleLaw
public import BrownianMap.Probability.MappingLimit
public import BrownianMap.Snake.Law

/-!
# Convergence of the rescaled vertex sets of uniform trees

The rescaled contour, labels and distances of uniform trees determine the coded compact measured
metric space. Weak convergence of their laws therefore implies weak convergence of the rescaled
vertex sets in the Gromov--Hausdorff--Prokhorov topology.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped unitInterval

namespace BrownianMap

/-- A fallback space used only when a continuous function is not a pseudometric code. -/
private noncomputable def defaultSpaceCode : PseudometricCode :=
  dStarCode (0 : C(I, ℝ)) (0 : C(I, ℝ))

/-- The measured metric space coded by a continuous function that is a pseudometric, and a
fixed space otherwise. -/
private noncomputable def spaceOfCode (D : C(I × I, ℝ)) :
    BGW.MetricMeasure.MeasuredGHSpace.{0} := by
  classical
  exact if hD : IsPseudometricCode D then PseudometricCode.space ⟨D, hD⟩
    else defaultSpaceCode.space

private lemma spaceOfCode_of_isPseudometricCode {D : C(I × I, ℝ)}
    (hD : IsPseudometricCode D) :
    spaceOfCode D = PseudometricCode.space ⟨D, hD⟩ := by
  unfold spaceOfCode
  exact dite_eq_left hD

private lemma measurable_spaceOfCode : Measurable spaceOfCode := by
  classical
  unfold spaceOfCode
  refine Measurable.dite ?_ measurable_const isClosed_isPseudometricCode.measurableSet
  exact PseudometricCode.measurable_space.comp measurable_subtype_coe.subtype_mk

private lemma measurable_codeOfPair :
    Measurable fun p : C(I, ℝ) × C(I, ℝ) => (dStarCode p.1 p.2).1 :=
  measurable_subtype_coe.comp measurable_dStarCode

private lemma probabilityMeasure_map_map {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (ν : ProbabilityMeasure α) {f : α → β} {g : β → γ}
    (hf : Measurable f) (hg : Measurable g) :
    (ν.map f).map g = ν.map (g ∘ f) := by
  apply Subtype.ext
  change ((ν : Measure α).map f).map g = (ν : Measure α).map (g ∘ f)
  exact Measure.map_map hg hf

private lemma tendsto_shift_add_one {φ : ℕ → ℕ}
    (hφ : Tendsto (fun k => φ k) atTop atTop) :
    Tendsto (fun k => φ k + 1) atTop atTop := by
  rw [Filter.tendsto_atTop] at hφ ⊢
  intro q
  filter_upwards [hφ q] with k hk
  omega

/-- If the rescaled contour, labels and distances of uniform trees converge in law to a pair of
functions with its chain pseudometric, then the rescaled vertex sets of the graphs drawn from the
corners of uniform trees converge in law, in the Gromov--Hausdorff--Prokhorov topology, to the
space coded by the pair. -/
theorem tendsto_uniformLaw_map_cornerSpace {L : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))}
    (h : Tendsto scaledTripleLaw atTop
      (𝓝 (L.map fun p => (p.1, p.2, (dStarCode p.1 p.2).1)))) :
    Tendsto (fun n : ℕ =>
      (uniformLaw (IncrementTreeWithEdges (n + 1))).map
        IncrementTreeWithEdges.cornerSpace) atTop (𝓝 (sphereLaw L)) := by
  let δ : C(I, ℝ) × C(I, ℝ) → C(I × I, ℝ) :=
    fun p => (dStarCode p.1 p.2).1
  let G : C(I, ℝ) × C(I, ℝ) → C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ) :=
    fun p => (p.1, p.2, δ p)
  let μ : ProbabilityMeasure (C(I × I, ℝ)) := L.map δ
  have hδ : Measurable δ := measurable_codeOfPair
  have hG : Measurable G :=
    measurable_fst.prodMk (measurable_snd.prodMk hδ)
  have hshift : Tendsto (fun n : ℕ => scaledTripleLaw (n + 1)) atTop (𝓝 (L.map G)) := by
    simpa [G, δ, Function.comp_def] using h.comp (Filter.tendsto_add_atTop_nat 1)
  let third : C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ) → C(I × I, ℝ) := fun q => q.2.2
  have hthird : Continuous third := continuous_snd.comp continuous_snd
  have hdist0 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    (fun n : ℕ => scaledTripleLaw (n + 1)) (L.map G) hshift hthird
  have hleft : (fun n : ℕ => (scaledTripleLaw (n + 1)).map third) =
      fun n : ℕ => (uniformLaw (IncrementTreeWithEdges (n + 1))).map
        (fun T : IncrementTreeWithEdges (n + 1) => T.scaledDist) := by
    funext n
    rw [scaledTripleLaw,
      probabilityMeasure_map_map _ Measurable.of_discrete hthird.measurable]
    rfl
  have hright : (L.map G).map third = μ := by
    rw [probabilityMeasure_map_map _ hG hthird.measurable]
    rfl
  have hX : Tendsto (fun n : ℕ =>
      (uniformLaw (IncrementTreeWithEdges (n + 1))).map
        (fun T : IncrementTreeWithEdges (n + 1) => T.scaledDist))
      atTop (𝓝 μ) := by
    rwa [hleft, hright] at hdist0
  have hae : ∀ᵐ D ∂(μ : Measure (C(I × I, ℝ))), IsPseudometricCode D := by
    change ∀ᵐ D ∂(L : Measure (C(I, ℝ) × C(I, ℝ))).map δ, IsPseudometricCode D
    rw [ae_map_iff hδ.aemeasurable isClosed_isPseudometricCode.measurableSet]
    exact Eventually.of_forall fun p => (dStarCode p.1 p.2).2
  have hXY : ∀ᵐ D ∂(μ : Measure (C(I × I, ℝ))), ∀ (φ : ℕ → ℕ), StrictMono φ →
      ∀ ω : ∀ k, IncrementTreeWithEdges (φ k + 1),
        Tendsto (fun k => (ω k).scaledDist) atTop (𝓝 D) →
          Tendsto (fun k => (ω k).cornerSpace) atTop (𝓝 (spaceOfCode D)) := by
    filter_upwards [hae] with D hD φ hφ ω hlim
    have hcorner := tendsto_cornerSpace (φ := fun k => φ k + 1)
      (tendsto_shift_add_one hφ.tendsto_atTop) ω hD hlim
    simpa only [spaceOfCode_of_isPseudometricCode hD] using hcorner
  let P : ∀ n : ℕ, ProbabilityMeasure (IncrementTreeWithEdges (n + 1)) :=
    fun n => uniformLaw (IncrementTreeWithEdges (n + 1))
  have hmain := tendsto_map_of_forall_tendsto
    (Ω := fun n : ℕ => IncrementTreeWithEdges (n + 1))
    (P := P)
    (X := fun n (T : IncrementTreeWithEdges (n + 1)) => T.scaledDist)
    (Y := fun n (T : IncrementTreeWithEdges (n + 1)) => T.cornerSpace)
    (μ := μ) (g := spaceOfCode)
    (fun _ => Measurable.of_discrete)
    (fun _ => Measurable.of_discrete)
    hX measurable_spaceOfCode hXY
  have hfinal : μ.map spaceOfCode = sphereLaw L := by
    change (L.map δ).map spaceOfCode = L.map sphere
    rw [probabilityMeasure_map_map _ hδ measurable_spaceOfCode]
    congr 1
    funext p
    simp only [Function.comp_apply, δ, sphere]
    exact spaceOfCode_of_isPseudometricCode (dStarCode p.1 p.2).2
  rw [hfinal] at hmain
  simpa [P] using hmain

end BrownianMap

/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Mathlib.Topology.Maps.Proper.Basic

/-!
# Points selected in a random closed set

Let `m` be a closed subset of `K × E` with `K` compact, seen as a random closed subset of `K`. If
the random set has exactly one element almost surely in the limit, the laws of random points of the
random sets converge. An almost sure property at a selected point passes to the measures that are
absolutely continuous with respect to its law.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace BrownianMap

variable {K E F : Type*} [TopologicalSpace K] [CompactSpace K]
  [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
  [MetricSpace F] [MeasurableSpace F] [BorelSpace F]

/-- A set of full outer measure contains a measurable set of full measure. -/
private lemma exists_measurable_subset_ae {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s : Set α} (hs : ∀ᵐ x ∂μ, x ∈ s) :
    ∃ X : Set α, MeasurableSet X ∧ X ⊆ s ∧ μ Xᶜ = 0 := by
  refine ⟨(toMeasurable μ sᶜ)ᶜ, (measurableSet_toMeasurable _ _).compl, ?_, ?_⟩
  · intro x hx
    by_contra hxs
    exact hx (subset_toMeasurable μ sᶜ hxs)
  · rw [compl_compl, measure_toMeasurable]
    rwa [ae_iff] at hs

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F] in
/-- If `m` is closed, the set of `p` for which some `u` gives a pair in `m` whose image
under a continuous map lies in a closed set is closed. -/
private lemma isClosed_exists_prod_mem
    {m : Set (K × E)} (hm : IsClosed m) {Ψ : K × E → F} (hΨ : Continuous Ψ)
    {A : Set F} (hA : IsClosed A) :
    IsClosed {p | ∃ u, (u, p) ∈ m ∧ Ψ (u, p) ∈ A} := by
  have hset : {p | ∃ u, (u, p) ∈ m ∧ Ψ (u, p) ∈ A} =
      Prod.snd '' (m ∩ Ψ ⁻¹' A) := by
    ext p
    constructor
    · rintro ⟨u, hum, huA⟩
      exact ⟨(u, p), ⟨hum, huA⟩, rfl⟩
    · rintro ⟨⟨u, q⟩, ⟨hum, hqA⟩, rfl⟩
      exact ⟨u, hum, hqA⟩
  rw [hset]
  exact isClosedMap_snd_of_compactSpace _ (hm.inter (hA.preimage hΨ))

/-- **Limits of random points chosen in a closed random set.** Let `m` be a closed subset
of `K × E`, seen as a random subset of the compact space `K` when `p : E` is random, and let
`Ψ` be continuous. Let `P k` be laws on `E` that converge to `μ`, and `R k` laws on `F`
such that `R k` gives to each closed set `A` at most the probability, under `P k`, that
`Ψ (u, p)` is in `A` for some `u` in the random set. If the random set has exactly one
element almost surely for `μ`, then `R k` converges to the law of `Ψ` at this element. -/
theorem exists_tendsto_map_of_ae_existsUnique {m : Set (K × E)} (hm : IsClosed m)
    {Ψ : K × E → F} (hΨ : Continuous Ψ) {P : ℕ → ProbabilityMeasure E}
    {R : ℕ → ProbabilityMeasure F} {μ : ProbabilityMeasure E}
    (hP : Tendsto P atTop (𝓝 μ))
    (hR : ∀ᶠ k in atTop, ∀ A, IsClosed A →
      (R k : Measure F) A ≤ (P k : Measure E)
        {p | ∃ u, (u, p) ∈ m ∧ Ψ (u, p) ∈ A})
    (hμ : ∀ᵐ p ∂(μ : Measure E), ∃! u, (u, p) ∈ m) :
    ∃ ψ : E → F, Measurable ψ ∧
      (∀ᵐ p ∂(μ : Measure E), ∀ u, (u, p) ∈ m → ψ p = Ψ (u, p)) ∧
      Tendsto R atTop (𝓝 (μ.map ψ)) := by
  classical
  obtain ⟨X, hXmeas, hXsub, hXcompl⟩ := exists_measurable_subset_ae hμ
  have hex : ∀ p ∈ X, ∃ u, (u, p) ∈ m := fun p hp => ExistsUnique.exists (hXsub hp)
  have : Nonempty F := (R 0).nonempty
  let y₀ : F := Classical.arbitrary F
  let ψ : E → F := fun p =>
    if hp : p ∈ X then
      Ψ (Classical.choose (hex p hp), p)
    else y₀
  have hψX : ∀ p ∈ X, ∃ u, (u, p) ∈ m ∧ ψ p = Ψ (u, p) := by
    intro p hp
    refine ⟨Classical.choose (hex p hp), ?_, ?_⟩
    · exact Classical.choose_spec (hex p hp)
    · simp only [ψ]
      rw [dite_eq_left hp]
  have hψvalue : ∀ p ∈ X, ∀ u, (u, p) ∈ m → ψ p = Ψ (u, p) := by
    intro p hp u hu
    have hspec := Classical.choose_spec (hex p hp)
    obtain ⟨u₁, hu₁, huniq₁⟩ := hXsub hp
    have huniq : u = Classical.choose (hex p hp) :=
      (huniq₁ u hu).trans (huniq₁ _ hspec).symm
    have hstep : ψ p = Ψ (Classical.choose (hex p hp), p) := by
      simp only [ψ]
      rw [dite_eq_left hp]
    rw [hstep, huniq]
  have hψmeas : Measurable ψ := by
    refine measurable_of_isClosed fun A hA => ?_
    have hE : MeasurableSet {p | ∃ u, (u, p) ∈ m ∧ Ψ (u, p) ∈ A} :=
      (isClosed_exists_prod_mem hm hΨ hA).measurableSet
    have hset : ψ ⁻¹' A =
        (X ∩ {p | ∃ u, (u, p) ∈ m ∧ Ψ (u, p) ∈ A}) ∪
          (Xᶜ ∩ {p | y₀ ∈ A}) := by
      ext p
      constructor
      · intro hpA
        by_cases hpX : p ∈ X
        · left
          refine ⟨hpX, ?_⟩
          have hstep : ψ p = Ψ (Classical.choose (hex p hpX), p) := by
            simp only [ψ]
            rw [dite_eq_left hpX]
          refine ⟨Classical.choose (hex p hpX),
            Classical.choose_spec (hex p hpX), ?_⟩
          have hpA' : ψ p ∈ A := hpA
          rwa [hstep] at hpA'
        · right
          refine ⟨hpX, ?_⟩
          have hψy : ψ p = y₀ := by
            simp only [ψ]
            rw [dite_eq_right hpX]
          have hpA' : ψ p ∈ A := hpA
          rwa [hψy] at hpA'
      · rintro (⟨hpX, u, hum, huA⟩ | ⟨hpX, hy₀⟩)
        · show ψ p ∈ A
          rw [hψvalue p hpX u hum]
          exact huA
        · show ψ p ∈ A
          have hψy : ψ p = y₀ := by
            simp only [ψ]
            rw [dite_eq_right hpX]
          rw [hψy]
          exact hy₀
    rw [hset]
    refine (hXmeas.inter hE).union (hXmeas.compl.inter ?_)
    by_cases hy : y₀ ∈ A
    · simp [hy]
    · simp [hy]
  refine ⟨ψ, hψmeas, ?_, ?_⟩
  · filter_upwards [show ∀ᵐ p ∂(μ : Measure E), p ∈ X from by
      rwa [ae_iff]] with p hpX
    exact hψvalue p hpX
  · refine tendsto_of_forall_isClosed_limsup_le' fun A hA => ?_
    have hEclosed := isClosed_exists_prod_mem hm hΨ hA
    have hPlim : atTop.limsup (fun k => (P k : Measure E)
        {p | ∃ u, (u, p) ∈ m ∧ Ψ (u, p) ∈ A}) ≤
        (μ : Measure E) {p | ∃ u, (u, p) ∈ m ∧ Ψ (u, p) ∈ A} :=
      ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hP hEclosed
    have hRlim : atTop.limsup (fun k => (R k : Measure F) A) ≤
        atTop.limsup (fun k => (P k : Measure E)
          {p | ∃ u, (u, p) ∈ m ∧ Ψ (u, p) ∈ A}) := by
      refine limsup_le_limsup ?_
      filter_upwards [hR] with k hk
      exact hk A hA
    have hae : {p | ∃ u, (u, p) ∈ m ∧ Ψ (u, p) ∈ A} =ᵐ[(μ : Measure E)] ψ ⁻¹' A := by
      filter_upwards [show ∀ᵐ p ∂(μ : Measure E), p ∈ X from by
        rwa [ae_iff]] with p hpX
      apply propext
      constructor
      · rintro ⟨u, hum, huA⟩
        show ψ p ∈ A
        rwa [hψvalue p hpX u hum]
      · intro hpA
        obtain ⟨u, hum, hval⟩ := hψX p hpX
        have hpA' : ψ p ∈ A := hpA
        exact ⟨u, hum, by rwa [hval] at hpA'⟩
    have hmap : ((μ.map ψ : ProbabilityMeasure F) : Measure F) A =
        (μ : Measure E) (ψ ⁻¹' A) :=
      Measure.map_apply hψmeas hA.measurableSet
    have hmeas_eq : (μ : Measure E)
        {p | ∃ u, (u, p) ∈ m ∧ Ψ (u, p) ∈ A} =
        ((μ.map ψ : ProbabilityMeasure F) : Measure F) A := by
      rw [hmap]
      exact measure_congr hae
    exact hRlim.trans (hPlim.trans hmeas_eq.le)

/-- **Transfer of an almost sure property**, measurable or not, to the measures
that are absolutely continuous with respect to the law of a random point `Ψ (u, p)`
with `u` in a closed random set. -/
theorem ae_of_absolutelyContinuous_map [SecondCountableTopology E] [CompleteSpace E]
    {m : Set (K × E)} (hm : IsClosed m) {Ψ : K × E → F} (hΨ : Continuous Ψ)
    {μ : Measure E} [IsFiniteMeasure μ] {ψ : E → F} (hψ : Measurable ψ)
    (hψm : ∀ᵐ p ∂μ, ∃ u, (u, p) ∈ m ∧ ψ p = Ψ (u, p))
    {ν : Measure F} (hν : ν ≪ μ.map ψ) {P : F → Prop}
    (h : ∀ᵐ p ∂μ, ∀ u, (u, p) ∈ m → P (Ψ (u, p))) :
    ∀ᵐ q ∂ν, P q := by
  let S : Set E := {p | (∃ u, (u, p) ∈ m ∧ ψ p = Ψ (u, p)) ∧
    (∀ u, (u, p) ∈ m → P (Ψ (u, p)))}
  have hS : ∀ᵐ p ∂μ, p ∈ S := by
    filter_upwards [hψm, h] with p hp1 hp2
    exact ⟨hp1, hp2⟩
  obtain ⟨X, hXmeas, hXsub, hXcompl⟩ := exists_measurable_subset_ae hS
  have hCexists : ∀ j : ℕ, ∃ C : Set E, C ⊆ X ∧ IsCompact C ∧
      μ (X \ C) < ((j + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    intro j
    exact hXmeas.exists_isCompact_sdiff_lt (measure_ne_top μ X)
      (by simp : ((j + 1 : ℕ) : ℝ≥0∞)⁻¹ ≠ 0)
  let C : ℕ → Set E := fun j => Classical.choose (hCexists j)
  have hCsub : ∀ j, C j ⊆ X := fun j => (Classical.choose_spec (hCexists j)).1
  have hCcomp : ∀ j, IsCompact (C j) := fun j => (Classical.choose_spec (hCexists j)).2.1
  have hCmeas : ∀ j, μ (X \ C j) < ((j + 1 : ℕ) : ℝ≥0∞)⁻¹ :=
    fun j => (Classical.choose_spec (hCexists j)).2.2
  have hCcompl : ∀ j, μ (C j)ᶜ = μ (X \ C j) := by
    intro j
    refine measure_congr ?_
    filter_upwards [show ∀ᵐ p ∂μ, p ∈ X from by rwa [ae_iff]] with p hpX
    apply propext
    constructor
    · intro hp
      exact ⟨hpX, hp⟩
    · rintro ⟨_, hp⟩
      exact hp
  let J : ℕ → Set F := fun j => Ψ '' (m ∩ (univ ×ˢ C j))
  have hJclosed : ∀ j, IsClosed (J j) := by
    intro j
    have hcomp : IsCompact (univ ×ˢ C j : Set (K × E)) :=
      isCompact_univ.prod (hCcomp j)
    exact (hcomp.inter_left hm |>.image hΨ).isClosed
  let U : Set F := ⋃ j, J j
  have hUmeas : MeasurableSet U :=
    MeasurableSet.iUnion fun j => (hJclosed j).measurableSet
  have hmap_le : ∀ j : ℕ, (μ.map ψ : Measure F) Uᶜ ≤ ((j + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    intro j
    rw [Measure.map_apply hψ hUmeas.compl]
    have hsub : ψ ⁻¹' Uᶜ ⊆ (C j)ᶜ := by
      intro p hp
      by_contra hpC
      simp only [mem_compl_iff, not_not] at hpC
      have hpX : p ∈ X := hCsub j hpC
      have hpS : p ∈ S := hXsub hpX
      obtain ⟨u, hum, hval⟩ := hpS.1
      have hmem : Ψ (u, p) ∈ J j := by
        refine ⟨(u, p), ⟨hum, ?_⟩, rfl⟩
        exact ⟨mem_univ u, hpC⟩
      have hpU : ψ p ∈ U := by
        rw [hval]
        exact mem_iUnion.mpr ⟨j, hmem⟩
      exact hp hpU
    calc μ (ψ ⁻¹' Uᶜ) ≤ μ (C j)ᶜ := measure_mono hsub
      _ = μ (X \ C j) := hCcompl j
      _ ≤ ((j + 1 : ℕ) : ℝ≥0∞)⁻¹ := (hCmeas j).le
  have hmapU0 : (μ.map ψ : Measure F) Uᶜ = 0 := by
    apply le_antisymm _ zero_le
    have hlim : Tendsto (fun j : ℕ => ((j + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
      ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    exact ge_of_tendsto hlim (Eventually.of_forall hmap_le)
  have hνU : ν Uᶜ = 0 := hν hmapU0
  rw [ae_iff]
  refine measure_mono_null ?_ hνU
  intro q hq hqU
  rw [mem_iUnion] at hqU
  obtain ⟨j, hqJ⟩ := hqU
  change q ∈ Ψ '' (m ∩ (univ ×ˢ C j)) at hqJ
  obtain ⟨⟨u, p⟩, ⟨hump, hpC⟩, rfl⟩ := hqJ
  have hpS : p ∈ S := hXsub (hCsub j hpC.2)
  exact hq (hpS.2 u hump)

end BrownianMap

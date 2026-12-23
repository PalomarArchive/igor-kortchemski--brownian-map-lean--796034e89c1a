/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Mapping theorem along sequences

A mapping theorem for weak convergence of probability measures, with the continuity
hypothesis formulated along subsequences of random variables.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace BrownianMap

private lemma mem_preimage_of_mem_iInter_closure {Ω : ℕ → Type*} {E F : Type*}
    [PseudoMetricSpace E] [PseudoMetricSpace F]
    {X : ∀ n, Ω n → E} {Y : ∀ n, Ω n → F}
    {x : E} {g : E → F} {C : Set F} (hC : IsClosed C)
    (hx : ∀ m : ℕ, x ∈ closure (⋃ n ≥ m, X n '' {ω | Y n ω ∈ C}))
    (hXY : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ ω : ∀ k, Ω (φ k),
      Tendsto (fun k => X (φ k) (ω k)) atTop (𝓝 x) →
        Tendsto (fun k => Y (φ k) (ω k)) atTop (𝓝 (g x))) :
    g x ∈ C := by
  have hfreq : ∀ k : ℕ, ∃ᶠ n in atTop,
      ∃ ω : Ω n, Y n ω ∈ C ∧ dist (X n ω) x < 1 / (k + 1 : ℝ) := by
    intro k
    rw [frequently_atTop]
    intro m
    obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1 (hx m)
      (1 / (k + 1 : ℝ)) (by positivity)
    simp only [Set.mem_iUnion] at hy
    obtain ⟨n, hn, ω, hω, rfl⟩ := hy
    exact ⟨n, hn, ω, hω, by simpa [dist_comm] using hxy⟩
  obtain ⟨φ, hφ, hφprop⟩ := extraction_forall_of_frequently hfreq
  choose ω hωC hωdist using hφprop
  have hxlim : Tendsto (fun k => X (φ k) (ω k)) atTop (𝓝 x) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ (hωdist k).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  exact hC.mem_of_tendsto (hXY φ hφ ω hxlim) (Eventually.of_forall hωC)

/-- **Mapping theorem along sequences.** Let `X n` and `Y n` be random variables on the same
probability space, for each `n`, and let the law of `X n` converge to `μ`. Suppose that for
`μ`-almost every `x`, whenever values `X (φ k) (ω k)` along a sequence of indices tend to `x`,
the values `Y (φ k) (ω k)` tend to `g x`. Then the law of `Y n` converges to the image of `μ`
under `g`. -/
theorem tendsto_map_of_forall_tendsto {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {E F : Type*}
    [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [PseudoMetricSpace F] [MeasurableSpace F] [BorelSpace F]
    {P : ∀ n, ProbabilityMeasure (Ω n)} {X : ∀ n, Ω n → E} (hX : ∀ n, Measurable (X n))
    {Y : ∀ n, Ω n → F} (hY : ∀ n, Measurable (Y n)) {μ : ProbabilityMeasure E}
    (h : Tendsto (fun n => (P n).map (X n)) atTop (𝓝 μ)) {g : E → F} (hg : Measurable g)
    (hXY : ∀ᵐ x ∂(μ : Measure E), ∀ φ : ℕ → ℕ, StrictMono φ →
      ∀ ω : ∀ k, Ω (φ k), Tendsto (fun k => X (φ k) (ω k)) atTop (𝓝 x) →
        Tendsto (fun k => Y (φ k) (ω k)) atTop (𝓝 (g x))) :
    Tendsto (fun n => (P n).map (Y n)) atTop (𝓝 (μ.map g)) := by
  refine tendsto_of_forall_isClosed_limsup_le' ?_
  intro C hC
  simp_rw [ProbabilityMeasure.map_apply' _ (hY _).aemeasurable hC.measurableSet]
  rw [ProbabilityMeasure.map_apply' _ hg.aemeasurable hC.measurableSet]
  let K : ℕ → Set E := fun m ↦ closure (⋃ n ≥ m, X n '' {ω | Y n ω ∈ C})
  have hKanti : Antitone K := by
    intro m₁ m₂ hm
    apply closure_mono
    exact Set.iUnion_mono fun n ↦ Set.iUnion_mono' fun hn ↦
      ⟨hm.trans hn, Set.Subset.rfl⟩
  have hpre (m : ℕ) : ∀ᶠ n in atTop,
      (P n : Measure (Ω n)) (Y n ⁻¹' C) ≤ ((P n).map (X n) : Measure E) (K m) := by
    filter_upwards [eventually_ge_atTop m] with n hn
    rw [ProbabilityMeasure.map_apply' _ (hX n).aemeasurable isClosed_closure.measurableSet]
    apply measure_mono
    intro ω hω
    apply subset_closure
    simp only [Set.mem_iUnion]
    exact ⟨n, hn, ω, hω, rfl⟩
  have hlim (m : ℕ) :
      limsup (fun n ↦ (P n : Measure (Ω n)) (Y n ⁻¹' C)) atTop ≤ (μ : Measure E) (K m) :=
    (Filter.limsup_le_limsup (hpre m)).trans
      (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h isClosed_closure)
  have hlim_inter : limsup (fun n ↦ (P n : Measure (Ω n)) (Y n ⁻¹' C)) atTop ≤
      (μ : Measure E) (⋂ m, K m) := by
    rw [hKanti.measure_iInter (fun _ ↦ isClosed_closure.nullMeasurableSet)
      ⟨0, measure_ne_top _ _⟩]
    exact le_iInf hlim
  refine hlim_inter.trans (measure_mono_ae ?_)
  filter_upwards [hXY] with x hx
  intro hxK
  exact mem_preimage_of_mem_iInter_closure hC (fun m ↦ Set.mem_iInter.1 hxK m) hx

end BrownianMap

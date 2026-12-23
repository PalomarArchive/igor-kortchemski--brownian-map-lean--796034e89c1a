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
# Integral comparisons under convergence in law

If the integrals of nonnegative functions for two sequences of laws satisfy a linear bound, or a
bound by the square root of the integral of the square, then so do those for their limits.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace BrownianMap

variable {F : Type*} [MetricSpace F] [MeasurableSpace F] [BorelSpace F]

/-- A linear bound between the integrals for two sequences of laws passes to their
limits. -/
theorem lintegral_le_mul_of_tendsto {Q R : ℕ → ProbabilityMeasure F}
    {ν ρ : ProbabilityMeasure F} (hQ : Tendsto Q atTop (𝓝 ν))
    (hR : Tendsto R atTop (𝓝 ρ)) {a : ℝ≥0∞} (ha : a ≠ ∞)
    (h : ∀ᶠ k in atTop, ∀ f : F → ℝ≥0∞, Measurable f →
      ∫⁻ x, f x ∂(R k : Measure F) ≤ a * ∫⁻ x, f x ∂(Q k : Measure F))
    (f : F → ℝ≥0∞) :
    ∫⁻ x, f x ∂(ρ : Measure F) ≤ a * ∫⁻ x, f x ∂(ν : Measure F) := by
  have hclosed : ∀ A : Set F, IsClosed A →
      (ρ : Measure F) A ≤ a * (ν : Measure F) A := by
    intro A hA
    have hthick : ∀ δ : ℝ, 0 < δ →
        (ρ : Measure F) A ≤ a * (ν : Measure F) (Metric.cthickening δ A) := by
      intro δ hδ
      have h1 : (ρ : Measure F) A ≤ (ρ : Measure F) (Metric.thickening δ A) :=
        measure_mono (Metric.self_subset_thickening hδ A)
      have h2 : (ρ : Measure F) (Metric.thickening δ A) ≤
          atTop.liminf (fun k => (R k : Measure F) (Metric.thickening δ A)) :=
        ProbabilityMeasure.le_liminf_measure_open_of_tendsto hR Metric.isOpen_thickening
      have h3 : atTop.liminf (fun k => (R k : Measure F) (Metric.thickening δ A)) ≤
          atTop.limsup (fun k => a * (Q k : Measure F) (Metric.cthickening δ A)) := by
        refine liminf_le_limsup_of_frequently_le ?_
        have hev : ∀ᶠ k in atTop,
            (R k : Measure F) (Metric.thickening δ A) ≤
              a * (Q k : Measure F) (Metric.cthickening δ A) := by
          filter_upwards [h] with k hk
          have hs : MeasurableSet (Metric.cthickening δ A) :=
            Metric.isClosed_cthickening.measurableSet
          have hmeas : Measurable ((Metric.cthickening δ A).indicator (1 : F → ℝ≥0∞)) :=
            measurable_const.indicator hs
          have hk' := hk _ hmeas
          simp only [lintegral_indicator_one hs] at hk'
          calc (R k : Measure F) (Metric.thickening δ A)
              ≤ (R k : Measure F) (Metric.cthickening δ A) :=
                measure_mono (Metric.thickening_subset_cthickening δ A)
            _ ≤ a * (Q k : Measure F) (Metric.cthickening δ A) := hk'
        exact hev.frequently
      have h4 : atTop.limsup (fun k => a * (Q k : Measure F) (Metric.cthickening δ A)) ≤
          a * (ν : Measure F) (Metric.cthickening δ A) := by
        rw [ENNReal.limsup_const_mul_of_ne_top ha]
        gcongr
        exact ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hQ
          Metric.isClosed_cthickening
      exact h1.trans (h2.trans (h3.trans h4))
    have hfin : ∃ R > 0, (ν : Measure F) (Metric.cthickening R A) ≠ ∞ :=
      ⟨1, one_pos, measure_ne_top _ _⟩
    have htend : Tendsto (fun δ : ℝ => a * (ν : Measure F) (Metric.cthickening δ A))
        (𝓝[>] 0) (𝓝 (a * (ν : Measure F) A)) := by
      have h0 := (tendsto_measure_cthickening_of_isClosed hfin hA).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      exact (ENNReal.continuous_const_mul ha).tendsto _ |>.comp h0
    refine le_of_tendsto_of_tendsto tendsto_const_nhds htend ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact hthick δ hδ
  have hmeas_bound : ∀ B : Set F, MeasurableSet B →
      (ρ : Measure F) B ≤ a * (ν : Measure F) B := by
    intro B hB
    rw [hB.measure_eq_iSup_isClosed_of_ne_top (measure_ne_top _ _)]
    refine iSup_le fun K => iSup_le fun hKB => iSup_le fun hK => ?_
    calc (ρ : Measure F) K ≤ a * (ν : Measure F) K := hclosed K hK
      _ ≤ a * (ν : Measure F) B := by
        gcongr
  have hle : (ρ : Measure F) ≤ a • (ν : Measure F) := by
    refine Measure.le_iff.mpr ?_
    intro B hB
    rw [Measure.smul_apply, smul_eq_mul]
    exact hmeas_bound B hB
  calc ∫⁻ x, f x ∂(ρ : Measure F)
      ≤ ∫⁻ x, f x ∂(a • (ν : Measure F)) := lintegral_mono' hle le_rfl
    _ = a * ∫⁻ x, f x ∂(ν : Measure F) := by
        rw [lintegral_smul_measure, smul_eq_mul]

private lemma eLpNorm_one_coe_nnreal (g : F →ᵇ ℝ≥0) (m : Measure F) :
    eLpNorm (fun x => (g x : ℝ)) 1 m = ∫⁻ x, (g x : ℝ≥0∞) ∂m := by
  have hcont : Continuous (fun x => (g x : ℝ)) :=
    continuous_subtype_val.comp g.continuous
  rw [eLpNorm_one_eq_lintegral_enorm hcont.stronglyMeasurable.aestronglyMeasurable]
  congr 1
  ext x
  rw [Real.enorm_eq_ofReal (NNReal.coe_nonneg (g x)), ENNReal.ofReal_coe_nnreal]

private lemma eLpNorm_two_coe_nnreal (g : F →ᵇ ℝ≥0) (m : Measure F) :
    eLpNorm (fun x => (g x : ℝ)) 2 m =
      (∫⁻ x, (g x : ℝ≥0∞) ^ 2 ∂m) ^ (1 / 2 : ℝ) := by
  have hcont : Continuous (fun x => (g x : ℝ)) :=
    continuous_subtype_val.comp g.continuous
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
    hcont.stronglyMeasurable.aestronglyMeasurable]
  norm_num

private lemma test_bound {Q R : ℕ → ProbabilityMeasure F}
    {ν ρ : ProbabilityMeasure F} (hQ : Tendsto Q atTop (𝓝 ν))
    (hR : Tendsto R atTop (𝓝 ρ)) {a : ℝ≥0∞} (ha : a ≠ ∞)
    (h : ∀ᶠ k in atTop, ∀ f : F → ℝ≥0∞, Measurable f →
      ∫⁻ x, f x ∂(Q k : Measure F) ≤
        a * (∫⁻ x, f x ^ 2 ∂(R k : Measure F)) ^ (1 / 2 : ℝ))
    (g : F →ᵇ ℝ≥0) :
    ∫⁻ x, (g x : ℝ≥0∞) ∂(ν : Measure F) ≤
      a * (∫⁻ x, (g x : ℝ≥0∞) ^ 2 ∂(ρ : Measure F)) ^ (1 / 2 : ℝ) := by
  have hφmeas : Measurable (fun x : F => (g x : ℝ≥0∞)) :=
    ENNReal.continuous_coe.measurable.comp g.continuous.measurable
  have hA := ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp hQ g
  have hB := ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp hR (g ^ 2)
  have hB' : Tendsto (fun k => ∫⁻ x, (g x : ℝ≥0∞) ^ 2 ∂(R k : Measure F))
      atTop (𝓝 (∫⁻ x, (g x : ℝ≥0∞) ^ 2 ∂(ρ : Measure F))) := by
    simpa only [ENNReal.coe_pow, BoundedContinuousFunction.pow_apply] using hB
  have hsqrt : Tendsto (fun k => (∫⁻ x, (g x : ℝ≥0∞) ^ 2 ∂(R k : Measure F)) ^ (1 / 2 : ℝ))
      atTop (𝓝 ((∫⁻ x, (g x : ℝ≥0∞) ^ 2 ∂(ρ : Measure F)) ^ (1 / 2 : ℝ))) :=
    (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto _ |>.comp hB'
  have hRHS : Tendsto (fun k => a * (∫⁻ x, (g x : ℝ≥0∞) ^ 2 ∂(R k : Measure F)) ^ (1 / 2 : ℝ))
      atTop (𝓝 (a * (∫⁻ x, (g x : ℝ≥0∞) ^ 2 ∂(ρ : Measure F)) ^ (1 / 2 : ℝ))) := by
    have h := (ENNReal.continuous_const_mul ha).tendsto
      ((∫⁻ x, (g x : ℝ≥0∞) ^ 2 ∂(ρ : Measure F)) ^ (1 / 2 : ℝ))
    exact h.comp hsqrt
  refine le_of_tendsto_of_tendsto hA hRHS ?_
  filter_upwards [h] with k hk
  simpa only [ENNReal.coe_pow, BoundedContinuousFunction.pow_apply] using hk _ hφmeas

private lemma bounded_bound {Q R : ℕ → ProbabilityMeasure F}
    {ν ρ : ProbabilityMeasure F} (hQ : Tendsto Q atTop (𝓝 ν))
    (hR : Tendsto R atTop (𝓝 ρ)) {a : ℝ≥0∞} (ha : a ≠ ∞)
    (h : ∀ᶠ k in atTop, ∀ f : F → ℝ≥0∞, Measurable f →
      ∫⁻ x, f x ∂(Q k : Measure F) ≤
        a * (∫⁻ x, f x ^ 2 ∂(R k : Measure F)) ^ (1 / 2 : ℝ))
    {f : F → ℝ≥0∞} (hf : Measurable f) {B : ℝ≥0∞} (hB : B ≠ ∞)
    (hfB : f ≤ fun _ => B) :
    ∫⁻ x, f x ∂(ν : Measure F) ≤
      a * (∫⁻ x, f x ^ 2 ∂(ρ : Measure F)) ^ (1 / 2 : ℝ) := by
  let lam : Measure F := (ν : Measure F) + (ρ : Measure F)
  have : IsFiniteMeasure lam := inferInstance
  let φ : F → ℝ := fun x => (f x).toReal
  have hφ_nonneg : ∀ x, 0 ≤ φ x := fun x => ENNReal.toReal_nonneg
  have hφ_meas : Measurable φ := ENNReal.measurable_toReal.comp hf
  have hφ_bound : ∀ x, φ x ≤ B.toReal := fun x =>
    ENNReal.toReal_mono hB (hfB x)
  have hφ_memLp : MemLp φ 2 lam :=
    MemLp.of_bound hφ_meas.aestronglyMeasurable B.toReal
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hφ_nonneg x)]
        exact hφ_bound x)
  have hgexists : ∀ j : ℕ, ∃ g : F →ᵇ ℝ,
      eLpNorm (φ - (g : F → ℝ)) 2 lam ≤ ((j + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    intro j
    have hp : (2 : ℝ≥0∞) ≠ ∞ := by simp
    have hε : ((j + 1 : ℕ) : ℝ≥0∞)⁻¹ ≠ 0 := by simp
    obtain ⟨g, hg, _⟩ := hφ_memLp.exists_boundedContinuous_eLpNorm_sub_le hp hε
    exact ⟨g, hg⟩
  let g : ℕ → F →ᵇ ℝ := fun j => Classical.choose (hgexists j)
  have hg : ∀ j, eLpNorm (φ - (g j : F → ℝ)) 2 lam ≤ ((j + 1 : ℕ) : ℝ≥0∞)⁻¹ :=
    fun j => Classical.choose_spec (hgexists j)
  let g' : ℕ → F →ᵇ ℝ≥0 := fun j => (g j).nnnorm
  let G : ℕ → F → ℝ := fun j x => (g' j x : ℝ)
  have hG_abs : ∀ j x, G j x = |g j x| := by
    intro j x
    change ((‖g j x‖₊ : ℝ≥0) : ℝ) = |g j x|
    rw [coe_nnnorm, Real.norm_eq_abs]
  have hδlam : ∀ j, eLpNorm (φ - G j) 2 lam ≤ eLpNorm (φ - (g j : F → ℝ)) 2 lam := by
    intro j
    refine eLpNorm_mono_ae ?_ ?_
    · exact (hφ_meas.sub
        (continuous_subtype_val.comp (g' j).continuous).measurable).aestronglyMeasurable
    · filter_upwards with x
      have hφx := hφ_nonneg x
      change |φ x - G j x| ≤ |φ x - (g j : F → ℝ) x|
      rw [hG_abs j x]
      have h := abs_abs_sub_abs_le_abs_sub (φ x) (g j x)
      rwa [abs_of_nonneg hφx] at h
  let d : ℕ → ℝ≥0∞ := fun j => eLpNorm (φ - G j) 2 lam
  have hd_le : ∀ j, d j ≤ ((j + 1 : ℕ) : ℝ≥0∞)⁻¹ :=
    fun j => (hδlam j).trans (hg j)
  have hε_tend : Tendsto (fun j : ℕ => ((j + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
    ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
  have hd_tend : Tendsto d atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε_tend
      (fun j => zero_le) hd_le
  have hstep : ∀ j, eLpNorm φ 1 (ν : Measure F) ≤
      a * (eLpNorm φ 2 (ρ : Measure F) + d j) + d j := by
    intro j
    have h1 : eLpNorm φ 1 (ν : Measure F) ≤
        eLpNorm (G j) 1 (ν : Measure F) + eLpNorm (φ - G j) 1 (ν : Measure F) := by
      have hsum : G j + (φ - G j) = φ := by
        ext x
        change G j x + (φ x - G j x) = φ x
        ring
      have hadd := eLpNorm_add_le (μ := (ν : Measure F)) (p := (1 : ℝ≥0∞))
        (f := G j) (g := φ - G j) (by norm_num)
      rwa [hsum] at hadd
    have htest_j : eLpNorm (G j) 1 (ν : Measure F) ≤
        a * eLpNorm (G j) 2 (ρ : Measure F) := by
      have htb := test_bound hQ hR ha h (g' j)
      rw [← eLpNorm_one_coe_nnreal (g' j) (ν : Measure F),
        ← eLpNorm_two_coe_nnreal (g' j) (ρ : Measure F)] at htb
      simpa [G] using htb
    have h2 : eLpNorm (G j) 2 (ρ : Measure F) ≤
        eLpNorm φ 2 (ρ : Measure F) + eLpNorm (φ - G j) 2 (ρ : Measure F) := by
      have hsum : φ + (G j - φ) = G j := by
        ext x
        change φ x + (G j x - φ x) = G j x
        ring
      have hadd := eLpNorm_add_le (μ := (ρ : Measure F)) (p := (2 : ℝ≥0∞))
        (f := φ) (g := G j - φ) (by norm_num)
      rw [hsum] at hadd
      have hneg : G j - φ = -(φ - G j) := by
        ext x
        change G j x - φ x = -(φ x - G j x)
        ring
      rw [hneg, eLpNorm_neg] at hadd
      exact hadd
    have h3 : eLpNorm (φ - G j) 1 (ν : Measure F) ≤ d j := by
      calc eLpNorm (φ - G j) 1 (ν : Measure F)
          ≤ eLpNorm (φ - G j) 2 (ν : Measure F) :=
            eLpNorm_le_eLpNorm_of_exponent_le (μ := (ν : Measure F)) (by norm_num)
        _ ≤ eLpNorm (φ - G j) 2 lam :=
            eLpNorm_mono_measure (φ - G j)
              (show (ν : Measure F) ≤ lam from Measure.le_add_right le_rfl)
    have h4 : eLpNorm (φ - G j) 2 (ρ : Measure F) ≤ d j :=
      eLpNorm_mono_measure (φ - G j)
        (show (ρ : Measure F) ≤ lam from Measure.le_add_left le_rfl)
    calc eLpNorm φ 1 (ν : Measure F)
        ≤ eLpNorm (G j) 1 (ν : Measure F) + eLpNorm (φ - G j) 1 (ν : Measure F) := h1
      _ ≤ a * eLpNorm (G j) 2 (ρ : Measure F) + d j := add_le_add htest_j h3
      _ ≤ a * (eLpNorm φ 2 (ρ : Measure F) + d j) + d j := by
          gcongr
          exact h2.trans (add_le_add_right h4 _)
  have hfinal : eLpNorm φ 1 (ν : Measure F) ≤ a * eLpNorm φ 2 (ρ : Measure F) := by
    have hRHS_tend : Tendsto (fun j => a * (eLpNorm φ 2 (ρ : Measure F) + d j) + d j)
        atTop (𝓝 (a * eLpNorm φ 2 (ρ : Measure F))) := by
      have hadd : Tendsto (fun j => eLpNorm φ 2 (ρ : Measure F) + d j) atTop
          (𝓝 (eLpNorm φ 2 (ρ : Measure F) + 0)) := tendsto_const_nhds.add hd_tend
      have hmul : Tendsto (fun j => a * (eLpNorm φ 2 (ρ : Measure F) + d j)) atTop
          (𝓝 (a * (eLpNorm φ 2 (ρ : Measure F) + 0))) :=
        (ENNReal.continuous_const_mul ha).tendsto _ |>.comp hadd
      have htot := hmul.add hd_tend
      simpa using htot
    exact ge_of_tendsto hRHS_tend (Eventually.of_forall hstep)
  have hf_eq : ∀ x, f x = ENNReal.ofReal (φ x) := fun x =>
    (ENNReal.ofReal_toReal (ne_top_of_le_ne_top hB (hfB x))).symm
  have hν_int : ∫⁻ x, f x ∂(ν : Measure F) = eLpNorm φ 1 (ν : Measure F) := by
    rw [eLpNorm_one_eq_lintegral_enorm hφ_meas.aestronglyMeasurable]
    exact lintegral_congr fun x => by
      rw [hf_eq x, ← Real.enorm_eq_ofReal (hφ_nonneg x)]
  have hρ_int : eLpNorm φ 2 (ρ : Measure F) =
      (∫⁻ x, f x ^ 2 ∂(ρ : Measure F)) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
      hφ_meas.aestronglyMeasurable]
    congr 1
    exact lintegral_congr fun x => by
      rw [hf_eq x, ← Real.enorm_eq_ofReal (hφ_nonneg x)]
      norm_num
  calc ∫⁻ x, f x ∂(ν : Measure F)
      = eLpNorm φ 1 (ν : Measure F) := hν_int
    _ ≤ a * eLpNorm φ 2 (ρ : Measure F) := hfinal
    _ = a * (∫⁻ x, f x ^ 2 ∂(ρ : Measure F)) ^ (1 / 2 : ℝ) := by rw [hρ_int]

private lemma iSup_min_natCast (y : ℝ≥0∞) :
    (⨆ n : ℕ, min y (n : ℝ≥0∞)) = y := by
  apply le_antisymm
  · exact iSup_le fun n => min_le_left _ _
  · by_cases hy : y = ⊤
    · rw [hy]
      have htop : (⨆ n : ℕ, (n : ℝ≥0∞)) = ⊤ :=
        iSup_eq_top.mpr fun b hb =>
          (ENNReal.tendsto_nat_nhds_top.eventually (Ioi_mem_nhds hb)).exists
      rw [show (fun n : ℕ => min (⊤ : ℝ≥0∞) (n : ℝ≥0∞)) = fun n : ℕ => (n : ℝ≥0∞) by
        ext n
        simp, htop]
    · have hlt : y < ⊤ := lt_top_iff_ne_top.mpr hy
      obtain ⟨n, hn⟩ : ∃ n : ℕ, y < (n : ℝ≥0∞) :=
        (ENNReal.tendsto_nat_nhds_top.eventually (Ioi_mem_nhds hlt)).exists
      have hmin : min y (n : ℝ≥0∞) = y := min_eq_left hn.le
      have hle := le_iSup (fun m : ℕ => min y (m : ℝ≥0∞)) n
      rwa [hmin] at hle

/-- A bound of the integrals by the square root of the integrals of the square,
for two sequences of laws, passes to their limits. -/
theorem lintegral_le_mul_sqrt_of_tendsto {Q R : ℕ → ProbabilityMeasure F}
    {ν ρ : ProbabilityMeasure F} (hQ : Tendsto Q atTop (𝓝 ν))
    (hR : Tendsto R atTop (𝓝 ρ)) {a : ℝ≥0∞} (ha : a ≠ ∞)
    (h : ∀ᶠ k in atTop, ∀ f : F → ℝ≥0∞, Measurable f →
      ∫⁻ x, f x ∂(Q k : Measure F) ≤
        a * (∫⁻ x, f x ^ 2 ∂(R k : Measure F)) ^ (1 / 2 : ℝ))
    {f : F → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂(ν : Measure F) ≤
      a * (∫⁻ x, f x ^ 2 ∂(ρ : Measure F)) ^ (1 / 2 : ℝ) := by
  let fn : ℕ → F → ℝ≥0∞ := fun n x => min (f x) (n : ℝ≥0∞)
  have hfn_meas : ∀ n, Measurable (fn n) := fun n => hf.min measurable_const
  have hfn_bdd : ∀ n, fn n ≤ fun _ => (n : ℝ≥0∞) := fun n x => min_le_right _ _
  have hbound : ∀ n, ∫⁻ x, fn n x ∂(ν : Measure F) ≤
      a * (∫⁻ x, fn n x ^ 2 ∂(ρ : Measure F)) ^ (1 / 2 : ℝ) :=
    fun n => bounded_bound hQ hR ha h (hfn_meas n) (by simp) (hfn_bdd n)
  have hmono : Monotone fn := by
    intro m n hmn x
    exact min_le_min_left (f x) (Nat.cast_le.mpr hmn)
  have hsup : (fun x => ⨆ n, fn n x) = f := by
    ext x
    exact iSup_min_natCast (f x)
  have hleft : ∫⁻ x, f x ∂(ν : Measure F) =
      ⨆ n, ∫⁻ x, fn n x ∂(ν : Measure F) := by
    rw [← hsup]
    exact lintegral_iSup hfn_meas hmono
  have hsq : ∀ n, (∫⁻ x, fn n x ^ 2 ∂(ρ : Measure F)) ≤
      ∫⁻ x, f x ^ 2 ∂(ρ : Measure F) := by
    intro n
    refine lintegral_mono fun x => ?_
    exact pow_le_pow_left' (min_le_left (f x) (n : ℝ≥0∞)) 2
  have hrhs_le : ∀ n, a * (∫⁻ x, fn n x ^ 2 ∂(ρ : Measure F)) ^ (1 / 2 : ℝ) ≤
      a * (∫⁻ x, f x ^ 2 ∂(ρ : Measure F)) ^ (1 / 2 : ℝ) := by
    intro n
    exact mul_le_mul_right (ENNReal.rpow_le_rpow (hsq n) (by norm_num)) a
  calc ∫⁻ x, f x ∂(ν : Measure F)
      = ⨆ n, ∫⁻ x, fn n x ∂(ν : Measure F) := hleft
    _ ≤ a * (∫⁻ x, f x ^ 2 ∂(ρ : Measure F)) ^ (1 / 2 : ℝ) := by
        refine iSup_le fun n => ?_
        exact (hbound n).trans (hrhs_le n)

end BrownianMap

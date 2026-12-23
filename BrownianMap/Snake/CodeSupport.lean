/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Snake.CodeLimit
public import BrownianMap.Probability.GaussianSupport
public import BrownianMap.Probability.ExcursionSupport

/-!
# Codes in the support of a limit of rescaled codes

The support of a limit of the rescaled codes of uniform trees contains every pair consisting of
a nonnegative continuous path vanishing at both endpoints and a finite linear combination of its
interval-minimum functions.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory BGW.ContinuumTrees
open scoped unitInterval ENNReal

namespace BrownianMap

private lemma abs_intervalMin_sub_le_dist (e f : C(I, ℝ)) (s t : I) :
    |Coding.intervalMin e s t - Coding.intervalMin f s t| ≤ dist e f := by
  have h1 : Coding.intervalMin f s t - dist e f ≤ Coding.intervalMin e s t := by
    refine Coding.le_intervalMin e s t ?_
    intro r hr
    have hmin := Coding.intervalMin_le f s t hr
    have hdist := ContinuousMap.dist_apply_le_dist (f := e) (g := f) r
    rw [Real.dist_eq] at hdist
    have hle : f r - e r ≤ dist e f := by linarith [abs_le.mp hdist]
    linarith
  have h2 : Coding.intervalMin e s t - dist e f ≤ Coding.intervalMin f s t := by
    refine Coding.le_intervalMin f s t ?_
    intro r hr
    have hmin := Coding.intervalMin_le e s t hr
    have hdist := ContinuousMap.dist_apply_le_dist (f := f) (g := e) r
    rw [Real.dist_eq] at hdist
    have hle : e r - f r ≤ dist f e := by linarith [abs_le.mp hdist]
    have hcomm : dist f e = dist e f := dist_comm _ _
    linarith
  rw [abs_le]
  constructor <;> linarith

/-- **Codes in the support of a limit.** The support of a limit of the rescaled codes of uniform
trees contains every pair made of a nonnegative path `e` that vanishes at both ends and of a finite
linear combination `z` of the functions `t ↦ min_{[u, t]} e`. -/
theorem IsScaledCodeLimit.mk_mem_support {μ : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))}
    (hμ : IsScaledCodeLimit μ) {e z : C(I, ℝ)} (h0 : e 0 = 0) (h1 : e 1 = 0)
    (he : ∀ t, 0 ≤ e t) (s : Finset I) (a : I → ℝ)
    (hz : ∀ t, z t = ∑ u ∈ s, a u * Coding.intervalMin e u t) :
    (e, z) ∈ (μ : Measure (C(I, ℝ) × C(I, ℝ))).support := by
  let m : Measure (C(I, ℝ) × C(I, ℝ)) := μ
  let κ : Kernel (C(I, ℝ)) (C(I, ℝ)) := m.condKernel
  let F : C(I, ℝ) → C(I, ℝ) := fun g =>
    { toFun := fun t => ∑ u ∈ s, a u * Coding.intervalMin g u t
      continuous_toFun := by
        refine continuous_finsetSum s fun u _ => ?_
        exact continuous_const.mul
          ((Coding.continuous_intervalMin g).comp (continuous_const.prodMk continuous_id)) }
  have hFe : F e = z := by
    ext t
    exact (hz t).symm
  let S : ℝ := ∑ u ∈ s, |a u|
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun u _ => abs_nonneg (a u)
  have hFdist_le (g : C(I, ℝ)) : dist (F g) (F e) ≤ S * dist g e := by
    refine (ContinuousMap.dist_le (mul_nonneg hS0 dist_nonneg)).2 fun t => ?_
    rw [Real.dist_eq]
    have hpt : |(F g) t - (F e) t| =
        |∑ u ∈ s, a u * (Coding.intervalMin g u t - Coding.intervalMin e u t)| := by
      congr 1
      simp only [F, ContinuousMap.coe_mk, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro u _
      ring
    rw [hpt]
    calc
      |∑ u ∈ s, a u * (Coding.intervalMin g u t - Coding.intervalMin e u t)|
          ≤ ∑ u ∈ s, |a u * (Coding.intervalMin g u t - Coding.intervalMin e u t)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ u ∈ s, |a u| * |Coding.intervalMin g u t - Coding.intervalMin e u t| := by
            apply Finset.sum_congr rfl
            intro u _
            rw [abs_mul]
      _ ≤ ∑ u ∈ s, |a u| * dist g e := by
            refine Finset.sum_le_sum fun u _ => ?_
            exact mul_le_mul_of_nonneg_left (abs_intervalMin_sub_le_dist g e u t)
              (abs_nonneg _)
      _ = S * dist g e := by rw [← Finset.sum_mul]
  have hGae : ∀ᵐ g ∂m.fst,
      IsGaussianProcess (fun (t : I) (z : C(I, ℝ)) => z t) (κ g) ∧
        (∀ t, ∫ z, z t ∂κ g = 0) ∧
          ∀ u t, ∫ z, z u * z t ∂κ g = Coding.intervalMin g u t := by
    simpa only [m, κ] using hμ.ae_isGaussianProcess_condKernel
  let G : Set C(I, ℝ) := {g |
      IsGaussianProcess (fun (t : I) (z : C(I, ℝ)) => z t) (κ g) ∧
        (∀ t, ∫ z, z t ∂κ g = 0) ∧
          ∀ u t, ∫ z, z u * z t ∂κ g = Coding.intervalMin g u t}
  have hGcompl : m.fst Gᶜ = 0 := by
    have h := hGae
    rw [ae_iff] at h
    exact h
  have hfst : m.fst = (StandardBrownianExcursion.law : Measure C(I, ℝ)) := by
    rw [Measure.fst, ← ProbabilityMeasure.toMeasure_map, hμ.map_fst]
  have he_supp : e ∈ (StandardBrownianExcursion.law : Measure C(I, ℝ)).support := by
    rw [support_excursion_law]
    exact ⟨h0, h1, he⟩
  refine (Measure.mem_support_iff_forall (μ := m) (e, z)).2 fun U hU => ?_
  obtain ⟨r, hr, hUsub⟩ := Metric.mem_nhds_iff.mp hU
  let δ : ℝ := r / (2 * (S + 1))
  have hδpos : 0 < δ := by positivity
  have hδ_le_half : δ ≤ r / 2 := by
    dsimp [δ]
    have hden : (2 : ℝ) ≤ 2 * (S + 1) := by linarith
    exact div_le_div_of_nonneg_left hr.le (by positivity : (0 : ℝ) < 2) hden
  have hδ_lt_r : δ < r := lt_of_le_of_lt hδ_le_half (by linarith)
  have hSδ : S * δ < r / 2 := by
    have hlt : S / (S + 1) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    calc
      S * δ = (r / 2) * (S / (S + 1)) := by
        dsimp [δ]
        field_simp [show S + 1 ≠ 0 by positivity]
      _ < (r / 2) * 1 := mul_lt_mul_of_pos_left hlt (by positivity)
      _ = r / 2 := by ring
  have hFdist_lt (g : C(I, ℝ)) (hg : dist g e < δ) : dist (F g) z < r / 2 := by
    calc
      dist (F g) z = dist (F g) (F e) := by rw [hFe]
      _ ≤ S * dist g e := hFdist_le g
      _ ≤ S * δ := mul_le_mul_of_nonneg_left hg.le hS0
      _ < r / 2 := hSδ
  have hball_pos : 0 < m.fst (Metric.ball e δ) := by
    rw [hfst]
    exact (Measure.mem_support_iff_forall
      (μ := (StandardBrownianExcursion.law : Measure C(I, ℝ))) e).1 he_supp _
        (Metric.ball_mem_nhds e hδpos)
  have hGball_pos : 0 < m.fst (Metric.ball e δ ∩ G) := by
    rw [measure_inter_conull hGcompl]
    exact hball_pos
  let f : C(I, ℝ) → ℝ≥0∞ := fun g => κ g (Metric.ball z r)
  have hf_meas : Measurable f :=
    (Kernel.measurable_coe κ Metric.isOpen_ball.measurableSet)
  have hf_pos (g : C(I, ℝ)) (hgball : g ∈ Metric.ball e δ) (hg : g ∈ G) : 0 < f g := by
    rcases hg with ⟨hgauss, hmean, hcov⟩
    have hgdist : dist g e < δ := (Metric.mem_ball.mp hgball)
    have hFsupp : F g ∈ (κ g).support := by
      refine mem_support_of_eq_sum_covariance (ν := κ g) hgauss hmean s a ?_
      intro t
      change ∑ u ∈ s, a u * Coding.intervalMin g u t = _
      apply Finset.sum_congr rfl
      intro u _
      rw [← hcov u t]
    have hFball_pos : 0 < κ g (Metric.ball (F g) (r / 2)) :=
      (Measure.mem_support_iff_forall (μ := κ g) (F g)).1 hFsupp _
        (Metric.ball_mem_nhds (F g) (by positivity))
    have hsub : Metric.ball (F g) (r / 2) ⊆ Metric.ball z r := by
      intro y hy
      rw [Metric.mem_ball] at hy ⊢
      calc
        dist y z ≤ dist y (F g) + dist (F g) z := dist_triangle _ _ _
        _ < r / 2 + r / 2 := add_lt_add hy (hFdist_lt g hgdist)
        _ = r := by ring
    exact lt_of_lt_of_le hFball_pos (measure_mono hsub)
  have hlint_pos : 0 < ∫⁻ g in Metric.ball e δ, f g ∂m.fst := by
    rw [setLIntegral_pos_iff hf_meas]
    refine lt_of_lt_of_le hGball_pos (measure_mono ?_)
    intro g hg
    rcases hg with ⟨hgball, hgG⟩
    exact ⟨ne_of_gt (hf_pos g hgball hgG), hgball⟩
  have hprod_pos : 0 < m (Metric.ball e δ ×ˢ Metric.ball z r) := by
    rw [← m.disintegrate m.condKernel]
    rw [Measure.compProd_apply_prod Metric.isOpen_ball.measurableSet
      Metric.isOpen_ball.measurableSet]
    simpa only [f, κ] using hlint_pos
  have hsubU : Metric.ball e δ ×ˢ Metric.ball z r ⊆ U := by
    intro p hp
    apply hUsub
    rw [Metric.mem_ball, Prod.dist_eq]
    rcases hp with ⟨hpe, hpz⟩
    rw [Metric.mem_ball] at hpe hpz
    exact max_lt (lt_trans hpe hδ_lt_r) hpz
  exact lt_of_lt_of_le hprod_pos (measure_mono hsubU)

end BrownianMap

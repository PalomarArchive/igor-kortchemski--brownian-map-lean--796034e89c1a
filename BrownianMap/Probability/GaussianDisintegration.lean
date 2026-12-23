/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.CharFun
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.Probability.Kernel.Disintegration.Integral
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Function.SpecialFunctions.RCLike
public import BrownianMap.Probability.PathLaws

/-!
# Conditional Gaussian processes from characteristic functions

This file proves that if the characteristic functions of finite linear combinations of the
coordinates of a continuous process `z` conditional on a continuous process `e` are those of
centred Gaussian variables with covariance `c e`, then the conditional law of `z` given `e` is
almost everywhere that of a centred Gaussian process with covariance `c e`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped unitInterval BoundedContinuousFunction ENNReal RealInnerProductSpace

namespace BrownianMap

private lemma norm_integral_cexp_le_one {k : ℕ} (t : Fin k → I) (θ : Fin k → ℝ)
    (ν : Measure C(I, ℝ)) [IsProbabilityMeasure ν] :
    ‖∫ z, Complex.exp (Complex.I * ((∑ j, θ j * z (t j) : ℝ) : ℂ)) ∂ν‖ ≤ 1 := by
  calc
    ‖∫ z, Complex.exp (Complex.I * ((∑ j, θ j * z (t j) : ℝ) : ℂ)) ∂ν‖
        ≤ ∫ z, ‖Complex.exp (Complex.I * ((∑ j, θ j * z (t j) : ℝ) : ℂ))‖ ∂ν :=
          norm_integral_le_integral_norm _
    _ = ∫ _z, (1 : ℝ) ∂ν := by
          apply integral_congr_ae
          filter_upwards with z
          rw [Complex.norm_exp_I_mul_ofReal]
    _ = 1 := by simp

private lemma cexp_continuous {k : ℕ} (t : Fin k → I) (θ : Fin k → ℝ) :
    Continuous (fun p : C(I, ℝ) × C(I, ℝ) =>
      Complex.exp (Complex.I * ((∑ j, θ j * p.2 (t j) : ℝ) : ℂ))) := by
  have h1 : Continuous (fun p : C(I, ℝ) × C(I, ℝ) => ∑ j, θ j * p.2 (t j)) := by
    apply continuous_finsetSum
    intro j _
    exact continuous_const.mul
      ((continuous_eval_const (t j)).comp continuous_snd)
  exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp h1))

private lemma cexp_integrable {k : ℕ} {μ : Measure (C(I, ℝ) × C(I, ℝ))} [IsFiniteMeasure μ]
    (t : Fin k → I) (θ : Fin k → ℝ) :
    Integrable (fun p : C(I, ℝ) × C(I, ℝ) =>
      Complex.exp (Complex.I * ((∑ j, θ j * p.2 (t j) : ℝ) : ℂ))) μ := by
  exact Integrable.of_bound (cexp_continuous t θ).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun p => by
      rw [Complex.norm_exp_I_mul_ofReal])

private lemma ae_eq_of_integral_bcf_mul_eq {α : Type*} [TopologicalSpace α] [PolishSpace α]
    [MeasurableSpace α] [BorelSpace α] {P : Measure α} [IsProbabilityMeasure P]
    {u v : α → ℝ} (hu : AEStronglyMeasurable u P) (hv : AEStronglyMeasurable v P)
    (hu_b : ∀ᵐ x ∂P, |u x| ≤ 1) (hv_b : ∀ᵐ x ∂P, |v x| ≤ 1)
    (h : ∀ φ : α →ᵇ ℝ, ∫ x, φ x * u x ∂P = ∫ x, φ x * v x ∂P) : u =ᵐ[P] v := by
  have hu' : AEMeasurable u P := hu.aemeasurable
  have hv' : AEMeasurable v P := hv.aemeasurable
  let f₁ : α → ℝ≥0∞ := fun x => ENNReal.ofReal (u x + 2)
  let f₂ : α → ℝ≥0∞ := fun x => ENNReal.ofReal (v x + 2)
  have hf₁ : AEMeasurable f₁ P := ENNReal.measurable_ofReal.comp_aemeasurable (hu'.add_const 2)
  have hf₂ : AEMeasurable f₂ P := ENNReal.measurable_ofReal.comp_aemeasurable (hv'.add_const 2)
  have hf₁_bound : ∀ᵐ x ∂P, f₁ x ≤ 3 := by
    filter_upwards [hu_b] with x hx
    simp only [f₁]
    rw [show (3 : ℝ≥0∞) = ENNReal.ofReal (3 : ℝ) by norm_num]
    rw [ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 3)]
    linarith [abs_le.mp hx]
  have hf₂_bound : ∀ᵐ x ∂P, f₂ x ≤ 3 := by
    filter_upwards [hv_b] with x hx
    simp only [f₂]
    rw [show (3 : ℝ≥0∞) = ENNReal.ofReal (3 : ℝ) by norm_num]
    rw [ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 3)]
    linarith [abs_le.mp hx]
  have hfin₁ : IsFiniteMeasure (P.withDensity f₁) := by
    apply isFiniteMeasure_withDensity
    refine ne_of_lt ?_
    calc
      ∫⁻ x, f₁ x ∂P ≤ ∫⁻ _x, (3 : ℝ≥0∞) ∂P := lintegral_mono_ae hf₁_bound
      _ = 3 * P Set.univ := by rw [lintegral_const]
      _ < ∞ := by
        rw [measure_univ]
        simp
  have hfin₂ : IsFiniteMeasure (P.withDensity f₂) := by
    apply isFiniteMeasure_withDensity
    refine ne_of_lt ?_
    calc
      ∫⁻ x, f₂ x ∂P ≤ ∫⁻ _x, (3 : ℝ≥0∞) ∂P := lintegral_mono_ae hf₂_bound
      _ = 3 * P Set.univ := by rw [lintegral_const]
      _ < ∞ := by
        rw [measure_univ]
        simp
  have hcalc : ∀ (φ : α →ᵇ ℝ) (w : α → ℝ), AEStronglyMeasurable w P →
      (∀ᵐ x ∂P, |w x| ≤ 1) →
      (∀ x, |φ x| ≤ ‖φ‖) →
      Integrable (fun x => φ x * w x) P →
      ∫ x, φ x ∂(P.withDensity (fun x => ENNReal.ofReal (w x + 2))) =
        ∫ x, φ x * w x ∂P + 2 * ∫ x, φ x ∂P := by
    intro φ w hw hw_b hbφ hint_w
    let F : α → ℝ≥0∞ := fun x => ENNReal.ofReal (w x + 2)
    have hF : AEMeasurable F P :=
      ENNReal.measurable_ofReal.comp_aemeasurable (hw.aemeasurable.add_const 2)
    change ∫ x, φ x ∂(P.withDensity F) = _
    rw [integral_withDensity_eq_integral_toReal_smul₀ (μ := P) (f := F) hF
      (g := fun x => φ x) (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
    have h1 : ∫ x, (ENNReal.ofReal (w x + 2)).toReal • φ x ∂P =
        ∫ x, (w x + 2) * φ x ∂P := by
      apply integral_congr_ae
      filter_upwards [hw_b] with x hx
      rw [smul_eq_mul, ENNReal.toReal_ofReal (by linarith [abs_le.mp hx])]
    rw [h1]
    have h2 : (fun x => (w x + 2) * φ x) = fun x => φ x * w x + (2 : ℝ) * φ x := by
      ext x; ring
    rw [h2, integral_add hint_w (φ.integrable P |>.const_mul 2)]
    congr 1
    simpa [smul_eq_mul] using integral_const_mul (2 : ℝ) (fun x => φ x)
  have hmeas_eq : P.withDensity f₁ = P.withDensity f₂ := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro φ
    have hbφ : ∀ x, |φ x| ≤ ‖φ‖ := fun x => by
      simpa [Real.norm_eq_abs] using φ.norm_coe_le_norm x
    have hint_u : Integrable (fun x => φ x * u x) P := by
      refine Integrable.of_bound (φ.continuous.measurable.aestronglyMeasurable.mul hu) ‖φ‖ ?_
      filter_upwards [hu_b] with x hx
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      simpa using mul_le_mul (hbφ x) hx (abs_nonneg _) (norm_nonneg _)
    have hint_v : Integrable (fun x => φ x * v x) P := by
      refine Integrable.of_bound (φ.continuous.measurable.aestronglyMeasurable.mul hv) ‖φ‖ ?_
      filter_upwards [hv_b] with x hx
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      simpa using mul_le_mul (hbφ x) hx (abs_nonneg _) (norm_nonneg _)
    change ∫ x, φ x ∂(P.withDensity f₁) = ∫ x, φ x ∂(P.withDensity f₂)
    rw [show f₁ = fun x => ENNReal.ofReal (u x + 2) from rfl,
      show f₂ = fun x => ENNReal.ofReal (v x + 2) from rfl]
    rw [hcalc φ u hu hu_b hbφ hint_u, hcalc φ v hv hv_b hbφ hint_v, h φ]
  have hf_eq : f₁ =ᵐ[P] f₂ := (withDensity_eq_iff_of_sigmaFinite hf₁ hf₂).1 hmeas_eq
  filter_upwards [hf_eq, hu_b, hv_b] with x hx hu_x hv_x
  have hnonneg_u : 0 ≤ u x + 2 := by linarith [abs_le.mp hu_x]
  have hnonneg_v : 0 ≤ v x + 2 := by linarith [abs_le.mp hv_x]
  have := (ENNReal.ofReal_eq_ofReal_iff hnonneg_u hnonneg_v).1 hx
  linarith

private noncomputable def toComplexBCF (φ : C(I, ℝ) →ᵇ ℝ) : C(I, ℝ) →ᵇ ℂ :=
  φ.comp (RCLike.ofReal : ℝ → ℂ) (RCLike.lipschitzWith_ofReal (K := ℂ))

private lemma toComplexBCF_apply (φ : C(I, ℝ) →ᵇ ℝ) (e : C(I, ℝ)) :
    toComplexBCF φ e = (φ e : ℂ) := rfl

private lemma ae_condKernel_cexp_eq {μ : Measure (C(I, ℝ) × C(I, ℝ))} [IsProbabilityMeasure μ]
    {c : C(I, ℝ) → I → I → ℝ}
    (hc : ∀ s t, Measurable fun e => c e s t)
    (hpos : ∀ (k : ℕ) (t : Fin k → I) (θ : Fin k → ℝ),
      ∀ᵐ e ∂μ.fst, 0 ≤ ∑ i, ∑ j, θ i * θ j * c e (t i) (t j))
    (h : ∀ (k : ℕ) (t : Fin k → I) (θ : Fin k → ℝ) (f : C(I, ℝ) →ᵇ ℂ),
      ∫ p, f p.1 * Complex.exp (Complex.I * ((∑ j, θ j * p.2 (t j) : ℝ) : ℂ)) ∂μ =
        ∫ e, f e * (Real.exp (-(∑ i, ∑ j, θ i * θ j * c e (t i) (t j)) / 2) : ℂ) ∂μ.fst)
    (k : ℕ) (t : Fin k → I) (θ : Fin k → ℝ) :
    ∀ᵐ e ∂μ.fst,
      (∫ z, Complex.exp (Complex.I * ((∑ j, θ j * z (t j) : ℝ) : ℂ)) ∂μ.condKernel e) =
        (Real.exp (-(∑ i, ∑ j, θ i * θ j * c e (t i) (t j)) / 2) : ℂ) := by
  let P := μ.fst
  let Q : C(I, ℝ) → ℝ := fun e => ∑ i, ∑ j, θ i * θ j * c e (t i) (t j)
  let g1 : C(I, ℝ) → ℂ := fun e =>
    ∫ z, Complex.exp (Complex.I * ((∑ j, θ j * z (t j) : ℝ) : ℂ)) ∂μ.condKernel e
  let g2 : C(I, ℝ) → ℂ := fun e => (Real.exp (-(Q e) / 2) : ℂ)
  have hQ_meas : Measurable Q := by
    apply Finset.measurable_sum
    intro i _
    apply Finset.measurable_sum
    intro j _
    have hij : Measurable fun e => (θ i * θ j) * c e (t i) (t j) :=
      measurable_const.mul (hc (t i) (t j))
    simpa [Q, mul_assoc] using hij
  have hQ_nonneg : ∀ᵐ e ∂P, 0 ≤ Q e := hpos k t θ
  have hg1_aestrong : AEStronglyMeasurable g1 P := by
    have h := (cexp_integrable (μ := μ) t θ).aestronglyMeasurable.integral_condKernel
    simpa [g1, P] using h
  have hg2_aestrong : AEStronglyMeasurable g2 P := by
    have h : Measurable fun e : C(I, ℝ) => (Real.exp (-(Q e) / 2) : ℂ) :=
      Complex.continuous_ofReal.measurable.comp
        (Real.continuous_exp.measurable.comp (hQ_meas.neg.div_const 2))
    simpa [g2] using h.aestronglyMeasurable
  have hg1_re_bound : ∀ᵐ e ∂P, |(g1 e).re| ≤ 1 := by
    filter_upwards with e
    have h := norm_integral_cexp_le_one t θ (μ.condKernel e)
    exact le_trans (Complex.abs_re_le_norm (g1 e)) h
  have hg1_im_bound : ∀ᵐ e ∂P, |(g1 e).im| ≤ 1 := by
    filter_upwards with e
    have h := norm_integral_cexp_le_one t θ (μ.condKernel e)
    exact le_trans (Complex.abs_im_le_norm (g1 e)) h
  have hg2_norm_bound : ∀ᵐ e ∂P, ‖g2 e‖ ≤ 1 := by
    filter_upwards [hQ_nonneg] with e hQ
    have hle : Real.exp (-(Q e) / 2) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by linarith)
    have hnorm : ‖g2 e‖ = Real.exp (-(Q e) / 2) := by
      simp only [g2, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.exp_pos _).le]
    simpa [hnorm] using hle
  have hg2_re_bound : ∀ᵐ e ∂P, |(g2 e).re| ≤ 1 := by
    filter_upwards [hg2_norm_bound] with e he
    exact le_trans (Complex.abs_re_le_norm (g2 e)) he
  have hg2_im_bound : ∀ᵐ e ∂P, |(g2 e).im| ≤ 1 := by
    filter_upwards with e
    simp only [g2, Complex.ofReal_im, abs_zero]
    norm_num
  have hcomplex : ∀ φ : C(I, ℝ) →ᵇ ℝ,
      ∫ e, toComplexBCF φ e * g1 e ∂P =
      ∫ e, toComplexBCF φ e * g2 e ∂P := by
    intro φ
    let f : C(I, ℝ) →ᵇ ℂ := φ.comp (RCLike.ofReal : ℝ → ℂ)
      (RCLike.lipschitzWith_ofReal (K := ℂ))
    let F : C(I, ℝ) × C(I, ℝ) → ℂ := fun p =>
      f p.1 * Complex.exp (Complex.I * ((∑ j, θ j * p.2 (t j) : ℝ) : ℂ))
    have hF_cont : Continuous F :=
      ((f.continuous.comp continuous_fst).mul (cexp_continuous t θ))
    have hF_int : Integrable F μ := by
      refine Integrable.of_bound hF_cont.aestronglyMeasurable ‖f‖ ?_
      filter_upwards with p
      rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
      exact f.norm_coe_le_norm p.1
    have hinner : ∀ e, ∫ z, F (e, z) ∂μ.condKernel e = f e * g1 e := by
      intro e
      have h := integral_const_mul (μ := μ.condKernel e) (f e)
        (fun z => Complex.exp (Complex.I * ((∑ j, θ j * z (t j) : ℝ) : ℂ)))
      simpa [F, g1, smul_eq_mul] using h
    calc
      ∫ e, toComplexBCF φ e * g1 e ∂P
          = ∫ e, f e * g1 e ∂P := by rfl
      _ = ∫ e, ∫ z, F (e, z) ∂μ.condKernel e ∂P := by
            apply integral_congr_ae
            filter_upwards with e
            exact (hinner e).symm
      _ = ∫ p, F p ∂μ := MeasureTheory.Measure.integral_condKernel (ρ := μ) hF_int
      _ = ∫ e, f e * (Real.exp (-(Q e) / 2) : ℂ) ∂P := by
            simpa [F, Q, P] using h k t θ f
      _ = ∫ e, toComplexBCF φ e * g2 e ∂P := by
            rfl
  have hint_g1 (φ : C(I, ℝ) →ᵇ ℝ) :
      Integrable (fun e => toComplexBCF φ e * g1 e) P := by
    let f : C(I, ℝ) →ᵇ ℂ := φ.comp (RCLike.ofReal : ℝ → ℂ)
      (RCLike.lipschitzWith_ofReal (K := ℂ))
    refine Integrable.of_bound
      (f.continuous.measurable.aestronglyMeasurable.mul hg1_aestrong) ‖f‖ ?_
    filter_upwards with e
    rw [norm_mul]
    calc
      ‖f e‖ * ‖g1 e‖ ≤ ‖f‖ * 1 :=
        mul_le_mul (f.norm_coe_le_norm e) (by
          simpa [g1] using norm_integral_cexp_le_one t θ (μ.condKernel e))
          (norm_nonneg _) (norm_nonneg _)
      _ = ‖f‖ := mul_one _
  have hint_g2 (φ : C(I, ℝ) →ᵇ ℝ) :
      Integrable (fun e => toComplexBCF φ e * g2 e) P := by
    let f : C(I, ℝ) →ᵇ ℂ := φ.comp (RCLike.ofReal : ℝ → ℂ)
      (RCLike.lipschitzWith_ofReal (K := ℂ))
    refine Integrable.of_bound
      (f.continuous.measurable.aestronglyMeasurable.mul hg2_aestrong) ‖f‖ ?_
    filter_upwards [hg2_norm_bound] with e he
    rw [norm_mul]
    calc
      ‖f e‖ * ‖g2 e‖ ≤ ‖f‖ * 1 :=
        mul_le_mul (f.norm_coe_le_norm e) he (norm_nonneg _) (norm_nonneg _)
      _ = ‖f‖ := mul_one _
  have hre_int : ∀ φ : C(I, ℝ) →ᵇ ℝ,
      ∫ e, φ e * (g1 e).re ∂P = ∫ e, φ e * (g2 e).re ∂P := by
    intro φ
    let f : C(I, ℝ) →ᵇ ℂ := toComplexBCF φ
    have hcφ := hcomplex φ
    have h1 := hint_g1 φ
    have h2 := hint_g2 φ
    have h := congrArg Complex.re hcφ
    change Complex.reCLM (∫ e, f e * g1 e ∂P) = Complex.reCLM (∫ e, f e * g2 e ∂P) at h
    rw [← Complex.reCLM.integral_comp_comm h1, ← Complex.reCLM.integral_comp_comm h2] at h
    simpa [toComplexBCF_apply, Complex.reCLM_apply, Complex.re_ofReal_mul] using h
  have him_int : ∀ φ : C(I, ℝ) →ᵇ ℝ,
      ∫ e, φ e * (g1 e).im ∂P = ∫ e, φ e * (g2 e).im ∂P := by
    intro φ
    let f : C(I, ℝ) →ᵇ ℂ := toComplexBCF φ
    have hcφ := hcomplex φ
    have h1 := hint_g1 φ
    have h2 := hint_g2 φ
    have h := congrArg Complex.im hcφ
    change Complex.imCLM (∫ e, f e * g1 e ∂P) = Complex.imCLM (∫ e, f e * g2 e ∂P) at h
    rw [← Complex.imCLM.integral_comp_comm h1, ← Complex.imCLM.integral_comp_comm h2] at h
    simpa [toComplexBCF_apply, Complex.imCLM_apply, Complex.im_ofReal_mul] using h
  have hg1re_aestrong : AEStronglyMeasurable (fun e => (g1 e).re) P :=
    hg1_aestrong.aemeasurable.re.aestronglyMeasurable
  have hg2re_aestrong : AEStronglyMeasurable (fun e => (g2 e).re) P :=
    hg2_aestrong.aemeasurable.re.aestronglyMeasurable
  have hg1im_aestrong : AEStronglyMeasurable (fun e => (g1 e).im) P :=
    hg1_aestrong.aemeasurable.im.aestronglyMeasurable
  have hg2im_aestrong : AEStronglyMeasurable (fun e => (g2 e).im) P :=
    hg2_aestrong.aemeasurable.im.aestronglyMeasurable
  have hre_eq : (fun e => (g1 e).re) =ᵐ[P] (fun e => (g2 e).re) :=
    ae_eq_of_integral_bcf_mul_eq hg1re_aestrong hg2re_aestrong hg1_re_bound hg2_re_bound hre_int
  have him_eq : (fun e => (g1 e).im) =ᵐ[P] (fun e => (g2 e).im) :=
    ae_eq_of_integral_bcf_mul_eq hg1im_aestrong hg2im_aestrong hg1_im_bound hg2_im_bound him_int
  filter_upwards [hre_eq, him_eq] with e hre him
  apply Complex.ext
  · exact hre
  · exact him

private lemma forall_cexp_eq_of_dense {μ : Measure (C(I, ℝ) × C(I, ℝ))} [IsProbabilityMeasure μ]
    {c : C(I, ℝ) → I → I → ℝ} (hc' : ∀ e, Continuous fun p : I × I => c e p.1 p.2)
    (J : Set I) (R : Set ℝ)
    (hJdense : Dense J) (hRdense : Dense R)
    (e : C(I, ℝ))
    (hgood : ∀ (k : ℕ) (t : Fin k → J) (θ : Fin k → R),
      (∫ z, Complex.exp (Complex.I * ((∑ j, (θ j : ℝ) * z ((t j : I)) : ℝ) : ℂ))
          ∂μ.condKernel e) =
        (Real.exp (-(∑ i, ∑ j, (θ i : ℝ) * (θ j : ℝ) * c e ((t i : I)) ((t j : I))) / 2) : ℂ) ∧
      0 ≤ ∑ i, ∑ j, (θ i : ℝ) * (θ j : ℝ) * c e ((t i : I)) ((t j : I)))
    (k : ℕ) (t : Fin k → I) (θ : Fin k → ℝ) :
    (∫ z, Complex.exp (Complex.I * ((∑ j, θ j * z (t j) : ℝ) : ℂ)) ∂μ.condKernel e) =
        (Real.exp (-(∑ i, ∑ j, θ i * θ j * c e (t i) (t j)) / 2) : ℂ) ∧
      0 ≤ ∑ i, ∑ j, θ i * θ j * c e (t i) (t j) := by
  let X := (Fin k → I) × (Fin k → ℝ)
  let Φ : X → ℂ := fun p =>
    ∫ z, Complex.exp (Complex.I * ((∑ j, p.2 j * z (p.1 j) : ℝ) : ℂ)) ∂μ.condKernel e
  let Q : X → ℝ := fun p => ∑ i, ∑ j, p.2 i * p.2 j * c e (p.1 i) (p.1 j)
  let Ψ : X → ℂ := fun p => (Real.exp (-(Q p) / 2) : ℂ)
  have hc_cont : ∀ i j : Fin k, Continuous fun p : X => c e (p.1 i) (p.1 j) := by
    intro i j
    have hf : Continuous fun p : X => (p.1 i, p.1 j) :=
      ((continuous_apply i).comp continuous_fst).prodMk
        ((continuous_apply j).comp continuous_fst)
    exact (hc' e).comp hf
  have hQ_cont : Continuous Q := by
    apply continuous_finsetSum
    intro i _
    apply continuous_finsetSum
    intro j _
    exact (((continuous_apply i).comp continuous_snd).mul
      ((continuous_apply j).comp continuous_snd)).mul (hc_cont i j)
  have hΦ_cont : Continuous Φ := by
    apply continuous_of_dominated (bound := fun _ : C(I, ℝ) => (1 : ℝ))
    · intro p
      have hcont : Continuous fun z : C(I, ℝ) =>
          Complex.exp (Complex.I * ((∑ j, p.2 j * z (p.1 j) : ℝ) : ℂ)) := by
        have h1 : Continuous fun z : C(I, ℝ) => ∑ j, p.2 j * z (p.1 j) := by
          apply continuous_finsetSum
          intro j _
          exact continuous_const.mul (continuous_eval_const (p.1 j))
        exact Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp h1))
      exact hcont.aestronglyMeasurable
    · intro p
      filter_upwards with z
      rw [Complex.norm_exp_I_mul_ofReal]
    · exact integrable_const (1 : ℝ)
    · filter_upwards with z
      have hcont : Continuous fun p : X =>
          Complex.exp (Complex.I * ((∑ j, p.2 j * z (p.1 j) : ℝ) : ℂ)) := by
        have h1 : Continuous fun p : X => ∑ j, p.2 j * z (p.1 j) := by
          apply continuous_finsetSum
          intro j _
          exact ((continuous_apply j).comp continuous_snd).mul
            (z.continuous.comp ((continuous_apply j).comp continuous_fst))
        exact Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp h1))
      exact hcont
  have hΨ_cont : Continuous Ψ := by
    have hQhalf : Continuous fun p : X => -(Q p) / 2 := hQ_cont.neg.div_const 2
    exact Complex.continuous_ofReal.comp (Real.continuous_exp.comp hQhalf)
  let D : Set X := (Set.pi Set.univ (fun _ : Fin k => J)) ×ˢ
    (Set.pi Set.univ (fun _ : Fin k => R))
  have hDense : Dense D := by
    apply Dense.prod
    · exact dense_pi Set.univ (fun _ _ => hJdense)
    · exact dense_pi Set.univ (fun _ _ => hRdense)
  have h_eq_on : ∀ p ∈ D, Φ p = Ψ p := by
    intro p hp
    have hp1 : ∀ j, p.1 j ∈ J := fun j => by
      simpa using hp.1 j (Set.mem_univ j)
    have hp2 : ∀ j, p.2 j ∈ R := fun j => by
      simpa using hp.2 j (Set.mem_univ j)
    have hg := (hgood k (fun j => ⟨p.1 j, hp1 j⟩) (fun j => ⟨p.2 j, hp2 j⟩)).1
    simpa [Φ, Ψ, Q] using hg
  have hΦΨ : Φ = Ψ := Continuous.ext_on hDense hΦ_cont hΨ_cont h_eq_on
  have hQ_nonneg : ∀ p : X, 0 ≤ Q p := by
    intro p
    have hsub : D ⊆ {q : X | 0 ≤ Q q} := by
      intro q hq
      have hq1 : ∀ j, q.1 j ∈ J := fun j => by
        simpa using hq.1 j (Set.mem_univ j)
      have hq2 : ∀ j, q.2 j ∈ R := fun j => by
        simpa using hq.2 j (Set.mem_univ j)
      have hg := (hgood k (fun j => ⟨q.1 j, hq1 j⟩) (fun j => ⟨q.2 j, hq2 j⟩)).2
      simpa [Q] using hg
    have hp : p ∈ closure D := by
      rw [hDense.closure_eq]
      trivial
    exact closure_minimal hsub (isClosed_le continuous_const hQ_cont) hp
  refine ⟨?_, hQ_nonneg (t, θ)⟩
  have := congrFun hΦΨ (t, θ)
  simpa [Φ, Ψ, Q] using this

private lemma ae_forall_cexp_eq_and_nonneg {μ : Measure (C(I, ℝ) × C(I, ℝ))}
    [IsProbabilityMeasure μ] {c : C(I, ℝ) → I → I → ℝ}
    (hc : ∀ s t, Measurable fun e => c e s t)
    (hc' : ∀ e, Continuous fun p : I × I => c e p.1 p.2)
    (hpos : ∀ (k : ℕ) (t : Fin k → I) (θ : Fin k → ℝ),
      ∀ᵐ e ∂μ.fst, 0 ≤ ∑ i, ∑ j, θ i * θ j * c e (t i) (t j))
    (h : ∀ (k : ℕ) (t : Fin k → I) (θ : Fin k → ℝ) (f : C(I, ℝ) →ᵇ ℂ),
      ∫ p, f p.1 * Complex.exp (Complex.I * ((∑ j, θ j * p.2 (t j) : ℝ) : ℂ)) ∂μ =
        ∫ e, f e * (Real.exp (-(∑ i, ∑ j, θ i * θ j * c e (t i) (t j)) / 2) : ℂ) ∂μ.fst) :
    ∀ᵐ e ∂μ.fst, ∀ (k : ℕ) (t : Fin k → I) (θ : Fin k → ℝ),
      (∫ z, Complex.exp (Complex.I * ((∑ j, θ j * z (t j) : ℝ) : ℂ)) ∂μ.condKernel e) =
          (Real.exp (-(∑ i, ∑ j, θ i * θ j * c e (t i) (t j)) / 2) : ℂ) ∧
        0 ≤ ∑ i, ∑ j, θ i * θ j * c e (t i) (t j) := by
  obtain ⟨J, hJcount, hJdense⟩ := TopologicalSpace.exists_countable_dense (α := I)
  obtain ⟨R, hRcount, hRdense⟩ := TopologicalSpace.exists_countable_dense (α := ℝ)
  have : Countable J := hJcount.to_subtype
  have : Countable R := hRcount.to_subtype
  have hae : ∀ᵐ e ∂μ.fst, ∀ idx : (Σ k : ℕ, (Fin k → J) × (Fin k → R)),
      (∫ z, Complex.exp (Complex.I *
          ((∑ j, (idx.2.2 j : ℝ) * z ((idx.2.1 j : I)) : ℝ) : ℂ)) ∂μ.condKernel e) =
        (Real.exp (-(∑ i, ∑ j, (idx.2.2 i : ℝ) * (idx.2.2 j : ℝ) *
          c e ((idx.2.1 i : I)) ((idx.2.1 j : I))) / 2) : ℂ) ∧
      0 ≤ ∑ i, ∑ j, (idx.2.2 i : ℝ) * (idx.2.2 j : ℝ) *
        c e ((idx.2.1 i : I)) ((idx.2.1 j : I)) := by
    rw [ae_all_iff]
    rintro ⟨k, t, θ⟩
    filter_upwards [ae_condKernel_cexp_eq hc hpos h k (fun j => (t j : I)) (fun j => (θ j : ℝ)),
      hpos k (fun j => (t j : I)) (fun j => (θ j : ℝ))] with e heq hnn
    exact ⟨heq, hnn⟩
  filter_upwards [hae] with e he
  intro k t θ
  exact forall_cexp_eq_of_dense hc' J R hJdense hRdense e
    (fun k t θ => he ⟨k, t, θ⟩) k t θ

private lemma cexp_finset_eq {μ : Measure (C(I, ℝ) × C(I, ℝ))} [IsProbabilityMeasure μ]
    {c : C(I, ℝ) → I → I → ℝ} (e : C(I, ℝ))
    (hgood : ∀ (k : ℕ) (t : Fin k → I) (θ : Fin k → ℝ),
      (∫ z, Complex.exp (Complex.I * ((∑ j, θ j * z (t j) : ℝ) : ℂ)) ∂μ.condKernel e) =
          (Real.exp (-(∑ i, ∑ j, θ i * θ j * c e (t i) (t j)) / 2) : ℂ) ∧
        0 ≤ ∑ i, ∑ j, θ i * θ j * c e (t i) (t j))
    {s : Finset I} (a : s → ℝ) :
    (∫ z, Complex.exp (Complex.I * ((∑ i : s, a i * z (i : I) : ℝ) : ℂ))
        ∂μ.condKernel e) =
        (Real.exp (-(∑ i : s, ∑ j : s, a i * a j * c e (i : I) (j : I)) / 2) : ℂ) ∧
      0 ≤ ∑ i : s, ∑ j : s, a i * a j * c e (i : I) (j : I) := by
  classical
  let k := Fintype.card s
  let eσ : s ≃ Fin k := Fintype.equivFin s
  let t : Fin k → I := fun j => ((eσ.symm j : s) : I)
  let θ : Fin k → ℝ := fun j => a (eσ.symm j)
  have h := hgood k t θ
  have hsum1 : ∀ z : C(I, ℝ), (∑ i : s, a i * z (i : I)) = ∑ j : Fin k, θ j * z (t j) := by
    intro z
    have := (Equiv.sum_comp eσ.symm (fun i : s => a i * z (i : I))).symm
    simpa [θ, t] using this
  have hsum2 : (∑ i : s, ∑ j : s, a i * a j * c e (i : I) (j : I)) =
      ∑ i : Fin k, ∑ j : Fin k, θ i * θ j * c e (t i) (t j) := by
    rw [← Equiv.sum_comp eσ.symm (fun i : s => ∑ j : s, a i * a j * c e (i : I) (j : I))]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Equiv.sum_comp eσ.symm
      (fun j : s => a (eσ.symm i) * a j * c e (eσ.symm i : I) (j : I))]
  constructor
  · calc
      ∫ z, Complex.exp (Complex.I * ((∑ i : s, a i * z (i : I) : ℝ) : ℂ))
          ∂μ.condKernel e
          = ∫ z, Complex.exp (Complex.I * ((∑ j : Fin k, θ j * z (t j) : ℝ) : ℂ))
              ∂μ.condKernel e := by
              apply integral_congr_ae
              filter_upwards with z
              rw [hsum1 z]
      _ = (Real.exp (-(∑ i : Fin k, ∑ j : Fin k, θ i * θ j * c e (t i) (t j)) / 2) : ℂ) := h.1
      _ = (Real.exp (-(∑ i : s, ∑ j : s, a i * a j * c e (i : I) (j : I)) / 2) : ℂ) := by
              rw [← hsum2]
  · rw [hsum2]
    exact h.2

private lemma map_linearForm_eq_gaussianReal {μ : Measure (C(I, ℝ) × C(I, ℝ))}
    [IsProbabilityMeasure μ] {c : C(I, ℝ) → I → I → ℝ} (e : C(I, ℝ))
    (hgood : ∀ (k : ℕ) (t : Fin k → I) (θ : Fin k → ℝ),
      (∫ z, Complex.exp (Complex.I * ((∑ j, θ j * z (t j) : ℝ) : ℂ)) ∂μ.condKernel e) =
          (Real.exp (-(∑ i, ∑ j, θ i * θ j * c e (t i) (t j)) / 2) : ℂ) ∧
        0 ≤ ∑ i, ∑ j, θ i * θ j * c e (t i) (t j))
    {s : Finset I} (a : s → ℝ) :
    0 ≤ (∑ i : s, ∑ j : s, a i * a j * c e (i : I) (j : I)) ∧
      (μ.condKernel e).map (fun z : C(I, ℝ) => ∑ i : s, a i * z (i : I)) =
        gaussianReal 0 (∑ i : s, ∑ j : s, a i * a j * c e (i : I) (j : I)).toNNReal := by
  let ν := μ.condKernel e
  let Q : ℝ := ∑ i : s, ∑ j : s, a i * a j * c e (i : I) (j : I)
  let Y : C(I, ℝ) → ℝ := fun z => ∑ i : s, a i * z (i : I)
  obtain ⟨hchar, hQnn⟩ := cexp_finset_eq e hgood a
  have hY_cont : Continuous Y := by
    apply continuous_finsetSum
    intro i _
    exact continuous_const.mul (continuous_eval_const (i : I))
  have hY_meas : AEMeasurable Y ν := hY_cont.measurable.aemeasurable
  refine ⟨by simpa [Q] using hQnn, ?_⟩
  change (ν.map Y) = gaussianReal 0 Q.toNNReal
  apply Measure.ext_of_charFun
  ext x
  have hcharY : charFun (ν.map Y) x =
      (Real.exp (-(∑ i : s, ∑ j : s, (x * a i) * (x * a j) * c e (i : I) (j : I)) / 2) : ℂ) := by
    rw [charFun_apply, integral_map hY_meas (by fun_prop)]
    have hsum : ∀ z : C(I, ℝ), (∑ i : s, (x * a i) * z (i : I)) = Y z * x := by
      intro z
      simp only [Y, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    calc
      ∫ z, Complex.exp (⟪Y z, x⟫ * Complex.I) ∂ν
          = ∫ z, Complex.exp (Complex.I * ((∑ i : s, (x * a i) * z (i : I) : ℝ) : ℂ)) ∂ν := by
            apply integral_congr_ae
            filter_upwards with z
            have hinner : ⟪Y z, x⟫ = Y z * x := by simp [mul_comm]
            have hcast : ((Y z * x : ℝ) : ℂ) * Complex.I =
                Complex.I * ((∑ i : s, (x * a i) * z (i : I) : ℝ) : ℂ) := by
              rw [← hsum z]
              push_cast
              ring
            rw [hinner, hcast]
      _ = (Real.exp (-(∑ i : s, ∑ j : s, (x * a i) * (x * a j) * c e (i : I) (j : I)) / 2) : ℂ) :=
            (cexp_finset_eq e hgood (fun i : s => x * a i)).1
  have hcharG : charFun (gaussianReal 0 Q.toNNReal) x =
      (Real.exp (-(∑ i : s, ∑ j : s, (x * a i) * (x * a j) * c e (i : I) (j : I)) / 2) : ℂ) := by
    rw [charFun_gaussianReal, Complex.ofReal_exp]
    congr 1
    have hscale : (∑ i : s, ∑ j : s, (x * a i) * (x * a j) * c e (i : I) (j : I)) =
        x ^ 2 * Q := by
      dsimp [Q]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hscale]
    have hQcast : ((Q.toNNReal : ℝ) : ℂ) = (Q : ℂ) := by
      rw [Real.coe_toNNReal Q hQnn]
    rw [hQcast]
    push_cast
    ring
  rw [hcharY, hcharG]

private lemma hasGaussianLaw_restrict {μ : Measure (C(I, ℝ) × C(I, ℝ))}
    [IsProbabilityMeasure μ] {c : C(I, ℝ) → I → I → ℝ} (e : C(I, ℝ))
    (hgood : ∀ (k : ℕ) (t : Fin k → I) (θ : Fin k → ℝ),
      (∫ z, Complex.exp (Complex.I * ((∑ j, θ j * z (t j) : ℝ) : ℂ)) ∂μ.condKernel e) =
          (Real.exp (-(∑ i, ∑ j, θ i * θ j * c e (t i) (t j)) / 2) : ℂ) ∧
        0 ≤ ∑ i, ∑ j, θ i * θ j * c e (t i) (t j))
    (s : Finset I) :
    HasGaussianLaw (fun z : C(I, ℝ) => s.restrict (fun t => z t)) (μ.condKernel e) := by
  classical
  let X : C(I, ℝ) → (s → ℝ) := fun z => s.restrict (fun t => z t)
  have hX_cont : Continuous X := by
    apply continuous_pi
    intro i
    exact continuous_eval_const (i : I)
  have hmeas : AEMeasurable X (μ.condKernel e) := hX_cont.measurable.aemeasurable
  refine ⟨hmeas, ?_⟩
  apply isGaussian_of_map_eq_gaussianReal
  intro L
  let a : s → ℝ := fun i => L (fun j : s => if i = j then 1 else 0)
  have hLX : ∀ z : C(I, ℝ), L (X z) = ∑ i : s, a i * z (i : I) := by
    intro z
    have h := L.toLinearMap.pi_apply_eq_sum_univ (X z)
    simpa [a, X, Finset.restrict, smul_eq_mul, mul_comm] using h
  have hL_meas : Measurable L := L.continuous.measurable
  have hmap_eq : ((μ.condKernel e).map X).map L =
      (μ.condKernel e).map (fun z : C(I, ℝ) => ∑ i : s, a i * z (i : I)) := by
    rw [Measure.map_map hL_meas hX_cont.measurable]
    congr 1
    funext z
    exact hLX z
  obtain ⟨_, hY⟩ := map_linearForm_eq_gaussianReal e hgood a
  refine ⟨0, (∑ i : s, ∑ j : s, a i * a j * c e (i : I) (j : I)).toNNReal, ?_⟩
  rw [hmap_eq]
  exact hY

private lemma integral_linearForm_eq_zero_and_sq {μ : Measure (C(I, ℝ) × C(I, ℝ))}
    [IsProbabilityMeasure μ] {c : C(I, ℝ) → I → I → ℝ} (e : C(I, ℝ))
    (hgood : ∀ (k : ℕ) (t : Fin k → I) (θ : Fin k → ℝ),
      (∫ z, Complex.exp (Complex.I * ((∑ j, θ j * z (t j) : ℝ) : ℂ)) ∂μ.condKernel e) =
          (Real.exp (-(∑ i, ∑ j, θ i * θ j * c e (t i) (t j)) / 2) : ℂ) ∧
        0 ≤ ∑ i, ∑ j, θ i * θ j * c e (t i) (t j))
    {s : Finset I} (a : s → ℝ) :
    (∫ z, (∑ i : s, a i * z (i : I)) ∂μ.condKernel e = 0) ∧
      (∫ z, (∑ i : s, a i * z (i : I)) ^ 2 ∂μ.condKernel e =
        ∑ i : s, ∑ j : s, a i * a j * c e (i : I) (j : I)) := by
  let ν := μ.condKernel e
  let Y : C(I, ℝ) → ℝ := fun z => ∑ i : s, a i * z (i : I)
  let Q : ℝ := ∑ i : s, ∑ j : s, a i * a j * c e (i : I) (j : I)
  obtain ⟨hQnn, hmap⟩ := map_linearForm_eq_gaussianReal e hgood a
  have hY_cont : Continuous Y := by
    apply continuous_finsetSum
    intro i _
    exact continuous_const.mul (continuous_eval_const (i : I))
  have hY_meas : AEMeasurable Y ν := hY_cont.measurable.aemeasurable
  constructor
  · have h1 : ∫ z, Y z ∂ν = ∫ y, y ∂(ν.map Y) :=
      (integral_map (f := fun y : ℝ => y) hY_meas (by fun_prop)).symm
    rw [h1]
    change (∫ y, y ∂((μ.condKernel e).map
      (fun z : C(I, ℝ) => ∑ i : s, a i * z (i : I)))) = 0
    rw [hmap]
    simp
  · have h2 : ∫ z, (Y z) ^ 2 ∂ν = ∫ y, y ^ 2 ∂(ν.map Y) :=
      (integral_map (f := fun y : ℝ => y ^ 2) hY_meas (by fun_prop)).symm
    rw [h2]
    change (∫ y, y ^ 2 ∂((μ.condKernel e).map
      (fun z : C(I, ℝ) => ∑ i : s, a i * z (i : I)))) = Q
    rw [hmap]
    have hvar := variance_of_integral_eq_zero (μ := gaussianReal 0 Q.toNNReal)
      (X := fun x : ℝ => x) measurable_id'.aemeasurable (by simp)
    rw [variance_fun_id_gaussianReal, Real.coe_toNNReal Q hQnn] at hvar
    exact hvar.symm

private lemma memLp_eval {μ : Measure (C(I, ℝ) × C(I, ℝ))} [IsProbabilityMeasure μ]
    {c : C(I, ℝ) → I → I → ℝ} (e : C(I, ℝ))
    (hgood : ∀ (k : ℕ) (t : Fin k → I) (θ : Fin k → ℝ),
      (∫ z, Complex.exp (Complex.I * ((∑ j, θ j * z (t j) : ℝ) : ℂ)) ∂μ.condKernel e) =
          (Real.exp (-(∑ i, ∑ j, θ i * θ j * c e (t i) (t j)) / 2) : ℂ) ∧
        0 ≤ ∑ i, ∑ j, θ i * θ j * c e (t i) (t j))
    (t : I) :
    MemLp (fun z : C(I, ℝ) => z t) 2 (μ.condKernel e) := by
  classical
  let s : Finset I := {t}
  let a : s → ℝ := fun _ => 1
  let Y : C(I, ℝ) → ℝ := fun z => ∑ i : s, a i * z (i : I)
  obtain ⟨_, hmap⟩ := map_linearForm_eq_gaussianReal e hgood a
  have hY_cont : Continuous Y := by
    apply continuous_finsetSum
    intro i _
    exact continuous_const.mul (continuous_eval_const (i : I))
  have hY_meas : AEMeasurable Y (μ.condKernel e) := hY_cont.measurable.aemeasurable
  have hmem_map : MemLp (fun x : ℝ => x) 2 ((μ.condKernel e).map
      (fun z : C(I, ℝ) => ∑ i : s, a i * z (i : I))) := by
    rw [hmap]
    exact memLp_id_gaussianReal (p := 2)
  have hmem_Y : MemLp Y 2 (μ.condKernel e) := by
    have h := (memLp_map_measure_iff (p := 2) (f := Y) (g := fun x : ℝ => x)
      hmem_map.aestronglyMeasurable hY_meas).1 hmem_map
    simpa [Y, Function.comp_def] using h
  have hY_eq : Y = fun z : C(I, ℝ) => z t := by
    ext z
    simp [Y, s, a]
  rwa [hY_eq] at hmem_Y

private lemma integral_eval_eq_zero {μ : Measure (C(I, ℝ) × C(I, ℝ))}
    [IsProbabilityMeasure μ] {c : C(I, ℝ) → I → I → ℝ} (e : C(I, ℝ))
    (hgood : ∀ (k : ℕ) (t : Fin k → I) (θ : Fin k → ℝ),
      (∫ z, Complex.exp (Complex.I * ((∑ j, θ j * z (t j) : ℝ) : ℂ)) ∂μ.condKernel e) =
          (Real.exp (-(∑ i, ∑ j, θ i * θ j * c e (t i) (t j)) / 2) : ℂ) ∧
        0 ≤ ∑ i, ∑ j, θ i * θ j * c e (t i) (t j))
    (t : I) :
    ∫ z, z t ∂μ.condKernel e = 0 := by
  classical
  let s : Finset I := {t}
  let a : s → ℝ := fun _ => 1
  have h := (integral_linearForm_eq_zero_and_sq e hgood a).1
  have hfun : (fun z : C(I, ℝ) => ∑ i : s, a i * z (i : I)) = fun z => z t := by
    ext z
    simp [s, a]
  rw [hfun] at h
  exact h

private lemma integral_eval_sq_eq {μ : Measure (C(I, ℝ) × C(I, ℝ))}
    [IsProbabilityMeasure μ] {c : C(I, ℝ) → I → I → ℝ} (e : C(I, ℝ))
    (hgood : ∀ (k : ℕ) (t : Fin k → I) (θ : Fin k → ℝ),
      (∫ z, Complex.exp (Complex.I * ((∑ j, θ j * z (t j) : ℝ) : ℂ)) ∂μ.condKernel e) =
          (Real.exp (-(∑ i, ∑ j, θ i * θ j * c e (t i) (t j)) / 2) : ℂ) ∧
        0 ≤ ∑ i, ∑ j, θ i * θ j * c e (t i) (t j))
    (t : I) :
    ∫ z, (z t) ^ 2 ∂μ.condKernel e = c e t t := by
  classical
  let s : Finset I := {t}
  let a : s → ℝ := fun _ => 1
  have h := (integral_linearForm_eq_zero_and_sq e hgood a).2
  have hfun : (fun z : C(I, ℝ) => (∑ i : s, a i * z (i : I)) ^ 2) =
      fun z => (z t) ^ 2 := by
    ext z
    simp [s, a]
  have hQ : (∑ i : s, ∑ j : s, a i * a j * c e (i : I) (j : I)) = c e t t := by
    simp [s, a]
  rw [hfun, hQ] at h
  exact h

private lemma integral_add_sq_eq {μ : Measure (C(I, ℝ) × C(I, ℝ))}
    [IsProbabilityMeasure μ] {c : C(I, ℝ) → I → I → ℝ} (e : C(I, ℝ))
    (hgood : ∀ (k : ℕ) (t : Fin k → I) (θ : Fin k → ℝ),
      (∫ z, Complex.exp (Complex.I * ((∑ j, θ j * z (t j) : ℝ) : ℂ)) ∂μ.condKernel e) =
          (Real.exp (-(∑ i, ∑ j, θ i * θ j * c e (t i) (t j)) / 2) : ℂ) ∧
        0 ≤ ∑ i, ∑ j, θ i * θ j * c e (t i) (t j))
    (hsymm : ∀ s t, c e s t = c e t s) (s t : I) :
    ∫ z, (z s + z t) ^ 2 ∂μ.condKernel e = c e s s + 2 * c e s t + c e t t := by
  let ν := μ.condKernel e
  let t2 : Fin 2 → I := ![s, t]
  let θ2 : Fin 2 → ℝ := ![1, 1]
  let Y : C(I, ℝ) → ℝ := fun z => ∑ j : Fin 2, θ2 j * z (t2 j)
  let Q : ℝ := ∑ i : Fin 2, ∑ j : Fin 2, θ2 i * θ2 j * c e (t2 i) (t2 j)
  have hY_eq : ∀ z : C(I, ℝ), Y z = z s + z t := by
    intro z
    simp [Y, t2, θ2, Fin.sum_univ_two]
  have hQ_eq : Q = c e s s + 2 * c e s t + c e t t := by
    simp [Q, t2, θ2, Fin.sum_univ_two]
    rw [hsymm t s]
    ring
  have hgood2 := hgood 2 t2 θ2
  have hQnn : 0 ≤ Q := by simpa [Q] using hgood2.2
  -- map Y ν = gaussianReal 0 Q.toNNReal via characteristic functions
  have hY_cont : Continuous Y := by
    apply continuous_finsetSum
    intro j _
    exact continuous_const.mul (continuous_eval_const (t2 j))
  have hY_meas : AEMeasurable Y ν := hY_cont.measurable.aemeasurable
  have hmap : ν.map Y = gaussianReal 0 Q.toNNReal := by
    apply Measure.ext_of_charFun
    ext x
    have hcharY : charFun (ν.map Y) x =
        (Real.exp (-(∑ i : Fin 2, ∑ j : Fin 2, (x * θ2 i) * (x * θ2 j) *
          c e (t2 i) (t2 j)) / 2) : ℂ) := by
      rw [charFun_apply, integral_map hY_meas (by fun_prop)]
      have hsum : ∀ z : C(I, ℝ), (∑ i : Fin 2, (x * θ2 i) * z (t2 i)) = Y z * x := by
        intro z
        simp only [Y, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        ring
      calc
        ∫ z, Complex.exp (⟪Y z, x⟫ * Complex.I) ∂ν
            = ∫ z, Complex.exp (Complex.I *
                ((∑ i : Fin 2, (x * θ2 i) * z (t2 i) : ℝ) : ℂ)) ∂ν := by
              apply integral_congr_ae
              filter_upwards with z
              have hinner : ⟪Y z, x⟫ = Y z * x := by simp [mul_comm]
              have hcast : ((Y z * x : ℝ) : ℂ) * Complex.I =
                  Complex.I * ((∑ i : Fin 2, (x * θ2 i) * z (t2 i) : ℝ) : ℂ) := by
                rw [← hsum z]
                push_cast
                ring
              rw [hinner, hcast]
        _ = (Real.exp (-(∑ i : Fin 2, ∑ j : Fin 2, (x * θ2 i) * (x * θ2 j) *
              c e (t2 i) (t2 j)) / 2) : ℂ) :=
              (hgood 2 t2 (fun j => x * θ2 j)).1
    have hcharG : charFun (gaussianReal 0 Q.toNNReal) x =
        (Real.exp (-(∑ i : Fin 2, ∑ j : Fin 2, (x * θ2 i) * (x * θ2 j) *
          c e (t2 i) (t2 j)) / 2) : ℂ) := by
      rw [charFun_gaussianReal, Complex.ofReal_exp]
      congr 1
      have hscale : (∑ i : Fin 2, ∑ j : Fin 2, (x * θ2 i) * (x * θ2 j) *
            c e (t2 i) (t2 j)) = x ^ 2 * Q := by
        dsimp [Q]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [hscale]
      have hQcast : ((Q.toNNReal : ℝ) : ℂ) = (Q : ℂ) := by
        rw [Real.coe_toNNReal Q hQnn]
      rw [hQcast]
      push_cast
      ring
    rw [hcharY, hcharG]
  have hsq : ∫ y, y ^ 2 ∂(ν.map Y) = Q := by
    rw [hmap]
    have hvar := variance_of_integral_eq_zero (μ := gaussianReal 0 Q.toNNReal)
      (X := fun x : ℝ => x) measurable_id'.aemeasurable (by simp)
    rw [variance_fun_id_gaussianReal, Real.coe_toNNReal Q hQnn] at hvar
    exact hvar.symm
  have h1 : ∫ z, (Y z) ^ 2 ∂ν = ∫ y, y ^ 2 ∂(ν.map Y) :=
    (integral_map (f := fun y : ℝ => y ^ 2) hY_meas (by fun_prop)).symm
  have hgoal : ∫ z, (Y z) ^ 2 ∂ν = Q := by
    rw [h1, hsq]
  have hfun : (fun z : C(I, ℝ) => (Y z) ^ 2) = fun z => (z s + z t) ^ 2 := by
    ext z
    rw [hY_eq z]
  rw [← hfun, hgoal, hQ_eq]

private lemma integral_eval_mul_eq {μ : Measure (C(I, ℝ) × C(I, ℝ))}
    [IsProbabilityMeasure μ] {c : C(I, ℝ) → I → I → ℝ} (e : C(I, ℝ))
    (hgood : ∀ (k : ℕ) (t : Fin k → I) (θ : Fin k → ℝ),
      (∫ z, Complex.exp (Complex.I * ((∑ j, θ j * z (t j) : ℝ) : ℂ)) ∂μ.condKernel e) =
          (Real.exp (-(∑ i, ∑ j, θ i * θ j * c e (t i) (t j)) / 2) : ℂ) ∧
        0 ≤ ∑ i, ∑ j, θ i * θ j * c e (t i) (t j))
    (hsymm : ∀ s t, c e s t = c e t s) (s t : I) :
    ∫ z, z s * z t ∂μ.condKernel e = c e s t := by
  let ν := μ.condKernel e
  have hsum := integral_add_sq_eq e hgood hsymm s t
  have hs := integral_eval_sq_eq e hgood s
  have ht := integral_eval_sq_eq e hgood t
  have hms : MemLp (fun z : C(I, ℝ) => z s) 2 ν := memLp_eval e hgood s
  have hmt : MemLp (fun z : C(I, ℝ) => z t) 2 ν := memLp_eval e hgood t
  have hf_ss : (fun z : C(I, ℝ) => (z s) ^ 2) =
      (fun z : C(I, ℝ) => z s) * (fun z : C(I, ℝ) => z s) := by
    ext z
    simp [sq]
  have hf_tt : (fun z : C(I, ℝ) => (z t) ^ 2) =
      (fun z : C(I, ℝ) => z t) * (fun z : C(I, ℝ) => z t) := by
    ext z
    simp [sq]
  have hf_st : (fun z : C(I, ℝ) => z s * z t) =
      (fun z : C(I, ℝ) => z s) * (fun z : C(I, ℝ) => z t) := by
    ext z
    rfl
  have hint_ss : Integrable (fun z : C(I, ℝ) => (z s) ^ 2) ν := by
    rw [hf_ss]
    exact hms.integrable_mul hms
  have hint_tt : Integrable (fun z : C(I, ℝ) => (z t) ^ 2) ν := by
    rw [hf_tt]
    exact hmt.integrable_mul hmt
  have hint_st : Integrable (fun z : C(I, ℝ) => z s * z t) ν := by
    rw [hf_st]
    exact hms.integrable_mul hmt
  have hexpand : ∫ z, (z s + z t) ^ 2 ∂ν =
      ∫ z, (z s) ^ 2 ∂ν + 2 * ∫ z, z s * z t ∂ν + ∫ z, (z t) ^ 2 ∂ν := by
    have hfun : (fun z : C(I, ℝ) => (z s + z t) ^ 2) =
        fun z => (z s) ^ 2 + (2 : ℝ) * (z s * z t) + (z t) ^ 2 := by
      ext z
      ring
    have hf_mid : (fun z : C(I, ℝ) => (z s) ^ 2 + (2 : ℝ) * (z s * z t)) =
        (fun z : C(I, ℝ) => (z s) ^ 2) + (fun z : C(I, ℝ) => (2 : ℝ) * (z s * z t)) := by
      ext z
      rfl
    have hint_mid : Integrable (fun z : C(I, ℝ) => (z s) ^ 2 + (2 : ℝ) * (z s * z t)) ν := by
      rw [hf_mid]
      exact hint_ss.add (hint_st.const_mul 2)
    rw [hfun, integral_add hint_mid hint_tt, integral_add hint_ss (hint_st.const_mul 2),
      integral_const_mul]
  rw [hexpand, hs, ht] at hsum
  linarith

/-- **A conditional Gaussian process from characteristic functions.** Let `μ` be the law of a pair
`(e, z)` of continuous functions such that, given `e`, the characteristic functions of the vectors
`(z (t j))` are those of centred Gaussian vectors with covariance `c e`, where `c e` is continuous.
Then for almost every `e`, the conditional law of `z` given `e` is that of a centred Gaussian
process with covariance `c e`. -/
theorem ae_isGaussianProcess_condKernel {μ : Measure (C(I, ℝ) × C(I, ℝ))} [IsProbabilityMeasure μ]
    {c : C(I, ℝ) → I → I → ℝ}
    (hc : ∀ s t, Measurable fun e => c e s t)
    (hc' : ∀ e, Continuous fun p : I × I => c e p.1 p.2)
    (hsymm : ∀ e s t, c e s t = c e t s)
    (hpos : ∀ (k : ℕ) (t : Fin k → I) (θ : Fin k → ℝ),
      ∀ᵐ e ∂μ.fst, 0 ≤ ∑ i, ∑ j, θ i * θ j * c e (t i) (t j))
    (h : ∀ (k : ℕ) (t : Fin k → I) (θ : Fin k → ℝ) (f : C(I, ℝ) →ᵇ ℂ),
      ∫ p, f p.1 * Complex.exp (Complex.I * ((∑ j, θ j * p.2 (t j) : ℝ) : ℂ)) ∂μ =
        ∫ e, f e * (Real.exp (-(∑ i, ∑ j, θ i * θ j * c e (t i) (t j)) / 2) : ℂ) ∂μ.fst) :
    ∀ᵐ e ∂μ.fst, IsGaussianProcess (fun (t : I) (z : C(I, ℝ)) => z t) (μ.condKernel e) ∧
      (∀ t, ∫ z, z t ∂(μ.condKernel e) = 0) ∧
        ∀ s t, ∫ z, z s * z t ∂(μ.condKernel e) = c e s t := by
  have hae := ae_forall_cexp_eq_and_nonneg hc hc' hpos h
  filter_upwards [hae] with e hgood
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨fun s => hasGaussianLaw_restrict e hgood s⟩
  · intro t
    exact integral_eval_eq_zero e hgood t
  · intro s t
    exact integral_eval_mul_eq e hgood (hsymm e) s t

end BrownianMap

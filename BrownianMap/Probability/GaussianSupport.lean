/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Probability.PathLaws
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.Distributions.Fernique
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Support of a centred Gaussian law on continuous paths

This file proves that the support of the law of a centred Gaussian process with continuous
paths on `[0, 1]` is a linear subspace, characterizes it by continuous linear functionals
vanishing almost surely, and shows that it contains finite linear combinations of covariance
functions.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped unitInterval

namespace BrownianMap

variable {ν : Measure C(I, ℝ)}

private noncomputable def gaussianQuadForm (ν : Measure C(I, ℝ)) (S : Finset I) (a : I → ℝ) : ℝ :=
  ∑ t ∈ S, ∑ u ∈ S, a t * a u * ∫ z, z t * z u ∂ν

private lemma gaussianQuadForm_rotate (ν : Measure C(I, ℝ)) (S : Finset I) (a b : I → ℝ)
    (c d : ℝ) (hcd : c ^ 2 + d ^ 2 = 1) :
    gaussianQuadForm ν S (fun t => c * a t - d * b t) +
      gaussianQuadForm ν S (fun t => d * a t + c * b t) =
    gaussianQuadForm ν S a + gaussianQuadForm ν S b := by
  unfold gaussianQuadForm
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  conv_lhs =>
    enter [2, t]
    rw [← Finset.sum_add_distrib]
  conv_rhs =>
    enter [2, t]
    rw [← Finset.sum_add_distrib]
  have hpoint : ∀ t ∈ S, ∀ u ∈ S,
      ((c * a t - d * b t) * (c * a u - d * b u) * ∫ z, z t * z u ∂ν +
        (d * a t + c * b t) * (d * a u + c * b u) * ∫ z, z t * z u ∂ν)
      = (c ^ 2 + d ^ 2) *
        (a t * a u * ∫ z, z t * z u ∂ν + b t * b u * ∫ z, z t * z u ∂ν) := by
    intro t _ u _
    ring
  calc
    (∑ t ∈ S, ∑ u ∈ S,
        ((c * a t - d * b t) * (c * a u - d * b u) * ∫ z, z t * z u ∂ν +
          (d * a t + c * b t) * (d * a u + c * b u) * ∫ z, z t * z u ∂ν))
        = ∑ t ∈ S, ∑ u ∈ S, (c ^ 2 + d ^ 2) *
            (a t * a u * ∫ z, z t * z u ∂ν + b t * b u * ∫ z, z t * z u ∂ν) := by
          apply Finset.sum_congr rfl
          intro t ht
          apply Finset.sum_congr rfl
          intro u hu
          exact hpoint t ht u hu
    _ = (c ^ 2 + d ^ 2) * ∑ t ∈ S, ∑ u ∈ S,
          (a t * a u * ∫ z, z t * z u ∂ν + b t * b u * ∫ z, z t * z u ∂ν) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro t _
          rw [Finset.mul_sum]
    _ = ∑ t ∈ S, ∑ u ∈ S,
          (a t * a u * ∫ z, z t * z u ∂ν + b t * b u * ∫ z, z t * z u ∂ν) := by
          rw [hcd, one_mul]

private lemma sum_sumElim_split (s : Finset (I ⊕ I)) (a : I ⊕ I → ℝ)
    (p : C(I, ℝ) × C(I, ℝ)) :
    (∑ i ∈ s, a i * (match i with | .inl t => p.1 t | .inr t => p.2 t : ℝ))
      = (∑ t ∈ s.image (Sum.elim id id),
          (if Sum.inl t ∈ s then a (Sum.inl t) else 0) * p.1 t)
        + ∑ t ∈ s.image (Sum.elim id id),
          (if Sum.inr t ∈ s then a (Sum.inr t) else 0) * p.2 t := by
  classical
  let T : Finset I := s.image (Sum.elim id id)
  let f : I ⊕ I → ℝ := fun i =>
    a i * (match i with | .inl t => p.1 t | .inr t => p.2 t)
  have hmap : ∀ i ∈ s, (Sum.elim id id) i ∈ T := by
    intro i hi
    exact Finset.mem_image.mpr ⟨i, hi, rfl⟩
  have hfib := Finset.sum_fiberwise_of_maps_to hmap f
  rw [← hfib]
  rw [← Finset.sum_add_distrib]
  change (∑ j ∈ T, ∑ i ∈ s.filter (fun i => (Sum.elim id id) i = j), f i)
    = ∑ t ∈ T, ((if Sum.inl t ∈ s then a (Sum.inl t) else 0) * p.1 t
        + (if Sum.inr t ∈ s then a (Sum.inr t) else 0) * p.2 t)
  apply Finset.sum_congr rfl
  intro t _
  have hfiber :
      (∑ i ∈ s.filter (fun i => (Sum.elim id id) i = t), f i)
        = (if Sum.inl t ∈ s then a (Sum.inl t) else 0) * p.1 t
          + (if Sum.inr t ∈ s then a (Sum.inr t) else 0) * p.2 t := by
    by_cases h1 : Sum.inl t ∈ s <;> by_cases h2 : Sum.inr t ∈ s
    · have hset : s.filter (fun i => (Sum.elim id id) i = t)
          = {Sum.inl t, Sum.inr t} := by
        ext i
        rcases i with u | u <;> by_cases hu : u = t <;> simp [hu, h1, h2]
      rw [hset]
      simp [f, h1, h2]
    · have hset : s.filter (fun i => (Sum.elim id id) i = t)
          = {Sum.inl t} := by
        ext i
        rcases i with u | u <;> by_cases hu : u = t <;> simp [hu, h1, h2]
      rw [hset]
      simp [f, h1, h2]
    · have hset : s.filter (fun i => (Sum.elim id id) i = t)
          = {Sum.inr t} := by
        ext i
        rcases i with u | u <;> by_cases hu : u = t <;> simp [hu, h1, h2]
      rw [hset]
      simp [f, h1, h2]
    · have hset : s.filter (fun i => (Sum.elim id id) i = t) = ∅ := by
        ext i
        rcases i with u | u <;> by_cases hu : u = t <;> simp [hu, h1, h2]
      rw [hset]
      simp [h1, h2]
  exact hfiber

private lemma integral_cexp_prod
    (hg : IsGaussianProcess (fun (t : I) (z : C(I, ℝ)) => z t) ν)
    (h0 : ∀ t, ∫ z, z t ∂ν = 0) (S T : Finset I) (a b : I → ℝ) :
    ∫ p : C(I, ℝ) × C(I, ℝ),
      Complex.exp (Complex.I * (((∑ t ∈ S, a t * p.1 t) +
        ∑ t ∈ T, b t * p.2 t : ℝ) : ℂ)) ∂(ν.prod ν) =
      Complex.exp (-(gaussianQuadForm ν S a + gaussianQuadForm ν T b) / 2) := by
  have hν : IsProbabilityMeasure ν := hg.isProbabilityMeasure
  let f : C(I, ℝ) → ℂ := fun z => Complex.exp (Complex.I * ∑ t ∈ S, (a t * z t : ℝ))
  let g : C(I, ℝ) → ℂ := fun z => Complex.exp (Complex.I * ∑ t ∈ T, (b t * z t : ℝ))
  have hfun : (fun p : C(I, ℝ) × C(I, ℝ) =>
      Complex.exp (Complex.I * (((∑ t ∈ S, a t * p.1 t) +
        ∑ t ∈ T, b t * p.2 t : ℝ) : ℂ)))
      = fun p => f p.1 * g p.2 := by
    ext p
    rw [← Complex.exp_add]
    congr 1
    rw [Complex.ofReal_add, mul_add]
  rw [hfun, integral_prod_mul]
  have hf : ∫ z, f z ∂ν =
      Complex.exp (-(gaussianQuadForm ν S a) / 2) := by
    simpa [f, gaussianQuadForm] using
      integral_cexp_sum_of_isGaussianProcess hg h0 S a
  have hg' : ∫ z, g z ∂ν =
      Complex.exp (-(gaussianQuadForm ν T b) / 2) := by
    simpa [g, gaussianQuadForm] using
      integral_cexp_sum_of_isGaussianProcess hg h0 T b
  rw [hf, hg', ← Complex.exp_add]
  congr 1
  ring

private lemma map_rotation_prod_eq
    (hg : IsGaussianProcess (fun (t : I) (z : C(I, ℝ)) => z t) ν)
    (h0 : ∀ t, ∫ z, z t ∂ν = 0) (θ : ℝ) :
    (ν.prod ν).map (ContinuousLinearMap.rotation θ) = ν.prod ν := by
  have hν : IsProbabilityMeasure ν := hg.isProbabilityMeasure
  let X : I ⊕ I → C(C(I, ℝ) × C(I, ℝ), ℝ) :=
    Sum.elim
      (fun t => ⟨fun p => p.1 t, (continuous_eval_const t).comp continuous_fst⟩)
      (fun t => ⟨fun p => p.2 t, (continuous_eval_const t).comp continuous_snd⟩)
  refine ext_of_integral_cexp_sum (X := X)
    (μ := (ν.prod ν).map (ContinuousLinearMap.rotation θ)) (ν := ν.prod ν) ?_ ?_
  · intro x y hxy
    apply Prod.ext
    · ext t
      exact hxy (Sum.inl t)
    · ext t
      exact hxy (Sum.inr t)
  intro s a
  let c : ℝ := Real.cos θ
  let d : ℝ := Real.sin θ
  let T : Finset I := s.image (Sum.elim id id)
  let a1 : I → ℝ := fun t => if Sum.inl t ∈ s then a (Sum.inl t) else 0
  let a2 : I → ℝ := fun t => if Sum.inr t ∈ s then a (Sum.inr t) else 0
  let α : I → ℝ := fun t => c * a1 t - d * a2 t
  let β : I → ℝ := fun t => d * a1 t + c * a2 t
  let F : C(I, ℝ) × C(I, ℝ) → ℂ := fun p =>
    Complex.exp (Complex.I * ∑ i ∈ s, (a i * X i p : ℝ))
  have hrot_coord1 : ∀ (p : C(I, ℝ) × C(I, ℝ)) (t : I),
      (ContinuousLinearMap.rotation θ p).1 t = c * p.1 t + d * p.2 t := by
    intro p t
    simp [ContinuousLinearMap.rotation_apply, c, d]
  have hrot_coord2 : ∀ (p : C(I, ℝ) × C(I, ℝ)) (t : I),
      (ContinuousLinearMap.rotation θ p).2 t = -d * p.1 t + c * p.2 t := by
    intro p t
    simp [ContinuousLinearMap.rotation_apply, c, d]
  have hrot_sum : ∀ p : C(I, ℝ) × C(I, ℝ),
      (∑ i ∈ s, a i * X i (ContinuousLinearMap.rotation θ p))
        = (∑ t ∈ T, α t * p.1 t) + ∑ t ∈ T, β t * p.2 t := by
    intro p
    rw [show (∑ i ∈ s, a i * X i (ContinuousLinearMap.rotation θ p)) =
        ∑ i ∈ s, a i * (match i with
          | Sum.inl t => (ContinuousLinearMap.rotation θ p).1 t
          | Sum.inr t => (ContinuousLinearMap.rotation θ p).2 t : ℝ) from by
      apply Finset.sum_congr rfl
      intro i _
      cases i <;> rfl]
    change (∑ i ∈ s, a i * (match i with
        | Sum.inl t => (ContinuousLinearMap.rotation θ p).1 t
        | Sum.inr t => (ContinuousLinearMap.rotation θ p).2 t : ℝ))
      = (∑ t ∈ T, α t * p.1 t) + ∑ t ∈ T, β t * p.2 t
    rw [sum_sumElim_split s a (ContinuousLinearMap.rotation θ p)]
    simp_rw [hrot_coord1 p, hrot_coord2 p]
    conv_lhs => rw [← Finset.sum_add_distrib]
    conv_rhs => rw [← Finset.sum_add_distrib]
    change (∑ t ∈ T,
        ((if Sum.inl t ∈ s then a (Sum.inl t) else 0) * (c * p.1 t + d * p.2 t) +
          (if Sum.inr t ∈ s then a (Sum.inr t) else 0) * (-d * p.1 t + c * p.2 t)))
      = ∑ t ∈ T, (α t * p.1 t + β t * p.2 t)
    apply Finset.sum_congr rfl
    intro t _
    simp only [α, β, a1, a2]
    ring
  have hsum_prod : ∀ p : C(I, ℝ) × C(I, ℝ),
      (∑ i ∈ s, a i * X i p) =
        (∑ t ∈ T, a1 t * p.1 t) + ∑ t ∈ T, a2 t * p.2 t := by
    intro p
    rw [show (∑ i ∈ s, a i * X i p) =
        ∑ i ∈ s, a i * (match i with
          | Sum.inl t => p.1 t
          | Sum.inr t => p.2 t : ℝ) from by
      apply Finset.sum_congr rfl
      intro i _
      cases i <;> rfl]
    change (∑ i ∈ s, a i * (match i with
        | Sum.inl t => p.1 t
        | Sum.inr t => p.2 t : ℝ))
      = (∑ t ∈ T, a1 t * p.1 t) + ∑ t ∈ T, a2 t * p.2 t
    exact sum_sumElim_split s a p
  have hint_map : ∫ p, F p ∂((ν.prod ν).map (ContinuousLinearMap.rotation θ)) =
      ∫ p, F (ContinuousLinearMap.rotation θ p) ∂(ν.prod ν) := by
    rw [integral_map (ContinuousLinearMap.rotation θ).continuous.measurable.aemeasurable]
    exact (by fun_prop : Continuous F).aestronglyMeasurable
  have hquad : gaussianQuadForm ν T α + gaussianQuadForm ν T β =
      gaussianQuadForm ν T a1 + gaussianQuadForm ν T a2 := by
    exact gaussianQuadForm_rotate ν T a1 a2 c d (Real.cos_sq_add_sin_sq θ)
  calc
    ∫ p, F p ∂((ν.prod ν).map (ContinuousLinearMap.rotation θ))
        = ∫ p, F (ContinuousLinearMap.rotation θ p) ∂(ν.prod ν) := hint_map
    _ = ∫ p : C(I, ℝ) × C(I, ℝ),
          Complex.exp (Complex.I * (((∑ t ∈ T, α t * p.1 t) +
            ∑ t ∈ T, β t * p.2 t : ℝ) : ℂ)) ∂(ν.prod ν) := by
          apply integral_congr_ae
          filter_upwards with p
          simp only [F]
          rw [hrot_sum p]
    _ = Complex.exp (-(gaussianQuadForm ν T α + gaussianQuadForm ν T β) / 2) :=
          integral_cexp_prod hg h0 T T α β
    _ = Complex.exp (-(gaussianQuadForm ν T a1 + gaussianQuadForm ν T a2) / 2) := by
          have hq : ((gaussianQuadForm ν T α + gaussianQuadForm ν T β : ℝ) : ℂ) =
              ((gaussianQuadForm ν T a1 + gaussianQuadForm ν T a2 : ℝ) : ℂ) := by rw [hquad]
          simpa only [Complex.ofReal_add] using
            congrArg (fun x : ℂ => Complex.exp (-x / 2)) hq
    _ = ∫ p : C(I, ℝ) × C(I, ℝ),
          Complex.exp (Complex.I * (((∑ t ∈ T, a1 t * p.1 t) +
            ∑ t ∈ T, a2 t * p.2 t : ℝ) : ℂ)) ∂(ν.prod ν) :=
          (integral_cexp_prod hg h0 T T a1 a2).symm
    _ = ∫ p, F p ∂(ν.prod ν) := by
          apply integral_congr_ae
          filter_upwards with p
          simp only [F]
          rw [hsum_prod p]

private lemma cos_sin_three_pi_div_four :
    Real.cos (3 * Real.pi / 4) + Real.sin (3 * Real.pi / 4) = 0 := by
  have h : (3 * Real.pi / 4 : ℝ) = Real.pi - Real.pi / 4 := by ring
  rw [h, Real.cos_sub, Real.sin_sub, Real.cos_pi, Real.sin_pi,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  ring

private lemma rotation_mem_support
    (hg : IsGaussianProcess (fun (t : I) (z : C(I, ℝ)) => z t) ν)
    (h0 : ∀ t, ∫ z, z t ∂ν = 0) {x y : C(I, ℝ)}
    (hx : x ∈ ν.support) (hy : y ∈ ν.support) (θ : ℝ) :
    Real.cos θ • x + Real.sin θ • y ∈ ν.support := by
  have hν : IsProbabilityMeasure ν := hg.isProbabilityMeasure
  rw [Measure.support_eq_forall_isOpen] at hx hy ⊢
  intro U hzU hUopen
  let rot : C(I, ℝ) × C(I, ℝ) →L[ℝ] C(I, ℝ) × C(I, ℝ) :=
    ContinuousLinearMap.rotation θ
  let A : Set (C(I, ℝ) × C(I, ℝ)) := rot ⁻¹' (U ×ˢ Set.univ)
  have hAopen : IsOpen A := hUopen.prod isOpen_univ |>.preimage rot.continuous
  have hxyA : (x, y) ∈ A := by
    change rot (x, y) ∈ U ×ˢ Set.univ
    rw [ContinuousLinearMap.rotation_apply]
    constructor
    · simpa [rot] using hzU
    · trivial
  obtain ⟨V, W, hVopen, hWopen, hxV, hyW, hVW⟩ := isOpen_prod_iff.mp hAopen x y hxyA
  have hxpos : 0 < ν V := hx V hxV hVopen
  have hypos : 0 < ν W := hy W hyW hWopen
  have hprodpos : 0 < (ν.prod ν) (V ×ˢ W) := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos hxpos.ne' hypos.ne'
  have hrot : (ν.prod ν).map rot = ν.prod ν := map_rotation_prod_eq hg h0 θ
  have hmap_apply : (ν.prod ν) (rot ⁻¹' (U ×ˢ Set.univ)) =
      ((ν.prod ν).map rot) (U ×ˢ Set.univ) :=
    (Measure.map_apply rot.continuous.measurable
      (hUopen.measurableSet.prod MeasurableSet.univ)).symm
  have heq : (ν.prod ν) (rot ⁻¹' (U ×ˢ Set.univ)) = ν U := by
    calc
      (ν.prod ν) (rot ⁻¹' (U ×ˢ Set.univ))
          = ((ν.prod ν).map rot) (U ×ˢ Set.univ) := hmap_apply
      _ = (ν.prod ν) (U ×ˢ Set.univ) := by rw [hrot]
      _ = ν U := by
            rw [Measure.prod_prod, measure_univ, mul_one]
  have hle : (ν.prod ν) (V ×ˢ W) ≤ ν U := (measure_mono hVW).trans_eq heq
  exact lt_of_lt_of_le hprodpos hle

private lemma zero_mem_support
    (hg : IsGaussianProcess (fun (t : I) (z : C(I, ℝ)) => z t) ν)
    (h0 : ∀ t, ∫ z, z t ∂ν = 0) :
    (0 : C(I, ℝ)) ∈ ν.support := by
  have hν : IsProbabilityMeasure ν := hg.isProbabilityMeasure
  have hne : ν ≠ 0 := by
    intro hν
    have huniv : ν Set.univ = 1 := measure_univ
    rw [hν] at huniv
    simp at huniv
  obtain ⟨x, hx⟩ := Measure.nonempty_support hne
  have h := rotation_mem_support hg h0 hx hx (3 * Real.pi / 4)
  have heq : Real.cos (3 * Real.pi / 4) • x + Real.sin (3 * Real.pi / 4) • x = 0 := by
    rw [← add_smul, cos_sin_three_pi_div_four, zero_smul]
  rwa [heq] at h

private lemma smul_mem_support_of_abs_le_one
    (hg : IsGaussianProcess (fun (t : I) (z : C(I, ℝ)) => z t) ν)
    (h0 : ∀ t, ∫ z, z t ∂ν = 0) {x : C(I, ℝ)} (hx : x ∈ ν.support)
    {c : ℝ} (hc : |c| ≤ 1) : c • x ∈ ν.support := by
  have hzero := zero_mem_support hg h0
  have h := rotation_mem_support hg h0 hx hzero (Real.arccos c)
  have hcos : Real.cos (Real.arccos c) = c :=
    Real.cos_arccos (abs_le.mp hc).1 (abs_le.mp hc).2
  have heq : Real.cos (Real.arccos c) • x + Real.sin (Real.arccos c) • 0 = c • x := by
    simp [hcos]
  rwa [heq] at h

private lemma sqrt_two_smul_mem_support
    (hg : IsGaussianProcess (fun (t : I) (z : C(I, ℝ)) => z t) ν)
    (h0 : ∀ t, ∫ z, z t ∂ν = 0) {x : C(I, ℝ)} (hx : x ∈ ν.support) :
    Real.sqrt 2 • x ∈ ν.support := by
  have h := rotation_mem_support hg h0 hx hx (Real.pi / 4)
  have heq : Real.cos (Real.pi / 4) • x + Real.sin (Real.pi / 4) • x = Real.sqrt 2 • x := by
    rw [Real.cos_pi_div_four, Real.sin_pi_div_four, ← add_smul]
    congr 1
    ring
  rwa [heq] at h

private lemma add_mem_support
    (hg : IsGaussianProcess (fun (t : I) (z : C(I, ℝ)) => z t) ν)
    (h0 : ∀ t, ∫ z, z t ∂ν = 0) {x y : C(I, ℝ)}
    (hx : x ∈ ν.support) (hy : y ∈ ν.support) : x + y ∈ ν.support := by
  have h := rotation_mem_support hg h0 hx hy (Real.pi / 4)
  have hsqrt := sqrt_two_smul_mem_support hg h0 h
  have hsqrt2 : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
    rw [← mul_div_assoc, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have heq : Real.sqrt 2 •
      (Real.cos (Real.pi / 4) • x + Real.sin (Real.pi / 4) • y) = x + y := by
    rw [Real.cos_pi_div_four, Real.sin_pi_div_four, smul_add, smul_smul, smul_smul, hsqrt2]
    simp
  rwa [heq] at hsqrt

private lemma smul_mem_support
    (hg : IsGaussianProcess (fun (t : I) (z : C(I, ℝ)) => z t) ν)
    (h0 : ∀ t, ∫ z, z t ∂ν = 0) {x : C(I, ℝ)} (hx : x ∈ ν.support) (c : ℝ) :
    c • x ∈ ν.support := by
  obtain ⟨n, hn_lt⟩ := exists_nat_gt |c|
  have hnpos : (0 : ℝ) < n := lt_of_le_of_lt (abs_nonneg c) hn_lt
  have hnne : (n : ℝ) ≠ 0 := ne_of_gt hnpos
  let d : ℝ := c / (n : ℝ)
  have hd_abs : |d| ≤ 1 := by
    change |c / (n : ℝ)| ≤ 1
    rw [abs_div, abs_of_pos hnpos, div_le_one hnpos]
    exact hn_lt.le
  have hsmall : d • x ∈ ν.support := smul_mem_support_of_abs_le_one hg h0 hx hd_abs
  have hiter : ∀ k : ℕ, (k : ℝ) • (d • x) ∈ ν.support := by
    intro k
    induction k with
    | zero => simpa using zero_mem_support hg h0
    | succ k ih =>
        have hstep : (k : ℝ) • (d • x) + d • x ∈ ν.support :=
          add_mem_support hg h0 ih hsmall
        simpa [Nat.cast_succ, add_smul] using hstep
  have hfinal : (n : ℝ) • (d • x) ∈ ν.support := hiter n
  have hdeq : (n : ℝ) • (d • x) = c • x := by
    rw [smul_smul]
    change ((n : ℝ) * (c / (n : ℝ))) • x = c • x
    congr 1
    field_simp [hnne]
  rwa [hdeq] at hfinal

private lemma integrable_norm_sq_of_integrable_exp_sq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [OpensMeasurableSpace E]
    {μ : Measure E} [IsFiniteMeasure μ] {K : ℝ} (hK : 0 < K)
    (h : Integrable (fun z : E => Real.exp (K * ‖z‖ ^ 2)) μ) :
    Integrable (fun z : E => ‖z‖ ^ 2) μ := by
  have hg : Integrable (fun z : E => Real.exp (K * ‖z‖ ^ 2) / K) μ := h.div_const K
  refine hg.mono ?_ ?_
  · exact (by fun_prop : Continuous fun z : E => ‖z‖ ^ 2).aestronglyMeasurable
  · filter_upwards with z
    have hzle : K * ‖z‖ ^ 2 ≤ Real.exp (K * ‖z‖ ^ 2) := by
      have := Real.add_one_le_exp (K * ‖z‖ ^ 2)
      linarith
    have hbound : ‖z‖ ^ 2 ≤ Real.exp (K * ‖z‖ ^ 2) / K := by
      rw [le_div_iff₀ hK]
      linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
      abs_of_nonneg (div_nonneg (Real.exp_pos _).le hK.le)]
    exact hbound

private lemma integrable_smul_eval
    {ν : Measure C(I, ℝ)} (hnorm2 : Integrable (fun z : C(I, ℝ) => ‖z‖ ^ 2) ν)
    (u : I) : Integrable (fun z : C(I, ℝ) => z u • z) ν := by
  refine hnorm2.mono ?_ ?_
  · exact (by fun_prop : Continuous fun z : C(I, ℝ) => z u • z).aestronglyMeasurable
  · filter_upwards with z
    calc
      ‖z u • z‖ = ‖z u‖ * ‖z‖ := norm_smul _ _
      _ ≤ ‖z‖ * ‖z‖ := by
            gcongr
            exact z.norm_coe_le_norm u
      _ = ‖‖z‖ ^ 2‖ := by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]

/-- **The support of a centred Gaussian law is a linear subspace.** Here the law is that of a
centred Gaussian process with continuous paths on `[0, 1]`. -/
theorem exists_submodule_coe_eq_support
    (hg : IsGaussianProcess (fun (t : I) (z : C(I, ℝ)) => z t) ν)
    (h0 : ∀ t, ∫ z, z t ∂ν = 0) :
    ∃ S : Submodule ℝ C(I, ℝ), (S : Set C(I, ℝ)) = ν.support := by
  let S : Submodule ℝ C(I, ℝ) :=
    { carrier := ν.support
      zero_mem' := zero_mem_support hg h0
      add_mem' := fun {_ _} hx hy => add_mem_support hg h0 hx hy
      smul_mem' := fun c {_} hx => smul_mem_support hg h0 hx c }
  exact ⟨S, rfl⟩

/-- A path is in the support of a centred Gaussian law if every continuous linear functional
that vanishes almost surely vanishes at this path. -/
theorem mem_support_of_forall_dual
    (hg : IsGaussianProcess (fun (t : I) (z : C(I, ℝ)) => z t) ν)
    (h0 : ∀ t, ∫ z, z t ∂ν = 0) {x : C(I, ℝ)}
    (hx : ∀ L : StrongDual ℝ C(I, ℝ), (∀ᵐ z ∂ν, L z = 0) → L x = 0) :
    x ∈ ν.support := by
  by_contra hxnot
  obtain ⟨S, hS⟩ := exists_submodule_coe_eq_support hg h0
  have hxnotS : x ∉ (S : Set C(I, ℝ)) := by
    rwa [hS]
  have hclosed : IsClosed (S : Set C(I, ℝ)) := by
    rw [hS]
    exact Measure.isClosed_support
  obtain ⟨L, u, hLu, huLx⟩ := geometric_hahn_banach_closed_point S.convex hclosed hxnotS
  have hu_pos : 0 < u := by
    have h0S : (0 : C(I, ℝ)) ∈ (S : Set C(I, ℝ)) := S.zero_mem
    simpa using hLu 0 h0S
  have hL_zero : ∀ a ∈ (S : Set C(I, ℝ)), L a = 0 := by
    intro a ha
    by_contra hLa
    let c : ℝ := u / L a
    have hc_eq : c * L a = u := by
      dsimp only [c]
      field_simp [hLa]
    have hca : c • a ∈ (S : Set C(I, ℝ)) := S.smul_mem c ha
    have hlt : L (c • a) < u := hLu (c • a) hca
    have hLca : L (c • a) = u := by
      rw [map_smul]
      exact hc_eq
    rw [hLca] at hlt
    exact lt_irrefl u hlt
  have hL_ae : ∀ᵐ z ∂ν, L z = 0 := by
    filter_upwards [Measure.support_mem_ae (μ := ν)] with z hz
    apply hL_zero
    rwa [hS]
  have hLx : L x = 0 := hx L hL_ae
  rw [hLx] at huLx
  exact (not_lt_of_ge hu_pos.le) huLx

/-- **Covariances are in the support.** The support of the law of a centred Gaussian process
with continuous paths contains the finite linear combinations of the functions
`t ↦ E[Z_u Z_t]`. -/
theorem mem_support_of_eq_sum_covariance
    (hg : IsGaussianProcess (fun (t : I) (z : C(I, ℝ)) => z t) ν)
    (h0 : ∀ t, ∫ z, z t ∂ν = 0) (s : Finset I) (a : I → ℝ)
    {x : C(I, ℝ)} (hx : ∀ t, x t = ∑ u ∈ s, a u * ∫ z, z u * z t ∂ν) :
    x ∈ ν.support := by
  have hν : IsProbabilityMeasure ν := hg.isProbabilityMeasure
  have hrot : (ν.prod ν).map (ContinuousLinearMap.rotation (-(Real.pi / 4))) =
      ν.prod ν := map_rotation_prod_eq hg h0 (-(Real.pi / 4))
  obtain ⟨K, hKpos, hKint⟩ :=
    ProbabilityTheory.exists_integrable_exp_sq_of_map_rotation_eq_self hrot
  have hnorm2 : Integrable (fun z : C(I, ℝ) => ‖z‖ ^ 2) ν :=
    integrable_norm_sq_of_integrable_exp_sq hKpos hKint
  have hF_eval (u t : I) :
      (∫ z, z u • z ∂ν) t = ∫ z, z u * z t ∂ν := by
    have hint := integrable_smul_eval hnorm2 u
    have h := ContinuousLinearMap.integral_comp_comm
      (ContinuousMap.evalCLM (R := ℝ) t) hint
    change ContinuousMap.evalCLM (R := ℝ) t (∫ z, z u • z ∂ν) =
      ∫ z, z u * z t ∂ν
    rw [← h]
    apply integral_congr_ae
    filter_upwards with z
    simp [ContinuousMap.evalCLM_apply]
  have hx_eq : x = ∑ u ∈ s, a u • (∫ z, z u • z ∂ν) := by
    ext t
    rw [hx t]
    simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.coe_smul,
      Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro u _
    rw [hF_eval u t]
  refine mem_support_of_forall_dual hg h0 ?_
  intro L hL
  rw [hx_eq]
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro u _
  rw [map_smul]
  have hL_int : L (∫ z, z u • z ∂ν) = 0 := by
    have hint := integrable_smul_eval hnorm2 u
    rw [← ContinuousLinearMap.integral_comp_comm L hint]
    have hfun : (fun z : C(I, ℝ) => L (z u • z)) = fun z => z u • L z := by
      ext z
      rw [map_smul]
    rw [hfun]
    apply integral_eq_zero_of_ae
    filter_upwards [hL] with z hz
    simp [hz]
  rw [hL_int, smul_zero]

end BrownianMap

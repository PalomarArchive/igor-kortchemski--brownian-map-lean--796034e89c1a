/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Algebra.Star.Subalgebra
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Topology.Bases
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.Hom.ContinuousEvalConst
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.UnitInterval

/-!
# Laws determined by characteristic functions and Gaussian laws on continuous paths

This file proves that a finite measure on a Polish space is determined by the characteristic
functions of a separating family of continuous functions, that a tight sequence of laws converges
when those characteristic functions converge to those of a law, and that a centred Gaussian law on
continuous paths is determined by its covariance.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BoundedContinuousFunction

namespace BrownianMap

section Helpers

variable {E ι : Type*} [TopologicalSpace E]

/-- The bounded continuous function `x ↦ exp (I * ∑ i ∈ s, a i * X i x)`. -/
private noncomputable def cexpSumBCF (X : ι → C(E, ℝ)) (s : Finset ι) (a : ι → ℝ) :
    E →ᵇ ℂ :=
  BoundedContinuousFunction.mkOfBound
    { toFun := fun x ↦ Complex.exp (Complex.I * ∑ i ∈ s, ((a i * X i x : ℝ) : ℂ))
      continuous_toFun := by
        have hsum : Continuous fun x : E ↦ ∑ i ∈ s, ((a i * X i x : ℝ) : ℂ) :=
          continuous_finsetSum s fun i _ ↦
            Complex.continuous_ofReal.comp (continuous_const.mul (X i).continuous)
        exact Complex.continuous_exp.comp (continuous_const.mul hsum) }
    2 (by
      intro x y
      calc
        dist (Complex.exp (Complex.I * ∑ i ∈ s, ((a i * X i x : ℝ) : ℂ)))
            (Complex.exp (Complex.I * ((∑ i ∈ s, (a i * X i y : ℝ)) : ℂ)))
            = ‖Complex.exp (Complex.I * ∑ i ∈ s, ((a i * X i x : ℝ) : ℂ)) -
                Complex.exp (Complex.I * ((∑ i ∈ s, (a i * X i y : ℝ)) : ℂ))‖ :=
              dist_eq_norm _ _
        _ ≤ ‖Complex.exp (Complex.I * ∑ i ∈ s, ((a i * X i x : ℝ) : ℂ))‖ +
              ‖Complex.exp (Complex.I * ((∑ i ∈ s, (a i * X i y : ℝ)) : ℂ))‖ :=
              norm_sub_le _ _
        _ = 1 + 1 := by
          simp only [← Complex.ofReal_sum, Complex.norm_exp_I_mul_ofReal]
        _ = 2 := by norm_num)

@[simp] private lemma cexpSumBCF_apply (X : ι → C(E, ℝ)) (s : Finset ι) (a : ι → ℝ) (x : E) :
    cexpSumBCF X s a x =
      Complex.exp (Complex.I * ∑ i ∈ s, ((a i * X i x : ℝ) : ℂ)) := rfl

private lemma cexpSumBCF_mul (X : ι → C(E, ℝ)) [DecidableEq ι] (s t : Finset ι) (a b : ι → ℝ) :
    cexpSumBCF X s a * cexpSumBCF X t b =
      cexpSumBCF X (s ∪ t)
        (fun i ↦ (if i ∈ s then a i else 0) + (if i ∈ t then b i else 0)) := by
  ext x
  simp only [BoundedContinuousFunction.mul_apply, cexpSumBCF_apply, ← Complex.exp_add]
  congr 1
  have hreal :
      (∑ i ∈ s, a i * X i x) + (∑ i ∈ t, b i * X i x) =
        ∑ i ∈ s ∪ t,
          (((if i ∈ s then a i else 0) + (if i ∈ t then b i else 0)) * X i x) := by
    have h1 :
        (∑ i ∈ s ∪ t, if i ∈ s then a i * X i x else 0) =
          ∑ i ∈ s, a i * X i x := by
      rw [Finset.sum_ite_mem]
      congr 1
      ext i
      simp
    have h2 :
        (∑ i ∈ s ∪ t, if i ∈ t then b i * X i x else 0) =
          ∑ i ∈ t, b i * X i x := by
      rw [Finset.sum_ite_mem]
      congr 1
      ext i
      simp
    calc
      (∑ i ∈ s, a i * X i x) + (∑ i ∈ t, b i * X i x)
          = (∑ i ∈ s ∪ t, if i ∈ s then a i * X i x else 0) +
              (∑ i ∈ s ∪ t, if i ∈ t then b i * X i x else 0) := by
            rw [h1, h2]
      _ = ∑ i ∈ s ∪ t,
            (((if i ∈ s then a i else 0) + (if i ∈ t then b i else 0)) * X i x) := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro i _
            split_ifs <;> ring
  rw [← mul_add]
  simp only [← Complex.ofReal_sum, ← Complex.ofReal_add]
  rw [hreal]

private lemma cexpSumBCF_star (X : ι → C(E, ℝ)) (s : Finset ι) (a : ι → ℝ) :
    star (cexpSumBCF X s a) = cexpSumBCF X s (fun i ↦ -a i) := by
  ext x
  rw [BoundedContinuousFunction.star_apply, cexpSumBCF_apply, cexpSumBCF_apply]
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_I, map_sum]
  simp only [Complex.conj_ofReal]
  rw [← Complex.ofReal_sum, ← Complex.ofReal_sum]
  have hneg : -(∑ i ∈ s, a i * X i x) = ∑ i ∈ s, (-a i) * X i x := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [← hneg, Complex.ofReal_neg]
  ring

private def expSet (X : ι → C(E, ℝ)) : Set (E →ᵇ ℂ) :=
  Set.range fun p : Finset ι × (ι → ℝ) ↦ cexpSumBCF X p.1 p.2

private lemma one_mem_expSet (X : ι → C(E, ℝ)) : (1 : E →ᵇ ℂ) ∈ expSet X := by
  refine ⟨(∅, fun _ ↦ 0), ?_⟩
  ext x
  simp [cexpSumBCF_apply]

private lemma mul_mem_expSet (X : ι → C(E, ℝ)) {f g : E →ᵇ ℂ}
    (hf : f ∈ expSet X) (hg : g ∈ expSet X) : f * g ∈ expSet X := by
  classical
  rcases hf with ⟨p, rfl⟩
  rcases hg with ⟨q, rfl⟩
  exact ⟨(p.1 ∪ q.1,
    fun i ↦ (if i ∈ p.1 then p.2 i else 0) + (if i ∈ q.1 then q.2 i else 0)),
    (cexpSumBCF_mul X p.1 q.1 p.2 q.2).symm⟩

private lemma star_mem_expSet (X : ι → C(E, ℝ)) {f : E →ᵇ ℂ} (hf : f ∈ expSet X) :
    star f ∈ expSet X := by
  rcases hf with ⟨p, rfl⟩
  exact ⟨(p.1, fun i ↦ -p.2 i), (cexpSumBCF_star X p.1 p.2).symm⟩

private def expSubmonoid (X : ι → C(E, ℝ)) : Submonoid (E →ᵇ ℂ) where
  carrier := expSet X
  one_mem' := one_mem_expSet X
  mul_mem' := mul_mem_expSet X

private lemma closure_expSet_eq (X : ι → C(E, ℝ)) :
    Submonoid.closure (expSet X ∪ star (expSet X)) = expSubmonoid X := by
  apply le_antisymm
  · rw [Submonoid.closure_le]
    rintro x (hx | hx)
    · exact hx
    · exact star_star x ▸ star_mem_expSet X hx
  · intro x hx
    exact Submonoid.subset_closure (Or.inl hx)

private noncomputable def expAlgebra (X : ι → C(E, ℝ)) : StarSubalgebra ℂ (E →ᵇ ℂ) :=
  StarAlgebra.adjoin ℂ (expSet X)

private lemma mem_span_of_mem_expAlgebra (X : ι → C(E, ℝ)) {g : E →ᵇ ℂ}
    (hg : g ∈ expAlgebra X) : g ∈ Submodule.span ℂ (expSet X) := by
  have h := StarAlgebra.adjoin_eq_span (R := ℂ) (expSet X)
  have hg' : g ∈ Subalgebra.toSubmodule (StarAlgebra.adjoin ℂ (expSet X)).toSubalgebra := hg
  rw [h, closure_expSet_eq X] at hg'
  exact hg'

private lemma exp_I_mul_ne_of_sub_eq_pi {u v : ℝ} (h : u - v = Real.pi) :
    Complex.exp (Complex.I * (u : ℂ)) ≠ Complex.exp (Complex.I * (v : ℂ)) := by
  intro heq
  have h1 : Complex.exp (Complex.I * (u : ℂ) - Complex.I * (v : ℂ)) = 1 := by
    rw [Complex.exp_sub, heq, div_self (Complex.exp_ne_zero _)]
  have h2 : Complex.I * (u : ℂ) - Complex.I * (v : ℂ) = Complex.I * (Real.pi : ℂ) := by
    rw [← mul_sub, ← Complex.ofReal_sub, h]
  rw [h2] at h1
  have hpi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [mul_comm, Complex.exp_ofReal_mul_I, Real.cos_pi, Real.sin_pi]
    simp
  rw [hpi] at h1
  norm_num at h1

private lemma separatesPoints_expAlgebra (X : ι → C(E, ℝ))
    (hX : ∀ x y, (∀ i, X i x = X i y) → x = y) :
    ((expAlgebra X).map (BoundedContinuousFunction.toContinuousMapStarₐ ℂ)).SeparatesPoints := by
  classical
  intro x y hxy
  obtain ⟨i, hi⟩ : ∃ i, X i x ≠ X i y := by
    by_contra h
    exact hxy (hX x y fun i ↦ by
      by_contra hne
      exact h ⟨i, hne⟩)
  let a : ι → ℝ := fun j ↦ if j = i then Real.pi / (X i x - X i y) else 0
  let f : E →ᵇ ℂ := cexpSumBCF X {i} a
  have hf : f ∈ expAlgebra X :=
    StarAlgebra.subset_adjoin ℂ (expSet X) ⟨({i}, a), rfl⟩
  let g : C(E, ℂ) := BoundedContinuousFunction.toContinuousMapStarₐ ℂ f
  have hg : g ∈ (expAlgebra X).map (BoundedContinuousFunction.toContinuousMapStarₐ ℂ) :=
    ⟨f, hf, rfl⟩
  refine ⟨g, ⟨g, hg, rfl⟩, ?_⟩
  change f x ≠ f y
  simp only [f, cexpSumBCF_apply, Finset.sum_singleton]
  apply exp_I_mul_ne_of_sub_eq_pi
  have hd : X i x - X i y ≠ 0 := sub_ne_zero.mpr hi
  have hcalc :
      (Real.pi / (X i x - X i y)) * X i x -
          (Real.pi / (X i x - X i y)) * X i y = Real.pi := by
    calc
      (Real.pi / (X i x - X i y)) * X i x -
          (Real.pi / (X i x - X i y)) * X i y
          = (Real.pi / (X i x - X i y)) * (X i x - X i y) := by ring
      _ = Real.pi := by field_simp [hd]
  simpa [a] using hcalc

private lemma integral_bcf_add [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsFiniteMeasure μ] (f g : E →ᵇ ℂ) :
    ∫ x, (f + g : E →ᵇ ℂ) x ∂μ = ∫ x, f x ∂μ + ∫ x, g x ∂μ := by
  have hf : Integrable (f : E → ℂ) μ := BoundedContinuousFunction.integrable μ f
  have hg : Integrable (g : E → ℂ) μ := BoundedContinuousFunction.integrable μ g
  simpa [BoundedContinuousFunction.coe_add] using integral_add hf hg

private lemma integral_bcf_smul [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsFiniteMeasure μ] (c : ℂ) (f : E →ᵇ ℂ) :
    ∫ x, (c • f : E →ᵇ ℂ) x ∂μ = c * ∫ x, f x ∂μ := by
  simpa [BoundedContinuousFunction.smul_apply] using
    MeasureTheory.integral_const_mul c (f : E → ℂ)

end Helpers

private def evalCM (t : unitInterval) : C(C(unitInterval, ℝ), ℝ) :=
  ⟨fun z ↦ z t, continuous_eval_const t⟩

@[simp] private lemma evalCM_apply (t : unitInterval) (z : C(unitInterval, ℝ)) :
    evalCM t z = z t := rfl

section Polish

variable {E ι : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
  (X : ι → C(E, ℝ))

/-- Two finite measures on a Polish space are equal if the finite linear combinations of a family of
continuous functions that separates the points have the same characteristic functions. -/
theorem ext_of_integral_cexp_sum (hX : ∀ x y, (∀ i, X i x = X i y) → x = y)
    {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ (s : Finset ι) (a : ι → ℝ),
      ∫ x, Complex.exp (Complex.I * ∑ i ∈ s, (a i * X i x : ℝ)) ∂μ =
      ∫ x, Complex.exp (Complex.I * ∑ i ∈ s, (a i * X i x : ℝ)) ∂ν) : μ = ν := by
  refine MeasureTheory.ext_of_forall_mem_subalgebra_integral_eq_of_polish
    (𝕜 := ℂ) (A := expAlgebra X) (separatesPoints_expAlgebra X hX) ?_
  intro g hg
  have hgspan : g ∈ Submodule.span ℂ (expSet X) := mem_span_of_mem_expAlgebra X hg
  refine Submodule.span_induction
    (p := fun (g : E →ᵇ ℂ) _ ↦
      ∫ x, (g : E → ℂ) x ∂μ = ∫ x, (g : E → ℂ) x ∂ν) ?_ ?_ ?_ ?_ hgspan
  · intro f hf
    rcases hf with ⟨p, rfl⟩
    simpa [cexpSumBCF_apply] using h p.1 p.2
  · simp
  · intro f g _ _ ihf ihg
    rw [integral_bcf_add (μ := μ) f g, integral_bcf_add (μ := ν) f g, ihf, ihg]
  · intro c f _ ihf
    rw [integral_bcf_smul (μ := μ) c f, integral_bcf_smul (μ := ν) c f, ihf]

/-- A tight sequence of laws converges to `ν` if, for every finite linear combination of the
separating family, its characteristic functions converge to that of `ν`. -/
theorem tendsto_of_isTightMeasureSet_of_tendsto_integral_cexp_sum
    (hX : ∀ x y, (∀ i, X i x = X i y) → x = y)
    {μ : ℕ → ProbabilityMeasure E} {ν : ProbabilityMeasure E}
    (hμ : IsTightMeasureSet (Set.range fun n => (μ n : Measure E)))
    (h : ∀ (s : Finset ι) (a : ι → ℝ),
      Tendsto (fun n => ∫ x, Complex.exp (Complex.I * ∑ i ∈ s, (a i * X i x : ℝ))
          ∂(μ n : Measure E)) atTop
        (𝓝 (∫ x, Complex.exp (Complex.I * ∑ i ∈ s, (a i * X i x : ℝ))
          ∂(ν : Measure E)))) : Tendsto μ atTop (𝓝 ν) := by
  have htight : IsTightMeasureSet {x | ∃ n, (μ n : Measure E) = x} := hμ
  refine MeasureTheory.ProbabilityMeasure.tendsto_of_tight_of_separatesPoints (𝕜 := ℂ)
    (A := expAlgebra X) htight (separatesPoints_expAlgebra X hX) ?_
  intro g hg
  have hgspan : g ∈ Submodule.span ℂ (expSet X) := mem_span_of_mem_expAlgebra X hg
  refine Submodule.span_induction
    (p := fun (g : E →ᵇ ℂ) _ ↦
      Tendsto (fun n ↦ ∫ x, (g : E → ℂ) x ∂(μ n : Measure E)) atTop
        (𝓝 (∫ x, (g : E → ℂ) x ∂(ν : Measure E)))) ?_ ?_ ?_ ?_ hgspan
  · intro f hf
    rcases hf with ⟨p, rfl⟩
    simpa [cexpSumBCF_apply] using h p.1 p.2
  · simp
  · intro f g _ _ ihf ihg
    have hfun : (fun n ↦ ∫ x, (f + g : E →ᵇ ℂ) x ∂(μ n : Measure E)) =
        fun n ↦ (∫ x, f x ∂(μ n : Measure E)) + ∫ x, g x ∂(μ n : Measure E) := by
      ext n
      exact integral_bcf_add (μ := (μ n : Measure E)) f g
    have hlim : ∫ x, (f + g : E →ᵇ ℂ) x ∂(ν : Measure E) =
        (∫ x, f x ∂(ν : Measure E)) + ∫ x, g x ∂(ν : Measure E) :=
      integral_bcf_add (μ := (ν : Measure E)) f g
    rw [hfun, hlim]
    exact ihf.add ihg
  · intro c f _ ihf
    have hfun : (fun n ↦ ∫ x, (c • f : E →ᵇ ℂ) x ∂(μ n : Measure E)) =
        fun n ↦ c * (∫ x, f x ∂(μ n : Measure E)) := by
      ext n
      exact integral_bcf_smul (μ := (μ n : Measure E)) c f
    have hlim : ∫ x, (c • f : E →ᵇ ℂ) x ∂(ν : Measure E) =
        c * ∫ x, f x ∂(ν : Measure E) :=
      integral_bcf_smul (μ := (ν : Measure E)) c f
    rw [hfun, hlim]
    exact ihf.const_mul c

end Polish

section Gaussian

/-- The characteristic function of a linear combination of the values of a centred Gaussian process
with continuous paths. -/
theorem integral_cexp_sum_of_isGaussianProcess {μ : Measure C(unitInterval, ℝ)}
    (hμ : IsGaussianProcess (fun (t : unitInterval) (z : C(unitInterval, ℝ)) => z t) μ)
    (hmean : ∀ t, ∫ z, z t ∂μ = 0) (s : Finset unitInterval) (a : unitInterval → ℝ) :
    ∫ z, Complex.exp (Complex.I * ∑ t ∈ s, (a t * z t : ℝ)) ∂μ =
      Complex.exp (-(∑ t ∈ s, ∑ u ∈ s, a t * a u * ∫ z, z t * z u ∂μ : ℝ) / 2) := by
  classical
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  let Y : C(unitInterval, ℝ) → ℝ := fun z ↦ ∑ t : s, a t * z t
  have hY : HasGaussianLaw Y μ := by
    let L : (s → ℝ) →L[ℝ] ℝ :=
      ∑ t : s, a t • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : s ↦ ℝ) t
    have hL : ∀ v : s → ℝ, L v = ∑ t : s, a t * v t := by
      intro v
      simp [L, ContinuousLinearMap.proj]
    have h := (hμ.hasGaussianLaw s).map L
    convert h using 1
    ext z
    simp only [Function.comp_apply, hL, Finset.restrict_def]
    rfl
  have hY_eq (z : C(unitInterval, ℝ)) : Y z = ∑ t ∈ s, a t * z t := by
    change (∑ t : s, a t * z t) = ∑ t ∈ s, a t * z t
    exact Finset.sum_attach s (fun t ↦ a t * z t)
  have hYmean : ∫ z, Y z ∂μ = 0 := by
    rw [show Y = fun z ↦ ∑ t : s, a t * z t from rfl]
    rw [MeasureTheory.integral_finsetSum]
    · apply Finset.sum_eq_zero
      intro t _
      rw [MeasureTheory.integral_const_mul]
      simp [hmean t]
    · intro t _
      exact ((hμ.hasGaussianLaw_eval t).integrable).const_mul (a t)
  have hprod : ∀ t ∈ s, ∀ u ∈ s,
      Integrable (fun z : C(unitInterval, ℝ) ↦ z t * z u) μ := by
    intro t _ u _
    exact MeasureTheory.MemLp.integrable_mul
      ((hμ.hasGaussianLaw_eval t).memLp_two)
      ((hμ.hasGaussianLaw_eval u).memLp_two)
  have hchar : charFun (μ.map Y) (1 : ℝ) = ∫ z, Complex.exp (Complex.I * Y z) ∂μ := by
    rw [MeasureTheory.charFun_apply_real]
    rw [MeasureTheory.integral_map hY.aemeasurable (by fun_prop)]
    apply integral_congr_ae
    filter_upwards with z
    congr 1
    push_cast
    ring
  have hvar : variance (fun z ↦ inner ℝ (1 : ℝ) (Y z)) μ =
      ∑ t ∈ s, ∑ u ∈ s, a t * a u * ∫ z, z t * z u ∂μ := by
    have hfun : (fun z ↦ inner ℝ (1 : ℝ) (Y z)) = Y := by
      ext z
      simp
    rw [hfun]
    rw [variance_of_integral_eq_zero hY.aemeasurable hYmean]
    rw [show Y = fun z ↦ ∑ t ∈ s, a t * z t from funext hY_eq]
    have hsq : ∫ z, (∑ t ∈ s, a t * z t) ^ 2 ∂μ =
        ∑ t ∈ s, ∑ u ∈ s, a t * a u * ∫ z, z t * z u ∂μ := by
      have hfun2 : (fun z : C(unitInterval, ℝ) ↦ (∑ t ∈ s, a t * z t) ^ 2) =
          fun z ↦ ∑ t ∈ s, ∑ u ∈ s, a t * a u * (z t * z u) := by
        ext z
        rw [sq, Finset.sum_mul_sum]
        apply Finset.sum_congr rfl
        intro t _
        apply Finset.sum_congr rfl
        intro u _
        ring
      rw [hfun2, MeasureTheory.integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro t ht
        rw [MeasureTheory.integral_finsetSum]
        · apply Finset.sum_congr rfl
          intro u hu
          rw [MeasureTheory.integral_const_mul]
        · intro u hu
          exact (hprod t ht u hu).const_mul (a t * a u)
      · intro t ht
        exact MeasureTheory.integrable_finsetSum s fun u hu ↦
          (hprod t ht u hu).const_mul (a t * a u)
    exact hsq
  have hmain := hY.charFun_map_eq (1 : ℝ)
  rw [hchar] at hmain
  have hmean' : ∫ z, inner ℝ (1 : ℝ) (Y z) ∂μ = 0 := by
    simp [hYmean]
  rw [hmean', hvar] at hmain
  calc
    ∫ z, Complex.exp (Complex.I * ∑ t ∈ s, (a t * z t : ℝ)) ∂μ
        = ∫ z, Complex.exp (Complex.I * Y z) ∂μ := by
          apply integral_congr_ae
          filter_upwards with z
          rw [hY_eq]
    _ = Complex.exp (↑0 * Complex.I -
          ↑(∑ t ∈ s, ∑ u ∈ s, a t * a u * ∫ z, z t * z u ∂μ) / 2) := hmain
    _ = Complex.exp (-(∑ t ∈ s, ∑ u ∈ s, a t * a u * ∫ z, z t * z u ∂μ : ℝ) / 2) := by
          congr 1
          push_cast
          ring

/-- A centred Gaussian law on continuous paths is determined by its covariance. -/
theorem eq_of_isGaussianProcess {μ ν : Measure C(unitInterval, ℝ)}
    (hμ : IsGaussianProcess (fun (t : unitInterval) (z : C(unitInterval, ℝ)) => z t) μ)
    (hν : IsGaussianProcess (fun (t : unitInterval) (z : C(unitInterval, ℝ)) => z t) ν)
    (hμ0 : ∀ t, ∫ z, z t ∂μ = 0) (hν0 : ∀ t, ∫ z, z t ∂ν = 0)
    (hcov : ∀ s t, ∫ z, z s * z t ∂μ = ∫ z, z s * z t ∂ν) : μ = ν := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  have : PolishSpace C(unitInterval, ℝ) := inferInstance
  refine ext_of_integral_cexp_sum (X := evalCM)
    (fun x y hxy ↦ ContinuousMap.ext fun t ↦ hxy t) ?_
  intro s a
  simp only [evalCM_apply]
  rw [integral_cexp_sum_of_isGaussianProcess hμ hμ0 s a,
    integral_cexp_sum_of_isGaussianProcess hν hν0 s a]
  congr 1
  have hsum : (∑ t ∈ s, ∑ u ∈ s, a t * a u * ∫ z, z t * z u ∂μ) =
      ∑ t ∈ s, ∑ u ∈ s, a t * a u * ∫ z, z t * z u ∂ν := by
    apply Finset.sum_congr rfl
    intro t _
    apply Finset.sum_congr rfl
    intro u _
    rw [hcov]
  rw [hsum]

end Gaussian

end BrownianMap

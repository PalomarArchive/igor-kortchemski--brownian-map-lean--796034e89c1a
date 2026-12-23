/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.BorelCantelli
public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Three almost-sure properties of Brownian paths

For a centred Gaussian process on `[0, T]` whose increments have the variances of Brownian motion,
the path is monotone on no interval, drops immediately below its starting value, and a continuous
path attains its minimum over an interval at no two interior points.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace BrownianMap

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {T : ℝ} {Y : ℝ → Ω → ℝ}

private lemma isGaussianProcess_increments {S : Type*}
    (hY : IsGaussianProcess (fun x : Icc (0 : ℝ) T => Y x) P)
    (a b : S → Icc (0 : ℝ) T) :
    IsGaussianProcess (fun s ω => Y (a s) ω - Y (b s) ω) P := by
  classical
  refine hY.of_isGaussianProcess (Y := fun s ω => Y (a s) ω - Y (b s) ω) fun s => ?_
  refine ⟨{a s, b s}, ?_, ?_⟩
  · exact
      { toFun := fun x => x ⟨a s, by simp⟩ - x ⟨b s, by simp⟩
        map_add' := by intro x y; simp; abel
        map_smul' := by intro c x; simp; ring }
  · intro ω
    simp

private lemma hasGaussianLaw_sub_eval
    (hY : IsGaussianProcess (fun x : Icc (0 : ℝ) T => Y x) P)
    {x y : ℝ} (hx : x ∈ Icc 0 T) (hy : y ∈ Icc 0 T) :
    HasGaussianLaw (fun ω => Y x ω - Y y ω) P :=
  (hY.hasGaussianLaw_prodMk (s := ⟨x, hx⟩) (t := ⟨y, hy⟩)).fun_sub

private lemma integrable_sq_sub_eval
    (hY : IsGaussianProcess (fun x : Icc (0 : ℝ) T => Y x) P)
    {x y : ℝ} (hx : x ∈ Icc 0 T) (hy : y ∈ Icc 0 T) :
    Integrable (fun ω => (Y x ω - Y y ω) ^ 2) P :=
  (hasGaussianLaw_sub_eval hY hx hy).memLp_two.integrable_sq

private lemma integral_sub_eval_eq_zero
    (hY : IsGaussianProcess (fun x : Icc (0 : ℝ) T => Y x) P)
    (hm : ∀ x ∈ Icc 0 T, ∫ ω, Y x ω ∂P = 0)
    {x y : ℝ} (hx : x ∈ Icc 0 T) (hy : y ∈ Icc 0 T) :
    ∫ ω, (Y x ω - Y y ω) ∂P = 0 := by
  have hX : Integrable (fun ω => Y x ω) P :=
    (hY.hasGaussianLaw_eval ⟨x, hx⟩).integrable
  have hYint : Integrable (fun ω => Y y ω) P :=
    (hY.hasGaussianLaw_eval ⟨y, hy⟩).integrable
  rw [integral_sub hX hYint, hm x hx, hm y hy, sub_zero]

private lemma hasLaw_increment
    (hY : IsGaussianProcess (fun x : Icc (0 : ℝ) T => Y x) P)
    (hm : ∀ x ∈ Icc 0 T, ∫ ω, Y x ω ∂P = 0)
    (hv : ∀ x ∈ Icc 0 T, ∀ y ∈ Icc 0 T, ∫ ω, (Y x ω - Y y ω) ^ 2 ∂P = |x - y|)
    {x y : ℝ} (hx : x ∈ Icc 0 T) (hy : y ∈ Icc 0 T) :
    HasLaw (fun ω => Y x ω - Y y ω) (gaussianReal 0 (Real.toNNReal |x - y|)) P := by
  have hLaw : HasGaussianLaw (fun ω => Y x ω - Y y ω) P := hasGaussianLaw_sub_eval hY hx hy
  have hmean : ∫ ω, (Y x ω - Y y ω) ∂P = 0 := integral_sub_eval_eq_zero hY hm hx hy
  have hvar : Var[fun ω => Y x ω - Y y ω; P] = |x - y| := by
    rw [variance_of_integral_eq_zero hLaw.aemeasurable hmean]
    exact hv x hx y hy
  refine ⟨hLaw.aemeasurable, ?_⟩
  rw [hLaw.map_eq_gaussianReal, hmean, hvar]

private lemma cov_increment
    (hY : IsGaussianProcess (fun x : Icc (0 : ℝ) T => Y x) P)
    (hm : ∀ x ∈ Icc 0 T, ∫ ω, Y x ω ∂P = 0)
    (hv : ∀ x ∈ Icc 0 T, ∀ y ∈ Icc 0 T, ∫ ω, (Y x ω - Y y ω) ^ 2 ∂P = |x - y|)
    {x y u v : ℝ} (hx : x ∈ Icc 0 T) (hy : y ∈ Icc 0 T)
    (hu : u ∈ Icc 0 T) (hv' : v ∈ Icc 0 T) :
    cov[fun ω => Y x ω - Y y ω, fun ω => Y u ω - Y v ω; P] =
      (|x - v| + |y - u| - |x - u| - |y - v|) / 2 := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  have hmean1 : ∫ ω, (Y x ω - Y y ω) ∂P = 0 :=
    integral_sub_eval_eq_zero hY hm hx hy
  have hmean2 : ∫ ω, (Y u ω - Y v ω) ∂P = 0 :=
    integral_sub_eval_eq_zero hY hm hu hv'
  have hcov : cov[fun ω => Y x ω - Y y ω, fun ω => Y u ω - Y v ω; P] =
      ∫ ω, (Y x ω - Y y ω) * (Y u ω - Y v ω) ∂P := by
    simp [covariance, hmean1, hmean2]
  rw [hcov]
  have h1 : Integrable (fun ω => (Y x ω - Y v ω) ^ 2) P :=
    integrable_sq_sub_eval hY hx hv'
  have h2 : Integrable (fun ω => (Y y ω - Y u ω) ^ 2) P :=
    integrable_sq_sub_eval hY hy hu
  have h3 : Integrable (fun ω => (Y x ω - Y u ω) ^ 2) P :=
    integrable_sq_sub_eval hY hx hu
  have h4 : Integrable (fun ω => (Y y ω - Y v ω) ^ 2) P :=
    integrable_sq_sub_eval hY hy hv'
  have hId : (2 : ℝ) * ∫ ω, (Y x ω - Y y ω) * (Y u ω - Y v ω) ∂P =
      (∫ ω, (Y x ω - Y v ω) ^ 2 ∂P) + (∫ ω, (Y y ω - Y u ω) ^ 2 ∂P) -
        (∫ ω, (Y x ω - Y u ω) ^ 2 ∂P) - (∫ ω, (Y y ω - Y v ω) ^ 2 ∂P) := by
    rw [← integral_const_mul]
    have hEq : (fun ω => (2 : ℝ) * ((Y x ω - Y y ω) * (Y u ω - Y v ω))) =
        fun ω => ((Y x ω - Y v ω) ^ 2 - (Y x ω - Y u ω) ^ 2) +
          ((Y y ω - Y u ω) ^ 2 - (Y y ω - Y v ω) ^ 2) := by
      funext ω
      ring
    let f : Ω → ℝ := fun ω => (Y x ω - Y v ω) ^ 2 - (Y x ω - Y u ω) ^ 2
    let g : Ω → ℝ := fun ω => (Y y ω - Y u ω) ^ 2 - (Y y ω - Y v ω) ^ 2
    have hf : Integrable f P := h1.sub h3
    have hg : Integrable g P := h2.sub h4
    rw [hEq]
    change ∫ ω, f ω + g ω ∂P = _
    rw [integral_add hf hg, integral_sub h1 h3, integral_sub h2 h4]
    ring
  rw [hv x hx v hv', hv y hy u hu, hv x hx u hu, hv y hy v hv'] at hId
  linarith

private lemma cov_increment_eq_zero_of_le
    (hY : IsGaussianProcess (fun x : Icc (0 : ℝ) T => Y x) P)
    (hm : ∀ x ∈ Icc 0 T, ∫ ω, Y x ω ∂P = 0)
    (hv : ∀ x ∈ Icc 0 T, ∀ y ∈ Icc 0 T, ∫ ω, (Y x ω - Y y ω) ^ 2 ∂P = |x - y|)
    {a b c d : ℝ} (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T)
    (hc : c ∈ Icc 0 T) (hd : d ∈ Icc 0 T)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    cov[fun ω => Y a ω - Y b ω, fun ω => Y c ω - Y d ω; P] = 0 := by
  rw [cov_increment hY hm hv ha hb hc hd]
  rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith),
    abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
  ring

private lemma iIndepFun_real_of_isGaussianProcess {S : Type*} {U : S → Ω → ℝ}
    (hU : IsGaussianProcess U P)
    (h : ∀ s t, s ≠ t → cov[U s, U t; P] = 0) :
    iIndepFun U P := by
  have hX : IsGaussianProcess (fun p : (s : S) × Unit => U p.1) P :=
    hU.comp_right (fun p : (s : S) × Unit => p.1)
  have hInd : iIndepFun (fun s ω (_ : Unit) => U s ω) P :=
    hX.iIndepFun_of_covariance_eq_zero (fun s _ => hU.aemeasurable s)
      (by intro s t hst _ _; exact h s t hst)
  have hcomp := hInd.comp (fun _ (f : Unit → ℝ) => f ())
    (fun _ => measurable_pi_apply ())
  simpa [Function.comp_def] using hcomp

private lemma gaussianReal_zero_var_Ici_zero {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianReal 0 v (Ici (0 : ℝ)) = (2 : ℝ≥0∞)⁻¹ := by
  have : IsProbabilityMeasure (gaussianReal 0 v) := inferInstance
  have : NullSingletonClass (gaussianReal 0 v) := nullSingletonClass_gaussianReal hv
  have hsym : gaussianReal 0 v (Ici (0 : ℝ)) = gaussianReal 0 v (Iic 0) := by
    have hmap : (gaussianReal 0 v).map (fun x : ℝ => -x) = gaussianReal 0 v := by
      rw [gaussianReal_map_neg, neg_zero]
    have hpre : Neg.neg ⁻¹' Iic (0 : ℝ) = Ici 0 := by
      ext x
      simp only [mem_preimage, mem_Iic, mem_Ici]
      constructor <;> intro h <;> linarith
    conv_rhs => rw [← hmap]
    rw [Measure.map_apply measurable_neg measurableSet_Iic, hpre]
  have hIic : gaussianReal 0 v (Iic (0 : ℝ)) = gaussianReal 0 v (Iio 0) := by
    rw [show Iic (0 : ℝ) = Iio 0 ∪ {0} by ext x; simp [le_iff_lt_or_eq]]
    rw [measure_union]
    · simp [measure_singleton]
    · exact Set.disjoint_left.mpr fun x hx hx' => by
        simp only [mem_Iio, mem_singleton_iff] at hx hx'
        subst hx'
        exact lt_irrefl _ hx
    · exact measurableSet_singleton 0
  have hcompl : gaussianReal 0 v (Ici (0 : ℝ)) + gaussianReal 0 v (Iio 0) = 1 := by
    rw [show Iio (0 : ℝ) = (Ici 0)ᶜ by ext x; simp]
    rw [measure_add_measure_compl measurableSet_Ici, measure_univ]
  have h2 : (2 : ℝ≥0∞) * gaussianReal 0 v (Ici (0 : ℝ)) = 1 := by
    have hb : gaussianReal 0 v (Ici (0 : ℝ)) = gaussianReal 0 v (Iio 0) :=
      hsym.trans hIic
    rw [two_mul, hb]
    rw [hb] at hcompl
    exact hcompl
  have h2' : (2 : ℝ≥0∞) = (gaussianReal 0 v (Ici (0 : ℝ)))⁻¹ :=
    ENNReal.eq_inv_of_mul_eq_one_left h2
  rw [h2', inv_inv]

private lemma gaussianReal_zero_var_Iic_zero {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianReal 0 v (Iic (0 : ℝ)) = (2 : ℝ≥0∞)⁻¹ := by
  have hmap : (gaussianReal 0 v).map (fun x : ℝ => -x) = gaussianReal 0 v := by
    rw [gaussianReal_map_neg, neg_zero]
  have hpre : Neg.neg ⁻¹' Ici (0 : ℝ) = Iic 0 := by
    ext x
    simp only [mem_preimage, mem_Ici, mem_Iic]
    constructor <;> intro h <;> linarith
  have hsym : gaussianReal 0 v (Iic (0 : ℝ)) = gaussianReal 0 v (Ici 0) := by
    conv_rhs => rw [← hmap]
    rw [Measure.map_apply measurable_neg measurableSet_Ici, hpre]
  rw [hsym, gaussianReal_zero_var_Ici_zero hv]

private lemma measure_preimage_Ici_zero_of_hasLaw {X : Ω → ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (hX : HasLaw X (gaussianReal 0 v) P) :
    P (X ⁻¹' Ici (0 : ℝ)) = (2 : ℝ≥0∞)⁻¹ := by
  simpa only [Set.preimage, Set.mem_Ici] using
    (hX.measure_eq (p := fun x : ℝ => 0 ≤ x) measurableSet_Ici).trans
      (gaussianReal_zero_var_Ici_zero hv)

private lemma measure_preimage_Iic_zero_of_hasLaw {X : Ω → ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (hX : HasLaw X (gaussianReal 0 v) P) :
    P (X ⁻¹' Iic (0 : ℝ)) = (2 : ℝ≥0∞)⁻¹ := by
  simpa only [Set.preimage, Set.mem_Iic] using
    (hX.measure_eq (p := fun x : ℝ => x ≤ 0) measurableSet_Iic).trans
      (gaussianReal_zero_var_Iic_zero hv)

private lemma measure_forall_mem_of_iIndepFun {S : Type*} [Fintype S] {U : S → Ω → ℝ}
    (hInd : iIndepFun U P) (A : Set ℝ) (hA : MeasurableSet A) (c : ℝ≥0∞)
    (hprob : ∀ i, P (U i ⁻¹' A) = c) :
    P {ω | ∀ i, U i ω ∈ A} = c ^ Fintype.card S := by
  have h := hInd.measure_inter_preimage_eq_mul (Finset.univ) (sets := fun _ => A)
    (by intro i _; exact hA)
  have hset : {ω | ∀ i, U i ω ∈ A} = ⋂ i ∈ (Finset.univ : Finset S), U i ⁻¹' A := by
    ext ω
    simp
  rw [hset, h]
  simp [hprob]

private lemma tsum_inv_two_pow_succ_ne_top :
    (∑' n : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ (n + 1)) ≠ ∞ := by
  have hnn : Summable (fun n : ℕ => ((2 : ℝ≥0)⁻¹) ^ (n + 1)) := by
    have hbase : Summable (fun n : ℕ => ((2 : ℝ≥0)⁻¹) ^ n) :=
      NNReal.summable_geometric (by norm_num)
    simpa [pow_succ] using hbase.mul_right ((2 : ℝ≥0)⁻¹)
  have hcoe : (fun n : ℕ => ((((2 : ℝ≥0)⁻¹) ^ (n + 1) : ℝ≥0) : ℝ≥0∞)) =
      fun n : ℕ => ((2 : ℝ≥0∞)⁻¹) ^ (n + 1) := by
    funext n
    norm_num
  rw [← hcoe]
  exact ENNReal.tsum_coe_ne_top_iff_summable.2 hnn

private noncomputable def partitionPoint (a b : ℝ) (n k : ℕ) : ℝ :=
  a + (b - a) * (k : ℝ) / (n + 1)

private noncomputable def partitionEvent (Y : ℝ → Ω → ℝ) (a b : ℝ) (A : Set ℝ) (n : ℕ) : Set Ω :=
  {ω | ∀ i : Fin (n + 1),
    Y (partitionPoint a b n (i + 1)) ω - Y (partitionPoint a b n i) ω ∈ A}

private lemma partitionPoint_mem_Icc_ab {a b : ℝ} (hab : a ≤ b) {n k : ℕ} (hk : k ≤ n + 1) :
    partitionPoint a b n k ∈ Icc a b := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hk' : (k : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hk
  have hfrac : (k : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one hn]
    exact hk'
  have hfrac0 : 0 ≤ (k : ℝ) / ((n : ℝ) + 1) := by positivity
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  constructor
  · dsimp [partitionPoint]
    have hmul : 0 ≤ (b - a) * ((k : ℝ) / ((n : ℝ) + 1)) := mul_nonneg hba hfrac0
    have hrew : (b - a) * (k : ℝ) / ((n : ℝ) + 1) =
        (b - a) * ((k : ℝ) / ((n : ℝ) + 1)) := by ring
    rw [hrew]
    linarith
  · dsimp [partitionPoint]
    have hmul : (b - a) * ((k : ℝ) / ((n : ℝ) + 1)) ≤ (b - a) * 1 :=
      mul_le_mul_of_nonneg_left hfrac hba
    have hrew : (b - a) * (k : ℝ) / ((n : ℝ) + 1) =
        (b - a) * ((k : ℝ) / ((n : ℝ) + 1)) := by ring
    rw [hrew]
    linarith

private lemma partitionPoint_mono {a b : ℝ} (hab : a ≤ b) (n : ℕ) :
    Monotone (fun k : ℕ => partitionPoint a b n k) := by
  intro k l hkl
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hkl' : (k : ℝ) ≤ l := by exact_mod_cast hkl
  have hfrac : (k : ℝ) / ((n : ℝ) + 1) ≤ (l : ℝ) / ((n : ℝ) + 1) :=
    div_le_div_of_nonneg_right hkl' (by positivity)
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have hmul := mul_le_mul_of_nonneg_left hfrac hba
  dsimp [partitionPoint]
  ring_nf at hmul ⊢
  linarith

private lemma partitionPoint_mem_Icc_T {a b T : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    {n k : ℕ} (hk : k ≤ n + 1) :
    partitionPoint a b n k ∈ Icc (0 : ℝ) T := by
  have h := partitionPoint_mem_Icc_ab hab hk
  exact ⟨le_trans ha h.1, le_trans h.2 hb⟩

private lemma cov_increment_asc_eq_zero_of_le
    (hY : IsGaussianProcess (fun x : Icc (0 : ℝ) T => Y x) P)
    (hm : ∀ x ∈ Icc 0 T, ∫ ω, Y x ω ∂P = 0)
    (hv : ∀ x ∈ Icc 0 T, ∀ y ∈ Icc 0 T, ∫ ω, (Y x ω - Y y ω) ^ 2 ∂P = |x - y|)
    {a b c d : ℝ} (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T)
    (hc : c ∈ Icc 0 T) (hd : d ∈ Icc 0 T)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    cov[fun ω => Y b ω - Y a ω, fun ω => Y d ω - Y c ω; P] = 0 := by
  rw [cov_increment hY hm hv hb ha hd hc]
  rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith),
    abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
  ring

private lemma measure_limsup_partitionEvent_eq_zero
    (hY : IsGaussianProcess (fun x : Icc (0 : ℝ) T => Y x) P)
    (hm : ∀ x ∈ Icc 0 T, ∫ ω, Y x ω ∂P = 0)
    (hv : ∀ x ∈ Icc 0 T, ∀ y ∈ Icc 0 T, ∫ ω, (Y x ω - Y y ω) ^ 2 ∂P = |x - y|)
    {a b : ℚ} (ha : 0 ≤ (a : ℝ)) (hab : (a : ℝ) < b) (hb : (b : ℝ) ≤ T)
    (A : Set ℝ) (hA : MeasurableSet A)
    (hAprob : ∀ {x y : ℝ}, x < y → x ∈ Icc 0 T → y ∈ Icc 0 T →
      P ((fun ω => Y y ω - Y x ω) ⁻¹' A) = (2 : ℝ≥0∞)⁻¹) :
    P (limsup (partitionEvent Y (a : ℝ) (b : ℝ) A) atTop) = 0 := by
  let U : (n : ℕ) → Fin (n + 1) → Ω → ℝ := fun n i ω =>
    Y (partitionPoint (a : ℝ) (b : ℝ) n (i + 1)) ω -
      Y (partitionPoint (a : ℝ) (b : ℝ) n i) ω
  have hU : ∀ n, IsGaussianProcess (U n) P := by
    intro n
    have h := isGaussianProcess_increments hY
      (fun i : Fin (n + 1) =>
        (⟨partitionPoint (a : ℝ) (b : ℝ) n (i + 1),
          partitionPoint_mem_Icc_T ha (le_of_lt hab) hb (by omega)⟩ : Icc (0 : ℝ) T))
      (fun i : Fin (n + 1) =>
        (⟨partitionPoint (a : ℝ) (b : ℝ) n i,
          partitionPoint_mem_Icc_T ha (le_of_lt hab) hb (by omega)⟩ : Icc (0 : ℝ) T))
    simpa [U] using h
  have hInd : ∀ n, iIndepFun (U n) P := by
    intro n
    apply iIndepFun_real_of_isGaussianProcess (hU n)
    intro i j hij
    have hzero_of_lt : ∀ {i j : Fin (n + 1)}, i < j → cov[U n i, U n j; P] = 0 := by
      intro i j hij
      have h1 : (i : ℕ) + 1 ≤ (j : ℕ) := by omega
      have hmem_i : partitionPoint (a : ℝ) (b : ℝ) n i ∈ Icc 0 T :=
        partitionPoint_mem_Icc_T ha (le_of_lt hab) hb (by omega)
      have hmem_i1 : partitionPoint (a : ℝ) (b : ℝ) n (i + 1) ∈ Icc 0 T :=
        partitionPoint_mem_Icc_T ha (le_of_lt hab) hb (by omega)
      have hmem_j : partitionPoint (a : ℝ) (b : ℝ) n j ∈ Icc 0 T :=
        partitionPoint_mem_Icc_T ha (le_of_lt hab) hb (by omega)
      have hmem_j1 : partitionPoint (a : ℝ) (b : ℝ) n (j + 1) ∈ Icc 0 T :=
        partitionPoint_mem_Icc_T ha (le_of_lt hab) hb (by omega)
      have hab' : partitionPoint (a : ℝ) (b : ℝ) n i ≤
          partitionPoint (a : ℝ) (b : ℝ) n (i + 1) :=
        partitionPoint_mono (le_of_lt hab) n (Nat.le_succ _)
      have hbc' : partitionPoint (a : ℝ) (b : ℝ) n (i + 1) ≤
          partitionPoint (a : ℝ) (b : ℝ) n j :=
        partitionPoint_mono (le_of_lt hab) n h1
      have hcd' : partitionPoint (a : ℝ) (b : ℝ) n j ≤
          partitionPoint (a : ℝ) (b : ℝ) n (j + 1) :=
        partitionPoint_mono (le_of_lt hab) n (Nat.le_succ _)
      simpa [U] using cov_increment_asc_eq_zero_of_le hY hm hv
        hmem_i hmem_i1 hmem_j hmem_j1 hab' hbc' hcd'
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hzero_of_lt hlt
    · rw [covariance_comm]
      exact hzero_of_lt hgt
  have hprob : ∀ n, P (partitionEvent Y (a : ℝ) (b : ℝ) A n) = ((2 : ℝ≥0∞)⁻¹) ^ (n + 1) := by
    intro n
    have hpre : ∀ i : Fin (n + 1), P (U n i ⁻¹' A) = (2 : ℝ≥0∞)⁻¹ := by
      intro i
      have hx : partitionPoint (a : ℝ) (b : ℝ) n i ∈ Icc 0 T :=
        partitionPoint_mem_Icc_T ha (le_of_lt hab) hb (by omega)
      have hy : partitionPoint (a : ℝ) (b : ℝ) n (i + 1) ∈ Icc 0 T :=
        partitionPoint_mem_Icc_T ha (le_of_lt hab) hb (by omega)
      have hlt : partitionPoint (a : ℝ) (b : ℝ) n i <
          partitionPoint (a : ℝ) (b : ℝ) n (i + 1) := by
        dsimp [partitionPoint]
        have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hcast : ((i : ℕ) : ℝ) < ((i + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self (i : ℕ)
        have hfrac : ((i : ℕ) : ℝ) / ((n : ℝ) + 1) <
            ((i + 1 : ℕ) : ℝ) / ((n : ℝ) + 1) := div_lt_div_of_pos_right hcast hn
        have hba : 0 < (b : ℝ) - (a : ℝ) := sub_pos.mpr hab
        have hmul := mul_lt_mul_of_pos_left hfrac hba
        ring_nf at hmul ⊢
        linarith
      simpa [U] using hAprob hlt hx hy
    simpa [partitionEvent, Fintype.card_fin] using
      measure_forall_mem_of_iIndepFun (hInd n) A hA ((2 : ℝ≥0∞)⁻¹) hpre
  have hsum : (∑' n : ℕ, P (partitionEvent Y (a : ℝ) (b : ℝ) A n)) ≠ ∞ := by
    simpa [hprob] using tsum_inv_two_pow_succ_ne_top
  exact measure_limsup_atTop_eq_zero hsum

private lemma zero_measure_monotoneOn_rat
    (hY : IsGaussianProcess (fun x : Icc (0 : ℝ) T => Y x) P)
    (hm : ∀ x ∈ Icc 0 T, ∫ ω, Y x ω ∂P = 0)
    (hv : ∀ x ∈ Icc 0 T, ∀ y ∈ Icc 0 T, ∫ ω, (Y x ω - Y y ω) ^ 2 ∂P = |x - y|)
    {a b : ℚ} (ha : 0 ≤ (a : ℝ)) (hab : (a : ℝ) < b) (hb : (b : ℝ) ≤ T) :
    P {ω | MonotoneOn (fun x => Y x ω) (Icc (a : ℝ) b)} = 0 := by
  have hAprob : ∀ {x y : ℝ}, x < y → x ∈ Icc 0 T → y ∈ Icc 0 T →
      P ((fun ω => Y y ω - Y x ω) ⁻¹' Ici 0) = (2 : ℝ≥0∞)⁻¹ := by
    intro x y hxy hx hy
    have hlaw : HasLaw (fun ω => Y y ω - Y x ω)
        (gaussianReal 0 (Real.toNNReal |y - x|)) P := hasLaw_increment hY hm hv hy hx
    have hpos : 0 < |y - x| := abs_pos.mpr (ne_of_gt (sub_pos.mpr hxy))
    exact measure_preimage_Ici_zero_of_hasLaw (ne_of_gt (Real.toNNReal_pos.mpr hpos)) hlaw
  have hlim : P (limsup (partitionEvent Y (a : ℝ) (b : ℝ) (Ici 0)) atTop) = 0 :=
    measure_limsup_partitionEvent_eq_zero hY hm hv ha hab hb (Ici (0 : ℝ))
      measurableSet_Ici hAprob
  refine measure_mono_null ?_ hlim
  intro ω hmono
  rw [mem_limsup_iff_frequently_mem]
  refine Filter.Frequently.of_forall fun n => ?_
  intro i
  have hle : partitionPoint (a : ℝ) (b : ℝ) n i ≤
      partitionPoint (a : ℝ) (b : ℝ) n (i + 1) :=
    partitionPoint_mono (le_of_lt hab) n (Nat.le_succ _)
  have hmi : partitionPoint (a : ℝ) (b : ℝ) n i ∈ Icc (a : ℝ) b :=
    partitionPoint_mem_Icc_ab (le_of_lt hab) (by omega)
  have hmi1 : partitionPoint (a : ℝ) (b : ℝ) n (i + 1) ∈ Icc (a : ℝ) b :=
    partitionPoint_mem_Icc_ab (le_of_lt hab) (by omega)
  exact sub_nonneg.mpr (hmono hmi hmi1 hle)

private lemma zero_measure_antitoneOn_rat
    (hY : IsGaussianProcess (fun x : Icc (0 : ℝ) T => Y x) P)
    (hm : ∀ x ∈ Icc 0 T, ∫ ω, Y x ω ∂P = 0)
    (hv : ∀ x ∈ Icc 0 T, ∀ y ∈ Icc 0 T, ∫ ω, (Y x ω - Y y ω) ^ 2 ∂P = |x - y|)
    {a b : ℚ} (ha : 0 ≤ (a : ℝ)) (hab : (a : ℝ) < b) (hb : (b : ℝ) ≤ T) :
    P {ω | AntitoneOn (fun x => Y x ω) (Icc (a : ℝ) b)} = 0 := by
  have hAprob : ∀ {x y : ℝ}, x < y → x ∈ Icc 0 T → y ∈ Icc 0 T →
      P ((fun ω => Y y ω - Y x ω) ⁻¹' Iic 0) = (2 : ℝ≥0∞)⁻¹ := by
    intro x y hxy hx hy
    have hlaw : HasLaw (fun ω => Y y ω - Y x ω)
        (gaussianReal 0 (Real.toNNReal |y - x|)) P := hasLaw_increment hY hm hv hy hx
    have hpos : 0 < |y - x| := abs_pos.mpr (ne_of_gt (sub_pos.mpr hxy))
    exact measure_preimage_Iic_zero_of_hasLaw (ne_of_gt (Real.toNNReal_pos.mpr hpos)) hlaw
  have hlim : P (limsup (partitionEvent Y (a : ℝ) (b : ℝ) (Iic 0)) atTop) = 0 :=
    measure_limsup_partitionEvent_eq_zero hY hm hv ha hab hb (Iic (0 : ℝ))
      measurableSet_Iic hAprob
  refine measure_mono_null ?_ hlim
  intro ω hanti
  rw [mem_limsup_iff_frequently_mem]
  refine Filter.Frequently.of_forall fun n => ?_
  intro i
  have hle : partitionPoint (a : ℝ) (b : ℝ) n i ≤
      partitionPoint (a : ℝ) (b : ℝ) n (i + 1) :=
    partitionPoint_mono (le_of_lt hab) n (Nat.le_succ _)
  have hmi : partitionPoint (a : ℝ) (b : ℝ) n i ∈ Icc (a : ℝ) b :=
    partitionPoint_mem_Icc_ab (le_of_lt hab) (by omega)
  have hmi1 : partitionPoint (a : ℝ) (b : ℝ) n (i + 1) ∈ Icc (a : ℝ) b :=
    partitionPoint_mem_Icc_ab (le_of_lt hab) (by omega)
  exact sub_nonpos.mpr (hanti hmi hmi1 hle)

/-- **A Brownian path is monotone on no interval.** The process `Y` on `[0, T]` is centred Gaussian
and its increments have the variances of those of a Brownian motion. -/
theorem ae_forall_not_monotoneOn_of_increments
    (hY : IsGaussianProcess (fun x : Icc (0 : ℝ) T => Y x) P)
    (hm : ∀ x ∈ Icc 0 T, ∫ ω, Y x ω ∂P = 0)
    (hv : ∀ x ∈ Icc 0 T, ∀ y ∈ Icc 0 T, ∫ ω, (Y x ω - Y y ω) ^ 2 ∂P = |x - y|) :
    ∀ᵐ ω ∂P, ∀ a b, 0 ≤ a → a < b → b ≤ T →
      ¬ MonotoneOn (fun x => Y x ω) (Icc a b) ∧
        ¬ AntitoneOn (fun x => Y x ω) (Icc a b) := by
  classical
  let Q := {p : ℚ × ℚ //
    0 ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) < (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ T}
  have hQ : ∀ᵐ ω ∂P, ∀ p : Q,
      ¬ MonotoneOn (fun x => Y x ω) (Icc (p.1.1 : ℝ) p.1.2) ∧
        ¬ AntitoneOn (fun x => Y x ω) (Icc (p.1.1 : ℝ) p.1.2) := by
    rw [ae_all_iff]
    intro p
    have hp := p.2
    have hM := zero_measure_monotoneOn_rat hY hm hv hp.1 hp.2.1 hp.2.2
    have hA := zero_measure_antitoneOn_rat hY hm hv hp.1 hp.2.1 hp.2.2
    have hMae : ∀ᵐ ω ∂P, ¬ MonotoneOn (fun x => Y x ω) (Icc (p.1.1 : ℝ) p.1.2) := by
      rw [ae_iff]
      simpa using hM
    have hAae : ∀ᵐ ω ∂P, ¬ AntitoneOn (fun x => Y x ω) (Icc (p.1.1 : ℝ) p.1.2) := by
      rw [ae_iff]
      simpa using hA
    exact hMae.and hAae
  filter_upwards [hQ] with ω hω
  intro a b ha hab hb
  constructor
  · intro hmono
    obtain ⟨r, har, hrb⟩ := exists_rat_btwn hab
    obtain ⟨s, has, hsr⟩ := exists_rat_btwn har
    have hsQ : 0 ≤ (s : ℝ) ∧ (s : ℝ) < (r : ℝ) ∧ (r : ℝ) ≤ T :=
      ⟨le_trans ha (le_of_lt has), hsr, le_trans (le_of_lt hrb) hb⟩
    exact (hω ⟨(s, r), hsQ⟩).1
      (hmono.mono (Icc_subset_Icc (le_of_lt has) (le_of_lt hrb)))
  · intro hanti
    obtain ⟨r, har, hrb⟩ := exists_rat_btwn hab
    obtain ⟨s, has, hsr⟩ := exists_rat_btwn har
    have hsQ : 0 ≤ (s : ℝ) ∧ (s : ℝ) < (r : ℝ) ∧ (r : ℝ) ≤ T :=
      ⟨le_trans ha (le_of_lt has), hsr, le_trans (le_of_lt hrb) hb⟩
    exact (hω ⟨(s, r), hsQ⟩).2
      (hanti.mono (Icc_subset_Icc (le_of_lt has) (le_of_lt hrb)))

private lemma ae_mem_of_measure_eq_one {P : Measure Ω} [IsProbabilityMeasure P] {s : Set Ω}
    (hs : MeasurableSet s) (h : P s = 1) :
    ∀ᵐ ω ∂P, ω ∈ s := by
  rw [ae_iff]
  have hcomp : P sᶜ = 0 := by
    rw [measure_compl hs (measure_ne_top P s), measure_univ, h, tsub_self]
  change P sᶜ = 0
  exact hcomp

private lemma gaussianReal_zero_one_Iic_neg_one_pos :
    0 < gaussianReal 0 (1 : ℝ≥0) (Iic (-1 : ℝ)) := by
  by_contra h
  have hzero : gaussianReal 0 (1 : ℝ≥0) (Iic (-1 : ℝ)) = 0 :=
    le_antisymm (not_lt.mp h) bot_le
  have hac : volume ≪ gaussianReal 0 (1 : ℝ≥0) :=
    gaussianReal_absolutelyContinuous' 0 (by norm_num)
  have hvol : volume (Iic (-1 : ℝ)) = 0 := hac hzero
  rw [Real.volume_Iic] at hvol
  exact ENNReal.top_ne_zero hvol

private noncomputable def bmPoint (T : ℝ) (k : ℕ) : ℝ :=
  T / (2 : ℝ) ^ ((k + 1) ^ 2)

private lemma bmPoint_pos {T : ℝ} (hT : 0 < T) (k : ℕ) : 0 < bmPoint T k := by
  unfold bmPoint
  exact div_pos hT (pow_pos (by norm_num : (0 : ℝ) < 2) _)

private lemma bmPoint_le_T {T : ℝ} (hT : 0 < T) (k : ℕ) : bmPoint T k ≤ T := by
  unfold bmPoint
  rw [div_le_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) _)]
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((k + 1) ^ 2) :=
    one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  nlinarith

private lemma bmPoint_mem_Icc {T : ℝ} (hT : 0 < T) (k : ℕ) :
    bmPoint T k ∈ Icc (0 : ℝ) T :=
  ⟨(bmPoint_pos hT k).le, bmPoint_le_T hT k⟩

private lemma bmPoint_succ_lt {T : ℝ} (hT : 0 < T) (k : ℕ) :
    bmPoint T (k + 1) < bmPoint T k := by
  unfold bmPoint
  have h1 : (0 : ℝ) < (2 : ℝ) ^ ((k + 1) ^ 2) := pow_pos (by norm_num) _
  have h2 : (0 : ℝ) < (2 : ℝ) ^ ((k + 1 + 1) ^ 2) := pow_pos (by norm_num) _
  rw [div_lt_div_iff₀ h2 h1]
  have hpow : (2 : ℝ) ^ ((k + 1) ^ 2) < (2 : ℝ) ^ ((k + 1 + 1) ^ 2) := by
    apply pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2)
    have hdiff : (k + 1 + 1) ^ 2 = (k + 1) ^ 2 + (2 * k + 3) := by ring
    omega
  nlinarith

private lemma bmPoint_antitone {T : ℝ} (hT : 0 < T) : Antitone (bmPoint T) :=
  antitone_nat_of_succ_le fun k => (bmPoint_succ_lt hT k).le

private lemma bmPoint_succ_le_div_eight {T : ℝ} (hT : 0 < T) (k : ℕ) :
    bmPoint T (k + 1) ≤ bmPoint T k / 8 := by
  unfold bmPoint
  have h1 : (0 : ℝ) < (2 : ℝ) ^ ((k + 1) ^ 2) := pow_pos (by norm_num) _
  have h2 : (0 : ℝ) < (2 : ℝ) ^ ((k + 2) ^ 2) := pow_pos (by norm_num) _
  have hden : (2 : ℝ) ^ ((k + 1) ^ 2) * 8 ≤ (2 : ℝ) ^ ((k + 2) ^ 2) := by
    have hexp : (k + 2) ^ 2 = (k + 1) ^ 2 + (2 * k + 3) := by ring
    rw [hexp, pow_add]
    have hge : (8 : ℝ) ≤ (2 : ℝ) ^ (2 * k + 3) := by
      have h8 : (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
      rw [h8]
      exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) ((k + 1) ^ 2)]
  have hA : T / (2 : ℝ) ^ ((k + 2) ^ 2) ≤ T / ((2 : ℝ) ^ ((k + 1) ^ 2) * 8) :=
    div_le_div_of_nonneg_left hT.le (by positivity) hden
  have hB : T / ((2 : ℝ) ^ ((k + 1) ^ 2) * 8) =
      (T / (2 : ℝ) ^ ((k + 1) ^ 2)) / 8 := by
    field_simp
  exact hA.trans_eq hB

private lemma bmPoint_succ_le_div_pow {T : ℝ} (hT : 0 < T) (k : ℕ) :
    bmPoint T (k + 1) ≤ bmPoint T k / (2 : ℝ) ^ (k + 2) := by
  unfold bmPoint
  have h1 : (0 : ℝ) < (2 : ℝ) ^ ((k + 1) ^ 2) := pow_pos (by norm_num) _
  have h2 : (0 : ℝ) < (2 : ℝ) ^ ((k + 2) ^ 2) := pow_pos (by norm_num) _
  have hden : (2 : ℝ) ^ ((k + 1) ^ 2) * (2 : ℝ) ^ (k + 2) ≤ (2 : ℝ) ^ ((k + 2) ^ 2) := by
    have hexp : (k + 2) ^ 2 = (k + 1) ^ 2 + (2 * k + 3) := by ring
    conv_rhs => rw [hexp, pow_add]
    have hge : (2 : ℝ) ^ (k + 2) ≤ (2 : ℝ) ^ (2 * k + 3) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ ((k + 1) ^ 2) := (pow_pos (by norm_num) _).le
    exact mul_le_mul_of_nonneg_left hge hpos
  have hA : T / (2 : ℝ) ^ ((k + 2) ^ 2) ≤
      T / ((2 : ℝ) ^ ((k + 1) ^ 2) * (2 : ℝ) ^ (k + 2)) :=
    div_le_div_of_nonneg_left hT.le (by positivity) hden
  have hB : T / ((2 : ℝ) ^ ((k + 1) ^ 2) * (2 : ℝ) ^ (k + 2)) =
      (T / (2 : ℝ) ^ ((k + 1) ^ 2)) / (2 : ℝ) ^ (k + 2) := by
    field_simp
  exact hA.trans_eq hB

private lemma tendsto_bmPoint_zero {T : ℝ} (hT : 0 < T) :
    Tendsto (bmPoint T) atTop (𝓝 0) := by
  have hpow : Tendsto (fun k : ℕ => (2 : ℝ)⁻¹ ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have htop : Tendsto (fun k : ℕ => T * (2 : ℝ)⁻¹ ^ k) atTop (𝓝 (T * 0)) :=
    hpow.const_mul T
  rw [mul_zero] at htop
  refine squeeze_zero (fun k => (bmPoint_pos hT k).le) (fun k => ?_) htop
  have hk : k ≤ (k + 1) ^ 2 := by
    have : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
    omega
  have hpow_le : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ ((k + 1) ^ 2) :=
    pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk
  have hdiv : T / (2 : ℝ) ^ ((k + 1) ^ 2) ≤ T / (2 : ℝ) ^ k :=
    div_le_div_of_nonneg_left hT.le (pow_pos (by norm_num : (0 : ℝ) < 2) _) hpow_le
  have hrew : T / (2 : ℝ) ^ k = T * (2 : ℝ)⁻¹ ^ k := by
    rw [div_eq_mul_inv, ← inv_pow]
  exact hdiv.trans_eq hrew

/-- **A Brownian path goes at once below its starting point.** -/
theorem ae_forall_exists_lt_of_increments
    (hY : IsGaussianProcess (fun x : Icc (0 : ℝ) T => Y x) P)
    (hm : ∀ x ∈ Icc 0 T, ∫ ω, Y x ω ∂P = 0)
    (hv : ∀ x ∈ Icc 0 T, ∀ y ∈ Icc 0 T, ∫ ω, (Y x ω - Y y ω) ^ 2 ∂P = |x - y|) :
    ∀ᵐ ω ∂P, ∀ δ, 0 < δ → δ ≤ T → ∃ x ∈ Ioc 0 δ, Y x ω < Y 0 ω := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  by_cases hT : 0 < T
  swap
  · filter_upwards with ω δ hδ hδT
    linarith
  let x : ℕ → ℝ := bmPoint T
  let d : ℕ → ℝ := fun k => x k - x (k + 1)
  let c : ℕ → ℝ := fun k => (Real.sqrt (d k))⁻¹
  let V : ℕ → Ω → ℝ := fun k ω => Y (x k) ω - Y (x (k + 1)) ω
  let U : ℕ → Ω → ℝ := fun k ω => c k * V k ω
  have hVproc : IsGaussianProcess V P := by
    have h := isGaussianProcess_increments hY
      (fun k : ℕ => (⟨x k, bmPoint_mem_Icc hT k⟩ : Icc (0 : ℝ) T))
      (fun k : ℕ => (⟨x (k + 1), bmPoint_mem_Icc hT (k + 1)⟩ : Icc (0 : ℝ) T))
    simpa [V, x] using h
  have hUproc : IsGaussianProcess U P := by
    simpa [U, smul_eq_mul] using hVproc.smul c
  have hVcov : ∀ k l, k ≠ l → cov[V k, V l; P] = 0 := by
    intro k l hkl
    have hzero_of_lt : ∀ {k l : ℕ}, k < l → cov[V k, V l; P] = 0 := by
      intro k l hkl
      have h1 : k + 1 ≤ l := by omega
      have hxl : bmPoint T l ≤ bmPoint T (k + 1) := bmPoint_antitone hT h1
      have hxl1 : bmPoint T (l + 1) ≤ bmPoint T l := (bmPoint_succ_lt hT l).le
      have hxk : bmPoint T (k + 1) ≤ bmPoint T k := (bmPoint_succ_lt hT k).le
      have hA : bmPoint T (l + 1) ∈ Icc 0 T := bmPoint_mem_Icc hT (l + 1)
      have hB : bmPoint T l ∈ Icc 0 T := bmPoint_mem_Icc hT l
      have hC : bmPoint T (k + 1) ∈ Icc 0 T := bmPoint_mem_Icc hT (k + 1)
      have hD : bmPoint T k ∈ Icc 0 T := bmPoint_mem_Icc hT k
      have hzero := cov_increment_asc_eq_zero_of_le hY hm hv hA hB hC hD hxl1 hxl hxk
      have hzero' : cov[V l, V k; P] = 0 := by simpa [V, x] using hzero
      rw [covariance_comm]
      exact hzero'
    rcases lt_or_gt_of_ne hkl with hlt | hgt
    · exact hzero_of_lt hlt
    · rw [covariance_comm]
      exact hzero_of_lt hgt
  have hUcov : ∀ k l, k ≠ l → cov[U k, U l; P] = 0 := by
    intro k l hkl
    have h := hVcov k l hkl
    simp [U, covariance_const_mul_left, covariance_const_mul_right, h]
  have hUindep : iIndepFun U P := iIndepFun_real_of_isGaussianProcess hUproc hUcov
  have hUlaw : ∀ k, HasLaw (U k) (gaussianReal 0 (1 : ℝ≥0)) P := by
    intro k
    have hdpos : 0 < d k := by
      dsimp [d, x]
      exact sub_pos.mpr (bmPoint_succ_lt hT k)
    have hUlaw_gauss : HasGaussianLaw (U k) P := hUproc.hasGaussianLaw_eval k
    have hmeanV : ∫ ω, V k ω ∂P = 0 := by
      dsimp [V, x]
      exact integral_sub_eval_eq_zero hY hm (bmPoint_mem_Icc hT k) (bmPoint_mem_Icc hT (k + 1))
    have hmeanU : ∫ ω, U k ω ∂P = 0 := by
      dsimp [U]
      rw [integral_const_mul, hmeanV, mul_zero]
    have hUint : ∫ ω, (U k ω) ^ 2 ∂P = 1 := by
      have hc2 : c k ^ 2 = (d k)⁻¹ := by
        dsimp [c]
        rw [inv_pow, Real.sq_sqrt hdpos.le]
      have hsqint : ∫ ω, (V k ω) ^ 2 ∂P = d k := by
        dsimp [V, x, d]
        rw [hv (bmPoint T k) (bmPoint_mem_Icc hT k) (bmPoint T (k + 1))
          (bmPoint_mem_Icc hT (k + 1))]
        rw [abs_of_nonneg (sub_nonneg.mpr (bmPoint_succ_lt hT k).le)]
      calc
        ∫ ω, (U k ω) ^ 2 ∂P = ∫ ω, c k ^ 2 * (V k ω) ^ 2 ∂P := by
          apply integral_congr_ae
          filter_upwards with ω
          dsimp [U]
          ring
        _ = c k ^ 2 * ∫ ω, (V k ω) ^ 2 ∂P := by rw [integral_const_mul]
        _ = (d k)⁻¹ * d k := by rw [hc2, hsqint]
        _ = 1 := by exact inv_mul_cancel₀ (ne_of_gt hdpos)
    have hvarU : Var[U k; P] = 1 := by
      rw [variance_of_integral_eq_zero hUlaw_gauss.aemeasurable hmeanU]
      exact hUint
    refine ⟨hUlaw_gauss.aemeasurable, ?_⟩
    rw [hUlaw_gauss.map_eq_gaussianReal, hmeanU, hvarU]
    norm_num
  let U' : ℕ → Ω → ℝ := fun k => (hUproc.aemeasurable k).mk (U k)
  have hU'meas : ∀ k, Measurable (U' k) := fun k => (hUproc.aemeasurable k).measurable_mk
  have hU'ae : ∀ k, U k =ᵐ[P] U' k := fun k => (hUproc.aemeasurable k).ae_eq_mk
  have hU'indep : iIndepFun U' P := (iIndepFun_congr hU'ae).mp hUindep
  let p : ℝ≥0∞ := gaussianReal 0 (1 : ℝ≥0) (Iic (-1 : ℝ))
  have hp : 0 < p := gaussianReal_zero_one_Iic_neg_one_pos
  have hE'prob : ∀ k, P (U' k ⁻¹' Iic (-1 : ℝ)) = p := by
    intro k
    have hcongrSet : U' k ⁻¹' Iic (-1 : ℝ) =ᵐ[P] U k ⁻¹' Iic (-1 : ℝ) := by
      filter_upwards [hU'ae k] with ω h
      simp [h]
    rw [measure_congr hcongrSet]
    have hlawMeasure : P (U k ⁻¹' Iic (-1 : ℝ)) =
        gaussianReal 0 (1 : ℝ≥0) (Iic (-1 : ℝ)) := by
      simpa only [Set.preimage, Set.ofPred_mem_eq] using
        (hUlaw k).measure_eq (p := fun x : ℝ => x ∈ Iic (-1 : ℝ)) measurableSet_Iic
    exact hlawMeasure
  have hE'meas : ∀ k, MeasurableSet (U' k ⁻¹' Iic (-1 : ℝ)) :=
    fun k => measurableSet_Iic.preimage (hU'meas k)
  have hE'indep : iIndepSet (fun k => U' k ⁻¹' Iic (-1 : ℝ)) P := by
    rw [iIndepSet_iff_meas_biInter hE'meas]
    intro s
    exact hU'indep.measure_inter_preimage_eq_mul s (sets := fun _ => Iic (-1 : ℝ))
      (by intro i _; exact measurableSet_Iic)
  have hsumE' : (∑' k : ℕ, P (U' k ⁻¹' Iic (-1 : ℝ))) = ∞ := by
    have hconst : (fun k : ℕ => P (U' k ⁻¹' Iic (-1 : ℝ))) = fun _ => p := by
      funext k
      exact hE'prob k
    rw [hconst]
    exact ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) (ne_of_gt hp)
  have hlimEqOne : P (limsup (fun k => U' k ⁻¹' Iic (-1 : ℝ)) atTop) = 1 :=
    measure_limsup_eq_one hE'meas hE'indep hsumE'
  have hlimMeas : MeasurableSet (limsup (fun k => U' k ⁻¹' Iic (-1 : ℝ)) atTop) :=
    MeasurableSet.measurableSet_limsup hE'meas
  have hmemE' : ∀ᵐ ω ∂P, ω ∈ limsup (fun k => U' k ⁻¹' Iic (-1 : ℝ)) atTop :=
    ae_mem_of_measure_eq_one hlimMeas hlimEqOne
  have hU'freq : ∀ᵐ ω ∂P, ∃ᶠ k in atTop, U' k ω ≤ -1 := by
    filter_upwards [hmemE'] with ω hω
    have hfreq := mem_limsup_iff_frequently_mem.mp hω
    simpa only [Set.mem_preimage, Set.mem_Iic] using hfreq
  have hUeq_all : ∀ᵐ ω ∂P, ∀ k, U k ω = U' k ω := ae_all_iff.2 hU'ae
  have hUfreq : ∀ᵐ ω ∂P, ∃ᶠ k in atTop, U k ω ≤ -1 := by
    filter_upwards [hU'freq, hUeq_all] with ω hf heq
    refine hf.mono fun k hk => ?_
    rw [heq k]
    exact hk
  let Z : ℕ → Ω → ℝ := fun k ω => Y (x (k + 1)) ω - Y (0 : ℝ) ω
  let F : ℕ → Set Ω := fun k => {ω | Real.sqrt (x k) / 2 ≤ |Z k ω|}
  have hFbound : ∀ k, P (F k) ≤ ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k) := by
    intro k
    have hx0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
    have hxk1 : x (k + 1) ∈ Icc 0 T := by
      dsimp [x]
      exact bmPoint_mem_Icc hT (k + 1)
    have hZmean : ∫ ω, Z k ω ∂P = 0 := by
      dsimp [Z, x]
      exact integral_sub_eval_eq_zero hY hm (bmPoint_mem_Icc hT (k + 1)) hx0
    have hZmem : MemLp (Z k) 2 P := by
      dsimp [Z, x]
      exact (hasGaussianLaw_sub_eval hY (bmPoint_mem_Icc hT (k + 1)) hx0).memLp_two
    have hcpos : 0 < Real.sqrt (x k) / 2 := by
      apply div_pos
      · exact Real.sqrt_pos.mpr (bmPoint_pos hT k)
      · norm_num
    have hcheb := meas_ge_le_variance_div_sq hZmem hcpos
    have hset : {ω | Real.sqrt (x k) / 2 ≤ |Z k ω - (∫ ω, Z k ω ∂P)|} = F k := by
      ext ω
      simp [F, hZmean]
    rw [hset] at hcheb
    have hvarZ : Var[Z k; P] = x (k + 1) := by
      rw [variance_of_integral_eq_zero hZmem.aemeasurable hZmean]
      dsimp [Z, x]
      rw [hv (bmPoint T (k + 1)) (bmPoint_mem_Icc hT (k + 1)) 0 hx0]
      rw [sub_zero, abs_of_nonneg (bmPoint_pos hT (k + 1)).le]
    have hvar_eq : Var[Z k; P] / (Real.sqrt (x k) / 2) ^ 2 = 4 * x (k + 1) / x k := by
      rw [hvarZ]
      have hxpos : 0 < x k := bmPoint_pos hT k
      have hsq : (Real.sqrt (x k) / 2) ^ 2 = x k / 4 := by
        rw [div_pow, Real.sq_sqrt hxpos.le]
        norm_num
      rw [hsq]
      field_simp [ne_of_gt hxpos]
    have hratio : 4 * x (k + 1) / x k ≤ (2 : ℝ)⁻¹ ^ k := by
      have hxpos : 0 < x k := bmPoint_pos hT k
      have hstep0 : x (k + 1) ≤ x k / (2 : ℝ) ^ (k + 2) := by
        dsimp [x]
        exact bmPoint_succ_le_div_pow hT k
      have hstep1 : 4 * x (k + 1) ≤ 4 * (x k / (2 : ℝ) ^ (k + 2)) := by nlinarith
      have hstep2 : 4 * (x k / (2 : ℝ) ^ (k + 2)) / x k = 4 / (2 : ℝ) ^ (k + 2) := by
        field_simp [ne_of_gt hxpos, show (2 : ℝ) ^ (k + 2) ≠ 0 by positivity]
      have hle := div_le_div_of_nonneg_right hstep1 hxpos.le
      rw [hstep2] at hle
      have heq : (4 : ℝ) / (2 : ℝ) ^ (k + 2) = (2 : ℝ)⁻¹ ^ k := by
        rw [inv_pow, div_eq_mul_inv]
        have hpow : (2 : ℝ) ^ (k + 2) = 4 * (2 : ℝ) ^ k := by
          rw [pow_add]
          ring_nf
        rw [hpow]
        field_simp [show (2 : ℝ) ^ k ≠ 0 by positivity]
      exact hle.trans_eq heq
    calc
      P (F k) ≤ ENNReal.ofReal (Var[Z k; P] / (Real.sqrt (x k) / 2) ^ 2) := hcheb
      _ = ENNReal.ofReal (4 * x (k + 1) / x k) := by rw [hvar_eq]
      _ ≤ ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k) := ENNReal.ofReal_le_ofReal hratio
  have hgeom : Summable (fun k : ℕ => (2 : ℝ)⁻¹ ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hsumF : (∑' k : ℕ, P (F k)) ≠ ∞ := by
    have hle := ENNReal.tsum_le_tsum hFbound
    exact ne_top_of_le_ne_top hgeom.tsum_ofReal_ne_top hle
  have hFev : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ω ∉ F k := ae_eventually_notMem hsumF
  filter_upwards [hUfreq, hFev] with ω hUfreqω hFevω
  intro δ hδ hδT
  have hxev : ∀ᶠ k in atTop, x k < δ := by
    have h := (tendsto_bmPoint_zero hT).eventually (Iio_mem_nhds hδ)
    simpa [x] using h
  obtain ⟨k, hkU, hxklt, hknot⟩ :=
    (hUfreqω.and_eventually (hxev.and hFevω)).exists
  have habs : |Z k ω| < Real.sqrt (x k) / 2 := not_le.mp hknot
  have hZlt : Z k ω < Real.sqrt (x k) / 2 := lt_of_le_of_lt (le_abs_self _) habs
  have hdiff_pos : 0 < x k - x (k + 1) := by
    dsimp [x]
    exact sub_pos.mpr (bmPoint_succ_lt hT k)
  have hsqrtpos : 0 < Real.sqrt (x k - x (k + 1)) := Real.sqrt_pos.mpr hdiff_pos
  have hstep : Y (x k) ω - Y (x (k + 1)) ω ≤ -Real.sqrt (x k - x (k + 1)) := by
    have hkU' : c k * (Y (x k) ω - Y (x (k + 1)) ω) ≤ -1 := by
      simpa [U, V] using hkU
    have hmul := mul_le_mul_of_nonneg_left hkU' hsqrtpos.le
    have hL : Real.sqrt (x k - x (k + 1)) *
        (c k * (Y (x k) ω - Y (x (k + 1)) ω)) =
        Y (x k) ω - Y (x (k + 1)) ω := by
      dsimp [c, d]
      field_simp [ne_of_gt hsqrtpos]
    have hR : Real.sqrt (x k - x (k + 1)) * (-1) =
        -Real.sqrt (x k - x (k + 1)) := by ring
    rw [hL, hR] at hmul
    exact hmul
  have hd_gt : x k / 4 < x k - x (k + 1) := by
    have hs := bmPoint_succ_le_div_eight hT k
    have hxpos : 0 < x k := bmPoint_pos hT k
    dsimp [x] at hs ⊢
    linarith
  have hsqrt_lt : Real.sqrt (x k) / 2 < Real.sqrt (x k - x (k + 1)) := by
    have hxpos : 0 < x k := bmPoint_pos hT k
    have h1 : Real.sqrt (x k / 4) < Real.sqrt (x k - x (k + 1)) :=
      Real.sqrt_lt_sqrt (by positivity) hd_gt
    have h2 : Real.sqrt (x k / 4) = Real.sqrt (x k) / 2 := by
      rw [Real.sqrt_div hxpos.le]
      have h4 : Real.sqrt (4 : ℝ) = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h4]
    rwa [h2] at h1
  have hnext : Y (x (k + 1)) ω - Y 0 ω < Real.sqrt (x k) / 2 := by
    simpa [Z] using hZlt
  have hYlt : Y (x k) ω < Y 0 ω := by
    have : Y (x k) ω - Y 0 ω < 0 := by linarith [hstep, hnext, hsqrt_lt]
    exact sub_lt_zero.mp this
  exact ⟨x k, ⟨bmPoint_pos hT k, le_of_lt hxklt⟩, hYlt⟩

private lemma iInf_sub_add_eq_of_bddBelow {ι : Type*} [Nonempty ι]
    {f : ι → ℝ} (c : ℝ) (hb : BddBelow (Set.range f)) :
    (⨅ i, (f i - c)) + c = ⨅ i, f i := by
  have hb' : BddBelow (Set.range (fun i => f i - c)) := by
    rcases hb with ⟨b, hb⟩
    refine ⟨b - c, ?_⟩
    rintro _ ⟨i, rfl⟩
    have := hb ⟨i, rfl⟩
    linarith
  apply le_antisymm
  · apply le_ciInf
    intro i
    have hi : (⨅ j, (f j - c)) ≤ f i - c := ciInf_le hb' i
    linarith
  · have h : (⨅ i, f i) - c ≤ ⨅ i, (f i - c) := by
      apply le_ciInf
      intro i
      have hi : (⨅ j, f j) ≤ f i := ciInf_le hb i
      linarith
    linarith

private lemma measure_eq_zero_of_indepFun_eq_sub {P : Measure Ω}
    [IsProbabilityMeasure P] {X A B : Ω → ℝ}
    (hInd : IndepFun X (fun ω => (A ω, B ω)) P)
    (hX : AEMeasurable X P) (hA : AEMeasurable A P) (hB : AEMeasurable B P)
    (hNoAtoms : NullSingletonClass (P.map X)) :
    P {ω | X ω = A ω - B ω} = 0 := by
  have : NullSingletonClass (P.map X) := hNoAtoms
  let Y : Ω → ℝ × ℝ := fun ω => (A ω, B ω)
  let S : Set (ℝ × (ℝ × ℝ)) := {p | p.1 = p.2.1 - p.2.2}
  have hS : MeasurableSet S := by
    apply measurableSet_eq_fun
    · exact measurable_fst
    · exact (measurable_fst.comp measurable_snd).sub (measurable_snd.comp measurable_snd)
  have hYmeas : AEMeasurable Y P := hA.prodMk hB
  have hmap : P.map (fun ω => (X ω, Y ω)) = (P.map X).prod (P.map Y) :=
    (indepFun_iff_map_prod_eq_prod_map_map hX hYmeas).mp hInd
  have hpre : {ω | X ω = A ω - B ω} = (fun ω => (X ω, Y ω)) ⁻¹' S := rfl
  rw [hpre, ← Measure.map_apply_of_aemeasurable (hX.prodMk hYmeas) hS, hmap]
  rw [Measure.prod_apply_symm hS]
  have hinner : ∀ y : ℝ × ℝ,
      (P.map X) ((fun x : ℝ => (x, y)) ⁻¹' S) = 0 := by
    intro y
    have hset : (fun x : ℝ => (x, y)) ⁻¹' S = {y.1 - y.2} := by
      ext x
      simp [S]
    rw [hset]
    exact measure_singleton _
  simp [hinner]

private lemma iInf_rat_Icc_eq_of_continuousOn {T : ℝ} {f : ℝ → ℝ} {a b x : ℝ}
    (hcont : ContinuousOn f (Icc (0 : ℝ) T))
    (hax : a < x) (hxb : x < b) (h0a : 0 ≤ a) (hbT : b ≤ T)
    (hmin : ∀ w ∈ Icc a b, f x ≤ f w) :
    (⨅ q : {q : ℚ // a ≤ (q : ℝ) ∧ (q : ℝ) ≤ b}, f q) = f x := by
  let S := {q : ℚ // a ≤ (q : ℝ) ∧ (q : ℝ) ≤ b}
  have hne : Nonempty S := by
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_trans hax hxb)
    exact ⟨⟨q, hq1.le, hq2.le⟩⟩
  have hx0 : x ∈ Icc (0 : ℝ) T := ⟨le_trans h0a hax.le, le_trans hxb.le hbT⟩
  have : Nonempty S := hne
  have hcont_ab : ContinuousOn f (Icc a b) :=
    hcont.mono (Icc_subset_Icc h0a hbT)
  have hbdd : BddBelow (Set.range (fun q : S => f (q : ℝ))) := by
    have hbdd_img : BddBelow (f '' Icc a b) := isCompact_Icc.bddBelow_image hcont_ab
    refine hbdd_img.mono ?_
    rintro _ ⟨q, rfl⟩
    exact ⟨q.1, q.2, rfl⟩
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨δ, hδ, hdist⟩ := (Metric.continuousOn_iff.mp hcont) x hx0 ε hε
    have hmax_lt : max a (x - δ) < min b (x + δ) := by
      apply lt_min
      · exact max_lt_iff.mpr ⟨hax.trans hxb, by linarith⟩
      · exact max_lt_iff.mpr ⟨by linarith, by linarith⟩
    obtain ⟨q, hqmax, hqmin⟩ := exists_rat_btwn hmax_lt
    have hq_in : a ≤ (q : ℝ) ∧ (q : ℝ) ≤ b := by
      constructor
      · exact (le_max_left a (x - δ)).trans hqmax.le
      · exact hqmin.le.trans (min_le_left b (x + δ))
    have hq0 : (q : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_trans h0a hq_in.1, le_trans hq_in.2 hbT⟩
    have hqdist : dist (q : ℝ) x < δ := by
      rw [Real.dist_eq]
      apply abs_lt.mpr
      constructor
      · have : x - δ < (q : ℝ) := (le_max_right a (x - δ)).trans_lt hqmax
        linarith
      · have : (q : ℝ) < x + δ := hqmin.trans_le (min_le_right b (x + δ))
        linarith
    have hfd : dist (f (q : ℝ)) (f x) < ε := hdist (q : ℝ) hq0 hqdist
    rw [Real.dist_eq] at hfd
    have hle : (⨅ q : S, f q) ≤ f (q : ℝ) := ciInf_le hbdd ⟨q, hq_in⟩
    have hlt : f (q : ℝ) < f x + ε := by
      have := (abs_lt.mp hfd).2
      linarith
    linarith
  · apply le_ciInf
    intro q
    exact hmin (q : ℝ) q.2

private lemma measure_rational_infima_eq_zero
    (hY : IsGaussianProcess (fun x : Icc (0 : ℝ) T => Y x) P)
    (hm : ∀ x ∈ Icc 0 T, ∫ ω, Y x ω ∂P = 0)
    (hv : ∀ x ∈ Icc 0 T, ∀ y ∈ Icc 0 T, ∫ ω, (Y x ω - Y y ω) ^ 2 ∂P = |x - y|)
    (hcont : ∀ᵐ ω ∂P, ContinuousOn (fun x => Y x ω) (Icc (0 : ℝ) T))
    {ar ur ur' br : ℚ}
    (har : 0 ≤ (ar : ℝ)) (hau : (ar : ℝ) < ur) (huu : (ur : ℝ) < ur')
    (hub : (ur' : ℝ) < br) (hbr : (br : ℝ) ≤ T) :
    P {ω | (⨅ q : {q : ℚ // (ar : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ (ur : ℝ)}, Y (q : ℝ) ω) =
           (⨅ q : {q : ℚ // (ur' : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ (br : ℝ)}, Y (q : ℝ) ω)} = 0 := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  let LIdx := {q : ℚ // (ar : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ (ur : ℝ)}
  let RIdx := {q : ℚ // (ur' : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ (br : ℝ)}
  let M : Unit → Ω → ℝ := fun _ ω => Y (ur' : ℝ) ω - Y (ur : ℝ) ω
  let S : (LIdx ⊕ RIdx) → Ω → ℝ := fun s ω =>
    match s with
    | Sum.inl q => Y (q.1 : ℝ) ω - Y (ur : ℝ) ω
    | Sum.inr q => Y (q.1 : ℝ) ω - Y (ur' : ℝ) ω
  have h0u : 0 ≤ (ur : ℝ) := le_trans har hau.le
  have h0u' : 0 ≤ (ur' : ℝ) := le_trans h0u huu.le
  have hurT : (ur : ℝ) ≤ T := le_trans (le_trans huu.le hub.le) hbr
  have hu'T : (ur' : ℝ) ≤ T := le_trans hub.le hbr
  have hur_mem : (ur : ℝ) ∈ Icc (0 : ℝ) T := ⟨h0u, hurT⟩
  have hur'_mem : (ur' : ℝ) ∈ Icc (0 : ℝ) T := ⟨h0u', hu'T⟩
  have hmemL : ∀ q : LIdx, (q.1 : ℝ) ∈ Icc (0 : ℝ) T := fun q =>
    ⟨le_trans har q.2.1, le_trans (le_trans q.2.2 huu.le) hu'T⟩
  have hmemR : ∀ q : RIdx, (q.1 : ℝ) ∈ Icc (0 : ℝ) T := fun q =>
    ⟨le_trans h0u' q.2.1, le_trans q.2.2 hbr⟩
  have : Nonempty LIdx := by
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hau
    exact ⟨⟨q, hq1.le, hq2.le⟩⟩
  have : Nonempty RIdx := by
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hub
    exact ⟨⟨q, hq1.le, hq2.le⟩⟩
  let l : Unit ⊕ (LIdx ⊕ RIdx) → Icc (0 : ℝ) T := fun i =>
    match i with
    | Sum.inl _ => ⟨(ur' : ℝ), hur'_mem⟩
    | Sum.inr (Sum.inl q) => ⟨(q.1 : ℝ), hmemL q⟩
    | Sum.inr (Sum.inr q) => ⟨(q.1 : ℝ), hmemR q⟩
  let r : Unit ⊕ (LIdx ⊕ RIdx) → Icc (0 : ℝ) T := fun i =>
    match i with
    | Sum.inl _ => ⟨(ur : ℝ), hur_mem⟩
    | Sum.inr (Sum.inl _) => ⟨(ur : ℝ), hur_mem⟩
    | Sum.inr (Sum.inr _) => ⟨(ur' : ℝ), hur'_mem⟩
  have hproc0 : IsGaussianProcess (fun i ω => Y (l i) ω - Y (r i) ω) P :=
    isGaussianProcess_increments hY l r
  have hproc : IsGaussianProcess (Sum.elim M S) P := by
    convert hproc0 using 1
    ext i ω
    cases i with
    | inl u => cases u; simp [Sum.elim, M, l, r]
    | inr s =>
      cases s with
      | inl q => simp [Sum.elim, S, l, r]
      | inr q => simp [Sum.elim, S, l, r]
  have hcov : ∀ (u : Unit) (s : LIdx ⊕ RIdx), cov[M u, S s; P] = 0 := by
    intro u s
    cases s with
    | inl q =>
      have hqmem : (q.1 : ℝ) ∈ Icc (0 : ℝ) T := hmemL q
      have hqle : (q.1 : ℝ) ≤ (ur : ℝ) := q.2.2
      have h := cov_increment hY hm hv (x := (ur' : ℝ)) (y := (ur : ℝ))
        (u := (q.1 : ℝ)) (v := (ur : ℝ)) hur'_mem hur_mem hqmem hur_mem
      dsimp [M, S]
      rw [h]
      rw [abs_of_nonneg (by linarith : 0 ≤ (ur' : ℝ) - (ur : ℝ)),
        abs_of_nonneg (by linarith : 0 ≤ (ur : ℝ) - (q.1 : ℝ)),
        abs_of_nonneg (by linarith : 0 ≤ (ur' : ℝ) - (q.1 : ℝ))]
      simp only [sub_self, abs_zero]
      ring
    | inr q =>
      have hqmem : (q.1 : ℝ) ∈ Icc (0 : ℝ) T := hmemR q
      have hqge : (ur' : ℝ) ≤ (q.1 : ℝ) := q.2.1
      have h := cov_increment hY hm hv (x := (ur' : ℝ)) (y := (ur : ℝ))
        (u := (q.1 : ℝ)) (v := (ur' : ℝ)) hur'_mem hur_mem hqmem hur'_mem
      dsimp [M, S]
      rw [h]
      rw [abs_of_nonpos (by linarith : (ur : ℝ) - (q.1 : ℝ) ≤ 0),
        abs_of_nonpos (by linarith : (ur' : ℝ) - (q.1 : ℝ) ≤ 0),
        abs_of_nonpos (by linarith : (ur : ℝ) - (ur' : ℝ) ≤ 0)]
      simp only [sub_self, abs_zero]
      ring
  have hInd0 : IndepFun (fun ω (_ : Unit) => M () ω) (fun ω s => S s ω) P :=
    hproc.indepFun_of_covariance_eq_zero
      (fun u => by simpa [Sum.elim] using hproc.aemeasurable (Sum.inl u))
      (fun s => by simpa [Sum.elim] using hproc.aemeasurable (Sum.inr s))
      hcov
  let A : Ω → ℝ := fun ω => ⨅ q : LIdx, S (Sum.inl q) ω
  let B : Ω → ℝ := fun ω => ⨅ q : RIdx, S (Sum.inr q) ω
  have mA : AEMeasurable A P := by
    apply AEMeasurable.iInf
    intro q
    simpa [Sum.elim] using hproc.aemeasurable (Sum.inr (Sum.inl q))
  have mB : AEMeasurable B P := by
    apply AEMeasurable.iInf
    intro q
    simpa [Sum.elim] using hproc.aemeasurable (Sum.inr (Sum.inr q))
  have hpsi : Measurable (fun f : (LIdx ⊕ RIdx) → ℝ =>
      (⨅ q : LIdx, f (Sum.inl q), ⨅ q : RIdx, f (Sum.inr q))) := by
    apply Measurable.prodMk
    · exact Measurable.iInf (fun q => measurable_pi_apply (Sum.inl q))
    · exact Measurable.iInf (fun q => measurable_pi_apply (Sum.inr q))
  have hIndAB : IndepFun (fun ω => M () ω) (fun ω => (A ω, B ω)) P := by
    let φ : (Unit → ℝ) → ℝ := fun f => f ()
    have hφ : Measurable φ := measurable_pi_apply ()
    have h := hInd0.comp
      (φ := φ)
      (ψ := fun f : (LIdx ⊕ RIdx) → ℝ =>
        (⨅ q : LIdx, f (Sum.inl q), ⨅ q : RIdx, f (Sum.inr q)))
      hφ hpsi
    simpa [Function.comp_def, φ, A, B] using h
  let X : Ω → ℝ := fun ω => M () ω
  have hXlaw : HasLaw X (gaussianReal 0 (Real.toNNReal |(ur' : ℝ) - (ur : ℝ)|)) P :=
    hasLaw_increment hY hm hv hur'_mem hur_mem
  have hXno : NullSingletonClass (P.map X) := by
    rw [hXlaw.map_eq]
    apply nullSingletonClass_gaussianReal
    intro hzero
    have hpos : 0 < |(ur' : ℝ) - (ur : ℝ)| := abs_pos.mpr (ne_of_gt (sub_pos.mpr huu))
    exact (ne_of_gt (Real.toNNReal_pos.mpr hpos)) hzero
  have hXmeas : AEMeasurable X P := by
    simpa [X, Sum.elim] using hproc.aemeasurable (Sum.inl ())
  have hEqZero : P {ω | X ω = A ω - B ω} = 0 :=
    measure_eq_zero_of_indepFun_eq_sub hIndAB hXmeas mA mB hXno
  let m1 : Ω → ℝ := fun ω => ⨅ q : LIdx, Y (q.1 : ℝ) ω
  let m2 : Ω → ℝ := fun ω => ⨅ q : RIdx, Y (q.1 : ℝ) ω
  let C : Set Ω := {ω | ContinuousOn (fun x => Y x ω) (Icc (0 : ℝ) T)}
  have hCnull : P Cᶜ = 0 := by
    have hset : Cᶜ = {ω | ¬ ContinuousOn (fun x => Y x ω) (Icc (0 : ℝ) T)} := by
      ext ω
      simp [C]
    rw [hset]
    exact ae_iff.mp hcont
  have hsub : {ω | m1 ω = m2 ω} ⊆ {ω | X ω = A ω - B ω} ∪ Cᶜ := by
    intro ω hω
    by_cases hc : ω ∈ C
    · left
      have hcontω : ContinuousOn (fun x => Y x ω) (Icc (0 : ℝ) T) := hc
      have hbddL : BddBelow (Set.range (fun q : LIdx => Y (q.1 : ℝ) ω)) := by
        have hcontL : ContinuousOn (fun x => Y x ω) (Icc (ar : ℝ) (ur : ℝ)) :=
          hcontω.mono (Icc_subset_Icc har (le_trans huu.le hu'T))
        have hbdd_img : BddBelow ((fun x => Y x ω) '' Icc (ar : ℝ) (ur : ℝ)) :=
          isCompact_Icc.bddBelow_image hcontL
        refine hbdd_img.mono ?_
        rintro _ ⟨q, rfl⟩
        exact ⟨q.1, q.2, rfl⟩
      have hbddR : BddBelow (Set.range (fun q : RIdx => Y (q.1 : ℝ) ω)) := by
        have hcontR : ContinuousOn (fun x => Y x ω) (Icc (ur' : ℝ) (br : ℝ)) :=
          hcontω.mono (Icc_subset_Icc h0u' hbr)
        have hbdd_img : BddBelow ((fun x => Y x ω) '' Icc (ur' : ℝ) (br : ℝ)) :=
          isCompact_Icc.bddBelow_image hcontR
        refine hbdd_img.mono ?_
        rintro _ ⟨q, rfl⟩
        exact ⟨q.1, q.2, rfl⟩
      have hm1 : m1 ω = Y (ur : ℝ) ω + A ω := by
        have htrans := iInf_sub_add_eq_of_bddBelow
          (f := fun q : LIdx => Y (q.1 : ℝ) ω) (Y (ur : ℝ) ω) hbddL
        have hAeq : A ω = ⨅ q : LIdx, (Y (q.1 : ℝ) ω - Y (ur : ℝ) ω) := by
          simp [A, S]
        dsimp [m1]
        rw [hAeq, add_comm, ← htrans]
      have hm2 : m2 ω = Y (ur' : ℝ) ω + B ω := by
        have htrans := iInf_sub_add_eq_of_bddBelow
          (f := fun q : RIdx => Y (q.1 : ℝ) ω) (Y (ur' : ℝ) ω) hbddR
        have hBeq : B ω = ⨅ q : RIdx, (Y (q.1 : ℝ) ω - Y (ur' : ℝ) ω) := by
          simp [B, S]
        dsimp [m2]
        rw [hBeq, add_comm, ← htrans]
      change m1 ω = m2 ω at hω
      rw [hm1, hm2] at hω
      change X ω = A ω - B ω
      dsimp [X, M]
      linarith
    · right
      exact hc
  exact measure_mono_null hsub (measure_union_null hEqZero hCnull)

/-- **A Brownian path attains its minimum over an interval at no two interior points.** If a
continuous Brownian path takes the same value at two interior points of an interval, then it takes a
smaller value somewhere in the interval. -/
theorem ae_forall_exists_lt_of_eq_of_increments
    (hY : IsGaussianProcess (fun x : Icc (0 : ℝ) T => Y x) P)
    (hm : ∀ x ∈ Icc 0 T, ∫ ω, Y x ω ∂P = 0)
    (hv : ∀ x ∈ Icc 0 T, ∀ y ∈ Icc 0 T, ∫ ω, (Y x ω - Y y ω) ^ 2 ∂P = |x - y|)
    (hcont : ∀ᵐ ω ∂P, ContinuousOn (fun x => Y x ω) (Icc 0 T)) :
    ∀ᵐ ω ∂P, ∀ a b x y, 0 ≤ a → a < x → x < y → y < b → b ≤ T →
      Y x ω = Y y ω → ∃ w ∈ Icc a b, Y w ω < Y x ω := by
  let R := {p : ℚ × ℚ × ℚ × ℚ //
    0 ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) < (p.2.1 : ℝ) ∧
      (p.2.1 : ℝ) < (p.2.2.1 : ℝ) ∧ (p.2.2.1 : ℝ) < (p.2.2.2 : ℝ) ∧
      (p.2.2.2 : ℝ) ≤ T}
  have hR : ∀ᵐ ω ∂P, ∀ p : R,
      (⨅ q : {q : ℚ // (p.1.1 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ (p.1.2.1 : ℝ)},
          Y (q : ℝ) ω) ≠
        (⨅ q : {q : ℚ // (p.1.2.2.1 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ (p.1.2.2.2 : ℝ)},
          Y (q : ℝ) ω) := by
    rw [ae_all_iff]
    intro p
    have hp := p.2
    have hzero := measure_rational_infima_eq_zero hY hm hv hcont hp.1 hp.2.1
      hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2
    rw [ae_iff]
    simpa using hzero
  filter_upwards [hcont, hR] with ω hc hrat
  intro a b x y ha hax hxy hyb hb hYeq
  by_contra hnot
  push Not at hnot
  obtain ⟨ar, har1, har2⟩ := exists_rat_btwn hax
  obtain ⟨ur, hxur, hury⟩ := exists_rat_btwn hxy
  obtain ⟨ur', hurur', hur'y⟩ := exists_rat_btwn hury
  obtain ⟨br, hybr, hbrb⟩ := exists_rat_btwn hyb
  have har0 : 0 ≤ (ar : ℝ) := le_trans ha har1.le
  have har_ur : (ar : ℝ) < (ur : ℝ) := lt_trans har2 hxur
  have hur_br : (ur' : ℝ) < (br : ℝ) := lt_trans hur'y hybr
  have hbrT : (br : ℝ) ≤ T := le_trans hbrb.le hb
  let p : R := ⟨(ar, ur, ur', br), ⟨har0, har_ur, hurur', hur_br, hbrT⟩⟩
  have hne := hrat p
  have hmin1 : ∀ w ∈ Icc (ar : ℝ) (ur : ℝ), Y x ω ≤ Y w ω := by
    intro w hw
    exact hnot w ⟨le_trans har1.le hw.1, le_trans hw.2 (le_trans hury.le hyb.le)⟩
  have hmin2 : ∀ w ∈ Icc (ur' : ℝ) (br : ℝ), Y y ω ≤ Y w ω := by
    intro w hw
    have hxw : Y x ω ≤ Y w ω :=
      hnot w ⟨le_trans har1.le (le_trans har_ur.le (le_trans hurur'.le hw.1)),
        le_trans hw.2 hbrb.le⟩
    simpa [hYeq] using hxw
  have hm1 : (⨅ q : {q : ℚ // (ar : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ (ur : ℝ)},
      Y (q : ℝ) ω) = Y x ω :=
    iInf_rat_Icc_eq_of_continuousOn hc har2 hxur har0 (le_trans hury.le (le_trans hyb.le hb))
      hmin1
  have hm2 : (⨅ q : {q : ℚ // (ur' : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ (br : ℝ)},
      Y (q : ℝ) ω) = Y y ω :=
    iInf_rat_Icc_eq_of_continuousOn hc hur'y hybr
      (le_trans har0 (le_trans har_ur.le hurur'.le))
      hbrT hmin2
  have hm2' : (⨅ q : {q : ℚ // (ur' : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ (br : ℝ)},
      Y (q : ℝ) ω) = Y x ω := by
    rw [hm2, hYeq]
  have heq : (⨅ q : {q : ℚ // (ar : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ (ur : ℝ)}, Y (q : ℝ) ω) =
      (⨅ q : {q : ℚ // (ur' : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ (br : ℝ)}, Y (q : ℝ) ω) := by
    rw [hm1, hm2']
  exact hne heq

end BrownianMap

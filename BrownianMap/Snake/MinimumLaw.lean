/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.ContinuumTrees.Coding
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Order.Filter.CountableInter

/-!
# The least label over an interval has no atom

For a continuous coding function `e` and a centred Gaussian process `z` with continuous paths
and covariance `min_{[s,t]} e`, the minimum of `z` over an interval `[a, b]` on which `e` is
positive is almost surely not equal to a given value. Consequently, when `e 0 = 0` and `e` is
positive on `(0, 1)`, a path that is at most `y < 0` at a time `t` goes strictly below `y` before
any later time.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set BGW BGW.ContinuumTrees.Coding
open scoped unitInterval

namespace BrownianMap

private noncomputable def qTime (q : ℚ) : I :=
  ⟨max 0 (min 1 (q : ℝ)), le_max_left _ _,
    max_le zero_le_one (min_le_left _ _)⟩

private lemma abs_qTime_val_sub_le (q : ℚ) (t : I) :
    |(qTime q : ℝ) - (t : ℝ)| ≤ |(q : ℝ) - (t : ℝ)| := by
  have hq0 : (qTime q : ℝ) = max 0 (min 1 (q : ℝ)) := rfl
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  rw [hq0]
  rcases le_total (q : ℝ) 0 with h | h
  · have hq1 : (q : ℝ) ≤ 1 := by linarith
    have hmax : max 0 (min 1 (q : ℝ)) = 0 := by simp [h, hq1]
    rw [hmax]
    rw [show |0 - (t : ℝ)| = (t : ℝ) by
      rw [zero_sub, abs_neg, abs_of_nonneg ht0]]
    rw [show |(q : ℝ) - (t : ℝ)| = (t : ℝ) - (q : ℝ) by
      rw [abs_of_nonpos (by linarith : (q : ℝ) - (t : ℝ) ≤ 0)]
      ring]
    linarith
  · rcases le_total (q : ℝ) 1 with h1 | h1
    · have hmax : max 0 (min 1 (q : ℝ)) = (q : ℝ) := by simp [h, h1]
      rw [hmax]
    · have hmax : max 0 (min 1 (q : ℝ)) = 1 := by simp [h1]
      rw [hmax]
      rw [show |1 - (t : ℝ)| = 1 - (t : ℝ) by
        rw [abs_of_nonneg (by linarith : 0 ≤ 1 - (t : ℝ))]]
      rw [show |(q : ℝ) - (t : ℝ)| = (q : ℝ) - (t : ℝ) by
        rw [abs_of_nonneg (by linarith : 0 ≤ (q : ℝ) - (t : ℝ))]]
      linarith

private lemma denseRange_qTime : DenseRange qTime := by
  rw [Metric.denseRange_iff]
  intro t ε hε
  obtain ⟨q, hq⟩ := Metric.denseRange_iff.mp Rat.denseRange_cast (t : ℝ) ε hε
  refine ⟨q, ?_⟩
  have hq' : |(t : ℝ) - (q : ℝ)| < ε := by
    simpa [Real.dist_eq] using hq
  have hsub : dist t (qTime q) = |(t : ℝ) - (qTime q : ℝ)| := by
    rw [Subtype.dist_eq, Real.dist_eq]
  rw [hsub, abs_sub_comm]
  have hq'' : |(q : ℝ) - (t : ℝ)| < ε := by simpa [abs_sub_comm] using hq'
  exact lt_of_le_of_lt (abs_qTime_val_sub_le q t) hq''

private noncomputable def minCoef (e : C(I, ℝ)) (a : I) : C(I, ℝ) where
  toFun s := intervalMin e a s / e a
  continuous_toFun := by
    have h1 : Continuous (fun s : I => intervalMin e a s) :=
      (continuous_intervalMin e).comp (continuous_const.prodMk continuous_id)
    exact h1.div_const (e a)

private lemma minCoef_pos {e : C(I, ℝ)} {a b s : I} (hab : a ≤ b)
    (hpos : ∀ t ∈ Icc a b, 0 < e t) (hs : s ∈ Icc a b) :
    0 < minCoef e a s := by
  have hsa : a ≤ s := hs.1
  have hea : 0 < e a := hpos a ⟨le_rfl, hab⟩
  obtain ⟨r, hr, hmin⟩ := exists_intervalMin e a s
  rw [Set.uIcc_of_le hsa] at hr
  have hr' : r ∈ Icc a b := ⟨hr.1, hr.2.trans hs.2⟩
  have hpos' : 0 < e r := hpos r hr'
  rw [show minCoef e a s = intervalMin e a s / e a from rfl, hmin]
  exact div_pos hpos' hea

private lemma minCoef_le_one {e : C(I, ℝ)} {a s : I} (hea : 0 < e a) :
    minCoef e a s ≤ 1 := by
  rw [show minCoef e a s = intervalMin e a s / e a from rfl, div_le_one hea]
  exact intervalMin_le e a s Set.left_mem_uIcc

private lemma exists_minCoef_pos_lower {e : C(I, ℝ)} {a b : I} (hab : a ≤ b)
    (hpos : ∀ t ∈ Icc a b, 0 < e t) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Icc a b, δ ≤ minCoef e a s := by
  have hne : (Icc a b : Set I).Nonempty := ⟨a, le_rfl, hab⟩
  have hc : Continuous (fun s : I => minCoef e a s) := (minCoef e a).continuous
  obtain ⟨s0, hs0, hmin⟩ := isCompact_Icc.exists_isMinOn hne hc.continuousOn
  exact ⟨minCoef e a s0, minCoef_pos hab hpos hs0, fun s hs => hmin hs⟩

private def goodSet (a b : I) : Set I :=
  ({a, b} : Set I) ∪ (Set.range qTime ∩ Icc a b)

private lemma goodSet_countable (a b : I) : (goodSet a b).Countable := by
  have h1 : (({a, b} : Set I)).Countable := (Set.toFinite _).countable
  have h2 : (Set.range qTime ∩ Icc a b : Set I).Countable :=
    Set.Countable.mono Set.inter_subset_left (Set.countable_range qTime)
  exact h1.union h2

private lemma goodSet_subset {a b : I} (hab : a ≤ b) : goodSet a b ⊆ Icc a b := by
  intro s hs
  rcases hs with hs | ⟨_, hs⟩
  · rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl
    · exact ⟨le_rfl, hab⟩
    · exact ⟨hab, le_rfl⟩
  · exact hs

private lemma goodSet_mem_a (a b : I) : a ∈ goodSet a b := by simp [goodSet]

private lemma dense_goodSet (a b : I) :
    Icc a b ⊆ closure (goodSet a b) := by
  intro r hr
  rw [Metric.mem_closure_iff]
  intro ε hε
  by_cases hra : r = a
  · refine ⟨a, ?_, ?_⟩
    · simp [goodSet]
    · simp [hra, hε]
  by_cases hrb : r = b
  · refine ⟨b, ?_, ?_⟩
    · simp [goodSet]
    · simp [hrb, hε]
  · have har : a < r := lt_of_le_of_ne hr.1 (Ne.symm hra)
    have hrb' : r < b := lt_of_le_of_ne hr.2 hrb
    let δ : ℝ := min (((r : ℝ) - (a : ℝ)) / 2)
      (min (((b : ℝ) - (r : ℝ)) / 2) (ε / 2))
    have har' : (a : ℝ) < (r : ℝ) := har
    have hrb'' : (r : ℝ) < (b : ℝ) := hrb'
    have hδ : 0 < δ := by
      refine lt_min (by linarith) (lt_min (by linarith) (by linarith))
    obtain ⟨q, hq⟩ := Metric.denseRange_iff.mp denseRange_qTime r δ hδ
    have hq' : |(r : ℝ) - (qTime q : ℝ)| < δ := by
      rw [Subtype.dist_eq, Real.dist_eq] at hq
      exact hq
    have hδ1 : δ ≤ ((r : ℝ) - (a : ℝ)) / 2 := min_le_left _ _
    have hδ2 : δ ≤ ((b : ℝ) - (r : ℝ)) / 2 :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hδ3 : δ ≤ ε / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have hqt_gt_a : (a : ℝ) < (qTime q : ℝ) := by
      have h := (abs_lt.mp hq').2
      linarith
    have hqt_lt_b : (qTime q : ℝ) < (b : ℝ) := by
      have h := (abs_lt.mp hq').1
      linarith
    have hqt_mem : qTime q ∈ Icc a b := ⟨le_of_lt hqt_gt_a, le_of_lt hqt_lt_b⟩
    refine ⟨qTime q, ?_, ?_⟩
    · exact Or.inr ⟨⟨q, rfl⟩, hqt_mem⟩
    · have hdist : dist r (qTime q) = |(r : ℝ) - (qTime q : ℝ)| := by
        rw [Subtype.dist_eq, Real.dist_eq]
      rw [hdist]
      linarith

private lemma sInf_image_goodSet {g : C(I, ℝ)} {a b : I} (hab : a ≤ b) :
    sInf (g '' goodSet a b) = intervalMin g a b := by
  set T : Set I := Icc a b
  set S : Set I := goodSet a b
  have hS_sub : S ⊆ T := goodSet_subset hab
  have hS_closure : T ⊆ closure S := dense_goodSet a b
  have hT_ne : T.Nonempty := ⟨a, le_rfl, hab⟩
  have hS_ne : S.Nonempty := ⟨a, goodSet_mem_a a b⟩
  have hT_bdd : BddBelow (g '' T) := (isCompact_Icc.image g.continuous).bddBelow
  have hS_bdd : BddBelow (g '' S) := hT_bdd.mono (Set.image_mono hS_sub)
  have h1 : sInf (g '' T) ≤ sInf (g '' S) :=
    le_csInf (hS_ne.image g) (fun _ hy => csInf_le hT_bdd (Set.image_mono hS_sub hy))
  have h2 : sInf (g '' S) ≤ sInf (g '' T) := by
    refine le_csInf (hT_ne.image g) ?_
    rintro _ ⟨x, hx, rfl⟩
    have hxcl : x ∈ closure S := hS_closure hx
    have hximg : g x ∈ closure (g '' S) :=
      image_closure_subset_closure_image g.continuous ⟨x, hxcl, rfl⟩
    by_contra hnot
    have hlt : g x < sInf (g '' S) := not_le.mp hnot
    have hε : 0 < sInf (g '' S) - g x := sub_pos.mpr hlt
    obtain ⟨y, hyS, hdist⟩ := Metric.mem_closure_iff.mp hximg _ hε
    have hle : sInf (g '' S) ≤ y := csInf_le hS_bdd hyS
    rw [Real.dist_eq] at hdist
    have hy_lt : y < g x + (sInf (g '' S) - g x) := by
      have := (abs_lt.mp hdist).1
      linarith
    linarith
  have hT : sInf (g '' T) = intervalMin g a b := by
    rw [intervalMin, Set.uIcc_of_le hab]
  rw [← hT]
  exact le_antisymm h2 h1

private lemma measurable_affine_sInf {S : Set I} (hS : S.Countable) {c : I → ℝ} :
    Measurable (fun p : (I → ℝ) × ℝ =>
      sInf ((fun s => p.1 s + p.2 * c s) '' S)) := by
  refine Measurable.sInf hS ?_
  intro s _
  exact ((measurable_pi_apply s).comp measurable_fst).add
    (measurable_snd.mul measurable_const)

private lemma measurableSet_bddBelow_image {U : Set I} (hU : U.Countable) :
    MeasurableSet {v : I → ℝ | BddBelow ((fun s => v s) '' U)} := by
  have hset : {v : I → ℝ | BddBelow ((fun s => v s) '' U)} =
      ⋃ k : ℚ, ⋂ s : U, {v : I → ℝ | (k : ℝ) ≤ v (s : I)} := by
    ext v
    constructor
    · rintro ⟨lb, hlb⟩
      obtain ⟨k, hk⟩ := exists_rat_lt lb
      refine Set.mem_iUnion.mpr ⟨k, ?_⟩
      rw [Set.mem_iInter]
      intro s
      exact hk.le.trans (hlb ⟨(s : I), s.2, rfl⟩)
    · intro hv
      rcases Set.mem_iUnion.mp hv with ⟨k, hk⟩
      refine ⟨(k : ℝ), ?_⟩
      rintro _ ⟨s, hs, rfl⟩
      exact Set.mem_iInter.mp hk ⟨s, hs⟩
  rw [hset]
  have : Countable U := hU
  exact MeasurableSet.iUnion fun k =>
    MeasurableSet.iInter fun s : U =>
      measurableSet_le measurable_const (measurable_pi_apply (s : I))

private lemma memLp_two_eval {ν : Measure C(I, ℝ)} (hg : IsGaussianProcess
    (fun (t : I) (z : C(I, ℝ)) => z t) ν) (t : I) :
    MemLp (fun z : C(I, ℝ) => z t) 2 ν :=
  (hg.hasGaussianLaw_eval t).memLp_two

private lemma cov_eval_eval {e : C(I, ℝ)} {ν : Measure C(I, ℝ)}
    (hg : IsGaussianProcess (fun (t : I) (z : C(I, ℝ)) => z t) ν)
    (hm : ∀ t, ∫ z, z t ∂ν = 0)
    (hc : ∀ s t, ∫ z, z s * z t ∂ν = intervalMin e s t) (s t : I) :
    cov[fun z : C(I, ℝ) => z s, fun z : C(I, ℝ) => z t; ν] = intervalMin e s t := by
  have : IsProbabilityMeasure ν := hg.isProbabilityMeasure
  have hs := memLp_two_eval hg s
  have ht := memLp_two_eval hg t
  rw [covariance_eq_sub hs ht]
  change (∫ z, z s * z t ∂ν) - (∫ z, z s ∂ν) * (∫ z, z t ∂ν) = intervalMin e s t
  rw [hc s t, hm s, hm t, mul_zero, sub_zero]

private lemma cov_minV_G {e : C(I, ℝ)} {ν : Measure C(I, ℝ)}
    (hg : IsGaussianProcess (fun (t : I) (z : C(I, ℝ)) => z t) ν)
    (hm : ∀ t, ∫ z, z t ∂ν = 0)
    (hc : ∀ s t, ∫ z, z s * z t ∂ν = intervalMin e s t)
    (a s : I) (hea : e a ≠ 0) :
    cov[fun z : C(I, ℝ) => z s - minCoef e a s * z a,
      fun z : C(I, ℝ) => z a; ν] = 0 := by
  have : IsProbabilityMeasure ν := hg.isProbabilityMeasure
  set c : ℝ := minCoef e a s with hc_def
  have hc_eq : c = intervalMin e a s / e a := rfl
  have hs := memLp_two_eval hg s
  have ha := memLp_two_eval hg a
  have hX : MemLp (fun z : C(I, ℝ) => z s - c * z a) 2 ν := hs.sub (ha.const_mul c)
  have hY : MemLp (fun z : C(I, ℝ) => z a) 2 ν := ha
  rw [covariance_eq_sub hX hY]
  have hint1 : Integrable (fun z : C(I, ℝ) => z s * z a) ν := hs.integrable_mul ha
  have hint2 : Integrable (fun z : C(I, ℝ) => c * (z a * z a)) ν :=
    (ha.integrable_mul ha).const_mul c
  have hprod : (∫ z, (z s - c * z a) * z a ∂ν) =
      intervalMin e s a - c * e a := by
    have hfun : (fun z : C(I, ℝ) => (z s - c * z a) * z a) =
        fun z => z s * z a - c * (z a * z a) := by ext z; ring
    rw [hfun, integral_sub hint1 hint2, integral_const_mul]
    rw [hc s a, hc a a, intervalMin_self]
  have hXmean : (∫ z, (z s - c * z a) ∂ν) = 0 := by
    rw [integral_sub (hs.integrable (by norm_num))
      ((ha.integrable (by norm_num)).const_mul c), integral_const_mul,
      hm s, hm a, mul_zero, sub_zero]
  have hYmean : (∫ z, z a ∂ν) = 0 := hm a
  change (∫ z, (z s - c * z a) * z a ∂ν) -
    (∫ z, (z s - c * z a) ∂ν) * (∫ z, z a ∂ν) = 0
  rw [hprod, hXmean, hYmean, mul_zero, sub_zero]
  rw [hc_eq]
  have hc_mul : (intervalMin e a s / e a) * e a = intervalMin e a s := by
    field_simp [hea]
  rw [hc_mul, intervalMin_comm e s a, sub_self]

private lemma continuous_minResidual_eval (e : C(I, ℝ)) (a s : I) :
    Continuous (fun z : C(I, ℝ) => z s - minCoef e a s * z a) := by
  have hs : Continuous (fun z : C(I, ℝ) => z s) := continuous_eval_const s
  have ha : Continuous (fun z : C(I, ℝ) => z a) := continuous_eval_const a
  exact hs.sub (continuous_const.mul ha)

private lemma isGaussianProcess_elim_min {e : C(I, ℝ)} {ν : Measure C(I, ℝ)}
    (hg : IsGaussianProcess (fun (t : I) (z : C(I, ℝ)) => z t) ν) (a : I) :
    IsGaussianProcess (Sum.elim
      (fun (s : I) (z : C(I, ℝ)) => z s - minCoef e a s * z a)
      (fun (_ : Unit) (z : C(I, ℝ)) => z a)) ν := by
  refine hg.of_isGaussianProcess ?_
  intro t
  cases t with
  | inl s =>
    let F : Finset I := {s, a}
    let L : (F → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : F => ℝ) ⟨s, by simp [F]⟩ -
        (minCoef e a s) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : F => ℝ) ⟨a, by simp [F]⟩
    refine ⟨F, L, ?_⟩
    intro z
    simp [L, F]
  | inr _ =>
    let F : Finset I := {a}
    let L : (F → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : F => ℝ) ⟨a, by simp [F]⟩
    refine ⟨F, L, ?_⟩
    intro z
    simp [L, F]

private lemma indepFun_minResidual_G {e : C(I, ℝ)} {ν : Measure C(I, ℝ)}
    (hg : IsGaussianProcess (fun (t : I) (z : C(I, ℝ)) => z t) ν)
    (hm : ∀ t, ∫ z, z t ∂ν = 0)
    (hc : ∀ s t, ∫ z, z s * z t ∂ν = intervalMin e s t)
    (a : I) (hea : e a ≠ 0) :
    IndepFun (fun z : C(I, ℝ) => fun s : I => z s - minCoef e a s * z a)
      (fun z : C(I, ℝ) => z a) ν := by
  have hjoint := isGaussianProcess_elim_min (e := e) hg a
  have hX : ∀ s, AEMeasurable (fun z : C(I, ℝ) => z s - minCoef e a s * z a) ν :=
    fun s => (continuous_minResidual_eval e a s).aemeasurable
  have hY : ∀ _ : Unit, AEMeasurable (fun z : C(I, ℝ) => z a) ν :=
    fun _ => (continuous_eval_const a).aemeasurable
  have hcov : ∀ (s : I) (_ : Unit),
      cov[fun z : C(I, ℝ) => z s - minCoef e a s * z a,
        fun z : C(I, ℝ) => z a; ν] = 0 := fun s _ => cov_minV_G hg hm hc a s hea
  have hproc := hjoint.indepFun_of_covariance_eq_zero hX hY hcov
  exact hproc.comp measurable_id (measurable_pi_apply ())

private lemma sInf_affine_lt {c : I → ℝ} {S : Set I} {v : I → ℝ}
    (hS_ne : S.Nonempty) (hδ : ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ S, δ ≤ c s)
    (hc_le : ∀ s ∈ S, c s ≤ 1)
    (hv : BddBelow ((fun s => v s) '' S))
    {g g' : ℝ} (hgg' : g < g') :
    sInf ((fun s => v s + g * c s) '' S) <
      sInf ((fun s => v s + g' * c s) '' S) := by
  obtain ⟨δ, hδpos, hδle⟩ := hδ
  obtain ⟨lv, hlv⟩ := hv
  set A := (fun s => v s + g * c s) '' S
  set A' := (fun s => v s + g' * c s) '' S
  have hA_bdd : BddBelow A := by
    refine ⟨lv - |g|, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    have hvs : lv ≤ v s := hlv ⟨s, hs, rfl⟩
    have hcs0 : 0 ≤ c s := le_of_lt (lt_of_lt_of_le hδpos (hδle s hs))
    have hcs1 : c s ≤ 1 := hc_le s hs
    have hle : -|g| ≤ g * c s := by
      have h1 : |g * c s| ≤ |g| := by
        rw [abs_mul, abs_of_nonneg hcs0]
        exact mul_le_of_le_one_right (abs_nonneg g) hcs1
      linarith [(abs_le.mp h1).1]
    linarith
  have hA'_ne : A'.Nonempty := hS_ne.image (fun s => v s + g' * c s)
  have hbound : sInf A + (g' - g) * δ ≤ sInf A' := by
    refine le_csInf hA'_ne ?_
    rintro _ ⟨s, hs, rfl⟩
    have h1 : sInf A ≤ v s + g * c s := csInf_le hA_bdd ⟨s, hs, rfl⟩
    have h2 : (g' - g) * δ ≤ (g' - g) * c s :=
      mul_le_mul_of_nonneg_left (hδle s hs) (by linarith)
    have hcalc : v s + g * c s = v s + g' * c s - (g' - g) * c s := by ring
    linarith
  have hpos : 0 < (g' - g) * δ := mul_pos (by linarith) hδpos
  linarith

private lemma subsingleton_section {c : I → ℝ} {S : Set I} {y : ℝ}
    (hS_ne : S.Nonempty) (hδ : ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ S, δ ≤ c s)
    (hc_le : ∀ s ∈ S, c s ≤ 1)
    {v : I → ℝ} (hv : BddBelow ((fun s => v s) '' S)) :
    (Prod.mk v ⁻¹' {p : (I → ℝ) × ℝ |
      BddBelow ((fun s => p.1 s) '' S) ∧
      sInf ((fun s => p.1 s + p.2 * c s) '' S) = y}).Subsingleton := by
  rintro g ⟨_, hg⟩ g' ⟨_, hg'⟩
  rcases lt_trichotomy g g' with hlt | heq | hgt
  · have h := sInf_affine_lt hS_ne hδ hc_le hv hlt
    linarith
  · exact heq
  · have h := sInf_affine_lt hS_ne hδ hc_le hv hgt
    linarith

private lemma map_eval_eq_gaussianReal {e : C(I, ℝ)} {ν : Measure C(I, ℝ)}
    (hg : IsGaussianProcess (fun (t : I) (z : C(I, ℝ)) => z t) ν)
    (hm : ∀ t, ∫ z, z t ∂ν = 0)
    (hc : ∀ s t, ∫ z, z s * z t ∂ν = intervalMin e s t) (a : I) :
    ν.map (fun z : C(I, ℝ) => z a) = gaussianReal 0 (e a).toNNReal := by
  have : IsProbabilityMeasure ν := hg.isProbabilityMeasure
  have hlaw : HasGaussianLaw (fun z : C(I, ℝ) => z a) ν := hg.hasGaussianLaw_eval a
  have hmean : ∫ z, z a ∂ν = 0 := hm a
  have hvar : Var[fun z : C(I, ℝ) => z a; ν] = e a := by
    have hae : AEMeasurable (fun z : C(I, ℝ) => z a) ν :=
      (continuous_eval_const a).aemeasurable
    rw [← covariance_self hae]
    rw [cov_eval_eval hg hm hc a a]
    exact intervalMin_self e a
  rw [hlaw.map_eq_gaussianReal, hmean, hvar]

private lemma isLeast_image_Icc_iff {g : C(I, ℝ)} {a b : I} (hab : a ≤ b) (y : ℝ) :
    IsLeast (g '' Icc a b) y ↔ intervalMin g a b = y := by
  constructor
  · rintro ⟨hy, hlow⟩
    rw [intervalMin, Set.uIcc_of_le hab]
    exact le_antisymm (csInf_le ((isCompact_Icc.image g.continuous).bddBelow) hy)
      (le_csInf ⟨y, hy⟩ (fun w hw => hlow hw))
  · intro h
    obtain ⟨r, hr, hmin⟩ := exists_intervalMin g a b
    rw [Set.uIcc_of_le hab] at hr
    refine ⟨?_, ?_⟩
    · refine ⟨r, hr, ?_⟩
      calc g r = intervalMin g a b := hmin.symm
        _ = y := h
    · rintro w ⟨s, hs, rfl⟩
      rw [← h]
      exact intervalMin_le g a b (Set.mem_uIcc_of_le hs.1 hs.2)

/-- **The least label over an interval has no atom.** The centred Gaussian process has the
covariance `min_{[s,t]} e`, where `e` is positive on `[a, b]`: the minimum of its paths over
`[a, b]` is almost surely not equal to a given number. -/
theorem ae_not_isLeast_image_Icc {e : C(I, ℝ)} {ν : Measure C(I, ℝ)}
    (hg : IsGaussianProcess (fun (t : I) (z : C(I, ℝ)) => z t) ν)
    (hm : ∀ t, ∫ z, z t ∂ν = 0)
    (hc : ∀ s t, ∫ z, z s * z t ∂ν = intervalMin e s t)
    {a b : I} (hab : a ≤ b) (hpos : ∀ t ∈ Icc a b, 0 < e t) (y : ℝ) :
    ∀ᵐ z : C(I, ℝ) ∂ν, ¬ IsLeast (z '' Icc a b) y := by
  have : IsProbabilityMeasure ν := hg.isProbabilityMeasure
  have hea_pos : 0 < e a := hpos a ⟨le_rfl, hab⟩
  have hea_ne : e a ≠ 0 := ne_of_gt hea_pos
  let S : Set I := goodSet a b
  have hS_count : S.Countable := goodSet_countable a b
  have hS_ne : S.Nonempty := ⟨a, goodSet_mem_a a b⟩
  have hS_sub : S ⊆ Icc a b := goodSet_subset hab
  have hS_le_one : ∀ s ∈ S, minCoef e a s ≤ 1 := fun s _ => minCoef_le_one hea_pos
  obtain ⟨δ, hδpos, hδle⟩ := exists_minCoef_pos_lower hab hpos
  have hS_δ : ∀ s ∈ S, δ ≤ minCoef e a s := fun s hs => hδle s (hS_sub hs)
  let c : I → ℝ := fun s => minCoef e a s
  have hc_cont : Continuous c := (minCoef e a).continuous
  let Vproc : C(I, ℝ) → (I → ℝ) := fun z => fun s => z s - c s * z a
  let Gproc : C(I, ℝ) → ℝ := fun z => z a
  have hInd : IndepFun Vproc Gproc ν :=
    indepFun_minResidual_G hg hm hc a hea_ne
  have hV_meas : Measurable Vproc := by
    refine measurable_pi_iff.mpr fun s => ?_
    exact (continuous_minResidual_eval e a s).measurable
  have hG_meas : Measurable Gproc := (continuous_eval_const a).measurable
  let A : Set ((I → ℝ) × ℝ) :=
    {p | BddBelow ((fun s => p.1 s) '' S) ∧
      sInf ((fun s => p.1 s + p.2 * c s) '' S) = y}
  have hA_meas : MeasurableSet A := by
    have hb1 : MeasurableSet
        {p : (I → ℝ) × ℝ | BddBelow ((fun s => p.1 s) '' S)} :=
      (measurableSet_bddBelow_image hS_count).preimage measurable_fst
    have hf1 := measurable_affine_sInf (S := S) hS_count (c := c)
    have heq : MeasurableSet {p : (I → ℝ) × ℝ |
        sInf ((fun s => p.1 s + p.2 * c s) '' S) = y} :=
      measurableSet_eq_fun hf1 measurable_const
    exact hb1.inter heq
  have hGdist : ν.map Gproc = gaussianReal 0 (e a).toNNReal :=
    map_eval_eq_gaussianReal hg hm hc a
  have hNull : NullSingletonClass (ν.map Gproc) := by
    rw [hGdist]
    refine nullSingletonClass_gaussianReal ?_
    simp only [ne_eq, Real.toNNReal_eq_zero, not_le]
    exact hea_pos
  have hprod_zero : (ν.map Vproc).prod (ν.map Gproc) A = 0 := by
    rw [Measure.prod_apply hA_meas]
    have hsec : ∀ v : I → ℝ, (ν.map Gproc) (Prod.mk v ⁻¹' A) = 0 := by
      intro v
      by_cases hv : BddBelow ((fun s => v s) '' S)
      · have hsub : (Prod.mk v ⁻¹' A).Subsingleton :=
          subsingleton_section hS_ne ⟨δ, hδpos, hS_δ⟩ hS_le_one hv
        exact hsub.measure_zero _
      · have hempty : Prod.mk v ⁻¹' A = ∅ := by
          ext g
          simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
          rintro ⟨hb, _⟩
          exact hv hb
        rw [hempty, measure_empty]
    simp_rw [hsec]
    simp
  have hpre_zero : ν ((fun z : C(I, ℝ) => (Vproc z, Gproc z)) ⁻¹' A) = 0 := by
    have hpre_eq : ν ((fun z : C(I, ℝ) => (Vproc z, Gproc z)) ⁻¹' A) =
        (ν.map Vproc).prod (ν.map Gproc) A := by
      rw [← Measure.map_apply (hV_meas.prodMk hG_meas) hA_meas,
        hInd.map_prod_eq_prod_map_map hV_meas.aemeasurable hG_meas.aemeasurable]
    rw [hpre_eq, hprod_zero]
  have hmin_zero : ν {z : C(I, ℝ) | intervalMin z a b = y} = 0 := by
    refine measure_mono_null ?_ hpre_zero
    intro z hz
    simp only [Set.mem_ofPred_eq] at hz
    have hVcont : Continuous (Vproc z) := by
      have hza : Continuous (fun s : I => c s * z a) := hc_cont.mul continuous_const
      exact z.continuous.sub hza
    have hvb : BddBelow ((fun s => Vproc z s) '' S) :=
      (isCompact_univ.image hVcont).bddBelow.mono
        (Set.image_mono (Set.subset_univ S))
    have hfun : (fun s : I => Vproc z s + Gproc z * c s) = fun s => z s := by
      ext s; simp [Vproc, Gproc]; ring
    have hF : sInf ((fun s => Vproc z s + Gproc z * c s) '' S) = y := by
      rw [hfun, sInf_image_goodSet hab, hz]
    exact ⟨hvb, hF⟩
  rw [ae_iff]
  have hset : {z : C(I, ℝ) | ¬ ¬ IsLeast (z '' Icc a b) y} =
      {z : C(I, ℝ) | intervalMin z a b = y} := by
    ext z
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, not_not]
    exact isLeast_image_Icc_iff hab y
  rw [hset]
  exact hmin_zero

private lemma ae_eval_zero {e : C(I, ℝ)} {ν : Measure C(I, ℝ)}
    (hg : IsGaussianProcess (fun (t : I) (z : C(I, ℝ)) => z t) ν)
    (hc : ∀ s t, ∫ z, z s * z t ∂ν = intervalMin e s t) (h0 : e 0 = 0) :
    ∀ᵐ z : C(I, ℝ) ∂ν, z 0 = 0 := by
  have : IsProbabilityMeasure ν := hg.isProbabilityMeasure
  have hmem := memLp_two_eval hg (0 : I)
  have hsq_int : Integrable (fun z : C(I, ℝ) => (z 0) ^ 2) ν := by
    convert hmem.integrable_mul hmem using 1
    ext z
    simp [pow_two]
  have hsq_zero : (∫ z : C(I, ℝ), (z 0) ^ 2 ∂ν) = 0 := by
    have h := hc 0 0
    rw [intervalMin_self, h0] at h
    simpa [pow_two] using h
  have hae_sq : (fun z : C(I, ℝ) => (z 0) ^ 2) =ᵐ[ν] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun z : C(I, ℝ) => sq_nonneg (z 0)) hsq_int).mp hsq_zero
  filter_upwards [hae_sq] with z hz
  have hz2 : (z 0) ^ 2 = 0 := by simpa using hz
  exact sq_eq_zero_iff.mp hz2

/-- **A level is crossed once it is reached.** If `e 0 = 0`, `e` is positive on `(0, 1)` and
`y < 0`, then almost surely a path which is at most `y` at a time `t` goes strictly below `y`
before every later time `t'`. -/
theorem ae_forall_exists_lt_of_eq {e : C(I, ℝ)} {ν : Measure C(I, ℝ)}
    (hg : IsGaussianProcess (fun (t : I) (z : C(I, ℝ)) => z t) ν)
    (hm : ∀ t, ∫ z, z t ∂ν = 0)
    (hc : ∀ s t, ∫ z, z s * z t ∂ν = intervalMin e s t)
    (h0 : e 0 = 0) (hpos : ∀ t ∈ Ioo (0 : I) 1, 0 < e t) {y : ℝ} (hy : y < 0) :
    ∀ᵐ z : C(I, ℝ) ∂ν, ∀ t t' : I, z t ≤ y → t < t' → ∃ s < t', z s < y := by
  let D : Set I := Set.range qTime ∩ Set.Ioo (0 : I) 1
  have hD_count : D.Countable :=
    Set.Countable.mono Set.inter_subset_left (Set.countable_range qTime)
  have : Countable D := hD_count
  have hall : ∀ᵐ z : C(I, ℝ) ∂ν, ∀ a b : D, (a : I) ≤ b →
      ¬ IsLeast (z '' Icc (a : I) (b : I)) y := by
    rw [ae_all_iff]
    intro a
    rw [ae_all_iff]
    intro b
    by_cases hab : (a : I) ≤ b
    · have hpos_ab : ∀ t ∈ Icc (a : I) b, 0 < e t := by
        intro t ht
        exact hpos t ⟨lt_of_lt_of_le a.2.2.1 ht.1, lt_of_le_of_lt ht.2 b.2.2.2⟩
      have h := ae_not_isLeast_image_Icc hg hm hc hab hpos_ab y
      filter_upwards [h] with z hz _
      exact hz
    · exact Filter.Eventually.of_forall fun z h => (hab h).elim
  filter_upwards [ae_eval_zero hg hc h0, hall] with z hz0 hD
  intro t t' hzt hlt
  by_contra hno
  have hge : ∀ s : I, s < t' → y ≤ z s := by
    intro s hs
    exact le_of_not_gt fun hlt' => hno ⟨s, hs, hlt'⟩
  have hzt_eq : z t = y := le_antisymm hzt (hge t hlt)
  have ht_ne : t ≠ 0 := by
    rintro rfl
    rw [hz0] at hzt_eq
    linarith
  have ht_pos : (0 : I) < t := lt_of_le_of_ne t.2.1 (Ne.symm ht_ne)
  have ht_lt_one : t < 1 := lt_of_lt_of_le hlt t'.2.2
  have hne : (Ioo (0 : I) t).Nonempty := Set.nonempty_Ioo.mpr ht_pos
  obtain ⟨a, ha_oo, ha_range⟩ :=
    denseRange_qTime.inter_open_nonempty (Set.Ioo (0 : I) t) isOpen_Ioo hne
  have hne' : (Ioo t t').Nonempty := Set.nonempty_Ioo.mpr hlt
  obtain ⟨b, hb_oo, hb_range⟩ :=
    denseRange_qTime.inter_open_nonempty (Set.Ioo t t') isOpen_Ioo hne'
  have haD : a ∈ D := ⟨ha_range, ⟨ha_oo.1, lt_trans ha_oo.2 ht_lt_one⟩⟩
  have hbD : b ∈ D := ⟨hb_range, ⟨lt_trans ht_pos hb_oo.1, lt_of_lt_of_le hb_oo.2 t'.2.2⟩⟩
  have hab : a ≤ b := le_of_lt (lt_trans ha_oo.2 hb_oo.1)
  have hnot := hD ⟨a, haD⟩ ⟨b, hbD⟩ hab
  apply hnot
  have ht_mem : t ∈ Icc a b := ⟨ha_oo.2.le, hb_oo.1.le⟩
  refine ⟨⟨t, ht_mem, hzt_eq⟩, ?_⟩
  rintro w ⟨s, hs, rfl⟩
  exact hge s (lt_of_le_of_lt hs.2 hb_oo.2)

end BrownianMap

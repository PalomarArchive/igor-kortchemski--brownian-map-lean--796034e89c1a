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
# The least label is attained at one point of the tree

For a continuous coding function `e` on the unit interval and a process `z` with continuous paths,
centred and Gaussian with covariance `min_{[s,t]} e`, almost surely all times at which the least
label is attained code the same point of the tree coded by `e`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval
open BGW.ContinuumTrees.Coding

namespace BrownianMap

private noncomputable def qTime (q : ℚ) : I :=
  ⟨max 0 (min 1 (q : ℝ)), le_max_left _ _,
    max_le zero_le_one (min_le_left _ _)⟩

private lemma qTime_val (q : ℚ) : (qTime q : ℝ) = max 0 (min 1 (q : ℝ)) := rfl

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

private lemma qTime_mem_min_max {a b : I} (ha : a ∈ Set.range qTime) (hb : b ∈ Set.range qTime) :
    min a b ∈ Set.range qTime ∧ max a b ∈ Set.range qTime := by
  constructor
  · rcases le_total a b with h | h
    · simpa [min_eq_left h] using ha
    · simpa [min_eq_right h] using hb
  · rcases le_total a b with h | h
    · simpa [max_eq_right h] using hb
    · simpa [max_eq_left h] using ha

private lemma mem_uIcc_of_min_max {a b x : I} (h1 : min a b ≤ x) (h2 : x ≤ max a b) :
    x ∈ Set.uIcc a b := by
  rcases le_total a b with h | h
  · rw [min_eq_left h] at h1
    rw [max_eq_right h] at h2
    exact Set.mem_uIcc_of_le h1 h2
  · rw [min_eq_right h] at h1
    rw [max_eq_left h] at h2
    exact Set.mem_uIcc_of_ge h1 h2

private lemma exists_qTime_mem_uIcc_near {a b : I} (ha : a ∈ Set.range qTime)
    (hb : b ∈ Set.range qTime) {t : I} (ht : t ∈ Set.uIcc a b) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℚ, qTime q ∈ Set.uIcc a b ∧ dist t (qTime q) < ε := by
  have hminmax := qTime_mem_min_max ha hb
  have ht' : min a b ≤ t ∧ t ≤ max a b := by
    rcases Set.mem_uIcc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨min_le_left a b |>.trans h1, h2.trans (le_max_right a b)⟩
    · exact ⟨min_le_right a b |>.trans h1, h2.trans (le_max_left a b)⟩
  have hminmem : min a b ∈ Set.uIcc a b :=
    mem_uIcc_of_min_max le_rfl (min_le_max)
  have hmaxmem : max a b ∈ Set.uIcc a b :=
    mem_uIcc_of_min_max min_le_max le_rfl
  by_cases htl : t = min a b
  · refine ⟨Classical.choose hminmax.1, ?_, ?_⟩
    · rw [Classical.choose_spec hminmax.1]
      exact hminmem
    · rw [Classical.choose_spec hminmax.1, htl, dist_self]
      exact hε
  · by_cases htu : t = max a b
    · refine ⟨Classical.choose hminmax.2, ?_, ?_⟩
      · rw [Classical.choose_spec hminmax.2]
        exact hmaxmem
      · rw [Classical.choose_spec hminmax.2, htu, dist_self]
        exact hε
    · have hlt : min a b < t := lt_of_le_of_ne ht'.1 (Ne.symm htl)
      have htu' : t < max a b := lt_of_le_of_ne ht'.2 htu
      have hδpos1 : 0 < (t : ℝ) - (min a b : ℝ) := by
        exact sub_pos.mpr (by exact_mod_cast hlt)
      have hδpos2 : 0 < (max a b : ℝ) - (t : ℝ) := by
        exact sub_pos.mpr (by exact_mod_cast htu')
      let δ : ℝ := min (min ε (((t : ℝ) - (min a b : ℝ)) / 2))
        (((max a b : ℝ) - (t : ℝ)) / 2)
      have hδ : 0 < δ := lt_min (lt_min hε (by linarith)) (by linarith)
      obtain ⟨q, hq⟩ := Metric.denseRange_iff.mp denseRange_qTime t δ hδ
      have hdist : |(t : ℝ) - (qTime q : ℝ)| < δ := by
        have hsub : dist t (qTime q) = |(t : ℝ) - (qTime q : ℝ)| := by
          rw [Subtype.dist_eq, Real.dist_eq]
        rwa [hsub] at hq
      have hδleε : δ ≤ ε := by
        exact (min_le_left _ _).trans (min_le_left _ _)
      have hδlel : δ ≤ ((t : ℝ) - (min a b : ℝ)) / 2 := by
        exact (min_le_left _ _).trans (min_le_right _ _)
      have hδleu : δ ≤ ((max a b : ℝ) - (t : ℝ)) / 2 := min_le_right _ _
      have hleft : (min a b : ℝ) < (qTime q : ℝ) := by
        have h1 := (abs_lt.mp hdist).2
        have h2 : δ < (t : ℝ) - (min a b : ℝ) := by linarith
        linarith
      have hright : (qTime q : ℝ) < (max a b : ℝ) := by
        have h1 := (abs_lt.mp hdist).1
        have h2 : δ < (max a b : ℝ) - (t : ℝ) := by linarith
        linarith
      refine ⟨q, ?_, ?_⟩
      · exact mem_uIcc_of_min_max (le_of_lt hleft) (le_of_lt hright)
      · exact lt_of_lt_of_le hq hδleε

private lemma sInf_image_ratIn_uIcc {a b : I} (ha : a ∈ Set.range qTime)
    (hb : b ∈ Set.range qTime) (z : C(I, ℝ)) :
    sInf ((fun s => z s) '' (Set.range qTime ∩ Set.uIcc a b)) = intervalMin z a b := by
  set B : Set ℝ := (fun s => z s) '' (Set.range qTime ∩ Set.uIcc a b)
  set A : Set ℝ := z '' Set.uIcc a b
  change sInf B = sInf A
  have hA_bdd : BddBelow A := (isCompact_uIcc.image z.continuous).bddBelow
  have hB_bdd : BddBelow B := hA_bdd.mono (by
    rintro _ ⟨s, ⟨_, hs⟩, rfl⟩
    exact ⟨s, hs, rfl⟩)
  have haB : z a ∈ B := ⟨a, ⟨ha, Set.left_mem_uIcc⟩, rfl⟩
  have hB_ne : B.Nonempty := ⟨z a, haB⟩
  have hSA : B ⊆ A := by
    rintro _ ⟨s, ⟨_, hs⟩, rfl⟩
    exact ⟨s, hs, rfl⟩
  refine le_antisymm ?_ ?_
  · by_contra hnot
    have hlt : sInf A < sInf B := lt_of_not_ge hnot
    obtain ⟨r, hr, hrm⟩ := exists_intervalMin z a b
    have hcont := Metric.continuousAt_iff.mp (z.continuous.continuousAt (x := r))
    have hsA : sInf A = z r := by
      change intervalMin z a b = z r
      exact hrm
    have hε : 0 < sInf B - z r := by linarith
    obtain ⟨δ, hδ, hball⟩ := hcont (sInf B - z r) hε
    obtain ⟨q, hqmem, hqdist⟩ := exists_qTime_mem_uIcc_near ha hb hr hδ
    have hqdist' : dist (qTime q) r < δ := by simpa [dist_comm] using hqdist
    have hzclose := hball hqdist'
    rw [Real.dist_eq] at hzclose
    have hzs : z (qTime q) < sInf B := by
      have h := (abs_lt.mp hzclose).2
      linarith
    have hzB : z (qTime q) ∈ B := ⟨qTime q, ⟨⟨q, rfl⟩, hqmem⟩, rfl⟩
    exact not_lt_of_ge (csInf_le hB_bdd hzB) hzs
  · exact csInf_le_csInf hA_bdd hB_ne hSA

private lemma bddBelow_affine_of_bdd {T : Set I} {v c : I → ℝ} {g : ℝ}
    (hv : BddBelow ((fun s => v s) '' T))
    (hcl : BddBelow ((fun s => c s) '' T))
    (hcu : BddAbove ((fun s => c s) '' T)) :
    BddBelow ((fun s => v s + g * c s) '' T) := by
  rcases hv with ⟨lv, hlv⟩
  rcases hcl with ⟨lc, hlc⟩
  rcases hcu with ⟨uc, huc⟩
  refine ⟨lv + min (g * lc) (g * uc), ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  have hv' : lv ≤ v s := hlv ⟨s, hs, rfl⟩
  have hcl' : lc ≤ c s := hlc ⟨s, hs, rfl⟩
  have hcu' : c s ≤ uc := huc ⟨s, hs, rfl⟩
  have hgmin : min (g * lc) (g * uc) ≤ g * c s := by
    rcases le_total 0 g with hg | hg
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hcl' hg)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hcu' hg)
  linarith

private lemma inf_sub_inf_add_le {S1 S2 : Set I} (hS1 : S1.Nonempty) (hS2 : S2.Nonempty)
    {c v : I → ℝ} {κ1 κ2 : ℝ}
    (hc1 : ∀ s ∈ S1, κ1 ≤ c s) (hc2 : ∀ t ∈ S2, c t ≤ κ2)
    (hvb : BddBelow ((fun s => v s) '' (S1 ∪ S2)))
    (hcl : BddBelow ((fun s => c s) '' (S1 ∪ S2)))
    (hcu : BddAbove ((fun s => c s) '' (S1 ∪ S2)))
    {g g' : ℝ} (hgg' : g < g') :
    sInf ((fun s => v s + g * c s) '' S1) -
        sInf ((fun t => v t + g * c t) '' S2) +
        (g' - g) * (κ1 - κ2) ≤
      sInf ((fun s => v s + g' * c s) '' S1) -
        sInf ((fun t => v t + g' * c t) '' S2) := by
  set A1 := (fun s => v s + g * c s) '' S1
  set A2 := (fun t => v t + g * c t) '' S2
  set A1' := (fun s => v s + g' * c s) '' S1
  set A2' := (fun t => v t + g' * c t) '' S2
  have hsub1 : S1 ⊆ S1 ∪ S2 := Set.subset_union_left
  have hsub2 : S2 ⊆ S1 ∪ S2 := Set.subset_union_right
  have hA1_bdd : BddBelow A1 :=
    (bddBelow_affine_of_bdd (T := S1 ∪ S2) hvb hcl hcu).mono (Set.image_mono hsub1)
  have hA2_bdd : BddBelow A2 :=
    (bddBelow_affine_of_bdd (T := S1 ∪ S2) hvb hcl hcu).mono (Set.image_mono hsub2)
  have hA1'_bdd : BddBelow A1' :=
    (bddBelow_affine_of_bdd (T := S1 ∪ S2) hvb hcl hcu).mono (Set.image_mono hsub1)
  have hA2'_bdd : BddBelow A2' :=
    (bddBelow_affine_of_bdd (T := S1 ∪ S2) hvb hcl hcu).mono (Set.image_mono hsub2)
  have hA1_ne : A1.Nonempty := hS1.image (fun s => v s + g * c s)
  have hA2_ne : A2.Nonempty := hS2.image (fun t => v t + g * c t)
  have hA1'_ne : A1'.Nonempty := hS1.image (fun s => v s + g' * c s)
  have hA2'_ne : A2'.Nonempty := hS2.image (fun t => v t + g' * c t)
  have hfirst : ∀ s ∈ S1, sInf A1 + (g' - g) * κ1 ≤ v s + g' * c s := by
    intro s hs
    have h1 : sInf A1 ≤ v s + g * c s := csInf_le hA1_bdd ⟨s, hs, rfl⟩
    have h2 : (g' - g) * κ1 ≤ (g' - g) * c s :=
      mul_le_mul_of_nonneg_left (hc1 s hs) (by linarith)
    have hcalc : v s + g' * c s = v s + g * c s + (g' - g) * c s := by ring
    linarith
  have hup1 : sInf A1 + (g' - g) * κ1 ≤ sInf A1' := by
    refine le_csInf hA1'_ne ?_
    rintro _ ⟨s, hs, rfl⟩
    exact hfirst s hs
  have hdown2 : sInf A2' ≤ sInf A2 + (g' - g) * κ2 := by
    refine le_of_forall_sub_le ?_
    intro ε hε
    have hlt : sInf A2 < sInf A2 + ε := by linarith
    obtain ⟨y, hy, hyv⟩ := exists_lt_of_csInf_lt hA2_ne hlt
    rcases hy with ⟨t, ht, rfl⟩
    have hct : (g' - g) * c t ≤ (g' - g) * κ2 :=
      mul_le_mul_of_nonneg_left (hc2 t ht) (by linarith)
    have hcalc : v t + g' * c t = v t + g * c t + (g' - g) * c t := by ring
    have hle : sInf A2' ≤ v t + g' * c t := csInf_le hA2'_bdd ⟨t, ht, rfl⟩
    linarith
  linarith

private lemma affineInf_sub_eq_zero_unique {S1 S2 : Set I} (hS1 : S1.Nonempty)
    (hS2 : S2.Nonempty) {c v : I → ℝ} {κ1 κ2 : ℝ} (hκ : κ2 < κ1)
    (hc1 : ∀ s ∈ S1, κ1 ≤ c s) (hc2 : ∀ t ∈ S2, c t ≤ κ2)
    (hvb : BddBelow ((fun s => v s) '' (S1 ∪ S2)))
    (hcl : BddBelow ((fun s => c s) '' (S1 ∪ S2)))
    (hcu : BddAbove ((fun s => c s) '' (S1 ∪ S2)))
    {g g' : ℝ}
    (hg : sInf ((fun s => v s + g * c s) '' S1) -
        sInf ((fun t => v t + g * c t) '' S2) = 0)
    (hg' : sInf ((fun s => v s + g' * c s) '' S1) -
        sInf ((fun t => v t + g' * c t) '' S2) = 0) :
    g = g' := by
  rcases lt_trichotomy g g' with hlt | heq | hgt
  · have hle := inf_sub_inf_add_le hS1 hS2 hc1 hc2 hvb hcl hcu hlt
    have hpos : 0 < (g' - g) * (κ1 - κ2) :=
      mul_pos (sub_pos.mpr hlt) (sub_pos.mpr hκ)
    linarith
  · exact heq
  · have hle := inf_sub_inf_add_le hS1 hS2 hc1 hc2 hvb hcl hcu hgt
    have hpos : 0 < (g - g') * (κ1 - κ2) :=
      mul_pos (sub_pos.mpr hgt) (sub_pos.mpr hκ)
    linarith

private noncomputable def regressG (r u : I) (z : C(I, ℝ)) : ℝ := z r - z u

private noncomputable def regressC (e : C(I, ℝ)) (r u : I) (s : I) : ℝ :=
  (intervalMin e s r - intervalMin e s u) / codingDist e r u

private noncomputable def regressV (e : C(I, ℝ)) (r u : I) (s : I) (z : C(I, ℝ)) : ℝ :=
  z s - regressC e r u s * regressG r u z

private lemma continuous_regressC (e : C(I, ℝ)) (r u : I) :
    Continuous (regressC e r u) := by
  have hm : Continuous (fun s : I => intervalMin e s r - intervalMin e s u) :=
    ((continuous_intervalMin e).comp (continuous_id.prodMk continuous_const)).sub
      ((continuous_intervalMin e).comp (continuous_id.prodMk continuous_const))
  exact hm.div_const (codingDist e r u)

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

private lemma cov_regressG_self {e : C(I, ℝ)} {ν : Measure C(I, ℝ)}
    (hg : IsGaussianProcess (fun (t : I) (z : C(I, ℝ)) => z t) ν)
    (hm : ∀ t, ∫ z, z t ∂ν = 0)
    (hc : ∀ s t, ∫ z, z s * z t ∂ν = intervalMin e s t) (r u : I) :
    cov[regressG r u, regressG r u; ν] = codingDist e r u := by
  have : IsProbabilityMeasure ν := hg.isProbabilityMeasure
  have hr := memLp_two_eval hg r
  have hu := memLp_two_eval hg u
  rw [show regressG r u = fun z : C(I, ℝ) => z r - z u from rfl]
  rw [covariance_fun_sub_fun_sub hr hu hr hu]
  rw [cov_eval_eval hg hm hc r r, cov_eval_eval hg hm hc r u,
    cov_eval_eval hg hm hc u r, cov_eval_eval hg hm hc u u]
  rw [intervalMin_self, intervalMin_self, intervalMin_comm e u r]
  simp [codingDist]
  ring

private lemma cov_regressV_G {e : C(I, ℝ)} {ν : Measure C(I, ℝ)}
    (hg : IsGaussianProcess (fun (t : I) (z : C(I, ℝ)) => z t) ν)
    (hm : ∀ t, ∫ z, z t ∂ν = 0)
    (hc : ∀ s t, ∫ z, z s * z t ∂ν = intervalMin e s t)
    {r u : I} (hd : codingDist e r u ≠ 0) (s : I) :
    cov[regressV e r u s, regressG r u; ν] = 0 := by
  have : IsProbabilityMeasure ν := hg.isProbabilityMeasure
  have hs := memLp_two_eval hg s
  have hr := memLp_two_eval hg r
  have hu := memLp_two_eval hg u
  have hG : MemLp (regressG r u) 2 ν := hr.sub hu
  have hcG : MemLp (fun z : C(I, ℝ) => regressC e r u s * regressG r u z) 2 ν :=
    hG.const_mul (regressC e r u s)
  rw [show regressV e r u s = fun z : C(I, ℝ) =>
      z s - regressC e r u s * regressG r u z from rfl]
  rw [covariance_fun_sub_left hs hcG hG, covariance_const_mul_left]
  have h1 : cov[fun z : C(I, ℝ) => z s, regressG r u; ν] =
      intervalMin e s r - intervalMin e s u := by
    rw [show regressG r u = fun z : C(I, ℝ) => z r - z u from rfl]
    rw [covariance_fun_sub_right hs hr hu]
    rw [cov_eval_eval hg hm hc s r, cov_eval_eval hg hm hc s u]
  have h2 : cov[regressG r u, regressG r u; ν] = codingDist e r u :=
    cov_regressG_self hg hm hc r u
  rw [h1, h2]
  dsimp [regressC]
  field_simp [hd]
  ring

private lemma isGaussianProcess_elim_regress {e : C(I, ℝ)} {ν : Measure C(I, ℝ)}
    (hg : IsGaussianProcess (fun (t : I) (z : C(I, ℝ)) => z t) ν) (r u : I) :
    IsGaussianProcess (Sum.elim (fun (s : I) (z : C(I, ℝ)) => regressV e r u s z)
      (fun (_ : Unit) (z : C(I, ℝ)) => regressG r u z)) ν := by
  refine hg.of_isGaussianProcess ?_
  intro t
  cases t with
  | inl s =>
    let F : Finset I := {s, r, u}
    let L : (F → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : F => ℝ) ⟨s, by simp [F]⟩ +
        (-regressC e r u s) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : F => ℝ) ⟨r, by simp [F]⟩ +
        (regressC e r u s) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : F => ℝ) ⟨u, by simp [F]⟩
    refine ⟨F, L, ?_⟩
    intro z
    simp [L, regressV, regressG]
    ring
  | inr _ =>
    let F : Finset I := {r, u}
    let L : (F → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : F => ℝ) ⟨r, by simp [F]⟩ -
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : F => ℝ) ⟨u, by simp [F]⟩
    refine ⟨F, L, ?_⟩
    intro z
    simp [L, regressG]

private lemma indepFun_regressV_G {e : C(I, ℝ)} {ν : Measure C(I, ℝ)}
    (hg : IsGaussianProcess (fun (t : I) (z : C(I, ℝ)) => z t) ν)
    (hm : ∀ t, ∫ z, z t ∂ν = 0)
    (hc : ∀ s t, ∫ z, z s * z t ∂ν = intervalMin e s t)
    {r u : I} (hd : codingDist e r u ≠ 0) :
    IndepFun (fun (z : C(I, ℝ)) (s : I) => regressV e r u s z)
      (fun z : C(I, ℝ) => regressG r u z) ν := by
  have hjoint := isGaussianProcess_elim_regress (e := e) hg r u
  have hX : ∀ s, AEMeasurable (fun z : C(I, ℝ) => regressV e r u s z) ν := fun s =>
    (hjoint.hasGaussianLaw_eval (.inl s)).aemeasurable
  have hY : ∀ _ : Unit, AEMeasurable (fun z : C(I, ℝ) => regressG r u z) ν := fun _ =>
    (hjoint.hasGaussianLaw_eval (.inr ())).aemeasurable
  have hcov : ∀ (s : I) (_ : Unit),
      cov[fun z : C(I, ℝ) => regressV e r u s z,
        fun z : C(I, ℝ) => regressG r u z; ν] = 0 := fun s _ =>
    cov_regressV_G hg hm hc hd s
  have hproc := hjoint.indepFun_of_covariance_eq_zero hX hY hcov
  exact hproc.comp measurable_id (measurable_pi_apply ())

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

private lemma measurableSet_bddAbove_image {U : Set I} (hU : U.Countable) :
    MeasurableSet {v : I → ℝ | BddAbove ((fun s => v s) '' U)} := by
  have hset : {v : I → ℝ | BddAbove ((fun s => v s) '' U)} =
      ⋃ k : ℚ, ⋂ s : U, {v : I → ℝ | v (s : I) ≤ (k : ℝ)} := by
    ext v
    constructor
    · rintro ⟨ub, hub⟩
      obtain ⟨k, hk⟩ := exists_rat_gt ub
      refine Set.mem_iUnion.mpr ⟨k, ?_⟩
      rw [Set.mem_iInter]
      intro s
      exact (hub ⟨(s : I), s.2, rfl⟩).trans hk.le
    · intro hv
      rcases Set.mem_iUnion.mp hv with ⟨k, hk⟩
      refine ⟨(k : ℝ), ?_⟩
      rintro _ ⟨s, hs, rfl⟩
      exact Set.mem_iInter.mp hk ⟨s, hs⟩
  rw [hset]
  have : Countable U := hU
  exact MeasurableSet.iUnion fun k =>
    MeasurableSet.iInter fun s : U =>
      measurableSet_le (measurable_pi_apply (s : I)) measurable_const

private lemma measurable_affine_sInf {S : Set I} (hS : S.Countable) {c : I → ℝ} :
    Measurable (fun p : (I → ℝ) × ℝ =>
      sInf ((fun s => p.1 s + p.2 * c s) '' S)) := by
  refine Measurable.sInf hS ?_
  intro s _
  exact ((measurable_pi_apply s).comp measurable_fst).add
    (measurable_snd.mul measurable_const)

private lemma measurable_regressG (r u : I) : Measurable (regressG r u) := by
  exact (continuous_eval_const r).sub (continuous_eval_const u) |>.measurable

private lemma measurable_regressV_pi (e : C(I, ℝ)) (r u : I) :
    Measurable (fun z : C(I, ℝ) => fun s : I => regressV e r u s z) := by
  refine measurable_pi_iff.mpr fun s => ?_
  have hs : Continuous (fun z : C(I, ℝ) => z s) := continuous_eval_const s
  have hG : Continuous (regressG r u) :=
    (continuous_eval_const r).sub (continuous_eval_const u)
  exact (hs.sub (continuous_const.mul hG)).measurable

private lemma continuous_bddBelow_bddAbove_image {f : I → ℝ} (hf : Continuous f) (U : Set I) :
    BddBelow (f '' U) ∧ BddAbove (f '' U) := by
  have hcomp : IsCompact (f '' (Set.univ : Set I)) := isCompact_univ.image hf
  exact ⟨hcomp.bddBelow.mono (Set.image_mono (Set.subset_univ U)),
    hcomp.bddAbove.mono (Set.image_mono (Set.subset_univ U))⟩

private lemma map_regressG_eq_gaussianReal {e : C(I, ℝ)} {ν : Measure C(I, ℝ)}
    (hg : IsGaussianProcess (fun (t : I) (z : C(I, ℝ)) => z t) ν)
    (hm : ∀ t, ∫ z, z t ∂ν = 0)
    (hc : ∀ s t, ∫ z, z s * z t ∂ν = intervalMin e s t) (r u : I) :
    ν.map (regressG r u) = gaussianReal 0 (codingDist e r u).toNNReal := by
  have : IsProbabilityMeasure ν := hg.isProbabilityMeasure
  have hjoint := isGaussianProcess_elim_regress (e := e) hg r u
  have hlaw : HasGaussianLaw (regressG r u) ν :=
    hjoint.hasGaussianLaw_eval (.inr ())
  have hmean : ∫ z, regressG r u z ∂ν = 0 := by
    rw [show regressG r u = fun z : C(I, ℝ) => z r - z u from rfl]
    rw [integral_sub (hg.hasGaussianLaw_eval r).integrable
      (hg.hasGaussianLaw_eval u).integrable, hm r, hm u, sub_self]
  have hvar : Var[regressG r u; ν] = codingDist e r u := by
    have hae : AEMeasurable (regressG r u) ν := (measurable_regressG r u).aemeasurable
    rw [← covariance_self hae]
    exact cov_regressG_self hg hm hc r u
  rw [hlaw.map_eq_gaussianReal, hmean, hvar]

private lemma measure_eq_zero_intervalMin_eq {e : C(I, ℝ)} {ν : Measure C(I, ℝ)}
    (hg : IsGaussianProcess (fun (t : I) (z : C(I, ℝ)) => z t) ν)
    (hm : ∀ t, ∫ z, z t ∂ν = 0)
    (hc : ∀ s t, ∫ z, z s * z t ∂ν = intervalMin e s t)
    {r u : I} (hd : 0 < codingDist e r u)
    {a1 b1 a2 b2 : I}
    (ha1 : a1 ∈ Set.range qTime) (hb1 : b1 ∈ Set.range qTime)
    (ha2 : a2 ∈ Set.range qTime) (hb2 : b2 ∈ Set.range qTime)
    {κ1 κ2 : ℝ} (hκ : κ2 < κ1)
    (hle1 : ∀ s ∈ Set.uIcc a1 b1, κ1 ≤ regressC e r u s)
    (hle2 : ∀ t ∈ Set.uIcc a2 b2, regressC e r u t ≤ κ2) :
    ν {z : C(I, ℝ) | intervalMin z a1 b1 = intervalMin z a2 b2} = 0 := by
  have : IsProbabilityMeasure ν := hg.isProbabilityMeasure
  let c : I → ℝ := regressC e r u
  let S1 : Set I := Set.range qTime ∩ Set.uIcc a1 b1
  let S2 : Set I := Set.range qTime ∩ Set.uIcc a2 b2
  let U : Set I := S1 ∪ S2
  have hS1_count : S1.Countable :=
    Set.Countable.mono Set.inter_subset_left (Set.countable_range qTime)
  have hS2_count : S2.Countable :=
    Set.Countable.mono Set.inter_subset_left (Set.countable_range qTime)
  have hU_count : U.Countable := hS1_count.union hS2_count
  have hS1_ne : S1.Nonempty := ⟨a1, ha1, Set.left_mem_uIcc⟩
  have hS2_ne : S2.Nonempty := ⟨a2, ha2, Set.left_mem_uIcc⟩
  have hc1 : ∀ s ∈ S1, κ1 ≤ c s := fun s hs => hle1 s hs.2
  have hc2 : ∀ t ∈ S2, c t ≤ κ2 := fun t ht => hle2 t ht.2
  have hc_cont : Continuous c := continuous_regressC e r u
  have hcbdd := continuous_bddBelow_bddAbove_image hc_cont U
  have hcl : BddBelow ((fun s => c s) '' U) := hcbdd.1
  have hcu : BddAbove ((fun s => c s) '' U) := hcbdd.2
  let Vproc : C(I, ℝ) → (I → ℝ) := fun z s => regressV e r u s z
  let Gfun : C(I, ℝ) → ℝ := regressG r u
  have hInd : IndepFun Vproc Gfun ν :=
    indepFun_regressV_G hg hm hc (ne_of_gt hd)
  have hV_meas : Measurable Vproc := measurable_regressV_pi e r u
  have hG_meas : Measurable Gfun := measurable_regressG r u
  let A : Set ((I → ℝ) × ℝ) :=
    {p | BddBelow ((fun s => p.1 s) '' U) ∧
      BddAbove ((fun s => p.1 s) '' U) ∧
      sInf ((fun s => p.1 s + p.2 * c s) '' S1) -
        sInf ((fun t => p.1 t + p.2 * c t) '' S2) = 0}
  have hA_meas : MeasurableSet A := by
    have hb1 : MeasurableSet {p : (I → ℝ) × ℝ | BddBelow ((fun s => p.1 s) '' U)} :=
      (measurableSet_bddBelow_image hU_count).preimage measurable_fst
    have hb2 : MeasurableSet {p : (I → ℝ) × ℝ | BddAbove ((fun s => p.1 s) '' U)} :=
      (measurableSet_bddAbove_image hU_count).preimage measurable_fst
    have hf1 := measurable_affine_sInf (S := S1) hS1_count (c := c)
    have hf2 := measurable_affine_sInf (S := S2) hS2_count (c := c)
    have heq : MeasurableSet {p : (I → ℝ) × ℝ |
        sInf ((fun s => p.1 s + p.2 * c s) '' S1) -
          sInf ((fun t => p.1 t + p.2 * c t) '' S2) = 0} :=
      measurableSet_eq_fun (hf1.sub hf2) measurable_const
    exact hb1.inter (hb2.inter heq)
  have hGdist : ν.map Gfun = gaussianReal 0 (codingDist e r u).toNNReal :=
    map_regressG_eq_gaussianReal hg hm hc r u
  have : NullSingletonClass (ν.map Gfun) := by
    rw [hGdist]
    refine nullSingletonClass_gaussianReal ?_
    simp only [ne_eq, Real.toNNReal_eq_zero, not_le]
    exact hd
  have hprod_zero : (ν.map Vproc).prod (ν.map Gfun) A = 0 := by
    rw [Measure.prod_apply hA_meas]
    have hsec : ∀ v : I → ℝ, (ν.map Gfun) (Prod.mk v ⁻¹' A) = 0 := by
      intro v
      by_cases hb : BddBelow ((fun s => v s) '' U) ∧ BddAbove ((fun s => v s) '' U)
      · have hsub : (Prod.mk v ⁻¹' A).Subsingleton := by
          intro g hg g' hg'
          have hg0 : sInf ((fun s => v s + g * c s) '' S1) -
              sInf ((fun t => v t + g * c t) '' S2) = 0 := hg.2.2
          have hg'0 : sInf ((fun s => v s + g' * c s) '' S1) -
              sInf ((fun t => v t + g' * c t) '' S2) = 0 := hg'.2.2
          exact affineInf_sub_eq_zero_unique hS1_ne hS2_ne hκ hc1 hc2 hb.1 hcl hcu hg0 hg'0
        exact hsub.measure_zero _
      · have hempty : Prod.mk v ⁻¹' A = ∅ := by
          ext g
          simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
          rintro ⟨hb1, hb2, _⟩
          exact hb ⟨hb1, hb2⟩
        rw [hempty, measure_empty]
    simp_rw [hsec]
    simp
  have hpre_zero : ν ((fun z : C(I, ℝ) => (Vproc z, Gfun z)) ⁻¹' A) = 0 := by
    have hpre_eq : ν ((fun z : C(I, ℝ) => (Vproc z, Gfun z)) ⁻¹' A) =
        (ν.map Vproc).prod (ν.map Gfun) A := by
      rw [← Measure.map_apply (hV_meas.prodMk hG_meas) hA_meas,
        hInd.map_prod_eq_prod_map_map hV_meas.aemeasurable hG_meas.aemeasurable]
    rw [hpre_eq, hprod_zero]
  refine measure_mono_null ?_ hpre_zero
  intro z hz
  simp only [Set.mem_ofPred_eq] at hz
  have hVcont : Continuous (fun s : I => Vproc z s) := by
    have hGc : Continuous (fun s : I => c s * regressG r u z) :=
      hc_cont.mul continuous_const
    exact z.continuous.sub hGc
  have hvb := continuous_bddBelow_bddAbove_image hVcont U
  have hfun : (fun s : I => Vproc z s + Gfun z * c s) = fun s : I => z s := by
    ext s
    dsimp [Vproc, Gfun, c, regressV, regressG]
    ring
  have hF : sInf ((fun s => Vproc z s + Gfun z * c s) '' S1) -
      sInf ((fun t => Vproc z t + Gfun z * c t) '' S2) = 0 := by
    rw [hfun, sInf_image_ratIn_uIcc ha1 hb1 z,
      sInf_image_ratIn_uIcc ha2 hb2 z, hz, sub_self]
  exact ⟨hvb.1, hvb.2, hF⟩

private lemma qTime_val_of_mem {q : ℚ} (h0 : 0 ≤ (q : ℝ)) (h1 : (q : ℝ) ≤ 1) :
    (qTime q : ℝ) = (q : ℝ) := by
  simp [qTime, h0, h1]

private lemma exists_qTime_lt_near {s : I} (hs : 0 < (s : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : I, a ∈ Set.range qTime ∧ a < s ∧ dist s a < ε := by
  let δ : ℝ := min ((s : ℝ) / 2) (ε / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  obtain ⟨q, hqlo, hqhi⟩ := exists_rat_btwn (show (s : ℝ) - δ < (s : ℝ) by linarith)
  have hq0 : 0 ≤ (q : ℝ) := by
    have hδle : δ ≤ (s : ℝ) / 2 := min_le_left _ _
    linarith
  have hq1 : (q : ℝ) ≤ 1 := by
    have hs1 : (s : ℝ) ≤ 1 := s.2.2
    linarith
  have hval : (qTime q : ℝ) = (q : ℝ) := qTime_val_of_mem hq0 hq1
  refine ⟨qTime q, ⟨q, rfl⟩, ?_, ?_⟩
  · change (qTime q : ℝ) < (s : ℝ)
    rw [hval]
    exact hqhi
  · have hdist : dist s (qTime q) = |(s : ℝ) - (qTime q : ℝ)| := by
      rw [Subtype.dist_eq, Real.dist_eq]
    rw [hdist, hval]
    have hpos : 0 < (s : ℝ) - (q : ℝ) := sub_pos.mpr hqhi
    rw [abs_of_pos hpos]
    have hδle : δ ≤ ε / 2 := min_le_right _ _
    have hq : (s : ℝ) - (q : ℝ) < δ := by linarith
    linarith

private lemma exists_qTime_gt_near {s : I} (hs : (s : ℝ) < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : I, b ∈ Set.range qTime ∧ s < b ∧ dist s b < ε := by
  let δ : ℝ := min ((1 - (s : ℝ)) / 2) (ε / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  obtain ⟨q, hqlo, hqhi⟩ := exists_rat_btwn (show (s : ℝ) < (s : ℝ) + δ by linarith)
  have hq0 : 0 ≤ (q : ℝ) := by
    have hs0 : 0 ≤ (s : ℝ) := s.2.1
    linarith
  have hq1 : (q : ℝ) ≤ 1 := by
    have hδle : δ ≤ (1 - (s : ℝ)) / 2 := min_le_left _ _
    linarith
  have hval : (qTime q : ℝ) = (q : ℝ) := qTime_val_of_mem hq0 hq1
  refine ⟨qTime q, ⟨q, rfl⟩, ?_, ?_⟩
  · change (s : ℝ) < (qTime q : ℝ)
    rw [hval]
    exact hqlo
  · have hdist : dist s (qTime q) = |(s : ℝ) - (qTime q : ℝ)| := by
      rw [Subtype.dist_eq, Real.dist_eq]
    rw [hdist, hval]
    have hpos : 0 < (q : ℝ) - (s : ℝ) := sub_pos.mpr hqlo
    rw [show (s : ℝ) - (q : ℝ) = -((q : ℝ) - (s : ℝ)) by ring, abs_neg, abs_of_pos hpos]
    have hδle : δ ≤ ε / 2 := min_le_right _ _
    have hq : (q : ℝ) - (s : ℝ) < δ := by linarith
    linarith

private lemma exists_rat_uIcc_subset_of_mem_nhds {s : I} {U : Set I} (hU : U ∈ 𝓝 s) :
    ∃ a b : I, a ∈ Set.range qTime ∧ b ∈ Set.range qTime ∧
      s ∈ Set.uIcc a b ∧ Set.uIcc a b ⊆ U := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  have ha : ∃ a : I, a ∈ Set.range qTime ∧ a ≤ s ∧ dist s a < ε := by
    by_cases h0 : (s : ℝ) = 0
    · refine ⟨qTime 0, ⟨0, rfl⟩, ?_, ?_⟩
      · change (qTime 0 : ℝ) ≤ (s : ℝ)
        have : (qTime 0 : ℝ) = 0 := by norm_num [qTime]
        linarith
      · change dist (s : ℝ) (qTime 0 : ℝ) < ε
        have hdist : dist (s : ℝ) (qTime 0 : ℝ) = |(s : ℝ) - (qTime 0 : ℝ)| := rfl
        have hq0 : (qTime 0 : ℝ) = 0 := by norm_num [qTime]
        rw [hdist, hq0, h0, sub_zero, abs_zero]
        exact hε
    · have hs : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 (Ne.symm h0)
      obtain ⟨a, ha_range, has, hdist⟩ := exists_qTime_lt_near hs hε
      exact ⟨a, ha_range, le_of_lt has, hdist⟩
  have hb : ∃ b : I, b ∈ Set.range qTime ∧ s ≤ b ∧ dist s b < ε := by
    by_cases h1 : (s : ℝ) = 1
    · refine ⟨qTime 1, ⟨1, rfl⟩, ?_, ?_⟩
      · change (s : ℝ) ≤ (qTime 1 : ℝ)
        have : (qTime 1 : ℝ) = 1 := by norm_num [qTime]
        linarith
      · change dist (s : ℝ) (qTime 1 : ℝ) < ε
        have hdist : dist (s : ℝ) (qTime 1 : ℝ) = |(s : ℝ) - (qTime 1 : ℝ)| := rfl
        have hq1 : (qTime 1 : ℝ) = 1 := by norm_num [qTime]
        rw [hdist, hq1, h1, sub_self, abs_zero]
        exact hε
    · have hs : (s : ℝ) < 1 := lt_of_le_of_ne s.2.2 h1
      obtain ⟨b, hb_range, hsb, hdist⟩ := exists_qTime_gt_near hs hε
      exact ⟨b, hb_range, le_of_lt hsb, hdist⟩
  rcases ha with ⟨a, ha_range, has, hdist_a⟩
  rcases hb with ⟨b, hb_range, hsb, hdist_b⟩
  have hab : a ≤ b := has.trans hsb
  refine ⟨a, b, ha_range, hb_range, ?_, ?_⟩
  · exact Set.mem_uIcc_of_le has hsb
  · intro x hx
    rw [Set.uIcc_of_le hab] at hx
    apply hball
    rw [Metric.mem_ball, dist_comm]
    have hdist_sx : dist s x = |(s : ℝ) - (x : ℝ)| := by
      rw [Subtype.dist_eq, Real.dist_eq]
    have hbound : |(s : ℝ) - (x : ℝ)| ≤ max (dist s a) (dist s b) := by
      have hax : (a : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx.1
      have hxb : (x : ℝ) ≤ (b : ℝ) := by exact_mod_cast hx.2
      have has' : (a : ℝ) ≤ (s : ℝ) := by exact_mod_cast has
      rcases le_total (x : ℝ) (s : ℝ) with hxs | hsx
      · have hdist_sa : dist s a = |(s : ℝ) - (a : ℝ)| := by
          rw [Subtype.dist_eq, Real.dist_eq]
        rw [hdist_sa, abs_of_nonneg (by linarith : 0 ≤ (s : ℝ) - (x : ℝ)),
          abs_of_nonneg (by linarith : 0 ≤ (s : ℝ) - (a : ℝ))]
        have hle : (s : ℝ) - (x : ℝ) ≤ (s : ℝ) - (a : ℝ) := by linarith
        exact hle.trans (le_max_left _ _)
      · have hdist_sb : dist s b = |(s : ℝ) - (b : ℝ)| := by
          rw [Subtype.dist_eq, Real.dist_eq]
        rw [hdist_sb, abs_sub_comm (s : ℝ) (x : ℝ), abs_sub_comm (s : ℝ) (b : ℝ),
          abs_of_nonneg (by linarith : 0 ≤ (x : ℝ) - (s : ℝ)),
          abs_of_nonneg (by linarith : 0 ≤ (b : ℝ) - (s : ℝ))]
        have hle : (x : ℝ) - (s : ℝ) ≤ (b : ℝ) - (s : ℝ) := by linarith
        exact hle.trans (le_max_right _ _)
    rw [hdist_sx]
    exact hbound.trans_lt (max_lt hdist_a hdist_b)

private lemma exists_rational_interval_sep {c : I → ℝ} (hc : Continuous c) {s t : I}
    (hst : c t < c s) :
    ∃ (a1 b1 a2 b2 : I) (qk1 qk2 : ℚ),
      a1 ∈ Set.range qTime ∧ b1 ∈ Set.range qTime ∧
      a2 ∈ Set.range qTime ∧ b2 ∈ Set.range qTime ∧
      (qk2 : ℝ) < (qk1 : ℝ) ∧
      s ∈ Set.uIcc a1 b1 ∧ t ∈ Set.uIcc a2 b2 ∧
      (∀ x ∈ Set.uIcc a1 b1, (qk1 : ℝ) ≤ c x) ∧
      (∀ y ∈ Set.uIcc a2 b2, c y ≤ (qk2 : ℝ)) := by
  obtain ⟨q1, hct_q1, hq1_cs⟩ := exists_rat_btwn hst
  obtain ⟨q2, hct_q2, hq2_q1⟩ := exists_rat_btwn hct_q1
  have hU1 : {x : I | (q1 : ℝ) < c x} ∈ 𝓝 s :=
    (isOpen_lt continuous_const hc).mem_nhds hq1_cs
  have hU2 : {x : I | c x < (q2 : ℝ)} ∈ 𝓝 t :=
    (isOpen_lt hc continuous_const).mem_nhds hct_q2
  obtain ⟨a1, b1, ha1, hb1, hs_in, hsub1⟩ := exists_rat_uIcc_subset_of_mem_nhds hU1
  obtain ⟨a2, b2, ha2, hb2, ht_in, hsub2⟩ := exists_rat_uIcc_subset_of_mem_nhds hU2
  refine ⟨a1, b1, a2, b2, q1, q2, ha1, hb1, ha2, hb2, hq2_q1, hs_in, ht_in, ?_, ?_⟩
  · intro x hx
    exact le_of_lt (hsub1 hx)
  · intro y hy
    exact le_of_lt (hsub2 hy)

private lemma continuous_intervalMin_fixed_left (e : C(I, ℝ)) (t : I) :
    Continuous (fun r : I => intervalMin e t r) :=
  (continuous_intervalMin e).comp (continuous_const.prodMk continuous_id)

private lemma continuous_intervalMin_fixed_right (e : C(I, ℝ)) (t : I) :
    Continuous (fun r : I => intervalMin e r t) :=
  (continuous_intervalMin e).comp (continuous_id.prodMk continuous_const)

private lemma exists_rat_regressC_gt {e : C(I, ℝ)} {s t : I} (hd : 0 < codingDist e s t) :
    ∃ qr qu : ℚ, 0 < codingDist e (qTime qr) (qTime qu) ∧
      regressC e (qTime qr) (qTime qu) t < regressC e (qTime qr) (qTime qu) s := by
  let den : I × I → ℝ := fun p => codingDist e p.1 p.2
  let num : I × I → ℝ := fun p =>
    (intervalMin e s p.1 - intervalMin e s p.2) -
      (intervalMin e t p.1 - intervalMin e t p.2)
  let H : I × I → ℝ := fun p => num p / den p
  have hm_left_s : Continuous (fun p : I × I => intervalMin e s p.1) :=
    (continuous_intervalMin_fixed_left e s).comp continuous_fst
  have hm_right_s : Continuous (fun p : I × I => intervalMin e s p.2) :=
    (continuous_intervalMin_fixed_left e s).comp continuous_snd
  have hm_left_t : Continuous (fun p : I × I => intervalMin e t p.1) :=
    (continuous_intervalMin_fixed_left e t).comp continuous_fst
  have hm_right_t : Continuous (fun p : I × I => intervalMin e t p.2) :=
    (continuous_intervalMin_fixed_left e t).comp continuous_snd
  have hnum_cont : Continuous num :=
    (hm_left_s.sub hm_right_s).sub (hm_left_t.sub hm_right_t)
  have hden_cont : Continuous den := continuous_codingDist e
  have hden_ne : den (s, t) ≠ 0 := by
    dsimp [den]
    exact ne_of_gt hd
  have hH_contAt : ContinuousAt H (s, t) :=
    hnum_cont.continuousAt.div hden_cont.continuousAt hden_ne
  have hnum_val : num (s, t) = codingDist e s t := by
    dsimp [num]
    rw [intervalMin_self, intervalMin_self, intervalMin_comm e t s]
    unfold codingDist
    ring
  have hH_val : H (s, t) = 1 := by
    dsimp [H, den]
    rw [hnum_val]
    exact div_self (ne_of_gt hd)
  obtain ⟨δ1, hδ1, hball1⟩ := Metric.continuousAt_iff.mp hH_contAt (1 / 2) (by norm_num)
  obtain ⟨δ2, hδ2, hball2⟩ :=
    Metric.continuousAt_iff.mp hden_cont.continuousAt (den (s, t)) (by dsimp [den]; exact hd)
  let δ : ℝ := min δ1 δ2
  have hδ : 0 < δ := lt_min hδ1 hδ2
  have hqmap_dense : DenseRange (Prod.map qTime qTime) :=
    denseRange_qTime.prodMap denseRange_qTime
  obtain ⟨⟨qr, qu⟩, hdist⟩ := Metric.denseRange_iff.mp hqmap_dense (s, t) δ hδ
  have hdist_prod : max (dist s (qTime qr)) (dist t (qTime qu)) < δ := by
    simpa [Prod.dist_eq] using hdist
  have hdist_prod' : dist (qTime qr, qTime qu) (s, t) < δ := by
    rw [Prod.dist_eq, dist_comm (qTime qr) s, dist_comm (qTime qu) t]
    exact hdist_prod
  have hprod1 : dist (qTime qr, qTime qu) (s, t) < δ1 :=
    lt_of_lt_of_le hdist_prod' (min_le_left _ _)
  have hprod2 : dist (qTime qr, qTime qu) (s, t) < δ2 :=
    lt_of_lt_of_le hdist_prod' (min_le_right _ _)
  have hHp_close := hball1 hprod1
  rw [hH_val, Real.dist_eq] at hHp_close
  have hHp_gt : (1 / 2 : ℝ) < H (qTime qr, qTime qu) := by
    have := (abs_lt.mp hHp_close).1
    linarith
  have hden_close := hball2 hprod2
  dsimp [den] at hden_close
  rw [Real.dist_eq] at hden_close
  have hden_pos : 0 < codingDist e (qTime qr) (qTime qu) := by
    have := (abs_lt.mp hden_close).1
    linarith
  have hH_eq : H (qTime qr, qTime qu) =
      regressC e (qTime qr) (qTime qu) s - regressC e (qTime qr) (qTime qu) t := by
    dsimp [H, num, den, regressC]
    field_simp [ne_of_gt hden_pos]
  refine ⟨qr, qu, hden_pos, ?_⟩
  have hdiff : 0 < regressC e (qTime qr) (qTime qu) s -
      regressC e (qTime qr) (qTime qu) t := by
    rw [← hH_eq]
    linarith
  linarith

/-- **The least label is attained at one point of the tree.** Let `z` be a centred Gaussian process
with continuous paths and covariance `min_{[s,t]} e`. Almost surely, all times of least label code
the same point of the tree. -/
theorem ae_forall_codingDist_eq_zero_of_isMinOn {e : C(I, ℝ)} {ν : Measure C(I, ℝ)}
    (hg : IsGaussianProcess (fun (t : I) (z : C(I, ℝ)) => z t) ν)
    (hm : ∀ t, ∫ z, z t ∂ν = 0)
    (hc : ∀ s t, ∫ z, z s * z t ∂ν = intervalMin e s t) :
    ∀ᵐ z : C(I, ℝ) ∂ν, ∀ s t, IsMinOn z Set.univ s → IsMinOn z Set.univ t →
      codingDist e s t = 0 := by
  have : IsProbabilityMeasure ν := hg.isProbabilityMeasure
  let Idx := ℚ × ℚ × ℚ × ℚ × ℚ × ℚ × ℚ × ℚ
  let Good : Idx → C(I, ℝ) → Prop := fun idx z =>
    let qr := idx.1
    let qu := idx.2.1
    let qa1 := idx.2.2.1
    let qb1 := idx.2.2.2.1
    let qa2 := idx.2.2.2.2.1
    let qb2 := idx.2.2.2.2.2.1
    let qk1 := idx.2.2.2.2.2.2.1
    let qk2 := idx.2.2.2.2.2.2.2
    let r := qTime qr
    let u := qTime qu
    (0 < codingDist e r u ∧ (qk2 : ℝ) < (qk1 : ℝ) ∧
      (∀ s ∈ Set.uIcc (qTime qa1) (qTime qb1), (qk1 : ℝ) ≤ regressC e r u s) ∧
      (∀ t ∈ Set.uIcc (qTime qa2) (qTime qb2), regressC e r u t ≤ (qk2 : ℝ))) →
      intervalMin z (qTime qa1) (qTime qb1) ≠
        intervalMin z (qTime qa2) (qTime qb2)
  have hall : ∀ᵐ z ∂ν, ∀ idx : Idx, Good idx z := by
    rw [ae_all_iff]
    intro idx
    rcases idx with ⟨qr, qu, qa1, qb1, qa2, qb2, qk1, qk2⟩
    by_cases hcond : 0 < codingDist e (qTime qr) (qTime qu) ∧
        (qk2 : ℝ) < (qk1 : ℝ) ∧
        (∀ s ∈ Set.uIcc (qTime qa1) (qTime qb1),
          (qk1 : ℝ) ≤ regressC e (qTime qr) (qTime qu) s) ∧
        (∀ t ∈ Set.uIcc (qTime qa2) (qTime qb2),
          regressC e (qTime qr) (qTime qu) t ≤ (qk2 : ℝ))
    · have hzero := measure_eq_zero_intervalMin_eq hg hm hc hcond.1
        (a1 := qTime qa1) (b1 := qTime qb1) (a2 := qTime qa2) (b2 := qTime qb2)
        ⟨qa1, rfl⟩ ⟨qb1, rfl⟩ ⟨qa2, rfl⟩ ⟨qb2, rfl⟩
        hcond.2.1 hcond.2.2.1 hcond.2.2.2
      rw [ae_iff]
      have hset : {z : C(I, ℝ) | ¬ Good (qr, qu, qa1, qb1, qa2, qb2, qk1, qk2) z} =
          {z : C(I, ℝ) | intervalMin z (qTime qa1) (qTime qb1) =
            intervalMin z (qTime qa2) (qTime qb2)} := by
        ext z
        dsimp [Good]
        rw [not_imp, not_not]
        exact ⟨fun h => h.2, fun h => ⟨hcond, h⟩⟩
      rw [hset]
      exact hzero
    · filter_upwards with z
      dsimp [Good]
      intro hP
      exact (hcond hP).elim
  filter_upwards [hall] with z hz s t hs ht
  by_contra hne
  have hd : 0 < codingDist e s t :=
    lt_of_le_of_ne (codingDist_nonneg e s t) (Ne.symm hne)
  obtain ⟨qr, qu, hdru, hsep⟩ := exists_rat_regressC_gt hd
  have hc_cont : Continuous (regressC e (qTime qr) (qTime qu)) :=
    continuous_regressC e (qTime qr) (qTime qu)
  obtain ⟨a1, b1, a2, b2, qk1, qk2, ha1, hb1, ha2, hb2, hk, hsJ, htJ, hle1, hle2⟩ :=
    exists_rational_interval_sep hc_cont hsep
  rcases ha1 with ⟨qa1, rfl⟩
  rcases hb1 with ⟨qb1, rfl⟩
  rcases ha2 with ⟨qa2, rfl⟩
  rcases hb2 with ⟨qb2, rfl⟩
  have hgood := hz (qr, qu, qa1, qb1, qa2, qb2, qk1, qk2)
  have hneq : intervalMin z (qTime qa1) (qTime qb1) ≠
      intervalMin z (qTime qa2) (qTime qb2) :=
    hgood ⟨hdru, hk, hle1, hle2⟩
  have hs1 : intervalMin z (qTime qa1) (qTime qb1) = z s := by
    refine le_antisymm ?_ ?_
    · exact intervalMin_le z _ _ hsJ
    · exact le_intervalMin z _ _ (fun r _ => hs (Set.mem_univ r))
  have ht2 : intervalMin z (qTime qa2) (qTime qb2) = z t := by
    refine le_antisymm ?_ ?_
    · exact intervalMin_le z _ _ htJ
    · exact le_intervalMin z _ _ (fun r _ => ht (Set.mem_univ r))
  have hst_eq : z s = z t := (hs (Set.mem_univ t)).antisymm (ht (Set.mem_univ s))
  exact hneq (hs1.trans (hst_eq.trans ht2.symm))

end BrownianMap

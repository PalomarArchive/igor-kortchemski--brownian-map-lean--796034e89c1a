/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Snake.LabelConvergence
public import BrownianMap.Snake.LabelRegularity
public import BrownianMap.Snake.ExcursionRegularity
public import BrownianMap.Probability.GaussianDisintegration
public import BrownianMap.Probability.PathLaws
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Order.Filter.AtTopBot.Finite
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.CompactOpen

/-!
# Limits of the rescaled codes of uniform trees

We prove that the rescaled codes of uniform trees have a limit in law along a subsequence of
sizes, that this limit is unique, that the full sequence converges to it, and that the labels
given the contour are a centred Gaussian process with covariance `min_{[s,t]} e`. We also
transfer almost-sure properties of the labels given a fixed contour to the limit, and prove
that the contour and the labels vanish at the ends while times coding the same tree point have
the same label.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set BGW BGW.ContinuumTrees
open scoped unitInterval BoundedContinuousFunction NNReal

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

private lemma continuous_intervalMin_eval (s t : I) :
    Continuous (fun e : C(I, ℝ) => Coding.intervalMin e s t) := by
  refine continuous_iff_continuousAt.mpr fun e => ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨ε, hε, fun f hf => ?_⟩
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (abs_intervalMin_sub_le_dist f e s t) hf

private lemma continuous_intervalMin_joint :
    Continuous (fun q : (C(I, ℝ) × C(I, ℝ)) × (I × I) =>
      Coding.intervalMin q.1.1 q.2.1 q.2.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨⟨e, z⟩, s, t⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hcont1 : ContinuousAt (fun p : I × I => Coding.intervalMin e p.1 p.2) (s, t) :=
    (Coding.continuous_intervalMin e).continuousAt
  rw [Metric.continuousAt_iff] at hcont1
  obtain ⟨δ1, hδ1pos, hδ1⟩ := hcont1 (ε / 2) (by positivity)
  refine ⟨min δ1 (ε / 2), lt_min hδ1pos (by positivity), ?_⟩
  intro q hq
  have hq' : max (dist q.1 (e, z)) (dist q.2 (s, t)) < min δ1 (ε / 2) := by
    simpa [Prod.dist_eq] using hq
  have hq_e : dist q.1.1 e < ε / 2 := by
    have hle : dist q.1.1 e ≤ max (dist q.1 (e, z)) (dist q.2 (s, t)) := by
      rw [Prod.dist_eq]
      exact le_trans (le_max_left _ _) (le_max_left _ _)
    exact lt_of_le_of_lt hle (lt_of_lt_of_le hq' (min_le_right _ _))
  have hq_st : dist q.2 (s, t) < δ1 := by
    have hle : dist q.2 (s, t) ≤ max (dist q.1 (e, z)) (dist q.2 (s, t)) :=
      le_max_right _ _
    exact lt_of_le_of_lt hle (lt_of_lt_of_le hq' (min_le_left _ _))
  have h2 : dist (Coding.intervalMin e q.2.1 q.2.2) (Coding.intervalMin e s t) < ε / 2 :=
    hδ1 (x := q.2) hq_st
  have h1 : dist (Coding.intervalMin q.1.1 q.2.1 q.2.2)
      (Coding.intervalMin e q.2.1 q.2.2) < ε / 2 := by
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (abs_intervalMin_sub_le_dist q.1.1 e q.2.1 q.2.2) hq_e
  calc dist (Coding.intervalMin q.1.1 q.2.1 q.2.2) (Coding.intervalMin e s t)
      ≤ dist (Coding.intervalMin q.1.1 q.2.1 q.2.2)
          (Coding.intervalMin e q.2.1 q.2.2) +
        dist (Coding.intervalMin e q.2.1 q.2.2) (Coding.intervalMin e s t) :=
        dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := by ring

private lemma continuous_codingDist_joint :
    Continuous (fun q : (C(I, ℝ) × C(I, ℝ)) × (I × I) =>
      Coding.codingDist q.1.1 q.2.1 q.2.2) := by
  have hev : Continuous (fun q : (C(I, ℝ) × C(I, ℝ)) × (I × I) => q.1.1) :=
    continuous_fst.comp continuous_fst
  have hs1 : Continuous (fun q : (C(I, ℝ) × C(I, ℝ)) × (I × I) => q.2.1) :=
    continuous_fst.comp continuous_snd
  have hs2 : Continuous (fun q : (C(I, ℝ) × C(I, ℝ)) × (I × I) => q.2.2) :=
    continuous_snd.comp continuous_snd
  have h1 : Continuous (fun q : (C(I, ℝ) × C(I, ℝ)) × (I × I) => q.1.1 q.2.1) :=
    hev.eval hs1
  have h2 : Continuous (fun q : (C(I, ℝ) × C(I, ℝ)) × (I × I) => q.1.1 q.2.2) :=
    hev.eval hs2
  have hmin := continuous_intervalMin_joint
  unfold Coding.codingDist
  exact (h1.add h2).sub (continuous_const.mul hmin)

private lemma intervalMin_eq_intervalIntegral_indicator
    {e : C(I, ℝ)} (he : ∀ t, 0 ≤ e t) (s t : I) {M : ℝ}
    (hM : Coding.intervalMin e s t ≤ M) :
    Coding.intervalMin e s t =
      ∫ r in (0 : ℝ)..M, (if r < Coding.intervalMin e s t then (1 : ℝ) else 0) := by
  obtain ⟨r, _hr, hmin⟩ := Coding.exists_intervalMin e s t
  set m : ℝ := Coding.intervalMin e s t with hm_def
  have hm : 0 ≤ m := by
    rw [hmin]
    exact he r
  have hM0 : 0 ≤ M := le_trans hm hM
  have hset : Set.Iio m ∩ Set.Ioc (0 : ℝ) M = Set.Ioo (0 : ℝ) m := by
    ext x
    constructor
    · rintro ⟨hxm, hx0, _hxM⟩
      exact ⟨hx0, hxm⟩
    · rintro ⟨hx0, hxm⟩
      exact ⟨hxm, hx0, le_trans hxm.le hM⟩
  calc m
      = (volume (Set.Ioo (0 : ℝ) m)).toReal := by
          rw [Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
          ring
    _ = (volume.restrict (Set.Ioc (0 : ℝ) M)).real (Set.Iio m) := by
          rw [measureReal_def, Measure.restrict_apply measurableSet_Iio, hset]
    _ = ∫ x in Set.Ioc (0 : ℝ) M, (Set.Iio m).indicator (fun _ => (1 : ℝ)) x ∂volume := by
          rw [integral_indicator_const _ measurableSet_Iio, smul_eq_mul, mul_one]
    _ = ∫ x in (0 : ℝ)..M, (Set.Iio m).indicator (fun _ => (1 : ℝ)) x ∂volume := by
          rw [intervalIntegral.integral_of_le hM0]
    _ = ∫ x in (0 : ℝ)..M, (if x < m then (1 : ℝ) else 0) := by
          apply intervalIntegral.integral_congr_ae
          filter_upwards with x _hx
          by_cases hx : x < m <;> simp [hx, Set.indicator]

private lemma sum_rep_kernel_nonneg {k : ℕ} (a : Fin k → ℝ) (rep : Fin k → Fin k) :
    0 ≤ ∑ i, ∑ j, a i * a j * (if rep i = rep j then (1 : ℝ) else 0) := by
  let S : Fin k → Finset (Fin k) := fun p => Finset.univ.filter (fun i => rep i = p)
  have hinner : ∀ i, ∑ j, a j * (if rep i = rep j then (1 : ℝ) else 0) =
      ∑ j ∈ S (rep i), a j := by
    intro i
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : rep j = rep i
    · simp [h]
    · have h' : rep i ≠ rep j := fun hh => h hh.symm
      simp [h, h']
  calc ∑ i, ∑ j, a i * a j * (if rep i = rep j then (1 : ℝ) else 0)
      = ∑ i, a i * ∑ j, a j * (if rep i = rep j then (1 : ℝ) else 0) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
    _ = ∑ i, a i * ∑ j ∈ S (rep i), a j := by
          apply Finset.sum_congr rfl
          intro i _
          rw [hinner i]
    _ = ∑ p : Fin k, ∑ i ∈ S p, a i * ∑ j ∈ S (rep i), a j := by
          rw [← Finset.sum_fiberwise (s := Finset.univ) (g := rep)
            (f := fun i => a i * ∑ j ∈ S (rep i), a j)]
    _ = ∑ p : Fin k, ∑ i ∈ S p, a i * ∑ j ∈ S p, a j := by
          apply Finset.sum_congr rfl
          intro p _
          apply Finset.sum_congr rfl
          intro i hi
          have hrep : rep i = p := (Finset.mem_filter.mp hi).2
          rw [hrep]
    _ = ∑ p : Fin k, (∑ i ∈ S p, a i) * (∑ j ∈ S p, a j) := by
          apply Finset.sum_congr rfl
          intro p _
          rw [Finset.sum_mul]
    _ = ∑ p : Fin k, (∑ i ∈ S p, a i) ^ 2 := by
          apply Finset.sum_congr rfl
          intro p _
          ring
    _ ≥ 0 := Finset.sum_nonneg fun p _ => sq_nonneg _

private lemma sum_equiv_char_nonneg {k : ℕ} {e : C(I, ℝ)}
    (t : Fin k → I) (θ : Fin k → ℝ) (r : ℝ) :
    0 ≤ ∑ i, ∑ j, θ i * θ j * (if r < Coding.intervalMin e (t i) (t j) then (1 : ℝ) else 0) := by
  classical
  let rel : Fin k → Fin k → Prop := fun i j => r < Coding.intervalMin e (t i) (t j)
  have hrel_self_of_rel : ∀ i j, rel i j → rel i i := by
    intro i j hij
    dsimp [rel] at hij ⊢
    rw [Coding.intervalMin_self]
    exact lt_of_lt_of_le hij (Coding.intervalMin_le_left e (t i) (t j))
  have hrel_symm : ∀ i j, rel i j → rel j i := by
    intro i j hij
    dsimp [rel] at hij ⊢
    rwa [Coding.intervalMin_comm]
  have hrel_trans : ∀ i j l, rel i j → rel j l → rel i l := by
    intro i j l hij hjl
    dsimp [rel] at hij hjl ⊢
    obtain ⟨u, hu, hmin⟩ := Coding.exists_intervalMin e (t i) (t l)
    rw [hmin]
    have hmem : u ∈ Set.uIcc (t i) (t j) ∪ Set.uIcc (t j) (t l) :=
      Set.uIcc_subset_uIcc_union_uIcc hu
    rcases hmem with hu1 | hu2
    · have hle := Coding.intervalMin_le e (t i) (t j) hu1
      linarith
    · have hle := Coding.intervalMin_le e (t j) (t l) hu2
      linarith
  let rep : Fin k → Fin k := fun i =>
    if h : rel i i then
      (Finset.univ.filter (fun j => rel i j)).min' ⟨i, by simp [h]⟩
    else i
  have hrep_rel : ∀ i, rel i i → rel i (rep i) := by
    intro i hii
    have hmem : rep i ∈ Finset.univ.filter (fun j => rel i j) := by
      dsimp [rep]
      rw [dite_eq_left hii]
      exact Finset.min'_mem _ _
    exact (Finset.mem_filter.mp hmem).2
  have hrep_eq_of_rel : ∀ i j, rel i j → rep i = rep j := by
    intro i j hij
    have hii : rel i i := hrel_self_of_rel i j hij
    have hjj : rel j j := hrel_self_of_rel j i (hrel_symm i j hij)
    have hset : Finset.univ.filter (fun l => rel i l) =
        Finset.univ.filter (fun l => rel j l) := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hil
        exact hrel_trans j i l (hrel_symm i j hij) hil
      · intro hjl
        exact hrel_trans i j l hij hjl
    have hmin_eq : ∀ (H₁ : (Finset.univ.filter (fun l => rel i l)).Nonempty)
        (H₂ : (Finset.univ.filter (fun l => rel j l)).Nonempty),
        (Finset.univ.filter (fun l => rel i l)).min' H₁ =
          (Finset.univ.filter (fun l => rel j l)).min' H₂ := by
      intro H₁ H₂
      apply le_antisymm
      · apply Finset.min'_le
        rw [hset]
        exact Finset.min'_mem _ _
      · apply Finset.min'_le
        rw [← hset]
        exact Finset.min'_mem _ _
    dsimp [rep]
    rw [dite_eq_left hii, dite_eq_left hjj]
    exact hmin_eq _ _
  have hrel_of_rep_eq : ∀ i j, rel i i → rel j j → rep i = rep j → rel i j := by
    intro i j hii hjj hrepij
    have h1 : rel i (rep i) := hrep_rel i hii
    have h2 : rel j (rep j) := hrep_rel j hjj
    have h2' : rel j (rep i) := by rwa [← hrepij] at h2
    exact hrel_trans i (rep i) j h1 (hrel_symm j (rep i) h2')
  let θ' : Fin k → ℝ := fun i => if rel i i then θ i else 0
  have hsum_eq : ∑ i, ∑ j, θ i * θ j * (if rel i j then (1 : ℝ) else 0) =
      ∑ i, ∑ j, θ' i * θ' j * (if rep i = rep j then (1 : ℝ) else 0) := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hii : rel i i
    · by_cases hjj : rel j j
      · by_cases hrep : rep i = rep j
        · have hij : rel i j := hrel_of_rep_eq i j hii hjj hrep
          have hθi : θ' i = θ i := by simp [θ', hii]
          have hθj : θ' j = θ j := by simp [θ', hjj]
          simp [hij, hrep, hθi, hθj]
        · have hij : ¬ rel i j := fun h => hrep (hrep_eq_of_rel i j h)
          simp [hij, hrep]
      · have hij : ¬ rel i j := fun h => hjj (hrel_self_of_rel j i (hrel_symm i j h))
        have hθj : θ' j = 0 := by simp [θ', hjj]
        simp [hij, hθj]
    · have hij : ¬ rel i j := fun h => hii (hrel_self_of_rel i j h)
      have hθi : θ' i = 0 := by simp [θ', hii]
      simp [hij, hθi]
  rw [show (∑ i, ∑ j, θ i * θ j * (if r < Coding.intervalMin e (t i) (t j)
      then (1 : ℝ) else 0)) =
      ∑ i, ∑ j, θ i * θ j * (if rel i j then (1 : ℝ) else 0) from rfl]
  rw [hsum_eq]
  exact sum_rep_kernel_nonneg θ' rep

private lemma intervalMinForm_nonneg_of_nonneg {k : ℕ} {e : C(I, ℝ)}
    (he : ∀ t, 0 ≤ e t) (t : Fin k → I) (θ : Fin k → ℝ) :
    0 ≤ ∑ i, ∑ j, θ i * θ j * Coding.intervalMin e (t i) (t j) := by
  classical
  let M : ℝ := 1 + ∑ i, |e (t i)|
  have hM_nonneg : (0 : ℝ) ≤ M := by
    dsimp [M]
    have hsum : 0 ≤ ∑ i, |e (t i)| := Finset.sum_nonneg fun i _ => abs_nonneg _
    linarith
  have hM_le : ∀ i j, Coding.intervalMin e (t i) (t j) ≤ M := by
    intro i j
    have h1 := Coding.intervalMin_le_left e (t i) (t j)
    have h2 : e (t i) ≤ |e (t i)| := le_abs_self _
    have h3 : |e (t i)| ≤ ∑ l, |e (t l)| :=
      Finset.single_le_sum (fun l _ => abs_nonneg (e (t l))) (Finset.mem_univ i)
    dsimp [M]
    linarith
  have hint_eq : ∀ i j, Coding.intervalMin e (t i) (t j) =
      ∫ r in (0 : ℝ)..M, (if r < Coding.intervalMin e (t i) (t j) then (1 : ℝ) else 0) :=
    fun i j => intervalMin_eq_intervalIntegral_indicator he (t i) (t j) (hM_le i j)
  have hind_int : ∀ i j, IntervalIntegrable
      (fun r : ℝ => θ j * (if r < Coding.intervalMin e (t i) (t j) then (1 : ℝ) else 0))
      volume 0 M := by
    intro i j
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hM_nonneg]
    have hmeas_vol : AEStronglyMeasurable
        (fun r : ℝ => θ j * (if r < Coding.intervalMin e (t i) (t j) then (1 : ℝ) else 0))
        volume := by
      have hfun : (fun r : ℝ => θ j * (if r < Coding.intervalMin e (t i) (t j)
          then (1 : ℝ) else 0)) =
          (Set.Iio (Coding.intervalMin e (t i) (t j))).indicator (fun _ => θ j) := by
        ext r
        by_cases h : r < Coding.intervalMin e (t i) (t j) <;> simp [h]
      rw [hfun]
      exact aestronglyMeasurable_const.indicator measurableSet_Iio
    have hmeas : AEStronglyMeasurable
        (fun r : ℝ => θ j * (if r < Coding.intervalMin e (t i) (t j) then (1 : ℝ) else 0))
        (volume.restrict (Set.Ioc (0 : ℝ) M)) :=
      hmeas_vol.mono_measure Measure.restrict_le_self
    refine IntegrableOn.of_bound measure_Ioc_lt_top hmeas |θ j| ?_
    filter_upwards with r
    by_cases h : r < Coding.intervalMin e (t i) (t j) <;> simp [h]
  have hsum_eq_int :
      ∑ i, ∑ j, θ i * θ j * Coding.intervalMin e (t i) (t j) =
        ∫ r in (0 : ℝ)..M, (∑ i, ∑ j, θ i * θ j *
          (if r < Coding.intervalMin e (t i) (t j) then (1 : ℝ) else 0)) := by
    calc ∑ i, ∑ j, θ i * θ j * Coding.intervalMin e (t i) (t j)
        = ∑ i, ∑ j, θ i * θ j *
            ∫ r in (0 : ℝ)..M,
              (if r < Coding.intervalMin e (t i) (t j) then (1 : ℝ) else 0) := by
            apply Finset.sum_congr rfl
            intro i _
            apply Finset.sum_congr rfl
            intro j _
            conv_lhs => rw [hint_eq i j]
      _ = ∑ i, θ i * ∫ r in (0 : ℝ)..M, ∑ j, θ j *
            (if r < Coding.intervalMin e (t i) (t j) then (1 : ℝ) else 0) := by
            apply Finset.sum_congr rfl
            intro i _
            have hpull : (∑ j, θ i * θ j *
                ∫ r in (0 : ℝ)..M,
                  (if r < Coding.intervalMin e (t i) (t j) then (1 : ℝ) else 0)) =
                θ i * ∑ j, θ j * ∫ r in (0 : ℝ)..M,
                  (if r < Coding.intervalMin e (t i) (t j) then (1 : ℝ) else 0) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro j _
              ring
            rw [hpull]
            congr 1
            simp_rw [← intervalIntegral.integral_const_mul]
            have hsum_int : IntervalIntegrable (fun r => ∑ j, θ j *
                (if r < Coding.intervalMin e (t i) (t j) then (1 : ℝ) else 0)) volume 0 M := by
              simpa [Finset.sum_fn] using
                (IntervalIntegrable.sum Finset.univ (f := fun j r => θ j *
                  (if r < Coding.intervalMin e (t i) (t j) then (1 : ℝ) else 0))
                  (fun j _ => hind_int i j))
            rw [← intervalIntegral.integral_finsetSum (fun j _ => hind_int i j)]
      _ = ∫ r in (0 : ℝ)..M, ∑ i, θ i * ∑ j, θ j *
            (if r < Coding.intervalMin e (t i) (t j) then (1 : ℝ) else 0) := by
            simp_rw [← intervalIntegral.integral_const_mul]
            have hsum_int : ∀ i, IntervalIntegrable (fun r => ∑ j, θ j *
                (if r < Coding.intervalMin e (t i) (t j) then (1 : ℝ) else 0)) volume 0 M := by
              intro i
              simpa [Finset.sum_fn] using
                (IntervalIntegrable.sum Finset.univ (f := fun j r => θ j *
                  (if r < Coding.intervalMin e (t i) (t j) then (1 : ℝ) else 0))
                  (fun j _ => hind_int i j))
            rw [← intervalIntegral.integral_finsetSum]
            intro i _
            exact (hsum_int i).const_mul (θ i)
      _ = ∫ r in (0 : ℝ)..M, (∑ i, ∑ j, θ i * θ j *
            (if r < Coding.intervalMin e (t i) (t j) then (1 : ℝ) else 0)) := by
            apply intervalIntegral.integral_congr
            intro r _
            apply Finset.sum_congr rfl
            intro i _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            ring
  rw [hsum_eq_int]
  exact intervalIntegral.integral_nonneg hM_nonneg fun r _ => sum_equiv_char_nonneg t θ r

private lemma scaledCodeLimit_fst_eq_law {μ : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))}
    (hμ : IsScaledCodeLimit μ) :
    (μ : Measure (C(I, ℝ) × C(I, ℝ))).fst =
      (StandardBrownianExcursion.law : Measure C(I, ℝ)) := by
  rw [Measure.fst, ← ProbabilityMeasure.toMeasure_map, hμ.map_fst]

private noncomputable def cexpBCF {k : ℕ} (t : Fin k → I) (θ : Fin k → ℝ) :
    (C(I, ℝ) × C(I, ℝ)) →ᵇ ℂ :=
  BoundedContinuousFunction.mkOfBound
    { toFun := fun p => Complex.exp (Complex.I * ((∑ j, θ j * p.2 (t j) : ℝ) : ℂ))
      continuous_toFun := by
        have hsum : Continuous (fun p : C(I, ℝ) × C(I, ℝ) => ∑ j, θ j * p.2 (t j)) := by
          apply continuous_finsetSum
          intro j _
          exact continuous_const.mul ((continuous_eval_const (t j)).comp continuous_snd)
        exact Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp hsum)) }
    2 (by
      intro p q
      calc dist (Complex.exp (Complex.I * ((∑ j, θ j * p.2 (t j) : ℝ) : ℂ)))
              (Complex.exp (Complex.I * ((∑ j, θ j * q.2 (t j) : ℝ) : ℂ)))
          = ‖Complex.exp (Complex.I * ((∑ j, θ j * p.2 (t j) : ℝ) : ℂ)) -
              Complex.exp (Complex.I * ((∑ j, θ j * q.2 (t j) : ℝ) : ℂ))‖ := dist_eq_norm _ _
        _ ≤ ‖Complex.exp (Complex.I * ((∑ j, θ j * p.2 (t j) : ℝ) : ℂ))‖ +
              ‖Complex.exp (Complex.I * ((∑ j, θ j * q.2 (t j) : ℝ) : ℂ))‖ := norm_sub_le _ _
        _ = 1 + 1 := by simp only [Complex.norm_exp_I_mul_ofReal]
        _ = 2 := by norm_num)

private lemma integral_scaledCodeLimit_cexp
    {μ : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))} (hμ : IsScaledCodeLimit μ)
    {k : ℕ} (t : Fin k → I) (θ : Fin k → ℝ) (f : C(I, ℝ) →ᵇ ℂ) :
    ∫ p, f p.1 * Complex.exp (Complex.I * ((∑ j, θ j * p.2 (t j) : ℝ) : ℂ))
        ∂(μ : Measure (C(I, ℝ) × C(I, ℝ))) =
      ∫ e, f e * (Real.exp (-(∑ i, ∑ j, θ i * θ j * Coding.intervalMin e (t i) (t j)) / 2) : ℂ)
        ∂(μ : Measure (C(I, ℝ) × C(I, ℝ))).fst := by
  have hfst := scaledCodeLimit_fst_eq_law hμ
  obtain ⟨φ, hφ, hlim⟩ := hμ
  let F : (C(I, ℝ) × C(I, ℝ)) →ᵇ ℂ :=
    BoundedContinuousFunction.mkOfBound
      { toFun := fun p => f p.1 * Complex.exp (Complex.I * ((∑ j, θ j * p.2 (t j) : ℝ) : ℂ))
        continuous_toFun := (f.continuous.comp continuous_fst).mul (cexpBCF t θ).continuous }
      (2 * ‖f‖) (by
        intro p q
        calc dist (f p.1 * Complex.exp (Complex.I * ((∑ j, θ j * p.2 (t j) : ℝ) : ℂ)))
                (f q.1 * Complex.exp (Complex.I * ((∑ j, θ j * q.2 (t j) : ℝ) : ℂ)))
            = ‖f p.1 * Complex.exp (Complex.I * ((∑ j, θ j * p.2 (t j) : ℝ) : ℂ)) -
                f q.1 * Complex.exp (Complex.I * ((∑ j, θ j * q.2 (t j) : ℝ) : ℂ))‖ :=
              dist_eq_norm _ _
          _ ≤ ‖f p.1 * Complex.exp (Complex.I * ((∑ j, θ j * p.2 (t j) : ℝ) : ℂ))‖ +
                ‖f q.1 * Complex.exp (Complex.I * ((∑ j, θ j * q.2 (t j) : ℝ) : ℂ))‖ :=
              norm_sub_le _ _
          _ ≤ ‖f‖ + ‖f‖ := by
              gcongr
              · rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
                exact f.norm_coe_le_norm p.1
              · rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
                exact f.norm_coe_le_norm q.1
          _ = 2 * ‖f‖ := by ring)
  have hconv := tendsto_integral_scaledCode_cexp (k := k) t θ f
  have hconvφ : Tendsto (fun n => ∫ p, F p ∂(scaledCodeLaw (φ n) : Measure _))
      atTop (𝓝 (∫ e, f e *
        (Real.exp (-(∑ i, ∑ j, θ i * θ j * Coding.intervalMin e (t i) (t j)) / 2) : ℂ)
        ∂(StandardBrownianExcursion.law : Measure C(I, ℝ)))) := by
    have h := hconv.comp hφ.tendsto_atTop
    refine h.congr' (Eventually.of_forall fun n => ?_)
    apply integral_congr_ae
    filter_upwards with p
    rfl
  have hconvμ : Tendsto (fun n => ∫ p, F p ∂(scaledCodeLaw (φ n) : Measure _))
      atTop (𝓝 (∫ p, F p ∂(μ : Measure (C(I, ℝ) × C(I, ℝ))))) :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).1 hlim F
  have heq : ∫ p, F p ∂(μ : Measure (C(I, ℝ) × C(I, ℝ))) =
      ∫ e, f e *
        (Real.exp (-(∑ i, ∑ j, θ i * θ j * Coding.intervalMin e (t i) (t j)) / 2) : ℂ)
        ∂(StandardBrownianExcursion.law : Measure C(I, ℝ)) :=
    tendsto_nhds_unique hconvμ hconvφ
  rw [hfst, ← heq]
  apply integral_congr_ae
  filter_upwards with p
  rfl

private lemma excursion_nonneg_of_ae_excursion_pos {e : C(I, ℝ)}
    (he : e 0 = 0 ∧ e 1 = 0 ∧ ∀ t ∈ Set.Ioo (0 : I) 1, 0 < e t) :
    ∀ t, 0 ≤ e t := by
  intro s
  by_cases hs0 : s = 0
  · subst hs0
    simp [he.1]
  by_cases hs1 : s = 1
  · subst hs1
    simp [he.2.1]
  have hs0' : (0 : I) < s := lt_of_le_of_ne s.2.1 (Ne.symm hs0)
  have hs1' : s < (1 : I) := lt_of_le_of_ne s.2.2 hs1
  exact (he.2.2 s ⟨hs0', hs1'⟩).le

private lemma ae_intervalMin_form_nonneg {k : ℕ} (t : Fin k → I) (θ : Fin k → ℝ) :
    ∀ᵐ e ∂(StandardBrownianExcursion.law : Measure C(I, ℝ)),
      0 ≤ ∑ i, ∑ j, θ i * θ j * Coding.intervalMin e (t i) (t j) := by
  filter_upwards [ae_excursion_pos] with e he
  exact intervalMinForm_nonneg_of_nonneg (excursion_nonneg_of_ae_excursion_pos he) t θ

/-- The rescaled codes of uniform trees have a limit in law along some sequence of sizes. -/
theorem exists_isScaledCodeLimit : ∃ μ, IsScaledCodeLimit μ := by
  let S : Set (ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))) := Set.range scaledCodeLaw
  have htight : IsTightMeasureSet
      {((ν : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))) :
          Measure (C(I, ℝ) × C(I, ℝ))) | ν ∈ S} := by
    convert isTightMeasureSet_range_scaledCodeLaw using 1
    ext x
    simp [S]
  have hcomp : IsCompact (closure S) := isCompact_closure_of_isTightMeasureSet htight
  obtain ⟨μ, _hμS, φ, hφ, hlim⟩ := hcomp.tendsto_subseq
    (fun n => subset_closure (Set.mem_range.mpr ⟨n, rfl⟩))
  exact ⟨μ, φ, hφ, hlim⟩

namespace IsScaledCodeLimit

variable {μ : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))}

/-- **The labels given the contour.** In a limit of rescaled codes, the conditional law of the
labels given the contour `e` is that of a centred Gaussian process with covariance
`min_{[s,t]} e`. -/
theorem ae_isGaussianProcess_condKernel (hμ : IsScaledCodeLimit μ) :
    ∀ᵐ e ∂(μ : Measure (C(I, ℝ) × C(I, ℝ))).fst,
      IsGaussianProcess (fun (t : I) (z : C(I, ℝ)) => z t)
          ((μ : Measure (C(I, ℝ) × C(I, ℝ))).condKernel e) ∧
        (∀ t, ∫ z, z t ∂(μ : Measure (C(I, ℝ) × C(I, ℝ))).condKernel e = 0) ∧
          ∀ s t, ∫ z, z s * z t ∂(μ : Measure (C(I, ℝ) × C(I, ℝ))).condKernel e =
            Coding.intervalMin e s t := by
  have hfst := scaledCodeLimit_fst_eq_law hμ
  refine _root_.BrownianMap.ae_isGaussianProcess_condKernel
    (μ := (μ : Measure (C(I, ℝ) × C(I, ℝ))))
    (c := fun e s t => Coding.intervalMin e s t)
    (fun s t => (continuous_intervalMin_eval s t).measurable)
    (fun e => Coding.continuous_intervalMin e)
    (fun e s t => Coding.intervalMin_comm e s t) ?_ ?_
  · intro k t θ
    rw [hfst]
    exact ae_intervalMin_form_nonneg t θ
  · intro k t θ f
    exact integral_scaledCodeLimit_cexp hμ t θ f

/-- The rescaled codes of uniform trees have at most one limit in law. -/
theorem unique {ν : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))}
    (hμ : IsScaledCodeLimit μ) (hν : IsScaledCodeLimit ν) : μ = ν := by
  apply ProbabilityMeasure.toMeasure_injective
  have hfstμ : (μ : Measure (C(I, ℝ) × C(I, ℝ))).fst =
      (ν : Measure (C(I, ℝ) × C(I, ℝ))).fst := by
    rw [scaledCodeLimit_fst_eq_law hμ, scaledCodeLimit_fst_eq_law hν]
  have hμae := IsScaledCodeLimit.ae_isGaussianProcess_condKernel hμ
  have hνae := IsScaledCodeLimit.ae_isGaussianProcess_condKernel hν
  rw [← hfstμ] at hνae
  have hae : (μ : Measure (C(I, ℝ) × C(I, ℝ))).condKernel =ᵐ[
      (μ : Measure (C(I, ℝ) × C(I, ℝ))).fst]
      (ν : Measure (C(I, ℝ) × C(I, ℝ))).condKernel := by
    filter_upwards [hμae, hνae] with e hμe hνe
    exact _root_.BrownianMap.eq_of_isGaussianProcess hμe.1 hνe.1 hμe.2.1 hνe.2.1
      (fun s t => by rw [hμe.2.2 s t, hνe.2.2 s t])
  rw [hfstμ] at hae
  calc (μ : Measure (C(I, ℝ) × C(I, ℝ)))
      = (μ : Measure (C(I, ℝ) × C(I, ℝ))).fst ⊗ₘ
          (μ : Measure (C(I, ℝ) × C(I, ℝ))).condKernel :=
          ((μ : Measure (C(I, ℝ) × C(I, ℝ))).disintegrate
            (μ : Measure (C(I, ℝ) × C(I, ℝ))).condKernel).symm
    _ = (ν : Measure (C(I, ℝ) × C(I, ℝ))).fst ⊗ₘ
          (μ : Measure (C(I, ℝ) × C(I, ℝ))).condKernel := by rw [hfstμ]
    _ = (ν : Measure (C(I, ℝ) × C(I, ℝ))).fst ⊗ₘ
          (ν : Measure (C(I, ℝ) × C(I, ℝ))).condKernel :=
          Measure.compProd_congr hae
    _ = (ν : Measure (C(I, ℝ) × C(I, ℝ))) :=
          (ν : Measure (C(I, ℝ) × C(I, ℝ))).disintegrate
            (ν : Measure (C(I, ℝ) × C(I, ℝ))).condKernel

/-- The laws of the rescaled codes of uniform trees converge to each of their limits. -/
theorem tendsto (hμ : IsScaledCodeLimit μ) : Tendsto scaledCodeLaw atTop (𝓝 μ) := by
  refine tendsto_of_subseq_tendsto (l := atTop) (x := scaledCodeLaw) (f := 𝓝 μ) ?_
  intro ns hns
  obtain ⟨η, hηmono, hnsηmono⟩ := strictMono_subseq_of_tendsto_atTop hns
  let S : Set (ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))) := Set.range scaledCodeLaw
  have htight : IsTightMeasureSet
      {((ν : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))) :
          Measure (C(I, ℝ) × C(I, ℝ))) | ν ∈ S} := by
    convert isTightMeasureSet_range_scaledCodeLaw using 1
    ext x
    simp [S]
  have hcomp : IsCompact (closure S) := isCompact_closure_of_isTightMeasureSet htight
  obtain ⟨ν, _hνS, φ, hφ, hlim⟩ := hcomp.tendsto_subseq
    (fun k => subset_closure (Set.mem_range.mpr ⟨ns (η k), rfl⟩))
  have hνlimit : IsScaledCodeLimit ν :=
    ⟨fun k => ns (η (φ k)), hnsηmono.comp hφ, hlim⟩
  have hνeq : ν = μ := (unique (ν := ν) hμ hνlimit).symm
  rw [hνeq] at hlim
  exact ⟨fun n => η (φ n), hlim⟩

/-- **From a fixed contour to a limit.** A property holds almost surely for a limit of rescaled
codes if, for almost every excursion `e`, it holds almost surely for a centred Gaussian process
with covariance `min_{[s,t]} e`. -/
theorem ae_of_ae_gaussian (hμ : IsScaledCodeLimit μ) {P : C(I, ℝ) → C(I, ℝ) → Prop}
    (hP : MeasurableSet {p : C(I, ℝ) × C(I, ℝ) | P p.1 p.2})
    (h : ∀ᵐ e ∂(StandardBrownianExcursion.law : Measure C(I, ℝ)), ∀ ν : Measure C(I, ℝ),
      IsGaussianProcess (fun (t : I) (z : C(I, ℝ)) => z t) ν → (∀ t, ∫ z, z t ∂ν = 0) →
      (∀ s t, ∫ z, z s * z t ∂ν = Coding.intervalMin e s t) →
        ∀ᵐ z ∂ν, P e z) :
    ∀ᵐ p ∂(μ : Measure (C(I, ℝ) × C(I, ℝ))), P p.1 p.2 := by
  have hfst := scaledCodeLimit_fst_eq_law hμ
  have hae := IsScaledCodeLimit.ae_isGaussianProcess_condKernel hμ
  rw [hfst] at hae
  rw [← (μ : Measure (C(I, ℝ) × C(I, ℝ))).disintegrate
    (μ : Measure (C(I, ℝ) × C(I, ℝ))).condKernel]
  rw [Measure.ae_compProd_iff hP]
  rw [hfst]
  filter_upwards [h, hae] with e he hcond
  exact he _ hcond.1 hcond.2.1 hcond.2.2

/-- The contour is positive inside the interval, and the contour and the labels vanish at its
ends. -/
theorem ae_apply_ends (hμ : IsScaledCodeLimit μ) :
    ∀ᵐ p ∂(μ : Measure (C(I, ℝ) × C(I, ℝ))),
      (∀ t ∈ Ioo (0 : I) 1, 0 < p.1 t) ∧ p.1 0 = 0 ∧ p.1 1 = 0 ∧
        p.2 0 = 0 ∧ p.2 1 = 0 := by
  have hcont : ∀ᵐ p ∂(μ : Measure (C(I, ℝ) × C(I, ℝ))),
      p.1 0 = 0 ∧ p.1 1 = 0 ∧ ∀ t ∈ Ioo (0 : I) 1, 0 < p.1 t := by
    have h := ae_excursion_pos
    rw [← scaledCodeLimit_fst_eq_law hμ] at h
    rw [Measure.fst] at h
    exact MeasureTheory.ae_of_ae_map measurable_fst.aemeasurable h
  have hlabel : ∀ᵐ p ∂(μ : Measure (C(I, ℝ) × C(I, ℝ))), p.2 0 = 0 ∧ p.2 1 = 0 := by
    refine IsScaledCodeLimit.ae_of_ae_gaussian (P := fun _ z => z 0 = 0 ∧ z 1 = 0) hμ ?_ ?_
    · have hclosed : IsClosed {p : C(I, ℝ) × C(I, ℝ) | p.2 0 = 0 ∧ p.2 1 = 0} := by
        refine IsClosed.inter ?_ ?_
        · exact isClosed_eq ((continuous_eval_const (0 : I)).comp continuous_snd) continuous_const
        · exact isClosed_eq ((continuous_eval_const (1 : I)).comp continuous_snd) continuous_const
      exact hclosed.measurableSet
    · filter_upwards [ae_excursion_pos] with e he ν hg hm hc
      have : IsProbabilityMeasure ν := hg.isProbabilityMeasure
      have hzero0 : ∀ᵐ z ∂ν, z 0 = 0 := by
        have hcov := hc 0 0
        rw [Coding.intervalMin_self, he.1] at hcov
        have hint : Integrable (fun z : C(I, ℝ) => z 0 * z 0) ν :=
          MeasureTheory.MemLp.integrable_mul (hg.hasGaussianLaw_eval 0).memLp_two
            (hg.hasGaussianLaw_eval 0).memLp_two
        have hzero := (MeasureTheory.integral_eq_zero_iff_of_nonneg
          (fun z : C(I, ℝ) => mul_self_nonneg (z 0)) hint).1 hcov
        filter_upwards [hzero] with z hz
        exact mul_self_eq_zero.mp hz
      have hzero1 : ∀ᵐ z ∂ν, z 1 = 0 := by
        have hcov := hc 1 1
        rw [Coding.intervalMin_self, he.2.1] at hcov
        have hint : Integrable (fun z : C(I, ℝ) => z 1 * z 1) ν :=
          MeasureTheory.MemLp.integrable_mul (hg.hasGaussianLaw_eval 1).memLp_two
            (hg.hasGaussianLaw_eval 1).memLp_two
        have hzero := (MeasureTheory.integral_eq_zero_iff_of_nonneg
          (fun z : C(I, ℝ) => mul_self_nonneg (z 1)) hint).1 hcov
        filter_upwards [hzero] with z hz
        exact mul_self_eq_zero.mp hz
      filter_upwards [hzero0, hzero1] with z hz0 hz1
      exact ⟨hz0, hz1⟩
  filter_upwards [hcont, hlabel] with p hc hl
  exact ⟨hc.2.2, hc.1, hc.2.1, hl.1, hl.2⟩

private lemma measurableSet_forall_eq_of_codingDist_eq_zero :
    MeasurableSet {p : C(I, ℝ) × C(I, ℝ) |
      ∀ s t, Coding.codingDist p.1 s t = 0 → p.2 s = p.2 t} := by
  let Bad : ℕ → Set (C(I, ℝ) × C(I, ℝ)) := fun m =>
    {p | ∃ s t : I, Coding.codingDist p.1 s t = 0 ∧
      (1 : ℝ) / ((m : ℝ) + 1) ≤ |p.2 s - p.2 t|}
  have hBad_eq : {p : C(I, ℝ) × C(I, ℝ) |
      ∀ s t, Coding.codingDist p.1 s t = 0 → p.2 s = p.2 t} = (⋃ m, Bad m)ᶜ := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, not_exists, Bad]
    constructor
    · intro hp m s t hcd
      have hpos : 0 < (1 : ℝ) / ((m : ℝ) + 1) := by positivity
      have hne : p.2 s ≠ p.2 t := by
        intro heq
        have hle := hcd.2
        rw [heq, sub_self, abs_zero] at hle
        linarith
      exact hne (hp s t hcd.1)
    · intro h s t hcd
      by_contra hne
      have hpos : 0 < |p.2 s - p.2 t| := abs_pos.mpr (sub_ne_zero.mpr hne)
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hpos
      exact h m s t ⟨hcd, hm.le⟩
  rw [hBad_eq]
  refine MeasurableSet.compl ?_
  apply MeasurableSet.iUnion
  intro m
  let S : Set ((C(I, ℝ) × C(I, ℝ)) × (I × I)) :=
    {q | Coding.codingDist q.1.1 q.2.1 q.2.2 = 0 ∧
      (1 : ℝ) / ((m : ℝ) + 1) ≤ |q.1.2 q.2.1 - q.1.2 q.2.2|}
  have hS_closed : IsClosed S := by
    have hcd : Continuous (fun q : (C(I, ℝ) × C(I, ℝ)) × (I × I) =>
        Coding.codingDist q.1.1 q.2.1 q.2.2) := continuous_codingDist_joint
    have hev : Continuous (fun q : (C(I, ℝ) × C(I, ℝ)) × (I × I) => q.1.2) :=
      continuous_snd.comp continuous_fst
    have hq1 : Continuous (fun q : (C(I, ℝ) × C(I, ℝ)) × (I × I) => q.2.1) :=
      continuous_fst.comp continuous_snd
    have hq2 : Continuous (fun q : (C(I, ℝ) × C(I, ℝ)) × (I × I) => q.2.2) :=
      continuous_snd.comp continuous_snd
    have hlab : Continuous (fun q : (C(I, ℝ) × C(I, ℝ)) × (I × I) =>
        |q.1.2 q.2.1 - q.1.2 q.2.2|) := (hev.eval hq1).sub (hev.eval hq2) |>.abs
    exact (isClosed_eq hcd continuous_const).inter
      (isClosed_le continuous_const hlab)
  have hBad_closed : IsClosed (Bad m) := by
    have himg : Bad m = Prod.fst '' S := by
      ext p
      constructor
      · rintro ⟨s, t, hs, ht⟩
        exact ⟨(p, (s, t)), ⟨hs, ht⟩, rfl⟩
      · rintro ⟨q, hq, rfl⟩
        exact ⟨q.2.1, q.2.2, hq.1, hq.2⟩
    rw [himg]
    exact (isClosedMap_fst_of_compactSpace (X := C(I, ℝ) × C(I, ℝ)) (Y := I × I)) S hS_closed
  exact hBad_closed.measurableSet

/-- Two times that code the same point of the tree have the same label. -/
theorem ae_forall_eq_of_codingDist_eq_zero (hμ : IsScaledCodeLimit μ) :
    ∀ᵐ p ∂(μ : Measure (C(I, ℝ) × C(I, ℝ))),
      ∀ s t, Coding.codingDist p.1 s t = 0 → p.2 s = p.2 t := by
  refine IsScaledCodeLimit.ae_of_ae_gaussian
    (P := fun e z => ∀ s t, Coding.codingDist e s t = 0 → z s = z t)
    hμ measurableSet_forall_eq_of_codingDist_eq_zero ?_
  have hα0 : (0 : ℝ≥0) < 1 / 4 := by norm_num
  have hα : (1 / 4 : ℝ≥0) < 2⁻¹ := by norm_num
  filter_upwards [ae_holderWith_excursion hα0 hα] with e he ν hg hm hc
  obtain ⟨K, hK⟩ := he
  exact _root_.BrownianMap.ae_forall_eq_of_codingDist_eq_zero (α := (1 / 4 : ℝ≥0))
    hα0 hK hg hm hc

end IsScaledCodeLimit

end BrownianMap

/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Snake.ScaledCode
public import BrownianMap.Snake.CodeLimit
public import BrownianMap.Snake.UniqueMinimum
public import BrownianMap.Snake.CommonIncrease
public import BGW.ContinuumTrees.Coding
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# The least label is attained at a unique time

For a limit of rescaled codes of uniform trees with increments, almost surely the least label is
attained at a unique time inside the unit interval, and that time codes a leaf of the tree.
-/

@[expose] public section

open MeasureTheory Set BGW BGW.ContinuumTrees
open scoped unitInterval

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
  unfold Coding.codingDist
  exact (h1.add h2).sub (continuous_const.mul continuous_intervalMin_joint)

private lemma measurableSet_forall_min_codingDist_eq_zero :
    MeasurableSet {p : C(I, ℝ) × C(I, ℝ) |
      ∀ s t, IsMinOn p.2 Set.univ s → IsMinOn p.2 Set.univ t →
        Coding.codingDist p.1 s t = 0} := by
  let Bad : ℕ → Set (C(I, ℝ) × C(I, ℝ)) := fun m =>
    {p | ∃ s t : I, (∀ r, p.2 s ≤ p.2 r) ∧ (∀ r, p.2 t ≤ p.2 r) ∧
      (1 : ℝ) / ((m : ℝ) + 1) ≤ Coding.codingDist p.1 s t}
  have hBad_eq : {p : C(I, ℝ) × C(I, ℝ) |
      ∀ s t, IsMinOn p.2 Set.univ s → IsMinOn p.2 Set.univ t →
        Coding.codingDist p.1 s t = 0} = (⋃ m, Bad m)ᶜ := by
    ext p
    constructor
    · intro hp hmem
      simp only [Set.mem_iUnion, Bad, Set.mem_ofPred_eq] at hmem
      obtain ⟨m, s, t, hs, ht, hle⟩ := hmem
      have hpos : 0 < (1 : ℝ) / ((m : ℝ) + 1) := by positivity
      have hcd : Coding.codingDist p.1 s t ≠ 0 := by
        intro h0
        rw [h0] at hle
        linarith
      exact hcd (hp s t (fun r _ => hs r) (fun r _ => ht r))
    · intro h s t hs ht
      by_contra hne
      have hpos : 0 < Coding.codingDist p.1 s t :=
        lt_of_le_of_ne (Coding.codingDist_nonneg p.1 s t) (Ne.symm hne)
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hpos
      have hmem : p ∈ ⋃ m, Bad m := by
        refine Set.mem_iUnion.mpr ⟨m, ?_⟩
        exact ⟨s, t, fun r => hs (Set.mem_univ r), fun r => ht (Set.mem_univ r), hm.le⟩
      exact h hmem
  rw [hBad_eq]
  refine MeasurableSet.compl ?_
  apply MeasurableSet.iUnion
  intro m
  let S : Set ((C(I, ℝ) × C(I, ℝ)) × (I × I)) :=
    {q | (∀ r : I, q.1.2 q.2.1 ≤ q.1.2 r) ∧ (∀ r : I, q.1.2 q.2.2 ≤ q.1.2 r) ∧
      (1 : ℝ) / ((m : ℝ) + 1) ≤ Coding.codingDist q.1.1 q.2.1 q.2.2}
  have hS_closed : IsClosed S := by
    have hev : Continuous (fun q : (C(I, ℝ) × C(I, ℝ)) × (I × I) => q.1.2) :=
      continuous_snd.comp continuous_fst
    have hval1 : Continuous (fun q : (C(I, ℝ) × C(I, ℝ)) × (I × I) => q.1.2 q.2.1) :=
      hev.eval (continuous_fst.comp continuous_snd)
    have hval2 : Continuous (fun q : (C(I, ℝ) × C(I, ℝ)) × (I × I) => q.1.2 q.2.2) :=
      hev.eval (continuous_snd.comp continuous_snd)
    have hmin1 : IsClosed
        {q : (C(I, ℝ) × C(I, ℝ)) × (I × I) | ∀ r : I, q.1.2 q.2.1 ≤ q.1.2 r} := by
      have heq : {q : (C(I, ℝ) × C(I, ℝ)) × (I × I) | ∀ r : I, q.1.2 q.2.1 ≤ q.1.2 r} =
          ⋂ r : I, {q | q.1.2 q.2.1 ≤ q.1.2 r} := by
        ext q
        simp
      rw [heq]
      exact isClosed_iInter fun r =>
        isClosed_le hval1 (hev.eval continuous_const)
    have hmin2 : IsClosed
        {q : (C(I, ℝ) × C(I, ℝ)) × (I × I) | ∀ r : I, q.1.2 q.2.2 ≤ q.1.2 r} := by
      have heq : {q : (C(I, ℝ) × C(I, ℝ)) × (I × I) | ∀ r : I, q.1.2 q.2.2 ≤ q.1.2 r} =
          ⋂ r : I, {q | q.1.2 q.2.2 ≤ q.1.2 r} := by
        ext q
        simp
      rw [heq]
      exact isClosed_iInter fun r =>
        isClosed_le hval2 (hev.eval continuous_const)
    have hcd : IsClosed {q : (C(I, ℝ) × C(I, ℝ)) × (I × I) |
        (1 : ℝ) / ((m : ℝ) + 1) ≤ Coding.codingDist q.1.1 q.2.1 q.2.2} :=
      isClosed_le continuous_const continuous_codingDist_joint
    exact hmin1.inter (hmin2.inter hcd)
  have hBad_closed : IsClosed (Bad m) := by
    have himg : Bad m = Prod.fst '' S := by
      ext p
      constructor
      · rintro ⟨s, t, hs, ht, hle⟩
        exact ⟨(p, (s, t)), ⟨hs, ht, hle⟩, rfl⟩
      · rintro ⟨q, hq, rfl⟩
        exact ⟨q.2.1, q.2.2, hq.1, hq.2.1, hq.2.2⟩
    rw [himg]
    exact (isClosedMap_fst_of_compactSpace (X := C(I, ℝ) × C(I, ℝ)) (Y := I × I)) S hS_closed
  exact hBad_closed.measurableSet

/-- **The least label is attained at one time**, inside the interval, and this time codes a leaf
of the tree. -/
theorem IsScaledCodeLimit.ae_exists_forall_lt
    {μ : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))} (hμ : IsScaledCodeLimit μ) :
    ∀ᵐ p ∂(μ : Measure (C(I, ℝ) × C(I, ℝ))),
      ∃ t ∈ Ioo (0 : I) 1, (∀ s, s ≠ t → p.2 t < p.2 s) ∧
        ∀ s, Coding.codingDist p.1 t s = 0 → s = t := by
  have hmin : ∀ᵐ p ∂(μ : Measure (C(I, ℝ) × C(I, ℝ))),
      ∀ s t, IsMinOn p.2 Set.univ s → IsMinOn p.2 Set.univ t →
        Coding.codingDist p.1 s t = 0 := by
    refine IsScaledCodeLimit.ae_of_ae_gaussian
      (P := fun e z => ∀ s t, IsMinOn z Set.univ s → IsMinOn z Set.univ t →
        Coding.codingDist e s t = 0)
      hμ measurableSet_forall_min_codingDist_eq_zero ?_
    exact Filter.Eventually.of_forall fun _ _ hg hm hc =>
      ae_forall_codingDist_eq_zero_of_isMinOn hg hm hc
  have hfib := hμ.ae_forall_eq_of_codingDist_eq_zero
  have hends := hμ.ae_apply_ends
  have hinc := hμ.ae_forall_not_forall_le
  filter_upwards [hmin, hfib, hends, hinc] with p hmin_p hfib_p hends_p hinc_p
  obtain ⟨t, -, htmin⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set I)).exists_isMinOn
      ⟨(0 : I), Set.mem_univ _⟩ p.2.continuous.continuousOn
  have htmin' : ∀ r : I, p.2 t ≤ p.2 r := fun r => htmin (Set.mem_univ r)
  have hleaf : ∀ s, Coding.codingDist p.1 t s = 0 → s = t := by
    intro s hcd
    by_contra hne
    have hzs : p.2 s = p.2 t := (hfib_p t s hcd).symm
    set a := min t s
    set b := max t s
    have hab : a < b := min_lt_max.mpr (Ne.symm hne)
    have hcd_ab : Coding.codingDist p.1 a b = 0 := by
      rcases le_total t s with h | h
      · rw [show a = t from min_eq_left h, show b = s from max_eq_right h]
        exact hcd
      · rw [show a = s from min_eq_right h, show b = t from max_eq_left h,
          Coding.codingDist_comm]
        exact hcd
    have heq_a : p.1 a = Coding.intervalMin p.1 a b := by
      have h1 : 0 ≤ p.1 a - Coding.intervalMin p.1 a b := by
        linarith [Coding.intervalMin_le_left p.1 a b]
      have h2 : 0 ≤ p.1 b - Coding.intervalMin p.1 a b := by
        linarith [Coding.intervalMin_le_right p.1 a b]
      unfold Coding.codingDist at hcd_ab
      linarith
    have hcont_le : ∀ r ∈ Icc a b, p.1 a ≤ p.1 r := by
      intro r hr
      rw [heq_a]
      exact Coding.intervalMin_le p.1 a b (Set.Icc_subset_uIcc hr)
    have hza : p.2 a = p.2 t := by
      rcases le_total t s with h | h
      · rw [show a = t from min_eq_left h]
      · rw [show a = s from min_eq_right h, hzs]
    have hlabel_le : ∀ r ∈ Icc a b, p.2 a ≤ p.2 r := by
      intro r _
      rw [hza]
      exact htmin' r
    exact hinc_p a b hab ⟨hcont_le, hlabel_le⟩
  have hstrict : ∀ s, s ≠ t → p.2 t < p.2 s := by
    intro s hne
    have hle : p.2 t ≤ p.2 s := htmin' s
    have hne' : p.2 t ≠ p.2 s := by
      intro heq
      have hmin_s : IsMinOn p.2 Set.univ s := by
        intro r _
        calc p.2 s = p.2 t := heq.symm
          _ ≤ p.2 r := htmin' r
      have hcd : Coding.codingDist p.1 t s = 0 := hmin_p t s htmin hmin_s
      exact hne (hleaf s hcd)
    exact lt_of_le_of_ne hle hne'
  have hnonneg : ∀ r : I, 0 ≤ p.1 r := by
    intro r
    by_cases h0 : r = 0
    · rw [h0, hends_p.2.1]
    by_cases h1 : r = 1
    · rw [h1, hends_p.2.2.1]
    · exact le_of_lt (hends_p.1 r
        ⟨lt_of_le_of_ne r.2.1 (Ne.symm h0), lt_of_le_of_ne r.2.2 h1⟩)
  have hmin01 : Coding.intervalMin p.1 0 1 = 0 := by
    apply le_antisymm
    · rw [← hends_p.2.1]
      exact Coding.intervalMin_le_left p.1 0 1
    · exact Coding.le_intervalMin p.1 0 1 (fun r _ => hnonneg r)
  have hcd01 : Coding.codingDist p.1 0 1 = 0 := by
    rw [Coding.codingDist, hmin01, hends_p.2.1, hends_p.2.2.1]
    norm_num
  have ht0 : t ≠ 0 := by
    intro ht
    have hsub : Coding.codingDist p.1 t 1 = 0 := by
      rw [ht]
      exact hcd01
    have h1eq : (1 : I) = t := hleaf 1 hsub
    rw [ht] at h1eq
    exact one_ne_zero h1eq
  have ht1 : t ≠ 1 := by
    intro ht
    have hsub : Coding.codingDist p.1 t 0 = 0 := by
      rw [ht, Coding.codingDist_comm]
      exact hcd01
    have h0eq : (0 : I) = t := hleaf 0 hsub
    rw [ht] at h0eq
    exact zero_ne_one h0eq
  exact ⟨t, ⟨lt_of_le_of_ne t.2.1 (Ne.symm ht0), lt_of_le_of_ne t.2.2 ht1⟩,
    hstrict, hleaf⟩

end BrownianMap

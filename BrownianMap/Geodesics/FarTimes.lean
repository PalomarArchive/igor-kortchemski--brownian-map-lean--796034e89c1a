/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Geodesics.SlowTime
public import BrownianMap.Identification.LimitCode
public import BrownianMap.Geometry.TreeArc
public import BrownianMap.Snake.IncreaseTime
public import BrownianMap.Limits.LimitCode
public import BrownianMap.Limits.RerootTriple
public import BGW.ContinuumTrees.CodingReroot

/-!
# Times that are far from the geodesic to the least label

A time that is not an increase time of the labels is far, at some positive level, from the first
and last visits of all sufficiently low labels. Almost no time of a limit of the rescaled contour,
labels and distances of uniform trees is an increase time of the labels.
-/

@[expose] public section

open Filter MeasureTheory Set Topology BGW.ContinuumTrees.Coding
open scoped unitInterval

namespace BrownianMap

variable {e z : C(I, ℝ)} {D : C(I × I, ℝ)}

/-! ### Auxiliary lemmas for the contour, labels and increase times -/

private abbrev TripleCode := C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)

private lemma nonneg_of_isLimitCode (h : IsLimitCode e z D) (t : I) : 0 ≤ e t := by
  by_cases h0 : t = 0
  · rw [h0, h.contour_zero]
  · by_cases h1 : t = 1
    · rw [h1, h.contour_one]
    · exact (h.contour_pos t ⟨lt_of_le_of_ne t.2.1 (Ne.symm h0),
        lt_of_le_of_ne t.2.2 h1⟩).le

private lemma codingDist_eq_zero_iff_of_isLimitCode {e' : C(I, ℝ)} {s t : I} :
    codingDist e' s t = 0 ↔ e' s = intervalMin e' s t ∧ e' t = intervalMin e' s t := by
  have h1 := intervalMin_le_left e' s t
  have h2 := intervalMin_le_right e' s t
  dsimp only [codingDist]
  constructor
  · intro h
    constructor <;> linarith
  · rintro ⟨hs, ht⟩
    rw [hs, ht]
    ring

private lemma label_eq_of_codingDist_eq_zero (h : IsLimitCode e z D) {s t : I}
    (hcd : codingDist e s t = 0) : z s = z t := by
  have hD : D (s, t) = 0 := h.eq_zero_of_codingDist s t hcd
  have habs := h.abs_sub_le s t
  rw [hD] at habs
  have := abs_le.mp habs
  linarith

private lemma label_one_of_isLimitCode (h : IsLimitCode e z D) : z 1 = 0 := by
  have hnonneg := nonneg_of_isLimitCode h
  have hmin : intervalMin e 0 1 = 0 := by
    apply le_antisymm
    · simpa [h.contour_zero] using intervalMin_le_left e 0 1
    · apply le_intervalMin
      intro t _
      exact hnonneg t
  have hcd : codingDist e 0 1 = 0 := by
    dsimp only [codingDist]
    rw [h.contour_zero, h.contour_one, hmin]
    ring
  have hz : z 0 = z 1 := label_eq_of_codingDist_eq_zero h hcd
  rw [← hz, h.label_zero]

private lemma isIncreaseTime_zero_of_isLimitCode (h : IsLimitCode e z D) :
    IsIncreaseTime e 0 := by
  left
  refine ⟨1, ?_, ?_⟩
  · exact zero_lt_one
  · intro s _
    rw [h.contour_zero]
    exact nonneg_of_isLimitCode h s

private lemma isIncreaseTime_one_of_isLimitCode (h : IsLimitCode e z D) :
    IsIncreaseTime e 1 := by
  right
  refine ⟨0, ?_, ?_⟩
  · exact zero_lt_one
  · intro s _
    rw [h.contour_one]
    exact nonneg_of_isLimitCode h s

private lemma not_isIncreaseTime_zero_one_of_isLimitCode (h : IsLimitCode e z D) :
    ¬ IsIncreaseTime z 0 ∧ ¬ IsIncreaseTime z 1 := by
  constructor
  · intro hz
    exact h.not_isIncreaseTime 0 ⟨isIncreaseTime_zero_of_isLimitCode h, hz⟩
  · intro hz
    exact h.not_isIncreaseTime 1 ⟨isIncreaseTime_one_of_isLimitCode h, hz⟩

/-! ### Auxiliary lemmas for circular shifts -/

private lemma circularShift_zero_of_mem_Ioo {u : I} (hu : u ∈ Ioo (0 : I) 1) :
    circularShift u 0 = u := by
  apply Subtype.ext
  change Int.fract ((u : ℝ) + 0) = (u : ℝ)
  rw [add_zero]
  exact Int.fract_eq_self.mpr ⟨hu.1.le, hu.2⟩

private lemma circularShift_one_of_mem_Ioo {u : I} (hu : u ∈ Ioo (0 : I) 1) :
    circularShift u 1 = u := by
  apply Subtype.ext
  change Int.fract ((u : ℝ) + 1) = (u : ℝ)
  rw [Int.fract_add_one]
  exact Int.fract_eq_self.mpr ⟨hu.1.le, hu.2⟩

private lemma circularShift_eq_add {u s : I} (h0 : 0 ≤ (u : ℝ) + (s : ℝ))
    (h1 : (u : ℝ) + (s : ℝ) < 1) :
    ((circularShift u s : I) : ℝ) = (u : ℝ) + (s : ℝ) := by
  change Int.fract ((u : ℝ) + (s : ℝ)) = (u : ℝ) + (s : ℝ)
  exact Int.fract_eq_self.mpr ⟨h0, h1⟩

private lemma circularShift_eq_add_sub_one {u s : I} (h1 : 1 ≤ (u : ℝ) + (s : ℝ))
    (h2 : (u : ℝ) + (s : ℝ) < 2) :
    ((circularShift u s : I) : ℝ) = (u : ℝ) + (s : ℝ) - 1 := by
  change Int.fract ((u : ℝ) + (s : ℝ)) = (u : ℝ) + (s : ℝ) - 1
  have h0 : 0 ≤ (u : ℝ) + (s : ℝ) - 1 := by linarith
  have hlt : (u : ℝ) + (s : ℝ) - 1 < 1 := by linarith
  rw [← Int.fract_sub_one ((u : ℝ) + (s : ℝ))]
  exact Int.fract_eq_self.mpr ⟨h0, hlt⟩

/-! ### Measurability of the set of increase times -/

private noncomputable def rightStep (k : ℕ) (t : I) : I :=
  ⟨min ((t : ℝ) + 1 / ((k : ℝ) + 1)) 1, by
    refine ⟨?_, min_le_right _ _⟩
    exact le_min (add_nonneg t.2.1 (by positivity)) zero_le_one⟩

private noncomputable def leftStep (k : ℕ) (t : I) : I :=
  ⟨max ((t : ℝ) - 1 / ((k : ℝ) + 1)) 0,
    le_max_right _ _, max_le (by
      have hδ : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
      linarith [t.2.2, hδ]) zero_le_one⟩

private lemma continuous_rightStep (k : ℕ) : Continuous (rightStep k) := by
  unfold rightStep
  exact Continuous.subtype_mk (f := fun t : I => min ((t : ℝ) + 1 / ((k : ℝ) + 1)) 1)
    ((continuous_subtype_val.add continuous_const).min continuous_const)
    (fun t => ⟨le_min (add_nonneg t.2.1 (by positivity)) zero_le_one, min_le_right _ _⟩)

private lemma continuous_leftStep (k : ℕ) : Continuous (leftStep k) := by
  unfold leftStep
  exact Continuous.subtype_mk (f := fun t : I => max ((t : ℝ) - 1 / ((k : ℝ) + 1)) 0)
    ((continuous_subtype_val.sub continuous_const).max continuous_const)
    (fun t => ⟨le_max_right _ _, max_le (by
      have hδ : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
      linarith [t.2.2, hδ]) zero_le_one⟩)

private lemma abs_intervalMin_sub_le_dist (f g : C(I, ℝ)) (s t : I) :
    |intervalMin f s t - intervalMin g s t| ≤ dist f g := by
  have h1 : intervalMin g s t - dist f g ≤ intervalMin f s t := by
    refine le_intervalMin f s t ?_
    intro r hr
    have hmin := intervalMin_le g s t hr
    have hdist := ContinuousMap.dist_apply_le_dist (f := f) (g := g) r
    rw [Real.dist_eq] at hdist
    have hle : g r - f r ≤ dist f g := by linarith [abs_le.mp hdist]
    linarith
  have h2 : intervalMin f s t - dist f g ≤ intervalMin g s t := by
    refine le_intervalMin g s t ?_
    intro r hr
    have hmin := intervalMin_le f s t hr
    have hdist := ContinuousMap.dist_apply_le_dist (f := g) (g := f) r
    rw [Real.dist_eq] at hdist
    have hle : f r - g r ≤ dist g f := by linarith [abs_le.mp hdist]
    have hcomm : dist g f = dist f g := dist_comm _ _
    linarith
  rw [abs_le]
  constructor <;> linarith

private lemma continuous_intervalMin_eval :
    Continuous (fun q : C(I, ℝ) × (I × I) => intervalMin q.1 q.2.1 q.2.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨e, s, t⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hcont1 : ContinuousAt (fun p : I × I => intervalMin e p.1 p.2) (s, t) :=
    (continuous_intervalMin e).continuousAt
  rw [Metric.continuousAt_iff] at hcont1
  obtain ⟨δ1, hδ1pos, hδ1⟩ := hcont1 (ε / 2) (by positivity)
  refine ⟨min δ1 (ε / 2), lt_min hδ1pos (by positivity), ?_⟩
  intro q hq
  have hq' : max (dist q.1 e) (dist q.2 (s, t)) < min δ1 (ε / 2) := by
    simpa [Prod.dist_eq] using hq
  have hq_e : dist q.1 e < ε / 2 := by
    exact lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hq' (min_le_right _ _))
  have hq_st : dist q.2 (s, t) < δ1 := by
    exact lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hq' (min_le_left _ _))
  have h2 : dist (intervalMin e q.2.1 q.2.2) (intervalMin e s t) < ε / 2 :=
    hδ1 (x := q.2) hq_st
  have h1 : dist (intervalMin q.1 q.2.1 q.2.2) (intervalMin e q.2.1 q.2.2) < ε / 2 := by
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (abs_intervalMin_sub_le_dist q.1 e q.2.1 q.2.2) hq_e
  calc dist (intervalMin q.1 q.2.1 q.2.2) (intervalMin e s t)
      ≤ dist (intervalMin q.1 q.2.1 q.2.2) (intervalMin e q.2.1 q.2.2) +
          dist (intervalMin e q.2.1 q.2.2) (intervalMin e s t) :=
        dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := by ring

private lemma isIncreaseTime_iff_exists_intervalMin_step (f : C(I, ℝ)) (t : I) :
    IsIncreaseTime f t ↔
      (∃ k : ℕ, (t : ℝ) < 1 ∧ f t = intervalMin f t (rightStep k t)) ∨
      (∃ k : ℕ, (0 : ℝ) < (t : ℝ) ∧ f t = intervalMin f (leftStep k t) t) := by
  have hδ0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hδpos : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  constructor
  · rintro (⟨u, htu, hle⟩ | ⟨u, hut, hle⟩)
    · left
      have ht1 : (t : ℝ) < 1 := lt_of_lt_of_le htu u.2.2
      have hη : 0 < (u : ℝ) - (t : ℝ) := sub_pos.mpr htu
      obtain ⟨k, hk⟩ := (hδ0.eventually (Iio_mem_nhds hη)).exists
      refine ⟨k, ht1, ?_⟩
      have hval : ((rightStep k t : I) : ℝ) = (t : ℝ) + 1 / ((k : ℝ) + 1) := by
        change min ((t : ℝ) + 1 / ((k : ℝ) + 1)) 1 = _
        rw [min_eq_left]
        linarith [hk, u.2.2]
      have hts : t ≤ rightStep k t := by
        change (t : ℝ) ≤ ((rightStep k t : I) : ℝ)
        rw [hval]
        linarith [hδpos k]
      have hsu : rightStep k t ≤ u := by
        change ((rightStep k t : I) : ℝ) ≤ (u : ℝ)
        rw [hval]
        linarith [hk]
      apply le_antisymm
      · refine le_intervalMin f t (rightStep k t) ?_
        intro s hs
        rw [Set.uIcc_of_le hts] at hs
        exact hle s ⟨hs.1, le_trans hs.2 hsu⟩
      · exact intervalMin_le_left f t (rightStep k t)
    · right
      have ht0 : (0 : ℝ) < (t : ℝ) := lt_of_le_of_lt u.2.1 hut
      have hη : 0 < (t : ℝ) - (u : ℝ) := sub_pos.mpr hut
      obtain ⟨k, hk⟩ := (hδ0.eventually (Iio_mem_nhds hη)).exists
      refine ⟨k, ht0, ?_⟩
      have hval : ((leftStep k t : I) : ℝ) = (t : ℝ) - 1 / ((k : ℝ) + 1) := by
        change max ((t : ℝ) - 1 / ((k : ℝ) + 1)) 0 = _
        rw [max_eq_left]
        linarith [hk, u.2.1]
      have hut' : u ≤ leftStep k t := by
        change (u : ℝ) ≤ ((leftStep k t : I) : ℝ)
        rw [hval]
        linarith [hk]
      have hlt : leftStep k t ≤ t := by
        change ((leftStep k t : I) : ℝ) ≤ (t : ℝ)
        rw [hval]
        linarith [hδpos k]
      apply le_antisymm
      · refine le_intervalMin f (leftStep k t) t ?_
        intro s hs
        rw [Set.uIcc_of_le hlt] at hs
        exact hle s ⟨le_trans hut' hs.1, hs.2⟩
      · exact intervalMin_le_right f (leftStep k t) t
  · rintro (⟨k, ht1, hmin⟩ | ⟨k, ht0, hmin⟩)
    · left
      have hlt : t < rightStep k t := by
        change (t : ℝ) < ((rightStep k t : I) : ℝ)
        change (t : ℝ) < min ((t : ℝ) + 1 / ((k : ℝ) + 1)) 1
        exact lt_min (by linarith [hδpos k]) ht1
      refine ⟨rightStep k t, hlt, ?_⟩
      intro s hs
      have hle : intervalMin f t (rightStep k t) ≤ f s :=
        intervalMin_le f t (rightStep k t) (Set.Icc_subset_uIcc hs)
      rwa [← hmin] at hle
    · right
      have hlt : leftStep k t < t := by
        change ((leftStep k t : I) : ℝ) < (t : ℝ)
        change max ((t : ℝ) - 1 / ((k : ℝ) + 1)) 0 < (t : ℝ)
        exact max_lt (by linarith [hδpos k]) ht0
      refine ⟨leftStep k t, hlt, ?_⟩
      intro s hs
      have hle : intervalMin f (leftStep k t) t ≤ f s :=
        intervalMin_le f (leftStep k t) t (Set.Icc_subset_uIcc hs)
      rwa [← hmin] at hle

private lemma continuous_intervalMin_rightStep (k : ℕ) :
    Continuous (fun p : TripleCode × I =>
      intervalMin p.1.2.1 p.2 (rightStep k p.2)) := by
  have hcont_z : Continuous (fun p : TripleCode × I => p.1.2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_fst)
  have hpair : Continuous (fun p : TripleCode × I =>
      (p.1.2.1, (p.2, rightStep k p.2))) :=
    hcont_z.prodMk (continuous_snd.prodMk
      ((continuous_rightStep k).comp continuous_snd))
  exact continuous_intervalMin_eval.comp hpair

private lemma continuous_intervalMin_leftStep (k : ℕ) :
    Continuous (fun p : TripleCode × I =>
      intervalMin p.1.2.1 (leftStep k p.2) p.2) := by
  have hcont_z : Continuous (fun p : TripleCode × I => p.1.2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_fst)
  have hpair : Continuous (fun p : TripleCode × I =>
      (p.1.2.1, (leftStep k p.2, p.2))) :=
    hcont_z.prodMk (((continuous_leftStep k).comp continuous_snd).prodMk continuous_snd)
  exact continuous_intervalMin_eval.comp hpair

private lemma measurableSet_isIncreaseTime :
    MeasurableSet {p : TripleCode × I | IsIncreaseTime p.1.2.1 p.2} := by
  let R : ℕ → Set (TripleCode × I) := fun k =>
    {p | (p.2 : ℝ) < 1 ∧ p.1.2.1 p.2 = intervalMin p.1.2.1 p.2 (rightStep k p.2)}
  let L : ℕ → Set (TripleCode × I) := fun k =>
    {p | (0 : ℝ) < (p.2 : ℝ) ∧
      p.1.2.1 p.2 = intervalMin p.1.2.1 (leftStep k p.2) p.2}
  have hset : {p : TripleCode × I | IsIncreaseTime p.1.2.1 p.2} =
      (⋃ k, R k) ∪ (⋃ k, L k) := by
    ext p
    simp only [Set.mem_union, Set.mem_iUnion]
    change IsIncreaseTime p.1.2.1 p.2 ↔
      (∃ k, (p.2 : ℝ) < 1 ∧
        p.1.2.1 p.2 = intervalMin p.1.2.1 p.2 (rightStep k p.2)) ∨
      (∃ k, (0 : ℝ) < (p.2 : ℝ) ∧
        p.1.2.1 p.2 = intervalMin p.1.2.1 (leftStep k p.2) p.2)
    exact isIncreaseTime_iff_exists_intervalMin_step p.1.2.1 p.2
  have hcont_z : Continuous (fun p : TripleCode × I => p.1.2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_fst)
  have hcont_zt : Continuous (fun p : TripleCode × I => p.1.2.1 p.2) :=
    continuous_eval.comp (hcont_z.prodMk continuous_snd)
  have hcont_t : Continuous (fun p : TripleCode × I => (p.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have hR : ∀ k, MeasurableSet (R k) := fun k => by
    have hmin := continuous_intervalMin_rightStep k
    have h1 : MeasurableSet {p : TripleCode × I | (p.2 : ℝ) < 1} :=
      (isOpen_lt hcont_t continuous_const).measurableSet
    have h2 : MeasurableSet {p : TripleCode × I |
        p.1.2.1 p.2 = intervalMin p.1.2.1 p.2 (rightStep k p.2)} :=
      (isClosed_eq hcont_zt hmin).measurableSet
    exact h1.inter h2
  have hL : ∀ k, MeasurableSet (L k) := fun k => by
    have hmin := continuous_intervalMin_leftStep k
    have h1 : MeasurableSet {p : TripleCode × I | (0 : ℝ) < (p.2 : ℝ)} :=
      (isOpen_lt continuous_const hcont_t).measurableSet
    have h2 : MeasurableSet {p : TripleCode × I |
        p.1.2.1 p.2 = intervalMin p.1.2.1 (leftStep k p.2) p.2} :=
      (isClosed_eq hcont_zt hmin).measurableSet
    exact h1.inter h2
  rw [hset]
  exact (MeasurableSet.iUnion hR).union (MeasurableSet.iUnion hL)

private lemma ae_mem_Ioo_volume : ∀ᵐ t ∂(volume : Measure I), t ∈ Ioo (0 : I) 1 := by
  rw [MeasureTheory.ae_iff]
  have hsub : {t : I | ¬ t ∈ Ioo (0 : I) 1} ⊆ ({0, 1} : Set I) := by
    intro t ht
    change ¬ t ∈ Ioo (0 : I) 1 at ht
    have ht' : ¬ ((0 : I) < t ∧ t < (1 : I)) := by
      simpa only [Set.mem_Ioo] using ht
    rcases not_and_or.mp ht' with h0 | h1
    · left
      have ht0 : (0 : I) ≤ t := by
        change (0 : ℝ) ≤ (t : ℝ)
        exact t.2.1
      exact le_antisymm (not_lt.mp h0) ht0
    · right
      have ht1 : t ≤ (1 : I) := by
        change (t : ℝ) ≤ (1 : ℝ)
        exact t.2.2
      exact le_antisymm ht1 (not_lt.mp h1)
  exact measure_mono_null hsub
    ((Set.finite_singleton (1 : I)).insert 0 |>.measure_zero volume)

/-! ### Auxiliary lemmas for times far from the least label -/

private lemma tendsto_coe_of_tendsto {sseq : ℕ → I} {s : I}
    (h : Tendsto sseq atTop (𝓝 s)) :
    Tendsto (fun n => (sseq n : ℝ)) atTop (𝓝 (s : ℝ)) :=
  (tendsto_subtype_rng (f := sseq) (x := s)).mp h

private lemma eventually_lt_of_tendsto_lt {sseq : ℕ → I} {s0 q : I}
    (hsseq : Tendsto sseq atTop (𝓝 s0)) (h : s0 < q) :
    ∀ᶠ n in atTop, sseq n < q := by
  have hval : Tendsto (fun n => (sseq n : ℝ)) atTop (𝓝 (s0 : ℝ)) :=
    tendsto_coe_of_tendsto hsseq
  have hpos : 0 < (q : ℝ) - (s0 : ℝ) := sub_pos.mpr h
  filter_upwards [(Metric.tendsto_nhds.mp hval) ((q : ℝ) - (s0 : ℝ)) hpos] with n hn
  have hdist : |(sseq n : ℝ) - (s0 : ℝ)| < (q : ℝ) - (s0 : ℝ) := by
    simpa [Real.dist_eq] using hn
  have hlt : (sseq n : ℝ) < (q : ℝ) := by
    linarith [(abs_lt.mp hdist).2]
  exact hlt

private lemma eventually_gt_of_tendsto_gt {sseq : ℕ → I} {s0 q : I}
    (hsseq : Tendsto sseq atTop (𝓝 s0)) (h : q < s0) :
    ∀ᶠ n in atTop, q < sseq n := by
  have hval : Tendsto (fun n => (sseq n : ℝ)) atTop (𝓝 (s0 : ℝ)) :=
    tendsto_coe_of_tendsto hsseq
  have hpos : 0 < (s0 : ℝ) - (q : ℝ) := sub_pos.mpr h
  filter_upwards [(Metric.tendsto_nhds.mp hval) ((s0 : ℝ) - (q : ℝ)) hpos] with n hn
  have hdist : |(sseq n : ℝ) - (s0 : ℝ)| < (s0 : ℝ) - (q : ℝ) := by
    simpa [Real.dist_eq] using hn
  have hgt : (q : ℝ) < (sseq n : ℝ) := by
    linarith [(abs_lt.mp hdist).1]
  exact hgt

private lemma isIncreaseTime_and_le_of_firstTime_tendsto {z : C(I, ℝ)} {sseq : ℕ → I} {s : I}
    (hsseq : Tendsto sseq atTop (𝓝 s))
    (hfirst : ∀ n, IsFirstTime z (sseq n))
    (hs0 : s ≠ 0) :
    IsIncreaseTime z s ∧ ∀ p ≤ s, z s ≤ z p := by
  have hlim : ∀ p : I, p < s → z s ≤ z p := by
    intro p hp
    have hp_lt_s : (p : ℝ) < (s : ℝ) := hp
    have hval : Tendsto (fun n => (sseq n : ℝ)) atTop (𝓝 (s : ℝ)) :=
      tendsto_coe_of_tendsto hsseq
    have hev : ∀ᶠ n in atTop, p < sseq n := by
      filter_upwards [(Metric.tendsto_nhds.mp hval) ((s : ℝ) - (p : ℝ))
        (sub_pos.mpr hp_lt_s)] with n hn
      have hdist : |(sseq n : ℝ) - (s : ℝ)| < (s : ℝ) - (p : ℝ) := by
        simpa [Real.dist_eq] using hn
      have hgt : (p : ℝ) < (sseq n : ℝ) := by
        linarith [(abs_lt.mp hdist).1]
      exact hgt
    have hzlim : Tendsto (fun n => z (sseq n)) atTop (𝓝 (z s)) :=
      (z.continuous.tendsto s).comp hsseq
    exact le_of_tendsto hzlim (hev.mono fun n hn => (hfirst n p hn).le)
  have hle_all : ∀ p ≤ s, z s ≤ z p := by
    intro p hp
    rcases lt_or_eq_of_le hp with hlt | heq
    · exact hlim p hlt
    · rw [heq]
  have hinc : IsIncreaseTime z s := by
    refine Or.inr ⟨0, ?_, ?_⟩
    · have h0s : (0 : I) ≤ s := by
        change (0 : ℝ) ≤ (s : ℝ)
        exact s.2.1
      exact lt_of_le_of_ne h0s (Ne.symm hs0)
    · intro p hp
      exact hle_all p hp.2
  exact ⟨hinc, hle_all⟩

private lemma isIncreaseTime_and_ge_of_lastTime_tendsto {z : C(I, ℝ)} {sseq : ℕ → I} {s : I}
    (hsseq : Tendsto sseq atTop (𝓝 s))
    (hlast : ∀ n, IsLastTime z (sseq n))
    (hs1 : s ≠ 1) :
    IsIncreaseTime z s ∧ ∀ p, s ≤ p → z s ≤ z p := by
  have hlim : ∀ p : I, s < p → z s ≤ z p := by
    intro p hp
    have hs_lt_p : (s : ℝ) < (p : ℝ) := hp
    have hval : Tendsto (fun n => (sseq n : ℝ)) atTop (𝓝 (s : ℝ)) :=
      tendsto_coe_of_tendsto hsseq
    have hev : ∀ᶠ n in atTop, sseq n < p := by
      filter_upwards [(Metric.tendsto_nhds.mp hval) ((p : ℝ) - (s : ℝ))
        (sub_pos.mpr hs_lt_p)] with n hn
      have hdist : |(sseq n : ℝ) - (s : ℝ)| < (p : ℝ) - (s : ℝ) := by
        simpa [Real.dist_eq] using hn
      have hlt : (sseq n : ℝ) < (p : ℝ) := by
        linarith [(abs_lt.mp hdist).2]
      exact hlt
    have hzlim : Tendsto (fun n => z (sseq n)) atTop (𝓝 (z s)) :=
      (z.continuous.tendsto s).comp hsseq
    exact le_of_tendsto hzlim (hev.mono fun n hn => (hlast n p hn).le)
  have hge_all : ∀ p, s ≤ p → z s ≤ z p := by
    intro p hp
    rcases lt_or_eq_of_le hp with hlt | heq
    · exact hlim p hlt
    · rw [← heq]
  have hinc : IsIncreaseTime z s := by
    refine Or.inl ⟨1, ?_, ?_⟩
    · have hs1_le : s ≤ (1 : I) := by
        change (s : ℝ) ≤ (1 : ℝ)
        exact s.2.2
      exact lt_of_le_of_ne hs1_le hs1
    · intro p hp
      exact hge_all p hp.1
  exact ⟨hinc, hge_all⟩

private lemma isClosed_mem_uIcc_left (q : I) :
    IsClosed {p : I × I | p.1 ∈ uIcc q p.2} := by
  have h1 : Continuous (fun p : I × I => ((q ⊓ p.2 : I) : ℝ)) :=
    continuous_subtype_val.comp (continuous_const.inf continuous_snd)
  have h2 : Continuous (fun p : I × I => (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have h3 : Continuous (fun p : I × I => ((q ⊔ p.2 : I) : ℝ)) :=
    continuous_subtype_val.comp (continuous_const.sup continuous_snd)
  change IsClosed {p : I × I | ((q ⊓ p.2 : I) : ℝ) ≤ (p.1 : ℝ) ∧
    (p.1 : ℝ) ≤ ((q ⊔ p.2 : I) : ℝ)}
  exact (isClosed_le h1 h2).inter (isClosed_le h2 h3)

private lemma le_ancestorTime_of_le (g : C(I, ℝ)) {q s : I} {v : ℝ}
    (hqs : q ≤ s) (hq : g q ≤ v) : q ≤ ancestorTime g s v := by
  unfold ancestorTime
  apply le_csSup
  · exact ⟨s, by rintro u ⟨hus, _⟩; exact hus⟩
  · exact ⟨hqs, hq⟩

private lemma ancestorTime_mono (g : C(I, ℝ)) {s : I} {r r' : ℝ} (h : r ≤ r') :
    ancestorTime g s r ≤ ancestorTime g s r' := by
  unfold ancestorTime
  by_cases hne : ({u : I | u ≤ s ∧ g u ≤ r}).Nonempty
  · apply csSup_le hne
    intro u hu
    apply le_csSup
    · exact ⟨s, by rintro v ⟨hvs, _⟩; exact hvs⟩
    · exact ⟨hu.1, le_trans hu.2 h⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, csSup_empty]
    exact bot_le

private lemma z_le_of_min_between (h : IsLimitCode e z D) {t s0 : I}
    {sseq : ℕ → I} {μ : ℕ → ℝ}
    (hsseq : Tendsto sseq atTop (𝓝 s0))
    (hμ0 : Tendsto μ atTop (𝓝 0))
    (hfar : ∀ n, ¬ IsFarTime e z (z (sseq n) + μ n) t (sseq n))
    {q : I} (hbetween : (t < q ∧ q < s0) ∨ (s0 < q ∧ q < t))
    (hmin : ∀ p ∈ uIcc q s0, e q ≤ e p) :
    z q ≤ z s0 := by
  classical
  let q' : ℕ → I := fun n => Classical.choose (exists_intervalMin e q (sseq n))
  have hq'_spec : ∀ n, q' n ∈ uIcc q (sseq n) ∧ e (q' n) = intervalMin e q (sseq n) := by
    intro n
    obtain ⟨hmem, heq⟩ := Classical.choose_spec (exists_intervalMin e q (sseq n))
    exact ⟨hmem, heq.symm⟩
  have hq'_mem : ∀ n, q' n ∈ uIcc q (sseq n) := fun n => (hq'_spec n).1
  have hq'_eq : ∀ n, e (q' n) = intervalMin e q (sseq n) := fun n => (hq'_spec n).2
  obtain ⟨q0, φ, hφ, hq'lim⟩ := CompactSpace.tendsto_subseq q'
  have hsseq_φ : Tendsto (fun k => sseq (φ k)) atTop (𝓝 s0) :=
    hsseq.comp hφ.tendsto_atTop
  have hside : ∀ᶠ n in atTop, (t < q ∧ q < sseq n) ∨ (sseq n < q ∧ q < t) := by
    rcases hbetween with ⟨htq, hqs⟩ | ⟨hsq, hqt⟩
    · filter_upwards [eventually_gt_of_tendsto_gt hsseq hqs] with n hn
      exact Or.inl ⟨htq, hn⟩
    · filter_upwards [eventually_lt_of_tendsto_lt hsseq hsq] with n hn
      exact Or.inr ⟨hn, hqt⟩
  have hbound : ∀ n, (t < q ∧ q < sseq n) ∨ (sseq n < q ∧ q < t) →
      z (q' n) ≤ z (sseq n) + μ n := by
    intro n hn
    have hq_uIcc : q ∈ uIcc t (sseq n) := by
      rcases hn with ⟨htq, hqs⟩ | ⟨hsq, hqt⟩
      · exact Set.mem_uIcc.2 (Or.inl ⟨htq.le, hqs.le⟩)
      · exact Set.mem_uIcc.2 (Or.inr ⟨hsq.le, hqt.le⟩)
    have hq'_t : q' n ∈ uIcc t (sseq n) :=
      Set.uIcc_subset_uIcc_right hq_uIcc (hq'_mem n)
    have hq'_min : ∀ p ∈ uIcc (q' n) (sseq n), e (q' n) ≤ e p := by
      intro p hp
      rw [hq'_eq n]
      exact intervalMin_le e q (sseq n) (Set.uIcc_subset_uIcc_right (hq'_mem n) hp)
    have hnot := hfar n
    simp only [IsFarTime, not_exists, not_and, not_lt] at hnot
    exact hnot (q' n) hq'_t hq'_min
  have hq0_mem : q0 ∈ uIcc q s0 := by
    have hpair_lim : Tendsto (fun k => (q' (φ k), sseq (φ k))) atTop (𝓝 (q0, s0)) := by
      rw [nhds_prod_eq]
      simpa only [Function.comp_def] using hq'lim.prodMk hsseq_φ
    exact (isClosed_mem_uIcc_left q).mem_of_tendsto hpair_lim
      (Eventually.of_forall fun k => hq'_mem (φ k))
  have heq_q0 : e q = e q0 := by
    have hlim_e : Tendsto (fun k => e (q' (φ k))) atTop (𝓝 (e q0)) :=
      (e.continuous.tendsto q0).comp hq'lim
    have hle_e : ∀ k, e (q' (φ k)) ≤ e q := fun k => by
      rw [hq'_eq (φ k)]
      exact intervalMin_le e q (sseq (φ k)) Set.left_mem_uIcc
    have hle1 : e q0 ≤ e q := le_of_tendsto hlim_e (Eventually.of_forall hle_e)
    have hle2 : e q ≤ e q0 := hmin q0 hq0_mem
    exact le_antisymm hle2 hle1
  have hcd : codingDist e q q0 = 0 := by
    have hmin_eq : intervalMin e q q0 = e q := by
      apply le_antisymm
      · exact intervalMin_le_left e q q0
      · refine le_intervalMin e q q0 ?_
        intro r hr
        exact hmin r (Set.uIcc_subset_uIcc_left hq0_mem hr)
    dsimp only [codingDist]
    rw [hmin_eq, heq_q0]
    ring
  have hz_q_q0 : z q = z q0 := label_eq_of_codingDist_eq_zero h hcd
  have hq0_le : z q0 ≤ z s0 := by
    have hlim_q' : Tendsto (fun k => z (q' (φ k))) atTop (𝓝 (z q0)) :=
      (z.continuous.tendsto q0).comp hq'lim
    have hlim_rhs : Tendsto (fun k => z (sseq (φ k)) + μ (φ k)) atTop (𝓝 (z s0)) := by
      have h1 : Tendsto (fun k => z (sseq (φ k))) atTop (𝓝 (z s0)) :=
        (z.continuous.tendsto s0).comp hsseq_φ
      have h2 : Tendsto (fun k => μ (φ k)) atTop (𝓝 0) := hμ0.comp hφ.tendsto_atTop
      simpa using h1.add h2
    have hb_φ : ∀ᶠ k in atTop, z (q' (φ k)) ≤ z (sseq (φ k)) + μ (φ k) := by
      filter_upwards [hφ.tendsto_atTop.eventually hside] with k hk
      exact hbound (φ k) hk
    have hdiff : Tendsto (fun k => z (q' (φ k)) - (z (sseq (φ k)) + μ (φ k)))
        atTop (𝓝 (z q0 - z s0)) := hlim_q'.sub hlim_rhs
    have hnonpos : ∀ᶠ k in atTop,
        z (q' (φ k)) - (z (sseq (φ k)) + μ (φ k)) ≤ 0 :=
      hb_φ.mono fun k hk => sub_nonpos.mpr hk
    have := le_of_tendsto hdiff hnonpos
    linarith
  rw [hz_q_q0]
  exact hq0_le

private def reflectCode (g : C(I, ℝ)) : C(I, ℝ) :=
  ⟨fun t => g (unitInterval.symm t), by fun_prop⟩

private lemma z_le_of_min_between_rev (h : IsLimitCode e z D) {s0 q : I}
    (hmin : ∀ p ∈ uIcc q s0, e q ≤ e p)
    (hmono : (∀ p ≤ s0, z s0 ≤ z p) ∨ (∀ p, s0 ≤ p → z s0 ≤ z p)) :
    z s0 ≤ z q := by
  have heq_le : e q ≤ e s0 := hmin s0 Set.right_mem_uIcc
  have hnonneg_q : 0 ≤ e q := nonneg_of_isLimitCode h q
  rcases hmono with hleft | hright
  · rcases le_total q s0 with hqs | hsq
    · exact hleft q hqs
    · let p := ancestorTime e s0 (e q)
      have hp_le : p ≤ s0 := ancestorTime_le e s0 (e q)
      have hp_val : e p = e q := apply_ancestorTime h.contour_zero hnonneg_q heq_le
      have hmin_pq : intervalMin e p q = e q := by
        apply le_antisymm
        · rw [← hp_val]
          exact intervalMin_le_left e p q
        · refine le_intervalMin e p q ?_
          intro r hr
          rw [Set.uIcc_of_le (le_trans hp_le hsq)] at hr
          rcases le_or_gt r s0 with hrs | hrs
          · rcases eq_or_lt_of_le hrs with hrp | hrp
            · rw [hrp]
              exact heq_le
            · rcases eq_or_lt_of_le hr.1 with hpr | hpr
              · rw [← hpr, hp_val]
              · exact (lt_apply_of_ancestorTime_lt (g := e) (t := s0) (r := e q) (v := r)
                  hpr hrs).le
          · have hmem : r ∈ uIcc q s0 := by
              rw [Set.uIcc_of_ge hsq]
              exact ⟨hrs.le, hr.2⟩
            exact hmin r hmem
      have hcd : codingDist e p q = 0 := by
        dsimp only [codingDist]
        rw [hmin_pq, hp_val]
        ring
      have hzpq : z p = z q := label_eq_of_codingDist_eq_zero h hcd
      rw [← hzpq]
      exact hleft p hp_le
  · rcases le_total s0 q with hsq | hqs
    · exact hright q hsq
    · let a := ancestorTime (reflectCode e) (unitInterval.symm s0) (e q)
      let p : I := unitInterval.symm a
      have h0_ref : (reflectCode e) 0 = 0 := by
        change e (unitInterval.symm 0) = 0
        rw [unitInterval.symm_zero]
        exact h.contour_one
      have heq_ref : e q ≤ (reflectCode e) (unitInterval.symm s0) := by
        change e q ≤ e (unitInterval.symm (unitInterval.symm s0))
        rw [unitInterval.symm_symm]
        exact heq_le
      have ha_val : (reflectCode e) a = e q :=
        apply_ancestorTime h0_ref hnonneg_q heq_ref
      have ha_le : a ≤ unitInterval.symm s0 := ancestorTime_le _ _ _
      have hs0_p : s0 ≤ p := by
        have h' : unitInterval.symm (unitInterval.symm s0) ≤ unitInterval.symm a :=
          (unitInterval.symm_le_symm (i := unitInterval.symm s0) (j := a)).mpr ha_le
        simpa [p] using h'
      have hp_val : e p = e q := by
        change e (unitInterval.symm a) = e q
        exact ha_val
      have hmin_qp : intervalMin e q p = e q := by
        apply le_antisymm
        · rw [← hp_val]
          exact intervalMin_le_right e q p
        · refine le_intervalMin e q p ?_
          intro r hr
          rw [Set.uIcc_of_le (le_trans hqs hs0_p)] at hr
          rcases lt_or_ge r s0 with hrs | hrs
          · have hmem : r ∈ uIcc q s0 := by
              rw [Set.uIcc_of_le hqs]
              exact ⟨hr.1, hrs.le⟩
            exact hmin r hmem
          · rcases eq_or_lt_of_le hr.2 with hrp | hrp
            · rw [hrp, hp_val]
            · have hlt_ar : a < unitInterval.symm r := by
                have h' : unitInterval.symm p < unitInterval.symm r :=
                  (unitInterval.symm_lt_symm (i := p) (j := r)).mpr hrp
                simpa [p] using h'
              have hσr_le : unitInterval.symm r ≤ unitInterval.symm s0 :=
                (unitInterval.symm_le_symm (i := r) (j := s0)).mpr hrs
              have hgt := lt_apply_of_ancestorTime_lt (g := reflectCode e)
                (t := unitInterval.symm s0) (r := e q) (v := unitInterval.symm r)
                hlt_ar hσr_le
              change e q < e (unitInterval.symm (unitInterval.symm r)) at hgt
              rw [unitInterval.symm_symm] at hgt
              exact hgt.le
      have hcd : codingDist e q p = 0 := by
        dsimp only [codingDist]
        rw [hmin_qp, hp_val]
        ring
      have hzqp : z q = z p := label_eq_of_codingDist_eq_zero h hcd
      rw [hzqp]
      exact hright p hs0_p

private noncomputable def farMap (e : C(I, ℝ)) (s q₀ : I) (v : ℝ) : I := by
  classical
  exact if q₀ < s then ancestorTime e s v
    else unitInterval.symm (ancestorTime (reflectCode e) (unitInterval.symm s) v)

private lemma farMap_apply_of_lt (h : IsLimitCode e z D) {s q₀ : I} (hqs : q₀ < s)
    {v : ℝ} (hv : v ∈ Ioo (e q₀) (e s)) :
    e (farMap e s q₀ v) = v ∧
      (∀ r ∈ uIcc (farMap e s q₀ v) s, v ≤ e r) ∧
      q₀ < farMap e s q₀ v ∧ farMap e s q₀ v < s := by
  classical
  have hv0 : 0 ≤ v := le_of_lt (lt_of_le_of_lt (nonneg_of_isLimitCode h q₀) hv.1)
  have hvs : v ≤ e s := hv.2.le
  have hval : farMap e s q₀ v = ancestorTime e s v := by
    unfold farMap
    rw [ite_eq_left hqs]
  have heq : e (ancestorTime e s v) = v := apply_ancestorTime h.contour_zero hv0 hvs
  have hle_q₀ : q₀ ≤ ancestorTime e s v :=
    le_ancestorTime_of_le e hqs.le (le_of_lt hv.1)
  have hlt_q₀ : q₀ < ancestorTime e s v := by
    rcases lt_or_eq_of_le hle_q₀ with h | h
    · exact h
    · exfalso
      have : e (ancestorTime e s v) = e q₀ := by rw [h]
      linarith [hv.1]
  have hle_s : ancestorTime e s v ≤ s := ancestorTime_le e s v
  have hlt_s : ancestorTime e s v < s := by
    rcases lt_or_eq_of_le hle_s with h | h
    · exact h
    · exfalso
      have : e (ancestorTime e s v) = e s := by rw [h]
      linarith [hv.2]
  have hmin : ∀ r ∈ uIcc (ancestorTime e s v) s, v ≤ e r := by
    intro r hr
    rw [Set.uIcc_of_le hle_s] at hr
    rcases eq_or_lt_of_le hr.1 with hr_eq | hr_lt
    · rw [← hr_eq, heq]
    · exact (lt_apply_of_ancestorTime_lt (g := e) (t := s) (r := v) (v := r)
        hr_lt hr.2).le
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [hval] using heq
  · intro r hr
    have hr' : r ∈ uIcc (ancestorTime e s v) s := by
      simpa only [hval] using hr
    exact hmin r hr'
  · rwa [hval]
  · rwa [hval]

private lemma farMap_apply_of_gt (h : IsLimitCode e z D) {s q₀ : I} (hqs : s < q₀)
    {v : ℝ} (hv : v ∈ Ioo (e q₀) (e s)) :
    e (farMap e s q₀ v) = v ∧
      (∀ r ∈ uIcc (farMap e s q₀ v) s, v ≤ e r) ∧
      s < farMap e s q₀ v ∧ farMap e s q₀ v < q₀ := by
  classical
  have hv0 : 0 ≤ v := le_of_lt (lt_of_le_of_lt (nonneg_of_isLimitCode h q₀) hv.1)
  have h0_ref : (reflectCode e) 0 = 0 := by
    change e (unitInterval.symm 0) = 0
    rw [unitInterval.symm_zero]
    exact h.contour_one
  have hv_ref : v ≤ (reflectCode e) (unitInterval.symm s) := by
    change v ≤ e (unitInterval.symm (unitInterval.symm s))
    rw [unitInterval.symm_symm]
    exact hv.2.le
  let a := ancestorTime (reflectCode e) (unitInterval.symm s) v
  have ha_val : (reflectCode e) a = v := apply_ancestorTime h0_ref hv0 hv_ref
  have ha_le : a ≤ unitInterval.symm s := ancestorTime_le _ _ _
  have hfar : farMap e s q₀ v = unitInterval.symm a := by
    unfold farMap
    rw [ite_eq_right (not_lt.mpr hqs.le)]
  have heq : e (farMap e s q₀ v) = v := by
    rw [hfar]
    exact ha_val
  have hσq₀_lt_σs : unitInterval.symm q₀ < unitInterval.symm s :=
    (unitInterval.symm_lt_symm (i := q₀) (j := s)).mpr hqs
  have hσq₀_val : (reflectCode e) (unitInterval.symm q₀) = e q₀ := by
    change e (unitInterval.symm (unitInterval.symm q₀)) = e q₀
    rw [unitInterval.symm_symm]
  have hle_σq₀_a : unitInterval.symm q₀ ≤ a := by
    refine le_ancestorTime_of_le (reflectCode e) hσq₀_lt_σs.le ?_
    rw [hσq₀_val]
    exact hv.1.le
  have hs_le : s ≤ unitInterval.symm a := by
    have h' : unitInterval.symm (unitInterval.symm s) ≤ unitInterval.symm a :=
      (unitInterval.symm_le_symm (i := unitInterval.symm s) (j := a)).mpr ha_le
    simpa using h'
  have hle_q₀ : unitInterval.symm a ≤ q₀ := by
    have h' : unitInterval.symm a ≤ unitInterval.symm (unitInterval.symm q₀) :=
      (unitInterval.symm_le_symm (i := a) (j := unitInterval.symm q₀)).mpr hle_σq₀_a
    simpa using h'
  have hlt_s : s < unitInterval.symm a := by
    rcases lt_or_eq_of_le hs_le with h | h
    · exact h
    · exfalso
      have hval : e (unitInterval.symm a) = v := ha_val
      have : v = e s := by rw [← hval, ← h]
      linarith [hv.2]
  have hlt_q₀ : unitInterval.symm a < q₀ := by
    rcases lt_or_eq_of_le hle_q₀ with h | h
    · exact h
    · exfalso
      have hval : e (unitInterval.symm a) = v := ha_val
      have : v = e q₀ := by rw [← hval, h]
      linarith [hv.1]
  have hmin : ∀ r ∈ uIcc (unitInterval.symm a) s, v ≤ e r := by
    intro r hr
    rw [Set.uIcc_of_ge hs_le] at hr
    rcases eq_or_lt_of_le hr.2 with hrp | hrp
    · rw [hrp]
      exact (show e (unitInterval.symm a) = v from ha_val).ge
    · have hlt : r < unitInterval.symm a := hrp
      have hlt_a_σr : a < unitInterval.symm r := by
        have h' : unitInterval.symm (unitInterval.symm a) < unitInterval.symm r :=
          (unitInterval.symm_lt_symm (i := unitInterval.symm a) (j := r)).mpr hlt
        simpa using h'
      have hσr_le : unitInterval.symm r ≤ unitInterval.symm s :=
        (unitInterval.symm_le_symm (i := r) (j := s)).mpr hr.1
      have hgt := lt_apply_of_ancestorTime_lt (g := reflectCode e)
        (t := unitInterval.symm s) (r := v) (v := unitInterval.symm r) hlt_a_σr hσr_le
      change v < e (unitInterval.symm (unitInterval.symm r)) at hgt
      rw [unitInterval.symm_symm] at hgt
      exact hgt.le
  refine ⟨heq, ?_, ?_, ?_⟩
  · intro r hr
    have hr' : r ∈ uIcc (unitInterval.symm a) s := by
      simpa only [hfar] using hr
    exact hmin r hr'
  · simpa [hfar] using hlt_s
  · simpa [hfar] using hlt_q₀

private lemma codingDist_farMap_of_le (h : IsLimitCode e z D) {s q₀ : I} {u v : ℝ}
    (huv : u ≤ v) (hu : u ∈ Ioo (e q₀) (e s)) (hv : v ∈ Ioo (e q₀) (e s)) :
    codingDist e (farMap e s q₀ u) (farMap e s q₀ v) = v - u := by
  classical
  have hne : q₀ ≠ s := by
    intro hEq
    rw [hEq] at hu
    linarith [hu.1, hu.2]
  rcases lt_or_eq_of_le huv with huv_lt | rfl
  · rcases lt_or_gt_of_ne hne with hqs | hsq
    · obtain ⟨heu, _, _, _⟩ := farMap_apply_of_lt h hqs hu
      obtain ⟨hev, _, _, hsv⟩ := farMap_apply_of_lt h hqs hv
      have hmono : farMap e s q₀ u ≤ farMap e s q₀ v := by
        have h' : ancestorTime e s u ≤ ancestorTime e s v := ancestorTime_mono e huv
        simpa [farMap, ite_eq_left hqs] using h'
      have hlt : farMap e s q₀ u < farMap e s q₀ v := by
        refine lt_of_le_of_ne hmono ?_
        intro hEq
        have : u = v := by rw [← heu, ← hev, hEq]
        linarith
      have hmin : intervalMin e (farMap e s q₀ u) (farMap e s q₀ v) = u := by
        apply le_antisymm
        · have h := intervalMin_le_left e (farMap e s q₀ u) (farMap e s q₀ v)
          rwa [heu] at h
        · refine le_intervalMin e (farMap e s q₀ u) (farMap e s q₀ v) ?_
          intro r hr
          rw [Set.uIcc_of_le hmono] at hr
          rcases eq_or_lt_of_le hr.1 with hr_eq | hr_lt
          · rw [← hr_eq, heu]
          · have hlt_anc : ancestorTime e s u < r := by
              simpa [farMap, ite_eq_left hqs] using hr_lt
            exact (lt_apply_of_ancestorTime_lt (g := e) (t := s) (r := u) (v := r)
              hlt_anc (le_trans hr.2 hsv.le)).le
      dsimp only [codingDist]
      rw [heu, hev, hmin]
      ring
    · obtain ⟨heu, _, _, _⟩ := farMap_apply_of_gt h hsq hu
      obtain ⟨hev, _, _, _⟩ := farMap_apply_of_gt h hsq hv
      have hmono : farMap e s q₀ v ≤ farMap e s q₀ u := by
        let a_u := ancestorTime (reflectCode e) (unitInterval.symm s) u
        let a_v := ancestorTime (reflectCode e) (unitInterval.symm s) v
        have h' : a_u ≤ a_v := ancestorTime_mono (reflectCode e) huv
        have h'' : unitInterval.symm a_v ≤ unitInterval.symm a_u :=
          (unitInterval.symm_le_symm (i := a_v) (j := a_u)).mpr h'
        simpa [farMap, ite_eq_right (not_lt.mpr hsq.le), a_u, a_v] using h''
      have hlt : farMap e s q₀ v < farMap e s q₀ u := by
        refine lt_of_le_of_ne hmono ?_
        intro hEq
        have : v = u := by rw [← hev, ← heu, hEq]
        linarith
      have hmin : intervalMin e (farMap e s q₀ v) (farMap e s q₀ u) = u := by
        apply le_antisymm
        · have h := intervalMin_le_right e (farMap e s q₀ v) (farMap e s q₀ u)
          rwa [heu] at h
        · refine le_intervalMin e (farMap e s q₀ v) (farMap e s q₀ u) ?_
          intro r hr
          rw [Set.uIcc_of_le hmono] at hr
          rcases eq_or_lt_of_le hr.2 with hr_eq | hr_lt
          · rw [hr_eq, heu]
          · let a_u := ancestorTime (reflectCode e) (unitInterval.symm s) u
            let a_v := ancestorTime (reflectCode e) (unitInterval.symm s) v
            have hfar_u : farMap e s q₀ u = unitInterval.symm a_u := by
              unfold farMap
              rw [ite_eq_right (not_lt.mpr hsq.le)]
            have hfar_v : farMap e s q₀ v = unitInterval.symm a_v := by
              unfold farMap
              rw [ite_eq_right (not_lt.mpr hsq.le)]
            have hr_lt' : r < unitInterval.symm a_u := by
              simpa [hfar_u] using hr_lt
            have hlt_a_σr : a_u < unitInterval.symm r := by
              have h' : unitInterval.symm (unitInterval.symm a_u) <
                  unitInterval.symm r :=
                (unitInterval.symm_lt_symm (i := unitInterval.symm a_u) (j := r)).mpr hr_lt'
              simpa using h'
            have h_le_av : unitInterval.symm r ≤ a_v := by
              have h' : unitInterval.symm r ≤ unitInterval.symm (unitInterval.symm a_v) :=
                (unitInterval.symm_le_symm (i := r) (j := unitInterval.symm a_v)).mpr
                  (by simpa [hfar_v, a_v] using hr.1)
              simpa using h'
            have hσr_le : unitInterval.symm r ≤ unitInterval.symm s :=
              h_le_av.trans (ancestorTime_le _ _ _)
            have hgt := lt_apply_of_ancestorTime_lt (g := reflectCode e)
              (t := unitInterval.symm s) (r := u) (v := unitInterval.symm r)
              hlt_a_σr hσr_le
            change u < e (unitInterval.symm (unitInterval.symm r)) at hgt
            rw [unitInterval.symm_symm] at hgt
            exact hgt.le
      dsimp only [codingDist]
      rw [heu, hev, intervalMin_comm e (farMap e s q₀ u) (farMap e s q₀ v), hmin]
      ring
  · rw [codingDist_self, sub_self]

private lemma farMap_z_eq (h : IsLimitCode e z D) {t s0 q₀ : I}
    {sseq : ℕ → I} {μseq : ℕ → ℝ}
    (hsseq : Tendsto sseq atTop (𝓝 s0))
    (hμ0 : Tendsto μseq atTop (𝓝 0))
    (hfar : ∀ n, ¬ IsFarTime e z (z (sseq n) + μseq n) t (sseq n))
    (hmono : (∀ p ≤ s0, z s0 ≤ z p) ∨ (∀ p, s0 ≤ p → z s0 ≤ z p))
    (hq₀_mem : q₀ ∈ uIcc t s0) (hq₀_ne_s0 : q₀ ≠ s0)
    {v : ℝ} (hv : v ∈ Ioo (e q₀) (e s0)) :
    z (farMap e s0 q₀ v) = z s0 := by
  have hbetween_far : (t < farMap e s0 q₀ v ∧ farMap e s0 q₀ v < s0) ∨
      (s0 < farMap e s0 q₀ v ∧ farMap e s0 q₀ v < t) := by
    rcases lt_or_gt_of_ne hq₀_ne_s0 with hlt_qs | hlt_sq
    · obtain ⟨_, _, hf_q, hf_s⟩ := farMap_apply_of_lt h hlt_qs hv
      have ht_le_q₀ : t ≤ q₀ := by
        rcases Set.mem_uIcc.mp hq₀_mem with ⟨htq, _⟩ | ⟨hsq, _⟩
        · exact htq
        · have h1 : (q₀ : ℝ) < (s0 : ℝ) := hlt_qs
          have h2 : (s0 : ℝ) ≤ (q₀ : ℝ) := hsq
          linarith
      exact Or.inl ⟨lt_of_le_of_lt ht_le_q₀ hf_q, hf_s⟩
    · obtain ⟨_, _, hf_s, hf_q⟩ := farMap_apply_of_gt h hlt_sq hv
      have hq₀_le_t : q₀ ≤ t := by
        rcases Set.mem_uIcc.mp hq₀_mem with ⟨_, hq₀s⟩ | ⟨_, hq₀t⟩
        · have h1 : (s0 : ℝ) < (q₀ : ℝ) := hlt_sq
          have h2 : (q₀ : ℝ) ≤ (s0 : ℝ) := hq₀s
          linarith
        · exact hq₀t
      exact Or.inr ⟨hf_s, lt_of_lt_of_le hf_q hq₀_le_t⟩
  have hmin_far : ∀ p ∈ uIcc (farMap e s0 q₀ v) s0,
      e (farMap e s0 q₀ v) ≤ e p := by
    rcases lt_or_gt_of_ne hq₀_ne_s0 with hlt_qs | hlt_sq
    · obtain ⟨he, hmin, _, _⟩ := farMap_apply_of_lt h hlt_qs hv
      intro p hp
      have h := hmin p hp
      rw [he]
      exact h
    · obtain ⟨he, hmin, _, _⟩ := farMap_apply_of_gt h hlt_sq hv
      intro p hp
      have h := hmin p hp
      rw [he]
      exact h
  have hle : z (farMap e s0 q₀ v) ≤ z s0 :=
    z_le_of_min_between h hsseq hμ0 hfar hbetween_far hmin_far
  have hge : z s0 ≤ z (farMap e s0 q₀ v) :=
    z_le_of_min_between_rev h hmin_far hmono
  exact le_antisymm hle hge

private lemma isTreeArc_farMap (h : IsLimitCode e z D) {s q₀ : I} {a b : ℝ}
    (ha : a ∈ Ioo (e q₀) (e s)) (hb : b ∈ Ioo (e q₀) (e s)) :
    IsTreeArc e (farMap e s q₀) a b := by
  intro x hx y hy
  have hx' : x ∈ Ioo (e q₀) (e s) :=
    ⟨lt_of_lt_of_le ha.1 hx.1, lt_of_le_of_lt hx.2 hb.2⟩
  have hy' : y ∈ Ioo (e q₀) (e s) :=
    ⟨lt_of_lt_of_le ha.1 hy.1, lt_of_le_of_lt hy.2 hb.2⟩
  rcases le_total x y with hxy | hyx
  · rw [codingDist_farMap_of_le h hxy hx' hy', abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr hxy)]
  · rw [codingDist_comm, codingDist_farMap_of_le h hyx hy' hx',
      abs_of_nonneg (sub_nonneg.mpr hyx)]

/-- **Typical times are far from the geodesic to the least label.** Let `t` be a time that is not
an increase time of the labels. Then there is `μ > 0` such that `t` is far from the first time and
from the last time of each label at most `-u`, at the level `μ` above this label. -/
theorem IsLimitCode.exists_forall_isFarTime (h : IsLimitCode e z D) {t : I}
    (ht : ¬ IsIncreaseTime z t) {u : ℝ} (hu : 0 < u) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ s : I, z s ≤ -u → IsFirstTime z s ∨ IsLastTime z s →
      IsFarTime e z (z s + μ) t s := by
  classical
  by_contra hcon
  push Not at hcon
  have hstep : ∀ j : ℕ, ∃ s : I, z s ≤ -u ∧
      (IsFirstTime z s ∨ IsLastTime z s) ∧
      ¬ IsFarTime e z (z s + 1 / ((j : ℝ) + 1)) t s := by
    intro j
    exact hcon (1 / ((j : ℝ) + 1)) (by positivity)
  choose sj hlowj htypej hfarj using hstep
  obtain ⟨g, hg⟩ := Nat.exists_subseq_of_forall_mem_union
    (s := {j : ℕ | IsFirstTime z (sj j)}) (t := {j : ℕ | IsLastTime z (sj j)}) id
    (fun j => by
      rcases htypej j with hf | hl
      · exact Or.inl hf
      · exact Or.inr hl)
  obtain ⟨s0, φ, hφ, hslim⟩ := CompactSpace.tendsto_subseq (fun n => sj (g n))
  let sseq : ℕ → I := fun k => sj (g (φ k))
  have hsseq : Tendsto sseq atTop (𝓝 s0) := hslim
  have hlow : ∀ k, z (sseq k) ≤ -u := fun k => hlowj (g (φ k))
  have htype : (∀ k, IsFirstTime z (sseq k)) ∨ (∀ k, IsLastTime z (sseq k)) := by
    rcases hg with hF | hL
    · exact Or.inl (fun k => hF (φ k))
    · exact Or.inr (fun k => hL (φ k))
  have hgφ : Tendsto (fun k => g (φ k)) atTop atTop :=
    g.strictMono.tendsto_atTop.comp hφ.tendsto_atTop
  let μseq : ℕ → ℝ := fun k => 1 / (((g (φ k)) : ℝ) + 1)
  have hμpos : ∀ k, 0 < μseq k := fun k => by positivity
  have hμ0 : Tendsto μseq atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hgφ
  have hfar_seq : ∀ k, ¬ IsFarTime e z (z (sseq k) + μseq k) t (sseq k) :=
    fun k => hfarj (g (φ k))
  have hz_lim : Tendsto (fun k => z (sseq k)) atTop (𝓝 (z s0)) :=
    (z.continuous.tendsto s0).comp hsseq
  have hz_le : z s0 ≤ -u := le_of_tendsto hz_lim (Eventually.of_forall hlow)
  have hs0_neg : z s0 < 0 := lt_of_le_of_lt hz_le (neg_lt_zero.mpr hu)
  have hs0_ne_0 : s0 ≠ 0 := by
    intro hs0
    rw [hs0, h.label_zero] at hs0_neg
    exact lt_irrefl 0 hs0_neg
  have hs0_ne_1 : s0 ≠ 1 := by
    intro hs0
    rw [hs0, label_one_of_isLimitCode h] at hs0_neg
    exact lt_irrefl 0 hs0_neg
  have hinc_mono : IsIncreaseTime z s0 ∧
      ((∀ p ≤ s0, z s0 ≤ z p) ∨ (∀ p, s0 ≤ p → z s0 ≤ z p)) := by
    rcases htype with hF | hL
    · obtain ⟨hinc, hle⟩ := isIncreaseTime_and_le_of_firstTime_tendsto hsseq hF hs0_ne_0
      exact ⟨hinc, Or.inl hle⟩
    · obtain ⟨hinc, hge⟩ := isIncreaseTime_and_ge_of_lastTime_tendsto hsseq hL hs0_ne_1
      exact ⟨hinc, Or.inr hge⟩
  obtain ⟨hinc, hmono⟩ := hinc_mono
  have hs0_ne_t : s0 ≠ t := fun hEq => ht (hEq ▸ hinc)
  have hnot_e_inc : ¬ IsIncreaseTime e s0 :=
    fun he => h.not_isIncreaseTime s0 ⟨he, hinc⟩
  obtain ⟨q₀, hq₀_mem, hq₀_min⟩ := exists_intervalMin e t s0
  have hq₀_min' : ∀ p ∈ uIcc t s0, e q₀ ≤ e p := by
    intro p hp
    rw [← hq₀_min]
    exact intervalMin_le e t s0 hp
  have hq₀_le_es0 : e q₀ ≤ e s0 := hq₀_min' s0 Set.right_mem_uIcc
  have hy_lt : e q₀ < e s0 := by
    refine lt_of_le_of_ne hq₀_le_es0 ?_
    intro heq
    have heinc : IsIncreaseTime e s0 := by
      rcases lt_or_gt_of_ne hs0_ne_t with hlt | hgt
      · refine Or.inl ⟨t, hlt, ?_⟩
        intro r hr
        rw [← heq]
        have hmem : r ∈ uIcc t s0 := by
          rw [Set.uIcc_comm]
          exact Set.Icc_subset_uIcc (a := s0) (b := t) hr
        exact hq₀_min' r hmem
      · refine Or.inr ⟨t, hgt, ?_⟩
        intro r hr
        rw [← heq]
        exact hq₀_min' r (Set.Icc_subset_uIcc (a := t) (b := s0) hr)
    exact hnot_e_inc heinc
  have hq₀_ne_s0 : q₀ ≠ s0 := by
    intro hEq
    rw [hEq] at hy_lt
    exact lt_irrefl _ hy_lt
  let δ : ℝ := e s0 - e q₀
  have hδpos : 0 < δ := sub_pos.mpr hy_lt
  let a : ℝ := e q₀ + δ / 5
  let xp : ℝ := e q₀ + 2 * δ / 5
  let yp : ℝ := e q₀ + 3 * δ / 5
  let b : ℝ := e q₀ + 4 * δ / 5
  have ha_mem : a ∈ Ioo (e q₀) (e s0) := by
    constructor <;> dsimp [a, δ] <;> linarith
  have hb_mem : b ∈ Ioo (e q₀) (e s0) := by
    constructor <;> dsimp [b, δ] <;> linarith
  have hxp_mem : xp ∈ Ioo (e q₀) (e s0) := by
    constructor <;> dsimp [xp, δ] <;> linarith
  have hyp_mem : yp ∈ Ioo (e q₀) (e s0) := by
    constructor <;> dsimp [yp, δ] <;> linarith
  have ha_lt_xp : a < xp := by dsimp [a, xp]; linarith
  have hxp_lt_yp : xp < yp := by dsimp [xp, yp]; linarith
  have hyp_lt_b : yp < b := by dsimp [yp, b]; linarith
  have harc : IsTreeArc e (farMap e s0 q₀) a b :=
    isTreeArc_farMap h ha_mem hb_mem
  have hz_xp : z (farMap e s0 q₀ xp) = z s0 :=
    farMap_z_eq h hsseq hμ0 hfar_seq hmono hq₀_mem hq₀_ne_s0 hxp_mem
  have hz_yp : z (farMap e s0 q₀ yp) = z s0 :=
    farMap_z_eq h hsseq hμ0 hfar_seq hmono hq₀_mem hq₀_ne_s0 hyp_mem
  obtain ⟨w, hw_mem, hw_lt⟩ := h.arc_exists_lt (farMap e s0 q₀) a b harc
    xp yp ha_lt_xp hxp_lt_yp hyp_lt_b (hz_xp.trans hz_yp.symm)
  have hw_mem_Ioo : w ∈ Ioo (e q₀) (e s0) := by
    constructor
    · linarith [hw_mem.1, ha_mem.1]
    · linarith [hw_mem.2, hb_mem.2]
  have hz_w : z (farMap e s0 q₀ w) = z s0 :=
    farMap_z_eq h hsseq hμ0 hfar_seq hmono hq₀_mem hq₀_ne_s0 hw_mem_Ioo
  rw [hz_w, hz_xp] at hw_lt
  exact lt_irrefl _ hw_lt

/-- In a limit of the rescaled contour, labels and distances of uniform trees, almost no time is
an increase time of the labels. -/
theorem IsScaledTripleLimit.ae_ae_not_isIncreaseTime
    {π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))}
    (h : IsScaledTripleLimit π) :
    ∀ᵐ x ∂(π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))),
      ∀ᵐ t ∂(volume : Measure I), ¬ IsIncreaseTime x.2.1 t := by
  let μ : Measure TripleCode := (π : Measure TripleCode)
  have hP : ∀ᵐ y ∂μ, ¬ IsIncreaseTime y.2.1 0 ∧ ¬ IsIncreaseTime y.2.1 1 := by
    filter_upwards [h.ae_isLimitCode] with y hy
    exact not_isIncreaseTime_zero_one_of_isLimitCode hy
  have hR := h.ae_rerootTriple_apply
  have hnot : ∀ u : I, u ∈ Ioo (0 : I) 1 → ∀ᵐ x ∂μ, ¬ IsIncreaseTime x.2.1 u := by
    intro u hu
    have hu_pos : (0 : ℝ) < (u : ℝ) := hu.1
    have hu_lt1 : (u : ℝ) < 1 := hu.2
    have hmap : μ.map (rerootTriple u) = μ := by
      exact congrArg ProbabilityMeasure.toMeasure (h.map_rerootTriple u)
    have hcont : Continuous (rerootTriple u) :=
      continuous_rerootTriple.comp (continuous_const.prodMk continuous_id)
    have hP' : ∀ᵐ y ∂μ.map (rerootTriple u),
        ¬ IsIncreaseTime y.2.1 0 ∧ ¬ IsIncreaseTime y.2.1 1 := by
      rw [hmap]
      exact hP
    have hP'' : ∀ᵐ x ∂μ,
        ¬ IsIncreaseTime (rerootTriple u x).2.1 0 ∧
          ¬ IsIncreaseTime (rerootTriple u x).2.1 1 :=
      ae_of_ae_map hcont.measurable.aemeasurable hP'
    filter_upwards [hP'', hR] with x hPx hRx
    let z' : C(I, ℝ) := (rerootTriple u x).2.1
    have hz' : ∀ s : I, z' s = x.2.1 (circularShift u s) - x.2.1 u :=
      fun s => (hRx u s 0).2.1
    intro hinc
    rcases hinc with ⟨v, huv, hv⟩ | ⟨v, hvu, hv⟩
    · -- The labels increase immediately to the right of `u`.
      have huv' : (u : ℝ) < (v : ℝ) := huv
      have hz'0 : z' 0 = 0 := by
        rw [hz' 0, circularShift_zero_of_mem_Ioo hu]
        ring
      let δ : ℝ := min (1 - (u : ℝ)) ((v : ℝ) - (u : ℝ)) / 2
      have hδ : 0 < δ := by
        apply div_pos _ (by norm_num)
        exact lt_min (by linarith [hu_lt1]) (by linarith [huv'])
      let w : I := ⟨δ, by
        constructor
        · exact hδ.le
        · have hle : min (1 - (u : ℝ)) ((v : ℝ) - (u : ℝ)) ≤ 1 - (u : ℝ) :=
            min_le_left _ _
          change min (1 - (u : ℝ)) ((v : ℝ) - (u : ℝ)) / 2 ≤ 1
          linarith [hu_pos]⟩
      have hw0 : (0 : I) < w := by
        change (0 : ℝ) < δ
        exact hδ
      have hle : ∀ s ∈ Icc (0 : I) w, z' 0 ≤ z' s := by
        intro s hs
        rw [Set.mem_Icc] at hs
        have hu0 : (0 : ℝ) ≤ (u : ℝ) := hu_pos.le
        have hlt1 : (u : ℝ) + (s : ℝ) < 1 := by
          have hle1 : min (1 - (u : ℝ)) ((v : ℝ) - (u : ℝ)) ≤ 1 - (u : ℝ) :=
            min_le_left _ _
          have hs' : (s : ℝ) ≤ δ := hs.2
          change (s : ℝ) ≤ min (1 - (u : ℝ)) ((v : ℝ) - (u : ℝ)) / 2 at hs'
          linarith
        have hltv : (u : ℝ) + (s : ℝ) < (v : ℝ) := by
          have hle2 : min (1 - (u : ℝ)) ((v : ℝ) - (u : ℝ)) ≤ (v : ℝ) - (u : ℝ) :=
            min_le_right _ _
          have hs' : (s : ℝ) ≤ δ := hs.2
          change (s : ℝ) ≤ min (1 - (u : ℝ)) ((v : ℝ) - (u : ℝ)) / 2 at hs'
          have hδmin : 0 < min (1 - (u : ℝ)) ((v : ℝ) - (u : ℝ)) := by
            have h := hδ
            change 0 < min (1 - (u : ℝ)) ((v : ℝ) - (u : ℝ)) / 2 at h
            linarith
          linarith
        have hge0 : 0 ≤ (u : ℝ) + (s : ℝ) := by
          have hs0 : (0 : ℝ) ≤ (s : ℝ) := hs.1
          linarith
        have hval := circularShift_eq_add hge0 hlt1
        let p : I := ⟨(u : ℝ) + (s : ℝ), hge0, hlt1.le⟩
        have hp_eq : circularShift u s = p := Subtype.ext hval
        have hp_mem : p ∈ Icc u v := by
          constructor
          · change (u : ℝ) ≤ (u : ℝ) + (s : ℝ)
            have hs0 : (0 : ℝ) ≤ (s : ℝ) := hs.1
            linarith
          · change (u : ℝ) + (s : ℝ) ≤ (v : ℝ)
            exact hltv.le
        rw [hz'0, hz' s, hp_eq]
        change 0 ≤ x.2.1 p - x.2.1 u
        linarith [hv p hp_mem]
      exact hPx.1 (Or.inl ⟨w, hw0, hle⟩)
    · -- The labels increase immediately to the left of `u`.
      have hvu' : (v : ℝ) < (u : ℝ) := hvu
      have hz'1 : z' 1 = 0 := by
        rw [hz' 1, circularShift_one_of_mem_Ioo hu]
        ring
      let δ : ℝ := min ((u : ℝ) - (v : ℝ)) (u : ℝ) / 2
      have hδ : 0 < δ := by
        apply div_pos _ (by norm_num)
        exact lt_min (by linarith [hvu']) hu_pos
      have hδu : δ < (u : ℝ) := by
        have hle : min ((u : ℝ) - (v : ℝ)) (u : ℝ) ≤ (u : ℝ) := min_le_right _ _
        change min ((u : ℝ) - (v : ℝ)) (u : ℝ) / 2 < (u : ℝ)
        linarith [hu_pos]
      have hδv : δ < (u : ℝ) - (v : ℝ) := by
        have hle : min ((u : ℝ) - (v : ℝ)) (u : ℝ) ≤ (u : ℝ) - (v : ℝ) :=
          min_le_left _ _
        change min ((u : ℝ) - (v : ℝ)) (u : ℝ) / 2 < (u : ℝ) - (v : ℝ)
        linarith [hvu']
      let w : I := ⟨1 - δ, by
        constructor
        · linarith [hδu, hu_lt1]
        · linarith [hδ]⟩
      have hw1 : w < 1 := by
        change 1 - δ < (1 : ℝ)
        linarith
      have hle : ∀ s ∈ Icc w (1 : I), z' 1 ≤ z' s := by
        intro s hs
        rw [Set.mem_Icc] at hs
        have hs_lo : 1 - δ ≤ (s : ℝ) := hs.1
        have hs_hi : (s : ℝ) ≤ 1 := hs.2
        have h1le : 1 ≤ (u : ℝ) + (s : ℝ) := by
          linarith [hδu]
        have hlt2 : (u : ℝ) + (s : ℝ) < 2 := by
          linarith [hu_lt1]
        have hval := circularShift_eq_add_sub_one h1le hlt2
        let p : I := ⟨(u : ℝ) + (s : ℝ) - 1, by
          constructor
          · linarith
          · linarith [hu_lt1]⟩
        have hp_eq : circularShift u s = p := Subtype.ext hval
        have hp_mem : p ∈ Icc v u := by
          constructor
          · change (v : ℝ) ≤ (u : ℝ) + (s : ℝ) - 1
            linarith [hδv]
          · change (u : ℝ) + (s : ℝ) - 1 ≤ (u : ℝ)
            linarith
        rw [hz'1, hz' s, hp_eq]
        change 0 ≤ x.2.1 p - x.2.1 u
        linarith [hv p hp_mem]
      exact hPx.2 (Or.inr ⟨w, hw1, hle⟩)
  let S : Set (TripleCode × I) := {p | IsIncreaseTime p.1.2.1 p.2}
  have hS : MeasurableSet S := measurableSet_isIncreaseTime
  have hprod : μ.prod (volume : Measure I) S = 0 := by
    rw [Measure.prod_apply_symm hS]
    have hzero : (fun t : I => μ ((fun x => (x, t)) ⁻¹' S)) =ᵐ[volume] 0 := by
      filter_upwards [ae_mem_Ioo_volume] with t ht
      have hae : ∀ᵐ x ∂μ, ¬ IsIncreaseTime x.2.1 t := hnot t ht
      change μ {x : TripleCode | IsIncreaseTime x.2.1 t} = 0
      have hnull := MeasureTheory.ae_iff.mp hae
      simpa only [not_not] using hnull
    exact MeasureTheory.lintegral_eq_zero_of_ae_eq_zero hzero
  have hprod' : ∀ᵐ z ∂(μ.prod (volume : Measure I)), ¬ IsIncreaseTime z.1.2.1 z.2 := by
    rw [MeasureTheory.ae_iff]
    simpa only [S, not_not] using hprod
  have hae := (MeasureTheory.Measure.ae_prod_iff_ae_ae (μ := μ)
    (ν := (volume : Measure I)) (p := fun z : TripleCode × I =>
      ¬ IsIncreaseTime z.1.2.1 z.2) hS.compl).mp hprod'
  simpa [μ] using hae

end BrownianMap

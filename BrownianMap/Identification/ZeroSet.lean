/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Geometry.TreePath
public import BrownianMap.Identification.LimitCode

/-!
# Points at distance zero for a limit code

For a limit code with ball volumes of order at most `ε ^ (7 / 2)`, two times at limit distance
zero that do not code the same tree point are each visited once, and the labels are at least that
of the first time on one of the two arcs between them.
-/

@[expose] public section

open Filter MeasureTheory Set Topology BGW.ContinuumTrees.Coding
open scoped unitInterval

namespace BrownianMap

private lemma IsLimitCode.D_symm {e z : C(I, ℝ)} {D : C(I × I, ℝ)} (h : IsLimitCode e z D)
    (a b : I) : D (a, b) = D (b, a) := h.isPseudoDist.symm a b

private lemma IsLimitCode.D_eq_of_eq_zero {e z : C(I, ℝ)} {D : C(I × I, ℝ)} (h : IsLimitCode e z D)
    {a b : I} (hab : D (a, b) = 0) (u : I) : D (a, u) = D (b, u) := by
  have h1 := h.isPseudoDist.triangle a b u
  have h2 := h.isPseudoDist.triangle b a u
  rw [hab] at h1
  rw [h.isPseudoDist.symm b a, hab, zero_add] at h2
  linarith

private lemma IsLimitCode.z_eq_of_eq_zero {e z : C(I, ℝ)} {D : C(I × I, ℝ)} (h : IsLimitCode e z D)
    {a b : I} (hab : D (a, b) = 0) : z a = z b := by
  have hle := h.abs_sub_le a b
  rw [hab] at hle
  have h0 : |z a - z b| = 0 := le_antisymm hle (abs_nonneg _)
  linarith [abs_eq_zero.mp h0]

private lemma IsLimitCode.z_eq_of_codingDist_eq_zero {e z : C(I, ℝ)} {D : C(I × I, ℝ)}
    (h : IsLimitCode e z D) {a b : I} (hab : codingDist e a b = 0) : z a = z b :=
  h.z_eq_of_eq_zero (h.eq_zero_of_codingDist a b hab)

private lemma IsLimitCode.D_ne_zero_of_z_ne {e z : C(I, ℝ)} {D : C(I × I, ℝ)}
    (h : IsLimitCode e z D) {a b : I} (hab : z a ≠ z b) : D (a, b) ≠ 0 := by
  intro h0
  exact hab (h.z_eq_of_eq_zero h0)

private lemma IsLimitCode.le_z_of_mem_path {e z : C(I, ℝ)} {D : C(I × I, ℝ)}
    (h : IsLimitCode e z D) {a b w : I} (hD : D (a, b) = 0)
    (hw : codingDist e a w + codingDist e w b = codingDist e a b) : z a ≤ z w := by
  have hz : z a = z b := h.z_eq_of_eq_zero hD
  have hsub := h.sub_le a w b hw
  rw [hD] at hsub
  linarith

private lemma codingDist_eq_zero_of_mem_path_of_eq_dist {e : C(I, ℝ)} {p q w v : I}
    (hw : codingDist e p w + codingDist e w q = codingDist e p q)
    (hv : codingDist e p v + codingDist e v q = codingDist e p q)
    (heq : codingDist e p w = codingDist e p v) : codingDist e w v = 0 := by
  rcases codingDist_add_eq_or_of_mem (e := e) hw hv with h | h
  · have : codingDist e v w = 0 := by linarith
    rwa [codingDist_comm e w v]
  · have hwq : codingDist e w q = codingDist e p q - codingDist e p w := by linarith
    have hvq : codingDist e v q = codingDist e p q - codingDist e p v := by linarith
    have : codingDist e v q = codingDist e w q := by rw [hwq, hvq, heq]
    linarith

private lemma codingDist_eq_of_codingDist_zero_left {e : C(I, ℝ)} {a a' b : I}
    (ha : codingDist e a a' = 0) : codingDist e a b = codingDist e a' b := by
  have h1 := codingDist_triangle e a a' b
  have h2 := codingDist_triangle e a' a b
  rw [ha, zero_add] at h1
  rw [codingDist_comm e a' a, ha, zero_add] at h2
  linarith

private lemma codingDist_eq_of_codingDist_zero_right {e : C(I, ℝ)} {a b b' : I}
    (hb : codingDist e b b' = 0) : codingDist e a b = codingDist e a b' := by
  have h1 := codingDist_triangle e a b b'
  have h2 := codingDist_triangle e a b' b
  rw [hb, add_zero] at h1
  rw [codingDist_comm e b' b, hb, add_zero] at h2
  linarith

private lemma codingDist_eq_zero_of_two_zero {e : C(I, ℝ)} {s a b : I}
    (ha : codingDist e s a = 0) (hb : codingDist e s b = 0) : codingDist e a b = 0 := by
  have h := codingDist_triangle e a s b
  rw [codingDist_comm e a s, ha, hb, zero_add] at h
  exact le_antisymm h (codingDist_nonneg e a b)

private lemma height_eq_and_le_of_codingDist_eq_zero {e : C(I, ℝ)} {a b : I}
    (hab : codingDist e a b = 0) :
    e a = e b ∧ ∀ u ∈ uIcc a b, e a ≤ e u := by
  have hl := intervalMin_le_left e a b
  have hr := intervalMin_le_right e a b
  have heq : e a + e b - 2 * intervalMin e a b = 0 := hab
  have hae : e a = intervalMin e a b := by linarith
  have hbe : e b = intervalMin e a b := by linarith
  refine ⟨by linarith, fun u hu => ?_⟩
  rw [hae]
  exact intervalMin_le e a b hu

private lemma isIncreaseTime_of_codingDist_eq_zero {e : C(I, ℝ)} {a b : I}
    (hab : codingDist e a b = 0) (hne : a ≠ b) :
    IsIncreaseTime e a ∧ IsIncreaseTime e b := by
  obtain ⟨heq, hle⟩ := height_eq_and_le_of_codingDist_eq_zero hab
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · constructor
    · refine Or.inl ⟨b, hlt, fun u hu => ?_⟩
      exact hle u (by rw [Set.uIcc_of_le hlt.le]; exact hu)
    · refine Or.inr ⟨a, hlt, fun u hu => ?_⟩
      rw [← heq]
      exact hle u (by rw [Set.uIcc_of_le hlt.le]; exact hu)
  · constructor
    · refine Or.inr ⟨b, hgt, fun u hu => ?_⟩
      have hu' : u ∈ uIcc a b := by rw [Set.uIcc_comm, Set.uIcc_of_le hgt.le]; exact hu
      exact hle u hu'
    · refine Or.inl ⟨a, hgt, fun u hu => ?_⟩
      rw [← heq]
      have hu' : u ∈ uIcc a b := by rw [Set.uIcc_comm, Set.uIcc_of_le hgt.le]; exact hu
      exact hle u hu'

private lemma IsLimitCode.exists_z_lt_of_eq_zero {e z : C(I, ℝ)} {D : C(I × I, ℝ)}
    (h : IsLimitCode e z D) {s t : I} (hst : D (s, t) = 0)
    (hne : codingDist e s t ≠ 0) : ∃ u, z u < z s := by
  obtain ⟨t₀, ht₀, hmin, hleaf⟩ := h.exists_forall_lt
  refine ⟨t₀, ?_⟩
  have hzst : z s = z t := h.z_eq_of_eq_zero hst
  by_contra hnot
  have hle : z t₀ ≤ z s := by
    by_cases hs : s = t₀
    · rw [hs]
    · exact le_of_lt (hmin s hs)
  have heq : z t₀ = z s := le_antisymm hle (le_of_not_gt hnot)
  have ht : t = t₀ := by
    by_contra htne
    have := hmin t htne
    linarith
  have hs : s = t₀ := by
    by_contra hsne
    have := hmin s hsne
    linarith
  have hst0 : s = t := by rw [hs, ht]
  exact hne (by rw [hst0, codingDist_self])

private lemma codingDist_eq_zero_of_mem_C {e : C(I, ℝ)} {r p c v : I}
    (hc : codingDist e r c + codingDist e c p = codingDist e r p)
    (hv : codingDist e r v < codingDist e r c + codingDist e c v) :
    codingDist e v c + codingDist e c p = codingDist e v p := by
  rcases codingDist_add_eq_or (e := e) hc v with h | h
  · exfalso
    rw [codingDist_comm e v c, codingDist_comm e c r, codingDist_comm e v r] at h
    linarith
  · exact h

private lemma mem_Ioo_of_mem_C {e : C(I, ℝ)} {p q r c v : I}
    (hr : p < r ∧ r < q)
    (hc_pq : codingDist e p c + codingDist e c q = codingDist e p q)
    (hc_rp : codingDist e r c + codingDist e c p = codingDist e r p)
    (hc_rq : codingDist e r c + codingDist e c q = codingDist e r q)
    (hv : codingDist e r v < codingDist e r c + codingDist e c v) :
    p < v ∧ v < q := by
  by_contra hnot
  rw [not_and_or, not_lt, not_lt] at hnot
  have hvp : codingDist e v c + codingDist e c p = codingDist e v p :=
    codingDist_eq_zero_of_mem_C hc_rp hv
  have hvq : codingDist e v c + codingDist e c q = codingDist e v q :=
    codingDist_eq_zero_of_mem_C hc_rq hv
  have hsep := codingDist_eq_add_add_of_separated (e := e) (p := p) (q := q) (v := r)
    (v' := v) (y := c) (y' := c) hr.1.le hr.2.le hnot hc_pq hc_rp hc_rq hc_pq hvp hvq
  rw [codingDist_self, add_zero] at hsep
  linarith

private lemma le_or_le_of_not_mem_Icc {p q r' : I} (hr' : r' ∉ Icc p q) :
    r' ≤ p ∨ q ≤ r' := by
  rw [mem_Icc, not_and_or, not_le, not_le] at hr'
  rcases hr' with h | h
  · exact Or.inl h.le
  · exact Or.inr h.le

private lemma not_mem_Icc_of_mem_C' {e : C(I, ℝ)} {p q r' c' v' : I}
    (hr' : r' ∉ Icc p q)
    (hc'_pq : codingDist e p c' + codingDist e c' q = codingDist e p q)
    (hc'_r'p : codingDist e r' c' + codingDist e c' p = codingDist e r' p)
    (hc'_r'q : codingDist e r' c' + codingDist e c' q = codingDist e r' q)
    (hv' : codingDist e r' v' < codingDist e r' c' + codingDist e c' v') :
    v' ∉ Icc p q := by
  intro hmem
  have hv'p : codingDist e v' c' + codingDist e c' p = codingDist e v' p :=
    codingDist_eq_zero_of_mem_C hc'_r'p hv'
  have hv'q : codingDist e v' c' + codingDist e c' q = codingDist e v' q :=
    codingDist_eq_zero_of_mem_C hc'_r'q hv'
  have hout : r' ≤ p ∨ q ≤ r' := le_or_le_of_not_mem_Icc hr'
  have hsep := codingDist_eq_add_add_of_separated (e := e) (p := p) (q := q) (v := v')
    (v' := r') (y := c') (y' := c') hmem.1 hmem.2 hout hc'_pq hv'p hv'q hc'_pq
      hc'_r'p hc'_r'q
  rw [codingDist_self, add_zero] at hsep
  rw [codingDist_comm e v' r', codingDist_comm e v' c', codingDist_comm e c' r'] at hsep
  linarith

private lemma mem_path_of_mem_C_and_mem_C' {e : C(I, ℝ)}
    {p q r r' c c' v v' w : I}
    (hr : p < r ∧ r < q) (hr' : r' ∉ Icc p q)
    (hc_pq : codingDist e p c + codingDist e c q = codingDist e p q)
    (hc_rp : codingDist e r c + codingDist e c p = codingDist e r p)
    (hc_rq : codingDist e r c + codingDist e c q = codingDist e r q)
    (hc'_pq : codingDist e p c' + codingDist e c' q = codingDist e p q)
    (hc'_r'p : codingDist e r' c' + codingDist e c' p = codingDist e r' p)
    (hc'_r'q : codingDist e r' c' + codingDist e c' q = codingDist e r' q)
    (hv : codingDist e r v < codingDist e r c + codingDist e c v)
    (hv' : codingDist e r' v' < codingDist e r' c' + codingDist e c' v')
    (hw : codingDist e v w + codingDist e w v' = codingDist e v v') :
    (codingDist e c w + codingDist e w v = codingDist e c v) ∨
      (codingDist e c' w + codingDist e w v' = codingDist e c' v') ∨
      (codingDist e c w + codingDist e w c' = codingDist e c c') := by
  obtain ⟨hpv, hvq⟩ := mem_Ioo_of_mem_C hr hc_pq hc_rp hc_rq hv
  have hv'_out : v' ∉ Icc p q :=
    not_mem_Icc_of_mem_C' hr' hc'_pq hc'_r'p hc'_r'q hv'
  have hout : v' ≤ p ∨ q ≤ v' := le_or_le_of_not_mem_Icc hv'_out
  have hvc_p : codingDist e v c + codingDist e c p = codingDist e v p :=
    codingDist_eq_zero_of_mem_C hc_rp hv
  have hvc_q : codingDist e v c + codingDist e c q = codingDist e v q :=
    codingDist_eq_zero_of_mem_C hc_rq hv
  have hv'c'_p : codingDist e v' c' + codingDist e c' p = codingDist e v' p :=
    codingDist_eq_zero_of_mem_C hc'_r'p hv'
  have hv'c'_q : codingDist e v' c' + codingDist e c' q = codingDist e v' q :=
    codingDist_eq_zero_of_mem_C hc'_r'q hv'
  have hsep := codingDist_eq_add_add_of_separated (e := e) (p := p) (q := q) (v := v)
    (v' := v') (y := c) (y' := c') hpv.le hvq.le hout hc_pq hvc_p hvc_q hc'_pq
      hv'c'_p hv'c'_q
  have htri1 := codingDist_triangle e v c v'
  have htri2 := codingDist_triangle e c c' v'
  have hc_vv' : codingDist e v c + codingDist e c v' = codingDist e v v' := by linarith
  have hc_cv' : codingDist e c c' + codingDist e c' v' = codingDist e c v' := by linarith
  rcases codingDist_add_eq_or_of_mem (e := e) (p := v) (q := v') (y := c) (w := w)
      hc_vv' hw with h | h
  · left
    rw [codingDist_comm e v w, codingDist_comm e w c, codingDist_comm e v c, add_comm] at h
    exact h
  · rcases codingDist_add_eq_or_of_mem (e := e) (p := c) (q := v') (y := c') (w := w)
        hc_cv' h with h2 | h2
    · right; right; exact h2
    · right; left; exact h2

private lemma dist_I_eq_abs (a b : I) : dist a b = |(a : ℝ) - (b : ℝ)| := by
  rw [Subtype.dist_eq, Real.dist_eq]

private lemma dist_le_of_mem_uIcc {a v r : I} (hr : r ∈ uIcc a v) : dist r a ≤ dist v a := by
  rw [dist_I_eq_abs, dist_I_eq_abs]
  rcases le_total a v with hav | hva
  · rw [Set.uIcc_of_le hav, Set.mem_Icc] at hr
    rw [abs_of_nonneg (sub_nonneg.mpr (show (a : ℝ) ≤ (r : ℝ) from hr.1)),
      abs_of_nonneg (sub_nonneg.mpr (show (a : ℝ) ≤ (v : ℝ) from hav))]
    exact sub_le_sub_right (show (r : ℝ) ≤ (v : ℝ) from hr.2) (a : ℝ)
  · rw [Set.uIcc_comm, Set.uIcc_of_le hva, Set.mem_Icc] at hr
    rw [abs_of_nonpos (sub_nonpos.mpr (show (r : ℝ) ≤ (a : ℝ) from hr.2)),
      abs_of_nonpos (sub_nonpos.mpr (show (v : ℝ) ≤ (a : ℝ) from hva)), neg_sub, neg_sub]
    exact sub_le_sub_left (show (v : ℝ) ≤ (r : ℝ) from hr.1) (a : ℝ)

private lemma exists_between_dist_lt {a u : I} (hua : a < u) {η : ℝ} (hη : 0 < η) :
    ∃ v : I, a < v ∧ v < u ∧ dist v a < η := by
  set ε := min (η / 2) (((u : ℝ) - (a : ℝ)) / 2) with hε
  have hεpos : 0 < ε := lt_min (half_pos hη) (half_pos (sub_pos.mpr hua))
  have hεη : ε < η := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hη)
  have hεu : ε < (u : ℝ) - (a : ℝ) :=
    lt_of_le_of_lt (min_le_right _ _) (half_lt_self (sub_pos.mpr hua))
  let v : I := ⟨(a : ℝ) + ε, ⟨by linarith [a.property.1],
    by linarith [a.property.2, u.property.2, hεu]⟩⟩
  have hav : a < v := by
    show (a : ℝ) < (a : ℝ) + ε
    linarith
  have hvu : v < u := by
    show (a : ℝ) + ε < (u : ℝ)
    linarith
  have hdist : dist v a < η := by
    rw [dist_I_eq_abs]
    have hv : (v : ℝ) - (a : ℝ) = ε := by dsimp [v]; ring
    rw [hv, abs_of_pos hεpos]
    exact hεη
  exact ⟨v, hav, hvu, hdist⟩

private lemma exists_between_dist_lt_left {u a : I} (hua : u < a) {η : ℝ} (hη : 0 < η) :
    ∃ v : I, u < v ∧ v < a ∧ dist v a < η := by
  set ε := min (η / 2) (((a : ℝ) - (u : ℝ)) / 2) with hε
  have hεpos : 0 < ε := lt_min (half_pos hη) (half_pos (sub_pos.mpr hua))
  have hεη : ε < η := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hη)
  have hεu : ε < (a : ℝ) - (u : ℝ) :=
    lt_of_le_of_lt (min_le_right _ _) (half_lt_self (sub_pos.mpr hua))
  let v : I := ⟨(a : ℝ) - ε, ⟨by linarith [u.property.1, hεu],
    by linarith [a.property.2, hεpos]⟩⟩
  have hua' : u < v := by
    show (u : ℝ) < (a : ℝ) - ε
    linarith
  have hva : v < a := by
    show (a : ℝ) - ε < (a : ℝ)
    linarith
  have hdist : dist v a < η := by
    rw [dist_I_eq_abs]
    have hv : (v : ℝ) - (a : ℝ) = -ε := by dsimp [v]; ring
    rw [hv, abs_neg, abs_of_pos hεpos]
    exact hεη
  exact ⟨v, hua', hva, hdist⟩

private lemma not_isIncreaseTime_of_e {e z : C(I, ℝ)} {D : C(I × I, ℝ)}
    (h : IsLimitCode e z D) {a : I} (ha : IsIncreaseTime e a) : ¬ IsIncreaseTime z a :=
  fun hz => h.not_isIncreaseTime a ⟨ha, hz⟩

private lemma exists_right_lt_of_not_isIncreaseTime {f : C(I, ℝ)} {a : I}
    (h : ¬ IsIncreaseTime f a) {u : I} (hua : a < u) :
    ∃ r, a < r ∧ r < u ∧ f r < f a := by
  obtain ⟨v, hav, hvu⟩ := exists_between hua
  have hex : ∃ s ∈ Icc a v, f s < f a := by
    by_contra hcon
    have hall : ∀ s ∈ Icc a v, f a ≤ f s := fun s hs =>
      le_of_not_gt (fun hlt => hcon ⟨s, hs, hlt⟩)
    exact h (Or.inl ⟨v, hav, hall⟩)
  obtain ⟨s, hs, hlt⟩ := hex
  have has : a < s := lt_of_le_of_ne hs.1 (fun heq => by rw [heq] at hlt; exact lt_irrefl _ hlt)
  exact ⟨s, has, lt_of_le_of_lt hs.2 hvu, hlt⟩

private lemma exists_left_lt_of_not_isIncreaseTime {f : C(I, ℝ)} {a : I}
    (h : ¬ IsIncreaseTime f a) {u : I} (hua : u < a) :
    ∃ r, u < r ∧ r < a ∧ f r < f a := by
  obtain ⟨v, huv, hva⟩ := exists_between hua
  have hex : ∃ s ∈ Icc v a, f s < f a := by
    by_contra hcon
    have hall : ∀ s ∈ Icc v a, f a ≤ f s := fun s hs =>
      le_of_not_gt (fun hlt => hcon ⟨s, hs, hlt⟩)
    exact h (Or.inr ⟨v, hva, hall⟩)
  obtain ⟨s, hs, hlt⟩ := hex
  have hsa : s < a := lt_of_le_of_ne hs.2 (fun heq => by rw [heq] at hlt; exact lt_irrefl _ hlt)
  exact ⟨s, lt_of_lt_of_le huv hs.1, hsa, hlt⟩

private lemma continuous_codingDist_left (e : C(I, ℝ)) (a : I) :
    Continuous (fun v : I => codingDist e a v) :=
  (continuous_codingDist e).comp (continuous_const.prodMk continuous_id)

private lemma exists_right_close_of_isIncreaseTime {e z : C(I, ℝ)} {D : C(I × I, ℝ)}
    (h : IsLimitCode e z D) {a : I} (ha : IsIncreaseTime e a)
    {δ : ℝ} (hδ : 0 < δ) {u : I} (hua : a < u) :
    ∃ r, a < r ∧ r < u ∧ z r < z a ∧ codingDist e a r < δ := by
  have hz : ¬ IsIncreaseTime z a := not_isIncreaseTime_of_e h ha
  have hcont : ContinuousAt (fun v : I => codingDist e a v) a :=
    (continuous_codingDist_left e a).continuousAt
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨η, hηpos, hη⟩ := hcont δ hδ
  obtain ⟨v, hav, hvu, hvη⟩ := exists_between_dist_lt hua hηpos
  obtain ⟨r, har, hrv, hzr⟩ := exists_right_lt_of_not_isIncreaseTime hz hav
  refine ⟨r, har, lt_trans hrv hvu, hzr, ?_⟩
  have hr_mem : r ∈ uIcc a v := by
    rw [Set.uIcc_of_le hav.le]
    exact ⟨har.le, hrv.le⟩
  have hdr : dist r a ≤ dist v a := dist_le_of_mem_uIcc hr_mem
  have hdist := hη (lt_of_le_of_lt hdr hvη)
  simpa [Real.dist_eq, codingDist_self, abs_of_nonneg (codingDist_nonneg e a r)] using hdist

private lemma exists_left_close_of_isIncreaseTime {e z : C(I, ℝ)} {D : C(I × I, ℝ)}
    (h : IsLimitCode e z D) {a : I} (ha : IsIncreaseTime e a)
    {δ : ℝ} (hδ : 0 < δ) {u : I} (hua : u < a) :
    ∃ r, u < r ∧ r < a ∧ z r < z a ∧ codingDist e a r < δ := by
  have hz : ¬ IsIncreaseTime z a := not_isIncreaseTime_of_e h ha
  have hcont : ContinuousAt (fun v : I => codingDist e a v) a :=
    (continuous_codingDist_left e a).continuousAt
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨η, hηpos, hη⟩ := hcont δ hδ
  obtain ⟨v, huv, hva, hvη⟩ := exists_between_dist_lt_left hua hηpos
  obtain ⟨r, hvr, hra, hzr⟩ := exists_left_lt_of_not_isIncreaseTime hz hva
  refine ⟨r, lt_trans huv hvr, hra, hzr, ?_⟩
  have hr_mem : r ∈ uIcc a v := by
    rw [Set.uIcc_comm, Set.uIcc_of_le hva.le]
    exact ⟨hvr.le, hra.le⟩
  have hdr : dist r a ≤ dist v a := dist_le_of_mem_uIcc hr_mem
  have hdist := hη (lt_of_le_of_lt hdr hvη)
  simpa [Real.dist_eq, codingDist_self, abs_of_nonneg (codingDist_nonneg e a r)] using hdist

private lemma treeArc_mem_path {e : C(I, ℝ)} (h0 : e 0 = 0) (he : ∀ t, 0 ≤ e t)
    (s t : I) {x : ℝ} (hx : x ∈ Icc 0 (codingDist e s t)) :
    codingDist e s (treeArc e s t x) = x ∧
      codingDist e (treeArc e s t x) t = codingDist e s t - x ∧
      codingDist e s (treeArc e s t x) + codingDist e (treeArc e s t x) t =
        codingDist e s t := by
  set L := codingDist e s t with hL
  have hLnn : 0 ≤ L := codingDist_nonneg e s t
  have hf : IsTreeArc e (treeArc e s t) 0 L := isTreeArc_treeArc h0 he s t
  have h0x : codingDist e (treeArc e s t 0) (treeArc e s t x) = x := by
    have h := hf 0 ⟨le_rfl, hLnn⟩ x hx
    rw [zero_sub, abs_neg, abs_of_nonneg hx.1] at h
    exact h
  have hxL : codingDist e (treeArc e s t x) (treeArc e s t L) = L - x := by
    have h := hf x hx L ⟨hLnn, le_rfl⟩
    rw [abs_of_nonpos (sub_nonpos.mpr hx.2)] at h
    linarith
  have h0L : codingDist e (treeArc e s t 0) (treeArc e s t L) = L := by
    have h := hf 0 ⟨le_rfl, hLnn⟩ L ⟨hLnn, le_rfl⟩
    rwa [zero_sub, abs_neg, abs_of_nonneg hLnn] at h
  have hs : codingDist e (treeArc e s t 0) s = 0 := codingDist_treeArc_zero s t
  have ht : codingDist e (treeArc e s t L) t = 0 := codingDist_treeArc_codingDist h0 he s t
  have hsf : codingDist e s (treeArc e s t x) = x := by
    rw [← codingDist_eq_of_codingDist_zero_left hs]
    exact h0x
  have hft : codingDist e (treeArc e s t x) t = L - x := by
    rw [← codingDist_eq_of_codingDist_zero_right ht]
    exact hxL
  have hst : codingDist e s t = L := by
    rw [← codingDist_eq_of_codingDist_zero_left hs, ← codingDist_eq_of_codingDist_zero_right ht]
    exact h0L
  exact ⟨hsf, hft, by rw [hsf, hft]; ring⟩

private lemma exists_delta_label_gt {e z : C(I, ℝ)} {D : C(I × I, ℝ)}
    (h : IsLimitCode e z D) {s t : I} (hst : D (s, t) = 0)
    (hne : codingDist e s t ≠ 0) :
    ∃ δ > 0, δ ≤ codingDist e s t ∧
      ∀ w, codingDist e s w + codingDist e w t = codingDist e s t →
        0 < codingDist e s w → codingDist e s w < δ → z s < z w := by
  have he := h.e_nonneg
  have h0 := h.contour_zero
  set L := codingDist e s t with hL
  have hLpos : 0 < L := lt_of_le_of_ne (codingDist_nonneg e s t) (Ne.symm hne)
  set f := treeArc e s t with hfdef
  have hf : IsTreeArc e f 0 L := isTreeArc_treeArc h0 he s t
  have hfx : ∀ y ∈ Icc (0 : ℝ) L,
      codingDist e s (f y) = y ∧ codingDist e (f y) t = L - y ∧
        codingDist e s (f y) + codingDist e (f y) t = L := by
    intro y hy
    have hy' : y ∈ Icc (0 : ℝ) (codingDist e s t) := by
      rw [hL] at hy
      exact hy
    simpa [f] using treeArc_mem_path h0 he s t hy'
  have hnot_two : ∀ y y' : ℝ, y ∈ Ioo (0 : ℝ) L → y' ∈ Ioo (0 : ℝ) L → y < y' →
      z (f y) = z s → z (f y') = z s → False := by
    intro y y' hy hy' hyy' hzy hzy'
    obtain ⟨w, hw_mem, hw_lt⟩ :=
      h.arc_exists_lt f 0 L hf y y' hy.1 hyy' hy'.2 (by rw [hzy, hzy'])
    have hw_path : codingDist e s (f w) + codingDist e (f w) t = L :=
      (hfx w hw_mem).2.2
    have hle := h.le_z_of_mem_path hst (by rwa [hL] at hw_path)
    rw [hzy] at hw_lt
    linarith
  have huniq : ∀ y y' : ℝ, y ∈ Ioo (0 : ℝ) L → y' ∈ Ioo (0 : ℝ) L →
      z (f y) = z s → z (f y') = z s → y = y' := by
    intro y y' hy hy' hzy hzy'
    rcases lt_trichotomy y y' with hlt | heq | hgt
    · exact False.elim (hnot_two y y' hy hy' hlt hzy hzy')
    · exact heq
    · exact False.elim (hnot_two y' y hy' hy hgt hzy' hzy)
  have hmain : ∀ δ : ℝ, 0 < δ → δ ≤ L →
      (∀ y ∈ Ioo (0 : ℝ) δ, z (f y) ≠ z s) → δ ≤ L ∧
      ∀ w, codingDist e s w + codingDist e w t = L → 0 < codingDist e s w →
        codingDist e s w < δ → z s < z w := by
    intro δ hδpos hδL hneδ
    refine ⟨hδL, fun w hw hwpos hwlt => ?_⟩
    have hle := h.le_z_of_mem_path hst (by rwa [hL] at hw)
    by_contra hnot
    have hzeq : z w = z s := le_antisymm (le_of_not_gt hnot) hle
    have hy : codingDist e s w ∈ Ioo (0 : ℝ) L := by
      refine ⟨hwpos, lt_of_lt_of_le hwlt hδL⟩
    have hf_path := hfx (codingDist e s w) (by exact ⟨hy.1.le, hy.2.le⟩)
    have hzero : codingDist e w (f (codingDist e s w)) = 0 :=
      codingDist_eq_zero_of_mem_path_of_eq_dist (by rwa [hL] at hw) hf_path.2.2 (by rw [hf_path.1])
    have hzf : z (f (codingDist e s w)) = z s := by
      rw [← hzeq]
      exact (h.z_eq_of_codingDist_eq_zero hzero).symm
    have hyδ : codingDist e s w ∈ Ioo (0 : ℝ) δ := ⟨hwpos, hwlt⟩
    exact hneδ (codingDist e s w) hyδ hzf
  by_cases hnone : ∃ y ∈ Ioo (0 : ℝ) L, z (f y) = z s
  · obtain ⟨y₀, hy₀, hy₀z⟩ := hnone
    obtain ⟨hle, hprop⟩ := hmain y₀ hy₀.1 hy₀.2.le (fun y hy => by
      intro hzy
      have hyL : y ∈ Ioo (0 : ℝ) L := ⟨hy.1, lt_of_lt_of_le hy.2 hy₀.2.le⟩
      rcases lt_trichotomy y y₀ with hlt | heq | hgt
      · exact hnot_two y y₀ hyL hy₀ hlt hzy hy₀z
      · exact (ne_of_lt hy.2) heq
      · exact hnot_two y₀ y hy₀ hyL hgt hy₀z hzy)
    refine ⟨y₀, hy₀.1, hle, fun w hw hwpos hlt =>
      hprop w (by rwa [hL] at hw) hwpos hlt⟩
  · obtain ⟨hle, hprop⟩ := hmain L hLpos le_rfl (fun y hy hzy => hnone ⟨y, hy, hzy⟩)
    exact ⟨L, hLpos, hle, fun w hw hwpos hlt =>
      hprop w (by rwa [hL] at hw) hwpos hlt⟩

private lemma exists_pos_of_eventually_nhdsGT {P : ℝ → Prop}
    (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), P ε) : ∃ ε > 0, P ε := by
  have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (0 : ℝ) < ε := self_mem_nhdsWithin
  obtain ⟨ε, hP, hε⟩ := (h.and hpos).exists
  exact ⟨ε, hε, hP⟩

private lemma step1_exists_epsilon {e z : C(I, ℝ)} {D : C(I × I, ℝ)}
    (h : IsLimitCode e z D)
    (hV : ∀ s, ∃ C : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      volume.real {t : I | D (s, t) ≤ ε} ≤ C * ε ^ (7 / 2 : ℝ))
    {s r r' c c' : I}
    (hzr : z r < z s) (hzr' : z r' < z s)
    (hzc : z s < z c) (hzc' : z s < z c') :
    ∃ ε > 0, ∃ v v' : I,
      codingDist e r v < codingDist e r c + codingDist e c v ∧
      z v ≤ z s + ε ∧
      (∀ w, codingDist e c w + codingDist e w v = codingDist e c v → z s < z w) ∧
      ε < D (s, v) ∧
      codingDist e r' v' < codingDist e r' c' + codingDist e c' v' ∧
      z v' ≤ z s + ε ∧
      (∀ w, codingDist e c' w + codingDist e w v' = codingDist e c' v' → z s < z w) ∧
      ε < D (s, v') := by
  let Cset : Set I := {v : I | codingDist e r v < codingDist e r c + codingDist e c v}
  let E : ℝ → Set I := fun ε => {v : I | v ∈ Cset ∧ z v ≤ z s + ε ∧
    ∀ w, codingDist e c w + codingDist e w v = codingDist e c v → z s < z w}
  let Cset' : Set I :=
    {v : I | codingDist e r' v < codingDist e r' c' + codingDist e c' v}
  let E' : ℝ → Set I := fun ε => {v : I | v ∈ Cset' ∧ z v ≤ z s + ε ∧
    ∀ w, codingDist e c' w + codingDist e w v = codingDist e c' v → z s < z w}
  have hcr : 0 < codingDist e c r := by
    rw [lt_iff_le_and_ne]
    refine ⟨codingDist_nonneg e c r, ?_⟩
    intro h0
    have hzc_eq : z c = z r := h.z_eq_of_codingDist_eq_zero h0.symm
    linarith
  have hc'r' : 0 < codingDist e c' r' := by
    rw [lt_iff_le_and_ne]
    refine ⟨codingDist_nonneg e c' r', ?_⟩
    intro h0
    have hzc_eq : z c' = z r' := h.z_eq_of_codingDist_eq_zero h0.symm
    linarith
  have htr : ∃ u, codingDist e r u < codingDist e r c + codingDist e c u ∧ z u < z s := by
    refine ⟨r, ?_, hzr⟩
    rw [codingDist_self, codingDist_comm e r c]
    linarith
  have htr' : ∃ u, codingDist e r' u < codingDist e r' c' + codingDist e c' u ∧
      z u < z s := by
    refine ⟨r', ?_, hzr'⟩
    rw [codingDist_self, codingDist_comm e r' c']
    linarith
  have htend1 := h.tendsto_volume c r (z s) hcr hzc htr
  have htend2 := h.tendsto_volume c' r' (z s) hc'r' hzc' htr'
  have htend1' : Tendsto (fun ε : ℝ => ε ^ (-(7 / 2) : ℝ) * volume.real (E ε))
      (𝓝[>] (0 : ℝ)) atTop := by
    simpa [E, Cset] using htend1
  have htend2' : Tendsto (fun ε : ℝ => ε ^ (-(7 / 2) : ℝ) * volume.real (E' ε))
      (𝓝[>] (0 : ℝ)) atTop := by
    simpa [E', Cset'] using htend2
  obtain ⟨C₀, hC₀⟩ := hV s
  set K := max C₀ 0 + 1 with hK
  have hKpos : 0 < K := by
    have hmax : (0 : ℝ) ≤ max C₀ 0 := le_max_right _ _
    linarith
  have hC₀K : C₀ ≤ K := by
    have hmax : C₀ ≤ max C₀ 0 := le_max_left _ _
    linarith
  have hev1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      K < ε ^ (-(7 / 2) : ℝ) * volume.real (E ε) :=
    htend1'.eventually_gt_atTop K
  have hev2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      K < ε ^ (-(7 / 2) : ℝ) * volume.real (E' ε) :=
    htend2'.eventually_gt_atTop K
  obtain ⟨ε, hεpos, hbound, hEgt, hE'gt⟩ :=
    exists_pos_of_eventually_nhdsGT (hC₀.and (hev1.and hev2))
  have hpowpos : 0 < ε ^ (7 / 2 : ℝ) := Real.rpow_pos_of_pos hεpos _
  have hcancel : ε ^ (-(7 / 2) : ℝ) * ε ^ (7 / 2 : ℝ) = 1 := by
    rw [Real.rpow_neg hεpos.le, inv_mul_cancel₀ (ne_of_gt hpowpos)]
  have hEgt' : K * ε ^ (7 / 2 : ℝ) < volume.real (E ε) := by
    have h1 := mul_lt_mul_of_pos_right hEgt hpowpos
    have h2 : (ε ^ (-(7 / 2) : ℝ) * volume.real (E ε)) * ε ^ (7 / 2 : ℝ) =
        volume.real (E ε) := by
      calc
        (ε ^ (-(7 / 2) : ℝ) * volume.real (E ε)) * ε ^ (7 / 2 : ℝ)
            = volume.real (E ε) * (ε ^ (-(7 / 2) : ℝ) * ε ^ (7 / 2 : ℝ)) := by ring
        _ = volume.real (E ε) := by rw [hcancel, mul_one]
    rwa [h2] at h1
  have hE'gt' : K * ε ^ (7 / 2 : ℝ) < volume.real (E' ε) := by
    have h1 := mul_lt_mul_of_pos_right hE'gt hpowpos
    have h2 : (ε ^ (-(7 / 2) : ℝ) * volume.real (E' ε)) * ε ^ (7 / 2 : ℝ) =
        volume.real (E' ε) := by
      calc
        (ε ^ (-(7 / 2) : ℝ) * volume.real (E' ε)) * ε ^ (7 / 2 : ℝ)
            = volume.real (E' ε) * (ε ^ (-(7 / 2) : ℝ) * ε ^ (7 / 2 : ℝ)) := by ring
        _ = volume.real (E' ε) := by rw [hcancel, mul_one]
    rwa [h2] at h1
  have hbound' : volume.real {t : I | D (s, t) ≤ ε} ≤ K * ε ^ (7 / 2 : ℝ) := by
    have hle : C₀ * ε ^ (7 / 2 : ℝ) ≤ K * ε ^ (7 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_right hC₀K hpowpos.le
    linarith
  have hnotsub : ¬ E ε ⊆ {t : I | D (s, t) ≤ ε} := by
    intro hsub
    have hmono := measureReal_mono (μ := volume) hsub
    linarith
  obtain ⟨v, hvE, hvnot⟩ := Set.not_subset.mp hnotsub
  have hnotsub' : ¬ E' ε ⊆ {t : I | D (s, t) ≤ ε} := by
    intro hsub
    have hmono := measureReal_mono (μ := volume) hsub
    linarith
  obtain ⟨v', hv'E, hv'not⟩ := Set.not_subset.mp hnotsub'
  have hvE' : v ∈ Cset ∧ z v ≤ z s + ε ∧
      ∀ w, codingDist e c w + codingDist e w v = codingDist e c v → z s < z w := hvE
  have hv'E' : v' ∈ Cset' ∧ z v' ≤ z s + ε ∧
      ∀ w, codingDist e c' w + codingDist e w v' = codingDist e c' v' → z s < z w := hv'E
  obtain ⟨hvC, hzv, hcv⟩ := hvE'
  obtain ⟨hv'C, hzv', hc'v'⟩ := hv'E'
  exact ⟨ε, hεpos, v, v', hvC, hzv, hcv, lt_of_not_ge hvnot,
    hv'C, hzv', hc'v', lt_of_not_ge hv'not⟩

private lemma step1_w_contradiction {e z : C(I, ℝ)} {D : C(I × I, ℝ)}
    (h : IsLimitCode e z D)
    {s p q r r' c c' v v' r₁ r₂ w : I}
    (hs : s = p ∨ s = q) (hDpq : D (p, q) = 0)
    (hr : p < r ∧ r < q) (hr' : r' ∉ Icc p q)
    (hc_pq : codingDist e p c + codingDist e c q = codingDist e p q)
    (hc_rp : codingDist e r c + codingDist e c p = codingDist e r p)
    (hc_rq : codingDist e r c + codingDist e c q = codingDist e r q)
    (hc'_pq : codingDist e p c' + codingDist e c' q = codingDist e p q)
    (hc'_r'p : codingDist e r' c' + codingDist e c' p = codingDist e r' p)
    (hc'_r'q : codingDist e r' c' + codingDist e c' q = codingDist e r' q)
    (hvC : codingDist e r v < codingDist e r c + codingDist e c v)
    (hv'C : codingDist e r' v' < codingDist e r' c' + codingDist e c' v')
    {ε : ℝ} (hzv : z v ≤ z s + ε) (hzv' : z v' ≤ z s + ε)
    (hDsv : ε < D (s, v)) (hDsv' : ε < D (s, v'))
    (hcv : ∀ w, codingDist e c w + codingDist e w v = codingDist e c v → z s < z w)
    (hc'v' : ∀ w, codingDist e c' w + codingDist e w v' = codingDist e c' v' → z s < z w)
    (hsep : ∀ w, codingDist e c w + codingDist e w c' = codingDist e c c' → D (w, s) ≠ 0)
    (hDpw : D (p, w) = 0) (hDqw : D (q, w) = 0)
    (hr12 : (r₁ = v ∧ r₂ = v') ∨ (r₁ = v' ∧ r₂ = v))
    (hsepw : D (r₁, w) = z r₁ - z w ∨ D (r₂, w) = z r₂ - z w ∨
      (r₁ ≤ w ∧ w ≤ r₂ ∧ (e w = intervalMin e r₁ w ∨ e w = intervalMin e w r₂))) :
    False := by
  have hDsw : D (s, w) = 0 := by
    rcases hs with rfl | rfl
    · exact hDpw
    · exact hDqw
  have hDws : D (w, s) = 0 := by
    rw [h.isPseudoDist.symm w s]
    exact hDsw
  have hzw : z w = z s := h.z_eq_of_eq_zero hDws
  have hr1_cases : r₁ = v ∨ r₁ = v' := by
    rcases hr12 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> (rw [h1]; simp)
  have hr2_cases : r₂ = v ∨ r₂ = v' := by
    rcases hr12 with ⟨_, h2⟩ | ⟨_, h2⟩ <;> (rw [h2]; simp)
  rcases hsepw with h1 | h2 | h3
  · have hDr1w : D (w, r₁) = z r₁ - z s := by
      rw [h.isPseudoDist.symm w r₁, h1, hzw]
    have hDr1 : D (s, r₁) = z r₁ - z s := by
      rw [← h.D_eq_of_eq_zero hDws r₁]
      exact hDr1w
    have hzr1 : z r₁ ≤ z s + ε := by
      rcases hr1_cases with h' | h' <;> rw [h'] <;> [exact hzv; exact hzv']
    have hDgt : ε < D (s, r₁) := by
      rcases hr1_cases with h' | h' <;> rw [h'] <;> [exact hDsv; exact hDsv']
    linarith
  · have hDr2w : D (w, r₂) = z r₂ - z s := by
      rw [h.isPseudoDist.symm w r₂, h2, hzw]
    have hDr2 : D (s, r₂) = z r₂ - z s := by
      rw [← h.D_eq_of_eq_zero hDws r₂]
      exact hDr2w
    have hzr2 : z r₂ ≤ z s + ε := by
      rcases hr2_cases with h' | h' <;> rw [h'] <;> [exact hzv; exact hzv']
    have hDgt : ε < D (s, r₂) := by
      rcases hr2_cases with h' | h' <;> rw [h'] <;> [exact hDsv; exact hDsv']
    linarith
  · rcases h3 with ⟨hr1w, hwr2, hmin⟩
    have hpath_r12 : codingDist e r₁ w + codingDist e w r₂ = codingDist e r₁ r₂ :=
      codingDist_add_eq_of_intervalMin hr1w hwr2 hmin
    have hw_vv' : codingDist e v w + codingDist e w v' = codingDist e v v' := by
      rcases hr12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2] at hpath_r12
        exact hpath_r12
      · rw [h1, h2] at hpath_r12
        rw [codingDist_comm e v' w, codingDist_comm e w v, codingDist_comm e v' v,
          add_comm] at hpath_r12
        exact hpath_r12
    rcases mem_path_of_mem_C_and_mem_C' hr hr' hc_pq hc_rp hc_rq hc'_pq hc'_r'p hc'_r'q
        hvC hv'C hw_vv' with h' | h' | h'
    · have := hcv w h'
      linarith
    · have := hc'v' w h'
      linarith
    · exact hsep w h' hDws

private theorem step1_contradiction {e z : C(I, ℝ)} {D : C(I × I, ℝ)}
    (h : IsLimitCode e z D)
    (hV : ∀ s, ∃ C : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      volume.real {t : I | D (s, t) ≤ ε} ≤ C * ε ^ (7 / 2 : ℝ))
    {s p q r r' c c' : I}
    (hs : s = p ∨ s = q) (hDpq : D (p, q) = 0)
    (htstar : ∃ u, z u < z s)
    (hr : p < r ∧ r < q) (hr' : r' ∉ Icc p q)
    (hzr : z r < z s) (hzr' : z r' < z s)
    (hc_pq : codingDist e p c + codingDist e c q = codingDist e p q)
    (hc_rp : codingDist e r c + codingDist e c p = codingDist e r p)
    (hc_rq : codingDist e r c + codingDist e c q = codingDist e r q)
    (hc'_pq : codingDist e p c' + codingDist e c' q = codingDist e p q)
    (hc'_r'p : codingDist e r' c' + codingDist e c' p = codingDist e r' p)
    (hc'_r'q : codingDist e r' c' + codingDist e c' q = codingDist e r' q)
    (hzc : z s < z c) (hzc' : z s < z c')
    (hsep : ∀ w, codingDist e c w + codingDist e w c' = codingDist e c c' → D (w, s) ≠ 0) :
    False := by
  obtain ⟨ε, hεpos, v, v', hvC, hzv, hcv, hDsv, hv'C, hzv', hc'v', hDsv'⟩ :=
    step1_exists_epsilon h hV hzr hzr' hzc hzc'
  have hpv : p < v ∧ v < q := mem_Ioo_of_mem_C hr hc_pq hc_rp hc_rq hvC
  have hv'_out : v' ∉ Icc p q := not_mem_Icc_of_mem_C' hr' hc'_pq hc'_r'p hc'_r'q hv'C
  have hout : v' ≤ p ∨ q ≤ v' := le_or_le_of_not_mem_Icc hv'_out
  have hzp : z p = z s := by
    rcases hs with hsp | hsq
    · rw [hsp]
    · rw [hsq]
      exact h.z_eq_of_eq_zero hDpq
  have hzq : z q = z s := by
    rcases hs with hsp | hsq
    · rw [hsp]
      exact (h.z_eq_of_eq_zero hDpq).symm
    · rw [hsq]
  rcases hout with hv'p | hqv'
  · obtain ⟨w, hsum, halts⟩ :=
      h.isSeparated v' v p q hv'p hpv.1.le (Or.inr hpv.2.le)
        (by obtain ⟨u, hzu⟩ := htstar; exact ⟨u, by rw [hDpq, add_zero, hzp]; exact hzu⟩)
    have hDpw : D (p, w) = 0 := by
      have h1 := h.D_nonneg p w
      have h2 := h.D_nonneg w q
      linarith [hsum, hDpq]
    have hDwq : D (w, q) = 0 := by
      have h1 := h.D_nonneg p w
      have h2 := h.D_nonneg w q
      linarith [hsum, hDpq]
    have hDqw : D (q, w) = 0 := by rw [h.isPseudoDist.symm q w]; exact hDwq
    exact step1_w_contradiction h hs hDpq hr hr' hc_pq hc_rp hc_rq hc'_pq hc'_r'p hc'_r'q
      hvC hv'C hzv hzv' hDsv hDsv' hcv hc'v' hsep hDpw hDqw (Or.inr ⟨rfl, rfl⟩) halts
  · obtain ⟨w, hsum, halts⟩ :=
      h.isSeparated v v' q p hpv.2.le hqv' (Or.inl hpv.1.le)
        (by obtain ⟨u, hzu⟩ := htstar; exact
          ⟨u, by rw [h.isPseudoDist.symm q p, hDpq, add_zero, hzq]; exact hzu⟩)
    have hqp : D (q, p) = 0 := by
      rw [h.isPseudoDist.symm q p]
      exact hDpq
    have hDqw : D (q, w) = 0 := by
      have h1 := h.D_nonneg q w
      have h2 := h.D_nonneg w p
      linarith [hsum, hqp]
    have hDwp : D (w, p) = 0 := by
      have h1 := h.D_nonneg q w
      have h2 := h.D_nonneg w p
      linarith [hsum, hqp]
    have hDpw : D (p, w) = 0 := by rw [h.isPseudoDist.symm p w]; exact hDwp
    exact step1_w_contradiction h hs hDpq hr hr' hc_pq hc_rp hc_rq hc'_pq hc'_r'p hc'_r'q
      hvC hv'C hzv hzv' hDsv hDsv' hcv hc'v' hsep hDpw hDqw (Or.inl ⟨rfl, rfl⟩) halts

private lemma codingDist_path_comm {e : C(I, ℝ)} {a b c : I}
    (h : codingDist e a b + codingDist e b c = codingDist e a c) :
    codingDist e c b + codingDist e b a = codingDist e c a := by
  rw [codingDist_comm e c b, codingDist_comm e b a, codingDist_comm e c a, add_comm]
  exact h

private lemma path_congr_left {e : C(I, ℝ)} {a a' b c : I}
    (ha : codingDist e a a' = 0)
    (h : codingDist e a c + codingDist e c b = codingDist e a b) :
    codingDist e a' c + codingDist e c b = codingDist e a' b := by
  calc
    codingDist e a' c + codingDist e c b = codingDist e a c + codingDist e c b := by
      rw [codingDist_eq_of_codingDist_zero_left ha]
    _ = codingDist e a b := h
    _ = codingDist e a' b := codingDist_eq_of_codingDist_zero_left ha

private lemma path_congr_right {e : C(I, ℝ)} {a b b' c : I}
    (hb : codingDist e b b' = 0)
    (h : codingDist e a c + codingDist e c b = codingDist e a b) :
    codingDist e a c + codingDist e c b' = codingDist e a b' := by
  calc
    codingDist e a c + codingDist e c b' = codingDist e a c + codingDist e c b := by
      rw [codingDist_eq_of_codingDist_zero_right (a := c) hb]
    _ = codingDist e a b := h
    _ = codingDist e a b' := codingDist_eq_of_codingDist_zero_right (a := a) hb

private lemma exists_gap_data {e : C(I, ℝ)} {s t r : I}
    (hst : codingDist e s t ≠ 0) (hsr : codingDist e s r = 0) (hrs : r ≠ s) :
    ∃ s₁ s₂ : I,
      codingDist e s s₁ = 0 ∧ codingDist e s s₂ = 0 ∧ s₁ ≠ s₂ ∧
      ((s₁ < t ∧ t < s₂ ∧ ∀ u, s₁ < u → u < s₂ → codingDist e s u ≠ 0) ∨
        (s₂ < s₁ ∧ (s₁ < t ∨ t < s₂) ∧
          ∀ u, codingDist e s u = 0 → s₂ ≤ u ∧ u ≤ s₁)) := by
  let S : Set I := {u : I | codingDist e s u = 0}
  have hSclosed : IsClosed S := by
    have hcont : Continuous (fun u : I => codingDist e s u) := continuous_codingDist_left e s
    change IsClosed ((fun u : I => codingDist e s u) ⁻¹' {0})
    exact isClosed_singleton.preimage hcont
  have hScompact : IsCompact S := hSclosed.isCompact
  have hSne : S.Nonempty := ⟨s, codingDist_self e s⟩
  have htS : t ∉ S := hst
  obtain ⟨smax, hsmaxS, hsmax⟩ :=
    hScompact.exists_isMaxOn hSne (f := id) continuous_id.continuousOn
  obtain ⟨smin, hsminS, hsmin⟩ :=
    hScompact.exists_isMinOn hSne (f := id) continuous_id.continuousOn
  rw [isMaxOn_iff] at hsmax
  rw [isMinOn_iff] at hsmin
  have hsmin_le_smax : smin ≤ smax := hsmax smin hsminS
  have hmin_lt_max : smin < smax := by
    rcases lt_or_eq_of_le hsmin_le_smax with hlt | heq
    · exact hlt
    · exfalso
      have hs_eq : s = smin := by
        have hsS : s ∈ S := codingDist_self e s
        exact le_antisymm (by rw [heq]; exact hsmax s hsS) (hsmin s hsS)
      have hr_eq : r = smin := by
        exact le_antisymm (by rw [heq]; exact hsmax r hsr) (hsmin r hsr)
      exact hrs (hr_eq.trans hs_eq.symm)
  by_cases hleft : ∃ u, u < t ∧ u ∈ S
  · by_cases hright : ∃ u, t < u ∧ u ∈ S
    · let A : Set I := S ∩ Icc 0 t
      let B : Set I := S ∩ Icc t 1
      have hAcompact : IsCompact A := (hSclosed.inter isClosed_Icc).isCompact
      have hBcompact : IsCompact B := (hSclosed.inter isClosed_Icc).isCompact
      have hAne : A.Nonempty := by
        obtain ⟨u, hut, huS⟩ := hleft
        exact ⟨u, huS, u.property.1, hut.le⟩
      have hBne : B.Nonempty := by
        obtain ⟨u, htu, huS⟩ := hright
        exact ⟨u, huS, htu.le, u.property.2⟩
      obtain ⟨s₁, hs₁A, hs₁max⟩ :=
        hAcompact.exists_isMaxOn hAne (f := id) continuous_id.continuousOn
      obtain ⟨s₂, hs₂B, hs₂min⟩ :=
        hBcompact.exists_isMinOn hBne (f := id) continuous_id.continuousOn
      rw [isMaxOn_iff] at hs₁max
      rw [isMinOn_iff] at hs₂min
      have hs₁S : s₁ ∈ S := hs₁A.1
      have hs₂S : s₂ ∈ S := hs₂B.1
      have hs₁_le_t : s₁ ≤ t := hs₁A.2.2
      have ht_le_s₂ : t ≤ s₂ := hs₂B.2.1
      have hs₁_lt_t : s₁ < t := lt_of_le_of_ne hs₁_le_t (fun heq => htS (heq ▸ hs₁S))
      have ht_lt_s₂ : t < s₂ := lt_of_le_of_ne ht_le_s₂ (fun heq => htS (by rw [heq]; exact hs₂S))
      refine ⟨s₁, s₂, hs₁S, hs₂S, ne_of_lt (lt_trans hs₁_lt_t ht_lt_s₂), Or.inl ?_⟩
      refine ⟨hs₁_lt_t, ht_lt_s₂, fun u h1 h2 hu => ?_⟩
      have huS : u ∈ S := hu
      rcases lt_or_ge u t with hut | htu
      · have huA : u ∈ A := ⟨huS, u.property.1, hut.le⟩
        have hle : u ≤ s₁ := hs₁max u huA
        exact (not_lt_of_ge hle h1).elim
      · have htu' : t < u := lt_of_le_of_ne htu (fun heq => htS (heq ▸ huS))
        have huB : u ∈ B := ⟨huS, htu'.le, u.property.2⟩
        have hle : s₂ ≤ u := hs₂min u huB
        exact (not_lt_of_ge hle h2).elim
    · have hsmax_lt_t : smax < t := by
        have hle : smax ≤ t := by
          by_contra hnot
          exact hright ⟨smax, lt_of_not_ge hnot, hsmaxS⟩
        exact lt_of_le_of_ne hle (fun heq => htS (heq ▸ hsmaxS))
      refine ⟨smax, smin, hsmaxS, hsminS, ne_of_gt hmin_lt_max,
        Or.inr ⟨hmin_lt_max, Or.inl hsmax_lt_t, fun u huS => ⟨hsmin u huS, hsmax u huS⟩⟩⟩
  · have ht_lt_smin : t < smin := by
      have hle : t ≤ smin := by
        by_contra hnot
        have hlt : smin < t := lt_of_not_ge hnot
        exact hleft ⟨smin, hlt, hsminS⟩
      exact lt_of_le_of_ne hle (fun heq => htS (by rw [heq]; exact hsminS))
    refine ⟨smax, smin, hsmaxS, hsminS, ne_of_gt hmin_lt_max,
      Or.inr ⟨hmin_lt_max, Or.inr ht_lt_smin, fun u huS => ⟨hsmin u huS, hsmax u huS⟩⟩⟩

private lemma step2_case_I {e z : C(I, ℝ)} {D : C(I × I, ℝ)}
    (h : IsLimitCode e z D)
    (hV : ∀ s, ∃ C : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      volume.real {t : I | D (s, t) ≤ ε} ≤ C * ε ^ (7 / 2 : ℝ))
    {s t s₁ s₂ : I}
    (hst : D (s, t) = 0) (hne : codingDist e s t ≠ 0)
    (hs1 : codingDist e s s₁ = 0) (hs2 : codingDist e s s₂ = 0)
    (hs1_lt : s₁ < t) (ht_lt_s2 : t < s₂)
    (hnoS : ∀ u, s₁ < u → u < s₂ → codingDist e s u ≠ 0) :
    False := by
  have hDss1 : D (s, s₁) = 0 := h.eq_zero_of_codingDist s s₁ hs1
  have hDs1t : D (s₁, t) = 0 := by
    rw [← h.D_eq_of_eq_zero hDss1 t]
    exact hst
  have hd12 : codingDist e s₁ s₂ = 0 := codingDist_eq_zero_of_two_zero hs1 hs2
  have hz1 : z s₁ = z s := (h.z_eq_of_codingDist_eq_zero hs1).symm
  have hz2 : z s₂ = z s₁ := (h.z_eq_of_codingDist_eq_zero hd12).symm
  have hne1 : codingDist e s₁ t ≠ 0 := by
    intro h0
    have htri := codingDist_triangle e s s₁ t
    rw [hs1, zero_add, h0] at htri
    exact hne (le_antisymm htri (codingDist_nonneg e s t))
  obtain ⟨δ, hδpos, _, hδprop⟩ := exists_delta_label_gt h hst hne
  have hinc : IsIncreaseTime e s₁ ∧ IsIncreaseTime e s₂ :=
    isIncreaseTime_of_codingDist_eq_zero hd12 (ne_of_lt (lt_trans hs1_lt ht_lt_s2))
  obtain ⟨ρ, hs1ρ, hρt, hzρ, hdρ⟩ :=
    exists_right_close_of_isIncreaseTime h hinc.1 hδpos hs1_lt
  obtain ⟨ρ', htρ', hρ's2, hzρ', hdρ'⟩ :=
    exists_left_close_of_isIncreaseTime h hinc.2 hδpos ht_lt_s2
  have hzρ'_s1 : z ρ' < z s₁ := by linarith
  obtain ⟨c, hc1, hc2, hc3, _⟩ :=
    exists_branchPoint h.contour_zero h.contour_one h.e_nonneg hs1ρ hρt
  have hc_pq : codingDist e s₁ c + codingDist e c t = codingDist e s₁ t := hc3
  have hc_ρt : codingDist e ρ c + codingDist e c t = codingDist e ρ t := hc2
  have hc_ρs1 : codingDist e ρ c + codingDist e c s₁ = codingDist e ρ s₁ :=
    codingDist_path_comm hc1
  obtain ⟨c', hc'1, hc'2, hc'3, _⟩ :=
    exists_branchPoint h.contour_zero h.contour_one h.e_nonneg htρ' hρ's2
  have hc'_ρ't : codingDist e ρ' c' + codingDist e c' t = codingDist e ρ' t :=
    codingDist_path_comm hc'1
  have hc'_ρ's2 : codingDist e ρ' c' + codingDist e c' s₂ = codingDist e ρ' s₂ := hc'2
  have hd21 : codingDist e s₂ s₁ = 0 := by rw [codingDist_comm]; exact hd12
  have hc'_s2t : codingDist e s₂ c' + codingDist e c' t = codingDist e s₂ t :=
    codingDist_path_comm hc'3
  have hc'_s1t : codingDist e s₁ c' + codingDist e c' t = codingDist e s₁ t :=
    path_congr_left hd21 hc'_s2t
  have hc'_ρ's1 : codingDist e ρ' c' + codingDist e c' s₁ = codingDist e ρ' s₁ :=
    path_congr_right hd21 hc'_ρ's2
  have hdsc : codingDist e s c < δ := by
    have hnn := codingDist_nonneg e ρ c
    have hle : codingDist e c s₁ ≤ codingDist e ρ s₁ := by linarith [hc_ρs1]
    have hle2 : codingDist e c s₁ ≤ codingDist e s₁ ρ := by
      rwa [codingDist_comm e ρ s₁] at hle
    calc
      codingDist e s c = codingDist e s₁ c := codingDist_eq_of_codingDist_zero_left hs1
      _ = codingDist e c s₁ := codingDist_comm e s₁ c
      _ ≤ codingDist e s₁ ρ := hle2
      _ < δ := hdρ
  have hdsc' : codingDist e s c' < δ := by
    have hnn := codingDist_nonneg e ρ' c'
    have hle : codingDist e c' s₂ ≤ codingDist e ρ' s₂ := by linarith [hc'_ρ's2]
    have hle2 : codingDist e c' s₂ ≤ codingDist e s₂ ρ' := by
      rwa [codingDist_comm e ρ' s₂] at hle
    calc
      codingDist e s c' = codingDist e s₂ c' := codingDist_eq_of_codingDist_zero_left hs2
      _ = codingDist e c' s₂ := codingDist_comm e s₂ c'
      _ ≤ codingDist e s₂ ρ' := hle2
      _ < δ := hdρ'
  have hs1' : codingDist e s₁ s = 0 := by rw [codingDist_comm]; exact hs1
  have hc_st : codingDist e s c + codingDist e c t = codingDist e s t :=
    path_congr_left hs1' hc_pq
  have hc'_st : codingDist e s c' + codingDist e c' t = codingDist e s t :=
    path_congr_left hs1' hc'_s1t
  have hdsc_pos : 0 < codingDist e s c := by
    rw [lt_iff_le_and_ne]
    refine ⟨codingDist_nonneg e s c, ?_⟩
    intro h0
    have h0sc : codingDist e s c = 0 := h0.symm
    have h0' : codingDist e c s = 0 := by rw [codingDist_comm]; exact h0sc
    have hmem : codingDist e ρ s + codingDist e s t = codingDist e ρ t := by
      have h1 : codingDist e ρ s = codingDist e ρ c :=
        (codingDist_eq_of_codingDist_zero_right (a := ρ) h0').symm
      have h2 : codingDist e c t = codingDist e s t := by
        rw [codingDist_comm e c t, codingDist_comm e s t]
        exact codingDist_eq_of_codingDist_zero_right (a := t) h0'
      linarith [h1, h2, hc_ρt]
    have hρs_ne : codingDist e ρ s ≠ 0 := by
      intro hzero
      have hze := h.z_eq_of_codingDist_eq_zero hzero
      linarith [hze, hzρ, hz1]
    obtain ⟨hfirst, _⟩ :=
      exists_visit_of_codingDist_add_eq h.contour_zero h.contour_one h.e_nonneg hρt hmem
        (by rw [codingDist_comm]; exact hρs_ne) hne
    obtain ⟨v, hv_mem, hv_zero⟩ := hfirst
    exact hnoS v (lt_trans hs1ρ hv_mem.1) (lt_trans hv_mem.2 ht_lt_s2) hv_zero
  have hdsc'_pos : 0 < codingDist e s c' := by
    rw [lt_iff_le_and_ne]
    refine ⟨codingDist_nonneg e s c', ?_⟩
    intro h0
    have h0sc : codingDist e s c' = 0 := h0.symm
    have h0' : codingDist e c' s = 0 := by rw [codingDist_comm]; exact h0sc
    have hmem : codingDist e t s + codingDist e s ρ' = codingDist e t ρ' := by
      have h1 : codingDist e t s = codingDist e t c' :=
        (codingDist_eq_of_codingDist_zero_right (a := t) h0').symm
      have h2 : codingDist e s ρ' = codingDist e c' ρ' := by
        rw [codingDist_comm e s ρ', codingDist_comm e c' ρ']
        exact (codingDist_eq_of_codingDist_zero_right (a := ρ') h0').symm
      linarith [h1, h2, hc'1]
    have hρ'ne : codingDist e s ρ' ≠ 0 := by
      intro hzero
      have hze := h.z_eq_of_codingDist_eq_zero hzero
      linarith [hze, hzρ'_s1, hz1]
    obtain ⟨hfirst, _⟩ :=
      exists_visit_of_codingDist_add_eq h.contour_zero h.contour_one h.e_nonneg htρ' hmem
        hne hρ'ne
    obtain ⟨v, hv_mem, hv_zero⟩ := hfirst
    exact hnoS v (lt_trans hs1_lt hv_mem.1) (lt_trans hv_mem.2 hρ's2) hv_zero
  have hzc : z s < z c := hδprop c hc_st hdsc_pos hdsc
  have hzc' : z s < z c' := hδprop c' hc'_st hdsc'_pos hdsc'
  have hsep : ∀ w, codingDist e c w + codingDist e w c' = codingDist e c c' → D (w, s₁) ≠ 0 := by
    intro w hw hD0
    obtain ⟨hw_st, hmem⟩ :=
      codingDist_add_eq_of_mem_of_mem (p := s) (q := t) (y := c) (y' := c') hc_st hc'_st hw
    rw [Set.mem_uIcc] at hmem
    have hpos : 0 < codingDist e s w := by
      rcases hmem with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
    have hlt : codingDist e s w < δ := by
      rcases hmem with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith
    have hzw : z s < z w := hδprop w hw_st hpos hlt
    have hzeq : z w = z s₁ := h.z_eq_of_eq_zero hD0
    linarith
  have hr' : ρ' ∉ Icc s₁ t := fun hmem => not_lt_of_ge hmem.2 htρ'
  have htstar : ∃ u, z u < z s₁ := h.exists_z_lt_of_eq_zero hDs1t hne1
  have hzc1 : z s₁ < z c := by rwa [hz1]
  have hzc1' : z s₁ < z c' := by rwa [hz1]
  exact step1_contradiction h hV (Or.inl rfl) hDs1t htstar ⟨hs1ρ, hρt⟩ hr' hzρ hzρ'_s1
    hc_pq hc_ρs1 hc_ρt hc'_s1t hc'_ρ's1 hc'_ρ't hzc1 hzc1' hsep

private lemma hsep_of_delta {e z : C(I, ℝ)} {D : C(I × I, ℝ)}
    (h : IsLimitCode e z D) {s t s₁ c c' : I} {δ : ℝ}
    (hδprop : ∀ w, codingDist e s w + codingDist e w t = codingDist e s t →
      0 < codingDist e s w → codingDist e s w < δ → z s < z w)
    (hc_st : codingDist e s c + codingDist e c t = codingDist e s t)
    (hc'_st : codingDist e s c' + codingDist e c' t = codingDist e s t)
    (hdsc_pos : 0 < codingDist e s c) (hdsc : codingDist e s c < δ)
    (hdsc'_pos : 0 < codingDist e s c') (hdsc' : codingDist e s c' < δ)
    (hz1 : z s₁ = z s) :
    ∀ w, codingDist e c w + codingDist e w c' = codingDist e c c' → D (w, s₁) ≠ 0 := by
  intro w hw hD0
  obtain ⟨hw_st, hmem⟩ :=
    codingDist_add_eq_of_mem_of_mem (p := s) (q := t) (y := c) (y' := c') hc_st hc'_st hw
  rw [Set.mem_uIcc] at hmem
  have hpos : 0 < codingDist e s w := by
    rcases hmem with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
  have hlt : codingDist e s w < δ := by
    rcases hmem with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith
  have hzw : z s < z w := hδprop w hw_st hpos hlt
  have hzeq : z w = z s₁ := h.z_eq_of_eq_zero hD0
  linarith

private lemma step2_case_II {e z : C(I, ℝ)} {D : C(I × I, ℝ)}
    (h : IsLimitCode e z D)
    (hV : ∀ s, ∃ C : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      volume.real {t : I | D (s, t) ≤ ε} ≤ C * ε ^ (7 / 2 : ℝ))
    {s t s₁ s₂ : I}
    (hst : D (s, t) = 0) (hne : codingDist e s t ≠ 0)
    (hs1 : codingDist e s s₁ = 0) (hs2 : codingDist e s s₂ = 0)
    (hs21 : s₂ < s₁) (ht_out : s₁ < t ∨ t < s₂)
    (hSsub : ∀ u, codingDist e s u = 0 → s₂ ≤ u ∧ u ≤ s₁) :
    False := by
  have hDss1 : D (s, s₁) = 0 := h.eq_zero_of_codingDist s s₁ hs1
  have hDs1t : D (s₁, t) = 0 := by
    rw [← h.D_eq_of_eq_zero hDss1 t]
    exact hst
  have hd12 : codingDist e s₁ s₂ = 0 := codingDist_eq_zero_of_two_zero hs1 hs2
  have hd21 : codingDist e s₂ s₁ = 0 := by rw [codingDist_comm]; exact hd12
  have hz1 : z s₁ = z s := (h.z_eq_of_codingDist_eq_zero hs1).symm
  have hz2 : z s₂ = z s₁ := (h.z_eq_of_codingDist_eq_zero hd12).symm
  have hne1 : codingDist e s₁ t ≠ 0 := by
    intro h0
    have htri := codingDist_triangle e s s₁ t
    rw [hs1, zero_add, h0] at htri
    exact hne (le_antisymm htri (codingDist_nonneg e s t))
  have hs1' : codingDist e s₁ s = 0 := by rw [codingDist_comm]; exact hs1
  obtain ⟨δ, hδpos, _, hδprop⟩ := exists_delta_label_gt h hst hne
  have hinc : IsIncreaseTime e s₁ ∧ IsIncreaseTime e s₂ :=
    isIncreaseTime_of_codingDist_eq_zero hd12 (ne_of_gt hs21)
  rcases ht_out with hcase2 | hcase3
  · -- Case II: s₂ < s₁ < t
    have hs1ne1 : s₁ ≠ 1 := by
      intro heq
      rw [heq] at hcase2
      exact not_lt_of_ge t.property.2 hcase2
    have hs2ne0 : s₂ ≠ 0 := by
      intro heq
      have h0lt : (0 : I) < s₁ := by rw [← heq]; exact hs21
      have hs1lt1 : s₁ < (1 : I) := lt_of_lt_of_le hcase2 t.property.2
      have heq_e : e s₁ = e s₂ := (height_eq_and_le_of_codingDist_eq_zero hd12).1
      rw [heq, h.contour_zero] at heq_e
      have hpos := h.contour_pos s₁ ⟨h0lt, hs1lt1⟩
      linarith
    obtain ⟨ρ, hs1ρ, hρt, hzρ, hdρ⟩ :=
      exists_right_close_of_isIncreaseTime h hinc.1 hδpos hcase2
    have h0s2 : (0 : I) < s₂ := lt_of_le_of_ne s₂.property.1 (Ne.symm hs2ne0)
    obtain ⟨ρ', h0ρ', hρ's2, hzρ', hdρ'⟩ :=
      exists_left_close_of_isIncreaseTime h hinc.2 hδpos h0s2
    have hzρ'_s1 : z ρ' < z s₁ := by linarith [hzρ', hz2]
    obtain ⟨c, hc1, hc2, hc3, _⟩ :=
      exists_branchPoint h.contour_zero h.contour_one h.e_nonneg hs1ρ hρt
    have hc_s1t : codingDist e s₁ c + codingDist e c t = codingDist e s₁ t := hc3
    have hc_ρs1 : codingDist e ρ c + codingDist e c s₁ = codingDist e ρ s₁ :=
      codingDist_path_comm hc1
    have hc_ρt : codingDist e ρ c + codingDist e c t = codingDist e ρ t := hc2
    have hs2t : s₂ < t := lt_trans hs21 hcase2
    obtain ⟨c', hc'1, hc'2, hc'3, _⟩ :=
      exists_branchPoint h.contour_zero h.contour_one h.e_nonneg hρ's2 hs2t
    have hc'_ρ's2 : codingDist e ρ' c' + codingDist e c' s₂ = codingDist e ρ' s₂ := hc'1
    have hc'_ρ't : codingDist e ρ' c' + codingDist e c' t = codingDist e ρ' t := hc'3
    have hc'_s1t : codingDist e s₁ c' + codingDist e c' t = codingDist e s₁ t :=
      path_congr_left hd21 hc'2
    have hc'_ρ's1 : codingDist e ρ' c' + codingDist e c' s₁ = codingDist e ρ' s₁ :=
      path_congr_right hd21 hc'1
    have hdsc : codingDist e s c < δ := by
      have hnn := codingDist_nonneg e ρ c
      have hle : codingDist e c s₁ ≤ codingDist e ρ s₁ := by linarith [hc_ρs1]
      have hle2 : codingDist e c s₁ ≤ codingDist e s₁ ρ := by
        rwa [codingDist_comm e ρ s₁] at hle
      calc
        codingDist e s c = codingDist e s₁ c := codingDist_eq_of_codingDist_zero_left hs1
        _ = codingDist e c s₁ := codingDist_comm e s₁ c
        _ ≤ codingDist e s₁ ρ := hle2
        _ < δ := hdρ
    have hdsc' : codingDist e s c' < δ := by
      have hnn := codingDist_nonneg e ρ' c'
      have hle : codingDist e c' s₂ ≤ codingDist e ρ' s₂ := by linarith [hc'_ρ's2]
      have hle2 : codingDist e c' s₂ ≤ codingDist e s₂ ρ' := by
        rwa [codingDist_comm e ρ' s₂] at hle
      calc
        codingDist e s c' = codingDist e s₂ c' := codingDist_eq_of_codingDist_zero_left hs2
        _ = codingDist e c' s₂ := codingDist_comm e s₂ c'
        _ ≤ codingDist e s₂ ρ' := hle2
        _ < δ := hdρ'
    have hc_st : codingDist e s c + codingDist e c t = codingDist e s t :=
      path_congr_left hs1' hc_s1t
    have hc'_st : codingDist e s c' + codingDist e c' t = codingDist e s t :=
      path_congr_left hs1' hc'_s1t
    have hdsc_pos : 0 < codingDist e s c := by
      rw [lt_iff_le_and_ne]
      refine ⟨codingDist_nonneg e s c, ?_⟩
      intro h0
      have h0sc : codingDist e s c = 0 := h0.symm
      have h0' : codingDist e c s = 0 := by rw [codingDist_comm]; exact h0sc
      have hmem : codingDist e ρ s + codingDist e s t = codingDist e ρ t := by
        have h1 : codingDist e ρ s = codingDist e ρ c :=
          (codingDist_eq_of_codingDist_zero_right (a := ρ) h0').symm
        have h2 : codingDist e c t = codingDist e s t := by
          rw [codingDist_comm e c t, codingDist_comm e s t]
          exact codingDist_eq_of_codingDist_zero_right (a := t) h0'
        linarith [h1, h2, hc_ρt]
      have hρs_ne : codingDist e ρ s ≠ 0 := by
        intro hzero
        have hze := h.z_eq_of_codingDist_eq_zero hzero
        linarith [hze, hzρ, hz1]
      obtain ⟨hfirst, _⟩ :=
        exists_visit_of_codingDist_add_eq h.contour_zero h.contour_one h.e_nonneg hρt hmem
          (by rw [codingDist_comm]; exact hρs_ne) hne
      obtain ⟨v, hv_mem, hv_zero⟩ := hfirst
      have hvsub := hSsub v hv_zero
      exact (not_lt_of_ge hvsub.2 (lt_trans hs1ρ hv_mem.1)).elim
    have hdsc'_pos : 0 < codingDist e s c' := by
      rw [lt_iff_le_and_ne]
      refine ⟨codingDist_nonneg e s c', ?_⟩
      intro h0
      have h0sc : codingDist e s c' = 0 := h0.symm
      have h0' : codingDist e c' s = 0 := by rw [codingDist_comm]; exact h0sc
      have hρ't : ρ' < t := lt_trans hρ's2 hs2t
      have hmem : codingDist e ρ' s + codingDist e s t = codingDist e ρ' t := by
        have h1 : codingDist e ρ' s = codingDist e ρ' c' :=
          (codingDist_eq_of_codingDist_zero_right (a := ρ') h0').symm
        have h2 : codingDist e c' t = codingDist e s t := by
          rw [codingDist_comm e c' t, codingDist_comm e s t]
          exact codingDist_eq_of_codingDist_zero_right (a := t) h0'
        linarith [h1, h2, hc'_ρ't]
      have hρ's_ne : codingDist e ρ' s ≠ 0 := by
        intro hzero
        have hze := h.z_eq_of_codingDist_eq_zero hzero
        linarith [hze, hzρ'_s1, hz1]
      obtain ⟨_, v, hv_out, hv_zero⟩ :=
        exists_visit_of_codingDist_add_eq h.contour_zero h.contour_one h.e_nonneg hρ't hmem
          (by rw [codingDist_comm]; exact hρ's_ne) hne
      have hvsub := hSsub v hv_zero
      exact hv_out ⟨le_trans hρ's2.le hvsub.1, le_trans hvsub.2 hcase2.le⟩
    have hzc : z s < z c := hδprop c hc_st hdsc_pos hdsc
    have hzc' : z s < z c' := hδprop c' hc'_st hdsc'_pos hdsc'
    have hsep := hsep_of_delta h hδprop hc_st hc'_st hdsc_pos hdsc hdsc'_pos hdsc' hz1
    have hzc1 : z s₁ < z c := by rwa [hz1]
    have hzc1' : z s₁ < z c' := by rwa [hz1]
    have hr' : ρ' ∉ Icc s₁ t := by
      intro hmem
      exact not_lt_of_ge hmem.1 (lt_trans hρ's2 hs21)
    have htstar : ∃ u, z u < z s₁ := h.exists_z_lt_of_eq_zero hDs1t hne1
    exact step1_contradiction h hV (Or.inl rfl) hDs1t htstar ⟨hs1ρ, hρt⟩ hr'
      hzρ hzρ'_s1 hc_s1t hc_ρs1 hc_ρt hc'_s1t hc'_ρ's1 hc'_ρ't hzc1 hzc1' hsep
  · -- Case III: t < s₂ < s₁
    have hs2ne0 : s₂ ≠ 0 := by
      intro heq
      rw [heq] at hcase3
      exact not_lt_of_ge t.property.1 hcase3
    have hs1ne1 : s₁ ≠ 1 := by
      intro heq
      have h0s2 : (0 : I) < s₂ := lt_of_le_of_lt t.property.1 hcase3
      have hs2lt1 : s₂ < (1 : I) := by rw [← heq]; exact hs21
      have heq_e : e s₂ = e s₁ := (height_eq_and_le_of_codingDist_eq_zero hd12).1.symm
      rw [heq, h.contour_one] at heq_e
      have hpos := h.contour_pos s₂ ⟨h0s2, hs2lt1⟩
      linarith
    have hs1lt1 : s₁ < (1 : I) := lt_of_le_of_ne s₁.property.2 hs1ne1
    obtain ⟨ρ, hs1ρ, hρ1, hzρ, hdρ⟩ :=
      exists_right_close_of_isIncreaseTime h hinc.1 hδpos hs1lt1
    obtain ⟨ρ', htρ', hρ's2, hzρ', hdρ'⟩ :=
      exists_left_close_of_isIncreaseTime h hinc.2 hδpos hcase3
    have hzρ'_s1 : z ρ' < z s₁ := by linarith [hzρ', hz2]
    have ht_s1 : t < s₁ := lt_trans hcase3 hs21
    obtain ⟨c, hc1, hc2, hc3, _⟩ :=
      exists_branchPoint h.contour_zero h.contour_one h.e_nonneg ht_s1 hs1ρ
    have hc_ts1 : codingDist e t c + codingDist e c s₁ = codingDist e t s₁ := hc1
    have hc_ρs1 : codingDist e ρ c + codingDist e c s₁ = codingDist e ρ s₁ :=
      codingDist_path_comm hc2
    have hc_ρt : codingDist e ρ c + codingDist e c t = codingDist e ρ t :=
      codingDist_path_comm hc3
    have hc_s1t : codingDist e s₁ c + codingDist e c t = codingDist e s₁ t :=
      codingDist_path_comm hc_ts1
    obtain ⟨c', hc'1, hc'2, hc'3, _⟩ :=
      exists_branchPoint h.contour_zero h.contour_one h.e_nonneg htρ' hρ's2
    have hc'_ρ's2 : codingDist e ρ' c' + codingDist e c' s₂ = codingDist e ρ' s₂ := hc'2
    have hc'_ρ't : codingDist e ρ' c' + codingDist e c' t = codingDist e ρ' t :=
      codingDist_path_comm hc'1
    have hc'_s2t : codingDist e s₂ c' + codingDist e c' t = codingDist e s₂ t :=
      codingDist_path_comm hc'3
    have hc'_s1t : codingDist e s₁ c' + codingDist e c' t = codingDist e s₁ t :=
      path_congr_left hd21 hc'_s2t
    have hc'_ρ's1 : codingDist e ρ' c' + codingDist e c' s₁ = codingDist e ρ' s₁ :=
      path_congr_right hd21 hc'2
    have hc'_ts1 : codingDist e t c' + codingDist e c' s₁ = codingDist e t s₁ :=
      path_congr_right hd21 hc'3
    have hdsc : codingDist e s c < δ := by
      have hnn := codingDist_nonneg e ρ c
      have hle : codingDist e c s₁ ≤ codingDist e ρ s₁ := by linarith [hc_ρs1]
      have hle2 : codingDist e c s₁ ≤ codingDist e s₁ ρ := by
        rwa [codingDist_comm e ρ s₁] at hle
      calc
        codingDist e s c = codingDist e s₁ c := codingDist_eq_of_codingDist_zero_left hs1
        _ = codingDist e c s₁ := codingDist_comm e s₁ c
        _ ≤ codingDist e s₁ ρ := hle2
        _ < δ := hdρ
    have hdsc' : codingDist e s c' < δ := by
      have hnn := codingDist_nonneg e ρ' c'
      have hle : codingDist e c' s₂ ≤ codingDist e ρ' s₂ := by linarith [hc'_ρ's2]
      have hle2 : codingDist e c' s₂ ≤ codingDist e s₂ ρ' := by
        rwa [codingDist_comm e ρ' s₂] at hle
      calc
        codingDist e s c' = codingDist e s₂ c' := codingDist_eq_of_codingDist_zero_left hs2
        _ = codingDist e c' s₂ := codingDist_comm e s₂ c'
        _ ≤ codingDist e s₂ ρ' := hle2
        _ < δ := hdρ'
    have hc_st : codingDist e s c + codingDist e c t = codingDist e s t :=
      path_congr_left hs1' hc_s1t
    have hc'_st : codingDist e s c' + codingDist e c' t = codingDist e s t :=
      path_congr_left hs1' hc'_s1t
    have hdsc_pos : 0 < codingDist e s c := by
      rw [lt_iff_le_and_ne]
      refine ⟨codingDist_nonneg e s c, ?_⟩
      intro h0
      have h0sc : codingDist e s c = 0 := h0.symm
      have h0' : codingDist e c s = 0 := by rw [codingDist_comm]; exact h0sc
      have hmem : codingDist e t s + codingDist e s ρ = codingDist e t ρ := by
        have h1 : codingDist e t c = codingDist e t s :=
          codingDist_eq_of_codingDist_zero_right (a := t) h0'
        have h2 : codingDist e ρ c = codingDist e ρ s :=
          codingDist_eq_of_codingDist_zero_right (a := ρ) h0'
        linarith [hc_ρt, h1, h2, codingDist_comm e t c, codingDist_comm e t s,
          codingDist_comm e ρ c, codingDist_comm e ρ s, codingDist_comm e t ρ]
      have hρs_ne : codingDist e s ρ ≠ 0 := by
        intro hzero
        have hze := h.z_eq_of_codingDist_eq_zero hzero
        linarith [hze, hzρ, hz1]
      have htρ : t < ρ := lt_trans ht_s1 hs1ρ
      obtain ⟨_, v, hv_out, hv_zero⟩ :=
        exists_visit_of_codingDist_add_eq h.contour_zero h.contour_one h.e_nonneg htρ hmem
          hne hρs_ne
      have hvsub := hSsub v hv_zero
      exact hv_out ⟨le_trans hcase3.le hvsub.1, le_trans hvsub.2 (le_of_lt hs1ρ)⟩
    have hdsc'_pos : 0 < codingDist e s c' := by
      rw [lt_iff_le_and_ne]
      refine ⟨codingDist_nonneg e s c', ?_⟩
      intro h0
      have h0sc : codingDist e s c' = 0 := h0.symm
      have h0' : codingDist e c' s = 0 := by rw [codingDist_comm]; exact h0sc
      have hmem : codingDist e t s + codingDist e s ρ' = codingDist e t ρ' := by
        have h1 : codingDist e t c' = codingDist e t s :=
          codingDist_eq_of_codingDist_zero_right (a := t) h0'
        have h2 : codingDist e ρ' c' = codingDist e ρ' s :=
          codingDist_eq_of_codingDist_zero_right (a := ρ') h0'
        linarith [hc'1, h1, h2, codingDist_comm e t c', codingDist_comm e t s,
          codingDist_comm e ρ' c', codingDist_comm e ρ' s, codingDist_comm e t ρ']
      have hρ'ne : codingDist e s ρ' ≠ 0 := by
        intro hzero
        have hze := h.z_eq_of_codingDist_eq_zero hzero
        linarith [hze, hzρ'_s1, hz1]
      obtain ⟨hfirst, _⟩ :=
        exists_visit_of_codingDist_add_eq h.contour_zero h.contour_one h.e_nonneg htρ' hmem
          hne hρ'ne
      obtain ⟨v, hv_mem, hv_zero⟩ := hfirst
      have hvsub := hSsub v hv_zero
      exact (not_lt_of_ge hvsub.1 (lt_trans hv_mem.2 hρ's2)).elim
    have hzc : z s < z c := hδprop c hc_st hdsc_pos hdsc
    have hzc' : z s < z c' := hδprop c' hc'_st hdsc'_pos hdsc'
    have hsep := hsep_of_delta h hδprop hc_st hc'_st hdsc_pos hdsc hdsc'_pos hdsc' hz1
    have hzc1 : z s₁ < z c := by rwa [hz1]
    have hzc1' : z s₁ < z c' := by rwa [hz1]
    have hDts1 : D (t, s₁) = 0 := by
      rw [h.isPseudoDist.symm t s₁]
      exact hDs1t
    have htstar : ∃ u, z u < z s₁ := h.exists_z_lt_of_eq_zero hDs1t hne1
    have hr_in : t < ρ' ∧ ρ' < s₁ := ⟨htρ', lt_trans hρ's2 hs21⟩
    have hr_out : ρ ∉ Icc t s₁ := by
      intro hmem
      exact not_lt_of_ge hmem.2 hs1ρ
    have hsep' : ∀ w, codingDist e c' w + codingDist e w c = codingDist e c' c →
        D (w, s₁) ≠ 0 := by
      intro w hw
      rw [codingDist_comm e c' w, codingDist_comm e w c, codingDist_comm e c' c, add_comm] at hw
      exact hsep w hw
    exact step1_contradiction h hV (Or.inr rfl) hDts1 htstar hr_in hr_out
      hzρ'_s1 hzρ hc'_ts1 hc'_ρ't hc'_ρ's1 hc_ts1 hc_ρt hc_ρs1 hzc1' hzc1 hsep'

private theorem step2_unique_visit {e z : C(I, ℝ)} {D : C(I × I, ℝ)}
    (h : IsLimitCode e z D)
    (hV : ∀ s, ∃ C : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      volume.real {t : I | D (s, t) ≤ ε} ≤ C * ε ^ (7 / 2 : ℝ))
    {s t : I} (hst : D (s, t) = 0) (hne : codingDist e s t ≠ 0) :
    ∀ r, codingDist e s r = 0 → r = s := by
  intro r hsr
  by_contra hrs
  obtain ⟨s₁, s₂, hs1, hs2, _, hgap⟩ := exists_gap_data hne hsr hrs
  rcases hgap with hcaseI | hcaseII
  · exact step2_case_I h hV hst hne hs1 hs2 hcaseI.1 hcaseI.2.1 hcaseI.2.2
  · exact step2_case_II h hV hst hne hs1 hs2 hcaseII.1 hcaseII.2.1 hcaseII.2.2

private lemma z_lt_of_three_visits {e z : C(I, ℝ)} {D : C(I × I, ℝ)}
    (h : IsLimitCode e z D) {s t c r : I}
    (hst : D (s, t) = 0)
    (hc_st : codingDist e s c + codingDist e c t = codingDist e s t)
    (hcs : codingDist e c s ≠ 0)
    (hvis : codingDist e c s ≠ 0 → codingDist e c r ≠ 0 → codingDist e c t ≠ 0 →
      ∃ a b c', a < b ∧ b < c' ∧ codingDist e a b = 0 ∧ codingDist e b c' = 0 ∧
        codingDist e c b = 0)
    (hr : codingDist e c r ≠ 0) (ht : codingDist e c t ≠ 0) :
    z s < z c := by
  obtain ⟨a, b, c', hab, hbc', hab0, hbc'0, hcb0⟩ := hvis hcs hr ht
  set L := codingDist e c s with hL
  have hLpos : 0 < L := lt_of_le_of_ne (codingDist_nonneg e c s) (Ne.symm hcs)
  have hf : IsTreeArc e (treeArc e c s) 0 L := isTreeArc_treeArc h.contour_zero h.e_nonneg c s
  have hf0b : codingDist e (treeArc e c s 0) b = 0 :=
    codingDist_eq_zero_of_two_zero (by rw [codingDist_comm]; exact codingDist_treeArc_zero c s)
      hcb0
  obtain ⟨w, hw_mem, hw_lt⟩ :=
    h.branch_exists_lt a b c' hab hbc' hab0 hbc'0 (treeArc e c s) 0 L hLpos hf hf0b
  have hw_Icc : w ∈ Icc (0 : ℝ) (codingDist e c s) := by
    rw [hL] at hw_mem
    exact ⟨hw_mem.1.le, hw_mem.2⟩
  have hfw_path : codingDist e c (treeArc e c s w) + codingDist e (treeArc e c s w) s =
      codingDist e c s := (treeArc_mem_path h.contour_zero h.e_nonneg c s hw_Icc).2.2
  have hpath_s : codingDist e s s + codingDist e s t = codingDist e s t := by
    rw [codingDist_self, zero_add]
  have hfw_st : codingDist e s (treeArc e c s w) + codingDist e (treeArc e c s w) t =
      codingDist e s t :=
    (codingDist_add_eq_of_mem_of_mem (p := s) (q := t) (y := c) (y' := s)
      (w := treeArc e c s w) hc_st hpath_s hfw_path).1
  have hle_b : z s ≤ z (treeArc e c s w) := h.le_z_of_mem_path hst hfw_st
  have hzb : z b = z c := (h.z_eq_of_codingDist_eq_zero hcb0).symm
  linarith [hw_lt, hle_b, hzb]

private lemma mem_path_of_codingDist_zero {e : C(I, ℝ)} {p q c u : I}
    (hpath : codingDist e p c + codingDist e c q = codingDist e p q)
    (hzero : codingDist e c u = 0) :
    codingDist e p u + codingDist e u q = codingDist e p q := by
  have h1 : codingDist e p c = codingDist e p u :=
    codingDist_eq_of_codingDist_zero_right (a := p) hzero
  have h2 : codingDist e c q = codingDist e u q := by
    rw [codingDist_comm e c q, codingDist_comm e u q]
    exact codingDist_eq_of_codingDist_zero_right (a := q) hzero
  linarith [hpath, h1, h2]

private lemma codingDist_ne_zero_of_z_lt {e z : C(I, ℝ)} {D : C(I × I, ℝ)}
    (h : IsLimitCode e z D) {a b : I} (hlt : z b < z a) : codingDist e a b ≠ 0 := by
  intro h0
  have hze := h.z_eq_of_codingDist_eq_zero h0
  linarith

private theorem step3_sorted {e z : C(I, ℝ)} {D : C(I × I, ℝ)}
    (h : IsLimitCode e z D)
    (hV : ∀ s, ∃ C : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      volume.real {t : I | D (s, t) ≤ ε} ≤ C * ε ^ (7 / 2 : ℝ))
    {s t : I} (hst : D (s, t) = 0) (hne : codingDist e s t ≠ 0) (hlt : s < t) :
    (∀ r ∈ Icc s t, z s ≤ z r) ∨ ∀ r, r ∉ Ioo s t → z s ≤ z r := by
  by_contra hnot
  rw [not_or] at hnot
  obtain ⟨hnot1, hnot2⟩ := hnot
  push Not at hnot1 hnot2
  obtain ⟨r, hr_mem, hzr_lt⟩ := hnot1
  obtain ⟨r', hr'_not, hzr'_lt⟩ := hnot2
  have hzst : z s = z t := h.z_eq_of_eq_zero hst
  have hsr : s < r := lt_of_le_of_ne hr_mem.1 (fun heq => by
    rw [heq] at hzr_lt
    exact lt_irrefl _ hzr_lt)
  have hrt : r < t := lt_of_le_of_ne hr_mem.2 (fun heq => by
    have : z r = z s := by rw [heq]; exact hzst.symm
    linarith)
  have hr'_ne_s : r' ≠ s := by
    intro heq
    rw [heq] at hzr'_lt
    exact lt_irrefl _ hzr'_lt
  have hr'_ne_t : r' ≠ t := by
    intro heq
    rw [heq] at hzr'_lt
    linarith
  have hr'_out_or : r' < s ∨ t < r' := by
    by_cases h1 : r' < s
    · exact Or.inl h1
    · right
      have hsle : s ≤ r' := le_of_not_gt h1
      by_contra h2
      have hrle : r' ≤ t := le_of_not_gt h2
      exact hr'_not ⟨lt_of_le_of_ne hsle (Ne.symm hr'_ne_s), lt_of_le_of_ne hrle hr'_ne_t⟩
  have hr'_out : r' ∉ Icc s t := by
    rintro ⟨h1, h2⟩
    rcases hr'_out_or with hlt' | hgt'
    · exact not_lt_of_ge h1 hlt'
    · exact not_lt_of_ge h2 hgt'
  have hstep2_s : ∀ u, codingDist e s u = 0 → u = s :=
    step2_unique_visit h hV hst hne
  have hDts : D (t, s) = 0 := by
    rw [h.isPseudoDist.symm t s]
    exact hst
  have hne_ts : codingDist e t s ≠ 0 := by rwa [codingDist_comm]
  have hstep2_t : ∀ u, codingDist e t u = 0 → u = t :=
    step2_unique_visit h hV hDts hne_ts
  obtain ⟨c, hc1, hc2, hc3, hvis⟩ :=
    exists_branchPoint h.contour_zero h.contour_one h.e_nonneg hsr hrt
  have hc_st : codingDist e s c + codingDist e c t = codingDist e s t := hc3
  have hc_rs : codingDist e r c + codingDist e c s = codingDist e r s :=
    codingDist_path_comm hc1
  have hc_rt : codingDist e r c + codingDist e c t = codingDist e r t := hc2
  obtain ⟨c', hc'_st, hc'_r's, hc'_r't, hvis'⟩ :
      ∃ y : I,
        codingDist e s y + codingDist e y t = codingDist e s t ∧
        codingDist e r' y + codingDist e y s = codingDist e r' s ∧
        codingDist e r' y + codingDist e y t = codingDist e r' t ∧
        (codingDist e y s ≠ 0 → codingDist e y r' ≠ 0 → codingDist e y t ≠ 0 →
          ∃ a b c'', a < b ∧ b < c'' ∧ codingDist e a b = 0 ∧
            codingDist e b c'' = 0 ∧ codingDist e y b = 0) := by
    rcases hr'_out_or with hr's | htr'
    · obtain ⟨y, hy1, hy2, hy3, hyvis⟩ :=
        exists_branchPoint h.contour_zero h.contour_one h.e_nonneg hr's hlt
      exact ⟨y, hy2, hy1, hy3, fun hs' hr'' ht' => hyvis hr'' hs' ht'⟩
    · obtain ⟨y, hy1, hy2, hy3, hyvis⟩ :=
        exists_branchPoint h.contour_zero h.contour_one h.e_nonneg hlt htr'
      exact ⟨y, hy1, codingDist_path_comm hy3, codingDist_path_comm hy2,
        fun hs' hr'' ht' => hyvis hs' ht' hr''⟩
  have hle_zc : z s ≤ z c := h.le_z_of_mem_path hst hc_st
  have hle_zc' : z s ≤ z c' := h.le_z_of_mem_path hst hc'_st
  have hc_r_ne : codingDist e c r ≠ 0 := codingDist_ne_zero_of_z_lt h (by linarith)
  have hc'_r'_ne : codingDist e c' r' ≠ 0 := codingDist_ne_zero_of_z_lt h (by linarith)
  have hc_s_ne : codingDist e c s ≠ 0 := by
    intro h0
    have hmem : codingDist e r s + codingDist e s t = codingDist e r t :=
      mem_path_of_codingDist_zero hc_rt h0
    have hsr_ne : codingDist e s r ≠ 0 := codingDist_ne_zero_of_z_lt h hzr_lt
    obtain ⟨⟨v, hv_mem, hv_zero⟩, _⟩ :=
      exists_visit_of_codingDist_add_eq h.contour_zero h.contour_one h.e_nonneg hrt hmem
        hsr_ne hne
    have hv_ne_s : v ≠ s := by
      intro heq
      rw [heq] at hv_mem
      exact not_lt_of_ge hv_mem.1.le hsr
    exact hv_ne_s (hstep2_s v hv_zero)
  have hc_t_ne : codingDist e c t ≠ 0 := by
    intro h0
    have hmem_r_s : codingDist e r t + codingDist e t s = codingDist e r s :=
      mem_path_of_codingDist_zero hc_rs h0
    have hmem_s_r : codingDist e s t + codingDist e t r = codingDist e s r := by
      linarith [hmem_r_s, codingDist_comm e r t, codingDist_comm e t s, codingDist_comm e r s]
    have htr_ne : codingDist e t r ≠ 0 := codingDist_ne_zero_of_z_lt h (by linarith)
    obtain ⟨⟨v, hv_mem, hv_zero⟩, _⟩ :=
      exists_visit_of_codingDist_add_eq h.contour_zero h.contour_one h.e_nonneg hsr hmem_s_r
        hne_ts htr_ne
    have hv_ne_t : v ≠ t := by
      intro heq
      rw [heq] at hv_mem
      exact not_lt_of_ge hv_mem.2.le hrt
    exact hv_ne_t (hstep2_t v hv_zero)
  have hc'_s_ne : codingDist e c' s ≠ 0 := by
    intro h0
    have hmem : codingDist e r' s + codingDist e s t = codingDist e r' t :=
      mem_path_of_codingDist_zero hc'_r't h0
    have hr's_ne : codingDist e s r' ≠ 0 := codingDist_ne_zero_of_z_lt h hzr'_lt
    rcases hr'_out_or with hr's | htr'
    · have hr't : r' < t := lt_trans hr's hlt
      obtain ⟨_, v, hv_out, hv_zero⟩ :=
        exists_visit_of_codingDist_add_eq h.contour_zero h.contour_one h.e_nonneg hr't hmem
          hr's_ne hne
      have hv_ne_s : v ≠ s := by
        intro heq
        apply hv_out
        rw [heq]
        exact ⟨hr's.le, hlt.le⟩
      exact hv_ne_s (hstep2_s v hv_zero)
    · have hmem' : codingDist e t s + codingDist e s r' = codingDist e t r' :=
        codingDist_path_comm hmem
      obtain ⟨⟨v, hv_mem, hv_zero⟩, _⟩ :=
        exists_visit_of_codingDist_add_eq h.contour_zero h.contour_one h.e_nonneg htr' hmem'
          hne hr's_ne
      have hv_ne_s : v ≠ s := by
        intro heq
        rw [heq] at hv_mem
        exact not_lt_of_ge hv_mem.1.le hlt
      exact hv_ne_s (hstep2_s v hv_zero)
  have hc'_t_ne : codingDist e c' t ≠ 0 := by
    intro h0
    have hmem_r's : codingDist e r' t + codingDist e t s = codingDist e r' s :=
      mem_path_of_codingDist_zero hc'_r's h0
    have htr'_ne : codingDist e t r' ≠ 0 := codingDist_ne_zero_of_z_lt h (by linarith)
    rcases hr'_out_or with hr's | htr'
    · obtain ⟨⟨v, hv_mem, hv_zero⟩, _⟩ :=
        exists_visit_of_codingDist_add_eq h.contour_zero h.contour_one h.e_nonneg hr's hmem_r's
          htr'_ne hne_ts
      have hv_ne_t : v ≠ t := by
        intro heq
        rw [heq] at hv_mem
        exact not_lt_of_ge hv_mem.2.le hlt
      exact hv_ne_t (hstep2_t v hv_zero)
    · have hsr' : s < r' := lt_trans hlt htr'
      have hmem_sr' : codingDist e s t + codingDist e t r' = codingDist e s r' := by
        linarith [hmem_r's, codingDist_comm e r' t, codingDist_comm e t s, codingDist_comm e r' s]
      obtain ⟨_, v, hv_out, hv_zero⟩ :=
        exists_visit_of_codingDist_add_eq h.contour_zero h.contour_one h.e_nonneg hsr' hmem_sr'
          hne_ts htr'_ne
      have hv_ne_t : v ≠ t := by
        intro heq
        apply hv_out
        rw [heq]
        exact ⟨hlt.le, htr'.le⟩
      exact hv_ne_t (hstep2_t v hv_zero)
  have hzc : z s < z c :=
    z_lt_of_three_visits (r := r) h hst hc_st hc_s_ne hvis hc_r_ne hc_t_ne
  have hzc' : z s < z c' :=
    z_lt_of_three_visits (r := r') h hst hc'_st hc'_s_ne hvis' hc'_r'_ne hc'_t_ne
  have hsc_ne : codingDist e s c ≠ 0 := fun h0 => by
    have hze := h.z_eq_of_codingDist_eq_zero h0
    linarith
  have hsc'_ne : codingDist e s c' ≠ 0 := fun h0 => by
    have hze := h.z_eq_of_codingDist_eq_zero h0
    linarith
  have hct_pos : 0 < codingDist e c t :=
    lt_of_le_of_ne (codingDist_nonneg e c t) (Ne.symm hc_t_ne)
  have hc't_pos : 0 < codingDist e c' t :=
    lt_of_le_of_ne (codingDist_nonneg e c' t) (Ne.symm hc'_t_ne)
  have hdc_pos : 0 < codingDist e s c :=
    lt_of_le_of_ne (codingDist_nonneg e s c) (Ne.symm hsc_ne)
  have hdc'_pos : 0 < codingDist e s c' :=
    lt_of_le_of_ne (codingDist_nonneg e s c') (Ne.symm hsc'_ne)
  have hdc_lt : codingDist e s c < codingDist e s t := by linarith [hc_st, hct_pos]
  have hdc'_lt : codingDist e s c' < codingDist e s t := by linarith [hc'_st, hc't_pos]
  have hsep : ∀ w, codingDist e c w + codingDist e w c' = codingDist e c c' → D (w, s) ≠ 0 := by
    intro w hw hDws
    obtain ⟨hw_st, hmem⟩ :=
      codingDist_add_eq_of_mem_of_mem (p := s) (q := t) (y := c) (y' := c') hc_st hc'_st hw
    rw [Set.mem_uIcc] at hmem
    have hdsw_pos : 0 < codingDist e s w := by
      rcases hmem with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
    have hdsw_lt : codingDist e s w < codingDist e s t := by
      rcases hmem with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith
    have hws_ne : codingDist e w s ≠ 0 := by
      rw [codingDist_comm]
      exact ne_of_gt hdsw_pos
    have hwt_ne : codingDist e w t ≠ 0 := by
      intro h0
      have : codingDist e s w = codingDist e s t := by linarith [hw_st, h0]
      linarith
    obtain ⟨⟨v, hv_mem, hv_zero⟩, v', hv'_out, hv'_zero⟩ :=
      exists_visit_of_codingDist_add_eq h.contour_zero h.contour_one h.e_nonneg hlt hw_st
        hws_ne hwt_ne
    have hv_ne_or : v ≠ w ∨ v' ≠ w := by
      by_cases hv : v = w
      · right
        intro hvw
        apply hv'_out
        rw [hvw, ← hv]
        exact ⟨hv_mem.1.le, hv_mem.2.le⟩
      · exact Or.inl hv
    have hne_w := step2_unique_visit h hV hDws hws_ne
    rcases hv_ne_or with hv_ne | hv'_ne
    · exact hv_ne (hne_w v hv_zero)
    · exact hv'_ne (hne_w v' hv'_zero)
  have htstar : ∃ u, z u < z s := h.exists_z_lt_of_eq_zero hst hne
  exact step1_contradiction h hV (Or.inl rfl) hst htstar ⟨hsr, hrt⟩ hr'_out
    hzr_lt hzr'_lt hc_st hc_rs hc_rt hc'_st hc'_r's hc'_r't hzc hzc' hsep

/-- **The points at distance zero.** Let the balls of radius `ε` for the limit distance have a
volume of order at most `ε ^ (7 / 2)`. If two times `s` and `t` are at distance `0` and do not
code the same point of the tree, then both code leaves, and the labels are at least that of `s`
on one of the two arcs between `s` and `t`. -/
theorem IsLimitCode.leaf_and_forall_le_of_eq_zero {e z : C(I, ℝ)} {D : C(I × I, ℝ)}
    (h : IsLimitCode e z D)
    (hV : ∀ s, ∃ C : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      volume.real {t : I | D (s, t) ≤ ε} ≤ C * ε ^ (7 / 2 : ℝ))
    {s t : I} (hst : D (s, t) = 0) (hne : codingDist e s t ≠ 0) :
    (∀ r, codingDist e s r = 0 → r = s) ∧ (∀ r, codingDist e t r = 0 → r = t) ∧
      ((∀ r ∈ uIcc s t, z s ≤ z r) ∨
        ∀ r, r ∉ Ioo (min s t) (max s t) → z s ≤ z r) := by
  have h1 : ∀ r, codingDist e s r = 0 → r = s := step2_unique_visit h hV hst hne
  have hDts : D (t, s) = 0 := by
    rw [h.isPseudoDist.symm t s]
    exact hst
  have hne_ts : codingDist e t s ≠ 0 := by rwa [codingDist_comm]
  have h2 : ∀ r, codingDist e t r = 0 → r = t := step2_unique_visit h hV hDts hne_ts
  have hzst : z s = z t := h.z_eq_of_eq_zero hst
  have hst_ne : s ≠ t := fun heq => hne (by rw [heq, codingDist_self])
  refine ⟨h1, h2, ?_⟩
  rcases lt_or_gt_of_ne hst_ne with hlt | hgt
  · have hs := step3_sorted h hV hst hne hlt
    rw [Set.uIcc_of_le hlt.le, min_eq_left hlt.le, max_eq_right hlt.le]
    exact hs
  · have hs := step3_sorted h hV hDts hne_ts hgt
    have huIcc : uIcc s t = Icc t s := by
      rw [Set.uIcc_comm, Set.uIcc_of_le hgt.le]
    rw [huIcc, min_eq_right hgt.le, max_eq_left hgt.le, hzst]
    exact hs

end BrownianMap

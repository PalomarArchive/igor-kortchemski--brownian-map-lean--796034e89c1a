/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Identification.ZeroSet

/-!
# Confluence near the geodesic from the root to the point of least label

The set `farArcs q r` of limit codes is closed, and a limit code whose balls of radius `ε` have
a volume of order at most `ε ^ (7 / 2)` is outside `farArcs q r` for some `r > 0`. Outside
`farArcs q r`, for times `u`, `v` whose labels are the least so far with `z v ≤ z u - q`, every time
`y` at distance at most `r` from `u` has `D (y, v) = z y - z v`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped unitInterval
open BGW.ContinuumTrees.Coding

namespace BrownianMap

/-- The codes for which some time `y` is at distance at most `r` from a time `u` whose label is the
least on `[0, u]`, while both arcs between `y` and `u` go down to a label at most `z u - q`. -/
def farArcs (q r : ℝ) : Set (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)) :=
  {x | ∃ u y : I, (∀ s ≤ u, x.2.1 u ≤ x.2.1 s) ∧ x.2.2 (y, u) ≤ r ∧
    (∃ a ∈ uIcc y u, x.2.1 a ≤ x.2.1 u - q) ∧
    ∃ b, b ∉ Ioo (min y u) (max y u) ∧ x.2.1 b ≤ x.2.1 u - q}

private abbrev CodeSpace := C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)
private abbrev Params := I × I × I × I

private lemma forall_le_iff_min (z : C(I, ℝ)) (u : I) :
    (∀ s ≤ u, z u ≤ z s) ↔ ∀ s : I, z u ≤ z (min s u) := by
  constructor
  · intro h s
    rcases le_total s u with hsu | hus
    · rw [min_eq_left hsu]; exact h s hsu
    · rw [min_eq_right hus]
  · intro h s hs
    have := h s
    rwa [min_eq_left hs] at this

private lemma isClosed_farArcs_aux (q r : ℝ) :
    IsClosed {p : CodeSpace × Params |
      (∀ s : I, p.1.2.1 p.2.1 ≤ p.1.2.1 (min s p.2.1)) ∧
      p.1.2.2 (p.2.2.1, p.2.1) ≤ r ∧
      p.2.2.2.1 ∈ uIcc p.2.2.1 p.2.1 ∧
      p.1.2.1 p.2.2.2.1 ≤ p.1.2.1 p.2.1 - q ∧
      p.2.2.2.2 ∉ Ioo (min p.2.2.1 p.2.1) (max p.2.2.1 p.2.1) ∧
      p.1.2.1 p.2.2.2.2 ≤ p.1.2.1 p.2.1 - q} := by
  have hrad : IsClosed {p : CodeSpace × Params |
      ∀ s : I, p.1.2.1 p.2.1 ≤ p.1.2.1 (min s p.2.1)} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun s => isClosed_le (by fun_prop) (by fun_prop)
  have hD : IsClosed {p : CodeSpace × Params | p.1.2.2 (p.2.2.1, p.2.1) ≤ r} :=
    isClosed_le (by fun_prop) continuous_const
  have ha : IsClosed {p : CodeSpace × Params | p.2.2.2.1 ∈ uIcc p.2.2.1 p.2.1} := by
    have hset : {p : CodeSpace × Params | p.2.2.2.1 ∈ uIcc p.2.2.1 p.2.1} =
        {p | min p.2.2.1 p.2.1 ≤ p.2.2.2.1} ∩
          {p | p.2.2.2.1 ≤ max p.2.2.1 p.2.1} := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, ← Icc_min_max, Set.mem_Icc]
    rw [hset]
    exact (isClosed_le (by fun_prop) (by fun_prop)).inter
      (isClosed_le (by fun_prop) (by fun_prop))
  have hza : IsClosed {p : CodeSpace × Params |
      p.1.2.1 p.2.2.2.1 ≤ p.1.2.1 p.2.1 - q} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have hb : IsClosed {p : CodeSpace × Params |
      p.2.2.2.2 ∉ Ioo (min p.2.2.1 p.2.1) (max p.2.2.1 p.2.1)} := by
    have hset : {p : CodeSpace × Params |
        p.2.2.2.2 ∉ Ioo (min p.2.2.1 p.2.1) (max p.2.2.1 p.2.1)} =
        {p | p.2.2.2.2 ≤ min p.2.2.1 p.2.1} ∪
          {p | max p.2.2.1 p.2.1 ≤ p.2.2.2.2} := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ioo, not_and_or, not_lt]
    rw [hset]
    exact (isClosed_le (by fun_prop) (by fun_prop)).union
      (isClosed_le (by fun_prop) (by fun_prop))
  have hzb : IsClosed {p : CodeSpace × Params |
      p.1.2.1 p.2.2.2.2 ≤ p.1.2.1 p.2.1 - q} :=
    isClosed_le (by fun_prop) (by fun_prop)
  rw [Set.ofPred_and, Set.ofPred_and, Set.ofPred_and, Set.ofPred_and, Set.ofPred_and]
  exact hrad.inter (hD.inter (ha.inter (hza.inter (hb.inter hzb))))

/-- The set `farArcs q r` is closed. -/
theorem isClosed_farArcs (q r : ℝ) : IsClosed (farArcs q r) := by
  have hS := isClosed_farArcs_aux q r
  have himg : farArcs q r = Prod.fst '' {p : CodeSpace × Params |
      (∀ s : I, p.1.2.1 p.2.1 ≤ p.1.2.1 (min s p.2.1)) ∧
      p.1.2.2 (p.2.2.1, p.2.1) ≤ r ∧
      p.2.2.2.1 ∈ uIcc p.2.2.1 p.2.1 ∧
      p.1.2.1 p.2.2.2.1 ≤ p.1.2.1 p.2.1 - q ∧
      p.2.2.2.2 ∉ Ioo (min p.2.2.1 p.2.1) (max p.2.2.1 p.2.1) ∧
      p.1.2.1 p.2.2.2.2 ≤ p.1.2.1 p.2.1 - q} := by
    ext x
    constructor
    · rintro ⟨u, y, hu, hy, ⟨a, ha, hza⟩, ⟨b, hb, hzb⟩⟩
      refine ⟨(x, (u, y, a, b)), ?_, rfl⟩
      exact ⟨(forall_le_iff_min x.2.1 u).1 hu, hy, ha, hza, hb, hzb⟩
    · rintro ⟨⟨x', u, y, a, b⟩, hp, rfl⟩
      exact ⟨u, y, (forall_le_iff_min x'.2.1 u).2 hp.1, hp.2.1,
        ⟨a, hp.2.2.1, hp.2.2.2.1⟩, ⟨b, hp.2.2.2.2.1, hp.2.2.2.2.2⟩⟩
  rw [himg]
  exact isClosedMap_fst_of_compactSpace _ hS

/-- **Confluence towards the least label.** For a limit code outside `farArcs q r`, the simple
geodesic from the root to the point of least label also gives, from its label `z u - q` on, the
distances to all times at distance at most `r` from `u`. -/
theorem IsLimitCode.eq_sub_of_notMem_farArcs {e z : C(I, ℝ)} {D : C(I × I, ℝ)}
    (h : IsLimitCode e z D) {q r : ℝ} (hx : (e, z, D) ∉ farArcs q r)
    {u v y : I} (hu : ∀ s ≤ u, z u ≤ z s) (hv : ∀ s ≤ v, z v ≤ z s)
    (huv : z v ≤ z u - q) (hy : D (y, u) ≤ r) : D (y, v) = z y - z v := by
  have hq : 0 < q := by
    by_contra hqle
    have hqle' : q ≤ 0 := not_lt.mp hqle
    apply hx
    have hu_notMem : u ∉ Ioo (min y u) (max y u) := by
      rcases le_total y u with hyu | huy
      · rw [min_eq_left hyu, max_eq_right hyu]; simp
      · rw [min_eq_right huy, max_eq_left huy]; simp
    exact ⟨u, y, hu, hy, ⟨u, right_mem_uIcc, by linarith⟩, ⟨u, hu_notMem, by linarith⟩⟩
  have hzlt : z v < z u := by linarith
  have huv_lt : u < v := by
    by_contra h
    have hvu : v ≤ u := not_lt.mp h
    have := hu v hvu
    linarith
  have hnot : ¬ ((∃ a ∈ uIcc y u, z a ≤ z u - q) ∧
      ∃ b, b ∉ Ioo (min y u) (max y u) ∧ z b ≤ z u - q) := by
    intro hconj
    exact hx ⟨u, y, hu, hy, hconj⟩
  have hcases : (∀ a ∈ uIcc y u, z u - q < z a) ∨
      (∀ b, b ∉ Ioo (min y u) (max y u) → z u - q < z b) := by
    by_cases h1 : ∃ a ∈ uIcc y u, z a ≤ z u - q
    · right
      intro b hb
      by_contra hle
      have hle' : z b ≤ z u - q := not_lt.mp hle
      exact hnot ⟨h1, ⟨b, hb, hle'⟩⟩
    · left
      intro a ha
      by_contra hle
      have hle' : z a ≤ z u - q := not_lt.mp hle
      exact h1 ⟨a, ha, hle'⟩
  have hD_upper : D (y, v) ≤ z y - z v := by
    rcases hcases with h1 | h2
    · have hzv : ∀ r ∈ uIcc y v, z v ≤ z r := by
        intro r hr
        rcases Set.uIcc_subset_uIcc_union_uIcc (a := y) (b := u) (c := v) hr with hryu | hruv
        · have := h1 r hryu
          linarith
        · rw [Set.uIcc_of_le huv_lt.le] at hruv
          exact hv r hruv.2
      rcases le_total y v with hyv | hvy
      · have hle := h.le_add_sub y v (z v) hyv
          (Or.inl fun r hyr hrv => hzv r (by
            rw [Set.uIcc_of_le hyv]
            exact ⟨hyr, hrv⟩))
        linarith
      · have hle := h.le_add_sub v y (z v) hvy
          (Or.inl fun r hvr hry => hzv r (by
            rw [Set.uIcc_comm, Set.uIcc_of_le hvy]
            exact ⟨hvr, hry⟩))
        rw [h.isPseudoDist.symm y v]
        linarith
    · have hv_mem : v ∈ Ioo (min y u) (max y u) := by
        by_contra hv_not
        have := h2 v hv_not
        linarith
      have hvy : v < y := by
        have hlt_max : v < max y u := hv_mem.2
        rcases le_total y u with hyu | huy
        · rw [max_eq_right hyu] at hlt_max
          exact (lt_asymm huv_lt hlt_max).elim
        · rw [max_eq_left huy] at hlt_max
          exact hlt_max
      have hzv2 : ∀ r, r ≤ v ∨ y ≤ r → z v ≤ z r := by
        intro r hr
        rcases hr with hrv | hyr
        · exact hv r hrv
        · have hnotmem : r ∉ Ioo (min y u) (max y u) := by
            have hmin : min y u = u := min_eq_right (le_of_lt (lt_trans huv_lt hvy))
            have hmax : max y u = y := max_eq_left (le_of_lt (lt_trans huv_lt hvy))
            rw [hmin, hmax]
            exact fun hmem => not_lt_of_ge hyr hmem.2
          have := h2 r hnotmem
          linarith
      have hle := h.le_add_sub v y (z v) hvy.le (Or.inr hzv2)
      rw [h.isPseudoDist.symm y v]
      linarith
  have hD_lower : z y - z v ≤ D (y, v) := by
    have h1 := h.abs_sub_le y v
    linarith [le_abs_self (z y - z v)]
  exact le_antisymm hD_upper hD_lower

private lemma IsLimitCode.z_one_eq_zero {e z : C(I, ℝ)} {D : C(I × I, ℝ)}
    (h : IsLimitCode e z D) : z 1 = 0 := by
  have hmin : intervalMin e 0 1 = 0 := by
    apply le_antisymm
    · simpa [h.contour_zero] using intervalMin_le_left e (0 : I) (1 : I)
    · apply le_intervalMin
      intro r _
      exact h.e_nonneg r
  have hcd : codingDist e 0 1 = 0 := by
    rw [codingDist, h.contour_zero, h.contour_one, hmin]
    ring
  have hD01 : D ((0 : I), 1) = 0 := h.eq_zero_of_codingDist 0 1 hcd
  have habs := h.abs_sub_le (0 : I) 1
  rw [hD01] at habs
  have hdiff : z 0 - z 1 = 0 := abs_eq_zero.mp (le_antisymm habs (abs_nonneg _))
  rw [h.label_zero] at hdiff
  linarith

private lemma isClosed_limitParams (z : C(I, ℝ)) (q : ℝ) :
    IsClosed {p : I × I × I × I |
      (∀ s : I, z p.1 ≤ z (min s p.1)) ∧
      p.2.2.1 ∈ uIcc p.2.1 p.1 ∧
      z p.2.2.1 ≤ z p.1 - q ∧
      p.2.2.2 ∉ Ioo (min p.2.1 p.1) (max p.2.1 p.1) ∧
      z p.2.2.2 ≤ z p.1 - q} := by
  have hrad : IsClosed {p : I × I × I × I | ∀ s : I, z p.1 ≤ z (min s p.1)} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun s => isClosed_le (by fun_prop) (by fun_prop)
  have ha : IsClosed {p : I × I × I × I | p.2.2.1 ∈ uIcc p.2.1 p.1} := by
    have hset : {p : I × I × I × I | p.2.2.1 ∈ uIcc p.2.1 p.1} =
        {p | min p.2.1 p.1 ≤ p.2.2.1} ∩ {p | p.2.2.1 ≤ max p.2.1 p.1} := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, ← Icc_min_max, Set.mem_Icc]
    rw [hset]
    exact (isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop))
  have hza : IsClosed {p : I × I × I × I | z p.2.2.1 ≤ z p.1 - q} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have hb : IsClosed {p : I × I × I × I | p.2.2.2 ∉ Ioo (min p.2.1 p.1) (max p.2.1 p.1)} := by
    have hset : {p : I × I × I × I | p.2.2.2 ∉ Ioo (min p.2.1 p.1) (max p.2.1 p.1)} =
        {p | p.2.2.2 ≤ min p.2.1 p.1} ∪ {p | max p.2.1 p.1 ≤ p.2.2.2} := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ioo, not_and_or, not_lt]
    rw [hset]
    exact (isClosed_le (by fun_prop) (by fun_prop)).union (isClosed_le (by fun_prop) (by fun_prop))
  have hzb : IsClosed {p : I × I × I × I | z p.2.2.2 ≤ z p.1 - q} :=
    isClosed_le (by fun_prop) (by fun_prop)
  rw [Set.ofPred_and, Set.ofPred_and, Set.ofPred_and, Set.ofPred_and]
  exact hrad.inter (ha.inter (hza.inter (hb.inter hzb)))

/-- A limit code whose balls of radius `ε` have a volume of order at most `ε ^ (7 / 2)` is not in
all sets `farArcs q r`, `r > 0`. -/
theorem IsLimitCode.exists_notMem_farArcs {e z : C(I, ℝ)} {D : C(I × I, ℝ)}
    (h : IsLimitCode e z D)
    (hV : ∀ s, ∃ C : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      volume.real {t : I | D (s, t) ≤ ε} ≤ C * ε ^ (7 / 2 : ℝ))
    {q : ℝ} (hq : 0 < q) : ∃ r > 0, (e, z, D) ∉ farArcs q r := by
  by_contra hnot
  push Not at hnot
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / (n + 1 : ℝ) := fun n => by positivity
  have h_exists : ∀ n : ℕ, ∃ p : I × I × I × I,
      (∀ s ≤ p.1, z p.1 ≤ z s) ∧
      D (p.2.1, p.1) ≤ 1 / (n + 1 : ℝ) ∧
      p.2.2.1 ∈ uIcc p.2.1 p.1 ∧
      z p.2.2.1 ≤ z p.1 - q ∧
      p.2.2.2 ∉ Ioo (min p.2.1 p.1) (max p.2.1 p.1) ∧
      z p.2.2.2 ≤ z p.1 - q := by
    intro n
    obtain ⟨u, y, hu, hy, ⟨a, ha, hza⟩, ⟨b, hb, hzb⟩⟩ :=
      hnot (1 / (n + 1 : ℝ)) (hpos n)
    exact ⟨(u, y, a, b), hu, hy, ha, hza, hb, hzb⟩
  choose x hx using h_exists
  obtain ⟨p, φ, hφ_mono, hφ_tendsto⟩ := CompactSpace.tendsto_subseq x
  have hpT : p ∈ {p : I × I × I × I |
      (∀ s : I, z p.1 ≤ z (min s p.1)) ∧
      p.2.2.1 ∈ uIcc p.2.1 p.1 ∧
      z p.2.2.1 ≤ z p.1 - q ∧
      p.2.2.2 ∉ Ioo (min p.2.1 p.1) (max p.2.1 p.1) ∧
      z p.2.2.2 ≤ z p.1 - q} := by
    refine (isClosed_limitParams z q).mem_of_tendsto hφ_tendsto (Eventually.of_forall fun n => ?_)
    exact ⟨(forall_le_iff_min z (x (φ n)).1).1 (hx (φ n)).1,
      (hx (φ n)).2.2.1, (hx (φ n)).2.2.2.1,
      (hx (φ n)).2.2.2.2.1, (hx (φ n)).2.2.2.2.2⟩
  obtain ⟨u, y, a, b⟩ := p
  rcases hpT with ⟨hp_rad_min, hp_a, hp_za, hp_b, hp_zb⟩
  have hp_rad : ∀ s ≤ u, z u ≤ z s := (forall_le_iff_min z u).2 hp_rad_min
  have hφ_u : Tendsto (fun n => (x (φ n)).1) atTop (𝓝 u) :=
    (continuous_fst.tendsto (u, y, a, b)).comp hφ_tendsto
  have hφ_y : Tendsto (fun n => (x (φ n)).2.1) atTop (𝓝 y) :=
    ((continuous_fst.comp continuous_snd).tendsto (u, y, a, b)).comp hφ_tendsto
  have hp_D : D (y, u) = 0 := by
    have h_lim_D : Tendsto (fun n => D ((x (φ n)).2.1, (x (φ n)).1)) atTop (𝓝 (D (y, u))) :=
      (D.continuous.tendsto (y, u)).comp (hφ_y.prodMk_nhds hφ_u)
    have h_lim_r : Tendsto (fun n => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ_mono.tendsto_atTop
    have hD_le : D (y, u) ≤ 0 :=
      le_of_tendsto_of_tendsto' h_lim_D h_lim_r (fun n => (hx (φ n)).2.1)
    exact le_antisymm hD_le (h.D_nonneg y u)
  have hz_eq : z y = z u := by
    have habs := h.abs_sub_le y u
    rw [hp_D] at habs
    have : |z y - z u| = 0 := le_antisymm habs (abs_nonneg _)
    linarith [abs_eq_zero.mp this]
  have hza_lt : z a < z u := by linarith
  have hzb_lt : z b < z u := by linarith
  by_cases hcd : codingDist e y u = 0
  · by_cases hyu : y = u
    · subst y
      have ha_eq : a = u := by
        have hmem := hp_a
        rw [Set.uIcc_self] at hmem
        exact hmem
      rw [ha_eq] at hp_za
      linarith
    · have he_eq : e y = e u := e_eq_of_codingDist_zero hcd
      have he_le : ∀ s ∈ uIcc y u, e u ≤ e s := by
        intro s hs
        rw [← he_eq]
        exact le_e_of_mem_uIcc_of_codingDist_zero hcd s hs
      by_cases hu0 : u = 0
      · subst u
        have hey0 : e y = 0 := by rw [he_eq, h.contour_zero]
        have hy1 : y = 1 := by
          by_contra hy1
          have hpos' := h.contour_pos y
            ⟨lt_of_le_of_ne y.property.1 (Ne.symm hyu), lt_of_le_of_ne y.property.2 hy1⟩
          linarith
        have hb01 : b = 0 ∨ b = 1 := by
          rw [hy1] at hp_b
          simp only [min_eq_right (show (0 : I) ≤ 1 by simp),
            max_eq_left (show (0 : I) ≤ 1 by simp)] at hp_b
          by_contra h
          push Not at h
          exact hp_b ⟨lt_of_le_of_ne b.property.1 (Ne.symm h.1),
            lt_of_le_of_ne b.property.2 h.2⟩
        have hzb0 : z b = 0 := by
          rcases hb01 with rfl | rfl
          · exact h.label_zero
          · exact h.z_one_eq_zero
        rw [hzb0, h.label_zero] at hp_zb
        linarith
      · by_cases hu1 : u = 1
        · subst u
          have hle : z 1 ≤ z a := hp_rad a a.property.2
          linarith
        · have hu_pos : (0 : I) < u := lt_of_le_of_ne u.property.1 (Ne.symm hu0)
          have hinc_z : IsIncreaseTime z u := by
            right
            exact ⟨0, hu_pos, fun s hs => hp_rad s hs.2⟩
          have hinc_e : IsIncreaseTime e u := by
            rcases lt_or_gt_of_ne hyu with hylt | hygt
            · right
              refine ⟨y, hylt, fun s hs => ?_⟩
              rw [Set.uIcc_of_le hylt.le] at he_le
              exact he_le s hs
            · left
              refine ⟨y, hygt, fun s hs => ?_⟩
              rw [Set.uIcc_comm, Set.uIcc_of_le hygt.le] at he_le
              exact he_le s hs
          exact h.not_isIncreaseTime u ⟨hinc_e, hinc_z⟩
  · have hleaf := h.leaf_and_forall_le_of_eq_zero hV
      (by rw [h.isPseudoDist.symm u y]; exact hp_D)
      (by rwa [codingDist_comm])
    rcases hleaf with ⟨_, _, harcs⟩
    rcases harcs with h1 | h2
    · have hmem : a ∈ uIcc u y := by
        rw [Set.uIcc_comm]
        exact hp_a
      have := h1 a hmem
      linarith
    · have hmem : b ∉ Ioo (min u y) (max u y) := by
        rwa [min_comm, max_comm]
      have := h2 b hmem
      linarith

end BrownianMap

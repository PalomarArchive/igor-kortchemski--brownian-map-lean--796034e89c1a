/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Geodesics.Classification
public import BrownianMap.Geodesics.ConfluenceSet
public import BrownianMap.Geodesics.RadialUnique
public import BrownianMap.Geometry.GeodesicQuotient
public import BrownianMap.Identification.LimitCode
public import BrownianMap.Limits.EventLimit
public import BrownianMap.Limits.LimitCode
public import BrownianMap.Limits.PositiveLimit
public import BrownianMap.Limits.RerootTriple
public import BrownianMap.Limits.RootExchange
public import BrownianMap.Limits.TripleLaw

/-!
# Confluence of geodesics in limits of uniform trees

Almost surely, in a limit of uniform trees, the geodesic from the root to the point of least label
is unique. With probability close to one, uniformly in the limit law, the distances from the points
close to a first hitting time to other first hitting times are given by the differences of labels,
first towards the least label and then towards the root.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped unitInterval ENNReal
open BGW.ContinuumTrees.Coding

namespace BrownianMap

private lemma lc_e_nonneg {e z : C(I, ℝ)} {D : C(I × I, ℝ)} (h : IsLimitCode e z D) :
    ∀ t : I, 0 ≤ e t := by
  intro t
  by_cases h0 : t = 0
  · rw [h0, h.contour_zero]
  · by_cases h1 : t = 1
    · rw [h1, h.contour_one]
    · exact (h.contour_pos t ⟨lt_of_le_of_ne t.property.1 (Ne.symm h0),
        lt_of_le_of_ne t.property.2 h1⟩).le

private lemma lc_z_one_zero {e z : C(I, ℝ)} {D : C(I × I, ℝ)} (h : IsLimitCode e z D) :
    z 1 = 0 := by
  have hmin : intervalMin e 0 1 = 0 := by
    apply le_antisymm
    · simpa [h.contour_zero] using intervalMin_le_left e (0 : I) (1 : I)
    · apply le_intervalMin
      intro r _
      exact lc_e_nonneg h r
  have hcd : codingDist e 0 1 = 0 := by
    rw [codingDist, h.contour_zero, h.contour_one, hmin]
    ring
  have hD01 : D ((0 : I), 1) = 0 := h.eq_zero_of_codingDist 0 1 hcd
  have habs := h.abs_sub_le (0 : I) 1
  rw [hD01] at habs
  have hz : z 0 = z 1 := by
    have hzero : |z 0 - z 1| = 0 := le_antisymm habs (abs_nonneg _)
    linarith [abs_eq_zero.mp hzero]
  rw [← hz, h.label_zero]

private lemma lc_D_nonneg {e z : C(I, ℝ)} {D : C(I × I, ℝ)} (h : IsLimitCode e z D)
    (a b : I) : 0 ≤ D (a, b) := by
  have h1 := h.isPseudoDist.triangle a b a
  have h2 := h.isPseudoDist.self a
  have h3 := h.isPseudoDist.symm b a
  linarith

private lemma no_root_zero {e z : C(I, ℝ)} {D : C(I × I, ℝ)} (h : IsLimitCode e z D)
    (hV : ∀ s : I, ∃ C : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      volume.real {t : I | D (s, t) ≤ ε} ≤ C * ε ^ (7 / 2 : ℝ))
    {r : I} (hr : D (0, r) = 0) : r = 0 ∨ r = 1 := by
  by_cases hr0 : r = 0
  · exact Or.inl hr0
  by_cases hr1 : r = 1
  · exact Or.inr hr1
  exfalso
  have hrIoo : r ∈ Ioo (0 : I) 1 := by
    refine ⟨lt_of_le_of_ne r.property.1 (Ne.symm hr0),
      lt_of_le_of_ne r.property.2 hr1⟩
  have hcd : codingDist e 0 r ≠ 0 := by
    intro h0
    have hm0 : 0 ≤ intervalMin e 0 r := le_intervalMin e 0 r (fun t _ => lc_e_nonneg h t)
    have hm1 : intervalMin e 0 r ≤ 0 := by simpa [h.contour_zero] using intervalMin_le_left e 0 r
    have hm : intervalMin e 0 r = 0 := le_antisymm hm1 hm0
    have her : e r = 0 := by
      have := h0
      dsimp only [codingDist] at this
      rw [h.contour_zero, hm] at this
      linarith
    have hpos := h.contour_pos r hrIoo
    linarith
  obtain ⟨-, -, harc⟩ := h.leaf_and_forall_le_of_eq_zero hV hr hcd
  have hz1 : z 1 = 0 := lc_z_one_zero h
  rcases harc with hleft | hright
  · have hincz : IsIncreaseTime z 0 := by
      refine Or.inl ⟨r, hrIoo.1, fun s hs => ?_⟩
      have hs' : s ∈ uIcc 0 r := by
        rw [Set.uIcc_of_le (show (0 : I) ≤ r from hrIoo.1.le)]
        exact hs
      simpa [h.label_zero] using hleft s hs'
    have hince : IsIncreaseTime e 0 := by
      refine Or.inl ⟨r, hrIoo.1, fun s hs => ?_⟩
      rw [h.contour_zero]
      exact lc_e_nonneg h s
    exact h.not_isIncreaseTime 0 ⟨hince, hincz⟩
  · have hincz : IsIncreaseTime z 1 := by
      refine Or.inr ⟨r, hrIoo.2, fun s hs => ?_⟩
      have hnot : s ∉ Ioo (min (0 : I) r) (max (0 : I) r) := by
        rw [min_eq_left hrIoo.1.le, max_eq_right hrIoo.1.le]
        exact fun hmem => not_lt_of_ge hs.1 hmem.2
      have hzle := hright s hnot
      simpa [h.label_zero, hz1] using hzle
    have hince : IsIncreaseTime e 1 := by
      refine Or.inr ⟨r, hrIoo.2, fun s hs => ?_⟩
      rw [h.contour_one]
      exact lc_e_nonneg h s
    exact h.not_isIncreaseTime 1 ⟨hince, hincz⟩

private lemma cs_ne_one (m s : I) : circularShift m s ≠ 1 := by
  intro h
  have hlt : (circularShift m s : ℝ) < 1 := Int.fract_lt_one _
  rw [h] at hlt
  exact lt_irrefl (1 : ℝ) hlt

private lemma cs_zero_symm (m : I) : circularShift m (unitInterval.symm m) = 0 := by
  apply Subtype.ext
  change Int.fract ((m : ℝ) + (unitInterval.symm m : ℝ)) = (0 : ℝ)
  rw [unitInterval.coe_symm_eq]
  have h : (m : ℝ) + (1 - (m : ℝ)) = 1 := by ring
  rw [h, Int.fract_one]

private lemma cs_one {m : I} (hm : (m : ℝ) < 1) : circularShift m 1 = m := by
  apply Subtype.ext
  change Int.fract ((m : ℝ) + 1) = (m : ℝ)
  rw [Int.fract_add_one]
  exact Int.fract_eq_self.mpr ⟨m.property.1, hm⟩

private lemma cs_zero {m : I} (hm : (m : ℝ) < 1) : circularShift m 0 = m := by
  apply Subtype.ext
  change Int.fract ((m : ℝ) + 0) = (m : ℝ)
  simpa using Int.fract_eq_self.mpr ⟨m.property.1, hm⟩

private lemma cs_left_inv {m s : I} (hs : (s : ℝ) < 1) :
    circularShift m (circularShift (unitInterval.symm m) s) = s := by
  apply Subtype.ext
  change Int.fract ((m : ℝ) + Int.fract ((unitInterval.symm m : ℝ) + (s : ℝ))) = (s : ℝ)
  rw [Int.fract_add_fract, unitInterval.coe_symm_eq]
  have h : (m : ℝ) + (1 - (m : ℝ) + (s : ℝ)) = (s : ℝ) + 1 := by ring
  rw [h, Int.fract_add_one]
  exact Int.fract_eq_self.mpr ⟨s.property.1, hs⟩

private lemma cs_right_inv {m s : I} (hs : (s : ℝ) < 1) :
    circularShift (unitInterval.symm m) (circularShift m s) = s := by
  apply Subtype.ext
  change Int.fract ((unitInterval.symm m : ℝ) + Int.fract ((m : ℝ) + (s : ℝ))) = (s : ℝ)
  rw [Int.fract_add_fract, unitInterval.coe_symm_eq]
  have h : (1 - (m : ℝ)) + ((m : ℝ) + (s : ℝ)) = (s : ℝ) + 1 := by ring
  rw [h, Int.fract_add_one]
  exact Int.fract_eq_self.mpr ⟨s.property.1, hs⟩

private lemma cs_eq_zero_iff {m s : I} (hm : m ∈ Ioo (0 : I) 1) :
    circularShift m s = 0 ↔ s = unitInterval.symm m := by
  have hm0 : (m : ℝ) < 1 := hm.2
  have hy0 : ((unitInterval.symm m : I) : ℝ) < 1 := by
    rw [unitInterval.coe_symm_eq]
    have hpos : (0 : ℝ) < (m : ℝ) := hm.1
    linarith
  constructor
  · intro h
    by_cases hs : s = 1
    · subst s
      rw [cs_one hm.2] at h
      exact absurd h (ne_of_gt hm.1)
    · have hslt : (s : ℝ) < 1 := unitInterval.lt_one_iff_ne_one.mpr hs
      rw [← cs_right_inv (m := m) (s := s) hslt, h]
      exact cs_zero hy0
  · intro h
    subst h
    exact cs_zero_symm m

private lemma lc_z_min_le {e z : C(I, ℝ)} {D : C(I × I, ℝ)} (_h : IsLimitCode e z D)
    {m : I} (hmin : ∀ s, s ≠ m → z m < z s) (t : I) : z m ≤ z t := by
  by_cases ht : t = m
  · rw [ht]
  · exact (hmin t ht).le

private lemma lc_D_m_eq_sub {e z : C(I, ℝ)} {D : C(I × I, ℝ)} (h : IsLimitCode e z D)
    {m : I} (hmin : ∀ s, s ≠ m → z m < z s) (t : I) : D (m, t) = z t - z m := by
  have hzm : ∀ r : I, z m ≤ z r := lc_z_min_le h hmin
  have hlow : z t - z m ≤ D (m, t) := by
    have habs := h.abs_sub_le m t
    have hzm_le : z m ≤ z t := hzm t
    rw [abs_of_nonpos (sub_nonpos.mpr hzm_le)] at habs
    linarith
  have hup : D (m, t) ≤ z t - z m := by
    rcases le_total m t with hmt | htm
    · have hle := h.le_add_sub m t (z m) hmt (Or.inl fun r _ _ => hzm r)
      linarith
    · have hle := h.le_add_sub t m (z m) htm (Or.inl fun r _ _ => hzm r)
      have hsym : D (t, m) = D (m, t) := h.isPseudoDist.symm t m
      linarith
  exact le_antisymm hup hlow

private lemma lc_D_zero_m {e z : C(I, ℝ)} {D : C(I × I, ℝ)} (h : IsLimitCode e z D)
    {m : I} (hm : m ∈ Ioo (0 : I) 1) (hmin : ∀ s, s ≠ m → z m < z s) :
    D (0, m) = -z m := by
  have hzm : ∀ r : I, z m ≤ z r := lc_z_min_le h hmin
  have hup : D (0, m) ≤ -z m := by
    have hle := h.le_add_sub 0 m (z m) hm.1.le (Or.inl fun r _ _ => hzm r)
    rw [h.label_zero] at hle
    linarith
  have hlow : -z m ≤ D (0, m) := by
    have habs := h.abs_sub_le 0 m
    have hmne : m ≠ 0 := ne_of_gt hm.1
    have hzm_lt : z m < 0 := by
      simpa [h.label_zero] using hmin 0 (Ne.symm hmne)
    rw [h.label_zero] at habs
    have h2 : |0 - z m| = -z m := by
      rw [zero_sub, abs_neg, abs_of_nonpos hzm_lt.le]
    linarith
  exact le_antisymm hup hlow

private lemma lc_D_zero_eq_of_radial {e z : C(I, ℝ)} {D : C(I × I, ℝ)}
    (h : IsLimitCode e z D) {u : I} (hu : ∀ r ≤ u, z u ≤ z r) :
    D (0, u) = -z u := by
  have hzu : z u ≤ z 0 := hu 0 bot_le
  have hlow : -z u ≤ D (0, u) := by
    have habs := h.abs_sub_le 0 u
    have hzu0 : z u ≤ 0 := by simpa [h.label_zero] using hzu
    rw [h.label_zero] at habs
    have h2 : |0 - z u| = -z u := by
      rw [zero_sub, abs_neg, abs_of_nonpos hzu0]
    linarith
  have hup : D (0, u) ≤ -z u := by
    have hle := h.le_add_sub 0 u (z u) bot_le (Or.inl fun r _ _ => hu r (by assumption))
    rw [h.label_zero] at hle
    linarith
  exact le_antisymm hup hlow

private lemma lc_D_eq_sub_of_radial {e z : C(I, ℝ)} {D : C(I × I, ℝ)}
    (h : IsLimitCode e z D) {u v : I} (hu : ∀ r ≤ u, z u ≤ z r)
    (hv : ∀ r ≤ v, z v ≤ z r) (hzv : z v ≤ z u) : D (u, v) = z u - z v := by
  have hlow : z u - z v ≤ D (u, v) := by
    have habs := h.abs_sub_le u v
    rw [abs_of_nonneg (sub_nonneg.mpr hzv)] at habs
    exact habs
  have hup : D (u, v) ≤ z u - z v := by
    rcases le_total u v with huv | hvu
    · have hle := h.le_add_sub u v (z v) huv (Or.inl fun r _ hrv => hv r hrv)
      linarith
    · have hzu_le_zv : z u ≤ z v := hu v hvu
      have heq : z u = z v := le_antisymm hzu_le_zv hzv
      have hle := h.le_add_sub v u (z v) hvu (Or.inl fun r _ hru => by
        rw [← heq]
        exact hu r hru)
      have hsym : D (v, u) = D (u, v) := h.isPseudoDist.symm v u
      linarith
  exact le_antisymm hup hlow

private lemma lc_D_zero_of_triangle_eq {e z : C(I, ℝ)} {D : C(I × I, ℝ)}
    (h : IsLimitCode e z D) {m : I} (hm : m ∈ Ioo (0 : I) 1)
    (hmin : ∀ s, s ≠ m → z m < z s)
    {s : I} (hsum : D (0, s) + D (s, m) = D (0, m)) : D (0, s) = -z s := by
  have hsm : D (s, m) = z s - z m := by
    rw [h.isPseudoDist.symm s m]
    exact lc_D_m_eq_sub h hmin s
  have hlow : -z s ≤ D (0, s) := by
    have habs := h.abs_sub_le 0 s
    rw [h.label_zero] at habs
    have h1 : -z s ≤ |0 - z s| := by
      rw [zero_sub, abs_neg]
      exact neg_le_abs (z s)
    linarith
  have hup : D (0, s) ≤ -z s := by
    have hD0m := lc_D_zero_m h hm hmin
    rw [hsm] at hsum
    linarith
  exact le_antisymm hup hlow

private lemma lc_triangle_eq_of_D_zero {e z : C(I, ℝ)} {D : C(I × I, ℝ)}
    (h : IsLimitCode e z D) {m : I} (hm : m ∈ Ioo (0 : I) 1)
    (hmin : ∀ s, s ≠ m → z m < z s) (s : I)
    (hs : D (0, s) = -z s) : D (0, s) + D (s, m) = D (0, m) := by
  have hsm : D (s, m) = z s - z m := by
    rw [h.isPseudoDist.symm s m]
    exact lc_D_m_eq_sub h hmin s
  have hD0m := lc_D_zero_m h hm hmin
  have hup : D (0, s) + D (s, m) ≤ D (0, m) := by
    rw [hs, hsm, hD0m]
    linarith
  exact le_antisymm hup (h.isPseudoDist.triangle 0 s m)

private lemma exists_radial_of_label {z : C(I, ℝ)} {m : I} {l : ℝ}
    (hz0 : z 0 = 0) (hml : z m ≤ l) (hl0 : l ≤ 0) :
    ∃ u : I, (∀ r ≤ u, z u ≤ z r) ∧ z u = l := by
  by_cases hl : l = 0
  · refine ⟨0, ?_, by simpa [hl] using hz0⟩
    intro r hr
    have hr0 : r = 0 := le_antisymm hr bot_le
    rw [hr0]
  · have hlneg : l < 0 := lt_of_le_of_ne hl0 hl
    let S : Set I := {t : I | z t ≤ l}
    have hSne : S.Nonempty := ⟨m, hml⟩
    have hSclosed : IsClosed S :=
      isClosed_le z.continuous continuous_const
    have hSbdd : BddBelow S := ⟨0, fun _ _ => bot_le⟩
    let u : I := sInf S
    have hu_mem : z u ≤ l := hSclosed.csInf_mem hSne hSbdd
    have hu_le_m : u ≤ m := csInf_le hSbdd hml
    have hu_linf : ∀ t ∈ S, u ≤ t := fun t ht => csInf_le hSbdd ht
    have hu_ne0 : u ≠ 0 := by
      intro h0
      rw [h0, hz0] at hu_mem
      linarith
    have hu_pos : (0 : I) < u := lt_of_le_of_ne bot_le (Ne.symm hu_ne0)
    have hzu : z u = l := by
      apply le_antisymm hu_mem
      by_contra hlt
      have hlt' : z u < l := lt_of_not_ge hlt
      have hmem : l ∈ Icc (z u) (z 0) := ⟨hlt'.le, by rw [hz0]; linarith⟩
      obtain ⟨v, hv_mem, hv_eq⟩ := intermediate_value_Icc' hu_pos.le
        z.continuous.continuousOn hmem
      have hvS : v ∈ S := by
        change z v ≤ l
        rw [hv_eq]
      have hvu : u ≤ v := hu_linf v hvS
      have hne : v ≠ u := by
        intro hEq
        rw [hEq] at hv_eq
        linarith [hv_eq, hlt']
      exact hne (le_antisymm hv_mem.2 hvu)
    refine ⟨u, ?_, hzu⟩
    intro r hr
    by_contra hnot
    have hlt : z r < z u := lt_of_not_ge hnot
    have hrS : r ∈ S := by
      change z r ≤ l
      linarith [hlt, hzu]
    have hur : u ≤ r := hu_linf r hrS
    have hru : r = u := le_antisymm hr hur
    subst hru
    exact hnot le_rfl

private lemma lc_D_zero_one {e z : C(I, ℝ)} {D : C(I × I, ℝ)} (h : IsLimitCode e z D) :
    D ((0 : I), 1) = 0 := by
  have hmin : intervalMin e 0 1 = 0 := by
    apply le_antisymm
    · simpa [h.contour_zero] using intervalMin_le_left e (0 : I) (1 : I)
    · apply le_intervalMin
      intro r _
      exact lc_e_nonneg h r
  have hcd : codingDist e 0 1 = 0 := by
    rw [codingDist, h.contour_zero, h.contour_one, hmin]
    ring
  exact h.eq_zero_of_codingDist 0 1 hcd

private lemma D_eq_of_D_zero_left {D : C(I × I, ℝ)} (hD : IsPseudoDist fun s t => D (s, t))
    {a a' b : I} (ha : D (a, a') = 0) : D (a, b) = D (a', b) := by
  have h1 := hD.triangle a a' b
  have h2 := hD.triangle a' a b
  rw [hD.symm a' a, ha, zero_add] at h2
  rw [ha, zero_add] at h1
  exact le_antisymm h1 h2

private lemma D_eq_of_D_zero_right {D : C(I × I, ℝ)} (hD : IsPseudoDist fun s t => D (s, t))
    {a b b' : I} (hb : D (b, b') = 0) : D (a, b) = D (a, b') := by
  have h1 := hD.triangle a b b'
  have h2 := hD.triangle a b' b
  rw [hD.symm b' b, hb, add_zero] at h2
  rw [hb, add_zero] at h1
  exact le_antisymm h2 h1

private theorem isGeodesicPath_concat' {M : Type*} [PseudoMetricSpace M]
    {γ δ : ℝ → M} {L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hγ : IsGeodesicPath γ L) (hδ : IsGeodesicPath δ R) (hjoin : γ L = δ 0)
    (htotal : dist (γ 0) (δ R) = L + R) :
    IsGeodesicPath (fun t => if t ≤ L then γ t else δ (t - L)) (L + R) := by
  have key : ∀ u ∈ Icc 0 (L + R), ∀ v ∈ Icc 0 (L + R), u ≤ v →
      dist ((fun t => if t ≤ L then γ t else δ (t - L)) u)
        ((fun t => if t ≤ L then γ t else δ (t - L)) v) = |u - v| := by
    intro u hu v hv huv
    by_cases huL : u ≤ L
    · by_cases hvL : v ≤ L
      · simpa only [huL, hvL, ite_true] using
          hγ u ⟨hu.1, huL⟩ v ⟨hv.1, hvL⟩
      · have hvL' : L ≤ v := le_of_not_ge hvL
        simp only [huL, hvL, ite_true, ite_false]
        apply le_antisymm
        · calc
            dist (γ u) (δ (v - L)) ≤ dist (γ u) (γ L) + dist (γ L) (δ (v - L)) :=
              dist_triangle _ _ _
            _ = |u - L| + |(v - L) - 0| := by
              rw [hγ u ⟨hu.1, huL⟩ L ⟨hL, le_rfl⟩, hjoin,
                dist_comm (δ 0) (δ (v - L)),
                hδ (v - L) ⟨by linarith, by linarith [hv.2]⟩ 0 ⟨le_rfl, hR⟩]
            _ = v - u := by
              rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
              ring
            _ = |u - v| := by rw [abs_of_nonpos (by linarith)]; ring
        · have htri := dist_triangle4 (γ 0) (γ u) (δ (v - L)) (δ R)
          rw [htotal, hγ 0 ⟨le_rfl, hL⟩ u ⟨hu.1, huL⟩,
            hδ (v - L) ⟨by linarith, by linarith [hv.2]⟩ R ⟨hR, le_rfl⟩] at htri
          rw [zero_sub, abs_neg, abs_of_nonneg hu.1,
            abs_of_nonpos (show v - L - R ≤ 0 by linarith [hv.2])] at htri
          rw [abs_of_nonpos (by linarith)]
          linarith
    · have hvL : ¬v ≤ L := fun hv => huL (huv.trans hv)
      have huL' : L ≤ u := le_of_not_ge huL
      have hvL' : L ≤ v := le_of_not_ge hvL
      simp only [huL, hvL, ite_false]
      rw [hδ (u - L) ⟨by linarith, by linarith [hu.2]⟩
        (v - L) ⟨by linarith, by linarith [hv.2]⟩]
      congr 1
      ring
  intro u hu v hv
  rcases le_total u v with huv | hvu
  · exact key u hu v hv huv
  · rw [dist_comm, abs_sub_comm]
    exact key v hv u hu hvu

private lemma positive_z_zero {e' z' : C(I, ℝ)} {D' : C(I × I, ℝ)}
    (hpos : IsPositiveCode e' z' fun s t => D' (s, t)) : z' 0 = 0 := by
  rw [← hpos.zero_left 0]
  exact hpos.self 0

private lemma positive_label_nonneg {e' z' : C(I, ℝ)} {D' : C(I × I, ℝ)}
    (hpos : IsPositiveCode e' z' fun s t => D' (s, t)) (t : I) : 0 ≤ z' t := by
  rw [← hpos.zero_left t]
  have htri := hpos.triangle t 0 t
  have hself := hpos.self t
  have hsym := hpos.symm 0 t
  linarith

private lemma exists_radial_geodesic_through_point {e' z' : C(I, ℝ)} {D' : C(I × I, ℝ)}
    (hpos : IsPositiveCode e' z' fun s t => D' (s, t))
    (hbetween : ∀ (s t : I), ∀ x ∈ Icc 0 (D' (s, t)),
      ∃ u : I, D' (s, u) = x ∧ D' (u, t) = D' (s, t) - x)
    {y0 t0 : I} (hy0 : D' ((0 : I), y0) = z' y0)
    (ht0_le : z' t0 ≤ z' y0)
    (hD_t0_y0 : D' (t0, y0) = z' y0 - z' t0) :
    ∃ ω : ℝ → I, IsRadialGeodesic z' (fun s t => D' (s, t)) y0 ω ∧
      D' (ω (z' t0), t0) = 0 := by
  let c : PseudometricCode := ⟨D', ⟨fun s => hpos.self s, fun s t => hpos.symm s t,
    fun s t u => hpos.triangle s t u⟩⟩
  have hM : HasGeodesics c.Quotient := by
    refine hasGeodesics_of_exists_between ?_
    intro x y r hr
    obtain ⟨s, rfl⟩ := c.proj_surjective x
    obtain ⟨t, rfl⟩ := c.proj_surjective y
    rw [PseudometricCode.dist_proj] at hr ⊢
    obtain ⟨u, hsu, hut⟩ := hbetween s t r hr
    exact ⟨c.proj u, by simpa [PseudometricCode.dist_proj] using hsu,
      by simpa [PseudometricCode.dist_proj] using hut⟩
  let γ1 : ℝ → c.Quotient := fun r => c.proj (ancestorTime z' t0 r)
  have hγ1 : IsGeodesicPath γ1 (z' t0) := by
    intro r hr u hu
    have hrad := hpos.isRadialGeodesic_ancestorTime t0
    rw [PseudometricCode.dist_proj]
    change D' (ancestorTime z' t0 r, ancestorTime z' t0 u) = |r - u|
    simpa [abs_sub_comm] using hrad.2.2 r hr u hu
  have hγ10 : γ1 0 = c.proj 0 := by
    have hrad := hpos.isRadialGeodesic_ancestorTime t0
    have hD0 : D' ((0 : I), ancestorTime z' t0 0) = 0 := hrad.1
    apply (PseudometricCode.proj_eq_proj_iff c).2
    have hsym := hpos.symm 0 (ancestorTime z' t0 0)
    rw [← hsym]
    exact hD0
  have hγ1end : γ1 (z' t0) = c.proj t0 := by
    change c.proj (ancestorTime z' t0 (z' t0)) = c.proj t0
    rw [ancestorTime_eq_self le_rfl]
  have hdist_t0_y0 : dist (c.proj t0) (c.proj y0) = z' y0 - z' t0 := by
    rw [PseudometricCode.dist_proj]
    exact hD_t0_y0
  obtain ⟨γ2, hγ2, hγ20, hγ2L⟩ := hM (c.proj t0) (c.proj y0)
  have hγ2L' : γ2 (z' y0 - z' t0) = c.proj y0 := by
    simpa [hdist_t0_y0] using hγ2L
  have hγ2' : IsGeodesicPath γ2 (z' y0 - z' t0) := by
    simpa [hdist_t0_y0] using hγ2
  have htot_dist : dist (γ1 0) (γ2 (z' y0 - z' t0)) = z' t0 + (z' y0 - z' t0) := by
    rw [hγ10, hγ2L', PseudometricCode.dist_proj]
    change D' ((0 : I), y0) = z' t0 + (z' y0 - z' t0)
    rw [hy0]
    ring
  let Γ : ℝ → c.Quotient := fun r =>
    if r ≤ z' t0 then γ1 r else γ2 (r - z' t0)
  have hΓpath : IsGeodesicPath Γ (z' t0 + (z' y0 - z' t0)) := by
    have hL1 : 0 ≤ z' t0 := positive_label_nonneg hpos t0
    have hL2 : 0 ≤ z' y0 - z' t0 := sub_nonneg.mpr ht0_le
    simpa [Γ] using isGeodesicPath_concat' hL1 hL2 hγ1 hγ2' (by rw [hγ1end, hγ20])
      htot_dist
  have hΓlen : z' t0 + (z' y0 - z' t0) = z' y0 := by ring
  have hΓ0 : Γ 0 = c.proj 0 := by
    have h0le : (0 : ℝ) ≤ z' t0 := positive_label_nonneg hpos t0
    simp [Γ, h0le, hγ10]
  have hΓL : Γ (z' y0) = c.proj y0 := by
    by_cases hle : z' y0 ≤ z' t0
    · have heq : z' y0 = z' t0 := le_antisymm hle ht0_le
      have hΓeq : Γ (z' y0) = c.proj t0 := by
        dsimp only [Γ]
        rw [ite_eq_left hle]
        rw [heq, hγ1end]
      rw [hΓeq]
      apply (PseudometricCode.proj_eq_proj_iff c).2
      change D' (t0, y0) = 0
      rw [hD_t0_y0, ← heq, sub_self]
    · have hle' : z' t0 < z' y0 := lt_of_not_ge hle
      have hΓeq : Γ (z' y0) = γ2 (z' y0 - z' t0) := by
        simp only [Γ, hle, ite_false]
      rw [hΓeq, hγ2L']
  have hΓmeet : Γ (z' t0) = c.proj t0 := by
    dsimp only [Γ]
    rw [ite_eq_left le_rfl, hγ1end]
  let sec : c.Quotient → I := fun q => Classical.choose (c.proj_surjective q)
  have hsec : ∀ q, c.proj (sec q) = q := fun q => Classical.choose_spec (c.proj_surjective q)
  let ω : ℝ → I := fun r => sec (Γ r)
  have hdistω : ∀ r u : ℝ, r ∈ Icc 0 (z' y0) → u ∈ Icc 0 (z' y0) →
      D' (ω r, ω u) = |r - u| := by
    intro r u hr hu
    have hpr : c.proj (ω r) = Γ r := hsec (Γ r)
    have hpu : c.proj (ω u) = Γ u := hsec (Γ u)
    have hdist : dist (Γ r) (Γ u) = |r - u| := by
      have hΓpath' : IsGeodesicPath Γ (z' y0) := by
        rwa [hΓlen] at hΓpath
      exact hΓpath' r hr u hu
    have hc_proj : dist (c.proj (ω r)) (c.proj (ω u)) = D' (ω r, ω u) :=
      PseudometricCode.dist_proj c (ω r) (ω u)
    rw [hpr, hpu] at hc_proj
    rwa [hc_proj] at hdist
  refine ⟨ω, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · have h0 : c.proj (ω 0) = c.proj 0 := by
        change c.proj (sec (Γ 0)) = c.proj 0
        rw [hsec, hΓ0]
      have h0D : D' (ω 0, (0 : I)) = 0 :=
        (PseudometricCode.proj_eq_proj_iff c).1 h0
      have hsym := hpos.symm (ω 0) 0
      change D' ((0 : I), ω 0) = 0
      rw [← hsym]
      exact h0D
    · have hLproj : c.proj (ω (z' y0)) = c.proj y0 := by
        change c.proj (sec (Γ (z' y0))) = c.proj y0
        rw [hsec, hΓL]
      exact (PseudometricCode.proj_eq_proj_iff c).1 hLproj
    · intro r hr u hu
      rw [abs_sub_comm]
      exact hdistω r u hr hu
  · have hmeet : c.proj (ω (z' t0)) = c.proj t0 := by
      change c.proj (sec (Γ (z' t0))) = c.proj t0
      rw [hsec, hΓmeet]
    exact (PseudometricCode.proj_eq_proj_iff c).1 hmeet

private lemma reroot_exists_between {e z : C(I, ℝ)} {D : C(I × I, ℝ)}
    (hL : IsLimitCode e z D) {m : I}
    {D' : C(I × I, ℝ)}
    (hRerootD : ∀ s t : I, D' (s, t) = D (circularShift m s, circularShift m t)) :
    ∀ (s t : I), ∀ x ∈ Icc 0 (D' (s, t)),
      ∃ u : I, D' (s, u) = x ∧ D' (u, t) = D' (s, t) - x := by
  intro s t x hx
  have hx' : x ∈ Icc 0 (D (circularShift m s, circularShift m t)) := by
    rwa [← hRerootD s t]
  obtain ⟨r, h1, h2⟩ := hL.exists_between (circularShift m s) (circularShift m t)
    x hx'.1 hx'.2
  by_cases hr1 : r = 1
  · refine ⟨unitInterval.symm m, ?_, ?_⟩
    · rw [hRerootD, cs_zero_symm]
      have h1' : D (circularShift m s, (1 : I)) = x := by simpa [hr1] using h1
      have hD0 := D_eq_of_D_zero_right hL.isPseudoDist (lc_D_zero_one hL)
        (a := circularShift m s) (b := (0 : I)) (b' := 1)
      rw [hD0, h1']
    · rw [hRerootD, cs_zero_symm]
      have h2' : D ((1 : I), circularShift m t) = D (circularShift m s, circularShift m t) - x := by
        simpa [hr1] using h2
      have hD0 := D_eq_of_D_zero_left hL.isPseudoDist (lc_D_zero_one hL)
        (a := (0 : I)) (a' := 1) (b := circularShift m t)
      rw [hD0, h2', hRerootD s t]
  · let u : I := circularShift (unitInterval.symm m) r
    have hrlt : (r : ℝ) < 1 := unitInterval.lt_one_iff_ne_one.mpr hr1
    have hσu : circularShift m u = r := cs_left_inv hrlt
    refine ⟨u, ?_, ?_⟩
    · rw [hRerootD, hσu]
      exact h1
    · rw [hRerootD, hσu, hRerootD s t]
      exact h2

private lemma positive_D_nonneg {e' z' : C(I, ℝ)} {D' : C(I × I, ℝ)}
    (hpos : IsPositiveCode e' z' fun s t => D' (s, t)) (s t : I) : 0 ≤ D' (s, t) := by
  have h1 := hpos.triangle s t s
  have h2 := hpos.self s
  have h3 := hpos.symm t s
  linarith

set_option linter.unusedVariables false in
private theorem IsScaledTripleLimit.ae_forall_eq_zero_of_eq_neg_aux
    (hunique : ∀ {π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))}
      (h : IsScaledTripleLimit π),
      ∀ᵐ x ∂(π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))),
        ∃ m ∈ Ioo (0 : I) 1, (∀ s, s ≠ m → x.2.1 m < x.2.1 s) ∧
        IsPositiveCode (rerootTriple m x).1 (rerootTriple m x).2.1
          (fun s t => (rerootTriple m x).2.2 (s, t)) ∧
        ∀ (s : I) (ω : ℝ → I),
          IsRadialGeodesic (rerootTriple m x).2.1
            (fun s t => (rerootTriple m x).2.2 (s, t)) s ω →
          ∃ s', (rerootTriple m x).2.2 (s, s') = 0 ∧
            ∀ t ∈ Icc 0 ((rerootTriple m x).2.1 s),
              (rerootTriple m x).2.2 (ω t, ancestorTime (rerootTriple m x).2.1 s' t) = 0)
    {π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))}
    (h : IsScaledTripleLimit π) :
    ∀ᵐ x ∂(π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))),
      ∀ s u : I, x.2.2 (0, s) = -x.2.1 s → (∀ r ≤ u, x.2.1 u ≤ x.2.1 r) →
        x.2.1 u = x.2.1 s → x.2.2 (s, u) = 0 := by
  filter_upwards [hunique h, h.ae_rerootTriple_apply, h.ae_isLimitCode,
    h.ae_exists_forall_volume_le] with x hU hReroot hL hV0
  obtain ⟨m, hm, hmin, hpos, hraduniq⟩ := hU
  have hV : ∀ s : I, ∃ C : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      volume.real {t : I | x.2.2 (s, t) ≤ ε} ≤ C * ε ^ (7 / 2 : ℝ) := by
    intro s
    obtain ⟨C, hC⟩ := hV0
    refine ⟨C, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact hC s ε hε
  let e' : C(I, ℝ) := (rerootTriple m x).1
  let z' : C(I, ℝ) := (rerootTriple m x).2.1
  let D' : C(I × I, ℝ) := (rerootTriple m x).2.2
  have hpos' : IsPositiveCode e' z' (fun s t => D' (s, t)) := hpos
  have hσ_e : ∀ t : I, e' t = codingDist x.1 m (circularShift m t) :=
    fun t => (hReroot m t 0).1
  have hσ_z : ∀ t : I, z' t = x.2.1 (circularShift m t) - x.2.1 m :=
    fun t => (hReroot m t 0).2.1
  have hσ_D : ∀ s t : I, D' (s, t) =
      x.2.2 (circularShift m s, circularShift m t) :=
    fun s t => (hReroot m s t).2.2
  have hraduniq' : ∀ (s : I) (ω : ℝ → I),
      IsRadialGeodesic z' (fun s t => D' (s, t)) s ω →
      ∃ s', D' (s, s') = 0 ∧
        ∀ t ∈ Icc 0 (z' s), D' (ω t, ancestorTime z' s' t) = 0 := hraduniq
  have hz1 : x.2.1 1 = 0 := lc_z_one_zero hL
  have hzm_le : ∀ t : I, x.2.1 m ≤ x.2.1 t := lc_z_min_le hL hmin
  intro s u hsD hu_rad hzu
  have hD_nonneg := lc_D_nonneg hL
  have hz_nonpos : x.2.1 s ≤ 0 := by
    have := hD_nonneg 0 s
    linarith
  by_cases hzs0 : x.2.1 s = 0
  · have hzu0 : x.2.1 u = 0 := by linarith
    have hD0u : x.2.2 (0, u) = 0 := by
      have hle := hL.le_add_sub 0 u (x.2.1 u) bot_le
        (Or.inl fun r _ hr => by simpa [hzu0] using hu_rad r hr)
      rw [hL.label_zero, hzu0] at hle
      exact le_antisymm (by linarith) (hD_nonneg 0 u)
    have hD0s : x.2.2 (0, s) = 0 := by rw [hsD, hzs0, neg_zero]
    have hDs0 : x.2.2 (s, 0) = 0 := by rw [hL.isPseudoDist.symm]; exact hD0s
    rw [D_eq_of_D_zero_left hL.isPseudoDist hDs0, hD0u]
  by_cases hzsm : x.2.1 s = x.2.1 m
  · have hsm : s = m := by
      by_contra hne
      exact (ne_of_gt (hmin s hne)) hzsm
    have hum : u = m := by
      by_contra hne
      have hlt : x.2.1 m < x.2.1 u := hmin u hne
      linarith [hzu, hzsm]
    rw [hsm, hum]
    exact hL.isPseudoDist.self m
  have hzm_lt_zs : x.2.1 m < x.2.1 s := lt_of_le_of_ne (hzm_le s) (Ne.symm hzsm)
  have hzs_neg : x.2.1 s < 0 := lt_of_le_of_ne hz_nonpos hzs0
  have hs_ne0 : s ≠ 0 := by
    intro h0; subst h0; exact hzs0 hL.label_zero
  have hs_ne1 : s ≠ 1 := by
    intro h1; subst h1; exact hzs0 hz1
  have hu_ne0 : u ≠ 0 := by
    intro h0; subst h0; rw [hL.label_zero] at hzu; linarith
  have hu_ne1 : u ≠ 1 := by
    intro h1; subst h1; rw [hz1] at hzu; linarith
  let y0 : I := unitInterval.symm m
  have hy0_lt : (y0 : ℝ) < 1 := by
    change ((unitInterval.symm m : I) : ℝ) < 1
    rw [unitInterval.coe_symm_eq]
    have hposm : (0 : ℝ) < (m : ℝ) := hm.1
    linarith
  have hs_lt : (s : ℝ) < 1 := unitInterval.lt_one_iff_ne_one.mpr hs_ne1
  let t0 : I := circularShift (unitInterval.symm m) s
  have hσt0 : circularShift m t0 = s := cs_left_inv hs_lt
  have hzt0 : z' t0 = x.2.1 s - x.2.1 m := by
    rw [hσ_z t0, hσt0]
  have hzy0 : z' y0 = -x.2.1 m := by
    rw [hσ_z y0]
    change x.2.1 (circularShift m (unitInterval.symm m)) - x.2.1 m = -x.2.1 m
    rw [cs_zero_symm, hL.label_zero]
    ring
  have ht0_nonneg : 0 ≤ z' t0 := positive_label_nonneg hpos' t0
  have ht0_le : z' t0 ≤ z' y0 := by
    rw [hzt0, hzy0]; linarith
  have ht_lt_y0 : z' t0 < z' y0 := by
    rw [hzt0, hzy0]; linarith
  have hD_t0_y0 : D' (t0, y0) = z' y0 - z' t0 := by
    calc
      D' (t0, y0) = x.2.2 (s, 0) := by
        rw [hσ_D, hσt0]
        change x.2.2 (s, circularShift m (unitInterval.symm m)) = x.2.2 (s, 0)
        rw [cs_zero_symm]
      _ = x.2.2 (0, s) := hL.isPseudoDist.symm s 0
      _ = -x.2.1 s := hsD
      _ = z' y0 - z' t0 := by rw [hzy0, hzt0]; ring
  have hbetween := reroot_exists_between hL hσ_D
  obtain ⟨ω, hω, hω_t0⟩ := exists_radial_geodesic_through_point hpos'
    hbetween (hpos'.zero_left y0) ht0_le hD_t0_y0
  obtain ⟨s', hs'D, hs'anc⟩ := hraduniq' y0 ω hω
  have hs'_eq : s' = y0 := by
    have hs'y0 : D' (s', y0) = 0 := by
      rw [hpos'.symm]; exact hs'D
    have hDorig : x.2.2 (circularShift m s', 0) = 0 := by
      have h := hσ_D s' y0
      rw [cs_zero_symm] at h
      rw [← h]
      exact hs'y0
    by_cases hσ0 : circularShift m s' = 0
    · exact (cs_eq_zero_iff hm).mp hσ0
    · have hDorig' : x.2.2 (0, circularShift m s') = 0 := by
        rw [hL.isPseudoDist.symm]
        exact hDorig
      rcases no_root_zero hL hV hDorig' with h0 | h1
      · exact absurd h0 hσ0
      · exact absurd h1 (cs_ne_one m s')
  subst hs'_eq
  let a : I := ancestorTime z' y0 (z' t0)
  have ht0_mem : z' t0 ∈ Icc 0 (z' y0) := ⟨ht0_nonneg, ht0_le⟩
  have hω_anc : D' (ω (z' t0), a) = 0 := hs'anc (z' t0) ht0_mem
  have hω_t0' : D' (t0, ω (z' t0)) = 0 := by
    rw [hpos'.symm]; exact hω_t0
  have hD_t0_a : D' (t0, a) = 0 := by
    have htri := hpos'.triangle t0 (ω (z' t0)) a
    rw [hω_t0', hω_anc, zero_add] at htri
    exact le_antisymm htri (positive_D_nonneg hpos' t0 a)
  let r0 : I := circularShift m a
  have hD_s_r0 : x.2.2 (s, r0) = 0 := by
    have h := hσ_D t0 a
    rw [hσt0] at h
    change D' (t0, a) = x.2.2 (s, r0) at h
    rw [← h]
    exact hD_t0_a
  have hza_label : z' a = z' t0 :=
    apply_ancestorTime (positive_z_zero hpos') ht0_nonneg ht0_le
  have ha_le_y0 : a ≤ y0 := ancestorTime_le z' y0 (z' t0)
  have ha_lt_y0 : a < y0 := by
    by_contra hnot
    have hy0_le_a : y0 ≤ a := le_of_not_gt hnot
    have heq : a = y0 := le_antisymm ha_le_y0 hy0_le_a
    rw [heq] at hza_label
    linarith
  have hz_r0 : x.2.1 r0 = x.2.1 u := by
    have hzformula : z' a = x.2.1 r0 - x.2.1 m := hσ_z a
    linarith [hzformula, hza_label, hzt0, hzu]
  have hma_lt1 : (m : ℝ) + (a : ℝ) < 1 := by
    have hy0val : (y0 : ℝ) = 1 - (m : ℝ) := by
      change ((unitInterval.symm m : I) : ℝ) = 1 - (m : ℝ)
      exact unitInterval.coe_symm_eq m
    have ha_lt : (a : ℝ) < (y0 : ℝ) := ha_lt_y0
    linarith [a.property.1]
  have hσa_val : (r0 : ℝ) = (m : ℝ) + (a : ℝ) := by
    change Int.fract ((m : ℝ) + (a : ℝ)) = (m : ℝ) + (a : ℝ)
    exact Int.fract_eq_self.mpr ⟨add_nonneg m.property.1 a.property.1, hma_lt1⟩
  have hz_ge_r0_one : ∀ r : I, r0 ≤ r → x.2.1 u ≤ x.2.1 r := by
    intro r hr
    by_cases hr1 : r = 1
    · subst hr1
      rw [hz1]
      linarith
    · have hr_lt : (r : ℝ) < 1 := unitInterval.lt_one_iff_ne_one.mpr hr1
      have hq_lower : 0 ≤ (r : ℝ) - (m : ℝ) := by
        have hr0le : (r0 : ℝ) ≤ (r : ℝ) := hr
        have hm_le_r0 : (m : ℝ) ≤ (r0 : ℝ) := by
          rw [hσa_val]; linarith [a.property.1]
        linarith
      have hq_upper : (r : ℝ) - (m : ℝ) ≤ 1 := by
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := m.property.1
        linarith
      let q : I := ⟨(r : ℝ) - (m : ℝ), hq_lower, hq_upper⟩
      have hq_ge_a : a ≤ q := by
        change (a : ℝ) ≤ (r : ℝ) - (m : ℝ)
        have hr0le : (r0 : ℝ) ≤ (r : ℝ) := hr
        rw [hσa_val] at hr0le
        linarith
      have hq_le_y0 : q ≤ y0 := by
        change (r : ℝ) - (m : ℝ) ≤ (y0 : ℝ)
        have hy0val : (y0 : ℝ) = 1 - (m : ℝ) := by
          change ((unitInterval.symm m : I) : ℝ) = 1 - (m : ℝ)
          exact unitInterval.coe_symm_eq m
        rw [hy0val]
        linarith
      have hσq : circularShift m q = r := by
        apply Subtype.ext
        change Int.fract ((m : ℝ) + ((r : ℝ) - (m : ℝ))) = (r : ℝ)
        have hsum : (m : ℝ) + ((r : ℝ) - (m : ℝ)) = (r : ℝ) := by ring
        rw [hsum]
        exact Int.fract_eq_self.mpr ⟨r.property.1, hr_lt⟩
      have hans := isAncestorTime_ancestorTime (positive_z_zero hpos') y0 ht0_nonneg
      have hmem : q ∈ uIcc a y0 := by
        rw [Set.uIcc_of_le ha_le_y0]
        exact ⟨hq_ge_a, hq_le_y0⟩
      have hmin_le := intervalMin_le z' a y0 hmem
      rw [← hans.2] at hmin_le
      have hzq := hσ_z q
      rw [hσq] at hzq
      linarith [hmin_le, hza_label, hzt0, hzq, hzu]
  have hD_r0_u : x.2.2 (r0, u) = 0 := by
    by_cases hru : r0 ≤ u
    · have hle := hL.le_add_sub r0 u (x.2.1 u) hru
        (Or.inl fun r hr1 _ => hz_ge_r0_one r hr1)
      rw [hz_r0] at hle
      exact le_antisymm (by linarith) (hD_nonneg r0 u)
    · have hur : u ≤ r0 := le_of_not_ge hru
      have hcomp : ∀ r : I, r ≤ u ∨ r0 ≤ r → x.2.1 u ≤ x.2.1 r := by
        intro r hr
        rcases hr with h1 | h2
        · exact hu_rad r h1
        · exact hz_ge_r0_one r h2
      have hle := hL.le_add_sub u r0 (x.2.1 u) hur (Or.inr hcomp)
      rw [hz_r0] at hle
      have hzero_ur : x.2.2 (u, r0) = 0 :=
        le_antisymm (by linarith) (hD_nonneg u r0)
      rw [hL.isPseudoDist.symm r0 u]
      exact hzero_ur
  have htri := hL.isPseudoDist.triangle s r0 u
  rw [hD_s_r0, hD_r0_u, add_zero] at htri
  exact le_antisymm htri (hD_nonneg s u)

/-- **The geodesic from the root to the point of least label is unique.** Almost surely, in a limit
of the rescaled contour, labels and distances of uniform trees, a time `s` whose distance to the
root is `-z s` is at distance `0` of the first hitting times of its label. -/
theorem IsScaledTripleLimit.ae_forall_eq_zero_of_eq_neg
    {π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))}
    (h : IsScaledTripleLimit π) :
    ∀ᵐ x ∂(π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))),
      ∀ s u : I, x.2.2 (0, s) = -x.2.1 s → (∀ r ≤ u, x.2.1 u ≤ x.2.1 r) →
        x.2.1 u = x.2.1 s → x.2.2 (s, u) = 0 :=
  IsScaledTripleLimit.ae_forall_eq_zero_of_eq_neg_aux
    (fun h => IsScaledTripleLimit.ae_forall_isRadialGeodesic_eq h) h

private lemma farArcs_mono {q r r' : ℝ} (h : r' ≤ r) : farArcs q r' ⊆ farArcs q r := by
  rintro x ⟨u, y, hu, hy, ha, hb⟩
  exact ⟨u, y, hu, hy.trans h, ha, hb⟩

/-- **Confluence towards the least label.** With a probability close to `1`, uniformly in the limit
law, for all times `y` close to a first hitting time `u`, the distance to the first hitting times of
the labels at most `z u - q` is the difference of the labels. -/
theorem exists_forall_measure_ne_sub_le
    {q : ℝ} (hq : 0 < q) {p : ℝ≥0∞} (hp : 0 < p) :
    ∃ r : ℝ, 0 < r ∧ ∀ π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)),
      IsScaledTripleLimit π →
        (π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)))
          {x | ∃ u v y : I, (∀ s ≤ u, x.2.1 u ≤ x.2.1 s) ∧
            (∀ s ≤ v, x.2.1 v ≤ x.2.1 s) ∧
            x.2.1 v ≤ x.2.1 u - q ∧ x.2.2 (y, u) ≤ r ∧
            x.2.2 (y, v) ≠ x.2.1 y - x.2.1 v} ≤ p := by
  let F : ℕ → Set (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)) :=
    fun k => farArcs q (1 / ((k : ℝ) + 1))
  have hFclosed : ∀ k, IsClosed (F k) := fun k => isClosed_farArcs q _
  have hanti : Antitone F := by
    intro a b hab
    apply farArcs_mono
    have hden : (0 : ℝ) < (a : ℝ) + 1 := by positivity
    have hden' : (0 : ℝ) < (b : ℝ) + 1 := by positivity
    have habℝ : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    have hab' : (a : ℝ) + 1 ≤ (b : ℝ) + 1 := by linarith
    exact one_div_le_one_div_of_le hden hab'
  have hinter : ∀ π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)),
      IsScaledTripleLimit π →
        (π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))) (⋂ k, F k) ≤ 0 := by
    intro π hπ
    have hzero : (π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)))
        (⋂ k, F k) = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hπ.ae_isLimitCode, hπ.ae_exists_forall_volume_le] with x hL hV0
      obtain ⟨C, hC⟩ := hV0
      have hV : ∀ s : I, ∃ C : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          volume.real {t : I | x.2.2 (s, t) ≤ ε} ≤ C * ε ^ (7 / 2 : ℝ) := by
        intro s
        refine ⟨C, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with ε hε
        exact hC s ε hε
      obtain ⟨r, hrpos, hrnot⟩ := hL.exists_notMem_farArcs hV hq
      intro hx
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hrpos
      have hx' : x ∈ farArcs q (1 / ((k : ℝ) + 1)) := by
        simpa [F] using Set.mem_iInter.mp hx k
      exact hrnot (farArcs_mono hk.le hx')
    rw [hzero]
  obtain ⟨k, hk⟩ := exists_forall_measure_le hFclosed hanti (c := 0) (c' := p)
    (by simpa using hp) hinter
  refine ⟨1 / ((k : ℝ) + 1), ?_, ?_⟩
  · positivity
  · intro π hπ
    have hae : {x : C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ) |
        ∃ u v y : I, (∀ s ≤ u, x.2.1 u ≤ x.2.1 s) ∧
          (∀ s ≤ v, x.2.1 v ≤ x.2.1 s) ∧
          x.2.1 v ≤ x.2.1 u - q ∧ x.2.2 (y, u) ≤ 1 / ((k : ℝ) + 1) ∧
          x.2.2 (y, v) ≠ x.2.1 y - x.2.1 v}
        ≤ᵐ[((π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))))] F k := by
      filter_upwards [hπ.ae_isLimitCode] with x hL
      intro hx
      by_contra hnot
      obtain ⟨u, v, y, hu, hv, huv, hyu, hne⟩ := hx
      exact hne (hL.eq_sub_of_notMem_farArcs hnot hu hv huv hyu)
    exact (measure_mono_ae hae).trans (hk π hπ)

private def ConfluenceMatrix (q r ε : ℝ)
    (M : Fin 2 ⊕ Fin 4 → Fin 2 ⊕ Fin 4 → ℝ) : Prop :=
  M (Sum.inl 0) (Sum.inr 0) + M (Sum.inr 0) (Sum.inl 1) = M (Sum.inl 0) (Sum.inl 1) ∧
  M (Sum.inl 0) (Sum.inr 1) + M (Sum.inr 1) (Sum.inl 1) = M (Sum.inl 0) (Sum.inl 1) ∧
  M (Sum.inl 0) (Sum.inr 2) + M (Sum.inr 2) (Sum.inl 1) = M (Sum.inl 0) (Sum.inl 1) ∧
  M (Sum.inl 0) (Sum.inr 0) + q ≤ M (Sum.inl 0) (Sum.inr 1) ∧
  M (Sum.inl 0) (Sum.inr 1) ≤ M (Sum.inl 0) (Sum.inr 2) ∧
  M (Sum.inr 3) (Sum.inr 0) ≤ r ∧
  M (Sum.inr 3) (Sum.inr 2) ≤ M (Sum.inr 3) (Sum.inr 1) +
    M (Sum.inl 0) (Sum.inr 2) - M (Sum.inl 0) (Sum.inr 1) - ε

private lemma continuous_matrix_entry (i j : Fin 2 ⊕ Fin 4) :
    Continuous fun M : Fin 2 ⊕ Fin 4 → Fin 2 ⊕ Fin 4 → ℝ => M i j :=
  (continuous_apply j).comp (continuous_apply i)

private lemma isClosed_confluenceMatrix (q r ε : ℝ) :
    IsClosed {M : Fin 2 ⊕ Fin 4 → Fin 2 ⊕ Fin 4 → ℝ | ConfluenceMatrix q r ε M} := by
  have hEq : {M : Fin 2 ⊕ Fin 4 → Fin 2 ⊕ Fin 4 → ℝ | ConfluenceMatrix q r ε M} =
      {M | M (Sum.inl 0) (Sum.inr 0) + M (Sum.inr 0) (Sum.inl 1) = M (Sum.inl 0) (Sum.inl 1)} ∩
      {M | M (Sum.inl 0) (Sum.inr 1) + M (Sum.inr 1) (Sum.inl 1) = M (Sum.inl 0) (Sum.inl 1)} ∩
      {M | M (Sum.inl 0) (Sum.inr 2) + M (Sum.inr 2) (Sum.inl 1) = M (Sum.inl 0) (Sum.inl 1)} ∩
      {M | M (Sum.inl 0) (Sum.inr 0) + q ≤ M (Sum.inl 0) (Sum.inr 1)} ∩
      {M | M (Sum.inl 0) (Sum.inr 1) ≤ M (Sum.inl 0) (Sum.inr 2)} ∩
      {M | M (Sum.inr 3) (Sum.inr 0) ≤ r} ∩
      {M | M (Sum.inr 3) (Sum.inr 2) ≤ M (Sum.inr 3) (Sum.inr 1) +
        M (Sum.inl 0) (Sum.inr 2) - M (Sum.inl 0) (Sum.inr 1) - ε} := by
    ext M
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, ConfluenceMatrix]
    tauto
  rw [hEq]
  repeat apply IsClosed.inter
  · exact isClosed_eq ((continuous_matrix_entry _ _).add (continuous_matrix_entry _ _))
      (continuous_matrix_entry _ _)
  · exact isClosed_eq ((continuous_matrix_entry _ _).add (continuous_matrix_entry _ _))
      (continuous_matrix_entry _ _)
  · exact isClosed_eq ((continuous_matrix_entry _ _).add (continuous_matrix_entry _ _))
      (continuous_matrix_entry _ _)
  · exact isClosed_le ((continuous_matrix_entry _ _).add continuous_const)
      (continuous_matrix_entry _ _)
  · exact isClosed_le (continuous_matrix_entry _ _) (continuous_matrix_entry _ _)
  · exact isClosed_le (continuous_matrix_entry _ _) continuous_const
  · exact isClosed_le (continuous_matrix_entry _ _)
      (((continuous_matrix_entry _ _).add (continuous_matrix_entry _ _)).sub
        (continuous_matrix_entry _ _) |>.sub continuous_const)

private lemma confluenceMatrix_mono_epsilon {q r ε ε' : ℝ} (h : ε' ≤ ε)
    {M : Fin 2 ⊕ Fin 4 → Fin 2 ⊕ Fin 4 → ℝ} (hM : ConfluenceMatrix q r ε M) :
    ConfluenceMatrix q r ε' M := by
  rcases hM with ⟨h1, h2, h3, h4, h5, h6, h7⟩
  refine ⟨h1, h2, h3, h4, h5, h6, ?_⟩
  linarith

private abbrev TripleSpace := C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)

private def confluenceRootSet (q r ε : ℝ) : Set TripleSpace :=
  {x | ∃ m : I, (∀ s, x.2.1 m ≤ x.2.1 s) ∧ ∃ w : Fin 4 → I,
    ConfluenceMatrix q r ε (fun i j =>
      x.2.2 (Sum.elim ![0, m] w i, Sum.elim ![0, m] w j))}

private def confluenceSwappedSet (q r ε : ℝ) : Set TripleSpace :=
  {x | ∃ m : I, (∀ s, x.2.1 m ≤ x.2.1 s) ∧ ∃ w : Fin 4 → I,
    ConfluenceMatrix q r ε (fun i j =>
      x.2.2 (Sum.elim ![m, 0] w i, Sum.elim ![m, 0] w j))}

private def confluenceBadSub (q r : ℝ) : Set TripleSpace :=
  {x | ∃ u v y : I, (∀ s ≤ u, x.2.1 u ≤ x.2.1 s) ∧
    (∀ s ≤ v, x.2.1 v ≤ x.2.1 s) ∧
    x.2.1 v ≤ x.2.1 u - q ∧ x.2.2 (y, u) ≤ r ∧
    x.2.2 (y, v) ≠ x.2.1 y - x.2.1 v}

private def confluenceBadAdd (q r : ℝ) : Set TripleSpace :=
  {x | ∃ u v w y : I, (∀ s ≤ u, x.2.1 u ≤ x.2.1 s) ∧
    (∀ s ≤ v, x.2.1 v ≤ x.2.1 s) ∧
    (∀ s ≤ w, x.2.1 w ≤ x.2.1 s) ∧
    x.2.1 u + q ≤ x.2.1 v ∧ x.2.1 v ≤ x.2.1 w ∧
    x.2.2 (y, u) ≤ r ∧
    x.2.2 (y, w) ≠ x.2.2 (y, v) + (x.2.1 w - x.2.1 v)}

private lemma exists_radial_eq_of_D_zero {e z : C(I, ℝ)} {D : C(I × I, ℝ)}
    (hL : IsLimitCode e z D) {m : I}
    (hmin : ∀ s, s ≠ m → z m < z s)
    (hfirst : ∀ s u : I, D (0, s) = -z s → (∀ r ≤ u, z u ≤ z r) →
      z u = z s → D (s, u) = 0)
    {g : I} (hDg : D (0, g) = -z g) :
    ∃ u : I, (∀ r ≤ u, z u ≤ z r) ∧ z u = z g ∧ D (g, u) = 0 := by
  have hzg_le : z g ≤ 0 := by
    have := lc_D_nonneg hL 0 g
    linarith
  have hzmg := lc_z_min_le hL hmin g
  obtain ⟨u, hu_rad, hzu⟩ := exists_radial_of_label hL.label_zero hzmg hzg_le
  exact ⟨u, hu_rad, hzu, hfirst g u hDg hu_rad hzu⟩

set_option linter.unusedVariables false in
private lemma measure_confluenceRootSet_le
    (hunique : ∀ {π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))}
      (h : IsScaledTripleLimit π),
      ∀ᵐ x ∂(π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))),
        ∃ m ∈ Ioo (0 : I) 1, (∀ s, s ≠ m → x.2.1 m < x.2.1 s) ∧
        IsPositiveCode (rerootTriple m x).1 (rerootTriple m x).2.1
          (fun s t => (rerootTriple m x).2.2 (s, t)) ∧
        ∀ (s : I) (ω : ℝ → I),
          IsRadialGeodesic (rerootTriple m x).2.1
            (fun s t => (rerootTriple m x).2.2 (s, t)) s ω →
          ∃ s', (rerootTriple m x).2.2 (s, s') = 0 ∧
            ∀ t ∈ Icc 0 ((rerootTriple m x).2.1 s),
              (rerootTriple m x).2.2 (ω t, ancestorTime (rerootTriple m x).2.1 s' t) = 0)
    {q r : ℝ} {p : ℝ≥0∞} (hp : 0 < p) {ε : ℝ} (hε : 0 < ε)
    (hsecond : ∀ π : ProbabilityMeasure TripleSpace, IsScaledTripleLimit π →
      (π : Measure TripleSpace) (confluenceBadSub q r) ≤ p) :
    ∀ π : ProbabilityMeasure TripleSpace, IsScaledTripleLimit π →
      (π : Measure TripleSpace) (confluenceRootSet q r ε) ≤ p := by
  intro π hπ
  have hsub : confluenceRootSet q r ε ≤ᵐ[((π : Measure TripleSpace))]
      confluenceBadSub q r := by
    filter_upwards [hπ.ae_isLimitCode, hunique hπ,
      IsScaledTripleLimit.ae_forall_eq_zero_of_eq_neg_aux hunique hπ]
      with x hL hU hfirst
    intro hA
    rcases hA with ⟨m', hm'_le, w, hM⟩
    obtain ⟨m, hm, hmin, hpos, hrad⟩ := hU
    have hm_eq : m' = m := by
      by_contra hne
      have h1 : x.2.1 m ≤ x.2.1 m' := lc_z_min_le hL hmin m'
      have h2 : x.2.1 m < x.2.1 m' := hmin m' hne
      have h3 : x.2.1 m' ≤ x.2.1 m := hm'_le m
      linarith
    subst m'
    rcases hM with ⟨hs0, hs1, hs2, hq12, hq23, hyr, hcon⟩
    have hs0' : x.2.2 (0, w 0) + x.2.2 (w 0, m) = x.2.2 (0, m) := by
      simpa [Sum.elim] using hs0
    have hs1' : x.2.2 (0, w 1) + x.2.2 (w 1, m) = x.2.2 (0, m) := by
      simpa [Sum.elim] using hs1
    have hs2' : x.2.2 (0, w 2) + x.2.2 (w 2, m) = x.2.2 (0, m) := by
      simpa [Sum.elim] using hs2
    have hDg1 : x.2.2 (0, w 0) = -x.2.1 (w 0) :=
      lc_D_zero_of_triangle_eq hL hm hmin hs0'
    have hDg2 : x.2.2 (0, w 1) = -x.2.1 (w 1) :=
      lc_D_zero_of_triangle_eq hL hm hmin hs1'
    have hDg3 : x.2.2 (0, w 2) = -x.2.1 (w 2) :=
      lc_D_zero_of_triangle_eq hL hm hmin hs2'
    obtain ⟨u1, hu1_rad, hzu1, hDg1u1⟩ :=
      exists_radial_eq_of_D_zero hL hmin hfirst hDg1
    obtain ⟨u2, hu2_rad, hzu2, hDg2u2⟩ :=
      exists_radial_eq_of_D_zero hL hmin hfirst hDg2
    obtain ⟨u3, hu3_rad, hzu3, hDg3u3⟩ :=
      exists_radial_eq_of_D_zero hL hmin hfirst hDg3
    have hq12' : x.2.2 (0, w 0) + q ≤ x.2.2 (0, w 1) := by
      simpa [Sum.elim] using hq12
    have hq23' : x.2.2 (0, w 1) ≤ x.2.2 (0, w 2) := by
      simpa [Sum.elim] using hq23
    have hzu12 : x.2.1 u2 ≤ x.2.1 u1 - q := by
      linarith [hq12', hDg1, hDg2, hzu1, hzu2]
    have hzu23 : x.2.1 u3 ≤ x.2.1 u2 := by
      linarith [hq23', hDg2, hDg3, hzu2, hzu3]
    have hzu13 : x.2.1 u3 ≤ x.2.1 u1 - q := le_trans hzu23 hzu12
    have hyr' : x.2.2 (w 3, w 0) ≤ r := by
      simpa [Sum.elim] using hyr
    have hyu1 : x.2.2 (w 3, u1) ≤ r := by
      rw [← D_eq_of_D_zero_right hL.isPseudoDist hDg1u1]
      exact hyr'
    have hcon' : x.2.2 (w 3, w 2) ≤ x.2.2 (w 3, w 1) +
        x.2.2 (0, w 2) - x.2.2 (0, w 1) - ε := by
      simpa [Sum.elim] using hcon
    rw [D_eq_of_D_zero_right hL.isPseudoDist hDg3u3,
      D_eq_of_D_zero_right hL.isPseudoDist hDg2u2] at hcon'
    have hcon3 : x.2.2 (w 3, u3) ≤ x.2.2 (w 3, u2) -
        x.2.1 u3 + x.2.1 u2 - ε := by
      linarith [hcon', hDg2, hDg3, hzu2, hzu3]
    by_cases h3 : x.2.2 (w 3, u3) = x.2.1 (w 3) - x.2.1 u3
    · by_cases h2 : x.2.2 (w 3, u2) = x.2.1 (w 3) - x.2.1 u2
      · exfalso
        linarith [hcon3, h3, h2, hε]
      · exact ⟨u1, u2, w 3, hu1_rad, hu2_rad, hzu12, hyu1, h2⟩
    · exact ⟨u1, u3, w 3, hu1_rad, hu3_rad, hzu13, hyu1, h3⟩
  exact (measure_mono_ae hsub).trans (hsecond π hπ)

set_option linter.unusedVariables false in
private lemma measure_confluenceSwappedSet_le
    (hunique : ∀ {π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))}
      (h : IsScaledTripleLimit π),
      ∀ᵐ x ∂(π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))),
        ∃ m ∈ Ioo (0 : I) 1, (∀ s, s ≠ m → x.2.1 m < x.2.1 s) ∧
        IsPositiveCode (rerootTriple m x).1 (rerootTriple m x).2.1
          (fun s t => (rerootTriple m x).2.2 (s, t)) ∧
        ∀ (s : I) (ω : ℝ → I),
          IsRadialGeodesic (rerootTriple m x).2.1
            (fun s t => (rerootTriple m x).2.2 (s, t)) s ω →
          ∃ s', (rerootTriple m x).2.2 (s, s') = 0 ∧
            ∀ t ∈ Icc 0 ((rerootTriple m x).2.1 s),
              (rerootTriple m x).2.2 (ω t, ancestorTime (rerootTriple m x).2.1 s' t) = 0)
    {q r : ℝ} {p : ℝ≥0∞} (hp : 0 < p)
    (hsecond : ∀ π : ProbabilityMeasure TripleSpace, IsScaledTripleLimit π →
      (π : Measure TripleSpace) (confluenceBadSub q r) ≤ p)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ π : ProbabilityMeasure TripleSpace, IsScaledTripleLimit π →
      (π : Measure TripleSpace) (confluenceSwappedSet q r ε) ≤ p := by
  intro π hπ
  have hroot := measure_confluenceRootSet_le hunique hp hε hsecond π hπ
  have hswap_eq : (π : Measure TripleSpace) (confluenceRootSet q r ε) =
      (π : Measure TripleSpace) (confluenceSwappedSet q r ε) := by
    simpa [confluenceRootSet, confluenceSwappedSet] using
      (hπ.measure_exchange (κ := Fin 4) (F := {M | ConfluenceMatrix q r ε M})
        (isClosed_confluenceMatrix q r ε))
  rw [← hswap_eq]
  exact hroot

set_option linter.unusedVariables false in
private lemma confluenceBadAdd_subset_union
    (hunique : ∀ {π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))}
      (h : IsScaledTripleLimit π),
      ∀ᵐ x ∂(π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))),
        ∃ m ∈ Ioo (0 : I) 1, (∀ s, s ≠ m → x.2.1 m < x.2.1 s) ∧
        IsPositiveCode (rerootTriple m x).1 (rerootTriple m x).2.1
          (fun s t => (rerootTriple m x).2.2 (s, t)) ∧
        ∀ (s : I) (ω : ℝ → I),
          IsRadialGeodesic (rerootTriple m x).2.1
            (fun s t => (rerootTriple m x).2.2 (s, t)) s ω →
          ∃ s', (rerootTriple m x).2.2 (s, s') = 0 ∧
            ∀ t ∈ Icc 0 ((rerootTriple m x).2.1 s),
              (rerootTriple m x).2.2 (ω t, ancestorTime (rerootTriple m x).2.1 s' t) = 0)
    {q r : ℝ} (π : ProbabilityMeasure TripleSpace) (hπ : IsScaledTripleLimit π) :
    confluenceBadAdd q r ≤ᵐ[((π : Measure TripleSpace))]
      ⋃ k : ℕ, confluenceSwappedSet q r (1 / ((k : ℝ) + 1)) := by
  filter_upwards [hπ.ae_isLimitCode, hunique hπ] with x hL hU
  intro hBad
  obtain ⟨m, hm, hmin, hpos, hrad⟩ := hU
  rcases hBad with ⟨u, v, w, y, hu_rad, hv_rad, hw_rad, huv_q, hvw, hyu, hne⟩
  have hD_mu : x.2.2 (m, u) = x.2.1 u - x.2.1 m := lc_D_m_eq_sub hL hmin u
  have hD_mv : x.2.2 (m, v) = x.2.1 v - x.2.1 m := lc_D_m_eq_sub hL hmin v
  have hD_mw : x.2.2 (m, w) = x.2.1 w - x.2.1 m := lc_D_m_eq_sub hL hmin w
  have hD_m0 : x.2.2 (m, 0) = -x.2.1 m := by
    rw [hL.isPseudoDist.symm]
    exact lc_D_zero_m hL hm hmin
  have hD_u0 : x.2.2 (u, 0) = -x.2.1 u := by
    rw [hL.isPseudoDist.symm]
    exact lc_D_zero_eq_of_radial hL hu_rad
  have hD_v0 : x.2.2 (v, 0) = -x.2.1 v := by
    rw [hL.isPseudoDist.symm]
    exact lc_D_zero_eq_of_radial hL hv_rad
  have hD_w0 : x.2.2 (w, 0) = -x.2.1 w := by
    rw [hL.isPseudoDist.symm]
    exact lc_D_zero_eq_of_radial hL hw_rad
  have hD_vw : x.2.2 (v, w) = x.2.1 w - x.2.1 v := by
    rw [hL.isPseudoDist.symm]
    exact lc_D_eq_sub_of_radial hL hw_rad hv_rad hvw
  have hle : x.2.2 (y, w) ≤ x.2.2 (y, v) + (x.2.1 w - x.2.1 v) := by
    have htri := hL.isPseudoDist.triangle y v w
    rw [hD_vw] at htri
    exact htri
  have hgap : 0 < x.2.2 (y, v) + (x.2.1 w - x.2.1 v) - x.2.2 (y, w) := by
    exact sub_pos.mpr (lt_of_le_of_ne hle hne)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hgap
  have hεle : ((k : ℝ) + 1)⁻¹ ≤ x.2.2 (y, v) + (x.2.1 w - x.2.1 v) - x.2.2 (y, w) := by
    simpa [one_div] using hk.le
  refine Set.mem_iUnion.mpr ⟨k, ?_⟩
  refine ⟨m, lc_z_min_le hL hmin, ![u, v, w, y], ?_⟩
  unfold ConfluenceMatrix
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Sum.elim]
    linarith [hD_mu, hD_u0, hD_m0]
  · simp [Sum.elim]
    linarith [hD_mv, hD_v0, hD_m0]
  · simp [Sum.elim]
    linarith [hD_mw, hD_w0, hD_m0]
  · simp [Sum.elim]
    linarith [hD_mu, hD_mv, huv_q]
  · simp [Sum.elim]
    linarith [hD_mv, hD_mw, hvw]
  · simp [Sum.elim]
    exact hyu
  · simp [Sum.elim]
    linarith [hD_mv, hD_mw, hεle]

set_option linter.unusedVariables false in
private theorem exists_forall_measure_ne_add_le_aux
    (hunique : ∀ {π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))}
      (h : IsScaledTripleLimit π),
      ∀ᵐ x ∂(π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))),
        ∃ m ∈ Ioo (0 : I) 1, (∀ s, s ≠ m → x.2.1 m < x.2.1 s) ∧
        IsPositiveCode (rerootTriple m x).1 (rerootTriple m x).2.1
          (fun s t => (rerootTriple m x).2.2 (s, t)) ∧
        ∀ (s : I) (ω : ℝ → I),
          IsRadialGeodesic (rerootTriple m x).2.1
            (fun s t => (rerootTriple m x).2.2 (s, t)) s ω →
          ∃ s', (rerootTriple m x).2.2 (s, s') = 0 ∧
            ∀ t ∈ Icc 0 ((rerootTriple m x).2.1 s),
              (rerootTriple m x).2.2 (ω t, ancestorTime (rerootTriple m x).2.1 s' t) = 0)
    {q : ℝ} (hq : 0 < q) {p : ℝ≥0∞} (hp : 0 < p) :
    ∃ r : ℝ, 0 < r ∧ ∀ π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)),
      IsScaledTripleLimit π →
        (π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)))
          {x | ∃ u v w y : I, (∀ s ≤ u, x.2.1 u ≤ x.2.1 s) ∧
            (∀ s ≤ v, x.2.1 v ≤ x.2.1 s) ∧ (∀ s ≤ w, x.2.1 w ≤ x.2.1 s) ∧
            x.2.1 u + q ≤ x.2.1 v ∧ x.2.1 v ≤ x.2.1 w ∧
            x.2.2 (y, u) ≤ r ∧
            x.2.2 (y, w) ≠ x.2.2 (y, v) + (x.2.1 w - x.2.1 v)} ≤ p := by
  obtain ⟨r, hrpos, hsecond_eq⟩ := exists_forall_measure_ne_sub_le hq hp
  refine ⟨r, hrpos, ?_⟩
  intro π hπ
  change (π : Measure TripleSpace) (confluenceBadAdd q r) ≤ p
  have hsecond : ∀ ρ : ProbabilityMeasure TripleSpace, IsScaledTripleLimit ρ →
      (ρ : Measure TripleSpace) (confluenceBadSub q r) ≤ p := by
    intro ρ hρ
    simpa [confluenceBadSub] using hsecond_eq ρ hρ
  let B : ℕ → Set TripleSpace :=
    fun k => confluenceSwappedSet q r (1 / ((k : ℝ) + 1))
  have hBmono : Monotone B := by
    intro a b hab x hx
    rcases hx with ⟨m, hm, w, hM⟩
    refine ⟨m, hm, w, confluenceMatrix_mono_epsilon ?_ hM⟩
    have habℝ : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    have hposa : (0 : ℝ) < (a : ℝ) + 1 := by positivity
    have hle : (a : ℝ) + 1 ≤ (b : ℝ) + 1 := by linarith
    exact one_div_le_one_div_of_le hposa hle
  have hBle : ∀ k, (π : Measure TripleSpace) (B k) ≤ p := by
    intro k
    have hεpos : 0 < 1 / ((k : ℝ) + 1) := by positivity
    exact measure_confluenceSwappedSet_le hunique hp hsecond hεpos π hπ
  have hBunion_le : (π : Measure TripleSpace) (⋃ k, B k) ≤ p := by
    rw [hBmono.measure_iUnion]
    exact iSup_le hBle
  have hsub := confluenceBadAdd_subset_union (q := q) (r := r) hunique π hπ
  exact (measure_mono_ae hsub).trans hBunion_le

/-- **Confluence towards the root.** With a probability close to `1`, uniformly in the limit law,
for all times `y` close to a first hitting time `u`, the distances from `y` to the first hitting
times of the labels at least `z u + q` grow like these labels. -/
theorem exists_forall_measure_ne_add_le
    {q : ℝ} (hq : 0 < q) {p : ℝ≥0∞} (hp : 0 < p) :
    ∃ r : ℝ, 0 < r ∧ ∀ π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)),
      IsScaledTripleLimit π →
        (π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)))
          {x | ∃ u v w y : I, (∀ s ≤ u, x.2.1 u ≤ x.2.1 s) ∧
            (∀ s ≤ v, x.2.1 v ≤ x.2.1 s) ∧ (∀ s ≤ w, x.2.1 w ≤ x.2.1 s) ∧
            x.2.1 u + q ≤ x.2.1 v ∧ x.2.1 v ≤ x.2.1 w ∧
            x.2.2 (y, u) ≤ r ∧
            x.2.2 (y, w) ≠ x.2.2 (y, v) + (x.2.1 w - x.2.1 v)} ≤ p :=
  exists_forall_measure_ne_add_le_aux (fun h => IsScaledTripleLimit.ae_forall_isRadialGeodesic_eq h)
    hq hp

end BrownianMap

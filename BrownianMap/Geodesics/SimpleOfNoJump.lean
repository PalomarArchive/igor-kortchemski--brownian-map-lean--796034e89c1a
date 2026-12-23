/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Geodesics.Minimal
public import BrownianMap.Geodesics.RadialJump

/-!
# Simple times of a positive code when the extremal path does not jump

When the least label of a code is attained at a single time `m`, and the code read from `m`
backwards is positive, absence of a radial jump implies that `m` is left simple.
-/

@[expose] public section

open Set Filter Topology BGW.ContinuumTrees.Coding
open scoped unitInterval

namespace BrownianMap

/-! ## Basic order and metric helpers -/

/-- The reflection of a time `s` across `m`, when `s ≤ m`. -/
private def subTime (m s : I) (h : s ≤ m) : I :=
  ⟨(m : ℝ) - s, sub_nonneg.mpr h, by linarith [s.2.1, m.2.2]⟩

private lemma subTime_val (m s : I) (h : s ≤ m) : (subTime m s h : ℝ) = m - s := rfl

private lemma subTime_le_subTime_iff {m s t : I} (hs : s ≤ m) (ht : t ≤ m) :
    subTime m s hs ≤ subTime m t ht ↔ t ≤ s := by
  change (m : ℝ) - (s : ℝ) ≤ (m : ℝ) - (t : ℝ) ↔ (t : ℝ) ≤ (s : ℝ)
  constructor <;> intro h <;> linarith

private lemma subTime_lt_subTime_iff {m s t : I} (hs : s ≤ m) (ht : t ≤ m) :
    subTime m s hs < subTime m t ht ↔ t < s := by
  change (m : ℝ) - (s : ℝ) < (m : ℝ) - (t : ℝ) ↔ (t : ℝ) < (s : ℝ)
  constructor <;> intro h <;> linarith

private lemma subTime_le_m (m s : I) (h : s ≤ m) : subTime m s h ≤ m := by
  change (m : ℝ) - (s : ℝ) ≤ (m : ℝ)
  have : (0 : ℝ) ≤ (s : ℝ) := s.2.1
  linarith

private lemma subTime_lt_self_iff {m s : I} (h : s ≤ m) :
    subTime m s h < m ↔ 0 < s := by
  change (m : ℝ) - (s : ℝ) < (m : ℝ) ↔ (0 : ℝ) < (s : ℝ)
  constructor <;> intro h' <;> linarith

private lemma IsPositiveCode.z_zero {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) : z 0 = 0 := by
  rw [← h.zero_left 0, h.self 0]

private lemma IsPositiveCode.z_nonneg {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) (s : I) : 0 ≤ z s := by
  have h1 := h.triangle s 0 s
  rw [h.self s, h.symm s 0] at h1
  have hzero := h.zero_left s
  linarith

private lemma IsPositiveCode.D_nonneg {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) (s t : I) : 0 ≤ D s t := by
  have h1 := h.triangle s t s
  rw [h.self s, h.symm t s] at h1
  linarith

private lemma z_eq_of_D_eq_zero {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) {s t : I} (hst : D s t = 0) : z s = z t := by
  have habs := h.abs_sub_le s t
  rw [hst] at habs
  have h0 : |z s - z t| = 0 := le_antisymm habs (abs_nonneg _)
  linarith [abs_eq_zero.mp h0]

private lemma D_eq_of_D_zero_left {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) {a b : I} (hab : D a b = 0) (c : I) : D a c = D b c := by
  apply le_antisymm
  · have h1 := h.triangle a b c
    rwa [hab, zero_add] at h1
  · have h2 := h.triangle b a c
    have hba : D b a = 0 := by rw [← h.symm a b]; exact hab
    rwa [hba, zero_add] at h2

private lemma D_eq_of_D_zero_right {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) {a b : I} (hab : D a b = 0) (c : I) : D c a = D c b := by
  rw [h.symm c a, h.symm c b]
  exact D_eq_of_D_zero_left h hab c

private lemma codingDist_pos_of_pos {e : C(I, ℝ)} (he0 : e 0 = 0) {t : I}
    (ht : 0 < e t) : 0 < codingDist e t 0 := by
  have hmin : intervalMin e t 0 ≤ e 0 := intervalMin_le e t 0 Set.right_mem_uIcc
  rw [he0] at hmin
  unfold codingDist
  rw [he0]
  linarith

private lemma no_codingDist_zero_of_D_zero {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) {m : I} (hzm : 0 < z m)
    (hs : ∀ a < m, codingDist e a m ≠ 0) {a b : I}
    (hab : a < b) (hbm : b ≤ m) (hcd : codingDist e a b = 0) (hDb : D b m = 0) : False := by
  have hzb : z b = z m := z_eq_of_D_eq_zero h hDb
  have hskel : IsSkeletonTime e b := by
    refine ⟨a, hab.ne, ?_⟩
    rw [codingDist_comm, hcd]
  have hcd_bm : codingDist e b m = 0 :=
    h.codingDist_eq_zero hDb (hzb ▸ hzm) hskel
  have hcd_am : codingDist e a m = 0 := by
    have htri := codingDist_triangle e a b m
    rw [hcd, hcd_bm, add_zero] at htri
    exact le_antisymm htri (codingDist_nonneg e a m)
  exact hs a (lt_of_lt_of_le hab hbm) hcd_am

/-! ## The minimal geodesic to `m` -/

private lemma minimalTime_dist_end {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) {s : I} {r : ℝ} (hr : r ∈ Icc 0 (z s)) :
    D (minimalTime z D s r) s = z s - r := by
  have hμ := h.isRadialGeodesic_minimalTime s
  have hzs : z s ∈ Icc (0 : ℝ) (z s) := ⟨IsPositiveCode.z_nonneg h s, le_rfl⟩
  have h1 : D (minimalTime z D s r) (minimalTime z D s (z s)) = z s - r := by
    have hval := hμ.2.2 r hr (z s) hzs
    rwa [abs_of_nonneg (sub_nonneg.mpr hr.2)] at hval
  have h2 : D (minimalTime z D s (z s)) s = 0 := hμ.2.1
  apply le_antisymm
  · have htri := h.triangle (minimalTime z D s r) (minimalTime z D s (z s)) s
    rw [h1, h2, add_zero] at htri
    exact htri
  · have htri := h.triangle (minimalTime z D s r) s (minimalTime z D s (z s))
    have hsμ : D s (minimalTime z D s (z s)) = 0 := by
      rw [h.symm s (minimalTime z D s (z s))]
      exact h2
    rw [hsμ, add_zero, h1] at htri
    exact htri

private lemma minimalTime_le_of_D_eq_zero {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) {s : I} {r : ℝ} (hr : r ∈ Icc 0 (z s))
    (hr0 : 0 < r) (hrs : r < z s) {a : I}
    (has : a ≤ s) (hDa : D a (minimalTime z D s r) = 0) :
    minimalTime z D s r ≤ a := by
  have hμ := h.isRadialGeodesic_minimalTime s
  have hμa : D (minimalTime z D s r) a = 0 := by
    rw [h.symm (minimalTime z D s r) a]
    exact hDa
  let Ω : ℝ → I := fun u => if u = r then a else minimalTime z D s u
  have hΩ : IsRadialGeodesic z D s Ω := by
    refine ⟨?_, ?_, ?_⟩
    · have h0r : (0 : ℝ) ≠ r := ne_of_lt hr0
      have hΩ0 : Ω 0 = minimalTime z D s 0 := by
        dsimp only [Ω]
        rw [ite_eq_right h0r]
      rw [hΩ0]
      exact hμ.1
    · have hsr : z s ≠ r := ne_of_gt hrs
      have hΩs : Ω (z s) = minimalTime z D s (z s) := by
        dsimp only [Ω]
        rw [ite_eq_right hsr]
      rw [hΩs]
      exact hμ.2.1
    · intro u hu v hv
      by_cases hur : u = r
      · by_cases hvr : v = r
        · rw [hur, hvr]
          dsimp only [Ω]
          simpa using h.self a
        · have hΩu : Ω u = a := by
            dsimp only [Ω]
            rw [ite_eq_left hur]
          have hΩv : Ω v = minimalTime z D s v := by
            dsimp only [Ω]
            rw [ite_eq_right hvr]
          rw [hΩu, hΩv, hur]
          have heq : D a (minimalTime z D s v) =
              D (minimalTime z D s r) (minimalTime z D s v) := by
            apply le_antisymm
            · have h1 := h.triangle a (minimalTime z D s r) (minimalTime z D s v)
              rwa [hDa, zero_add] at h1
            · have h2 := h.triangle (minimalTime z D s r) a (minimalTime z D s v)
              rwa [hμa, zero_add] at h2
          rw [heq]
          exact hμ.2.2 r hr v hv
      · by_cases hvr : v = r
        · have hΩu : Ω u = minimalTime z D s u := by
            dsimp only [Ω]
            rw [ite_eq_right hur]
          have hΩv : Ω v = a := by
            dsimp only [Ω]
            rw [ite_eq_left hvr]
          rw [hΩu, hΩv, hvr]
          have heq : D (minimalTime z D s u) a =
              D (minimalTime z D s u) (minimalTime z D s r) := by
            apply le_antisymm
            · have h1 := h.triangle (minimalTime z D s u) (minimalTime z D s r) a
              rwa [hμa, add_zero] at h1
            · have h2 := h.triangle (minimalTime z D s u) a (minimalTime z D s r)
              rwa [hDa, add_zero] at h2
          rw [heq]
          exact hμ.2.2 u hu r hr
        · have hΩu : Ω u = minimalTime z D s u := by
            dsimp only [Ω]
            rw [ite_eq_right hur]
          have hΩv : Ω v = minimalTime z D s v := by
            dsimp only [Ω]
            rw [ite_eq_right hvr]
          rw [hΩu, hΩv]
          exact hμ.2.2 u hu v hv
  have hstay : ∀ u ∈ Icc (0 : ℝ) (z s), Ω u ≤ s := by
    intro u hu
    by_cases hur : u = r
    · have hΩu : Ω u = a := by
        dsimp only [Ω]
        rw [ite_eq_left hur]
      rw [hΩu]
      exact has
    · have hΩu : Ω u = minimalTime z D s u := by
        dsimp only [Ω]
        rw [ite_eq_right hur]
      rw [hΩu]
      exact h.minimalTime_le hu
  have hle := IsRadialGeodesic.minimalTime_le (z := z) (D := D) (s := s) hΩ hstay r
  have hΩr : Ω r = a := by
    dsimp only [Ω]
    simp
  rwa [hΩr] at hle

private lemma subTime_congr {m s t : I} (hs : s ≤ m) (ht : t ≤ m) (h : s = t) :
    subTime m s hs = subTime m t ht := by
  subst h
  exact Subtype.ext rfl

private lemma exists_radialGeodesic_le {z e' z' : C(I, ℝ)} {D : C(I × I, ℝ)}
    {D' : I → I → ℝ} (h : IsPositiveCode e' z' D') {m y : I} (hym : y ≤ m)
    (hz : ∀ s t : I, (t : ℝ) = m - s → z' s = z t - z m)
    (hD : ∀ s t s' t' : I, (t : ℝ) = m - s → (t' : ℝ) = m - s' →
      D' s s' = D (t, t'))
    (hzm : z m = -z' m) {x : ℝ} (hx0 : 0 < x) (hxL : x < z' m)
    {ω' : ℝ → I} (hω'x : ω' x = y)
    (hω'_le : ∀ r ∈ Icc 0 x, ω' r ≤ m)
    (hω'_label : ∀ r ∈ Icc 0 x, z (ω' r) = -r)
    (hω'_dist0 : ∀ r ∈ Icc 0 x, D (0, ω' r) = r)
    (hω'_dist : ∀ r ∈ Icc 0 x, ∀ r' ∈ Icc 0 x, D (ω' r, ω' r') = |r - r'|) :
    ∃ Ω : ℝ → I, IsRadialGeodesic z' D' m Ω ∧
      (∀ r ∈ Icc 0 (z' m), Ω r ≤ m) ∧ Ω (z' m - x) = subTime m y hym := by
  let L : ℝ := z' m
  let s : I := subTime m y hym
  have hLpos : 0 < L := lt_trans hx0 hxL
  have hzs : z' s = L - x := by
    have h1 : z' s = z y - z m := by
      apply hz s y
      change (y : ℝ) = (m : ℝ) - ((m : ℝ) - (y : ℝ))
      ring
    have h2 : z y = -x := by
      have hxmem : x ∈ Icc (0 : ℝ) x := ⟨hx0.le, le_rfl⟩
      rw [← hω'x]
      exact hω'_label x hxmem
    rw [h1, h2, hzm]
    dsimp [L]
    ring
  have hmemLx : L - x ∈ Icc (0 : ℝ) L := ⟨by linarith, by linarith⟩
  have hseg : ∀ {t : ℝ}, t ∈ Icc (L - x) L → L - t ∈ Icc (0 : ℝ) x := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2, hx0, hxL]
  let Ω : ℝ → I := fun t =>
    if ht : t ∈ Icc (0 : ℝ) L then
      if htx : t < L - x then ancestorTime z' s t
      else subTime m (ω' (L - t)) (by
        apply hω'_le
        exact hseg ⟨le_of_not_gt htx, ht.2⟩)
    else 0
  have hΩLx : Ω (L - x) = s := by
    have hmem : L - x ∈ Icc (0 : ℝ) L := hmemLx
    have hnot : ¬ (L - x < L - x) := lt_irrefl _
    have h1 : Ω (L - x) = subTime m (ω' (L - (L - x))) (by
        apply hω'_le
        exact hseg ⟨le_of_not_gt hnot, hmem.2⟩) := by
      dsimp only [Ω]
      rw [dite_eq_left hmem, dite_eq_right hnot]
    have h2 : subTime m (ω' (L - (L - x))) (by
        apply hω'_le
        exact hseg ⟨le_of_not_gt hnot, hmem.2⟩) = subTime m y hym := by
      apply subTime_congr
      rw [show L - (L - x) = x by ring, hω'x]
    rw [h1, h2]
  have hlabel : ∀ t ∈ Icc (0 : ℝ) L, z' (Ω t) = t := by
    intro t ht
    have hΩ : Ω t = if htx : t < L - x then ancestorTime z' s t
        else subTime m (ω' (L - t)) (by
          apply hω'_le
          exact hseg ⟨le_of_not_gt ‹_›, ht.2⟩) := by
      dsimp only [Ω]
      rw [dite_eq_left ht]
    rw [hΩ]
    by_cases htx : t < L - x
    · rw [dite_eq_left htx]
      exact apply_ancestorTime (IsPositiveCode.z_zero h) ht.1 (by linarith [htx, hzs])
    · rw [dite_eq_right htx]
      have hmemx : L - t ∈ Icc (0 : ℝ) x := hseg ⟨le_of_not_gt htx, ht.2⟩
      have hsub : z' (subTime m (ω' (L - t)) (hω'_le (L - t) hmemx)) =
          z (ω' (L - t)) - z m := by
        apply hz
        change (ω' (L - t) : ℝ) = (m : ℝ) - ((m : ℝ) - (ω' (L - t) : ℝ))
        ring
      rw [hsub, hω'_label (L - t) hmemx, hzm]
      dsimp [L]
      ring
  have hrad : IsRadialGeodesic z' D' m Ω := by
    refine ⟨?_, ?_, ?_⟩
    · rw [h.zero_left (Ω 0)]
      exact hlabel 0 ⟨le_rfl, hLpos.le⟩
    · have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) x := ⟨le_rfl, hx0.le⟩
      have hΩL : Ω L = subTime m (ω' 0) (hω'_le 0 h0mem) := by
        have hmem : L ∈ Icc (0 : ℝ) L := ⟨hLpos.le, le_rfl⟩
        have hnot : ¬ (L < L - x) := by linarith
        have h1 : Ω L = subTime m (ω' (L - L)) (by
            apply hω'_le
            exact hseg ⟨le_of_not_gt hnot, hmem.2⟩) := by
          dsimp only [Ω]
          rw [dite_eq_left hmem, dite_eq_right hnot]
        have h2 : subTime m (ω' (L - L)) (by
            apply hω'_le
            exact hseg ⟨le_of_not_gt hnot, hmem.2⟩) =
            subTime m (ω' 0) (hω'_le 0 h0mem) := by
          apply subTime_congr
          rw [show L - L = (0 : ℝ) by ring]
        rw [h1, h2]
      rw [hΩL, h.symm]
      have hDm : D' m (subTime m (ω' 0) (hω'_le 0 h0mem)) = 0 := by
        have h1 := hD m 0 (subTime m (ω' 0) (hω'_le 0 h0mem)) (ω' 0)
          (by simp)
          (by
            change (ω' 0 : ℝ) = (m : ℝ) - ((m : ℝ) - (ω' 0 : ℝ))
            ring)
        rw [h1, hω'_dist0 0 h0mem]
      exact hDm
    · intro u hu v hv
      have huL : u ∈ Icc (0 : ℝ) L := hu
      have hvL : v ∈ Icc (0 : ℝ) L := hv
      have hdist_ge : ∀ {a b : ℝ}, a ∈ Icc (0 : ℝ) L → b ∈ Icc (0 : ℝ) L →
          L - x ≤ a → L - x ≤ b → D' (Ω a) (Ω b) = |b - a| := by
        intro a b ha hb hla hlb
        have hma : L - a ∈ Icc (0 : ℝ) x := hseg ⟨hla, ha.2⟩
        have hmb : L - b ∈ Icc (0 : ℝ) x := hseg ⟨hlb, hb.2⟩
        have hΩa : Ω a = subTime m (ω' (L - a)) (hω'_le (L - a) hma) := by
          dsimp only [Ω]
          rw [dite_eq_left ha, dite_eq_right (not_lt.mpr hla)]
        have hΩb : Ω b = subTime m (ω' (L - b)) (hω'_le (L - b) hmb) := by
          dsimp only [Ω]
          rw [dite_eq_left hb, dite_eq_right (not_lt.mpr hlb)]
        rw [hΩa, hΩb]
        have h1 := hD (subTime m (ω' (L - a)) (hω'_le (L - a) hma)) (ω' (L - a))
          (subTime m (ω' (L - b)) (hω'_le (L - b) hmb)) (ω' (L - b))
          (by
            change (ω' (L - a) : ℝ) = (m : ℝ) - ((m : ℝ) - (ω' (L - a) : ℝ))
            ring)
          (by
            change (ω' (L - b) : ℝ) = (m : ℝ) - ((m : ℝ) - (ω' (L - b) : ℝ))
            ring)
        rw [h1, hω'_dist (L - a) hma (L - b) hmb,
          show (L - a) - (L - b) = b - a by ring]
      have hdist_lt : ∀ {a b : ℝ}, a ∈ Icc (0 : ℝ) L → b ∈ Icc (0 : ℝ) L →
          a < L - x → b < L - x → D' (Ω a) (Ω b) = |b - a| := by
        intro a b ha hb hla hlb
        have hΩa : Ω a = ancestorTime z' s a := by
          dsimp only [Ω]
          rw [dite_eq_left ha, dite_eq_left hla]
        have hΩb : Ω b = ancestorTime z' s b := by
          dsimp only [Ω]
          rw [dite_eq_left hb, dite_eq_left hlb]
        rw [hΩa, hΩb]
        have ha' : a ∈ Icc (0 : ℝ) (z' s) := by rw [hzs]; exact ⟨ha.1, hla.le⟩
        have hb' : b ∈ Icc (0 : ℝ) (z' s) := by rw [hzs]; exact ⟨hb.1, hlb.le⟩
        exact (h.isRadialGeodesic_ancestorTime s).2.2 a ha' b hb'
      have hcross : ∀ {a b : ℝ}, a ∈ Icc (0 : ℝ) L → b ∈ Icc (0 : ℝ) L →
          a < L - x → L - x ≤ b → D' (Ω a) (Ω b) = b - a := by
        intro a b ha hb hla hlb
        have h1 : D' (Ω a) s = (L - x) - a := by
          have hΩa : Ω a = ancestorTime z' s a := by
            dsimp only [Ω]
            rw [dite_eq_left ha, dite_eq_left hla]
          rw [hΩa]
          have ha' : a ∈ Icc (0 : ℝ) (z' s) := by rw [hzs]; exact ⟨ha.1, hla.le⟩
          have hLx' : L - x ∈ Icc (0 : ℝ) (z' s) := by
            rw [hzs]
            exact ⟨by linarith, le_rfl⟩
          calc
            D' (ancestorTime z' s a) s =
                D' (ancestorTime z' s a) (ancestorTime z' s (L - x)) := by
              rw [ancestorTime_eq_self (le_of_eq hzs)]
            _ = |(L - x) - a| :=
              (h.isRadialGeodesic_ancestorTime s).2.2 a ha' (L - x) hLx'
            _ = (L - x) - a := abs_of_nonneg (sub_nonneg.mpr hla.le)
        have h2 : D' s (Ω b) = b - (L - x) := by
          have hLxmem : L - x ∈ Icc (0 : ℝ) L := hmemLx
          have hval := hdist_ge hLxmem hb le_rfl hlb
          rw [hΩLx] at hval
          rwa [abs_of_nonneg (sub_nonneg.mpr hlb)] at hval
        have htri := h.triangle (Ω a) s (Ω b)
        rw [h1, h2] at htri
        have hupper : D' (Ω a) (Ω b) ≤ b - a := by linarith
        have hlower : b - a ≤ D' (Ω a) (Ω b) := by
          have habs := h.abs_sub_le (Ω a) (Ω b)
          rw [hlabel a ha, hlabel b hb, abs_sub_comm,
            abs_of_nonneg (sub_nonneg.mpr (by linarith : a ≤ b))] at habs
          exact habs
        exact le_antisymm hupper hlower
      by_cases hux : u < L - x
      · by_cases hvx : v < L - x
        · exact hdist_lt huL hvL hux hvx
        · have hlv : L - x ≤ v := le_of_not_gt hvx
          have hval := hcross huL hvL hux hlv
          rw [hval, abs_of_nonneg (sub_nonneg.mpr (by linarith : u ≤ v))]
      · have hlu : L - x ≤ u := le_of_not_gt hux
        by_cases hvx : v < L - x
        · have hval := hcross hvL huL hvx hlu
          rw [h.symm (Ω u) (Ω v), hval, abs_sub_comm,
            abs_of_nonneg (sub_nonneg.mpr (by linarith : v ≤ u))]
        · have hvu := hdist_ge huL hvL hlu (le_of_not_gt hvx)
          rw [hvu]
  have hstay : ∀ r ∈ Icc (0 : ℝ) L, Ω r ≤ m := by
    intro r hr
    by_cases hlt : r < L - x
    · have hΩr : Ω r = ancestorTime z' s r := by
        dsimp only [Ω]
        rw [dite_eq_left hr, dite_eq_left hlt]
      rw [hΩr]
      exact le_trans (ancestorTime_le z' s r) (subTime_le_m m y hym)
    · have hmem : L - r ∈ Icc (0 : ℝ) x := hseg ⟨le_of_not_gt hlt, hr.2⟩
      have hΩr : Ω r = subTime m (ω' (L - r)) (hω'_le (L - r) hmem) := by
        dsimp only [Ω]
        rw [dite_eq_left hr, dite_eq_right hlt]
      rw [hΩr]
      exact subTime_le_m m _ _
  have hΩLx' : Ω (L - x) = subTime m y hym := by
    rw [hΩLx]
  exact ⟨Ω, hrad, hstay, hΩLx'⟩

/-- **No jump, then left simple.** Let the least label be attained at the time `m` only, and let
`e'`, `z'` and `D'` form a positive code whose values at the times `s ≤ m` are those of `e`, `z`
and `D` read from `m` backwards. If the extremal path from `0` to `m` does not jump over the times
of a subtree, then the time `m` of the positive code, which is the time `0` of the initial one, is
left simple. -/
theorem IsPositiveCode.isLeftSimple_of_forall_not_isRadialJump {e z e' z' : C(I, ℝ)}
    {D : C(I × I, ℝ)} {D' : I → I → ℝ} (h : IsPositiveCode e' z' D') {m : I}
    (hm : m ∈ Ioo (0 : I) 1) (hlt : ∀ s, s ≠ m → z m < z s)
    (hz0 : z 0 = 0) (he0 : e 0 = 0) (he : ∀ t ∈ Ioo (0 : I) 1, 0 < e t)
    (hz : ∀ s t : I, (t : ℝ) = m - s → z' s = z t - z m)
    (hcode : ∀ s t s' t' : I, (t : ℝ) = m - s → (t' : ℝ) = m - s' →
      codingDist e' s s' = codingDist e t t')
    (hD : ∀ s t s' t' : I, (t : ℝ) = m - s → (t' : ℝ) = m - s' →
      D' s s' = D (t, t'))
    (hjump : ∀ (a₁ a₂ : I) (ω : ℝ → I), ¬ IsRadialJump e z D a₁ a₂ m ω) :
    IsLeftSimple z' D' m := by
  have hm0 : m ≠ 0 := ne_of_gt hm.1
  have hm1 : m ≠ 1 := ne_of_lt hm.2
  have hL_pos : 0 < z' m := h.label_pos m hm0 hm1
  have hzm : z m = -z' m := by
    have h0 := hz m 0 (by simp)
    rw [hz0] at h0
    linarith
  have hz'_zero : z' 0 = 0 := IsPositiveCode.z_zero h
  have hs : ∀ a < m, codingDist e' a m ≠ 0 := by
    intro a ha hcd
    let t : I := subTime m a ha.le
    have ht_val : (t : ℝ) = (m : ℝ) - (a : ℝ) := subTime_val m a ha.le
    have ht_mem : t ∈ Ioo (0 : I) 1 := by
      constructor
      · change (0 : ℝ) < (m : ℝ) - (a : ℝ)
        have ha0 : (0 : ℝ) ≤ (a : ℝ) := a.2.1
        have ham : (a : ℝ) < (m : ℝ) := ha
        linarith
      · change (m : ℝ) - (a : ℝ) < (1 : ℝ)
        have hm1R : (m : ℝ) < 1 := hm.2
        have ha0 : (0 : ℝ) ≤ (a : ℝ) := a.2.1
        linarith
    have hcd_eq : codingDist e' a m = codingDist e t 0 :=
      hcode a t m 0 ht_val (by simp)
    have hcd_e : codingDist e t 0 = 0 := by
      rw [← hcd_eq]
      exact hcd
    have hpos : 0 < codingDist e t 0 := codingDist_pos_of_pos he0 (he t ht_mem)
    linarith
  have hno : ∀ {a b : I}, a < b → b ≤ m → codingDist e' a b = 0 → D' b m = 0 → False :=
    fun hab hbm hcd hDb => no_codingDist_zero_of_D_zero h hL_pos hs hab hbm hcd hDb
  refine h.isLeftSimple_of_closure hs ?_
  intro b hbcl a hab hcd
  have hbm : b ≤ m := by
    have hsub : minimalTime z' D' m '' Icc (0 : ℝ) (z' m) ⊆ Iic m := by
      rintro _ ⟨r, hr, rfl⟩
      exact h.minimalTime_le hr
    exact isClosed_Iic.closure_subset_iff.mpr hsub hbcl
  have hseq : ∀ n : ℕ, ∃ r : ℝ, r ∈ Icc (0 : ℝ) (z' m) ∧
      dist (minimalTime z' D' m r) b < 1 / ((n : ℝ) + 1) := by
    intro n
    have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨y, ⟨r, hr, rfl⟩, hdist⟩ := Metric.mem_closure_iff.1 hbcl _ hε
    exact ⟨r, hr, by rwa [dist_comm] at hdist⟩
  choose ρ hρ_mem hρ_dist using hseq
  have hμ_tend : Tendsto (fun n => minimalTime z' D' m (ρ n)) atTop (𝓝 b) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun n => dist_nonneg)
      (fun n => (hρ_dist n).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have hρ_tend : Tendsto ρ atTop (𝓝 (z' b)) := by
    have hcomp : Tendsto (fun n => z' (minimalTime z' D' m (ρ n))) atTop (𝓝 (z' b)) :=
      (z'.continuous.tendsto b).comp hμ_tend
    have hfun : ρ = fun n => z' (minimalTime z' D' m (ρ n)) := by
      funext n
      exact ((h.isRadialGeodesic_minimalTime m).label_eq h (hρ_mem n)).symm
    rw [hfun]
    exact hcomp
  have hr_mem : z' b ∈ Icc (0 : ℝ) (z' m) :=
    isClosed_Icc.mem_of_tendsto hρ_tend (Eventually.of_forall hρ_mem)
  have hDbμ : D' b (minimalTime z' D' m (z' b)) = 0 := by
    have hlim1 : Tendsto (fun n => D' (minimalTime z' D' m (ρ n))
        (minimalTime z' D' m (z' b))) atTop
        (𝓝 (D' b (minimalTime z' D' m (z' b)))) := by
      have hpair : Tendsto (fun n => (minimalTime z' D' m (ρ n),
          minimalTime z' D' m (z' b))) atTop
          (𝓝 (b, minimalTime z' D' m (z' b))) := by
        simpa [nhds_prod_eq] using
          hμ_tend.prodMk (tendsto_const_nhds (x := minimalTime z' D' m (z' b)))
      exact (h.continuous.tendsto _).comp hpair
    have hlim2 : Tendsto (fun n => D' (minimalTime z' D' m (ρ n))
        (minimalTime z' D' m (z' b))) atTop (𝓝 0) := by
      have hval : ∀ n, D' (minimalTime z' D' m (ρ n)) (minimalTime z' D' m (z' b)) =
          |z' b - ρ n| := by
        intro n
        exact (h.isRadialGeodesic_minimalTime m).2.2 (ρ n) (hρ_mem n) (z' b) hr_mem
      have hlim_abs : Tendsto (fun n => |z' b - ρ n|) atTop (𝓝 0) := by
        have hsub : Tendsto (fun n => z' b - ρ n) atTop (𝓝 0) := by
          have := (tendsto_const_nhds (x := z' b)).sub hρ_tend
          simpa using this
        simpa using hsub.abs
      have hfun : (fun n => D' (minimalTime z' D' m (ρ n))
          (minimalTime z' D' m (z' b))) = fun n => |z' b - ρ n| := by
        funext n
        exact hval n
      rw [hfun]
      exact hlim_abs
    exact tendsto_nhds_unique hlim1 hlim2
  have hDab : D' a b = 0 := (h.eq_zero_iff a b).2 (Or.inl hcd)
  have hz_ab : z' a = z' b := z_eq_of_D_eq_zero h hDab
  have hDaμ : D' a (minimalTime z' D' m (z' b)) = 0 := by
    rw [D_eq_of_D_zero_left h hDab, hDbμ]
  have hr_pos : 0 < z' b := by
    by_contra hnot
    have hz0 : z' b = 0 := le_antisymm (le_of_not_gt hnot) (IsPositiveCode.z_nonneg h b)
    have hb0 : b = 0 := by
      by_cases hb : b = 0
      · exact hb
      · by_cases hb1 : b = 1
        · exfalso
          have h1m : (1 : I) ≤ m := by rwa [hb1] at hbm
          have h1mR : (1 : ℝ) ≤ (m : ℝ) := h1m
          have hm1R : (m : ℝ) < 1 := hm.2
          linarith
        · exfalso
          have hpos := h.label_pos b hb hb1
          linarith
    rw [hb0] at hab
    exact not_lt_of_ge (bot_le : (0 : I) ≤ a) hab
  have hr_lt_L : z' b < z' m := by
    rcases lt_or_eq_of_le hr_mem.2 with hltL | heqL
    · exact hltL
    · exfalso
      have hμeq : minimalTime z' D' m (z' b) = minimalTime z' D' m (z' m) := by rw [heqL]
      have hμLend : D' (minimalTime z' D' m (z' m)) m = 0 :=
        (h.isRadialGeodesic_minimalTime m).2.1
      have hDbL : D' b m = 0 := by
        have htri := h.triangle b (minimalTime z' D' m (z' b)) m
        rw [hDbμ, zero_add, hμeq, hμLend] at htri
        exact le_antisymm htri (IsPositiveCode.D_nonneg h b m)
      exact hno hab hbm hcd hDbL
  have hμr_le_a : minimalTime z' D' m (z' b) ≤ a := by
    apply minimalTime_le_of_D_eq_zero h hr_mem hr_pos hr_lt_L
    · exact le_of_lt (lt_of_lt_of_le hab hbm)
    · exact hDaμ
  have hμr_lt_b : minimalTime z' D' m (z' b) < b := lt_of_le_of_lt hμr_le_a hab
  have hμ_ge : ∀ r' ∈ Ioc (z' b) (z' m), b ≤ minimalTime z' D' m r' := by
    intro r' hr'
    have hr'_mem : r' ∈ Icc (0 : ℝ) (z' m) :=
      ⟨le_trans hr_mem.1 hr'.1.le, hr'.2⟩
    have hev_lt : ∀ᶠ n in atTop, ρ n < r' := (tendsto_order.1 hρ_tend).2 r' hr'.1
    have hle_ev : ∀ᶠ n in atTop, minimalTime z' D' m (ρ n) ≤ minimalTime z' D' m r' := by
      filter_upwards [hev_lt] with n hn
      exact (h.strictMonoOn_minimalTime m (hρ_mem n) hr'_mem hn).le
    exact le_of_tendsto hμ_tend hle_ev
  have hskel_b : IsSkeletonTime e' b := by
    refine ⟨a, hab.ne, ?_⟩
    rw [codingDist_comm]
    exact hcd
  have hcd_bμ : codingDist e' b (minimalTime z' D' m (z' b)) = 0 :=
    h.codingDist_eq_zero hDbμ hr_pos hskel_b
  let a₁ : I := subTime m b hbm
  let a₂ : I := subTime m (minimalTime z' D' m (z' b)) (h.minimalTime_le hr_mem)
  have ha₁_a₂ : a₁ < a₂ := by
    dsimp only [a₁, a₂]
    rw [subTime_lt_subTime_iff hbm (h.minimalTime_le hr_mem)]
    exact hμr_lt_b
  have hμr_pos : 0 < minimalTime z' D' m (z' b) := by
    have hzμ : z' (minimalTime z' D' m (z' b)) = z' b :=
      (h.isRadialGeodesic_minimalTime m).label_eq h hr_mem
    have hμr_ne : minimalTime z' D' m (z' b) ≠ 0 := by
      intro h0
      rw [h0, hz'_zero] at hzμ
      linarith
    exact lt_of_le_of_ne (bot_le : (0 : I) ≤ minimalTime z' D' m (z' b)) (Ne.symm hμr_ne)
  have ha₂_m : a₂ < m := by
    dsimp only [a₂]
    rw [subTime_lt_self_iff]
    exact hμr_pos
  have ha₁_val : z a₁ = z' b - z' m := by
    have hval : z' b = z a₁ - z m := hz b a₁ (subTime_val m b hbm)
    rw [hzm] at hval
    linarith
  have ha₁_neg : z a₁ < 0 := by
    rw [ha₁_val]
    linarith
  have hneg_eq : -z a₁ = z' m - z' b := by linarith [ha₁_val]
  let ω : ℝ → I := fun x =>
    if hx : 0 ≤ x ∧ x < z' m - z' b then
      subTime m (minimalTime z' D' m (z' m - x)) (by
        have hmem : z' m - x ∈ Icc (0 : ℝ) (z' m) := by
          constructor
          · linarith [hx.2, hr_lt_L]
          · linarith [hx.1]
        exact h.minimalTime_le hmem)
    else a₁
  have hJump : IsRadialJump e z D a₁ a₂ m ω := by
    refine
      { lt := ha₁_a₂
        lt_least := ha₂_m
        label_lt := hlt
        codingDist_eq_zero := ?_
        label_neg := ha₁_neg
        path_end := ?_
        path_le := ?_
        label_path := ?_
        dist_zero_path := ?_
        dist_path := ?_
        le_path := ?_ }
    · have h1 := hcode b a₁ (minimalTime z' D' m (z' b)) a₂
        (subTime_val m b hbm)
        (subTime_val m (minimalTime z' D' m (z' b)) (h.minimalTime_le hr_mem))
      rw [← h1]
      exact hcd_bμ
    · rw [hneg_eq]
      dsimp only [ω]
      rw [dite_eq_right]
      rintro ⟨_, h⟩
      exact lt_irrefl _ h
    · intro x hx
      have hx_le : x ≤ z' m - z' b := by linarith [hneg_eq, hx.2]
      have hx0 : 0 ≤ x := hx.1
      by_cases hlt : x < z' m - z' b
      · have hmem : z' m - x ∈ Icc (0 : ℝ) (z' m) :=
          ⟨by linarith [hlt, hr_lt_L], by linarith [hx0]⟩
        have hωx : ω x = subTime m (minimalTime z' D' m (z' m - x))
            (h.minimalTime_le hmem) := by
          dsimp only [ω]
          rw [dite_eq_left ⟨hx0, hlt⟩]
        rw [hωx]
        dsimp only [a₁]
        rw [subTime_le_subTime_iff (h.minimalTime_le hmem) hbm]
        exact hμ_ge (z' m - x) ⟨by linarith [hlt], by linarith [hx0]⟩
      · have hωx : ω x = a₁ := by
          dsimp only [ω]
          rw [dite_eq_right]
          rintro ⟨_, h⟩
          exact hlt h
        rw [hωx]
    · intro x hx
      have hx_le : x ≤ z' m - z' b := by linarith [hneg_eq, hx.2]
      have hx0 : 0 ≤ x := hx.1
      by_cases hlt : x < z' m - z' b
      · have hmem : z' m - x ∈ Icc (0 : ℝ) (z' m) :=
          ⟨by linarith [hlt, hr_lt_L], by linarith [hx0]⟩
        have hωx : ω x = subTime m (minimalTime z' D' m (z' m - x))
            (h.minimalTime_le hmem) := by
          dsimp only [ω]
          rw [dite_eq_left ⟨hx0, hlt⟩]
        rw [hωx]
        have hz'μ : z' (minimalTime z' D' m (z' m - x)) = z' m - x :=
          (h.isRadialGeodesic_minimalTime m).label_eq h hmem
        have hzω : z (subTime m (minimalTime z' D' m (z' m - x)) (h.minimalTime_le hmem)) =
            z' (minimalTime z' D' m (z' m - x)) + z m := by
          have h1 : z' (minimalTime z' D' m (z' m - x)) =
              z (subTime m (minimalTime z' D' m (z' m - x)) (h.minimalTime_le hmem)) - z m :=
            hz _ _ (subTime_val m (minimalTime z' D' m (z' m - x)) (h.minimalTime_le hmem))
          linarith
        rw [hzω, hz'μ, hzm]
        ring
      · have hx_eq : x = z' m - z' b := le_antisymm hx_le (le_of_not_gt hlt)
        have hωx : ω x = a₁ := by
          dsimp only [ω]
          rw [dite_eq_right]
          rintro ⟨_, h⟩
          exact hlt h
        rw [hωx, hx_eq, ha₁_val]
        ring
    · intro x hx
      have hx_le : x ≤ z' m - z' b := by linarith [hneg_eq, hx.2]
      have hx0 : 0 ≤ x := hx.1
      by_cases hlt : x < z' m - z' b
      · have hmem : z' m - x ∈ Icc (0 : ℝ) (z' m) :=
          ⟨by linarith [hlt, hr_lt_L], by linarith [hx0]⟩
        have hωx : ω x = subTime m (minimalTime z' D' m (z' m - x))
            (h.minimalTime_le hmem) := by
          dsimp only [ω]
          rw [dite_eq_left ⟨hx0, hlt⟩]
        have h1 := hD m 0 (minimalTime z' D' m (z' m - x))
          (subTime m (minimalTime z' D' m (z' m - x)) (h.minimalTime_le hmem))
          (by simp)
          (subTime_val m (minimalTime z' D' m (z' m - x)) (h.minimalTime_le hmem))
        rw [hωx, ← h1]
        have h2 := minimalTime_dist_end h hmem
        have h3 : D' m (minimalTime z' D' m (z' m - x)) = x := by
          rw [h.symm m (minimalTime z' D' m (z' m - x)), h2]
          ring
        exact h3
      · have hx_eq : x = z' m - z' b := le_antisymm hx_le (le_of_not_gt hlt)
        have hωx : ω x = a₁ := by
          dsimp only [ω]
          rw [dite_eq_right]
          rintro ⟨_, h⟩
          exact hlt h
        rw [hωx, hx_eq]
        have h1 := hD m 0 b a₁ (by simp) (subTime_val m b hbm)
        rw [← h1]
        have hDmb : D' m b = D' m (minimalTime z' D' m (z' b)) :=
          D_eq_of_D_zero_right h hDbμ m
        rw [hDmb]
        have h2 := minimalTime_dist_end h hr_mem
        rw [h.symm m (minimalTime z' D' m (z' b)), h2]
    · intro x x' hx hx'
      have hx_le : x ≤ z' m - z' b := by linarith [hneg_eq, hx.2]
      have hx0 : 0 ≤ x := hx.1
      have hx'_le : x' ≤ z' m - z' b := by linarith [hneg_eq, hx'.2]
      have hx'0 : 0 ≤ x' := hx'.1
      by_cases hlt : x < z' m - z' b
      · by_cases hlt' : x' < z' m - z' b
        · have hmem : z' m - x ∈ Icc (0 : ℝ) (z' m) :=
            ⟨by linarith [hlt, hr_lt_L], by linarith [hx0]⟩
          have hmem' : z' m - x' ∈ Icc (0 : ℝ) (z' m) :=
            ⟨by linarith [hlt', hr_lt_L], by linarith [hx'0]⟩
          have hωx : ω x = subTime m (minimalTime z' D' m (z' m - x))
              (h.minimalTime_le hmem) := by
            dsimp only [ω]
            rw [dite_eq_left ⟨hx0, hlt⟩]
          have hωx' : ω x' = subTime m (minimalTime z' D' m (z' m - x'))
              (h.minimalTime_le hmem') := by
            dsimp only [ω]
            rw [dite_eq_left ⟨hx'0, hlt'⟩]
          rw [hωx, hωx']
          have h1 := hD (minimalTime z' D' m (z' m - x))
            (subTime m (minimalTime z' D' m (z' m - x)) (h.minimalTime_le hmem))
            (minimalTime z' D' m (z' m - x'))
            (subTime m (minimalTime z' D' m (z' m - x')) (h.minimalTime_le hmem'))
            (subTime_val m (minimalTime z' D' m (z' m - x)) (h.minimalTime_le hmem))
            (subTime_val m (minimalTime z' D' m (z' m - x')) (h.minimalTime_le hmem'))
          rw [← h1]
          have h2 := (h.isRadialGeodesic_minimalTime m).2.2 (z' m - x) hmem
            (z' m - x') hmem'
          rw [h2, show (z' m - x') - (z' m - x) = x - x' by ring]
        · have hx'_eq : x' = z' m - z' b := le_antisymm hx'_le (le_of_not_gt hlt')
          have hmem : z' m - x ∈ Icc (0 : ℝ) (z' m) :=
            ⟨by linarith [hlt, hr_lt_L], by linarith [hx0]⟩
          have hωx : ω x = subTime m (minimalTime z' D' m (z' m - x))
              (h.minimalTime_le hmem) := by
            dsimp only [ω]
            rw [dite_eq_left ⟨hx0, hlt⟩]
          have hωx' : ω x' = a₁ := by
            dsimp only [ω]
            rw [dite_eq_right]
            rintro ⟨_, h⟩
            exact hlt' h
          rw [hωx, hωx', hx'_eq]
          have h1 := hD (minimalTime z' D' m (z' m - x))
            (subTime m (minimalTime z' D' m (z' m - x)) (h.minimalTime_le hmem))
            b a₁
            (subTime_val m (minimalTime z' D' m (z' m - x)) (h.minimalTime_le hmem))
            (subTime_val m b hbm)
          rw [← h1]
          have hDb : D' (minimalTime z' D' m (z' m - x)) b =
              D' (minimalTime z' D' m (z' m - x)) (minimalTime z' D' m (z' b)) :=
            D_eq_of_D_zero_right h hDbμ (minimalTime z' D' m (z' m - x))
          rw [hDb]
          have h2 := (h.isRadialGeodesic_minimalTime m).2.2 (z' m - x) hmem
            (z' b) hr_mem
          rw [h2, show z' b - (z' m - x) = x - (z' m - z' b) by ring]
      · have hx_eq : x = z' m - z' b := le_antisymm hx_le (le_of_not_gt hlt)
        by_cases hlt' : x' < z' m - z' b
        · have hmem' : z' m - x' ∈ Icc (0 : ℝ) (z' m) :=
            ⟨by linarith [hlt', hr_lt_L], by linarith [hx'0]⟩
          have hωx : ω x = a₁ := by
            dsimp only [ω]
            rw [dite_eq_right]
            rintro ⟨_, h⟩
            exact hlt h
          have hωx' : ω x' = subTime m (minimalTime z' D' m (z' m - x'))
              (h.minimalTime_le hmem') := by
            dsimp only [ω]
            rw [dite_eq_left ⟨hx'0, hlt'⟩]
          rw [hωx, hωx', hx_eq]
          have h1 := hD b a₁
            (minimalTime z' D' m (z' m - x'))
            (subTime m (minimalTime z' D' m (z' m - x')) (h.minimalTime_le hmem'))
            (subTime_val m b hbm)
            (subTime_val m (minimalTime z' D' m (z' m - x')) (h.minimalTime_le hmem'))
          rw [← h1]
          have hDb' : D' b (minimalTime z' D' m (z' m - x')) =
              D' (minimalTime z' D' m (z' b)) (minimalTime z' D' m (z' m - x')) :=
            D_eq_of_D_zero_left h hDbμ (minimalTime z' D' m (z' m - x'))
          rw [hDb']
          have h2 := (h.isRadialGeodesic_minimalTime m).2.2 (z' b) hr_mem
            (z' m - x') hmem'
          rw [h2, show (z' m - x') - z' b = (z' m - z' b) - x' by ring]
        · have hx'_eq : x' = z' m - z' b := le_antisymm hx'_le (le_of_not_gt hlt')
          have hωx : ω x = a₁ := by
            dsimp only [ω]
            rw [dite_eq_right]
            rintro ⟨_, h⟩
            exact hlt h
          have hωx' : ω x' = a₁ := by
            dsimp only [ω]
            rw [dite_eq_right]
            rintro ⟨_, h⟩
            exact hlt' h
          rw [hωx, hωx', hx_eq, hx'_eq]
          have h1 := hD b a₁ b a₁ (subTime_val m b hbm) (subTime_val m b hbm)
          rw [← h1, h.self b, sub_self, abs_zero]
    · intro y hy hza_y hzy
      rcases hy with ⟨_, m', ω', hmin', hω'y, hprops⟩
      have hm'_eq : m' = m := by
        by_contra hne
        have hlt' := hlt m' hne
        have hle' := hmin' m
        exact not_lt_of_ge hle' hlt'
      subst m'
      let x : ℝ := -z y
      have hx_pos : 0 < x := by dsimp [x]; linarith
      have hx_lt : x < z' m - z' b := by
        dsimp [x]
        linarith [hza_y, ha₁_val]
      have hx_lt_L : x < z' m := by linarith [hx_lt, hr_pos]
      have hy_le_m : y ≤ m := by
        have hmemx : x ∈ Icc (0 : ℝ) x := ⟨hx_pos.le, le_rfl⟩
        have hle := (hprops x hmemx).1
        have hω'x : ω' x = y := hω'y
        rw [hω'x] at hle
        exact hle
      have hω'x : ω' x = y := hω'y
      have hω'_le : ∀ r ∈ Icc (0 : ℝ) x, ω' r ≤ m := fun r hr => (hprops r hr).1
      have hω'_label : ∀ r ∈ Icc (0 : ℝ) x, z (ω' r) = -r := fun r hr => (hprops r hr).2.1
      have hω'_dist0 : ∀ r ∈ Icc (0 : ℝ) x, D (0, ω' r) = r :=
        fun r hr => (hprops r hr).2.2.1
      have hω'_dist : ∀ r ∈ Icc (0 : ℝ) x, ∀ r' ∈ Icc (0 : ℝ) x,
          D (ω' r, ω' r') = |r - r'| := fun r hr r' hr' => (hprops r hr).2.2.2 r' hr'
      obtain ⟨Ω, hΩrad, hΩstay, hΩmid⟩ :=
        exists_radialGeodesic_le h hy_le_m hz hD hzm hx_pos hx_lt_L hω'x
          hω'_le hω'_label hω'_dist0 hω'_dist
      have hmin_le : minimalTime z' D' m (z' m - x) ≤ subTime m y hy_le_m := by
        have hle := IsRadialGeodesic.minimalTime_le (z := z') (D := D') (s := m)
          hΩrad hΩstay (z' m - x)
        rwa [hΩmid] at hle
      have hωx : ω x = subTime m (minimalTime z' D' m (z' m - x))
          (by
            have hmem : z' m - x ∈ Icc (0 : ℝ) (z' m) :=
              ⟨by linarith [hx_lt, hr_lt_L], by linarith [hx_pos]⟩
            exact h.minimalTime_le hmem) := by
        dsimp only [ω]
        rw [dite_eq_left ⟨hx_pos.le, hx_lt⟩]
      rw [hωx]
      change (y : ℝ) ≤ (m : ℝ) - (minimalTime z' D' m (z' m - x) : ℝ)
      have hmin_le' : (minimalTime z' D' m (z' m - x) : ℝ) ≤ (subTime m y hy_le_m : ℝ) :=
        hmin_le
      rw [subTime_val] at hmin_le'
      linarith
  exact hjump a₁ a₂ ω hJump

end BrownianMap

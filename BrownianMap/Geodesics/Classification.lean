/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Geodesics.Minimal

/-!
# Classification of radial geodesics in a positive code

We define right simplicity and prove its reflection symmetry. If the times of a dense set are left
simple, then every time that is the first to code its point of the tree is left simple. If they
are also right simple, no radial geodesic meets the ancestral line of its end except at its ends,
every radial geodesic is simple, and it is the simple geodesic to its end when the end is not on
the skeleton.
-/

@[expose] public section

open Set Filter Topology
open scoped unitInterval
open BGW.ContinuumTrees.Coding

namespace BrownianMap

/-- The time `s` is **right simple** if every radial geodesic to `s` that stays after `s` is at
`D`-distance zero from the simple geodesic to `s`, at every label in `[0, z s]`. -/
def IsRightSimple (z : C(I, ℝ)) (D : I → I → ℝ) (s : I) : Prop :=
  ∀ ω, IsRadialGeodesic z D s ω → (∀ r ∈ Icc 0 (z s), s ≤ ω r) →
    ∀ t ∈ Icc 0 (z s), D (ω t) (ancestorTime z s t) = 0

private lemma D_nonneg {e z : C(I, ℝ)} {D : I → I → ℝ} (h : IsPositiveCode e z D)
    (s t : I) : 0 ≤ D s t := by
  have h1 := h.triangle s t s
  rw [h.self s, h.symm t s] at h1
  linarith

private lemma abs_sub_le {e z : C(I, ℝ)} {D : I → I → ℝ} (h : IsPositiveCode e z D)
    (s t : I) : |z s - z t| ≤ D s t := by
  have h1 := h.triangle 0 t s
  have h2 := h.triangle 0 s t
  rw [h.symm t s] at h1
  rw [h.zero_left s, h.zero_left t] at h1 h2
  rw [abs_le]
  constructor <;> linarith

private lemma label_nonneg {e z : C(I, ℝ)} {D : I → I → ℝ} (h : IsPositiveCode e z D)
    (t : I) : 0 ≤ z t := by
  rw [← h.zero_left t]
  exact D_nonneg h 0 t

private lemma contour_nonneg {e z : C(I, ℝ)} {D : I → I → ℝ} (h : IsPositiveCode e z D)
    (t : I) : 0 ≤ e t := by
  by_cases ht0 : t = 0
  · subst ht0; rw [h.contour_zero]
  · by_cases ht1 : t = 1
    · subst ht1; rw [h.contour_one]
    · exact (h.contour_pos t ht0 ht1).le

private lemma zero_eq_zero {e z : C(I, ℝ)} {D : I → I → ℝ} (h : IsPositiveCode e z D) :
    z 0 = 0 := by
  rw [← h.zero_left 0, h.self 0]

private lemma codingDist_zero_one {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) : codingDist e 0 1 = 0 := by
  have hm0 : 0 ≤ intervalMin e 0 1 :=
    le_intervalMin e 0 1 (fun t _ => contour_nonneg h t)
  have hm1 : intervalMin e 0 1 ≤ 0 := by
    have hle := intervalMin_le_left e 0 1
    rwa [h.contour_zero] at hle
  have hm : intervalMin e 0 1 = 0 := le_antisymm hm1 hm0
  dsimp only [codingDist]
  rw [h.contour_zero, h.contour_one, hm]
  ring

private lemma one_eq_zero {e z : C(I, ℝ)} {D : I → I → ℝ} (h : IsPositiveCode e z D) :
    z 1 = 0 := by
  have hD : D 0 1 = 0 := (h.eq_zero_iff 0 1).2 (Or.inl (codingDist_zero_one h))
  rw [← h.zero_left 1, hD]

private lemma codingDist_eq_zero_iff {e : C(I, ℝ)} {s t : I} :
    codingDist e s t = 0 ↔ e s = intervalMin e s t ∧ e t = intervalMin e s t := by
  have h1 := intervalMin_le_left e s t
  have h2 := intervalMin_le_right e s t
  dsimp only [codingDist]
  constructor
  · intro h
    constructor <;> linarith
  · rintro ⟨h1', h2'⟩
    linarith

private lemma codingDist_eq_zero_trans {e : C(I, ℝ)} {s t u : I}
    (hst : codingDist e s t = 0) (htu : codingDist e t u = 0) :
    codingDist e s u = 0 := by
  have h := codingDist_triangle e s t u
  have h1 := codingDist_nonneg e s u
  rw [hst, htu, add_zero] at h
  linarith

private lemma D_eq_zero_of_codingDist {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) {s t : I} (hcd : codingDist e s t = 0) : D s t = 0 :=
  (h.eq_zero_iff s t).2 (Or.inl hcd)

private lemma label_eq_of_Dzero {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) {s t : I} (hst : D s t = 0) : z s = z t := by
  have habs := abs_sub_le h s t
  rw [hst] at habs
  have h0 : |z s - z t| = 0 := le_antisymm habs (abs_nonneg _)
  have hsub : z s - z t = 0 := abs_eq_zero.mp h0
  linarith

private lemma label_eq_of_codingDist {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) {s t : I} (hcd : codingDist e s t = 0) : z s = z t :=
  label_eq_of_Dzero h (D_eq_zero_of_codingDist h hcd)

private lemma D_eq_of_left_zero {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) {a a' b : I} (ha : D a a' = 0) : D a b = D a' b := by
  have h1 : D a b ≤ D a' b := by
    have htri := h.triangle a a' b
    rwa [ha, zero_add] at htri
  have h2 : D a' b ≤ D a b := by
    have htri := h.triangle a' a b
    rw [h.symm a' a, ha, zero_add] at htri
    exact htri
  exact le_antisymm h1 h2

private lemma D_eq_of_right_zero {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) {a b b' : I} (hb : D b b' = 0) : D a b = D a b' := by
  rw [h.symm a b, h.symm a b']
  exact D_eq_of_left_zero h hb

private lemma D_eq_of_zero {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) {a a' b b' : I} (ha : D a a' = 0) (hb : D b b' = 0) :
    D a b = D a' b' := by
  rw [D_eq_of_left_zero h ha, D_eq_of_right_zero h hb]

private lemma D_eq_of_triangle_zero {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) {a b c : I} (hab : D a b = 0) (hbc : D b c = 0) :
    D a c = 0 := by
  have htri := h.triangle a b c
  rw [hab, hbc, zero_add] at htri
  exact le_antisymm htri (D_nonneg h a c)

private lemma D_symm_zero {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) {a b : I} (hab : D a b = 0) : D b a = 0 := by
  rwa [h.symm]

private lemma D_zero_one {e z : C(I, ℝ)} {D : I → I → ℝ} (h : IsPositiveCode e z D) :
    D 0 1 = 0 := by
  rw [h.zero_left 1, one_eq_zero h]

private lemma reflect_zero {e z : C(I, ℝ)} {D : I → I → ℝ} (h : IsPositiveCode e z D) :
    reflectPath z 0 = 0 := by
  simp [reflectPath, one_eq_zero h]

private lemma reflect_contour_zero {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) : reflectPath e 0 = 0 := by
  simp [reflectPath, h.contour_one]

private lemma reflect_ancestorTime_ge {g : C(I, ℝ)} (s : I) {t : ℝ} :
    s ≤ unitInterval.symm (ancestorTime (reflectPath g) (unitInterval.symm s) t) := by
  have hle := ancestorTime_le (reflectPath g) (unitInterval.symm s) t
  have := (unitInterval.symm_le_symm
    (i := unitInterval.symm s)
    (j := ancestorTime (reflectPath g) (unitInterval.symm s) t)).2 hle
  simpa using this

private lemma D_reflect_ancestorTime_eq {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) {s : I} {t : ℝ} (ht : t ∈ Icc 0 (z s)) :
    D (ancestorTime z s t)
      (unitInterval.symm (ancestorTime (reflectPath z) (unitInterval.symm s) t)) = 0 := by
  set a := ancestorTime z s t
  set u := ancestorTime (reflectPath z) (unitInterval.symm s) t
  set b := unitInterval.symm u
  have hz0 : z 0 = 0 := zero_eq_zero h
  have hz'0 : reflectPath z 0 = 0 := reflect_zero h
  have has : a ≤ s := ancestorTime_le z s t
  have hb_ge : s ≤ b := reflect_ancestorTime_ge s
  have hza : z a = t := apply_ancestorTime hz0 ht.1 ht.2
  have hzt' : t ≤ reflectPath z (unitInterval.symm s) := by
    simpa [reflectPath] using ht.2
  have hzu : reflectPath z u = t := apply_ancestorTime hz'0 ht.1 hzt'
  have hzb : z b = t := by simpa [b, u, reflectPath] using hzu
  have hab : a ≤ b := le_trans has hb_ge
  have hmin : intervalMin z a b = t := by
    apply le_antisymm
    · rw [← hza]
      exact intervalMin_le_left z a b
    · apply le_intervalMin
      intro x hx
      rw [Set.uIcc_of_le hab] at hx
      rcases le_total x s with hxs | hsx
      · rcases eq_or_lt_of_le hx.1 with hxa | hxa
        · rw [← hxa, hza]
        · have hlt := lt_apply_of_ancestorTime_lt (g := z) (t := s) (r := t) (v := x)
            (by simpa [a] using hxa) hxs
          exact hlt.le
      · set v := unitInterval.symm x
        have hvu : u ≤ v := by
          have h : unitInterval.symm b ≤ unitInterval.symm x :=
            unitInterval.symm_le_symm.2 hx.2
          simpa [b, v] using h
        have hvs : v ≤ unitInterval.symm s := by
          have h : unitInterval.symm x ≤ unitInterval.symm s :=
            unitInterval.symm_le_symm.2 hsx
          simpa [v] using h
        have hzx : z x = reflectPath z v := by simp [reflectPath, v]
        rw [hzx]
        rcases eq_or_lt_of_le hvu with hvu_eq | hvu_lt
        · have hveq : v = u := hvu_eq.symm
          rw [hveq, hzu]
        · have hlt := lt_apply_of_ancestorTime_lt (g := reflectPath z)
            (t := unitInterval.symm s) (r := t) (v := v)
            (by simpa [u] using hvu_lt) hvs
          exact hlt.le
  rw [h.eq_zero_iff]
  right
  exact ⟨hza.trans hzb.symm, hza.trans hmin.symm⟩

/-- Right simplicity is left simplicity for the reflected code. -/
theorem IsPositiveCode.isRightSimple_iff {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) (s : I) :
    IsRightSimple z D s ↔
      IsLeftSimple (reflectPath z)
        (fun s t => D (unitInterval.symm s) (unitInterval.symm t)) (unitInterval.symm s) := by
  let D' : I → I → ℝ := fun s t => D (unitInterval.symm s) (unitInterval.symm t)
  let s' := unitInterval.symm s
  have hzs : reflectPath z s' = z s := by simp [s', reflectPath]
  have hσs' : unitInterval.symm s' = s := unitInterval.symm_symm s
  have hD01 : D 0 1 = 0 := by
    rw [h.zero_left 1, one_eq_zero h]
  constructor
  · intro hR ω' hω' hω'le t ht
    let ω : ℝ → I := fun r => unitInterval.symm (ω' r)
    have hω : IsRadialGeodesic z D s ω := by
      refine ⟨?_, ?_, ?_⟩
      · have h1 : D 1 (ω 0) = 0 := by
          simpa [D', ω] using hω'.1
        have htri := h.triangle 0 1 (ω 0)
        rw [hD01, zero_add] at htri
        rw [h1] at htri
        exact le_antisymm htri (D_nonneg h 0 (ω 0))
      · have h1 : D (ω (z s)) s = 0 := by
          have h0 := hω'.2.1
          have hωz : ω (z s) = ω (reflectPath z s') := by rw [hzs]
          rw [hωz]
          simpa [D', ω, s', hσs', reflectPath] using h0
        exact h1
      · intro r hr u hu
        have hr' : r ∈ Icc 0 (reflectPath z s') := by rw [hzs]; exact hr
        have hu' : u ∈ Icc 0 (reflectPath z s') := by rw [hzs]; exact hu
        have hd := hω'.2.2 r hr' u hu'
        simpa [D', ω] using hd
    have hstay : ∀ r ∈ Icc 0 (z s), s ≤ ω r := by
      intro r hr
      have hr' : r ∈ Icc 0 (reflectPath z s') := by rw [hzs]; exact hr
      have hle := hω'le r hr'
      have h := (unitInterval.symm_le_symm
        (i := unitInterval.symm s) (j := ω' r)).2 (by simpa [s'] using hle)
      simpa [ω] using h
    have ht' : t ∈ Icc 0 (z s) := by simpa [reflectPath, s'] using ht
    have hres := hR ω hω hstay t ht'
    have hrefl : D (ancestorTime z s t)
        (unitInterval.symm (ancestorTime (reflectPath z) s' t)) = 0 :=
      D_reflect_ancestorTime_eq h (s := s) (t := t) ht'
    have htrans := D_eq_of_triangle_zero h hres hrefl
    simpa [D', s'] using htrans
  · intro hL ω hω hstay t ht
    let ω' : ℝ → I := fun r => unitInterval.symm (ω r)
    have hω' : IsRadialGeodesic (reflectPath z) D' s' ω' := by
      refine ⟨?_, ?_, ?_⟩
      · change D (unitInterval.symm 0) (unitInterval.symm (ω' 0)) = 0
        have h0 : unitInterval.symm (0 : I) = 1 := by simp
        have h1 : unitInterval.symm (ω' 0) = ω 0 := by
          simp [ω', unitInterval.symm_symm]
        rw [h0, h1]
        have htri := h.triangle 1 0 (ω 0)
        rw [h.symm 1 0, hD01, hω.1, zero_add] at htri
        exact le_antisymm htri (D_nonneg h 1 (ω 0))
      · have h1 : unitInterval.symm (ω' (reflectPath z s')) = ω (z s) := by
          have hz : reflectPath z s' = z s := hzs
          rw [hz]
          simp [ω', unitInterval.symm_symm]
        change D (unitInterval.symm (ω' (reflectPath z s'))) (unitInterval.symm s') = 0
        rw [h1, hσs']
        exact hω.2.1
      · intro r hr u hu
        have hr' : r ∈ Icc 0 (z s) := by have := hr; rwa [hzs] at this
        have hu' : u ∈ Icc 0 (z s) := by have := hu; rwa [hzs] at this
        simpa [D', ω'] using hω.2.2 r hr' u hu'
    have hstay' : ∀ r ∈ Icc 0 (reflectPath z s'), ω' r ≤ s' := by
      intro r hr
      have hr' : r ∈ Icc 0 (z s) := by have := hr; rwa [hzs] at this
      have hge := hstay r hr'
      exact (unitInterval.symm_le_symm (i := ω r) (j := s)).2 (by simpa [ω', s'] using hge)
    have ht' : t ∈ Icc 0 (reflectPath z s') := by rwa [hzs]
    have hres := hL ω' hω' hstay' t ht'
    have hres' : D (ω t) (unitInterval.symm (ancestorTime (reflectPath z) s' t)) = 0 := by
      have h1 : D (unitInterval.symm (ω' t)) (unitInterval.symm (ancestorTime (reflectPath z) s' t))
          = 0 := hres
      have hωt : unitInterval.symm (ω' t) = ω t := by
        simp [ω', unitInterval.symm_symm]
      rwa [hωt] at h1
    have hrefl := D_reflect_ancestorTime_eq h (s := s) (t := t) ht
    have hrefl' : D (unitInterval.symm (ancestorTime (reflectPath z) s' t))
        (ancestorTime z s t) = 0 := D_symm_zero h hrefl
    exact D_eq_of_triangle_zero h hres' hrefl'

private lemma ancestorTime_mono {g : C(I, ℝ)} (s : I) {r r' : ℝ} (hrr' : r ≤ r') :
    ancestorTime g s r ≤ ancestorTime g s r' := by
  let S : ℝ → Set I := fun x => {u : I | u ≤ s ∧ g u ≤ x}
  change sSup (S r) ≤ sSup (S r')
  by_cases hne : (S r).Nonempty
  · apply csSup_le hne
    intro u hu
    apply le_csSup
    · exact ⟨s, by rintro v ⟨hvs, _⟩; exact hvs⟩
    · exact ⟨hu.1, le_trans hu.2 hrr'⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, csSup_empty]
    exact bot_le

private lemma exists_ancestorTime_gt {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) {s a : I} (has : a < s)
    (hs : ∀ a < s, codingDist e a s ≠ 0) (hes : 0 < e s) :
    ∃ r ∈ Ico (0 : ℝ) (e s), a < ancestorTime e s r := by
  by_contra hnot
  let f : ℝ → I := fun r => ancestorTime e s r
  have hnot' : ∀ r ∈ Ico (0 : ℝ) (e s), f r ≤ a := by
    intro r hr
    exact le_of_not_gt (fun hgt => hnot ⟨r, hr, hgt⟩)
  let R : Set I := f '' Ico (0 : ℝ) (e s)
  have hRne : R.Nonempty := ⟨f 0, 0, ⟨le_rfl, hes⟩, rfl⟩
  have hRbdd : BddAbove R := ⟨a, by rintro _ ⟨r, hr, rfl⟩; exact hnot' r hr⟩
  let x : I := sSup R
  have hx_le_a : x ≤ a := csSup_le hRne (by rintro _ ⟨r, hr, rfl⟩; exact hnot' r hr)
  have hmono : MonotoneOn f (Icc (0 : ℝ) (e s)) := by
    intro r hr r' hr' hrr'
    exact ancestorTime_mono s hrr'
  have hmemIoo : ∀ r0 : ℝ, r0 < e s → Ioo r0 (e s) ∈ 𝓝[<] (e s) := by
    intro r0 hr0
    have hself : Iio (e s) ∈ 𝓝[Iio (e s)] (e s) := self_mem_nhdsWithin
    have hIoi0 : Ioi r0 ∈ 𝓝 (e s) := Ioi_mem_nhds hr0
    have hIoi : Ioi r0 ∈ 𝓝[Iio (e s)] (e s) :=
      mem_nhdsWithin_of_mem_nhds hIoi0
    have hinter := inter_mem hself hIoi
    have heq : Iio (e s) ∩ Ioi r0 = Ioo r0 (e s) := by
      ext y
      simp [and_comm]
    rwa [heq] at hinter
  have hmemIco : Ico (0 : ℝ) (e s) ∈ 𝓝[<] (e s) := by
    have hself : Iio (e s) ∈ 𝓝[Iio (e s)] (e s) := self_mem_nhdsWithin
    have hIci0 : Ici (0 : ℝ) ∈ 𝓝 (e s) := Ici_mem_nhds hes
    have hIci : Ici (0 : ℝ) ∈ 𝓝[Iio (e s)] (e s) :=
      mem_nhdsWithin_of_mem_nhds hIci0
    have hinter := inter_mem hself hIci
    have heq : Iio (e s) ∩ Ici (0 : ℝ) = Ico (0 : ℝ) (e s) := by
      ext y
      simp [and_comm]
    rwa [heq] at hinter
  have hx_tend : Tendsto f (𝓝[<] (e s)) (𝓝 x) := by
    rw [tendsto_order]
    constructor
    · intro y hyx
      obtain ⟨z, hzR, hyz⟩ := exists_lt_of_lt_csSup hRne hyx
      rcases hzR with ⟨r0, hr0, rfl⟩
      filter_upwards [hmemIoo r0 hr0.2] with r hr
      have hr_mem : r ∈ Icc (0 : ℝ) (e s) := ⟨le_trans hr0.1 hr.1.le, hr.2.le⟩
      have hr0_mem : r0 ∈ Icc (0 : ℝ) (e s) := ⟨hr0.1, hr0.2.le⟩
      exact hyz.trans_le (hmono hr0_mem hr_mem hr.1.le)
    · intro y hyx
      filter_upwards [hmemIco] with r hr
      have hrR : f r ∈ R := ⟨r, hr, rfl⟩
      exact lt_of_le_of_lt (le_csSup hRbdd hrR) hyx
  have hx_s : x ≤ s := by
    exact csSup_le hRne (by
      rintro _ ⟨r, _, rfl⟩
      exact ancestorTime_le e s r)
  have hex : e x = e s := by
    have hcont : Tendsto (fun r => e (f r)) (𝓝[<] (e s)) (𝓝 (e x)) :=
      (e.continuous.tendsto x).comp hx_tend
    have hfeq : (fun r => e (f r)) =ᶠ[𝓝[<] (e s)] (fun r : ℝ => r) := by
      filter_upwards [hmemIco] with r hr
      exact apply_ancestorTime h.contour_zero hr.1 hr.2.le
    have hid : Tendsto (fun r : ℝ => r) (𝓝[<] (e s)) (𝓝 (e s)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hlim2 : Tendsto (fun r => e (f r)) (𝓝[<] (e s)) (𝓝 (e s)) :=
      hid.congr' hfeq.symm
    exact tendsto_nhds_unique hcont hlim2
  have hmin : intervalMin e x s = e s := by
    apply le_antisymm
    · rw [← hex]
      exact intervalMin_le_left e x s
    · apply le_intervalMin
      intro u hu
      rw [Set.uIcc_of_le hx_s] at hu
      by_contra hu_not
      have hu_lt' : e u < e s := lt_of_not_ge hu_not
      have hmax_lt : max 0 (e u) < e s := max_lt hes hu_lt'
      obtain ⟨r, hr1, hr2⟩ := exists_between hmax_lt
      have hr_mem : r ∈ Ico (0 : ℝ) (e s) :=
        ⟨le_of_lt (lt_of_le_of_lt (le_max_left _ _) hr1), hr2⟩
      have hr_nonneg : 0 ≤ r := hr_mem.1
      have hru : e u ≤ r := le_of_lt (lt_of_le_of_lt (le_max_right _ _) hr1)
      have hu_le_fr : u ≤ f r := by
        unfold f ancestorTime
        apply le_csSup
        · exact ⟨s, by rintro v ⟨hvs, _⟩; exact hvs⟩
        · exact ⟨hu.2, hru⟩
      have hfr_le_x : f r ≤ x := le_csSup hRbdd ⟨r, hr_mem, rfl⟩
      have hux : u = x := le_antisymm (le_trans hu_le_fr hfr_le_x) hu.1
      rw [hux, hex] at hu_lt'
      exact lt_irrefl _ hu_lt'
  have hcd : codingDist e x s = 0 := by
    rw [codingDist_eq_zero_iff]
    exact ⟨hex.trans hmin.symm, hmin.symm⟩
  exact hs x (lt_of_le_of_lt hx_le_a has) hcd

private lemma exists_label_gt_on_left {z : C(I, ℝ)} {s : I} {T ε : ℝ}
    (hzs : z s = T) (hs0 : 0 < (s : ℝ)) (hε : 0 < ε) :
    ∃ a0 : I, a0 < s ∧ ∀ x ∈ Icc a0 s, T - ε < z x := by
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp
    (z.continuous.continuousAt (x := s)) ε hε
  let δ' : ℝ := min δ ((s : ℝ) / 2)
  have hδ' : 0 < δ' := lt_min hδ (half_pos hs0)
  have hδ'_le : δ' ≤ δ := min_le_left _ _
  let a0val : ℝ := (s : ℝ) - δ' / 2
  have ha0_ge : 0 ≤ a0val := by
    have hle : δ' / 2 ≤ (s : ℝ) / 2 := by
      have := min_le_right δ ((s : ℝ) / 2)
      linarith
    dsimp [a0val]
    linarith
  have ha0_le : a0val ≤ 1 := le_trans (by
    dsimp [a0val]
    linarith) s.2.2
  let a0 : I := ⟨a0val, ha0_ge, ha0_le⟩
  have ha0_lt : a0 < s := by
    change a0val < (s : ℝ)
    dsimp [a0val]
    linarith
  refine ⟨a0, ha0_lt, ?_⟩
  intro x hx
  have hdist : dist x s < δ := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm]
    have hxle : x ≤ s := hx.2
    have hx_ge : a0 ≤ x := hx.1
    have hx_ge_real : a0val ≤ (x : ℝ) := hx_ge
    have hsx_nonneg : 0 ≤ (s : ℝ) - x := sub_nonneg.mpr hxle
    rw [abs_of_nonneg hsx_nonneg]
    have : (s : ℝ) - x ≤ (s : ℝ) - a0val := by linarith
    have hlt : (s : ℝ) - a0val = δ' / 2 := by dsimp [a0val]; ring
    linarith
  have hball' := hball (x := x) hdist
  rw [Real.dist_eq, hzs] at hball'
  have := (abs_lt.mp hball').1
  linarith

private noncomputable def nextTime (g : C(I, ℝ)) (q : I) (r : ℝ) : I :=
  unitInterval.symm (ancestorTime (reflectPath g) (unitInterval.symm q) r)

private lemma le_nextTime (g : C(I, ℝ)) (q : I) (r : ℝ) : q ≤ nextTime g q r := by
  have hle := ancestorTime_le (reflectPath g) (unitInterval.symm q) r
  have h := (unitInterval.symm_le_symm
    (i := unitInterval.symm q)
    (j := ancestorTime (reflectPath g) (unitInterval.symm q) r)).2 hle
  simpa [nextTime] using h

private lemma apply_nextTime {g : C(I, ℝ)} (h0 : reflectPath g 0 = 0) {q : I} {r : ℝ}
    (hr0 : 0 ≤ r) (hrq : r ≤ g q) : g (nextTime g q r) = r := by
  have hrq' : r ≤ reflectPath g (unitInterval.symm q) := by simpa [reflectPath] using hrq
  have h := apply_ancestorTime h0 hr0 hrq'
  simpa [reflectPath, nextTime] using h

private lemma lt_apply_of_lt_nextTime {g : C(I, ℝ)} {q t : I} {r : ℝ}
    (hqt : q < t) (ht : t < nextTime g q r) : r < g t := by
  set a := ancestorTime (reflectPath g) (unitInterval.symm q) r
  have hat : a < unitInterval.symm t := by
    have h1 : t < unitInterval.symm a := by simpa [a, nextTime] using ht
    exact (unitInterval.symm_lt_symm (i := unitInterval.symm t) (j := a)).1 (by simpa using h1)
  have hts : unitInterval.symm t ≤ unitInterval.symm q :=
    (unitInterval.symm_le_symm (i := t) (j := q)).2 hqt.le
  have h := lt_apply_of_ancestorTime_lt (g := reflectPath g)
    (t := unitInterval.symm q) (r := r) (v := unitInterval.symm t) hat hts
  simpa [reflectPath] using h

private lemma le_apply_of_isAncestorTime {g : C(I, ℝ)} {a b u : I}
    (h : IsAncestorTime g a b) (hu : u ∈ Set.uIcc a b) : g a ≤ g u := by
  rw [h.2]
  exact intervalMin_le g a b hu

private lemma codingDist_ancestorTime_nextTime {g : C(I, ℝ)} (h0 : g 0 = 0)
    (h0' : reflectPath g 0 = 0) {q : I} {r : ℝ} (hr0 : 0 ≤ r) (hrq : r ≤ g q) :
    codingDist g (ancestorTime g q r) (nextTime g q r) = 0 := by
  set c := ancestorTime g q r
  set c' := nextTime g q r
  have hc_le : c ≤ q := ancestorTime_le g q r
  have hc'_ge : q ≤ c' := le_nextTime g q r
  have hc_eq : g c = r := apply_ancestorTime h0 hr0 hrq
  have hc'_eq : g c' = r := apply_nextTime h0' hr0 hrq
  have hcc' : c ≤ c' := le_trans hc_le hc'_ge
  have hmin : intervalMin g c c' = r := by
    apply le_antisymm
    · exact le_trans (intervalMin_le_left g c c') (le_of_eq hc_eq)
    · apply le_intervalMin
      intro x hx
      rw [Set.uIcc_of_le hcc'] at hx
      rcases le_total x q with hxq | hqx
      · have hans := isAncestorTime_ancestorTime h0 q hr0
        have hmem : x ∈ Set.uIcc c q := by
          rw [Set.uIcc_of_le hc_le]
          exact ⟨hx.1, hxq⟩
        have hle := le_apply_of_isAncestorTime hans hmem
        rwa [hc_eq] at hle
      · rcases lt_or_eq_of_le hqx with hqx' | hEq
        · by_cases hxc' : x = c'
          · rw [hxc', hc'_eq]
          · have hxc'' : x < c' := lt_of_le_of_ne hx.2 hxc'
            exact (lt_apply_of_lt_nextTime (g := g) hqx' hxc'').le
        · rw [← hEq]
          exact hrq
  rw [codingDist_eq_zero_iff]
  exact ⟨by rw [hc_eq, hmin], by rw [hc'_eq, hmin]⟩

private lemma isRadialGeodesic_replace_endpoint {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) {s y : I} {ω : ℝ → I}
    (hω : IsRadialGeodesic z D s ω) (hyz : z y = z s) (hend : D (ω (z s)) y = 0) :
    IsRadialGeodesic z D y (fun r => if r = z s then y else ω r) := by
  let T : ℝ := z s
  let f : ℝ → I := fun r => if r = T then y else ω r
  change IsRadialGeodesic z D y f
  have hzy : z y = T := hyz
  have hTdef : T = z s := rfl
  refine ⟨?_, ?_, ?_⟩
  · by_cases h0 : (0 : ℝ) = z s
    · have hf0 : f 0 = y := by simp [f, T, h0]
      have hz0 : z y = 0 := by rw [hyz, ← h0]
      rw [hf0, h.zero_left y, hz0]
    · have hf0 : f 0 = ω 0 := by
        have h0T : (0 : ℝ) ≠ T := by intro h; exact h0 (by rwa [← hTdef])
        simp [f, h0T]
      rw [hf0]
      exact hω.1
  · have hzy' : z y = z s := hyz
    have hf_end : f (z y) = y := by simp [f, T, hzy']
    rw [hf_end]
    exact h.self y
  · intro r hr u hu
    have hr' : r ∈ Icc (0 : ℝ) T := by rwa [hzy] at hr
    have hu' : u ∈ Icc (0 : ℝ) T := by rwa [hzy] at hu
    have hdist : ∀ {a b : ℝ}, a ∈ Icc (0 : ℝ) T → b ∈ Icc (0 : ℝ) T → a ≤ b →
        D (f a) (f b) = b - a := by
      intro a b ha hb hab
      by_cases hbT : b = T
      · subst b
        by_cases haT : a = T
        · subst a
          have hfT : f T = y := by simp [f]
          rw [hfT, h.self y, sub_self]
        · have haT_ne : a ≠ T := haT
          have haT_lt : a < T := by
            rcases lt_or_eq_of_le ha.2 with hlt | heq
            · exact hlt
            · exact (haT_ne heq).elim
          have hfa : f a = ω a := by simp [f, haT_ne]
          have hfb : f T = y := by simp [f]
          rw [hfa, hfb]
          have hda := hω.2.2 a ⟨ha.1, haT_lt.le⟩ T
            ⟨le_trans ha.1 haT_lt.le, le_refl T⟩
          have hda' : D (ω a) (ω T) = T - a := by
            rw [abs_of_nonneg (sub_nonneg.mpr haT_lt.le)] at hda
            exact hda
          have hD_Ty : D (ω T) y = 0 := hend
          rw [← D_eq_of_right_zero h hD_Ty]
          exact hda'
      · have hbT' : b < T := by
          rcases lt_or_eq_of_le hb.2 with hlt | heq
          · exact hlt
          · exact (hbT heq).elim
        have haT' : a < T := lt_of_le_of_lt hab hbT'
        have ha_ne : a ≠ T := ne_of_lt haT'
        have hb_ne : b ≠ T := ne_of_lt hbT'
        have hfa : f a = ω a := by simp [f, ha_ne]
        have hfb : f b = ω b := by simp [f, hb_ne]
        rw [hfa, hfb]
        have hda := hω.2.2 a ⟨ha.1, haT'.le⟩ b ⟨hb.1, hbT'.le⟩
        rwa [abs_of_nonneg (sub_nonneg.mpr hab)] at hda
    rcases le_total r u with hru | hur
    · rw [abs_of_nonneg (sub_nonneg.mpr hru)]
      exact hdist hr' hu' hru
    · rw [abs_of_nonpos (sub_nonpos.mpr hur), h.symm]
      have := hdist hu' hr' hur
      linarith

private lemma tendsto_one_div_add_two :
    Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
  have h0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hcomp := h0.comp (tendsto_add_atTop_nat 1)
  have hcomp' : Tendsto (fun k : ℕ => (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1))
      atTop (𝓝 0) := by
    simpa [Function.comp_def] using hcomp
  have hsim : (fun k : ℕ => (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1)) =
      fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2) := by
    funext k
    congr 1
    push_cast
    ring
  rwa [hsim] at hcomp'

private lemma tendsto_approxBelow (t : ℝ) :
    Tendsto (fun k : ℕ => t - t / ((k : ℝ) + 2)) atTop (𝓝 t) := by
  have hdiv : Tendsto (fun k : ℕ => t / ((k : ℝ) + 2)) atTop (𝓝 0) := by
    have h := tendsto_one_div_add_two.const_mul t
    simpa [div_eq_mul_inv, mul_comm] using h
  have hsub := (tendsto_const_nhds (x := t)).sub hdiv
  simpa using hsub

private lemma approxBelow_mem {t : ℝ} (ht : 0 < t) (k : ℕ) :
    t - t / ((k : ℝ) + 2) ∈ Icc (0 : ℝ) t ∧ t - t / ((k : ℝ) + 2) < t := by
  have hden_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hden : (2 : ℝ) ≤ (k : ℝ) + 2 := by
    have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have hdiv_pos : 0 < t / ((k : ℝ) + 2) := div_pos ht hden_pos
  have hdiv_nonneg : 0 ≤ t / ((k : ℝ) + 2) := hdiv_pos.le
  have hdiv_le : t / ((k : ℝ) + 2) ≤ t / 2 :=
    div_le_div_of_nonneg_left ht.le (by norm_num) hden
  have hdiv_lt : t / ((k : ℝ) + 2) < t :=
    div_lt_self ht (by linarith : (1 : ℝ) < (k : ℝ) + 2)
  constructor
  · constructor <;> linarith
  · linarith

private lemma radial_cluster_eq {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) {s : I} {ω : ℝ → I} (hω : IsRadialGeodesic z D s ω)
    {t : ℝ} (ht : t ∈ Icc 0 (z s)) {x : ℕ → ℝ}
    (hx_mem : ∀ k, x k ∈ Icc 0 (z s)) (hx_tend : Tendsto x atTop (𝓝 t))
    {K : Set I} (hK : IsClosed K) (hxK : ∀ k, ω (x k) ∈ K) :
    ∃ y ∈ K, D y (ω t) = 0 := by
  have hcomp := (isCompact_univ : IsCompact (Set.univ : Set I)).tendsto_subseq
    (x := fun k => ω (x k)) (fun k => Set.mem_univ _)
  obtain ⟨y, -, φ, hφ, hytend⟩ := hcomp
  have hKy : y ∈ K := hK.mem_of_tendsto hytend (Eventually.of_forall fun k => hxK (φ k))
  have hxsub : Tendsto (fun k => x (φ k)) atTop (𝓝 t) :=
    hx_tend.comp hφ.tendsto_atTop
  have hdist : Tendsto (fun k => D (ω (x (φ k))) (ω t)) atTop (𝓝 0) := by
    have habs : Tendsto (fun k => |t - x (φ k)|) atTop (𝓝 0) := by
      have hc : Continuous (fun r : ℝ => |t - r|) := by fun_prop
      have hc0 : Tendsto (fun r : ℝ => |t - r|) (𝓝 t) (𝓝 0) := by
        simpa using hc.tendsto t
      exact hc0.comp hxsub
    refine habs.congr' ?_
    filter_upwards with k
    have hmem : x (φ k) ∈ Icc 0 (z s) := hx_mem (φ k)
    exact (hω.2.2 (x (φ k)) hmem t ht).symm
  have hlim : Tendsto (fun k => D (ω (x (φ k))) (ω t)) atTop (𝓝 (D y (ω t))) :=
    ((h.continuous.comp (continuous_id.prodMk (continuous_const : Continuous fun _ : I => ω
        t))).tendsto y).comp
      hytend
  exact ⟨y, hKy, tendsto_nhds_unique hlim hdist⟩

private lemma leftSimple_of_no_earlier_D {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) {Q : Set I} (hQ : Dense Q)
    (hleft : ∀ q ∈ Q, IsLeftSimple z D q) {s : I}
    (hnoD : ∀ a < s, D a s ≠ 0) : IsLeftSimple z D s := by
  intro ω hω hωle t ht
  let T : ℝ := z s
  have hz0 : z 0 = 0 := zero_eq_zero h
  have hz1 : z 1 = 0 := one_eq_zero h
  by_cases hT0 : T = 0
  · have ht0 : t = 0 := by
      have h1 : t ≤ T := ht.2
      have h1' : t ≤ 0 := by simpa [hT0] using h1
      have h2 : 0 ≤ t := ht.1
      linarith
    have hs01 : s = 0 ∨ s = 1 := by
      by_cases hs0 : s = 0
      · exact Or.inl hs0
      · by_cases hs1 : s = 1
        · exact Or.inr hs1
        · exfalso
          have hpos : 0 < z s := h.label_pos s hs0 hs1
          have hTpos' : 0 < T := by simpa [T] using hpos
          rw [hT0] at hTpos'
          exact lt_irrefl 0 hTpos'
    rcases hs01 with rfl | rfl
    · subst t
      have hφ : ancestorTime z 0 0 = 0 := ancestorTime_eq_self (by rw [hz0])
      rw [hφ]
      exact D_symm_zero h hω.1
    · subst t
      have hφ : ancestorTime z 1 0 = 1 := ancestorTime_eq_self (by rw [hz1])
      rw [hφ]
      have hDω0 : D (ω 0) 0 = 0 := D_symm_zero h hω.1
      have htri := h.triangle (ω 0) 0 1
      rw [hDω0, D_zero_one h, zero_add] at htri
      exact le_antisymm htri (D_nonneg h (ω 0) 1)
  have hTpos : 0 < T := by
    have hle : 0 ≤ T := by simpa [T] using label_nonneg h s
    exact lt_of_le_of_ne hle (Ne.symm hT0)
  have hs0 : s ≠ 0 := by
    intro hs
    have hTval : T = 0 := by simp [T, hs, hz0]
    exact hT0 hTval
  have hs1 : s ≠ 1 := by
    intro hs
    have hTval : T = 0 := by simp [T, hs, hz1]
    exact hT0 hTval
  have hsr : 0 < (s : ℝ) := by
    have hle : (0 : ℝ) ≤ s := s.2.1
    exact lt_of_le_of_ne hle (by intro h; exact hs0 (Subtype.ext h.symm))
  have hes : 0 < e s := h.contour_pos s hs0 hs1
  have htT_eq : t = T → D (ω t) (ancestorTime z s t) = 0 := by
    intro hteq
    subst t
    have hφ : ancestorTime z s (z s) = s := ancestorTime_eq_self le_rfl
    rw [hφ]
    simpa [T] using hω.2.1
  by_cases htT : t = T
  · exact htT_eq htT
  by_cases ht0 : t = 0
  · subst t
    have hzω0 : z (ω 0) = 0 := hω.label_eq h ⟨le_refl 0, by simpa using label_nonneg h s⟩
    have hzφ0 : z (ancestorTime z s 0) = 0 :=
      apply_ancestorTime hz0 le_rfl (by simpa [T] using hTpos.le)
    have hmin : z (ω 0) = intervalMin z (ω 0) (ancestorTime z s 0) := by
      apply le_antisymm
      · rw [hzω0]
        exact le_intervalMin z _ _ (fun x _ => label_nonneg h x)
      · exact intervalMin_le_left z _ _
    rw [h.eq_zero_iff]
    right
    exact ⟨hzω0.trans hzφ0.symm, hmin⟩
  have htpos : 0 < t := lt_of_le_of_ne ht.1 (by intro h0; exact ht0 h0.symm)
  have htlt : t < T := by
    rcases lt_or_eq_of_le (by simpa [T] using ht.2) with hlt | heq
    · exact hlt
    · exact (htT heq).elim
  let ε : ℝ := (T - t) / 2
  have hεpos : 0 < ε := half_pos (sub_pos.mpr htlt)
  have hTsub : T - ε = (T + t) / 2 := by dsimp [ε]; ring
  have hTeps_gt_t : t < T - ε := by rw [hTsub]; linarith
  have hTeps_pos : 0 < T - ε := lt_trans htpos hTeps_gt_t

  obtain ⟨x0, hx0_lt_s, hx0_z⟩ :=
    exists_label_gt_on_left (z := z) (s := s) (T := T) (ε := ε) (by rfl) hsr hεpos
  have hnoD_cd : ∀ a < s, codingDist e a s ≠ 0 := by
    intro a ha hcd
    exact hnoD a ha (D_eq_zero_of_codingDist h hcd)
  obtain ⟨r0, hr0, hx0_lt_xr0⟩ :=
    exists_ancestorTime_gt h hx0_lt_s hnoD_cd hes
  let r1 : ℝ := (r0 + e s) / 2
  have hr0_lt_r1 : r0 < r1 := by dsimp [r1]; linarith [hr0.2]
  have hr1_lt_es : r1 < e s := by dsimp [r1]; linarith [hr0.2]
  have hnotmono := h.not_monotoneOn s r0 r1 hr0.1 hr0_lt_r1 hr1_lt_es.le
  have hexdec : ∃ r ∈ Icc r0 r1, ∃ r' ∈ Icc r0 r1,
      r ≤ r' ∧ z (ancestorTime e s r') < z (ancestorTime e s r) := by
    by_contra hno
    apply hnotmono
    intro r hr r' hr' hrr'
    exact le_of_not_gt (fun hlt => hno ⟨r, hr, r', hr', hrr', hlt⟩)
  obtain ⟨r, hr, r', hr', hrr'_le, hz_dec⟩ := hexdec
  have hrr : r < r' := by
    rcases lt_or_eq_of_le hrr'_le with hlt | heq
    · exact hlt
    · exfalso
      rw [heq] at hz_dec
      exact lt_irrefl _ hz_dec
  set a := ancestorTime e s r
  set c := ancestorTime e s r'
  have hr_le_es : r ≤ e s := le_trans hr.2 hr1_lt_es.le
  have hr'_lt_es : r' < e s := lt_of_le_of_lt hr'.2 hr1_lt_es
  have hr'_le_es : r' ≤ e s := hr'_lt_es.le
  have hea : e a = r := apply_ancestorTime h.contour_zero (le_trans hr0.1 hr.1) hr_le_es
  have hec : e c = r' := apply_ancestorTime h.contour_zero (le_trans hr0.1 hr'.1) hr'_le_es
  have hac_le : a ≤ c := ancestorTime_mono s hrr.le
  have hac : a < c := by
    rcases lt_or_eq_of_le hac_le with hlt | heq
    · exact hlt
    · exfalso
      rw [← heq] at hec
      exact hrr.ne (hea.symm.trans hec)
  have hcs : c ≤ s := ancestorTime_le e s r'
  have hcs_lt : c < s := by
    rcases lt_or_eq_of_le hcs with hlt | heq
    · exact hlt
    · exfalso
      rw [heq] at hec
      linarith [hr'_lt_es]
  have has_lt : a < s := lt_trans hac hcs_lt
  have hza_gt_zc : z c < z a := hz_dec
  have hxa0_lt_a : x0 < a := lt_of_lt_of_le hx0_lt_xr0 (ancestorTime_mono s hr.1)
  have hz_gt_on : ∀ u ∈ Icc a s, T - ε < z u := by
    intro u hu
    exact hx0_z u ⟨(lt_of_lt_of_le hxa0_lt_a hu.1).le, hu.2⟩
  let c' := nextTime e s r'
  have he0' : reflectPath e 0 = 0 := reflect_contour_zero h
  have hc'_ge : s ≤ c' := le_nextTime e s r'
  have hc'_gt : s < c' := by
    rcases lt_or_eq_of_le hc'_ge with hlt | heq
    · exact hlt
    · exfalso
      have hce' : e c' = r' := apply_nextTime he0' (le_trans hr0.1 hr'.1) hr'_le_es
      rw [← heq] at hce'
      linarith [hr'_lt_es]
  have hcc' : codingDist e c c' = 0 :=
    codingDist_ancestorTime_nextTime h.contour_zero he0' (le_trans hr0.1 hr'.1) hr'_le_es
  have hcc'_le : c ≤ c' := le_trans hcs hc'_ge
  have hs_mem : s ∈ Icc c c' := ⟨le_of_lt hcs_lt, hc'_ge⟩
  have ha_not : a ∉ Ioo c c' := by
    intro haI
    exact (lt_asymm hac haI.1)
  have hT_Icc : T ∈ Icc (0 : ℝ) (z s) := ⟨hTpos.le, by simp [T]⟩
  have hωT_eq_s : ω T = s := by
    have hle : ω T ≤ s := hωle T hT_Icc
    rcases lt_or_eq_of_le hle with hlt | heq
    · exfalso
      apply hnoD (ω T) hlt
      simpa [T] using hω.2.1
    · exact heq
  let S : Set ℝ := {x : ℝ | x ∈ Icc 0 T ∧ a < ω x}
  have hT_memS : T ∈ S := by
    refine ⟨⟨hTpos.le, le_rfl⟩, ?_⟩
    rw [hωT_eq_s]
    exact has_lt
  have hSne : S.Nonempty := ⟨T, hT_memS⟩
  have hSbdd : BddBelow S := ⟨0, fun x hx => hx.1.1⟩
  let t0 : ℝ := sInf S
  have ht0_ge0 : 0 ≤ t0 := le_csInf hSne (fun x hx => hx.1.1)
  have ht0_le_T : t0 ≤ T := csInf_le hSbdd hT_memS
  have ht0_memT : t0 ∈ Icc 0 T := ⟨ht0_ge0, ht0_le_T⟩
  have hTeps_lower : ∀ x ∈ S, T - ε < x := by
    intro x hx
    have hzx : z (ω x) = x := hω.label_eq h hx.1
    have hmem : ω x ∈ Icc a s := ⟨le_of_lt hx.2, hωle x hx.1⟩
    have hgt := hz_gt_on (ω x) hmem
    linarith
  have ht0_ge_Teps : T - ε ≤ t0 := le_csInf hSne (fun x hx => (hTeps_lower x hx).le)
  have ht0_pos : 0 < t0 := lt_of_lt_of_le hTeps_pos ht0_ge_Teps

  -- A representative `v ≤ a` of `ω t0`.
  let xseq : ℕ → ℝ := fun k => t0 - t0 / ((k : ℝ) + 2)
  have hxseq_tend : Tendsto xseq atTop (𝓝 t0) := tendsto_approxBelow t0
  have hxseq_Ico : ∀ k, xseq k ∈ Ico (0 : ℝ) t0 := by
    intro k
    have hm := approxBelow_mem ht0_pos k
    exact ⟨hm.1.1, hm.2⟩
  have hxseq_memT : ∀ k, xseq k ∈ Icc 0 (z s) := by
    intro k
    have hlt := (hxseq_Ico k).2
    exact ⟨(hxseq_Ico k).1, le_trans hlt.le ht0_le_T⟩
  have hxseq_le_a : ∀ k, ω (xseq k) ≤ a := by
    intro k
    have hmem := hxseq_memT k
    have hnotS : xseq k ∉ S := fun hS =>
      not_lt_of_ge (csInf_le hSbdd hS) (hxseq_Ico k).2
    exact le_of_not_gt (fun hgt => hnotS ⟨hmem, hgt⟩)
  obtain ⟨v, hvI, hvD⟩ := radial_cluster_eq h hω ht0_memT hxseq_memT hxseq_tend
    (isClosed_Icc (a := (0 : I)) (b := a)) (fun k => ⟨bot_le, hxseq_le_a k⟩)
  have hv_le_a : v ≤ a := hvI.2

  -- A representative `u ∈ [a, s]` of `ω t0`.
  have hex_yk : ∀ k : ℕ, ∃ y : ℝ, y ∈ S ∧ y < t0 + 1 / ((k : ℝ) + 1) := by
    intro k
    have hpos : 0 < (1 : ℝ) / ((k : ℝ) + 1) := by positivity
    have hlt : t0 < t0 + 1 / ((k : ℝ) + 1) := by linarith
    have hslt : sInf S < t0 + 1 / ((k : ℝ) + 1) := by simpa [t0] using hlt
    exact exists_lt_of_csInf_lt hSne hslt
  choose yseq hyseq_mem hyseq_lt using hex_yk
  have hyseq_tend : Tendsto yseq atTop (𝓝 t0) := by
    have hlow : ∀ k, t0 ≤ yseq k := fun k => csInf_le hSbdd (hyseq_mem k)
    have hup : Tendsto (fun k : ℕ => t0 + 1 / ((k : ℝ) + 1)) atTop (𝓝 t0) := by
      have h := (tendsto_const_nhds (x := t0)).add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa using h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le
      (tendsto_const_nhds (x := t0)) hup hlow (fun k => (hyseq_lt k).le)
  have hyseq_memT : ∀ k, yseq k ∈ Icc 0 (z s) := fun k => (hyseq_mem k).1
  have hyseq_in_as : ∀ k, ω (yseq k) ∈ Icc a s := by
    intro k
    exact ⟨le_of_lt (hyseq_mem k).2, hωle (yseq k) (hyseq_memT k)⟩
  obtain ⟨u, huI, huD⟩ := radial_cluster_eq h hω ht0_memT hyseq_memT hyseq_tend
    (isClosed_Icc (a := a) (b := s)) hyseq_in_as
  have hu_ge_a : a ≤ u := huI.1
  have hu_le_s : u ≤ s := huI.2

  by_cases hua : u = a
  · subst u
    have hDt0a : D (ω t0) a = 0 := D_symm_zero h huD
    have hza_t0 : z a = t0 := (label_eq_of_Dzero h huD).trans (hω.label_eq h ht0_memT)
    have ht0_lt_T : t0 < T := by
      rcases lt_or_eq_of_le ht0_le_T with hlt | heq
      · exact hlt
      · exfalso
        have hωsame : ω t0 = ω T := by rw [heq]
        have hDa_s : D a s = 0 := by
          have h1 : D a (ω T) = 0 := by simpa [hωsame] using huD
          exact D_eq_of_triangle_zero h h1 hω.2.1
        exact hnoD a has_lt hDa_s
    have hxy : (D (ω t0) s = 0 ∧ D (ω T) a = 0) ∨
        (D (ω t0) a = 0 ∧ D (ω T) s = 0) := Or.inr ⟨hDt0a, hω.2.1⟩
    have hle := IsRadialGeodesic.le_label h hω hcc'_le hcc' ht0_ge0 ht0_lt_T
      (le_refl T) hs_mem ha_not hxy
    have hcontra : t0 ≤ z c := hle.1
    rw [hza_t0] at hza_gt_zc
    linarith
  have ha_lt_u : a < u := lt_of_le_of_ne hu_ge_a (Ne.symm hua)
  have hvu : v ≤ u := le_trans hv_le_a ha_lt_u.le
  have hDuv : D u v = 0 := by
    have htri := h.triangle u (ω t0) v
    have hsym : D (ω t0) v = 0 := D_symm_zero h hvD
    rw [huD, hsym, add_zero] at htri
    exact le_antisymm htri (D_nonneg h u v)
  have hcd_ne : codingDist e u v ≠ 0 := by
    intro hcd
    have hcd_iff := (codingDist_eq_zero_iff).1 hcd
    have ha_mem_uv : a ∈ Set.uIcc u v := by
      rw [Set.mem_uIcc]
      exact Or.inr ⟨hv_le_a, ha_lt_u.le⟩
    have hmin_le_r : intervalMin e u v ≤ r := by
      have := intervalMin_le e u v ha_mem_uv
      rwa [hea] at this
    have heu_lt : e u ≤ r := by
      rw [hcd_iff.1]
      exact hmin_le_r
    have heu_gt : r < e u :=
      lt_apply_of_ancestorTime_lt (g := e) (t := s) (r := r) (v := u)
        (by simpa [a] using ha_lt_u) hu_le_s
    linarith
  have happrox : z u = z v ∧ z u = intervalMin z u v := by
    rcases (h.eq_zero_iff u v).1 hDuv with hcd | hap
    · exact (hcd_ne hcd).elim
    · exact hap
  have hz_u : z u = t0 :=
    (label_eq_of_Dzero h huD).trans (hω.label_eq h ht0_memT)
  have hz_v : z v = t0 :=
    (label_eq_of_Dzero h hvD).trans (hω.label_eq h ht0_memT)
  have hmin_z_vu : intervalMin z v u = t0 := by
    rw [intervalMin_comm, ← hz_u]
    exact happrox.2.symm
  have hz_ge_on_vu : ∀ x ∈ Icc v u, t0 ≤ z x := by
    intro x hx
    rw [← hmin_z_vu]
    exact intervalMin_le z v u (by rw [Set.uIcc_of_le hvu]; exact hx)
  obtain ⟨q, hqQ, haq, hqu⟩ := hQ.exists_between ha_lt_u
  have hq_ge_v : v ≤ q := le_trans hv_le_a haq.le
  have hq_le_s : q ≤ s := le_trans hqu.le hu_le_s
  have hzq_ge_t0 : t0 ≤ z q := by
    exact hz_ge_on_vu q ⟨hq_ge_v, hqu.le⟩
  have hmin_z_vq : intervalMin z v q = t0 := by
    apply le_antisymm
    · rw [← hz_v]
      exact intervalMin_le_left z v q
    · apply le_intervalMin
      intro x hx
      rw [Set.uIcc_of_le hq_ge_v] at hx
      exact hz_ge_on_vu x ⟨hx.1, le_trans hx.2 hqu.le⟩
  have hzv_min : z v = intervalMin z q v := by
    rw [intervalMin_comm, hmin_z_vq]
    exact hz_v
  have hD_phiq_v : D (ancestorTime z q t0) v = 0 := by
    have hres := h.ancestorTime_eq_zero (s := q) (x := v) hzv_min
    simpa [hz_v] using hres
  have hDt0_v : D (ω t0) v = 0 := D_symm_zero h hvD
  have hDt0_phiq : D (ω t0) (ancestorTime z q t0) = 0 := by
    have hDv_phi : D v (ancestorTime z q t0) = 0 := D_symm_zero h hD_phiq_v
    exact D_eq_of_triangle_zero h hDt0_v hDv_phi
  let ψ : ℝ → I := fun x => if x < t0 then ω x else ancestorTime z q x
  have hψ_radial : IsRadialGeodesic z D q ψ := by
    have hωres : IsRadialGeodesic z D (ω t0) ω := hω.restrict h ht0_memT
    have hphiq : IsRadialGeodesic z D q (ancestorTime z q) :=
      h.isRadialGeodesic_ancestorTime q
    have hzωt0 : z (ω t0) = t0 := hω.label_eq h ht0_memT
    have hx1 : t0 ∈ Icc 0 (z (ω t0)) := by rw [hzωt0]; exact ⟨ht0_ge0, le_rfl⟩
    have hx2 : t0 ∈ Icc 0 (z q) := ⟨ht0_ge0, hzq_ge_t0⟩
    have hc := IsRadialGeodesic.concat h hωres hphiq hx1 hx2 hDt0_phiq
    simpa [ψ] using hc
  have hψ_le : ∀ x ∈ Icc 0 (z q), ψ x ≤ q := by
    intro x hx
    by_cases hlt : x < t0
    · have hxT : x ∈ Icc 0 T :=
        ⟨hx.1, le_of_lt (lt_of_lt_of_le hlt ht0_le_T)⟩
      have hnotS : x ∉ S := fun hS => not_lt_of_ge (csInf_le hSbdd hS) hlt
      have hbefore : ω x ≤ a := le_of_not_gt (fun hgt => hnotS ⟨hxT, hgt⟩)
      have hψx : ψ x = ω x := by simp [ψ, hlt]
      rw [hψx]
      exact le_trans hbefore haq.le
    · have hψx : ψ x = ancestorTime z q x := by simp [ψ, hlt]
      rw [hψx]
      exact ancestorTime_le z q x
  have htt0 : t < t0 := lt_of_lt_of_le hTeps_gt_t ht0_ge_Teps
  have ht_zq : t ∈ Icc 0 (z q) := ⟨ht.1, le_trans htt0.le hzq_ge_t0⟩
  have hDω_phiq : D (ω t) (ancestorTime z q t) = 0 := by
    have hres := hleft q hqQ ψ hψ_radial hψ_le t ht_zq
    simpa [ψ, htt0] using hres
  have hmin_qs_ge : T - ε ≤ intervalMin z q s := by
    apply le_intervalMin
    intro x hx
    rw [Set.uIcc_of_le hq_le_s] at hx
    exact (hz_gt_on x ⟨le_trans haq.le hx.1, hx.2⟩).le
  have ht_lt_min : t < intervalMin z q s := lt_of_lt_of_le hTeps_gt_t hmin_qs_ge
  have hp_eq : ancestorTime z q t = ancestorTime z s t :=
    ancestorTime_eq_of_lt (g := z) ht_lt_min
  rwa [hp_eq] at hDω_phiq

/-- Left simplicity on a dense set of times gives left simplicity of all the times that do not
code the same point of the tree as an earlier time. -/
theorem IsPositiveCode.isLeftSimple_of_dense {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) {Q : Set I} (hQ : Dense Q)
    (hleft : ∀ q ∈ Q, IsLeftSimple z D q) {s : I}
    (hs : ∀ a < s, codingDist e a s ≠ 0) : IsLeftSimple z D s := by
  intro ω hω hωle t ht
  let S : Set I := {a : I | a ≤ s ∧ D a s = 0}
  have hSclosed : IsClosed S := by
    have h1 : IsClosed {a : I | a ≤ s} := isClosed_le continuous_id continuous_const
    have h2 : IsClosed {a : I | D a s = 0} := by
      have hmap : Continuous fun a : I => (a, s) :=
        continuous_id.prodMk continuous_const
      exact h.isClosed_eq_zero.preimage hmap
    exact h1.inter h2
  have hSne : S.Nonempty := ⟨s, le_rfl, h.self s⟩
  have hSbdd : BddBelow S := ⟨0, fun a _ => bot_le⟩
  let s0 : I := sInf S
  have hs0_mem : s0 ∈ S := hSclosed.csInf_mem hSne hSbdd
  have hs0_le_s : s0 ≤ s := hs0_mem.1
  have hDs0s : D s0 s = 0 := hs0_mem.2
  have hnoD_s0 : ∀ a < s0, D a s0 ≠ 0 := by
    intro a ha0 haD
    have hDa_s : D a s = 0 := by
      have htri := h.triangle a s0 s
      rw [haD, hDs0s, add_zero] at htri
      exact le_antisymm htri (D_nonneg h a s)
    have haS : a ∈ S := ⟨le_trans ha0.le hs0_le_s, hDa_s⟩
    have hle : s0 ≤ a := csInf_le hSbdd haS
    exact (not_lt_of_ge hle) ha0
  have hleft_s0 : IsLeftSimple z D s0 :=
    leftSimple_of_no_earlier_D h hQ hleft hnoD_s0
  have hs0_eq_or_lt : s0 = s ∨ s0 < s := by
    rcases lt_or_eq_of_le hs0_le_s with hlt | heq
    · exact Or.inr hlt
    · exact Or.inl heq
  have hs0z : z s0 = z s := by
    rcases hs0_eq_or_lt with heq | hlt
    · rw [heq]
    · rcases (h.eq_zero_iff s0 s).1 hDs0s with hcd | hap
      · exact label_eq_of_codingDist h hcd
      · exact hap.1
  let Ω : ℝ → I := fun r => if r = z s then s0 else ω r
  have hΩ_radial : IsRadialGeodesic z D s0 Ω := by
    rcases hs0_eq_or_lt with heq | hlt
    · have hω' : IsRadialGeodesic z D s0 ω := by rwa [← heq] at hω
      have hend : D (ω (z s0)) s0 = 0 := by simpa [heq] using hω.2.1
      have hres := isRadialGeodesic_replace_endpoint h hω' rfl hend
      simpa [Ω, heq] using hres
    · have hend : D (ω (z s)) s0 = 0 := by
        have htri := h.triangle s0 s (ω (z s))
        rw [hDs0s, h.symm s (ω (z s)), hω.2.1, add_zero] at htri
        have hD0 : D s0 (ω (z s)) = 0 := le_antisymm htri (D_nonneg h s0 (ω (z s)))
        exact D_symm_zero h hD0
      exact isRadialGeodesic_replace_endpoint h hω hs0z hend
  have hΩ_le : ∀ r ∈ Icc 0 (z s0), Ω r ≤ s0 := by
    intro r hr
    by_cases hrT : r = z s
    · have hΩr : Ω r = s0 := by simp [Ω, hrT]
      rw [hΩr]
    · have hΩr : Ω r = ω r := by simp [Ω, hrT]
      rw [hΩr]
      rcases hs0_eq_or_lt with heq | hlt
      · have hr' : r ∈ Icc 0 (z s) := by simpa [heq] using hr
        rw [heq]
        exact hωle r hr'
      · have happrox : z s0 = z s ∧ z s0 = intervalMin z s0 s := by
          rcases (h.eq_zero_iff s0 s).1 hDs0s with hcd | hap
          · exact (hs s0 hlt hcd).elim
          · exact hap
        have hr_zs : r ∈ Icc 0 (z s) := by
          simpa [happrox.1] using hr
        have hr_lt_s0 : r < z s0 := by
          have hrT' : r ≠ z s0 := by
            intro hEq
            apply hrT
            rw [hEq, happrox.1]
          exact lt_of_le_of_ne hr.2 hrT'
        have hωlbl : z (ω r) = r := hω.label_eq h hr_zs
        have hωr_le_s : ω r ≤ s := hωle r hr_zs
        have hωr_lt_s0 : ω r < s0 := by
          by_contra hnot_lt
          have hge : s0 ≤ ω r := le_of_not_gt hnot_lt
          have hmem : ω r ∈ Set.uIcc s0 s := by
            rw [Set.mem_uIcc]
            exact Or.inl ⟨hge, hωr_le_s⟩
          have hle_min : intervalMin z s0 s ≤ z (ω r) :=
            intervalMin_le z s0 s hmem
          have hz_ge : z s0 ≤ z (ω r) := by
            calc z s0 = intervalMin z s0 s := happrox.2
              _ ≤ z (ω r) := hle_min
          have hz_lt : z (ω r) < z s0 := by
            rw [hωlbl]
            exact hr_lt_s0
          linarith
        exact hωr_lt_s0.le
  have ht_mem0 : t ∈ Icc 0 (z s0) := by simpa [hs0z] using ht
  have hDΩ_phi0 : D (Ω t) (ancestorTime z s0 t) = 0 :=
    hleft_s0 Ω hΩ_radial hΩ_le t ht_mem0
  have hΩ_ω : D (Ω t) (ω t) = 0 := by
    by_cases htT : t = z s
    · have hΩt : Ω t = s0 := by simp [Ω, htT]
      rw [hΩt]
      have htri := h.triangle s0 s (ω t)
      have hωt_s : D (ω t) s = 0 := by simpa [htT] using hω.2.1
      rw [hDs0s, h.symm s (ω t), hωt_s, add_zero] at htri
      exact le_antisymm htri (D_nonneg h s0 (ω t))
    · have hΩt : Ω t = ω t := by simp [Ω, htT]
      rw [hΩt]
      exact h.self (ω t)
  have hφ_eq : D (ancestorTime z s0 t) (ancestorTime z s t) = 0 := by
    rcases hs0_eq_or_lt with heq | hlt
    · rw [heq]
      exact h.self _
    · have happrox : z s0 = z s ∧ z s0 = intervalMin z s0 s := by
        rcases (h.eq_zero_iff s0 s).1 hDs0s with hcd | hap
        · exact (hs s0 hlt hcd).elim
        · exact hap
      have hle_min : t ≤ intervalMin z s0 s := by
        rw [← happrox.2, happrox.1]
        exact ht.2
      exact h.ancestorTime_congr (s := s0) (s' := s) (t := t) ht.1 hle_min
  have hωΩ : D (ω t) (Ω t) = 0 := D_symm_zero h hΩ_ω
  have h1 : D (ω t) (ancestorTime z s0 t) = 0 :=
    D_eq_of_triangle_zero h hωΩ hDΩ_phi0
  exact D_eq_of_triangle_zero h h1 hφ_eq

private lemma isClosed_meet {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) {s : I} {ω : ℝ → I} (hω : IsRadialGeodesic z D s ω)
    {K : Set I} (hK : IsClosed K) {u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ z s) :
    IsClosed {t : ℝ | t ∈ Icc u v ∧ ∃ x ∈ K, D (ω t) x = 0} := by
  rw [← isSeqClosed_iff_isClosed]
  intro ts t hts_mem hts_tend
  have hsub : Icc u v ⊆ Icc (0 : ℝ) (z s) := fun r hr => ⟨le_trans hu hr.1, le_trans hr.2 hv⟩
  have hts_uv : ∀ k, ts k ∈ Icc u v := fun k => (hts_mem k).1
  have ht_uv : t ∈ Icc u v :=
    isClosed_Icc.mem_of_tendsto hts_tend (Eventually.of_forall hts_uv)
  choose x hxK hDx using fun k => (hts_mem k).2
  obtain ⟨x0, hx0, φ, hφ, hx_tend⟩ := hK.isCompact.tendsto_subseq hxK
  have hts_sub : Tendsto (fun k => ts (φ k)) atTop (𝓝 t) :=
    hts_tend.comp hφ.tendsto_atTop
  have hdist1 : Tendsto (fun k => D (ω (ts (φ k))) (ω t)) atTop (𝓝 0) := by
    have habs : Tendsto (fun k => |t - ts (φ k)|) atTop (𝓝 0) := by
      have hc : Continuous (fun r : ℝ => |t - r|) := by fun_prop
      have hc0 : Tendsto (fun r : ℝ => |t - r|) (𝓝 t) (𝓝 0) := by
        simpa using hc.tendsto t
      exact hc0.comp hts_sub
    refine habs.congr' ?_
    filter_upwards with k
    have hm : ts (φ k) ∈ Icc (0 : ℝ) (z s) := hsub (hts_uv (φ k))
    exact (hω.2.2 (ts (φ k)) hm t (hsub ht_uv)).symm
  have hdist2 : Tendsto (fun k => D (x (φ k)) x0) atTop (𝓝 0) := by
    have hlim : Tendsto (fun k => D (x (φ k)) x0) atTop (𝓝 (D x0 x0)) := by
      simpa [Function.comp_def] using
        ((h.continuous.comp
          (continuous_id.prodMk (continuous_const : Continuous fun _ : I => x0))).tendsto x0).comp
              hx_tend
    simpa [h.self x0] using hlim
  have hsum : Tendsto (fun k => D (ω (ts (φ k))) (ω t) + D (x (φ k)) x0) atTop (𝓝 0) := by
    simpa using hdist1.add hdist2
  have hbound : ∀ k, D (ω t) x0 ≤ D (ω (ts (φ k))) (ω t) + D (x (φ k)) x0 := by
    intro k
    have h1 := h.triangle (ω t) (ω (ts (φ k))) x0
    have h2 := h.triangle (ω (ts (φ k))) (x (φ k)) x0
    have hk : D (ω (ts (φ k))) (x (φ k)) = 0 := hDx (φ k)
    rw [hk] at h2
    rw [h.symm (ω t) (ω (ts (φ k)))] at h1
    linarith
  have hD0 : D (ω t) x0 = 0 :=
    le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds hsum
      (Eventually.of_forall hbound)) (D_nonneg h (ω t) x0)
  exact ⟨ht_uv, x0, hx0, hD0⟩

private lemma tendsto_D_radial_ancestor {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) {s : I} {ω : ℝ → I} (hω : IsRadialGeodesic z D s ω)
    {t : ℝ} (ht : t ∈ Icc 0 (z s)) :
    Tendsto (fun r => D (ω r) (ancestorTime z s r)) (𝓝[Icc (0 : ℝ) (z s)] t)
      (𝓝 (D (ω t) (ancestorTime z s t))) := by
  let φ := ancestorTime z s
  have hφ : IsRadialGeodesic z D s φ := h.isRadialGeodesic_ancestorTime s
  change Tendsto (fun r => D (ω r) (φ r)) (𝓝[Icc (0 : ℝ) (z s)] t)
    (𝓝 (D (ω t) (φ t)))
  rw [tendsto_iff_dist_tendsto_zero]
  have hbound : ∀ r ∈ Icc (0 : ℝ) (z s),
      dist (D (ω r) (φ r)) (D (ω t) (φ t)) ≤ 2 * |t - r| := by
    intro r hr
    have h1 : D (ω r) (φ r) ≤ D (ω t) (φ t) + 2 * |t - r| := by
      have htri1 := h.triangle (ω r) (ω t) (φ r)
      have htri2 := h.triangle (ω t) (φ t) (φ r)
      have hdω : D (ω r) (ω t) = |t - r| := hω.2.2 r hr t ht
      have hdφ : D (φ t) (φ r) = |t - r| := by
        have := hφ.2.2 t ht r hr
        simpa [abs_sub_comm, φ] using this
      linarith
    have h2 : D (ω t) (φ t) ≤ D (ω r) (φ r) + 2 * |t - r| := by
      have htri1 := h.triangle (ω t) (ω r) (φ t)
      have htri2 := h.triangle (ω r) (φ r) (φ t)
      have hdω : D (ω t) (ω r) = |t - r| := by
        have := hω.2.2 t ht r hr
        simpa [abs_sub_comm] using this
      have hdφ : D (φ r) (φ t) = |t - r| := hφ.2.2 r hr t ht
      linarith
    have hsub : |D (ω r) (φ r) - D (ω t) (φ t)| ≤ 2 * |t - r| := by
      rw [abs_le]
      constructor <;> linarith
    simpa [Real.dist_eq, φ] using hsub
  have hlim : Tendsto (fun r : ℝ => 2 * |t - r|) (𝓝[Icc (0 : ℝ) (z s)] t) (𝓝 0) := by
    have hc : Continuous (fun r : ℝ => 2 * |t - r|) := by fun_prop
    have hc0 : Tendsto (fun r : ℝ => 2 * |t - r|) (𝓝 t) (𝓝 0) := by
      simpa using hc.tendsto t
    exact hc0.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (f := fun r => dist (D (ω r) (φ r)) (D (ω t) (φ t)))
    (g := fun r => 2 * |t - r|) ?_ ?_ hlim
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact dist_nonneg
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact hbound r hr

private lemma isRadialGeodesic_replace_point {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) {s : I} {ω : ℝ → I} (hω : IsRadialGeodesic z D s ω)
    {r0 : ℝ} (hr0 : r0 ∈ Icc 0 (z s)) {y : I} (hyz : z y = z (ω r0))
    (hDy : D y (ω r0) = 0) :
    IsRadialGeodesic z D s (fun r => if r = r0 then y else ω r) := by
  let f : ℝ → I := fun r => if r = r0 then y else ω r
  change IsRadialGeodesic z D s f
  have hDy_symm : D (ω r0) y = 0 := D_symm_zero h hDy
  refine ⟨?_, ?_, ?_⟩
  · by_cases h0 : (0 : ℝ) = r0
    · have hf0 : f 0 = y := by simp [f, h0]
      rw [hf0, h.zero_left y, hyz]
      have hr0zero : r0 = 0 := h0.symm
      rw [hr0zero]
      exact hω.label_eq h (by simpa [hr0zero] using hr0)
    · have hf0 : f 0 = ω 0 := by simp [f, h0]
      rw [hf0]
      exact hω.1
  · by_cases hT : z s = r0
    · have hfT : f (z s) = y := by simp [f, hT]
      have hωT : D (ω (z s)) (ω r0) = |r0 - z s| := hω.2.2 (z s) ⟨label_nonneg h s, le_rfl⟩ r0 hr0
      have hωT0 : D (ω (z s)) y = 0 := by
        have h1 : |r0 - z s| = 0 := by rw [hT]; simp
        have h2 : D (ω (z s)) (ω r0) = 0 := by rw [hωT, h1]
        exact D_eq_of_right_zero h (by simpa [hT] using hDy_symm) ▸ h2
      rw [hfT]
      have hc := D_eq_of_triangle_zero h (D_symm_zero h hωT0) hω.2.1
      exact hc
    · have hfT : f (z s) = ω (z s) := by simp [f, hT]
      rw [hfT]
      exact hω.2.1
  · intro r hr u hu
    have hdist : ∀ {a b : ℝ}, a ∈ Icc 0 (z s) → b ∈ Icc 0 (z s) → a ≤ b →
        D (f a) (f b) = b - a := by
      intro a b ha hb hab
      by_cases ha0 : a = r0
      · subst a
        by_cases hb0 : b = r0
        · subst b
          have hfr : f r0 = y := by simp [f]
          rw [hfr, h.self y, sub_self]
        · have hfa : f r0 = y := by simp [f]
          have hfb : f b = ω b := by simp [f, hb0]
          rw [hfa, hfb, D_eq_of_left_zero h hDy]
          have hd := hω.2.2 r0 hr0 b hb
          rwa [abs_of_nonneg (sub_nonneg.mpr hab)] at hd
      · by_cases hb0 : b = r0
        · subst b
          have hfa : f a = ω a := by simp [f, ha0]
          have hfb : f r0 = y := by simp [f]
          rw [hfa, hfb, ← D_eq_of_right_zero h hDy_symm]
          have hd := hω.2.2 a ha r0 hr0
          rwa [abs_of_nonneg (sub_nonneg.mpr hab)] at hd
        · have hfa : f a = ω a := by simp [f, ha0]
          have hfb : f b = ω b := by simp [f, hb0]
          rw [hfa, hfb]
          have hd := hω.2.2 a ha b hb
          rwa [abs_of_nonneg (sub_nonneg.mpr hab)] at hd
    rcases le_total r u with hru | hur
    · rw [abs_of_nonneg (sub_nonneg.mpr hru)]
      exact hdist hr hu hru
    · rw [abs_of_nonpos (sub_nonpos.mpr hur), h.symm]
      have := hdist hu hr hur
      linarith

private lemma e_ge_of_codingDist {e : C(I, ℝ)} {c c' x : I}
    (hcode : codingDist e c c' = 0) (hx : x ∈ Set.uIcc c c') : e c ≤ e x := by
  have hcd := (codingDist_eq_zero_iff).1 hcode
  have hle := intervalMin_le e c c' hx
  rw [← hcd.1] at hle
  exact hle

private lemma codingDist_of_between {e : C(I, ℝ)} {c c' x : I}
    (hcode : codingDist e c c' = 0) (hcc'_le : c ≤ c') (hx_ge : c ≤ x) (hx_le : x ≤ c')
    (hxe : e x = e c) :
    codingDist e c x = 0 ∧ codingDist e x c' = 0 := by
  have hcd := (codingDist_eq_zero_iff).1 hcode
  have hcx_le : c ≤ x := hx_ge
  have hxc'_le : x ≤ c' := hx_le
  have hcx_min : intervalMin e c x = e c := by
    apply le_antisymm
    · exact intervalMin_le_left e c x
    · apply le_intervalMin
      intro u hu
      have hu' : u ∈ Set.uIcc c c' := by
        rw [Set.mem_uIcc] at hu ⊢
        rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h1, le_trans h2 hxc'_le⟩
        · exact Or.inl ⟨le_trans hcx_le h1, le_trans h2 hcc'_le⟩
      exact e_ge_of_codingDist hcode hu'
  have hxc'_min : intervalMin e x c' = e c := by
    apply le_antisymm
    · rw [← hxe]
      exact intervalMin_le_left e x c'
    · apply le_intervalMin
      intro u hu
      have hu' : u ∈ Set.uIcc c c' := by
        rw [Set.mem_uIcc] at hu ⊢
        rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨le_trans hcx_le h1, h2⟩
        · exact Or.inl ⟨le_trans hcc'_le h1, le_trans h2 hxc'_le⟩
      exact e_ge_of_codingDist hcode hu'
  constructor
  · rw [codingDist_eq_zero_iff]
    exact ⟨by rw [hcx_min], by rw [hxe, hcx_min]⟩
  · rw [codingDist_eq_zero_iff]
    have hec' : e c' = e c := hcd.2.trans hcd.1.symm
    exact ⟨by rw [hxe, hxc'_min], by rw [hec', hxc'_min]⟩

private lemma ne_zero_of_codingDist_of_lt {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) {Q : Set I} (hQ : Dense Q)
    (hleft : ∀ q ∈ Q, IsLeftSimple z D q)
    {s : I} {ω : ℝ → I} (hω : IsRadialGeodesic z D s ω)
    {a1 tstar : ℝ} (ha1_pos : 0 < a1) (ha1_lt_tstar : a1 < tstar)
    (htstar_lt : tstar < z s)
    {c c' : I} (hcc_lt : c < c') (hcs : c ≤ s) (hsc : s ≤ c')
    (hcode : codingDist e c c' = 0) (hDc : D (ω a1) c = 0)
    (hside : ∀ r ∈ Ioc a1 tstar, ∀ x, D (ω r) x = 0 → x < s) : False := by
  have hz0 : z 0 = 0 := zero_eq_zero h
  have hz1 : z 1 = 0 := one_eq_zero h
  have htstar_mem : tstar ∈ Icc 0 (z s) :=
    ⟨le_trans ha1_pos.le ha1_lt_tstar.le, htstar_lt.le⟩
  have ha1_mem : a1 ∈ Icc 0 (z s) :=
    ⟨ha1_pos.le, le_trans ha1_lt_tstar.le htstar_lt.le⟩
  have hza1 : z (ω a1) = a1 := hω.label_eq h ha1_mem
  have hztstar : z (ω tstar) = tstar := hω.label_eq h htstar_mem
  have hzc : z c = a1 := (label_eq_of_Dzero h hDc).symm.trans hza1
  have hzc' : z c' = a1 := by
    rw [← label_eq_of_codingDist h hcode, hzc]
  have hc_lt_s : c < s := by
    rcases lt_or_eq_of_le hcs with hlt | heq
    · exact hlt
    · exfalso
      rw [heq] at hzc
      have : z s = a1 := hzc
      linarith
  have hs_lt_c' : s < c' := by
    rcases lt_or_eq_of_le hsc with hlt | heq
    · exact hlt
    · exfalso
      rw [← heq] at hzc'
      have : z s = a1 := hzc'
      linarith
  have hc_skeletal : IsSkeletonTime e c :=
    ⟨c', (ne_of_lt hcc_lt).symm, hcode⟩
  set a : I := ω tstar
  have ha_lt_s : a < s := hside tstar ⟨ha1_lt_tstar, le_rfl⟩ a (h.self a)
  have hcc'_le : c ≤ c' := le_trans hc_lt_s.le hs_lt_c'.le
  have hs_mem_cc' : s ∈ Icc c c' := ⟨hc_lt_s.le, hs_lt_c'.le⟩
  have hc_lt_a : c < a := by
    by_contra hnot
    have ha_le_c : a ≤ c := le_of_not_gt hnot
    have ha_not : a ∉ Ioo c c' := fun hmem => (not_lt_of_ge ha_le_c) hmem.1
    have hxy : (D (ω tstar) s = 0 ∧ D (ω (z s)) a = 0) ∨
        (D (ω tstar) a = 0 ∧ D (ω (z s)) s = 0) :=
      Or.inr ⟨h.self a, hω.2.1⟩
    have hle := IsRadialGeodesic.le_label h hω hcc'_le hcode htstar_mem.1
      htstar_lt (le_refl (z s)) hs_mem_cc' ha_not hxy
    have hle' : tstar ≤ a1 := by
      rw [hzc] at hle
      exact hle.1
    linarith
  set m : ℝ := intervalMin e a s
  have hm_ge_ec : e c ≤ m := by
    apply le_intervalMin
    intro x hx
    rw [Set.uIcc_of_le ha_lt_s.le] at hx
    have hmem : x ∈ Set.uIcc c c' := by
      rw [Set.mem_uIcc]
      exact Or.inl ⟨le_trans hc_lt_a.le hx.1, le_trans hx.2 hs_lt_c'.le⟩
    exact e_ge_of_codingDist hcode hmem
  have hm_le_ea : m ≤ e a := intervalMin_le_left e a s
  have hm_le_es : m ≤ e s := intervalMin_le_right e a s
  have hm_nonneg : 0 ≤ m :=
    le_intervalMin e a s (fun x _ => contour_nonneg h x)
  have hm_ne_ec : m ≠ e c := by
    intro hmeq
    obtain ⟨w, hw_uIcc, hw_min⟩ := exists_intervalMin e a s
    have hw_mem : w ∈ Icc a s := by rwa [Set.uIcc_of_le ha_lt_s.le] at hw_uIcc
    have hw_ec : e w = e c := by
      rw [← hw_min]
      simpa [m] using hmeq
    have hw_between : codingDist e c w = 0 ∧ codingDist e w c' = 0 :=
      codingDist_of_between hcode hcc'_le
        (le_trans hc_lt_a.le hw_mem.1) (le_trans hw_mem.2 hs_lt_c'.le) hw_ec
    have hcw_code : codingDist e c w = 0 := hw_between.1
    have hwc'_code : codingDist e w c' = 0 := hw_between.2
    have hzw_eq : z w = z c := (label_eq_of_codingDist h hcw_code).symm
    have hs_in_wc' : s ∈ Icc w c' := ⟨hw_mem.2, hs_lt_c'.le⟩
    have ha_not_wc' : a ∉ Ioo w c' := by
      intro hmem
      have hnot : ¬ w < a := not_lt_of_ge hw_mem.1
      exact hnot hmem.1
    have hxy : (D (ω tstar) s = 0 ∧ D (ω (z s)) a = 0) ∨
        (D (ω tstar) a = 0 ∧ D (ω (z s)) s = 0) :=
      Or.inr ⟨h.self a, hω.2.1⟩
    have hle := IsRadialGeodesic.le_label h hω
      (le_trans hw_mem.2 hs_lt_c'.le) hwc'_code htstar_mem.1 htstar_lt
      (le_refl (z s)) hs_in_wc' ha_not_wc' hxy
    have hle' : tstar ≤ z w := hle.1
    rw [hzw_eq, hzc] at hle'
    linarith
  have hm_gt_ec : e c < m := lt_of_le_of_ne hm_ge_ec (Ne.symm hm_ne_ec)
  set b := ancestorTime e a m
  set b' := nextTime e s m
  have hbm_le_a : b ≤ a := ancestorTime_le e a m
  have hb_ge_c : c ≤ b := by
    have hmem : c ≤ a ∧ e c ≤ m := ⟨hc_lt_a.le, hm_gt_ec.le⟩
    exact le_csSup ⟨a, by rintro u ⟨hua, _⟩; exact hua⟩ hmem
  have hc_lt_b : c < b := lt_of_le_of_ne hb_ge_c (by
    intro heq
    have heb : e b = m := apply_ancestorTime h.contour_zero hm_nonneg hm_le_ea
    rw [← heq] at heb
    linarith)
  have hb_le_s : b ≤ s := le_trans hbm_le_a ha_lt_s.le
  have he_b : e b = m := apply_ancestorTime h.contour_zero hm_nonneg hm_le_ea
  have he0' : reflectPath e 0 = 0 := reflect_contour_zero h
  have hb'_ge_s : s ≤ b' := le_nextTime e s m
  have he_b' : e b' = m := apply_nextTime he0' hm_nonneg hm_le_es
  have he_ge_m_bb' : ∀ x ∈ Icc b b', m ≤ e x := by
    intro x hx
    rcases le_total x a with hxa | hax
    · rcases eq_or_lt_of_le hx.1 with hxb | hxb
      · rw [← hxb]
        exact he_b.ge
      · exact (lt_apply_of_ancestorTime_lt (g := e) (t := a) (r := m) (v := x)
          (by simpa [b] using hxb) hxa).le
    · rcases le_total x s with hxs | hsx
      · exact intervalMin_le e a s (by
          rw [Set.mem_uIcc]
          exact Or.inl ⟨hax, hxs⟩)
      · rcases lt_or_eq_of_le hsx with hxs' | hxs'
        · rcases lt_or_eq_of_le hx.2 with hxb' | hxb'
          · exact (lt_apply_of_lt_nextTime (g := e) hxs'
              (by simpa [b'] using hxb')).le
          · rw [hxb']
            exact he_b'.ge
        · rw [← hxs']
          exact hm_le_es
  have hbb'_code : codingDist e b b' = 0 := by
    rw [codingDist_eq_zero_iff]
    have hb_le_b' : b ≤ b' := le_trans hb_le_s hb'_ge_s
    have hmin : intervalMin e b b' = m := by
      apply le_antisymm
      · rw [← he_b]
        exact intervalMin_le_left e b b'
      · apply le_intervalMin
        intro x hx
        rw [Set.uIcc_of_le hb_le_b'] at hx
        exact he_ge_m_bb' x hx
    constructor
    · rw [he_b, hmin]
    · rw [he_b', hmin]
  let Tset : Set ℝ := {r : ℝ | r ∈ Icc a1 tstar ∧ ∃ x ∈ Icc b b', D (ω r) x = 0}
  have hTclosed : IsClosed Tset :=
    isClosed_meet h hω (isClosed_Icc) ha1_pos.le htstar_mem.2
  have ha_mem_bb' : a ∈ Icc b b' := ⟨hbm_le_a, le_trans ha_lt_s.le hb'_ge_s⟩
  have htstar_memT : tstar ∈ Tset :=
    ⟨⟨ha1_lt_tstar.le, le_rfl⟩, a, ha_mem_bb', h.self a⟩
  have hTne : Tset.Nonempty := ⟨tstar, htstar_memT⟩
  have hTbdd : BddBelow Tset := ⟨a1, fun r hr => hr.1.1⟩
  let t1 : ℝ := sInf Tset
  have ht1_mem : t1 ∈ Tset := hTclosed.csInf_mem hTne hTbdd
  have ht1_ge_a1 : a1 ≤ t1 := ht1_mem.1.1
  have ht1_le_tstar : t1 ≤ tstar := ht1_mem.1.2
  obtain ⟨y, hy_bb', hDωt1y⟩ := ht1_mem.2
  have ha1_lt_t1 : a1 < t1 := by
    rcases lt_or_eq_of_le ht1_ge_a1 with hlt | heq
    · exact hlt
    · exfalso
      have hDωa1_y : D (ω a1) y = 0 := by rw [← heq] at hDωt1y; exact hDωt1y
      have hDcy : D c y = 0 :=
        D_eq_of_triangle_zero h (D_symm_zero h hDc) hDωa1_y
      have hcd_cy : codingDist e c y = 0 :=
        h.codingDist_eq_zero hDcy (by rw [hzc]; linarith) hc_skeletal
      have hcd_cy_val := (codingDist_eq_zero_iff).1 hcd_cy
      have hey_ec : e y = e c := hcd_cy_val.2.trans hcd_cy_val.1.symm
      have hge := he_ge_m_bb' y hy_bb'
      rw [hey_ec] at hge
      linarith
  have ht1_memT : t1 ∈ Icc 0 (z s) :=
    ⟨le_trans ha1_pos.le ht1_ge_a1, le_trans ht1_le_tstar htstar_lt.le⟩
  have ht1_pos : 0 < t1 := lt_of_lt_of_le ha1_pos ht1_ge_a1
  have hzt1 : z (ω t1) = t1 := hω.label_eq h ht1_memT
  have hzy : z y = t1 := (label_eq_of_Dzero h hDωt1y).symm.trans hzt1
  have hno_rep_mid : ∀ r ∈ Ioo a1 t1, ∀ x ∈ Icc b b', D (ω r) x ≠ 0 := by
    intro r hr x hx hD
    have hrT : r ∈ Tset :=
      ⟨⟨hr.1.le, le_trans hr.2.le ht1_le_tstar⟩, x, hx, hD⟩
    have hle : t1 ≤ r := csInf_le hTbdd hrT
    exact (not_lt_of_ge hle) hr.2
  have hω_lt_b_mid : ∀ r ∈ Ioo a1 t1, ω r < b := by
    intro r hr
    have hr_Ioc : r ∈ Ioc a1 tstar :=
      ⟨hr.1, le_trans hr.2.le ht1_le_tstar⟩
    have hωs : ω r < s := hside r hr_Ioc (ω r) (h.self _)
    have hnot_bb' : ω r ∉ Icc b b' := fun hmem =>
      hno_rep_mid r hr (ω r) hmem (h.self _)
    by_contra hnot
    have hb_le : b ≤ ω r := le_of_not_gt hnot
    exact hnot_bb' ⟨hb_le, le_trans hωs.le hb'_ge_s⟩
  let yseq : ℕ → ℝ := fun k => t1 - (t1 - a1) / ((k : ℝ) + 2)
  have hgap : 0 < t1 - a1 := sub_pos.mpr ha1_lt_t1
  have hyseq_Ioo : ∀ k, yseq k ∈ Ioo a1 t1 := by
    intro k
    have hden_pos : 0 < (k : ℝ) + 2 := by positivity
    have hden_gt : (1 : ℝ) < (k : ℝ) + 2 := by
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    have hdiv_pos : 0 < (t1 - a1) / ((k : ℝ) + 2) := div_pos hgap hden_pos
    have hdiv_lt : (t1 - a1) / ((k : ℝ) + 2) < t1 - a1 := div_lt_self hgap hden_gt
    constructor <;> dsimp [yseq] <;> linarith
  have hyseq_tend : Tendsto yseq atTop (𝓝 t1) := by
    have hdiv : Tendsto (fun k : ℕ => (t1 - a1) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
      have h := tendsto_one_div_add_two.const_mul (t1 - a1)
      simpa [div_eq_mul_inv, mul_comm] using h
    have h := (tendsto_const_nhds (x := t1)).sub hdiv
    simpa [yseq] using h
  have hyseq_memT : ∀ k, yseq k ∈ Icc 0 (z s) := by
    intro k
    have hk := hyseq_Ioo k
    have ht1_lt_zs : t1 < z s := lt_of_le_of_lt ht1_le_tstar htstar_lt
    exact ⟨le_of_lt (lt_trans ha1_pos hk.1), le_of_lt (lt_trans hk.2 ht1_lt_zs)⟩
  have hyseq_le_b : ∀ k, ω (yseq k) ≤ b := fun k =>
    (hω_lt_b_mid (yseq k) (hyseq_Ioo k)).le
  obtain ⟨y', hy'I, hy'D⟩ := radial_cluster_eq h hω ht1_memT hyseq_memT
    hyseq_tend (isClosed_Icc (a := (0 : I)) (b := b))
    (fun k => ⟨bot_le, hyseq_le_b k⟩)
  have hy'_le_b : y' ≤ b := hy'I.2
  have hy'_le_y : y' ≤ y := le_trans hy'_le_b hy_bb'.1
  have hDy'y : D y' y = 0 := by
    have htri := h.triangle y' (ω t1) y
    rw [hy'D, hDωt1y, add_zero] at htri
    exact le_antisymm htri (D_nonneg h y' y)
  have hcd_yy'_ne : codingDist e y y' ≠ 0 := by
    intro hcd
    have hcd_val := (codingDist_eq_zero_iff).1 hcd
    have hb_mem : b ∈ Set.uIcc y' y := by
      rw [Set.mem_uIcc]
      exact Or.inl ⟨hy'_le_b, hy_bb'.1⟩
    have hmin_le_m : intervalMin e y' y ≤ m := by
      have hle := intervalMin_le e y' y hb_mem
      rwa [he_b] at hle
    have hey_le_m : e y ≤ m := by
      have hmin_eq : intervalMin e y' y = e y := by
        rw [intervalMin_comm, ← hcd_val.1]
      rw [← hmin_eq]
      exact hmin_le_m
    have hm_le_ey : m ≤ e y := he_ge_m_bb' y hy_bb'
    have hey_m : e y = m := le_antisymm hey_le_m hm_le_ey
    have hy'_e : e y' = m := by
      rw [hcd_val.2, ← hcd_val.1, hey_m]
    have hy_b'_code : codingDist e y b' = 0 := by
      rw [codingDist_eq_zero_iff]
      have hle_min : intervalMin e y b' = m := by
        apply le_antisymm
        · rw [← hey_m]
          exact intervalMin_le_left e y b'
        · apply le_intervalMin
          intro u hu
          rw [Set.uIcc_of_le hy_bb'.2] at hu
          exact he_ge_m_bb' u ⟨le_trans hy_bb'.1 hu.1, hu.2⟩
      constructor
      · rw [hey_m, hle_min]
      · rw [he_b', hle_min]
    have hDωt1_b' : D (ω t1) b' = 0 :=
      D_eq_of_triangle_zero h hDωt1y (D_eq_zero_of_codingDist h hy_b'_code)
    have hb'_lt_s : b' < s :=
      hside t1 ⟨ha1_lt_t1, ht1_le_tstar⟩ b' hDωt1_b'
    exact (not_lt_of_ge hb'_ge_s) hb'_lt_s
  have happrox_yy' : z y' = z y ∧ z y' = intervalMin z y' y := by
    rcases (h.eq_zero_iff y' y).1 hDy'y with hcd | hap
    · exfalso
      apply hcd_yy'_ne
      rwa [codingDist_comm]
    · exact hap
  have hy'_ne_y : y' ≠ y := by
    intro heq
    apply hcd_yy'_ne
    rw [heq, codingDist_eq_zero_iff]
    simp
  have hDy_y' : D y y' = 0 := D_symm_zero h hDy'y
  have hy_approx : z y = intervalMin z y y' := by
    rcases (h.eq_zero_iff y y').1 hDy_y' with hcd | hap
    · exact (hcd_yy'_ne hcd).elim
    · exact hap.2
  -- Construct the radial geodesic `ψ` to `y` through `c` and the segment of `ω`.
  have hω_res : IsRadialGeodesic z D (ω t1) ω := hω.restrict h ht1_memT
  have hyz' : z y = z (ω t1) := hzy.trans hzt1.symm
  let ωY : ℝ → I := fun r => if r = t1 then y else ω r
  have hωY_rad : IsRadialGeodesic z D y ωY := by
    have hDωt1y' : D (ω (z (ω t1))) y = 0 := by simpa [hzt1] using hDωt1y
    have hres := isRadialGeodesic_replace_endpoint h hω_res hyz' hDωt1y'
    simpa [ωY, hzt1] using hres
  have hφc : IsRadialGeodesic z D c (ancestorTime z c) :=
    h.isRadialGeodesic_ancestorTime c
  have hφc_a1 : ancestorTime z c a1 = c := ancestorTime_eq_self (by rw [hzc])
  have hx1 : a1 ∈ Icc 0 (z c) := by rw [hzc]; exact ⟨ha1_pos.le, le_rfl⟩
  have hx2 : a1 ∈ Icc 0 (z y) := by
    rw [hzy]
    exact ⟨ha1_pos.le, ha1_lt_t1.le⟩
  have heq_concat : D (ancestorTime z c a1) (ωY a1) = 0 := by
    rw [hφc_a1]
    have hωYa1 : ωY a1 = ω a1 := by
      have : a1 ≠ t1 := ne_of_lt ha1_lt_t1
      simp [ωY, this]
    rw [hωYa1]
    exact D_symm_zero h hDc
  have hconcat := IsRadialGeodesic.concat h hφc hωY_rad hx1 hx2 heq_concat
  let ψ0 : ℝ → I := fun r => if r < a1 then ancestorTime z c r else ωY r
  have hψ0_rad : IsRadialGeodesic z D y ψ0 := by simpa [ψ0] using hconcat
  have hψ0_a1 : ψ0 a1 = ω a1 := by
    have hωYa1 : ωY a1 = ω a1 := by
      have : a1 ≠ t1 := ne_of_lt ha1_lt_t1
      simp [ωY, this]
    simp [ψ0, hωYa1]
  let ψ : ℝ → I := fun r => if r = a1 then c else ψ0 r
  have hψ_rad : IsRadialGeodesic z D y ψ := by
    have hzc_ψ0 : z c = z (ψ0 a1) := by rw [hψ0_a1, hzc, hza1]
    have hDc_ψ0 : D c (ψ0 a1) = 0 := by
      rw [hψ0_a1]
      exact D_symm_zero h hDc
    have hres := isRadialGeodesic_replace_point h hψ0_rad hx2 hzc_ψ0 hDc_ψ0
    simpa [ψ] using hres
  have hψ_le : ∀ r ∈ Icc 0 (z y), ψ r ≤ y := by
    intro r hr
    by_cases hra1 : r = a1
    · have hψr : ψ r = c := by simp [ψ, hra1]
      rw [hψr]
      exact le_trans hc_lt_b.le hy_bb'.1
    · have hψr : ψ r = ψ0 r := by simp [ψ, hra1]
      rw [hψr]
      by_cases hra1lt : r < a1
      · have hψ0r : ψ0 r = ancestorTime z c r := by simp [ψ0, hra1lt]
        rw [hψ0r]
        exact le_trans (ancestorTime_le z c r) (le_trans hc_lt_b.le hy_bb'.1)
      · have ha1_le_r : a1 ≤ r := le_of_not_gt hra1lt
        have hr_t1 : r ≤ t1 := by
          have h := hr.2
          rwa [hzy] at h
        by_cases hrt1 : r < t1
        · have ha1_lt_r : a1 < r := lt_of_le_of_ne ha1_le_r (Ne.symm hra1)
          have hωr : ωY r = ω r := by
            have : r ≠ t1 := ne_of_lt hrt1
            simp [ωY, this]
          have hψ0r : ψ0 r = ω r := by
            have hnotlt : ¬ r < a1 := not_lt_of_ge ha1_le_r
            simp [ψ0, hnotlt, hωr]
          rw [hψ0r]
          exact le_trans (hω_lt_b_mid r ⟨ha1_lt_r, hrt1⟩).le hy_bb'.1
        · have hrt1eq : r = t1 := le_antisymm hr_t1 (le_of_not_gt hrt1)
          have hψ0r : ψ0 r = y := by
            rw [hrt1eq]
            have hnotlt1 : ¬ t1 < a1 := not_lt_of_ge ha1_lt_t1.le
            simp [ψ0, ωY, hnotlt1]
          rw [hψ0r]
  have hs_y : ∀ x < y, codingDist e x y ≠ 0 := by
    intro x hxy hcd
    have hcd_symm : codingDist e y x = 0 := by rwa [codingDist_comm]
    rcases h.eq_zero_or_eq_one y x y' (ne_of_lt hxy) hy'_ne_y hcd_symm
      happrox_yy'.1.symm hy_approx with h0 | h1
    · rw [h0, hz0] at hzy
      linarith
    · rw [h1, hz1] at hzy
      linarith
  have hleft_y : IsLeftSimple z D y := h.isLeftSimple_of_dense hQ hleft hs_y
  have ha1_mem_y : a1 ∈ Icc 0 (z y) := hx2
  have hres := hleft_y ψ hψ_rad hψ_le a1 ha1_mem_y
  have hψa1 : ψ a1 = c := by simp [ψ]
  have hDc_phi : D c (ancestorTime z y a1) = 0 := by simpa [hψa1] using hres
  have hskel_phi : IsSkeletonTime e (ancestorTime z y a1) := by
    have := (h.isSkeletonTime_congr (s := c) (t := ancestorTime z y a1)
      hDc_phi (by rw [hzc]; linarith)).1 hc_skeletal
    exact this
  have hnot := h.not_isSkeletonTime_ancestorTime (s := y) (t := a1) ha1_pos
    (by rw [hzy]; exact ha1_lt_t1)
  exact hnot hskel_phi

private lemma symm_image_uIcc (s t : I) :
    unitInterval.symm '' Set.uIcc s t =
      Set.uIcc (unitInterval.symm s) (unitInterval.symm t) := by
  apply Set.Subset.antisymm
  · rintro x ⟨u, hu, rfl⟩
    rw [Set.mem_uIcc] at hu ⊢
    rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · right
      exact ⟨unitInterval.symm_le_symm.2 h2, unitInterval.symm_le_symm.2 h1⟩
    · left
      exact ⟨unitInterval.symm_le_symm.2 h2, unitInterval.symm_le_symm.2 h1⟩
  · intro x hx
    refine ⟨unitInterval.symm x, ?_, by simp⟩
    rw [Set.mem_uIcc] at hx ⊢
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · right
      have hx_le_s : unitInterval.symm x ≤ s := by
        simpa using (unitInterval.symm_le_symm (i := x) (j := unitInterval.symm s)).2 h1
      have ht_le_x : t ≤ unitInterval.symm x := by
        simpa using (unitInterval.symm_le_symm (i := unitInterval.symm t) (j := x)).2 h2
      exact ⟨ht_le_x, hx_le_s⟩
    · left
      have hx_le_t : unitInterval.symm x ≤ t := by
        simpa using (unitInterval.symm_le_symm (i := x) (j := unitInterval.symm t)).2 h1
      have hs_le_x : s ≤ unitInterval.symm x := by
        simpa using (unitInterval.symm_le_symm (i := unitInterval.symm s) (j := x)).2 h2
      exact ⟨hs_le_x, hx_le_t⟩

private lemma intervalMin_reflect (g : C(I, ℝ)) (s t : I) :
    intervalMin (reflectPath g) s t =
      intervalMin g (unitInterval.symm s) (unitInterval.symm t) := by
  have h : reflectPath g '' Set.uIcc s t =
      g '' Set.uIcc (unitInterval.symm s) (unitInterval.symm t) := by
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨unitInterval.symm u, ?_, rfl⟩
      have hmem : unitInterval.symm u ∈ unitInterval.symm '' Set.uIcc s t := ⟨u, hu, rfl⟩
      rwa [symm_image_uIcc] at hmem
    · rintro ⟨v, hv, rfl⟩
      have hmem : v ∈ unitInterval.symm '' Set.uIcc s t := by
        rw [symm_image_uIcc]
        exact hv
      obtain ⟨u, hu, rfl⟩ := hmem
      exact ⟨u, hu, rfl⟩
  dsimp only [intervalMin]
  rw [h]

private lemma codingDist_reflect (g : C(I, ℝ)) (s t : I) :
    codingDist (reflectPath g) s t =
      codingDist g (unitInterval.symm s) (unitInterval.symm t) := by
  dsimp only [codingDist]
  rw [intervalMin_reflect]
  rfl

private lemma abs_D_radial_ancestor_sub_le {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) {s : I} {ω : ℝ → I} (hω : IsRadialGeodesic z D s ω)
    {r t : ℝ} (hr : r ∈ Icc 0 (z s)) (ht : t ∈ Icc 0 (z s)) :
    |D (ω r) (ancestorTime z s r) - D (ω t) (ancestorTime z s t)| ≤ 2 * |t - r| := by
  let φ := ancestorTime z s
  have hφ : IsRadialGeodesic z D s φ := h.isRadialGeodesic_ancestorTime s
  have h1 : D (ω r) (φ r) ≤ D (ω t) (φ t) + 2 * |t - r| := by
    have htri1 := h.triangle (ω r) (ω t) (φ r)
    have htri2 := h.triangle (ω t) (φ t) (φ r)
    have hdω : D (ω r) (ω t) = |t - r| := hω.2.2 r hr t ht
    have hdφ : D (φ t) (φ r) = |t - r| := by
      have := hφ.2.2 t ht r hr
      simpa [abs_sub_comm, φ] using this
    linarith
  have h2 : D (ω t) (φ t) ≤ D (ω r) (φ r) + 2 * |t - r| := by
    have htri1 := h.triangle (ω t) (ω r) (φ t)
    have htri2 := h.triangle (ω r) (φ r) (φ t)
    have hdω : D (ω t) (ω r) = |t - r| := by
      have := hω.2.2 t ht r hr
      simpa [abs_sub_comm] using this
    have hdφ : D (φ r) (φ t) = |t - r| := hφ.2.2 r hr t ht
    linarith
  rw [abs_le]
  constructor <;> linarith

/-- A radial geodesic does not meet the ancestral line of its end `s`, except at its ends. -/
theorem IsPositiveCode.ne_zero_of_codingDist {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) {Q : Set I} (hQ : Dense Q)
    (hleft : ∀ q ∈ Q, IsLeftSimple z D q) (hright : ∀ q ∈ Q, IsRightSimple z D q)
    {s : I} {ω : ℝ → I} (hω : IsRadialGeodesic z D s ω) {t : ℝ}
    (ht : t ∈ Ioo 0 (z s)) {c c' : I} (hcs : c ≤ s) (hsc : s ≤ c')
    (hcode : codingDist e c c' = 0) : D (ω t) c ≠ 0 := by
  intro hDωc
  let T : ℝ := z s
  have hmem_t : t ∈ Icc 0 (z s) := ⟨ht.1.le, ht.2.le⟩
  have hzω : z (ω t) = t := hω.label_eq h hmem_t
  have hzc : z c = t := (label_eq_of_Dzero h hDωc).symm.trans hzω
  have hzc' : z c' = t := by
    rw [← label_eq_of_codingDist h hcode, hzc]
  have htlt_zs : t < z s := ht.2
  have hc_lt_s : c < s := by
    rcases lt_or_eq_of_le hcs with hlt | heq
    · exact hlt
    · exfalso
      rw [heq] at hzc
      linarith
  have hs_lt_c' : s < c' := by
    rcases lt_or_eq_of_le hsc with hlt | heq
    · exact hlt
    · exfalso
      rw [← heq] at hzc'
      linarith
  have hcc_lt : c < c' := lt_trans hc_lt_s hs_lt_c'
  have hc_skeletal : IsSkeletonTime e c :=
    ⟨c', (ne_of_lt hcc_lt).symm, hcode⟩
  let K : Set ℝ := {r : ℝ | r ∈ Icc 0 (z s) ∧
    (∃ x ∈ Icc (0 : I) s, D (ω r) x = 0) ∧
      (∃ y ∈ Icc s (1 : I), D (ω r) y = 0)}
  have hCAclosed : IsClosed {r : ℝ | r ∈ Icc 0 (z s) ∧
      ∃ x ∈ Icc (0 : I) s, D (ω r) x = 0} :=
    isClosed_meet h hω (isClosed_Icc) le_rfl le_rfl
  have hCBclosed : IsClosed {r : ℝ | r ∈ Icc 0 (z s) ∧
      ∃ y ∈ Icc s (1 : I), D (ω r) y = 0} :=
    isClosed_meet h hω (isClosed_Icc) le_rfl le_rfl
  have hKclosed : IsClosed K := by
    convert hCAclosed.inter hCBclosed using 1
    ext r
    simp [K, and_assoc]
  have hD_c_c' : D c c' = 0 := D_eq_zero_of_codingDist h hcode
  have hDωc' : D (ω t) c' = 0 := D_eq_of_triangle_zero h hDωc hD_c_c'
  have ht_memK : t ∈ K := by
    refine ⟨hmem_t, ⟨c, ⟨bot_le, hcs⟩, hDωc⟩, ⟨c', ⟨hsc, c'.2.2⟩, hDωc'⟩⟩
  have hK_prop : ∀ r ∈ K, (∃ x ∈ Icc (0 : I) s, ∃ y ∈ Icc s (1 : I),
      D (ω r) x = 0 ∧ D (ω r) y = 0 ∧ codingDist e x y = 0) ∨
      D (ω r) (ancestorTime z s r) = 0 := by
    intro r hr
    rcases hr with ⟨hrT, ⟨x, hx, hDx⟩, ⟨y, hy, hDy⟩⟩
    have hDxy : D x y = 0 := by
      have htri := h.triangle x (ω r) y
      rw [h.symm x (ω r), hDx, hDy, zero_add] at htri
      exact le_antisymm htri (D_nonneg h x y)
    rcases (h.eq_zero_iff x y).1 hDxy with hcd | hap
    · exact Or.inl ⟨x, hx, y, hy, hDx, hDy, hcd⟩
    · right
      have hlr : z (ω r) = r := hω.label_eq h hrT
      have hzx : z x = r := (label_eq_of_Dzero h hDx).symm.trans hlr
      have hx_s_min : z x = intervalMin z s x := by
        apply le_antisymm
        · apply le_intervalMin
          intro u hu
          rw [Set.mem_uIcc] at hu
          rcases hu with ⟨hsu, hux⟩ | ⟨hxu, hus⟩
          · have hux_eq : u = x := le_antisymm hux (le_trans hx.2 hsu)
            rw [hux_eq]
          · have humem : u ∈ Set.uIcc x y := by
              rw [Set.mem_uIcc]
              exact Or.inl ⟨hxu, le_trans hus hy.1⟩
            have hle := intervalMin_le z x y humem
            rwa [← hap.2] at hle
        · exact intervalMin_le_right z s x
      have hDφx : D (ancestorTime z s (z x)) x = 0 :=
        h.ancestorTime_eq_zero hx_s_min
      have hDφx' : D (ancestorTime z s r) x = 0 := by simpa [hzx] using hDφx
      exact D_eq_of_triangle_zero h hDx (D_symm_zero h hDφx')
  have hφt_not_skel : ¬ IsSkeletonTime e (ancestorTime z s t) :=
    h.not_isSkeletonTime_ancestorTime ht.1 ht.2
  have hne_phi_t : D (ω t) (ancestorTime z s t) ≠ 0 := by
    intro hzero
    have hDct : D c (ancestorTime z s t) = 0 :=
      D_eq_of_triangle_zero h (D_symm_zero h hDωc) hzero
    have hskel : IsSkeletonTime e (ancestorTime z s t) :=
      (h.isSkeletonTime_congr (s := c) (t := ancestorTime z s t)
        hDct (by rw [hzc]; exact ht.1)).1 hc_skeletal
    exact hφt_not_skel hskel
  let v : ℝ := D (ω t) (ancestorTime z s t)
  let η : ℝ := min (|v| / 4) ((T - t) / 2)
  have hv_pos : 0 < |v| := abs_pos.mpr hne_phi_t
  have hη_pos : 0 < η := lt_min (by linarith) (half_pos (sub_pos.mpr (by simpa [T] using ht.2)))
  have hT_t_pos : 0 < T - t := by simpa [T] using sub_pos.mpr ht.2
  have hphi_ne_on : ∀ r ∈ Icc t (t + η), D (ω r) (ancestorTime z s r) ≠ 0 := by
    intro r hr hzero
    have hη_le_T : η ≤ (T - t) / 2 := min_le_right _ _
    have hrT : r ∈ Icc 0 (z s) := by
      refine ⟨le_trans ht.1.le hr.1, ?_⟩
      have hTdef : T = z s := rfl
      rw [← hTdef]
      linarith [hr.2]
    have hbound := abs_D_radial_ancestor_sub_le h hω hrT hmem_t
    have hr_sub : r - t ≤ η := by linarith [hr.2]
    have hη1 : η ≤ |v| / 4 := min_le_left _ _
    have habs : |t - r| = r - t := by
      rw [abs_of_nonpos (by linarith [hr.1] : t - r ≤ 0)]
      ring
    have hbound' : |v| ≤ 2 * (r - t) := by
      have hzero' : D (ω r) (ancestorTime z s r) = 0 := hzero
      simpa [v, hzero', habs] using hbound
    have hle1 : 2 * (r - t) ≤ 2 * η := by linarith [hr_sub]
    have hle2 : 2 * η ≤ |v| / 2 := by linarith [hη1]
    linarith [hbound', hle1, hle2]
  have ht_lt_tη : t < t + η := by linarith
  have htη_le_T : t + η ≤ z s := by
    have hη_le_T : η ≤ (T - t) / 2 := min_le_right _ _
    have hTdef : T = z s := rfl
    rw [← hTdef]
    linarith
  obtain ⟨tstar, htstar_Icc, htstar_nskel⟩ :=
    IsRadialGeodesic.exists_not_isSkeletonTime h hω ht.1.le ht_lt_tη htη_le_T
  have htstar_lt_T : tstar < T := by
    have hη_le_T : η ≤ (T - t) / 2 := min_le_right _ _
    have hTdef : T = z s := rfl
    rw [hTdef]
    have hlt_def : ht.2 = (by simpa [T] using ht.2) := rfl
    linarith [htstar_Icc.2, ht.2]
  have htstar_lt_zs : tstar < z s := by simpa [T] using htstar_lt_T
  have htstar_memT : tstar ∈ Icc 0 (z s) :=
    ⟨le_trans ht.1.le htstar_Icc.1, htstar_lt_zs.le⟩
  have hnotK_tstar : tstar ∉ K := by
    intro hKt
    rcases hK_prop tstar hKt with hcdpair | hDphi
    · rcases hcdpair with ⟨x, hx, y, hy, hDx, hDy, hcd⟩
      by_cases hxy : x = y
      · subst y
        have hxs_eq : x = s := le_antisymm hx.2 hy.1
        subst x
        have hDas : D (ω tstar) s = 0 := hDx
        have hzt : z (ω tstar) = z s := label_eq_of_Dzero h hDas
        have hlt : z (ω tstar) = tstar := hω.label_eq h htstar_memT
        have : tstar = z s := by
          rw [← hlt]
          exact hzt
        exact (ne_of_lt htstar_lt_zs) this
      · have hx_skel : IsSkeletonTime e x := ⟨y, Ne.symm hxy, hcd⟩
        have hzpos : 0 < z (ω tstar) := by
          rw [hω.label_eq h htstar_memT]
          linarith [ht.1, htstar_Icc.1]
        have hskel := (h.isSkeletonTime_congr (s := ω tstar) (t := x) hDx hzpos).mpr hx_skel
        exact htstar_nskel hskel
    · exact hphi_ne_on tstar htstar_Icc hDphi
  let Kint : Set ℝ := K ∩ Icc t tstar
  have hKintClosed : IsClosed Kint := hKclosed.inter isClosed_Icc
  have hKintNe : Kint.Nonempty :=
    ⟨t, ht_memK, ⟨le_rfl, htstar_Icc.1⟩⟩
  have hKintBdd : BddAbove Kint := ⟨tstar, fun r hr => hr.2.2⟩
  let a1 : ℝ := sSup Kint
  have ha1_mem : a1 ∈ Kint := hKintClosed.csSup_mem hKintNe hKintBdd
  have ha1_memK : a1 ∈ K := ha1_mem.1
  have ht_le_a1 : t ≤ a1 := ha1_mem.2.1
  have ha1_le_tstar : a1 ≤ tstar := ha1_mem.2.2
  have ha1_pos : 0 < a1 := lt_of_lt_of_le ht.1 ht_le_a1
  have ha1_lt_tstar : a1 < tstar := by
    rcases lt_or_eq_of_le ha1_le_tstar with hlt | heq
    · exact hlt
    · exfalso
      apply hnotK_tstar
      rw [← heq]
      exact ha1_memK
  have ha1_lt_T : a1 < T := lt_of_le_of_lt ha1_le_tstar htstar_lt_T
  have ha1_lt_zs : a1 < z s := by simpa [T] using ha1_lt_T
  have ha1_memT : a1 ∈ Icc 0 (z s) :=
    ⟨ha1_pos.le, ha1_lt_zs.le⟩
  let CA : Set ℝ := {r : ℝ | r ∈ Icc 0 (z s) ∧
      ∃ x ∈ Icc (0 : I) s, D (ω r) x = 0}
  let CB : Set ℝ := {r : ℝ | r ∈ Icc 0 (z s) ∧
      ∃ y ∈ Icc s (1 : I), D (ω r) y = 0}
  have hcover : Ioc a1 tstar ⊆ CA ∪ CB := by
    intro r hr
    have hrT : r ∈ Icc 0 (z s) :=
      ⟨le_trans ha1_pos.le hr.1.le, le_trans hr.2 htstar_lt_zs.le⟩
    by_cases hle : ω r ≤ s
    · left
      exact ⟨hrT, ω r, ⟨bot_le, hle⟩, h.self (ω r)⟩
    · right
      have hge : s ≤ ω r := le_of_not_ge hle
      exact ⟨hrT, ω r, ⟨hge, (ω r).2.2⟩, h.self (ω r)⟩
  have hside_from_Bempty : ¬ ((Ioc a1 tstar) ∩ CB).Nonempty →
      ∀ r ∈ Ioc a1 tstar, ∀ x, D (ω r) x = 0 → x < s := by
    intro hBempty r hr x hDx
    by_contra hnot
    have hge : s ≤ x := le_of_not_gt hnot
    have hrT : r ∈ Icc 0 (z s) :=
      ⟨le_trans ha1_pos.le hr.1.le, le_trans hr.2 htstar_lt_zs.le⟩
    exact hBempty ⟨r, hr, hrT, x, ⟨hge, x.2.2⟩, hDx⟩
  have hside_from_Aempty : ¬ ((Ioc a1 tstar) ∩ CA).Nonempty →
      ∀ r ∈ Ioc a1 tstar, ∀ x, D (ω r) x = 0 → s < x := by
    intro hAempty r hr x hDx
    by_contra hnot
    have hle : x ≤ s := le_of_not_gt hnot
    have hrT : r ∈ Icc 0 (z s) :=
      ⟨le_trans ha1_pos.le hr.1.le, le_trans hr.2 htstar_lt_zs.le⟩
    exact hAempty ⟨r, hr, hrT, x, ⟨bot_le, hle⟩, hDx⟩
  by_cases hAne : ((Ioc a1 tstar) ∩ CA).Nonempty
  · by_cases hBne : ((Ioc a1 tstar) ∩ CB).Nonempty
    · have hinter := isPreconnected_closed_iff.1 (isPreconnected_Ioc (a := a1) (b := tstar))
        CA CB hCAclosed hCBclosed hcover hAne hBne
      rcases hinter with ⟨r, hrIoc, hrCA, hrCB⟩
      have hrK : r ∈ K := ⟨hrCA.1, hrCA.2, hrCB.2⟩
      have hr_le_a1 : r ≤ a1 :=
        le_csSup hKintBdd ⟨hrK, le_trans ht_le_a1 hrIoc.1.le, hrIoc.2⟩
      exact (not_lt_of_ge hr_le_a1) hrIoc.1
    · have hside_lt := hside_from_Bempty hBne
      rcases hK_prop a1 ha1_memK with hpair | hDphi
      · rcases hpair with ⟨x, hx, y, hy, hDx, hDy, hcd⟩
        have hx_lt_s : x < s := by
          rcases lt_or_eq_of_le hx.2 with hlt | heq
          · exact hlt
          · exfalso
            have hDas : D (ω a1) s = 0 := by simpa [heq] using hDx
            have hzt : z (ω a1) = z s := label_eq_of_Dzero h hDas
            have hza : z (ω a1) = a1 := hω.label_eq h ha1_memT
            have : a1 = z s := by rw [← hza]; exact hzt
            exact (ne_of_lt ha1_lt_zs) this
        have hs_lt_y : s < y := by
          rcases lt_or_eq_of_le hy.1 with hlt | heq
          · exact hlt
          · exfalso
            have hDas : D (ω a1) s = 0 := by simpa [← heq] using hDy
            have hzt : z (ω a1) = z s := label_eq_of_Dzero h hDas
            have hza : z (ω a1) = a1 := hω.label_eq h ha1_memT
            have : a1 = z s := by rw [← hza]; exact hzt
            exact (ne_of_lt ha1_lt_zs) this
        exact ne_zero_of_codingDist_of_lt h hQ hleft hω ha1_pos ha1_lt_tstar htstar_lt_zs
          (lt_trans hx_lt_s hs_lt_y) hx.2 hy.1 hcd hDx hside_lt
      · have ha1_in : a1 ∈ Icc t (t + η) :=
          ⟨ht_le_a1, le_trans ha1_le_tstar htstar_Icc.2⟩
        exact hphi_ne_on a1 ha1_in hDphi
  · have hside_gt := hside_from_Aempty hAne
    rcases hK_prop a1 ha1_memK with hpair | hDphi
    · rcases hpair with ⟨x, hx, y, hy, hDx, hDy, hcd⟩
      have hx_lt_s : x < s := by
        rcases lt_or_eq_of_le hx.2 with hlt | heq
        · exact hlt
        · exfalso
          have hDas : D (ω a1) s = 0 := by simpa [heq] using hDx
          have hzt : z (ω a1) = z s := label_eq_of_Dzero h hDas
          have hza : z (ω a1) = a1 := hω.label_eq h ha1_memT
          have : a1 = z s := by rw [← hza]; exact hzt
          exact (ne_of_lt ha1_lt_zs) this
      have hs_lt_y : s < y := by
        rcases lt_or_eq_of_le hy.1 with hlt | heq
        · exact hlt
        · exfalso
          have hDas : D (ω a1) s = 0 := by simpa [← heq] using hDy
          have hzt : z (ω a1) = z s := label_eq_of_Dzero h hDas
          have hza : z (ω a1) = a1 := hω.label_eq h ha1_memT
          have : a1 = z s := by rw [← hza]; exact hzt
          exact (ne_of_lt ha1_lt_zs) this
      let D' : I → I → ℝ := fun a b => D (unitInterval.symm a) (unitInterval.symm b)
      have h' : IsPositiveCode (reflectPath e) (reflectPath z) D' := h.reflect
      have hQ' : Dense (unitInterval.symm '' Q) := by
        have hpre : Dense (unitInterval.symm ⁻¹' Q) :=
            hQ.preimage unitInterval.symmHomeomorph.isOpenMap
        have himg : unitInterval.symm ⁻¹' Q = unitInterval.symm '' Q := by
          ext q
          constructor
          · intro hq
            exact ⟨unitInterval.symm q, hq, unitInterval.symm_symm q⟩
          · rintro ⟨r, hr, rfl⟩
            simpa using hr
        rwa [himg] at hpre
      have hleft' : ∀ q' ∈ unitInterval.symm '' Q, IsLeftSimple (reflectPath z) D' q' := by
        intro q' hq'
        rcases hq' with ⟨q, hqQ, rfl⟩
        exact (h.isRightSimple_iff q).1 (hright q hqQ)
      let ω' : ℝ → I := fun r => unitInterval.symm (ω r)
      have hω' : IsRadialGeodesic (reflectPath z) D' (unitInterval.symm s) ω' := by
        refine ⟨?_, ?_, ?_⟩
        · change D (unitInterval.symm 0) (unitInterval.symm (ω' 0)) = 0
          have h0 : unitInterval.symm (0 : I) = 1 := by simp
          have h1 : unitInterval.symm (ω' 0) = ω 0 := by simp [ω', unitInterval.symm_symm]
          rw [h0, h1]
          have htri := h.triangle 1 0 (ω 0)
          rw [h.symm 1 0, D_zero_one h, hω.1, zero_add] at htri
          exact le_antisymm htri (D_nonneg h 1 (ω 0))
        · have h1 : unitInterval.symm (ω' (reflectPath z (unitInterval.symm s))) = ω (z s) := by
            simp [ω', reflectPath, unitInterval.symm_symm]
          change D (unitInterval.symm (ω' ((reflectPath z) (unitInterval.symm s))))
              (unitInterval.symm (unitInterval.symm s)) = 0
          rw [h1, unitInterval.symm_symm]
          exact hω.2.1
        · intro r hr u hu
          have hrT : r ∈ Icc 0 (z s) := by simpa [reflectPath] using hr
          have huT : u ∈ Icc 0 (z s) := by simpa [reflectPath] using hu
          simpa [D', ω', unitInterval.symm_symm] using hω.2.2 r hrT u huT
      have htstar_lt_ref : tstar < (reflectPath z) (unitInterval.symm s) := by
        simpa [reflectPath] using htstar_lt_zs
      have hcc_lt_ref : unitInterval.symm y < unitInterval.symm x :=
        (unitInterval.symm_lt_symm (i := y) (j := x)).2 (lt_trans hx_lt_s hs_lt_y)
      have hcs_ref : unitInterval.symm y ≤ unitInterval.symm s :=
        (unitInterval.symm_le_symm (i := y) (j := s)).2 hs_lt_y.le
      have hsc_ref : unitInterval.symm s ≤ unitInterval.symm x :=
        (unitInterval.symm_le_symm (i := s) (j := x)).2 hx_lt_s.le
      have hcode_ref : codingDist (reflectPath e) (unitInterval.symm y) (unitInterval.symm x) =
          0 := by
        rw [codingDist_reflect]
        simpa [unitInterval.symm_symm, codingDist_comm] using hcd
      have hDc_ref : D' (ω' a1) (unitInterval.symm y) = 0 := by
        simpa [D', ω', unitInterval.symm_symm] using hDy
      have hside_ref : ∀ r ∈ Ioc a1 tstar, ∀ x', D' (ω' r) x' = 0 → x' < unitInterval.symm s := by
        intro r hr x' hDx'
        have hDx'' : D (ω r) (unitInterval.symm x') = 0 := by
          simpa [D', ω', unitInterval.symm_symm] using hDx'
        have hsx' : s < unitInterval.symm x' := hside_gt r hr (unitInterval.symm x') hDx''
        exact (unitInterval.symm_lt_symm (i := unitInterval.symm s) (j := x')).mp
          (by simpa using hsx')
      exact ne_zero_of_codingDist_of_lt h' hQ' hleft' hω' ha1_pos ha1_lt_tstar htstar_lt_ref
        hcc_lt_ref hcs_ref hsc_ref hcode_ref hDc_ref hside_ref
    · have ha1_in : a1 ∈ Icc t (t + η) :=
        ⟨ht_le_a1, le_trans ha1_le_tstar htstar_Icc.2⟩
      exact hphi_ne_on a1 ha1_in hDphi

private lemma eq_ancestorTime_of_between_left {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) {Q : Set I} (hQ : Dense Q)
    (hleft : ∀ q ∈ Q, IsLeftSimple z D q)
    {s : I} (hs_nonskel : ¬ IsSkeletonTime e s) (_hzs : 0 < z s)
    {ω : ℝ → I} (hω : IsRadialGeodesic z D s ω)
    {t1 t2 : ℝ} (ht1 : 0 ≤ t1) (ht12 : t1 < t2) (ht2 : t2 ≤ z s)
    (hbound1 : D (ω t1) (ancestorTime z s t1) = 0)
    (hbound2 : D (ω t2) (ancestorTime z s t2) = 0)
    (hbelow : ∀ t ∈ Ioo t1 t2, ω t < s) :
    ∀ t ∈ Ioo t1 t2, D (ω t) (ancestorTime z s t) = 0 := by
  have hz0 : z 0 = 0 := zero_eq_zero h
  have hz1 : z 1 = 0 := one_eq_zero h
  have ht2_pos : 0 < t2 := lt_of_le_of_lt ht1 ht12
  have ht2_mem : t2 ∈ Icc 0 (z s) := ⟨ht2_pos.le, ht2⟩
  have ht1_mem : t1 ∈ Icc 0 (z s) := ⟨ht1, le_trans ht12.le ht2⟩
  let y : I := if t2 = z s then s else nextTime z s t2
  have hy_ge_s : s ≤ y := by
    by_cases h2T : t2 = z s
    · simp [y, h2T]
    · simp only [y, h2T]
      exact le_nextTime z s t2
  have hy_gt_s : t2 = z s ∨ s < y := by
    by_cases h2T : t2 = z s
    · exact Or.inl h2T
    · right
      simp only [y, h2T]
      rcases lt_or_eq_of_le (le_nextTime z s t2) with hlt | heq
      · exact hlt
      · exfalso
        have hyz : z (nextTime z s t2) = t2 :=
          apply_nextTime (reflect_zero h) ht2_mem.1 ht2_mem.2
        have : z s = t2 := by rw [heq]; exact hyz
        exact h2T this.symm
  have hy_z : z y = t2 := by
    by_cases h2T : t2 = z s
    · have hy_eq : y = s := by simp [y, h2T]
      rw [hy_eq]
      exact h2T.symm
    · simp only [y, h2T]
      exact apply_nextTime (reflect_zero h) ht2_mem.1 ht2_mem.2
  have hD_phi_y : D (ancestorTime z s t2) y = 0 := by
    by_cases h2T : t2 = z s
    · have hφ : ancestorTime z s t2 = s := ancestorTime_eq_self (by rw [h2T])
      have hy_eq : y = s := by simp [y, h2T]
      rw [hφ, hy_eq]
      exact h.self s
    · set φ2 := ancestorTime z s t2
      have hφ2_le : φ2 ≤ s := ancestorTime_le z s t2
      have hφ2_z : z φ2 = t2 := apply_ancestorTime hz0 ht2_mem.1 ht2_mem.2
      have hy_eq' : y = nextTime z s t2 := by simp [y, h2T]
      have hmin : intervalMin z φ2 y = t2 := by
        apply le_antisymm
        · rw [← hφ2_z]
          exact intervalMin_le_left z φ2 y
        · apply le_intervalMin
          intro u hu
          rw [Set.uIcc_of_le (le_trans hφ2_le hy_ge_s)] at hu
          rcases le_total u s with hus | hsu
          · rcases eq_or_lt_of_le hu.1 with hu_eq | hu_lt
            · rw [← hu_eq, hφ2_z]
            · exact (lt_apply_of_ancestorTime_lt (g := z) (t := s) (r := t2) (v := u)
                (by simpa [φ2] using hu_lt) hus).le
          · by_cases hus_eq : u = s
            · rw [hus_eq]
              exact (lt_of_le_of_ne ht2 h2T).le
            · have hsu_lt : s < u := lt_of_le_of_ne hsu (Ne.symm hus_eq)
              rcases eq_or_lt_of_le hu.2 with huy | hult_y
              · rw [huy]
                exact le_of_eq hy_z.symm
              · exact (lt_apply_of_lt_nextTime (g := z) (q := s) (t := u)
                  (r := t2) hsu_lt (by simpa [hy_eq'] using hult_y)).le
      have hzyφ : z φ2 = z y := hφ2_z.trans hy_z.symm
      have hmin' : z φ2 = intervalMin z φ2 y := hφ2_z.trans hmin.symm
      rw [h.eq_zero_iff]
      right
      exact ⟨hzyφ, hmin'⟩
  have hDωt2_y : D (ω t2) y = 0 :=
    D_eq_of_triangle_zero h hbound2 hD_phi_y
  have hs_y : ∀ x < y, codingDist e x y ≠ 0 := by
    intro x hxy hcd
    by_cases h2T : t2 = z s
    · have hy_eq : y = s := by simp [y, h2T]
      rw [hy_eq] at hxy hcd
      refine hs_nonskel ⟨x, ne_of_lt hxy, ?_⟩
      rwa [codingDist_comm]
    · set φ2 := ancestorTime z s t2
      have hφ2_le : φ2 ≤ s := ancestorTime_le z s t2
      have hy_eq' : y = nextTime z s t2 := by simp [y, h2T]
      have hy_gt : s < y := hy_gt_s.resolve_left h2T
      have hφ2_ne_y : φ2 ≠ y := fun heq => by
        have hle : φ2 ≤ s := hφ2_le
        rw [heq] at hle
        exact (not_lt_of_ge hle) hy_gt
      have hφ2_z : z φ2 = t2 := apply_ancestorTime hz0 ht2_mem.1 ht2_mem.2
      have hmin : intervalMin z φ2 y = t2 := by
        apply le_antisymm
        · rw [← hφ2_z]
          exact intervalMin_le_left z φ2 y
        · apply le_intervalMin
          intro u hu
          rw [Set.uIcc_of_le (le_trans hφ2_le hy_ge_s)] at hu
          rcases le_total u s with hus | hsu
          · rcases eq_or_lt_of_le hu.1 with hu_eq | hu_lt
            · rw [← hu_eq, hφ2_z]
            · exact (lt_apply_of_ancestorTime_lt (g := z) (t := s) (r := t2) (v := u)
                (by simpa [φ2] using hu_lt) hus).le
          · by_cases hus_eq : u = s
            · rw [hus_eq]
              exact (lt_of_le_of_ne ht2 h2T).le
            · have hsu_lt : s < u := lt_of_le_of_ne hsu (Ne.symm hus_eq)
              rcases eq_or_lt_of_le hu.2 with huy | hult_y
              · rw [huy]
                exact le_of_eq hy_z.symm
              · exact (lt_apply_of_lt_nextTime (g := z) (q := s) (t := u)
                  (r := t2) hsu_lt (by simpa [hy_eq'] using hult_y)).le
      have hzyφ : z y = z φ2 := hy_z.trans hφ2_z.symm
      have hmin_y : z y = intervalMin z y φ2 := by
        rw [intervalMin_comm, hmin, hy_z]
      have hcd_symm : codingDist e y x = 0 := by rwa [codingDist_comm]
      rcases h.eq_zero_or_eq_one y x φ2 (ne_of_lt hxy) hφ2_ne_y hcd_symm
        hzyφ hmin_y with h0 | h1
      · rw [h0, hz0] at hy_z
        linarith
      · rw [h1, hz1] at hy_z
        linarith
  have hω_res : IsRadialGeodesic z D (ω t2) ω := hω.restrict h ht2_mem
  have hzt2 : z (ω t2) = t2 := hω.label_eq h ht2_mem
  have hyz' : z y = z (ω t2) := hy_z.trans hzt2.symm
  let ωY : ℝ → I := fun r => if r = t2 then y else ω r
  have hωY_rad : IsRadialGeodesic z D y ωY := by
    have hDωt2y' : D (ω (z (ω t2))) y = 0 := by simpa [hzt2] using hDωt2_y
    have hres := isRadialGeodesic_replace_endpoint h hω_res hyz' hDωt2y'
    simpa [ωY, hzt2] using hres
  have hφs : IsRadialGeodesic z D s (ancestorTime z s) :=
    h.isRadialGeodesic_ancestorTime s
  have hx1 : t1 ∈ Icc 0 (z s) := ht1_mem
  have hx2 : t1 ∈ Icc 0 (z y) := by
    rw [hy_z]
    exact ⟨ht1, ht12.le⟩
  have heq_concat : D (ancestorTime z s t1) (ωY t1) = 0 := by
    have hωYt1 : ωY t1 = ω t1 := by
      have : t1 ≠ t2 := ne_of_lt ht12
      simp [ωY, this]
    rw [hωYt1]
    exact D_symm_zero h hbound1
  have hconcat := IsRadialGeodesic.concat h hφs hωY_rad hx1 hx2 heq_concat
  let ψ0 : ℝ → I := fun r => if r < t1 then ancestorTime z s r else ωY r
  have hψ0_rad : IsRadialGeodesic z D y ψ0 := by simpa [ψ0] using hconcat
  have hψ0_t1 : ψ0 t1 = ω t1 := by
    have hωYt1 : ωY t1 = ω t1 := by
      have : t1 ≠ t2 := ne_of_lt ht12
      simp [ωY, this]
    simp [ψ0, hωYt1]
  let ψ : ℝ → I := fun r => if r = t1 then ancestorTime z s t1 else ψ0 r
  have hψ_rad : IsRadialGeodesic z D y ψ := by
    have hz_eq : z (ancestorTime z s t1) = z (ψ0 t1) := by
      rw [hψ0_t1]
      have hzφ1 : z (ancestorTime z s t1) = t1 :=
        apply_ancestorTime hz0 ht1_mem.1 ht1_mem.2
      have hzω1 : z (ω t1) = t1 := hω.label_eq h ht1_mem
      rw [hzφ1, hzω1]
    have hD_eq : D (ancestorTime z s t1) (ψ0 t1) = 0 := by
      rw [hψ0_t1]
      exact D_symm_zero h hbound1
    have hres := isRadialGeodesic_replace_point h hψ0_rad hx2 hz_eq hD_eq
    simpa [ψ] using hres
  have hψ_le : ∀ r ∈ Icc 0 (z y), ψ r ≤ y := by
    intro r hr
    by_cases hr1 : r = t1
    · have hψr : ψ r = ancestorTime z s t1 := by simp [ψ, hr1]
      rw [hψr]
      exact le_trans (ancestorTime_le z s t1) hy_ge_s
    · have hψr : ψ r = ψ0 r := by simp [ψ, hr1]
      rw [hψr]
      by_cases hlt1 : r < t1
      · have hψ0r : ψ0 r = ancestorTime z s r := by simp [ψ0, hlt1]
        rw [hψ0r]
        exact le_trans (ancestorTime_le z s r) hy_ge_s
      · have ht1_le_r : t1 ≤ r := le_of_not_gt hlt1
        have hψ0r : ψ0 r = ωY r := by
          have hnotlt : ¬ r < t1 := not_lt_of_ge ht1_le_r
          simp [ψ0, hnotlt]
        rw [hψ0r]
        have hr_t2 : r ≤ t2 := by
          have h := hr.2
          rwa [hy_z] at h
        by_cases hrt2 : r < t2
        · have ht1_lt_r : t1 < r := lt_of_le_of_ne ht1_le_r (Ne.symm hr1)
          have hωYr : ωY r = ω r := by
            have : r ≠ t2 := ne_of_lt hrt2
            simp [ωY, this]
          rw [hωYr]
          exact le_trans (hbelow r ⟨ht1_lt_r, hrt2⟩).le hy_ge_s
        · have hrt2eq : r = t2 := le_antisymm hr_t2 (le_of_not_gt hrt2)
          have hωYr : ωY r = y := by simp [ωY, hrt2eq]
          rw [hωYr]
  have hleft_y : IsLeftSimple z D y := h.isLeftSimple_of_dense hQ hleft hs_y
  intro t htIoo
  have ht_y : t ∈ Icc 0 (z y) := by
    rw [hy_z]
    exact ⟨le_trans ht1 htIoo.1.le, htIoo.2.le⟩
  have hres := hleft_y ψ hψ_rad hψ_le t ht_y
  have hψ_t : ψ t = ω t := by
    have hne1 : t ≠ t1 := ne_of_gt htIoo.1
    have hnotlt : ¬ t < t1 := not_lt_of_ge htIoo.1.le
    have hne2 : t ≠ t2 := ne_of_lt htIoo.2
    have hωY : ωY t = ω t := by simp [ωY, hne2]
    simp [ψ, ψ0, hne1, hnotlt, hωY]
  have hDω_phi_y : D (ω t) (ancestorTime z y t) = 0 := by
    simpa [hψ_t] using hres
  have ht_lt_min : t < intervalMin z s y := by
    by_cases h2T : t2 = z s
    · have hy_eq : y = s := by simp [y, h2T]
      rw [hy_eq, intervalMin_self, ← h2T]
      exact htIoo.2
    · have hy_eq' : y = nextTime z s t2 := by simp [y, h2T]
      have hmin_ge : t2 ≤ intervalMin z s y := by
        apply le_intervalMin
        intro u hu
        rw [Set.uIcc_of_le hy_ge_s] at hu
        rcases le_total u s with hus | hsu
        · have hus_eq : u = s := le_antisymm hus hu.1
          rw [hus_eq]
          exact (lt_of_le_of_ne ht2 h2T).le
        · by_cases hus_eq : u = s
          · rw [hus_eq]
            exact (lt_of_le_of_ne ht2 h2T).le
          · have hsu_lt : s < u := lt_of_le_of_ne hsu (Ne.symm hus_eq)
            rcases eq_or_lt_of_le hu.2 with hu_eq_y | hu_lt_y
            · rw [hu_eq_y, hy_z]
            · exact (lt_apply_of_lt_nextTime (g := z) (q := s) (t := u)
                (r := t2) hsu_lt (by simpa [hy_eq'] using hu_lt_y)).le
      exact lt_of_lt_of_le htIoo.2 hmin_ge
  have hanc_eq : ancestorTime z y t = ancestorTime z s t :=
    (ancestorTime_eq_of_lt (g := z) ht_lt_min).symm
  rwa [hanc_eq] at hDω_phi_y

private lemma isSkeletonTime_reflect_iff {e z : C(I, ℝ)} {D : I → I → ℝ}
    (_h : IsPositiveCode e z D) (s : I) :
    IsSkeletonTime (reflectPath e) (unitInterval.symm s) ↔ IsSkeletonTime e s := by
  constructor
  · rintro ⟨t', ht', hcd'⟩
    have hcd : codingDist e s (unitInterval.symm t') = 0 := by
      have := codingDist_reflect e (unitInterval.symm s) t'
      rw [unitInterval.symm_symm] at this
      rw [this] at hcd'
      exact hcd'
    refine ⟨unitInterval.symm t', ?_, hcd⟩
    intro heq
    apply ht'
    have hσ := congrArg unitInterval.symm heq
    simpa [unitInterval.symm_symm] using hσ
  · rintro ⟨t, ht, hcd⟩
    refine ⟨unitInterval.symm t, ?_, ?_⟩
    · intro heq
      apply ht
      have := congrArg unitInterval.symm heq
      simpa [unitInterval.symm_symm] using this
    · have := codingDist_reflect e (unitInterval.symm s) (unitInterval.symm t)
      rw [unitInterval.symm_symm, unitInterval.symm_symm] at this
      rw [this]
      exact hcd

private lemma isRadialGeodesic_reflect {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) {s : I} {ω : ℝ → I} (hω : IsRadialGeodesic z D s ω) :
    IsRadialGeodesic (reflectPath z)
      (fun a b => D (unitInterval.symm a) (unitInterval.symm b))
      (unitInterval.symm s) (fun r => unitInterval.symm (ω r)) := by
  refine ⟨?_, ?_, ?_⟩
  · change D (unitInterval.symm 0) (unitInterval.symm (unitInterval.symm (ω 0))) = 0
    have h0 : unitInterval.symm (0 : I) = 1 := by simp
    have h1 : unitInterval.symm (unitInterval.symm (ω 0)) = ω 0 := unitInterval.symm_symm _
    rw [h0, h1]
    have htri := h.triangle 1 0 (ω 0)
    rw [h.symm 1 0, D_zero_one h, hω.1, zero_add] at htri
    exact le_antisymm htri (D_nonneg h 1 (ω 0))
  · simp only [unitInterval.symm_symm]
    have h1 : (reflectPath z) (unitInterval.symm s) = z s := by simp [reflectPath]
    rw [h1]
    exact hω.2.1
  · intro r hr u hu
    have hrT : r ∈ Icc 0 (z s) := by simpa [reflectPath] using hr
    have huT : u ∈ Icc 0 (z s) := by simpa [reflectPath] using hu
    simpa [unitInterval.symm_symm] using hω.2.2 r hrT u huT

private lemma eq_ancestorTime_of_between_right {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) {Q : Set I} (hQ : Dense Q)
    (hright : ∀ q ∈ Q, IsRightSimple z D q)
    {s : I} (hs_nonskel : ¬ IsSkeletonTime e s) (hzs : 0 < z s)
    {ω : ℝ → I} (hω : IsRadialGeodesic z D s ω)
    {t1 t2 : ℝ} (ht1 : 0 ≤ t1) (ht12 : t1 < t2) (ht2 : t2 ≤ z s)
    (hbound1 : D (ω t1) (ancestorTime z s t1) = 0)
    (hbound2 : D (ω t2) (ancestorTime z s t2) = 0)
    (habove : ∀ t ∈ Ioo t1 t2, s < ω t) :
    ∀ t ∈ Ioo t1 t2, D (ω t) (ancestorTime z s t) = 0 := by
  let D' : I → I → ℝ := fun a b => D (unitInterval.symm a) (unitInterval.symm b)
  have h' : IsPositiveCode (reflectPath e) (reflectPath z) D' := h.reflect
  have hQ' : Dense (unitInterval.symm '' Q) := by
    have hpre : Dense (unitInterval.symm ⁻¹' Q) :=
      hQ.preimage unitInterval.symmHomeomorph.isOpenMap
    have himg : unitInterval.symm ⁻¹' Q = unitInterval.symm '' Q := by
      ext q
      constructor
      · intro hq
        exact ⟨unitInterval.symm q, hq, unitInterval.symm_symm q⟩
      · rintro ⟨r, hr, rfl⟩
        simpa using hr
    rwa [himg] at hpre
  have hleft' : ∀ q' ∈ unitInterval.symm '' Q, IsLeftSimple (reflectPath z) D' q' := by
    intro q' hq'
    rcases hq' with ⟨q, hqQ, rfl⟩
    exact (h.isRightSimple_iff q).1 (hright q hqQ)
  have hs'_nonskel : ¬ IsSkeletonTime (reflectPath e) (unitInterval.symm s) := by
    intro hsk
    exact hs_nonskel ((isSkeletonTime_reflect_iff h s).1 hsk)
  have hzs' : 0 < (reflectPath z) (unitInterval.symm s) := by
    simpa [reflectPath] using hzs
  let ω' : ℝ → I := fun r => unitInterval.symm (ω r)
  have hω' : IsRadialGeodesic (reflectPath z) D' (unitInterval.symm s) ω' :=
    isRadialGeodesic_reflect h hω
  have ht2_ref : t2 ≤ (reflectPath z) (unitInterval.symm s) := by
    simpa [reflectPath] using ht2
  have hbound1' : D' (ω' t1) (ancestorTime (reflectPath z) (unitInterval.symm s) t1) = 0 := by
    have hrefl := D_reflect_ancestorTime_eq h (s := s) (t := t1)
      ⟨ht1, le_trans ht12.le ht2⟩
    have hs := D_eq_of_triangle_zero h hbound1 hrefl
    simpa [D', ω', unitInterval.symm_symm] using hs
  have hbound2' : D' (ω' t2) (ancestorTime (reflectPath z) (unitInterval.symm s) t2) = 0 := by
    have hrefl := D_reflect_ancestorTime_eq h (s := s) (t := t2)
      ⟨lt_of_le_of_lt ht1 ht12 |>.le, ht2⟩
    have hs := D_eq_of_triangle_zero h hbound2 hrefl
    simpa [D', ω', unitInterval.symm_symm] using hs
  have hbelow' : ∀ t ∈ Ioo t1 t2, ω' t < unitInterval.symm s := by
    intro t ht
    exact (unitInterval.symm_lt_symm (i := ω t) (j := s)).2 (habove t ht)
  have hres := eq_ancestorTime_of_between_left h' hQ' hleft' hs'_nonskel hzs'
    hω' ht1 ht12 ht2_ref hbound1' hbound2' hbelow'
  intro t ht
  have hres_t := hres t ht
  have hrefl := D_reflect_ancestorTime_eq h (s := s) (t := t)
    ⟨le_trans ht1 ht.1.le, le_trans ht.2.le ht2⟩
  have hωt : D (ω t) (unitInterval.symm (ancestorTime (reflectPath z) (unitInterval.symm s) t)) =
      0 := by
    have h1 : D (unitInterval.symm (ω' t))
        (unitInterval.symm (ancestorTime (reflectPath z) (unitInterval.symm s) t)) = 0 := by
      simpa [D'] using hres_t
    have hω'eq : unitInterval.symm (ω' t) = ω t := unitInterval.symm_symm (ω t)
    rwa [hω'eq] at h1
  exact D_eq_of_triangle_zero h hωt (D_symm_zero h hrefl)

/-- A radial geodesic to a time that is not on the skeleton is the simple geodesic to that time. -/
theorem IsPositiveCode.eq_ancestorTime_of_not_isSkeletonTime {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) {Q : Set I} (hQ : Dense Q)
    (hleft : ∀ q ∈ Q, IsLeftSimple z D q) (hright : ∀ q ∈ Q, IsRightSimple z D q)
    {s : I} (hs : ¬ IsSkeletonTime e s) {ω : ℝ → I} (hω : IsRadialGeodesic z D s ω)
    {t : ℝ} (ht : t ∈ Icc 0 (z s)) :
    D (ω t) (ancestorTime z s t) = 0 := by
  have hz0 : z 0 = 0 := zero_eq_zero h
  have hz1 : z 1 = 0 := one_eq_zero h
  by_cases hT0 : z s = 0
  · have ht0 : t = 0 := by
      have h1 : t ≤ 0 := by simpa [hT0] using ht.2
      have h2 : 0 ≤ t := ht.1
      linarith
    have hs01 : s = 0 ∨ s = 1 := by
      by_cases hs0 : s = 0
      · exact Or.inl hs0
      · by_cases hs1 : s = 1
        · exact Or.inr hs1
        · exfalso
          have hpos : 0 < z s := h.label_pos s hs0 hs1
          exact (ne_of_gt hpos) hT0
    rcases hs01 with rfl | rfl
    · subst t
      have hφ : ancestorTime z 0 0 = 0 := ancestorTime_eq_self (by rw [hz0])
      rw [hφ]
      exact D_symm_zero h hω.1
    · subst t
      have hφ : ancestorTime z 1 0 = 1 := ancestorTime_eq_self (by rw [hz1])
      rw [hφ]
      have hDω0 : D (ω 0) 0 = 0 := D_symm_zero h hω.1
      have htri := h.triangle (ω 0) 0 1
      rw [hDω0, D_zero_one h, zero_add] at htri
      exact le_antisymm htri (D_nonneg h (ω 0) 1)
  have hzs : 0 < z s := by
    have hle : 0 ≤ z s := label_nonneg h s
    exact lt_of_le_of_ne hle (Ne.symm hT0)
  let F : ℝ → ℝ := fun r => D (ω r) (ancestorTime z s r)
  let B : Set ℝ := {r : ℝ | r ∈ Icc 0 (z s) ∧ F r = 0}
  have hBclosed : IsClosed B := by
    rw [← isSeqClosed_iff_isClosed]
    intro rs r hrs_mem hrs_tend
    have hr_mem : r ∈ Icc 0 (z s) :=
      isClosed_Icc.mem_of_tendsto hrs_tend (Eventually.of_forall fun k => (hrs_mem k).1)
    have hcont := tendsto_D_radial_ancestor h hω hr_mem
    have hrs_within : Tendsto rs atTop (𝓝[Icc 0 (z s)] r) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within rs hrs_tend
        (Eventually.of_forall fun k => (hrs_mem k).1)
    have hF_tend : Tendsto (fun k => F (rs k)) atTop (𝓝 (F r)) :=
      (show Tendsto F (𝓝[Icc 0 (z s)] r) (𝓝 (F r)) from hcont).comp hrs_within
    have hF0 : F r = 0 := by
      have hzero : Tendsto (fun k => F (rs k)) atTop (𝓝 0) := by
        have heq : (fun k => F (rs k)) = fun _ => 0 := by
          funext k
          exact (hrs_mem k).2
        rw [heq]
        exact tendsto_const_nhds
      exact tendsto_nhds_unique hF_tend hzero
    exact ⟨hr_mem, hF0⟩
  have hs0 : s ≠ 0 := by
    intro h0
    subst h0
    rw [hz0] at hzs
    exact lt_irrefl 0 hzs
  have hs1 : s ≠ 1 := by
    intro h1
    subst h1
    rw [hz1] at hzs
    exact lt_irrefl 0 hzs
  have hF0_0 : F 0 = 0 := by
    have hφ_z : z (ancestorTime z s 0) = 0 :=
      apply_ancestorTime hz0 le_rfl hzs.le
    have hφ_lt_one : ancestorTime z s 0 < 1 := by
      have hle : ancestorTime z s 0 ≤ s := ancestorTime_le z s 0
      exact lt_of_le_of_lt hle (lt_of_le_of_ne s.2.2 hs1)
    have hφ0 : ancestorTime z s 0 = 0 := by
      by_contra hne0
      have hpos := h.label_pos (ancestorTime z s 0) hne0 (ne_of_lt hφ_lt_one)
      linarith
    dsimp [F]
    rw [hφ0]
    exact D_symm_zero h hω.1
  have hF0_T : F (z s) = 0 := by
    have hφs : ancestorTime z s (z s) = s := ancestorTime_eq_self le_rfl
    dsimp [F]
    rw [hφs]
    exact hω.2.1
  have h0_memB : (0 : ℝ) ∈ B := ⟨⟨le_rfl, hzs.le⟩, hF0_0⟩
  have hT_memB : (z s) ∈ B := ⟨⟨hzs.le, le_rfl⟩, hF0_T⟩
  by_contra hFt_ne
  have htB : t ∉ B := fun hmem => hFt_ne hmem.2
  let Bleft : Set ℝ := B ∩ Iic t
  let Bright : Set ℝ := B ∩ Ici t
  have hBleftClosed : IsClosed Bleft := hBclosed.inter isClosed_Iic
  have hBrightClosed : IsClosed Bright := hBclosed.inter isClosed_Ici
  have hBleftNe : Bleft.Nonempty := ⟨0, h0_memB, ht.1⟩
  have hBleftBdd : BddAbove Bleft := ⟨t, fun r hr => hr.2⟩
  have hBrightNe : Bright.Nonempty := ⟨z s, hT_memB, ht.2⟩
  have hBrightBdd : BddBelow Bright := ⟨t, fun r hr => hr.2⟩
  let t1 : ℝ := sSup Bleft
  let t2 : ℝ := sInf Bright
  have ht1_mem : t1 ∈ Bleft := hBleftClosed.csSup_mem hBleftNe hBleftBdd
  have ht2_mem : t2 ∈ Bright := hBrightClosed.csInf_mem hBrightNe hBrightBdd
  have ht1_memB : t1 ∈ B := ht1_mem.1
  have ht2_memB : t2 ∈ B := ht2_mem.1
  have ht1_le_t : t1 ≤ t := ht1_mem.2
  have ht_le_t2 : t ≤ t2 := ht2_mem.2
  have ht1_lt_t : t1 < t := by
    rcases lt_or_eq_of_le ht1_le_t with hlt | heq
    · exact hlt
    · exfalso
      apply htB
      rw [← heq]
      exact ht1_memB
  have ht_lt_t2 : t < t2 := by
    rcases lt_or_eq_of_le ht_le_t2 with hlt | heq
    · exact hlt
    · exfalso
      apply htB
      rw [heq]
      exact ht2_memB
  have ht1_memT : t1 ∈ Icc 0 (z s) := ht1_memB.1
  have ht2_memT : t2 ∈ Icc 0 (z s) := ht2_memB.1
  have ht1_nonneg : 0 ≤ t1 := ht1_memT.1
  have ht2_le_T : t2 ≤ z s := ht2_memT.2
  have ht2_pos : 0 < t2 := lt_of_le_of_lt ht.1 ht_lt_t2
  have hnoB_mid : ∀ r ∈ Ioo t1 t2, F r ≠ 0 := by
    intro r hr hFr
    have hr_memT : r ∈ Icc 0 (z s) :=
      ⟨le_trans ht1_nonneg hr.1.le, le_trans hr.2.le ht2_le_T⟩
    have hrB : r ∈ B := ⟨hr_memT, hFr⟩
    have hrt_ne : r ≠ t := by
      intro hrt
      apply htB
      rw [← hrt]
      exact hrB
    rcases lt_or_gt_of_ne hrt_ne with hrt | htr
    · have hmem : r ∈ Bleft := ⟨hrB, hrt.le⟩
      have hle : r ≤ t1 := le_csSup hBleftBdd hmem
      exact (not_lt_of_ge hle) hr.1
    · have hmem : r ∈ Bright := ⟨hrB, htr.le⟩
      have hle : t2 ≤ r := csInf_le hBrightBdd hmem
      exact (not_lt_of_ge hle) hr.2
  have hnoK_mid : ∀ r ∈ Ioo t1 t2, ¬ ((∃ x ∈ Icc (0 : I) s, D (ω r) x = 0) ∧
      (∃ y ∈ Icc s (1 : I), D (ω r) y = 0)) := by
    intro r hr hK
    rcases hK with ⟨⟨x, hx, hDx⟩, ⟨y, hy, hDy⟩⟩
    have hr_IooT : r ∈ Ioo 0 (z s) :=
      ⟨lt_of_le_of_lt ht1_nonneg hr.1, lt_of_lt_of_le hr.2 ht2_le_T⟩
    have hr_memT : r ∈ Icc 0 (z s) := ⟨hr_IooT.1.le, hr_IooT.2.le⟩
    have hDxy : D x y = 0 := by
      have htri := h.triangle x (ω r) y
      rw [h.symm x (ω r), hDx, hDy, zero_add] at htri
      exact le_antisymm htri (D_nonneg h x y)
    rcases (h.eq_zero_iff x y).1 hDxy with hcd | hap
    · exact (h.ne_zero_of_codingDist hQ hleft hright hω hr_IooT hx.2 hy.1 hcd) hDx
    · apply hnoB_mid r hr
      have hlr : z (ω r) = r := hω.label_eq h hr_memT
      have hzx : z x = r := (label_eq_of_Dzero h hDx).symm.trans hlr
      have hx_s_min : z x = intervalMin z s x := by
        apply le_antisymm
        · apply le_intervalMin
          intro u hu
          rw [Set.mem_uIcc] at hu
          rcases hu with ⟨hsu, hux⟩ | ⟨hxu, hus⟩
          · have hux_eq : u = x := le_antisymm hux (le_trans hx.2 hsu)
            rw [hux_eq]
          · have humem : u ∈ Set.uIcc x y := by
              rw [Set.mem_uIcc]
              exact Or.inl ⟨hxu, le_trans hus hy.1⟩
            have hle := intervalMin_le z x y humem
            rwa [← hap.2] at hle
        · exact intervalMin_le_right z s x
      have hDφx : D (ancestorTime z s (z x)) x = 0 :=
        h.ancestorTime_eq_zero hx_s_min
      have hDφx' : D (ancestorTime z s r) x = 0 := by simpa [hzx] using hDφx
      have hDωφ : D (ω r) (ancestorTime z s r) = 0 :=
        D_eq_of_triangle_zero h hDx (D_symm_zero h hDφx')
      simpa [F] using hDωφ
  let CA : Set ℝ := {r : ℝ | r ∈ Icc 0 (z s) ∧
      ∃ x ∈ Icc (0 : I) s, D (ω r) x = 0}
  let CB : Set ℝ := {r : ℝ | r ∈ Icc 0 (z s) ∧
      ∃ y ∈ Icc s (1 : I), D (ω r) y = 0}
  have hCAclosed : IsClosed CA :=
    isClosed_meet h hω (isClosed_Icc) le_rfl le_rfl
  have hCBclosed : IsClosed CB :=
    isClosed_meet h hω (isClosed_Icc) le_rfl le_rfl
  have hcover : Ioo t1 t2 ⊆ CA ∪ CB := by
    intro r hr
    have hr_memT : r ∈ Icc 0 (z s) :=
      ⟨le_trans ht1_nonneg hr.1.le, le_trans hr.2.le ht2_le_T⟩
    by_cases hle : ω r ≤ s
    · left
      exact ⟨hr_memT, ω r, ⟨bot_le, hle⟩, h.self (ω r)⟩
    · right
      have hge : s ≤ ω r := le_of_not_ge hle
      exact ⟨hr_memT, ω r, ⟨hge, (ω r).2.2⟩, h.self (ω r)⟩
  have hA_empty_or_B_empty : ¬ ((Ioo t1 t2) ∩ CA).Nonempty ∨
      ¬ ((Ioo t1 t2) ∩ CB).Nonempty := by
    by_contra hnot
    push Not at hnot
    have hinter := isPreconnected_closed_iff.1 (isPreconnected_Ioo (a := t1) (b := t2))
      CA CB hCAclosed hCBclosed hcover hnot.1 hnot.2
    rcases hinter with ⟨r, hrIoo, hrCA, hrCB⟩
    exact hnoK_mid r hrIoo ⟨hrCA.2, hrCB.2⟩
  have hbound1 : F t1 = 0 := ht1_memB.2
  have hbound2 : F t2 = 0 := ht2_memB.2
  rcases hA_empty_or_B_empty with hAempty | hBempty
  · have habove : ∀ r ∈ Ioo t1 t2, s < ω r := by
      intro r hr
      by_contra hnot
      have hle : ω r ≤ s := le_of_not_gt hnot
      have hr_memT : r ∈ Icc 0 (z s) :=
        ⟨le_trans ht1_nonneg hr.1.le, le_trans hr.2.le ht2_le_T⟩
      exact hAempty ⟨r, hr, hr_memT, ω r, ⟨bot_le, hle⟩, h.self (ω r)⟩
    have hmid := eq_ancestorTime_of_between_right h hQ hright hs hzs hω
      ht1_nonneg (lt_trans ht1_lt_t ht_lt_t2) ht2_le_T hbound1 hbound2 habove
    have ht_mid : t ∈ Ioo t1 t2 := ⟨ht1_lt_t, ht_lt_t2⟩
    exact hFt_ne (by simpa [F] using hmid t ht_mid)
  · have hbelow : ∀ r ∈ Ioo t1 t2, ω r < s := by
      intro r hr
      by_contra hnot
      have hge : s ≤ ω r := le_of_not_gt hnot
      have hr_memT : r ∈ Icc 0 (z s) :=
        ⟨le_trans ht1_nonneg hr.1.le, le_trans hr.2.le ht2_le_T⟩
      exact hBempty ⟨r, hr, hr_memT, ω r, ⟨hge, (ω r).2.2⟩, h.self (ω r)⟩
    have hmid := eq_ancestorTime_of_between_left h hQ hleft hs hzs hω
      ht1_nonneg (lt_trans ht1_lt_t ht_lt_t2) ht2_le_T hbound1 hbound2 hbelow
    have ht_mid : t ∈ Ioo t1 t2 := ⟨ht1_lt_t, ht_lt_t2⟩
    exact hFt_ne (by simpa [F] using hmid t ht_mid)

private lemma dist_le_dist_of_mem_uIcc {a b x : I} (hx : x ∈ Set.uIcc a b) :
    dist x b ≤ dist a b := by
  rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
  rw [Set.mem_uIcc] at hx
  rcases hx with ⟨hab, hxb⟩ | ⟨hba, hbx⟩
  · have hax' : (a : ℝ) ≤ x := hab
    have hxb' : (x : ℝ) ≤ b := hxb
    have hab' : (a : ℝ) ≤ b := le_trans hax' hxb'
    rw [abs_of_nonpos (by linarith : (x : ℝ) - b ≤ 0)]
    rw [abs_of_nonpos (by linarith : (a : ℝ) - b ≤ 0)]
    linarith
  · have hba' : (b : ℝ) ≤ x := hba
    have hbx' : (x : ℝ) ≤ a := hbx
    have hba'' : (b : ℝ) ≤ a := le_trans hba' hbx'
    rw [abs_of_nonneg (by linarith : 0 ≤ (x : ℝ) - b)]
    rw [abs_of_nonneg (by linarith : 0 ≤ (a : ℝ) - b)]
    linarith

private lemma radial_D_endpoint {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) {s : I} {ω : ℝ → I} (hω : IsRadialGeodesic z D s ω)
    {r : ℝ} (hr : r ∈ Icc 0 (z s)) : D (ω r) s = z s - r := by
  have hupper : D (ω r) s ≤ z s - r := by
    have htri := h.triangle (ω r) (ω (z s)) s
    have hd := hω.2.2 r hr (z s) ⟨label_nonneg h s, le_rfl⟩
    rw [abs_of_nonneg (sub_nonneg.mpr hr.2)] at hd
    rw [hd, hω.2.1, add_zero] at htri
    exact htri
  have hlower : z s - r ≤ D (ω r) s := by
    have habs := abs_sub_le h (ω r) s
    have hzω : z (ω r) = r := hω.label_eq h hr
    rw [hzω, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hr.2)] at habs
    exact habs
  exact le_antisymm hupper hlower

/-- **Every radial geodesic is simple**, if the times of a dense set are left and right simple. -/
theorem IsPositiveCode.exists_eq_ancestorTime {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) {Q : Set I} (hQ : Dense Q)
    (hleft : ∀ q ∈ Q, IsLeftSimple z D q) (hright : ∀ q ∈ Q, IsRightSimple z D q)
    {s : I} {ω : ℝ → I} (hω : IsRadialGeodesic z D s ω) :
    ∃ s', D s s' = 0 ∧ ∀ t ∈ Icc 0 (z s), D (ω t) (ancestorTime z s' t) = 0 := by
  have hz0 : z 0 = 0 := zero_eq_zero h
  have hz1 : z 1 = 0 := one_eq_zero h
  by_cases hT0 : z s = 0
  · have hs01 : s = 0 ∨ s = 1 := by
      by_cases hs0 : s = 0
      · exact Or.inl hs0
      · by_cases hs1 : s = 1
        · exact Or.inr hs1
        · exfalso
          have hpos : 0 < z s := h.label_pos s hs0 hs1
          exact (ne_of_gt hpos) hT0
    rcases hs01 with rfl | rfl
    · refine ⟨0, h.self 0, ?_⟩
      intro t ht
      have ht0 : t = 0 := by
        have h1 : t ≤ 0 := by simpa [hz0] using ht.2
        have h2 : 0 ≤ t := ht.1
        linarith
      subst t
      have hφ : ancestorTime z 0 0 = 0 := ancestorTime_eq_self (by rw [hz0])
      rw [hφ]
      exact D_symm_zero h hω.1
    · refine ⟨1, h.self 1, ?_⟩
      intro t ht
      have ht0 : t = 0 := by
        have h1 : t ≤ 0 := by simpa [hz1] using ht.2
        have h2 : 0 ≤ t := ht.1
        linarith
      subst t
      have hφ : ancestorTime z 1 0 = 1 := ancestorTime_eq_self (by rw [hz1])
      rw [hφ]
      have hDω0 : D (ω 0) 0 = 0 := D_symm_zero h hω.1
      have htri := h.triangle (ω 0) 0 1
      rw [hDω0, D_zero_one h, zero_add] at htri
      exact le_antisymm htri (D_nonneg h (ω 0) 1)
  have hzs : 0 < z s := by
    have hle : 0 ≤ z s := label_nonneg h s
    exact lt_of_le_of_ne hle (Ne.symm hT0)
  by_cases hs_nsk : ¬ IsSkeletonTime e s
  · refine ⟨s, h.self s, ?_⟩
    intro t ht
    exact h.eq_ancestorTime_of_not_isSkeletonTime hQ hleft hright hs_nsk hω ht
  · have hs_skel : IsSkeletonTime e s := not_not.mp hs_nsk
    let T : ℝ := z s
    have hTpos : 0 < T := hzs
    let u : ℕ → ℝ := fun k => T - T / ((k : ℝ) + 2)
    have hu_tend : Tendsto u atTop (𝓝 T) := tendsto_approxBelow T
    have hu_mem : ∀ k, u k ∈ Icc (0 : ℝ) T ∧ u k < T := fun k =>
      approxBelow_mem hTpos k
    have hu_pos : ∀ k, 0 < u k := by
      intro k
      have hden_gt : (1 : ℝ) < (k : ℝ) + 2 := by
        have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        linarith
      have hdiv_lt : T / ((k : ℝ) + 2) < T := div_lt_self hTpos hden_gt
      dsimp [u]
      linarith
    have hr_choice : ∀ k : ℕ, ∃ r : ℝ, r ∈ Icc (u k) T ∧ ¬ IsSkeletonTime e (ω r) := by
      intro k
      obtain ⟨r, hr, hns⟩ := IsRadialGeodesic.exists_not_isSkeletonTime
        (e := e) (z := z) (D := D) (s := s) (ω := ω) h hω
        (u := u k) (v := T) (hu_pos k).le (hu_mem k).2 (by simp [T])
      exact ⟨r, hr, hns⟩
    choose r hr_mem hr_nskel using hr_choice
    have hr_tend : Tendsto r atTop (𝓝 T) := by
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le hu_tend tendsto_const_nhds
        (fun k => (hr_mem k).1) (fun k => (hr_mem k).2)
    obtain ⟨s', -, φ, hφ, hs_tend⟩ :=
      (isCompact_univ : IsCompact (Set.univ : Set I)).tendsto_subseq
        (x := fun k => ω (r k)) (fun k => Set.mem_univ _)
    let r' : ℕ → ℝ := fun k => r (φ k)
    have hr'_tend : Tendsto r' atTop (𝓝 T) := hr_tend.comp hφ.tendsto_atTop
    have hr'_memT : ∀ k, r' k ∈ Icc 0 (z s) := by
      intro k
      have h1 : 0 ≤ u (φ k) := (hu_mem (φ k)).1.1
      have h2 : r' k ≤ T := (hr_mem (φ k)).2
      exact ⟨le_trans h1 (hr_mem (φ k)).1, h2⟩
    have hD_s'_tend : Tendsto (fun k => D s (ω (r' k))) atTop (𝓝 0) := by
      have hdist : Tendsto (fun k => D (ω (r' k)) s) atTop (𝓝 0) := by
        have hlin : Tendsto (fun k => T - r' k) atTop (𝓝 0) := by
          have := (tendsto_const_nhds (x := T)).sub hr'_tend
          simpa using this
        refine hlin.congr' ?_
        filter_upwards with k
        exact (by simpa [T] using (radial_D_endpoint h hω (hr'_memT k)).symm)
      refine hdist.congr' ?_
      filter_upwards with k
      exact h.symm (ω (r' k)) s
    have hDs' : D s s' = 0 := by
      have hlim : Tendsto (fun k => D s (ω (r' k))) atTop (𝓝 (D s s')) := by
        have hcont : Continuous fun x : I => D s x :=
          h.continuous.comp (continuous_const.prodMk continuous_id)
        exact (hcont.tendsto s').comp hs_tend
      exact tendsto_nhds_unique hlim hD_s'_tend
    have hzs' : z s' = z s := (label_eq_of_Dzero h hDs').symm
    refine ⟨s', hDs', ?_⟩
    intro t ht
    by_cases htT : t = z s
    · subst t
      have hφs' : ancestorTime z s' (z s) = s' :=
        ancestorTime_eq_self (by rw [hzs'])
      rw [hφs']
      have htri := h.triangle (ω (z s)) s s'
      rw [hω.2.1, hDs', add_zero] at htri
      exact le_antisymm htri (D_nonneg h (ω (z s)) s')
    · have ht_lt_T : t < T := by
        rcases lt_or_eq_of_le (by simpa [T] using ht.2) with hlt | heq
        · exact hlt
        · exact (htT heq).elim
      have ht_nonneg : 0 ≤ t := ht.1
      let mid : ℝ := (z s' + t) / 2
      have hmid_lt : mid < z s' := by
        dsimp [mid]
        rw [hzs']
        have : t < z s := by simpa [T] using ht_lt_T
        linarith
      have ht_lt_mid : t < mid := by
        dsimp [mid]
        rw [hzs']
        have : t < z s := by simpa [T] using ht_lt_T
        linarith
      have hcont_z : ContinuousAt z s' := z.continuous.continuousAt
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont_z (z s' - mid) (sub_pos.mpr hmid_lt)
      have hs_ball : ∀ᶠ k in atTop, dist (ω (r' k)) s' < δ :=
        hs_tend.eventually (Metric.ball_mem_nhds s' hδ)
      obtain ⟨N1, hN1⟩ := eventually_atTop.mp hs_ball
      have hr_gt : ∀ᶠ k in atTop, t < r' k :=
        (tendsto_order.mp hr'_tend).1 t (by simpa [T] using ht_lt_T)
      obtain ⟨N2, hN2⟩ := eventually_atTop.mp hr_gt
      let k : ℕ := max N1 N2
      have hk_ball : dist (ω (r' k)) s' < δ := hN1 k (le_max_left _ _)
      have hk_gt : t < r' k := hN2 k (le_max_right _ _)
      have hk_rad : IsRadialGeodesic z D (ω (r' k)) ω := hω.restrict h (hr'_memT k)
      have hzr'k : z (ω (r' k)) = r' k := hω.label_eq h (hr'_memT k)
      have hk_cor := h.eq_ancestorTime_of_not_isSkeletonTime hQ hleft hright
        (hr_nskel (φ k)) hk_rad (t := t)
        ⟨ht_nonneg, by rw [hzr'k]; exact hk_gt.le⟩
      have ht_lt_min : t < intervalMin z (ω (r' k)) s' := by
        have hmid_le : mid ≤ intervalMin z (ω (r' k)) s' := by
          apply le_intervalMin
          intro x hx
          have hx_ball : dist x s' < δ := by
            have hle_dist : dist x s' ≤ dist (ω (r' k)) s' :=
              dist_le_dist_of_mem_uIcc hx
            exact lt_of_le_of_lt hle_dist hk_ball
          have hz_gt := hball hx_ball
          rw [Real.dist_eq] at hz_gt
          have := (abs_lt.mp hz_gt).1
          linarith
        exact lt_of_lt_of_le ht_lt_mid hmid_le
      have hφeq : ancestorTime z (ω (r' k)) t = ancestorTime z s' t :=
        ancestorTime_eq_of_lt (g := z) ht_lt_min
      rwa [hφeq] at hk_cor

end BrownianMap

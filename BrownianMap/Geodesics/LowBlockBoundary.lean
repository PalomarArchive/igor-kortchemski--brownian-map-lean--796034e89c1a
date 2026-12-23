/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Geodesics.LowBlock
public import BrownianMap.Identification.ZeroSet
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.Compact

/-!
# The two boundaries of a low block in a limit code

For a low block of a limit code, the two boundaries meet only at the least label of the block, the
distance between points of the two boundaries exceeds the difference of their labels, and the path
of the tree from a low block to its least label avoids both boundaries.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped unitInterval
open BGW.ContinuumTrees.Coding

namespace BrownianMap

variable {τ a b o m s t v : I} {lam : ℝ} {e z : C(I, ℝ)} {D : C(I × I, ℝ)}

private lemma codingDist_eq_zero_of_forall_le {f : C(I, ℝ)} {s t : I} (hst : s ≤ t)
    (heq : f s = f t) (hle : ∀ r ∈ Icc s t, f s ≤ f r) : codingDist f s t = 0 := by
  have hmin_ge : f s ≤ intervalMin f s t := by
    apply le_intervalMin
    intro r hr
    rw [Set.uIcc_of_le hst] at hr
    exact hle r hr
  have hmin_le : intervalMin f s t ≤ f s := intervalMin_le_left f s t
  have hmin : intervalMin f s t = f s := le_antisymm hmin_le hmin_ge
  rw [codingDist, hmin, heq]
  ring

private lemma IsLimitCode.D_symm {e z : C(I, ℝ)} {D : C(I × I, ℝ)}
    (h : IsLimitCode e z D) (a b : I) : D (a, b) = D (b, a) :=
  h.isPseudoDist.symm a b

private lemma IsLimitCode.z_eq_of_dist_eq_zero {e z : C(I, ℝ)} {D : C(I × I, ℝ)}
    (h : IsLimitCode e z D) {a b : I} (hab : D (a, b) = 0) : z a = z b := by
  have hle := h.abs_sub_le a b
  rw [hab] at hle
  have h0 : |z a - z b| = 0 := le_antisymm hle (abs_nonneg _)
  linarith [abs_eq_zero.mp h0]

private lemma exists_first_hit_between {f : C(I, ℝ)} {a o : I} (hao : a ≤ o) {x : ℝ}
    (hxo : f o ≤ x) (hxa : x ≤ f a) :
    ∃ s ∈ Icc a o, f s = x ∧ ∀ r ∈ Icc a s, x ≤ f r := by
  let B : Set I := {r | r ∈ Icc a o ∧ f r ≤ x}
  have hBne : B.Nonempty := ⟨o, ⟨⟨hao, le_rfl⟩, hxo⟩⟩
  have hBclosed : IsClosed B := by
    have hmem : B = Icc a o ∩ {r : I | f r ≤ x} := by
      ext r; simp [B]
    rw [hmem]
    exact isClosed_Icc.inter (isClosed_le f.continuous continuous_const)
  have hBcomp : IsCompact B := hBclosed.isCompact
  obtain ⟨s, hs_least⟩ := hBcomp.exists_isLeast hBne
  have hs_mem : s ∈ Icc a o := hs_least.1.1
  have hfs_le : f s ≤ x := hs_least.1.2
  have hfs : f s = x := by
    apply le_antisymm hfs_le
    by_contra hx_le
    have hlt : f s < x := lt_of_not_ge hx_le
    have hmem : x ∈ Icc (f s) (f a) := ⟨hlt.le, hxa⟩
    obtain ⟨r, hr_mem, hr_eq⟩ :=
      intermediate_value_Icc' hs_mem.1 f.continuous.continuousOn hmem
    have hr_lt : r < s := by
      refine lt_of_le_of_ne hr_mem.2 ?_
      intro hrs
      rw [hrs] at hr_eq
      linarith
    have hrB : r ∈ B := ⟨⟨hr_mem.1, le_trans hr_mem.2 hs_mem.2⟩, by rw [hr_eq]⟩
    have hsr : s ≤ r := hs_least.2 hrB
    exact (not_lt_of_ge hsr) hr_lt
  refine ⟨s, hs_mem, hfs, ?_⟩
  intro r hr
  rcases lt_or_eq_of_le hr.2 with hrlt | rfl
  · have hr_notB : r ∉ B := fun hrB => not_lt_of_ge (hs_least.2 hrB) hrlt
    have hr_ao : r ∈ Icc a o := ⟨hr.1, le_trans hr.2 hs_mem.2⟩
    have hnotle : ¬ f r ≤ x := fun hle => hr_notB ⟨hr_ao, hle⟩
    exact le_of_lt (lt_of_not_ge hnotle)
  · rw [hfs]

/-- The conditions that define a low block are closed. -/
theorem isClosed_setOf_isLowBlock (τ : I) (lam : ℝ) : IsClosed
    {x : (C(I, ℝ) × C(I, ℝ)) × I × I × I × I |
      IsLowBlock τ lam x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2} := by
  let X := (C(I, ℝ) × C(I, ℝ)) × I × I × I × I
  have h1 : IsClosed {x : X | x.2.1 ≤ x.2.2.1} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have h2 : IsClosed {x : X | x.2.2.1 ≤ τ} :=
    isClosed_le (by fun_prop) continuous_const
  have h3 : IsClosed {x : X | x.1.1 x.2.1 = x.1.1 x.2.2.1} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  have h4 : IsClosed {x : X |
      ∀ r : I, x.1.1 x.2.1 ≤ x.1.1 (max x.2.1 (min r x.2.2.1))} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun r => isClosed_le (by fun_prop) (by fun_prop)
  have h5 : IsClosed {x : X | x.2.1 ≤ x.2.2.2.1} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have h6 : IsClosed {x : X | x.2.2.2.1 ≤ x.2.2.1} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have h7 : IsClosed {x : X |
      ∀ r : I, x.1.2 x.2.2.2.1 ≤ x.1.2 (max x.2.1 (min r x.2.2.1))} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun r => isClosed_le (by fun_prop) (by fun_prop)
  have h8 : IsClosed {x : X |
      ∀ r : I, x.1.2 x.2.2.2.1 + lam ≤ x.1.2 (min r x.2.1)} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun r => isClosed_le (by fun_prop) (by fun_prop)
  have h9 : IsClosed {x : X |
      ∀ r : I, x.1.2 x.2.2.2.1 + lam ≤ x.1.2 (max x.2.2.1 (min r τ))} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun r => isClosed_le (by fun_prop) (by fun_prop)
  have h10 : IsClosed {x : X | ∀ r : I, x.1.2 x.2.2.2.2 ≤ x.1.2 r} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun r => isClosed_le (by fun_prop) (by fun_prop)
  have h11 : IsClosed {x : X | x.1.2 x.2.2.2.2 + lam ≤ x.1.2 x.2.2.2.1} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have hS : {x : X |
      IsLowBlock τ lam x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2} =
      {x : X | x.2.1 ≤ x.2.2.1 ∧ x.2.2.1 ≤ τ ∧ x.1.1 x.2.1 = x.1.1 x.2.2.1 ∧
        (∀ r : I, x.1.1 x.2.1 ≤ x.1.1 (max x.2.1 (min r x.2.2.1))) ∧
        x.2.1 ≤ x.2.2.2.1 ∧ x.2.2.2.1 ≤ x.2.2.1 ∧
        (∀ r : I, x.1.2 x.2.2.2.1 ≤ x.1.2 (max x.2.1 (min r x.2.2.1))) ∧
        (∀ r : I, x.1.2 x.2.2.2.1 + lam ≤ x.1.2 (min r x.2.1)) ∧
        (∀ r : I, x.1.2 x.2.2.2.1 + lam ≤ x.1.2 (max x.2.2.1 (min r τ))) ∧
        (∀ r : I, x.1.2 x.2.2.2.2 ≤ x.1.2 r) ∧
        x.1.2 x.2.2.2.2 + lam ≤ x.1.2 x.2.2.2.1} := by
    ext x
    constructor
    · intro hb
      refine ⟨hb.left_le_right, hb.right_le, hb.contour_eq, ?_, hb.mem.1, hb.mem.2,
        ?_, ?_, ?_, ?_, hb.min_add_le⟩
      · intro r
        exact hb.contour_le _ ⟨le_max_left _ _, max_le hb.left_le_right (min_le_right _ _)⟩
      · intro r
        exact hb.label_le _ ⟨le_max_left _ _, max_le hb.left_le_right (min_le_right _ _)⟩
      · intro r
        exact hb.add_le_of_le (min r x.2.1) (min_le_right _ _)
      · intro r
        exact hb.add_le_of_mem _ ⟨le_max_left _ _,
          max_le hb.right_le (min_le_right _ _)⟩
      · intro r
        exact hb.min_le r
    · rintro ⟨hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr10, hr11⟩
      refine ⟨hr1, hr2, hr3, ?_, ⟨hr5, hr6⟩, ?_, ?_, ?_, ?_, hr11⟩
      · intro r hr
        have := hr4 r
        simpa [max_eq_right hr.1, min_eq_left hr.2] using this
      · intro r hr
        have := hr7 r
        simpa [max_eq_right hr.1, min_eq_left hr.2] using this
      · intro r hr
        have := hr8 r
        simpa [min_eq_left hr] using this
      · intro r hr
        have := hr9 r
        simpa [max_eq_right hr.1, min_eq_left hr.2] using this
      · intro r
        exact hr10 r
  rw [hS]
  simp only [Set.ofPred_and]
  exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter (h6.inter (h7.inter
    (h8.inter (h9.inter (h10.inter h11)))))))))

namespace IsLowBlock

/-- A low block is not reduced to a point, and the least label is attained after the time `τ`. -/
theorem lt_and_lt (hb : IsLowBlock τ lam e z a b o m) (hlam : 0 < lam) : a < b ∧ τ < m := by
  have hz_m_lt : ∀ r : I, r ≤ τ → z m < z r := by
    intro r hr
    rcases le_total r a with hra | har
    · have := hb.add_le_of_le r hra
      linarith [hb.min_add_le, hlam]
    · by_cases hrb : r ≤ b
      · have := hb.label_le r ⟨har, hrb⟩
        linarith [hb.min_add_le, hlam]
      · have hr' : r ∈ Icc b τ := ⟨le_of_lt (lt_of_not_ge hrb), hr⟩
        have := hb.add_le_of_mem r hr'
        linarith [hb.min_add_le, hlam]
  have hτm : τ < m := by
    by_contra h
    have hm : m ≤ τ := le_of_not_gt h
    have := hz_m_lt m hm
    exact lt_irrefl _ this
  have hab : a < b := by
    have hne : a ≠ b := by
      intro heq
      have ho : o = a := le_antisymm (heq ▸ hb.mem.2) hb.mem.1
      have h := hb.add_le_of_le a le_rfl
      rw [ho] at h
      linarith
    exact lt_of_le_of_ne hb.left_le_right hne
  exact ⟨hab, hτm⟩

private lemma exists_first_hit_left
    (hb : IsLowBlock τ lam e z a b o m) {x' : ℝ} (hox : z o ≤ x') (hxa : x' ≤ z a) :
    ∃ s ∈ Icc a b, IsFirstHitFrom z a s ∧ z s = x' := by
  obtain ⟨s, hs, hzs, hfirst⟩ := exists_first_hit_between (f := z) hb.mem.1 hox hxa
  refine ⟨s, ⟨hs.1, le_trans hs.2 hb.mem.2⟩, ⟨hs.1, fun r hr => ?_⟩, hzs⟩
  rw [hzs]
  exact hfirst r hr

private lemma exists_first_hit_right
    (hb : IsLowBlock τ lam e z a b o m) (hlam : 0 < lam) {x' : ℝ}
    (hmx : z m ≤ x') (hxb : x' ≤ z b) :
    ∃ t ∈ Icc b m, IsFirstHitFrom z b t ∧ z t = x' := by
  have hbm : b ≤ m := le_trans hb.right_le (hb.lt_and_lt hlam).2.le
  obtain ⟨t, ht, hzt, hfirst⟩ := exists_first_hit_between (f := z) hbm hmx hxb
  refine ⟨t, ht, ⟨ht.1, fun r hr => ?_⟩, hzt⟩
  rw [hzt]
  exact hfirst r hr

private lemma firstHit_zero_and_dist
    (hb : IsLowBlock τ lam e z a b o m) (h : IsLimitCode e z D) {s : I}
    (hs' : IsFirstHitFrom z a s) (hsl : z s < z o + lam) :
    IsFirstHitFrom z 0 s ∧ D (0, s) = - z s := by
  have h0 : IsFirstHitFrom z 0 s := by
    refine ⟨s.property.1, ?_⟩
    intro r hr
    rcases le_total r a with hra | har
    · exact le_of_lt (lt_of_lt_of_le hsl (hb.add_le_of_le r hra))
    · exact hs'.2 r ⟨har, hr.2⟩
  have hle : D (0, s) ≤ - z s := by
    have hle' := h.le_add_sub 0 s (z s) s.property.1
      (Or.inl fun r hr0 hrs => h0.2 r ⟨hr0, hrs⟩)
    have hz0 := h.label_zero
    linarith
  have hge : - z s ≤ D (0, s) := by
    have habs := h.abs_sub_le 0 s
    rw [h.label_zero] at habs
    have habs' : |z s| ≤ D (0, s) := by simpa using habs
    linarith [neg_le_abs (z s)]
  exact ⟨h0, le_antisymm hle hge⟩

private lemma firstHit_tau_and_dist
    (hb : IsLowBlock τ lam e z a b o m) (h : IsLimitCode e z D) {t : I}
    (ht : t ∈ Icc b m) (ht' : IsFirstHitFrom z b t) (htl : z t < z o + lam) :
    τ < t ∧ IsFirstHitFrom z τ t ∧ D (τ, t) = z τ - z t := by
  have hτt : τ < t := by
    by_contra hle
    have htτ : t ≤ τ := le_of_not_gt hle
    have := hb.add_le_of_mem t ⟨ht.1, htτ⟩
    linarith
  have hfirst : IsFirstHitFrom z τ t := by
    refine ⟨le_of_lt hτt, ?_⟩
    intro r hr
    exact ht'.2 r ⟨le_trans hb.right_le hr.1, hr.2⟩
  have hD_le : D (τ, t) ≤ z τ - z t := by
    have hle := h.le_add_sub τ t (z t) (le_of_lt hτt)
      (Or.inl fun r hτr hrt => hfirst.2 r ⟨hτr, hrt⟩)
    linarith
  have hD_ge : z τ - z t ≤ D (τ, t) := by
    have habs := h.abs_sub_le τ t
    linarith [le_abs_self (z τ - z t)]
  exact ⟨hτt, hfirst, le_antisymm hD_le hD_ge⟩

/-- **The two boundaries of a low block meet at its least label only.** -/
theorem eq_of_dist_eq_zero (hb : IsLowBlock τ lam e z a b o m) (hlam : 0 < lam)
    (h : IsLimitCode e z D)
    (hV : ∀ s, ∃ C : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      volume.real {t : I | D (s, t) ≤ ε} ≤ C * ε ^ (7 / 2 : ℝ))
    (hs : s ∈ Icc a b) (hs' : IsFirstHitFrom z a s) (ht : t ∈ Icc b m)
    (hsl : z s < z o + lam) (hst : D (s, t) = 0) :
    z s = z o := by
  have hst_le : s ≤ t := le_trans hs.2 ht.1
  have hzo_le_zs : z o ≤ z s := hb.label_le s hs
  have hzm_lt_zo : z m < z o := by linarith [hb.min_add_le, hlam]
  by_cases hcd : codingDist e s t = 0
  · have hes_et : e s = e t := e_eq_of_codingDist_zero hcd
    have he_le : ∀ r ∈ uIcc s t, e s ≤ e r :=
      le_e_of_mem_uIcc_of_codingDist_zero hcd
    have hes_eb_le : e s ≤ e b :=
      he_le b (by rw [Set.uIcc_of_le hst_le]; exact ⟨hs.2, ht.1⟩)
    have heb_le_es : e b ≤ e s := by
      have h := hb.contour_le s hs
      rwa [hb.contour_eq] at h
    have hes_eb : e s = e b := le_antisymm hes_eb_le heb_le_es
    have hle_sb : ∀ r ∈ Icc s b, e s ≤ e r := by
      intro r hr
      exact he_le r (by rw [Set.uIcc_of_le hst_le]; exact ⟨hr.1, le_trans hr.2 ht.1⟩)
    have hcd_sb : codingDist e s b = 0 :=
      codingDist_eq_zero_of_forall_le hs.2 hes_eb hle_sb
    have hDsb : D (s, b) = 0 := h.eq_zero_of_codingDist s b hcd_sb
    have hzsb : z s = z b := h.z_eq_of_dist_eq_zero hDsb
    have hzb_ge : z o + lam ≤ z b := hb.add_le_of_mem b ⟨le_rfl, hb.right_le⟩
    exfalso
    linarith
  · have hne : codingDist e s t ≠ 0 := hcd
    obtain ⟨_, _, hcases⟩ := h.leaf_and_forall_le_of_eq_zero hV hst hne
    rcases hcases with hle_st | hout
    · have hzs_le_zo : z s ≤ z o := by
        rcases le_total o s with hos | hso
        · exact hs'.2 o ⟨hb.mem.1, hos⟩
        · have hmem : o ∈ uIcc s t := by
            rw [Set.uIcc_of_le hst_le]
            exact ⟨hso, le_trans hb.mem.2 ht.1⟩
          exact hle_st o hmem
      exact le_antisymm hzs_le_zo hzo_le_zs
    · have hm_out : m ∉ Ioo (min s t) (max s t) := by
        rw [min_eq_left hst_le, max_eq_right hst_le]
        intro hm
        exact not_lt_of_ge ht.2 hm.2
      have := hout m hm_out
      exfalso
      linarith

/-- **The right boundary is not on the way to the left one.** -/
theorem label_lt_add_dist_of_left (hb : IsLowBlock τ lam e z a b o m) (hlam : 0 < lam)
    (h : IsLimitCode e z D)
    (hV : ∀ s, ∃ C : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      volume.real {t : I | D (s, t) ≤ ε} ≤ C * ε ^ (7 / 2 : ℝ))
    (hU : ∀ s u : I, D (0, s) = -z s → IsFirstHitFrom z 0 u → z u = z s → D (s, u) = 0)
    (hs' : IsFirstHitFrom z a s) (ht : t ∈ Icc b m)
    (hsl : z s < z o + lam) (htl : z t < z o + lam)
    (hot : z o < z t) : z s < z t + D (s, t) := by
  have hle : z s - z t ≤ D (s, t) := by
    have habs := h.abs_sub_le s t
    linarith [le_abs_self (z s - z t)]
  by_contra hnot
  have hD_eq : D (s, t) = z s - z t := by
    have : z t + D (s, t) ≤ z s := le_of_not_gt hnot
    linarith
  have hzta : z t ≤ z a := by
    have h := hb.add_le_of_le a le_rfl
    linarith
  obtain ⟨s', hs'_mem, hs'_first, hs'_z⟩ :=
    hb.exists_first_hit_left (x' := z t) (le_of_lt hot) hzta
  have hsl' : z s' < z o + lam := by rw [hs'_z]; exact htl
  have hs_zero := hb.firstHit_zero_and_dist h hs' hsl
  have hs'_zero := hb.firstHit_zero_and_dist h hs'_first hsl'
  have hD0t_upper : D (0, t) ≤ - z t := by
    have htri := h.isPseudoDist.triangle 0 s t
    rw [hs_zero.2, hD_eq] at htri
    linarith
  have hD0t_lower : - z t ≤ D (0, t) := by
    have habs := h.abs_sub_le 0 t
    rw [h.label_zero] at habs
    have habs' : |z t| ≤ D (0, t) := by simpa using habs
    linarith [neg_le_abs (z t)]
  have hD0t : D (0, t) = - z t := le_antisymm hD0t_upper hD0t_lower
  have hDts' : D (t, s') = 0 := hU t s' hD0t hs'_zero.1 hs'_z
  have hDs't : D (s', t) = 0 := by
    rw [← h.D_symm t s']
    exact hDts'
  have hzs'_zo : z s' = z o :=
    hb.eq_of_dist_eq_zero hlam h hV hs'_mem hs'_first ht hsl' hDs't
  exfalso
  linarith

/-- **The left boundary is not on the way to the right one.** -/
theorem label_lt_add_dist_of_right (hb : IsLowBlock τ lam e z a b o m) (hlam : 0 < lam)
    (h : IsLimitCode e z D)
    (hV : ∀ s, ∃ C : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      volume.real {t : I | D (s, t) ≤ ε} ≤ C * ε ^ (7 / 2 : ℝ))
    (hU : ∀ s u : I, D (τ, s) = z τ - z s → IsFirstHitFrom z τ u → z u = z s → D (s, u) = 0)
    (hs : s ∈ Icc a b) (hs' : IsFirstHitFrom z a s) (ht : t ∈ Icc b m)
    (ht' : IsFirstHitFrom z b t) (hsl : z s < z o + lam) (htl : z t < z o + lam)
    (hos : z o < z s) : z t < z s + D (s, t) := by
  have hle : z t - z s ≤ D (s, t) := by
    have habs := h.abs_sub_le s t
    have h1 : z t - z s ≤ |z s - z t| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    linarith
  by_contra hnot
  have hD_eq : D (s, t) = z t - z s := by
    have : z s + D (s, t) ≤ z t := le_of_not_gt hnot
    linarith
  obtain ⟨_, _, hDτt⟩ := hb.firstHit_tau_and_dist h ht ht' htl
  have hDτs_le : D (τ, s) ≤ z τ - z s := by
    have htri := h.isPseudoDist.triangle τ t s
    rw [hDτt, h.D_symm t s, hD_eq] at htri
    linarith
  have hDτs : D (τ, s) = z τ - z s := by
    have hge : z τ - z s ≤ D (τ, s) :=
      (le_abs_self _).trans (h.abs_sub_le τ s)
    exact le_antisymm hDτs_le hge
  have hzsb : z s ≤ z b := by
    have h := hb.add_le_of_mem b ⟨le_rfl, hb.right_le⟩
    linarith
  obtain ⟨t', ht'_mem, ht'_first, ht'_z⟩ :=
    hb.exists_first_hit_right hlam (hb.min_le s) hzsb
  have ht'_lt : z t' < z o + lam := by rw [ht'_z]; exact hsl
  obtain ⟨_, ht'_tau, _⟩ := hb.firstHit_tau_and_dist h ht'_mem ht'_first ht'_lt
  have hDst' : D (s, t') = 0 := hU s t' hDτs ht'_tau ht'_z
  have hzs_zo : z s = z o :=
    hb.eq_of_dist_eq_zero hlam h hV hs hs' ht'_mem hsl hDst'
  exfalso
  linarith

private lemma exists_ne_codingDist_eq_zero_of_isLineTime
    (hb : IsLowBlock τ lam e z a b o m) (hlam : 0 < lam) (h : IsLimitCode e z D)
    {v : I} (hv : IsLineTime e b m v) (hvm : v ≠ m) :
    ∃ t' : I, t' ≠ v ∧ codingDist e v t' = 0 := by
  have hv_mem : v ∈ Icc b m := hv.1
  rcases hv.2 with hleft | hright
  · by_cases hvb : v = b
    · cases hvb
      refine ⟨a, ?_, ?_⟩
      · have hab := (hb.lt_and_lt hlam).1
        intro hav
        exact (ne_of_lt hab) hav
      · rw [codingDist_comm]
        exact codingDist_eq_zero_of_forall_le hb.left_le_right hb.contour_eq
          (fun r hr => hb.contour_le r hr)
    · have hbv : b < v := lt_of_le_of_ne hv_mem.1 (Ne.symm hvb)
      have hev_le_eb : e v ≤ e b := hleft b ⟨le_rfl, le_of_lt hbv⟩
      have hev_mem : e v ∈ Icc (e 0) (e b) := by
        rw [h.contour_zero]
        exact ⟨h.e_nonneg v, hev_le_eb⟩
      obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ :=
        intermediate_value_Icc (show (0 : I) ≤ b from b.property.1)
          e.continuous.continuousOn hev_mem
      let S : Set I := {r | r ∈ Icc 0 b ∧ e r = e v}
      have hSne : S.Nonempty := ⟨t₀, ht₀_mem, ht₀_eq⟩
      have hSclosed : IsClosed S := by
        have hmem : S = Icc 0 b ∩ {r : I | e r = e v} := by
          ext r; simp [S]
        rw [hmem]
        exact isClosed_Icc.inter (isClosed_eq e.continuous continuous_const)
      obtain ⟨t', ht'_greatest⟩ := hSclosed.isCompact.exists_isGreatest hSne
      have ht'_mem : t' ∈ Icc 0 b := ht'_greatest.1.1
      have ht'_eq : e t' = e v := ht'_greatest.1.2
      have hge : ∀ r ∈ Icc t' b, e v ≤ e r := by
        intro r hr
        rcases lt_or_eq_of_le hr.1 with htr | rfl
        · by_contra hle
          have hlt : e r < e v := lt_of_not_ge hle
          have hmem : e v ∈ Icc (e r) (e b) := ⟨hlt.le, hev_le_eb⟩
          obtain ⟨s, hs_mem, hs_eq⟩ :=
            intermediate_value_Icc hr.2 e.continuous.continuousOn hmem
          have hs0 : (0 : I) ≤ s := le_trans t'.property.1 (le_trans htr.le hs_mem.1)
          have hsS : s ∈ S := ⟨⟨hs0, hs_mem.2⟩, hs_eq⟩
          have hle' : s ≤ t' := ht'_greatest.2 hsS
          have hlt' : t' < s := lt_of_lt_of_le htr hs_mem.1
          exact (not_lt_of_ge hle') hlt'
        · rw [ht'_eq]
      have htv : t' ≤ v := le_trans ht'_mem.2 (le_of_lt hbv)
      have hforall : ∀ r ∈ uIcc v t', e v ≤ e r := by
        intro r hr
        rw [Set.uIcc_comm, Set.uIcc_of_le htv] at hr
        rcases le_total r b with hrb | hbr
        · exact hge r ⟨hr.1, hrb⟩
        · exact hleft r ⟨hbr, hr.2⟩
      have hle : ∀ r ∈ Icc t' v, e t' ≤ e r := by
        intro r hr
        rw [ht'_eq]
        exact hforall r (by rw [Set.uIcc_comm, Set.uIcc_of_le htv]; exact hr)
      have hcd : codingDist e t' v = 0 :=
        codingDist_eq_zero_of_forall_le htv ht'_eq hle
      refine ⟨t', ne_of_lt (lt_of_le_of_lt ht'_mem.2 hbv), ?_⟩
      rwa [codingDist_comm]
  · have hvm' : v < m := lt_of_le_of_ne hv_mem.2 hvm
    have hev_le_em : e v ≤ e m := hright m ⟨le_of_lt hvm', le_rfl⟩
    have hev_mem : e v ∈ Icc (e 1) (e m) := by
      rw [h.contour_one]
      exact ⟨h.e_nonneg v, hev_le_em⟩
    obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ :=
      intermediate_value_Icc' (show m ≤ (1 : I) from m.property.2)
        e.continuous.continuousOn hev_mem
    let S : Set I := {r | r ∈ Icc m 1 ∧ e r = e v}
    have hSne : S.Nonempty := ⟨t₀, ht₀_mem, ht₀_eq⟩
    have hSclosed : IsClosed S := by
      have hmem : S = Icc m 1 ∩ {r : I | e r = e v} := by
        ext r; simp [S]
      rw [hmem]
      exact isClosed_Icc.inter (isClosed_eq e.continuous continuous_const)
    obtain ⟨t', ht'_least⟩ := hSclosed.isCompact.exists_isLeast hSne
    have ht'_mem : t' ∈ Icc m 1 := ht'_least.1.1
    have ht'_eq : e t' = e v := ht'_least.1.2
    have hge : ∀ r ∈ Icc m t', e v ≤ e r := by
      intro r hr
      rcases lt_or_eq_of_le hr.2 with hrt | rfl
      · by_contra hle
        have hne_er : e r ≠ e v := by
          intro heq
          have hrS : r ∈ S := ⟨⟨hr.1, le_trans hr.2 ht'_mem.2⟩, heq⟩
          exact (not_lt_of_ge (ht'_least.2 hrS)) hrt
        have hlt : e r < e v := lt_of_le_of_ne (le_of_not_ge hle) hne_er
        have hmem : e v ∈ Icc (e r) (e m) := ⟨hlt.le, hev_le_em⟩
        obtain ⟨s, hs_mem, hs_eq⟩ :=
          intermediate_value_Icc' hr.1 e.continuous.continuousOn hmem
        have hsS : s ∈ S :=
          ⟨⟨hs_mem.1, le_trans hs_mem.2 (le_trans hr.2 ht'_mem.2)⟩, hs_eq⟩
        have hle' : t' ≤ s := ht'_least.2 hsS
        have hlt' : s < t' := lt_of_le_of_lt hs_mem.2 hrt
        exact (not_lt_of_ge hle') hlt'
      · rw [ht'_eq]
    have hvt : v ≤ t' := le_trans (le_of_lt hvm') ht'_mem.1
    have hforall : ∀ r ∈ uIcc v t', e v ≤ e r := by
      intro r hr
      rw [Set.uIcc_of_le hvt] at hr
      rcases le_total r m with hrm | hmr
      · exact hright r ⟨hr.1, hrm⟩
      · exact hge r ⟨hmr, hr.2⟩
    have hle : ∀ r ∈ Icc v t', e v ≤ e r := by
      intro r hr
      exact hforall r (by rw [Set.uIcc_of_le hvt]; exact hr)
    have hcd : codingDist e v t' = 0 :=
      codingDist_eq_zero_of_forall_le hvt ht'_eq.symm hle
    exact ⟨t', ne_of_gt (lt_of_lt_of_le hvm' ht'_mem.1), hcd⟩

private lemma dist_o_le_of_mem
    (hb : IsLowBlock τ lam e z a b o m) (h : IsLimitCode e z D) {s : I}
    (hs : s ∈ Icc a b) : D (o, s) ≤ z s - z o := by
  rcases le_total o s with hos | hso
  · have hle := h.le_add_sub o s (z o) hos
      (Or.inl fun r hor hrs =>
        hb.label_le r ⟨le_trans hb.mem.1 hor, le_trans hrs hs.2⟩)
    linarith
  · have hle := h.le_add_sub s o (z o) hso
      (Or.inl fun r hsr hro =>
        hb.label_le r ⟨le_trans hs.1 hsr, le_trans hro hb.mem.2⟩)
    rw [h.D_symm s o] at hle
    linarith

private lemma dist_o_le_of_mem_right
    (hb : IsLowBlock τ lam e z a b o m) (h : IsLimitCode e z D) {t : I}
    (ht : t ∈ Icc b m) (ht' : IsFirstHitFrom z b t) (hot : z o ≤ z t) :
    D (o, t) ≤ z t - z o := by
  have hot_le : o ≤ t := le_trans hb.mem.2 ht.1
  have hle := h.le_add_sub o t (z o) hot_le (Or.inl fun r hor hrt => ?_)
  · linarith
  · rcases le_total r b with hrb | hbr
    · exact hb.label_le r ⟨le_trans hb.mem.1 hor, hrb⟩
    · have := ht'.2 r ⟨hbr, hrt⟩
      linarith

private lemma z_m_lt_of_ne
    (hb : IsLowBlock τ lam e z a b o m) (h : IsLimitCode e z D) {r : I} (hr : r ≠ m) :
    z m < z r := by
  obtain ⟨t₀, _, hmin, _⟩ := h.exists_forall_lt
  have hm : m = t₀ := by
    by_contra hne
    have h1 : z m ≤ z t₀ := hb.min_le t₀
    have h2 : z t₀ < z m := hmin m hne
    linarith
  rw [hm]
  exact hmin r (fun hrt => hr (hrt.trans hm.symm))

/-- **The path of the tree from a low block to the least label avoids the left boundary.** -/
theorem dist_lt_dist_add_dist_of_left (hb : IsLowBlock τ lam e z a b o m) (hlam : 0 < lam)
    (h : IsLimitCode e z D)
    (hV : ∀ s, ∃ C : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      volume.real {t : I | D (s, t) ≤ ε} ≤ C * ε ^ (7 / 2 : ℝ))
    (hU : ∀ s u : I, D (0, s) = -z s → IsFirstHitFrom z 0 u → z u = z s → D (s, u) = 0)
    (hs : s ∈ Icc a b) (hs' : IsFirstHitFrom z a s) (hsl : z s < z o + lam)
    (hv : IsLineTime e b m v) : D (o, s) < D (o, v) + D (v, s) := by
  have hDos_le : D (o, s) ≤ z s - z o := hb.dist_o_le_of_mem h hs
  have hDos_ge : z s - z o ≤ D (o, s) := by
    have h1 : z s - z o ≤ |z o - z s| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    exact h1.trans (h.abs_sub_le o s)
  have hDos_eq : D (o, s) = z s - z o := le_antisymm hDos_le hDos_ge
  by_contra hnot
  have hsum_le : D (o, v) + D (v, s) ≤ z s - z o := by linarith
  have hDov_ge : z v - z o ≤ D (o, v) := by
    have h1 : z v - z o ≤ |z o - z v| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    exact h1.trans (h.abs_sub_le o v)
  have hDvs_ge : z s - z v ≤ D (v, s) := by
    have h1 : z s - z v ≤ |z v - z s| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    exact h1.trans (h.abs_sub_le v s)
  have hDov_eq : D (o, v) = z v - z o := by linarith
  have hDvs_eq : D (v, s) = z s - z v := by linarith
  have hzv_le_zs : z v ≤ z s := by
    have := h.D_nonneg v s
    linarith
  have hzo_le_zv : z o ≤ z v := by
    have := h.D_nonneg o v
    linarith
  have hv_ne_m : v ≠ m := by
    intro hvm
    have h1 : z o ≤ z m := by rw [← hvm]; exact hzo_le_zv
    linarith [hb.min_add_le, hlam]
  have hs_zero := hb.firstHit_zero_and_dist h hs' hsl
  have hD0v_le : D (0, v) ≤ - z v := by
    have htri := h.isPseudoDist.triangle 0 s v
    rw [hs_zero.2, h.D_symm s v, hDvs_eq] at htri
    linarith
  have hD0v_ge : - z v ≤ D (0, v) := by
    have habs := h.abs_sub_le 0 v
    rw [h.label_zero] at habs
    have habs' : |z v| ≤ D (0, v) := by simpa using habs
    linarith [neg_le_abs (z v)]
  have hD0v : D (0, v) = - z v := le_antisymm hD0v_le hD0v_ge
  have hzva : z v ≤ z a := by
    have h := hb.add_le_of_le a le_rfl
    linarith
  obtain ⟨s', hs'_mem, hs'_first, hs'_z⟩ :=
    hb.exists_first_hit_left (x' := z v) hzo_le_zv hzva
  have hslv : z v < z o + lam := lt_of_le_of_lt hzv_le_zs hsl
  have hs'_zero := hb.firstHit_zero_and_dist h hs'_first (by rw [hs'_z]; exact hslv)
  have hDvs' : D (v, s') = 0 := hU v s' hD0v hs'_zero.1 hs'_z
  have hcd : codingDist e v s' = 0 := by
    by_contra hne
    obtain ⟨hleaf_v, _, _⟩ := h.leaf_and_forall_le_of_eq_zero hV hDvs' hne
    obtain ⟨t', ht'_ne, ht'_cd⟩ :=
      hb.exists_ne_codingDist_eq_zero_of_isLineTime hlam h hv hv_ne_m
    exact ht'_ne (hleaf_v t' ht'_cd)
  have hs'v : s' ≤ v := le_trans hs'_mem.2 hv.1.1
  have hes'_ev : e s' = e v := (e_eq_of_codingDist_zero hcd).symm
  have he_le : ∀ r ∈ uIcc v s', e v ≤ e r :=
    le_e_of_mem_uIcc_of_codingDist_zero hcd
  have hes'_eb_le : e s' ≤ e b := by
    rw [hes'_ev]
    have hmem : b ∈ uIcc v s' := by
      rw [Set.uIcc_comm, Set.uIcc_of_le hs'v]
      exact ⟨hs'_mem.2, hv.1.1⟩
    exact he_le b hmem
  have heb_le_es' : e b ≤ e s' := by
    have h := hb.contour_le s' hs'_mem
    rwa [hb.contour_eq] at h
  have hes'_eb : e s' = e b := le_antisymm hes'_eb_le heb_le_es'
  have hle_s'b : ∀ r ∈ Icc s' b, e s' ≤ e r := by
    intro r hr
    rw [hes'_ev]
    have hmem : r ∈ uIcc v s' := by
      rw [Set.uIcc_comm, Set.uIcc_of_le hs'v]
      exact ⟨hr.1, le_trans hr.2 hv.1.1⟩
    exact he_le r hmem
  have hcd_s'b : codingDist e s' b = 0 :=
    codingDist_eq_zero_of_forall_le hs'_mem.2 hes'_eb hle_s'b
  have hDs'b : D (s', b) = 0 := h.eq_zero_of_codingDist s' b hcd_s'b
  have hzs'b : z s' = z b := h.z_eq_of_dist_eq_zero hDs'b
  have hzb_ge : z o + lam ≤ z b := hb.add_le_of_mem b ⟨le_rfl, hb.right_le⟩
  have hz_le : z s' ≤ z s := by
    rw [hs'_z]
    exact hzv_le_zs
  exfalso
  linarith

/-- **The path of the tree from a low block to the least label avoids the right boundary.** -/
theorem dist_lt_dist_add_dist_of_right (hb : IsLowBlock τ lam e z a b o m) (hlam : 0 < lam)
    (h : IsLimitCode e z D)
    (hV : ∀ s, ∃ C : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      volume.real {t : I | D (s, t) ≤ ε} ≤ C * ε ^ (7 / 2 : ℝ))
    (hU : ∀ s u : I, D (τ, s) = z τ - z s → IsFirstHitFrom z τ u → z u = z s → D (s, u) = 0)
    (ht : t ∈ Icc b m) (ht' : IsFirstHitFrom z b t) (hot : z o ≤ z t)
    (htl : z t < z o + lam) (hv : IsLineTime e b m v) :
    D (o, t) < D (o, v) + D (v, t) := by
  have hDot_le : D (o, t) ≤ z t - z o := hb.dist_o_le_of_mem_right h ht ht' hot
  have hDot_ge : z t - z o ≤ D (o, t) := by
    have h1 : z t - z o ≤ |z o - z t| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    exact h1.trans (h.abs_sub_le o t)
  have hDot_eq : D (o, t) = z t - z o := le_antisymm hDot_le hDot_ge
  by_contra hnot
  have hsum_le : D (o, v) + D (v, t) ≤ z t - z o := by linarith
  have hDov_ge : z v - z o ≤ D (o, v) := by
    have h1 : z v - z o ≤ |z o - z v| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    exact h1.trans (h.abs_sub_le o v)
  have hDvt_ge : z t - z v ≤ D (v, t) := by
    have h1 : z t - z v ≤ |z v - z t| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    exact h1.trans (h.abs_sub_le v t)
  have hDov_eq : D (o, v) = z v - z o := by linarith
  have hDvt_eq : D (v, t) = z t - z v := by linarith
  have hzo_le_zv : z o ≤ z v := by
    have := h.D_nonneg o v
    linarith
  have hzv_le_zt : z v ≤ z t := by
    have := h.D_nonneg v t
    linarith
  have hv_ne_m : v ≠ m := by
    intro hvm
    have h1 : z o ≤ z m := by rw [← hvm]; exact hzo_le_zv
    linarith [hb.min_add_le, hlam]
  obtain ⟨_, _, hDτt⟩ := hb.firstHit_tau_and_dist h ht ht' htl
  have hDτv_le : D (τ, v) ≤ z τ - z v := by
    have htri := h.isPseudoDist.triangle τ t v
    rw [hDτt, h.D_symm t v, hDvt_eq] at htri
    linarith
  have hDτv : D (τ, v) = z τ - z v := by
    have hge : z τ - z v ≤ D (τ, v) :=
      (le_abs_self _).trans (h.abs_sub_le τ v)
    exact le_antisymm hDτv_le hge
  have hzvb : z v ≤ z b := by
    have h := hb.add_le_of_mem b ⟨le_rfl, hb.right_le⟩
    linarith
  obtain ⟨t', ht'_mem, ht'_first, ht'_z⟩ :=
    hb.exists_first_hit_right hlam (hb.min_le v) hzvb
  have ht'_lt : z t' < z o + lam := by
    rw [ht'_z]
    linarith
  obtain ⟨_, ht'_tau, _⟩ := hb.firstHit_tau_and_dist h ht'_mem ht'_first ht'_lt
  have hDvt' : D (v, t') = 0 := hU v t' hDτv ht'_tau ht'_z
  have hcd : codingDist e v t' = 0 := by
    by_contra hne
    obtain ⟨hleaf_v, _, _⟩ := h.leaf_and_forall_le_of_eq_zero hV hDvt' hne
    obtain ⟨w, hw_ne, hw_cd⟩ :=
      hb.exists_ne_codingDist_eq_zero_of_isLineTime hlam h hv hv_ne_m
    exact hw_ne (hleaf_v w hw_cd)
  have hbt' : b < t' := by
    have hne : t' ≠ b := by
      intro htb
      have hzb_ge : z o + lam ≤ z b := hb.add_le_of_mem b ⟨le_rfl, hb.right_le⟩
      rw [htb] at ht'_lt
      linarith
    exact lt_of_le_of_ne ht'_mem.1 (Ne.symm hne)
  have ht'_m : t' < m := by
    have hne : t' ≠ m := by
      intro htm
      have hzv_eq : z v = z m := by rw [← ht'_z, htm]
      have hlt := hb.z_m_lt_of_ne h hv_ne_m
      linarith
    exact lt_of_le_of_ne ht'_mem.2 hne
  have hz_inc : IsIncreaseTime z t' :=
    Or.inr ⟨b, hbt', fun r hr => ht'_first.2 r hr⟩
  have hev_et' : e v = e t' := e_eq_of_codingDist_zero hcd
  have he_le : ∀ r ∈ uIcc v t', e v ≤ e r :=
    le_e_of_mem_uIcc_of_codingDist_zero hcd
  have he_inc : IsIncreaseTime e t' := by
    rcases hv.2 with hleft | hright
    · refine Or.inr ⟨b, hbt', ?_⟩
      intro r hr
      rw [← hev_et']
      rcases le_total r v with hrv | hvr
      · exact hleft r ⟨hr.1, hrv⟩
      · have hmem : r ∈ uIcc v t' := by
          rw [Set.uIcc_of_le (le_trans hvr hr.2)]
          exact ⟨hvr, hr.2⟩
        exact he_le r hmem
    · refine Or.inl ⟨m, ht'_m, ?_⟩
      intro r hr
      rw [← hev_et']
      rcases le_total r v with hrv | hvr
      · have hmem : r ∈ uIcc v t' := by
          rw [Set.uIcc_comm, Set.uIcc_of_le (le_trans hr.1 hrv)]
          exact ⟨hr.1, hrv⟩
        exact he_le r hmem
      · exact hright r ⟨hvr, hr.2⟩
  exact h.not_isIncreaseTime t' ⟨he_inc, hz_inc⟩

end IsLowBlock

end BrownianMap

/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Geodesics.RadialJump
public import BrownianMap.Geometry.TreePath
public import BrownianMap.Geometry.AncestralLine

/-!
# A jump over a subtree, seen without the subtree

If the extremal geodesic of a limit code jumps over a subtree, then after the removal of a part of
the tree around the jump, the root of the removed part is visited near the chosen time just before
the jump, and the time where the part was grafted is near a greatest radial point of what remains.
-/

@[expose] public section

open Set BGW.ContinuumTrees.Coding
open scoped unitInterval

namespace BrownianMap

private lemma z_eq_of_codingDist_zero {e z : C(I, ℝ)} {D : C(I × I, ℝ)}
    (h : IsLimitCode e z D) {s t : I} (hst : codingDist e s t = 0) : z s = z t := by
  have hD : D (s, t) = 0 := h.eq_zero_of_codingDist s t hst
  have habs := h.abs_sub_le s t
  rw [hD] at habs
  have : z s - z t = 0 := abs_nonpos_iff.mp habs
  linarith

private lemma codingDist_eq_zero_iff {e : C(I, ℝ)} {s t : I} :
    codingDist e s t = 0 ↔ e s = intervalMin e s t ∧ e t = intervalMin e s t := by
  have h1 := intervalMin_le_left e s t
  have h2 := intervalMin_le_right e s t
  constructor
  · intro h
    rw [codingDist] at h
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hs, ht⟩
    rw [codingDist, hs, ht]
    ring

private lemma intervalMin_eq_left_of_codingDist_zero {e : C(I, ℝ)} {s t : I}
    (h : codingDist e s t = 0) (u : I) : intervalMin e s u = intervalMin e t u := by
  have he := e_eq_of_codingDist_zero h
  rw [codingDist_eq_zero_iff] at h
  have hst : intervalMin e s t = e s := h.1.symm
  have hts : intervalMin e t s = e s := by
    rw [intervalMin_comm]
    exact hst
  have hsu : intervalMin e s u ≤ e s := intervalMin_le_left e s u
  have htu : intervalMin e t u ≤ e s := by
    have hle := intervalMin_le_left e t u
    linarith [he]
  apply le_antisymm
  · have hm := min_intervalMin_le e t s u
    rw [hts, min_eq_right hsu] at hm
    exact hm
  · have hm := min_intervalMin_le e s t u
    rw [hst, min_eq_right htu] at hm
    exact hm

private lemma intervalMin_eq_right_of_codingDist_zero {e : C(I, ℝ)} {s t : I}
    (h : codingDist e s t = 0) (u : I) : intervalMin e u s = intervalMin e u t := by
  have h' : codingDist e t s = 0 := by rwa [codingDist_comm] at h
  have hleft := intervalMin_eq_left_of_codingDist_zero h' u
  rw [intervalMin_comm e u s, intervalMin_comm e u t, hleft]

private lemma codingDist_eq_left_of_zero {e : C(I, ℝ)} {s t : I}
    (h : codingDist e s t = 0) (u : I) : codingDist e s u = codingDist e t u := by
  have he := e_eq_of_codingDist_zero h
  have hm := intervalMin_eq_left_of_codingDist_zero h u
  rw [codingDist, codingDist, he, hm]

private lemma codingDist_eq_right_of_zero {e : C(I, ℝ)} {s t : I}
    (h : codingDist e s t = 0) (u : I) : codingDist e u s = codingDist e u t := by
  have he := e_eq_of_codingDist_zero h
  have hm := intervalMin_eq_right_of_codingDist_zero h u
  rw [codingDist, codingDist, he, hm]

private lemma codingDist_zero_of_e_ge {e : C(I, ℝ)} {a b : I} (hab : a ≤ b)
    (hge : ∀ s, a ≤ s → s ≤ b → e a ≤ e s) (heq : e a = e b) :
    codingDist e a b = 0 := by
  have hmin : intervalMin e a b = e a := by
    apply le_antisymm (intervalMin_le_left e a b)
    apply le_intervalMin
    intro r hr
    rw [uIcc_of_le hab] at hr
    exact hge r hr.1 hr.2
  rw [codingDist, hmin, heq]
  ring

private lemma e_ge_of_codingDist_zero {e : C(I, ℝ)} {a b : I} (hab : a ≤ b)
    (hzero : codingDist e a b = 0) {s : I} (has : a ≤ s) (hsb : s ≤ b) : e a ≤ e s := by
  have hmin : intervalMin e a b = e a := by
    have heq := e_eq_of_codingDist_zero hzero
    have hle := intervalMin_le_left e a b
    rw [codingDist] at hzero
    linarith
  have hs_mem : s ∈ uIcc a b := by
    rw [uIcc_of_le hab]
    exact ⟨has, hsb⟩
  have := intervalMin_le e a b hs_mem
  rwa [hmin] at this

private lemma e_nonneg {e z : C(I, ℝ)} {D : C(I × I, ℝ)} (h : IsLimitCode e z D)
    (t : I) : 0 ≤ e t := by
  have ht0 : (0 : I) ≤ t := t.2.1
  rcases eq_or_lt_of_le ht0 with h0 | hpos
  · rw [← h0, h.contour_zero]
  · by_cases h1 : t = 1
    · rw [h1, h.contour_one]
    · exact (h.contour_pos t ⟨hpos, lt_of_le_of_ne t.2.2 h1⟩).le

private lemma codingDist_zero_time {e : C(I, ℝ)} (h0 : e 0 = 0)
    (he : ∀ t, 0 ≤ e t) (s : I) : codingDist e 0 s = e s := by
  have hmin : intervalMin e 0 s = 0 := by
    apply le_antisymm ((intervalMin_le_left e 0 s).trans_eq h0)
    apply le_intervalMin
    intro r _
    exact he r
  rw [codingDist, hmin, h0]
  ring

private lemma codingDist_removed_root {e z : C(I, ℝ)} {D : C(I × I, ℝ)}
    {k v β₁ β₂ b : I} {z₀ : C(I, ℝ)} {D₀ : C(I × I, ℝ)} {u : I}
    (R : IsRemoval e z D k v β₁ β₂ b z₀ D₀ u) {s : I} (hs : s ∈ Icc β₁ β₂) :
    codingDist e β₁ s = e s - e β₁ := by
  have hmin : intervalMin e β₁ s = e β₁ := by
    apply le_antisymm (intervalMin_le_left e β₁ s)
    apply le_intervalMin
    intro r hr
    rw [uIcc_of_le hs.1] at hr
    exact R.contour_le r ⟨hr.1, hr.2.trans hs.2⟩
  rw [codingDist, hmin]
  ring

private lemma exists_between_lt_of_cont_left {e : C(I, ℝ)} {a b : I} (hab : a < b) {c : ℝ}
    (hc : e b < c) : ∃ u : I, a < u ∧ u < b ∧ e u < c := by
  have hcont := e.continuous.continuousAt (x := b)
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ, hδpos, hδ⟩ := hcont (c - e b) (sub_pos.mpr hc)
  have hb_gt : (a : ℝ) < (b : ℝ) := hab
  set η := min (δ / 2) (((b : ℝ) - (a : ℝ)) / 2)
  have hη : 0 < η := lt_min (half_pos hδpos) (half_pos (sub_pos.mpr hb_gt))
  have hη_delta : η ≤ δ / 2 := min_le_left _ _
  have hη_b : η ≤ ((b : ℝ) - (a : ℝ)) / 2 := min_le_right _ _
  have ha_ge : 0 ≤ (b : ℝ) - η := by linarith [a.2.1]
  have ha_le : (b : ℝ) - η ≤ 1 := by linarith [b.2.2]
  let u : I := ⟨(b : ℝ) - η, ha_ge, ha_le⟩
  refine ⟨u, ?_, ?_, ?_⟩
  · change (a : ℝ) < (b : ℝ) - η
    linarith
  · change (b : ℝ) - η < (b : ℝ)
    linarith
  · have hdist : dist u b < δ := by
      change dist ((b : ℝ) - η) (b : ℝ) < δ
      rw [Real.dist_eq, abs_of_neg (by change (b : ℝ) - η - (b : ℝ) < 0; linarith)]
      linarith
    have := hδ hdist
    rw [Real.dist_eq] at this
    have := (abs_lt.mp this).2
    linarith

private lemma exists_first_le_eq {e : C(I, ℝ)} {a b : I} {c : ℝ}
    (hne : ({u : I | a ≤ u ∧ u ≤ b ∧ e u ≤ c}).Nonempty) (ha : c ≤ e a) :
    ∃ w', a ≤ w' ∧ w' ≤ b ∧ e w' = c ∧ ∀ u ∈ Set.Ico a w', e w' < e u := by
  set S : Set I := {u : I | a ≤ u ∧ u ≤ b ∧ e u ≤ c} with hS
  have hbdd : BddBelow S := ⟨a, by rintro u ⟨hu, _, _⟩; exact hu⟩
  have hclosed : IsClosed S := by
    have h1 : IsClosed {u : I | a ≤ u} := isClosed_le continuous_const continuous_id
    have h2 : IsClosed {u : I | u ≤ b} := isClosed_le continuous_id continuous_const
    have h3 : IsClosed {u : I | e u ≤ c} := isClosed_le e.continuous continuous_const
    exact h1.inter (h2.inter h3)
  set w' : I := sInf S
  have hmem : w' ∈ S := hclosed.csInf_mem hne hbdd
  have hgt : ∀ u ∈ Set.Ico a w', c < e u := by
    intro u hu
    by_contra hnot
    have hle : e u ≤ c := le_of_not_gt hnot
    have huS : u ∈ S := ⟨hu.1, le_trans hu.2.le hmem.2.1, hle⟩
    have hleu : w' ≤ u := csInf_le hbdd huS
    exact not_le_of_gt hu.2 hleu
  have heq : e w' = c := by
    apply le_antisymm hmem.2.2
    by_contra hnot
    have hlt : e w' < c := lt_of_not_ge hnot
    have haw' : a < w' := by
      apply lt_of_le_of_ne hmem.1
      intro h
      rw [← h] at hlt
      linarith
    obtain ⟨u, hau, huw', hult⟩ := exists_between_lt_of_cont_left haw' hlt
    have hgtu := hgt u ⟨hau.le, huw'⟩
    linarith
  exact ⟨w', hmem.1, hmem.2.1, heq, fun u hu => by rw [heq]; exact hgt u hu⟩

private lemma IsRadialJump.a₁_pos {e z : C(I, ℝ)} {D : C(I × I, ℝ)}
    (h : IsLimitCode e z D) {a₁ a₂ m : I} {ω : ℝ → I}
    (hω : IsRadialJump e z D a₁ a₂ m ω) : 0 < a₁ := by
  by_contra hle
  have ha₁0 : a₁ = 0 := le_antisymm (le_of_not_gt hle) a₁.2.1
  have heq : e a₁ = e a₂ := e_eq_of_codingDist_zero hω.codingDist_eq_zero
  have he0 : e a₂ = 0 := by
    rw [ha₁0, h.contour_zero] at heq
    exact heq.symm
  have hmem : a₂ ∈ Ioo (0 : I) 1 :=
    ⟨by rw [← ha₁0]; exact hω.lt, hω.lt_least.trans_le m.2.2⟩
  have hpos : 0 < e a₂ := h.contour_pos a₂ hmem
  linarith

private lemma IsPseudoDist.eq_of_dist_eq_zero_left {M : Type*} {D : M → M → ℝ}
    (hD : IsPseudoDist D) {s t u : M} (h : D s t = 0) : D u s = D u t := by
  apply le_antisymm
  · have h1 := hD.triangle u t s
    rw [hD.symm t s, h, add_zero] at h1
    exact h1
  · have h1 := hD.triangle u s t
    rw [h, add_zero] at h1
    exact h1

private lemma IsPseudoDist.eq_of_dist_eq_zero_right {M : Type*} {D : M → M → ℝ}
    (hD : IsPseudoDist D) {s t u : M} (h : D s t = 0) : D s u = D t u := by
  rw [hD.symm s u, hD.symm t u]
  exact hD.eq_of_dist_eq_zero_left h

private lemma IsRadialJump.dist_zero_a₁ {e z : C(I, ℝ)} {D : C(I × I, ℝ)}
    {a₁ a₂ m : I} {ω : ℝ → I} (hω : IsRadialJump e z D a₁ a₂ m ω) :
    D (0, a₁) = -z a₁ := by
  have hmem : -z a₁ ∈ Icc (0 : ℝ) (-z a₁) := ⟨by linarith [hω.label_neg], le_rfl⟩
  calc
    D (0, a₁) = D (0, ω (-z a₁)) := by rw [hω.path_end]
    _ = -z a₁ := hω.dist_zero_path (-z a₁) hmem

private lemma IsRadialJump.t₀_pos {e z : C(I, ℝ)} {D : C(I × I, ℝ)}
    {a₁ a₂ m : I} {ω : ℝ → I} (hω : IsRadialJump e z D a₁ a₂ m ω) :
    0 < -z a₁ := by
  linarith [hω.label_neg]

private lemma IsRadialJump.t₀_le {e z : C(I, ℝ)} {D : C(I × I, ℝ)} {K α : ℝ}
    (hK : ∀ s t : I, D (s, t) ≤ K * |(s : ℝ) - t| ^ α) {a₁ a₂ m : I} {ω : ℝ → I}
    (hω : IsRadialJump e z D a₁ a₂ m ω) :
    -z a₁ ≤ K * (a₁ : ℝ) ^ α := by
  have h := hK 0 a₁
  have habs : |((0 : I) : ℝ) - (a₁ : ℝ)| = (a₁ : ℝ) := by
    rw [show ((0 : I) : ℝ) = 0 from rfl, zero_sub, abs_neg, abs_of_nonneg a₁.2.1]
  rw [habs, hω.dist_zero_a₁] at h
  exact h

private lemma IsRadialJump.K_pos {e z : C(I, ℝ)} {D : C(I × I, ℝ)} {K α : ℝ}
    (hK : ∀ s t : I, D (s, t) ≤ K * |(s : ℝ) - t| ^ α) {a₁ a₂ m : I}
    {ω : ℝ → I} (hω : IsRadialJump e z D a₁ a₂ m ω) (ha₁ : 0 < a₁) : 0 < K := by
  have hp : 0 < (a₁ : ℝ) ^ α := Real.rpow_pos_of_pos (by exact ha₁) α
  have hpos : 0 < K * (a₁ : ℝ) ^ α := by
    have := hω.t₀_le hK
    linarith [hω.t₀_pos]
  by_contra hnot
  have hKle : K ≤ 0 := le_of_not_gt hnot
  have : K * (a₁ : ℝ) ^ α ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hKle hp.le
  linarith

private lemma IsRadialJump.exists_lt_on_Icc {e z : C(I, ℝ)} {D : C(I × I, ℝ)}
    (h : IsLimitCode e z D) {a₁ a₂ m : I} {ω : ℝ → I}
    (hω : IsRadialJump e z D a₁ a₂ m ω) :
    ∃ s ∈ Icc a₂ m, e s < e a₁ := by
  by_contra hnot
  have hge : ∀ s ∈ Icc a₂ m, e a₁ ≤ e s := by
    intro s hs
    exact le_of_not_gt (fun hlt => hnot ⟨s, hs, hlt⟩)
  have ha₁0 : 0 < a₁ := hω.a₁_pos h
  have ha₁1 : a₁ < 1 := hω.lt.trans (hω.lt_least.trans_le m.2.2)
  have hea₁ : 0 < e a₁ := h.contour_pos a₁ ⟨ha₁0, ha₁1⟩
  have hea₂ : e a₂ = e a₁ := (e_eq_of_codingDist_zero hω.codingDist_eq_zero).symm
  have hem : e a₁ ≤ e m := hge m ⟨le_of_lt hω.lt_least, le_rfl⟩
  have hm1 : m < 1 := by
    apply lt_of_le_of_ne m.2.2
    intro hm
    have hmI : m = 1 := Subtype.ext (by simpa using hm)
    have : e m = 0 := by rw [hmI, h.contour_one]
    linarith
  have hne : ({u : I | m ≤ u ∧ u ≤ 1 ∧ e u ≤ e a₁}).Nonempty := by
    refine ⟨1, le_of_lt hm1, le_rfl, ?_⟩
    rw [h.contour_one]
    exact hea₁.le
  obtain ⟨a₃, hma₃, ha₃1, hea₃, hfirst⟩ := exists_first_le_eq hne hem
  have ha₂a₃ : a₂ < a₃ := hω.lt_least.trans_le hma₃
  have hzero₂₃ : codingDist e a₂ a₃ = 0 := by
    apply codingDist_zero_of_e_ge (le_of_lt ha₂a₃)
    · intro s has hsa₃
      by_cases hsm : s ≤ m
      · have := hge s ⟨has, hsm⟩
        linarith
      · have hms : m < s := lt_of_not_ge hsm
        by_cases hsa : s = a₃
        · rw [hsa, hea₃]
          linarith
        · have hslt : s < a₃ := lt_of_le_of_ne hsa₃ hsa
          have := hfirst s ⟨hms.le, hslt⟩
          rw [hea₃] at this
          linarith
    · rw [hea₃, hea₂]
  let f : ℝ → I := treeArc e a₂ 0
  let B : ℝ := codingDist e a₂ 0
  have h0B : (0 : ℝ) < B := by
    have hcomm : codingDist e a₂ 0 = codingDist e 0 a₂ := codingDist_comm e a₂ 0
    have hval : codingDist e 0 a₂ = e a₂ := codingDist_zero_time h.contour_zero (e_nonneg h) a₂
    change 0 < codingDist e a₂ 0
    rw [hcomm, hval]
    linarith
  have harc : IsTreeArc e f 0 B := isTreeArc_treeArc (e := e) h.contour_zero (e_nonneg h) a₂ 0
  have hfa₂ : codingDist e (f 0) a₂ = 0 := codingDist_treeArc_zero (e := e) a₂ 0
  obtain ⟨w, hwMem, hzw⟩ := h.branch_exists_lt a₁ a₂ a₃ hω.lt ha₂a₃
    hω.codingDist_eq_zero hzero₂₃ f 0 B h0B harc hfa₂
  have hw0 : (0 : ℝ) < w := hwMem.1
  have hwB : w ≤ B := hwMem.2
  have hz₂ : z a₂ = z a₁ := by
    have hD0 : D (a₁, a₂) = 0 := h.eq_zero_of_codingDist a₁ a₂ hω.codingDist_eq_zero
    have habs := h.abs_sub_le a₁ a₂
    rw [hD0] at habs
    have hsub : z a₁ - z a₂ = 0 := abs_nonpos_iff.mp habs
    linarith
  have hsum : codingDist e a₂ (f w) + codingDist e (f w) 0 = codingDist e a₂ 0 := by
    have h1 : codingDist e a₂ (f w) = codingDist e (f 0) (f w) :=
      codingDist_eq_left_of_zero (by rw [codingDist_comm]; exact hfa₂) (f w)
    have hfB0 : codingDist e (f B) 0 = 0 :=
      codingDist_treeArc_codingDist (e := e) h.contour_zero (e_nonneg h) a₂ 0
    have h2 : codingDist e (f w) 0 = codingDist e (f w) (f B) :=
      (codingDist_eq_right_of_zero hfB0 (f w)).symm
    have hfwB' : codingDist e (f w) (f B) = B - w := by
      have h := harc w ⟨hw0.le, hwB⟩ B ⟨h0B.le, le_rfl⟩
      rw [abs_of_nonpos (sub_nonpos.mpr hwB)] at h
      linarith
    have h0w : codingDist e (f 0) (f w) = w := by
      have h := harc 0 ⟨le_rfl, h0B.le⟩ w ⟨hw0.le, hwB⟩
      rw [zero_sub, abs_neg, abs_of_pos hw0] at h
      exact h
    rw [h1, h2, hfwB', h0w]
    dsimp [B]
    ring
  have hsub := h.sub_le a₂ (f w) 0 hsum
  have hlt : -z a₁ < D (a₂, 0) := by
    have hval : -z a₁ < z a₂ + z 0 - 2 * z (f w) := by
      rw [h.label_zero, ← hz₂]
      nlinarith [hzw]
    linarith
  have hD0 : D (a₁, a₂) = 0 := h.eq_zero_of_codingDist a₁ a₂ hω.codingDist_eq_zero
  have h02 : D (0, a₂) = D (0, a₁) :=
    (h.isPseudoDist.eq_of_dist_eq_zero_left hD0).symm
  have hDeq : D (a₂, 0) = -z a₁ := by
    calc
      D (a₂, 0) = D (0, a₂) := h.isPseudoDist.symm a₂ 0
      _ = D (0, a₁) := h02
      _ = -z a₁ := hω.dist_zero_a₁
  linarith

private lemma IsRadialJump.min_lt {e z : C(I, ℝ)} {D : C(I × I, ℝ)}
    (h : IsLimitCode e z D) {a₁ a₂ m : I} {ω : ℝ → I}
    (hω : IsRadialJump e z D a₁ a₂ m ω) :
    intervalMin e a₂ m < e a₁ := by
  obtain ⟨s, hs, hes⟩ := hω.exists_lt_on_Icc h
  have hmem : s ∈ uIcc a₂ m := by
    rw [uIcc_of_le (le_of_lt hω.lt_least)]
    exact hs
  have hle := intervalMin_le e a₂ m hmem
  linarith

-- Simplifying the radial-jump removal conditions takes many heartbeats.
set_option maxHeartbeats 400000 in
/-- **A jump over a subtree is seen without the subtree.** Let the greatest path to the time of
least label jump over the times of a subtree, between `a₁` and `a₂`. Remove a part of the tree
that contains a time `k` just before `a₁` and a time `v` between `a₁` and `a₂`, and whose root is
visited between them. Then its root is visited within `ρ` of `k`, and the time where it was grafted
is near the greatest radial points of what remains, at the scale `ρ ^ α` given by the modulus of
continuity of the distances. -/
theorem IsLimitCode.exists_forall_isNearRadial {e z : C(I, ℝ)} {D : C(I × I, ℝ)}
    (h : IsLimitCode e z D) {K α : ℝ} (hα : 0 < α)
    (hK : ∀ s t : I, D (s, t) ≤ K * |(s : ℝ) - t| ^ α)
    {a₁ a₂ m : I} {ω : ℝ → I} (hω : IsRadialJump e z D a₁ a₂ m ω) :
    ∃ (i : ℕ) (ρ₀ : ℝ), 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ → ∀ k v : I,
      (a₁ : ℝ) - ρ < k → k < a₁ → a₁ < v → v < a₂ →
      ∀ (β₁ β₂ b : I) (z₀ : C(I, ℝ)) (D₀ : C(I × I, ℝ)) (u : I),
        IsRemoval e z D k v β₁ β₂ b z₀ D₀ u →
        |(k : ℝ) - b| < ρ ∧ IsNearRadial z₀ D₀ i (i * ρ ^ α) u := by
  let t₀ : ℝ := -z a₁
  have ht₀ : 0 < t₀ := hω.t₀_pos
  have ha₁0 : 0 < a₁ := hω.a₁_pos h
  have ha₁1 : a₁ < 1 := hω.lt.trans (hω.lt_least.trans_le m.2.2)
  have hea₁ : 0 < e a₁ := h.contour_pos a₁ ⟨ha₁0, ha₁1⟩
  have hKpos : 0 < K := hω.K_pos hK ha₁0
  have hμ_lt : intervalMin e a₂ m < e a₁ := hω.min_lt h
  let c : ℝ := min 1 ((t₀ / (2 * K)) ^ (1 / α))
  have hc_pos : 0 < c := by
    dsimp [c]
    exact lt_min zero_lt_one
      (Real.rpow_pos_of_pos (div_pos ht₀ (by linarith : 0 < 2 * K)) (1 / α))
  have hc_le_one : c ≤ 1 := min_le_left _ _
  have hc_le : c ≤ (t₀ / (2 * K)) ^ (1 / α) := min_le_right _ _
  let C : ℝ := c ^ (1 / 4 : ℝ)
  have hC_pos : 0 < C := by
    dsimp [C]
    exact Real.rpow_pos_of_pos hc_pos (1 / 4 : ℝ)
  let i : ℕ := ⌈max (2 * K) t₀ / C⌉₊
  have hi_ge : max (2 * K) t₀ / C ≤ (i : ℝ) := by
    simpa [i] using (Nat.le_ceil (max (2 * K) t₀ / C))
  have hi2K : 2 * K ≤ (i : ℝ) * C := by
    have h := (div_le_iff₀ hC_pos).mp hi_ge
    exact (le_max_left (2 * K) t₀).trans h
  have hit₀ : t₀ ≤ (i : ℝ) * C := by
    have h := (div_le_iff₀ hC_pos).mp hi_ge
    exact (le_max_right (2 * K) t₀).trans h
  -- neighbourhood of `a₁` where `e` is above `intervalMin e a₂ m`
  have hδex : ∃ δ : ℝ, 0 < δ ∧ ∀ s : I, dist s a₁ < δ → e s > intervalMin e a₂ m := by
    have hcont := Metric.continuousAt_iff.mp (e.continuous.continuousAt (x := a₁))
      (e a₁ - intervalMin e a₂ m) (sub_pos.mpr hμ_lt)
    obtain ⟨δ, hδpos, hδ⟩ := hcont
    refine ⟨δ, hδpos, fun s hs => ?_⟩
    have hdist := hδ hs
    rw [Real.dist_eq, abs_lt] at hdist
    linarith [hdist.2]
  obtain ⟨δ, hδpos, hδ⟩ := hδex
  let ρ₁ : ℝ := (t₀ / (8 * K)) ^ (1 / α)
  have hρ₁pos : 0 < ρ₁ := Real.rpow_pos_of_pos
    (div_pos ht₀ (by linarith : 0 < 8 * K)) (1 / α)
  have hρ₁pow : ρ₁ ^ α = t₀ / (8 * K) := by
    change ((t₀ / (8 * K)) ^ (1 / α)) ^ α = t₀ / (8 * K)
    rw [← Real.rpow_mul (div_pos ht₀ (by linarith : 0 < 8 * K)).le,
      div_mul_cancel₀ (1 : ℝ) (ne_of_gt hα), Real.rpow_one]
  let ρ₂ : ℝ := (t₀ / (4 * ((i : ℝ) + 1))) ^ (1 / α)
  have hρ₂pos : 0 < ρ₂ := Real.rpow_pos_of_pos
    (div_pos ht₀ (by positivity : 0 < 4 * ((i : ℝ) + 1))) (1 / α)
  have hρ₂pow : ρ₂ ^ α = t₀ / (4 * ((i : ℝ) + 1)) := by
    change ((t₀ / (4 * ((i : ℝ) + 1))) ^ (1 / α)) ^ α = t₀ / (4 * ((i : ℝ) + 1))
    rw [← Real.rpow_mul (div_pos ht₀ (by positivity : 0 < 4 * ((i : ℝ) + 1))).le,
      div_mul_cancel₀ (1 : ℝ) (ne_of_gt hα), Real.rpow_one]
  let ρ₀ : ℝ := min δ (min ρ₁ ρ₂)
  have hρ₀pos : 0 < ρ₀ := lt_min hδpos (lt_min hρ₁pos hρ₂pos)
  refine ⟨i, ρ₀, hρ₀pos, ?_⟩
  intro ρ hρ0 hρρ0 k v hk hk1 hv1 hv2 β₁ β₂ b z₀ D₀ u hR
  have hρδ : ρ < δ := lt_of_lt_of_le hρρ0 (min_le_left _ _)
  have hρρ₁ : ρ < ρ₁ := lt_of_lt_of_le hρρ0 ((min_le_right _ _).trans (min_le_left _ _))
  have hρρ₂ : ρ < ρ₂ := lt_of_lt_of_le hρρ0 ((min_le_right _ _).trans (min_le_right _ _))
  -- order of the removed interval
  have hβ₁k : β₁ ≤ k := hR.left_mem.1
  have hβ₂k : k ≤ β₂ := hR.left_mem.2
  have hβ₁v : β₁ ≤ v := hR.right_mem.1
  have hvβ₂ : v ≤ β₂ := hR.right_mem.2
  have hβ₁a₁ : β₁ < a₁ := lt_of_le_of_lt hβ₁k hk1
  have ha₁v : a₁ < v := hv1
  have ha₁β₂ : a₁ < β₂ := hv1.trans_le hvβ₂
  have hβ₁β₂ : β₁ < β₂ := hβ₁a₁.trans ha₁β₂
  have ha₂m : a₂ < m := hω.lt_least
  have hβ₁a₂ : β₁ < a₂ := hβ₁a₁.trans hω.lt
  let d : ℝ := (β₂ : ℝ) - (β₁ : ℝ)
  let lam : ℝ := 1 - d
  have hlam_le_one : lam ≤ 1 := by
    have hd : 0 ≤ d := sub_nonneg.mpr (le_of_lt hβ₁β₂)
    dsimp [lam]
    linarith
  -- `k ≤ b ≤ a₁`, hence `|k - b| < ρ`
  have hkv : k < v := hk1.trans hv1
  have hbmem : k ≤ b ∧ b ≤ v := by
    have hbm := hR.mem_uIcc
    rw [uIcc_of_le (le_of_lt hkv)] at hbm
    exact hbm
  have hbk : k ≤ b := hbmem.1
  have hbv : b ≤ v := hbmem.2
  have hba₁ : b ≤ a₁ := by
    by_contra hnot
    have ha₁b : a₁ < b := lt_of_not_ge hnot
    have hba₂ : b < a₂ := lt_of_le_of_lt hbv hv2
    have hβ₁b : β₁ < b := hβ₁a₁.trans ha₁b
    have hbβ₂ : b ≤ β₂ := hbv.trans hvβ₂
    have hb_mem : b ∈ Icc β₁ β₂ := ⟨le_of_lt hβ₁b, hbβ₂⟩
    have hβ₁a₁_mem : a₁ ∈ Icc β₁ β₂ := ⟨le_of_lt hβ₁a₁, le_of_lt ha₁β₂⟩
    have heβ₁a₁ : e β₁ ≤ e a₁ := hR.contour_le a₁ hβ₁a₁_mem
    have hea₁b : e a₁ = e b := by
      -- `a₁ < b < a₂` and `codingDist e a₁ a₂ = 0`
      have hge_a₁ : e a₁ ≤ e b :=
        e_ge_of_codingDist_zero (le_of_lt hω.lt) hω.codingDist_eq_zero
          (le_of_lt ha₁b) (le_of_lt hba₂)
      have heb : e b = e β₁ := hR.contour_eq
      have hge_β₁ : e b ≤ e a₁ := by rw [heb]; exact heβ₁a₁
      exact le_antisymm hge_a₁ hge_β₁
    have hβ₁a₁_zero : codingDist e β₁ a₁ = 0 := by
      apply codingDist_zero_of_e_ge (le_of_lt hβ₁a₁)
      · intro s hβ₁s hsa₁
        exact hR.contour_le s ⟨hβ₁s, hsa₁.trans (le_of_lt ha₁β₂)⟩
      · rw [hea₁b, hR.contour_eq]
    have ha₁b_zero : codingDist e a₁ b = 0 := by
      apply codingDist_zero_of_e_ge (le_of_lt ha₁b)
      · intro s has hsb
        exact e_ge_of_codingDist_zero (le_of_lt hω.lt) hω.codingDist_eq_zero has
          (hsb.trans hba₂.le)
      · exact hea₁b
    have hba₂_zero : codingDist e b a₂ = 0 := by
      apply codingDist_zero_of_e_ge (le_of_lt hba₂)
      · intro s hbs hsa₂
        have hge := e_ge_of_codingDist_zero (le_of_lt hω.lt) hω.codingDist_eq_zero
          (le_trans ha₁b.le hbs) hsa₂
        rw [← hea₁b]
        exact hge
      · rw [← hea₁b, e_eq_of_codingDist_zero hω.codingDist_eq_zero]
    exact h.not_four_visits β₁ a₁ b a₂ hβ₁a₁ ha₁b hba₂
      ⟨hβ₁a₁_zero, ha₁b_zero, hba₂_zero⟩
  have hkb_abs : |(k : ℝ) - b| < ρ := by
    have hk_le_b : (k : ℝ) ≤ (b : ℝ) := hbk
    have hb_le_a₁ : (b : ℝ) ≤ (a₁ : ℝ) := hba₁
    have hk_gt : (a₁ : ℝ) - ρ < (k : ℝ) := hk
    rw [abs_of_nonpos (sub_nonpos.mpr hk_le_b)]
    linarith
  -- the root of the removed part is near `a₁`
  have hb_mem : b ∈ Icc β₁ β₂ := ⟨le_trans hβ₁k hbk, hbv.trans hvβ₂⟩
  have hβ₁b_zero : codingDist e β₁ b = 0 := by
    apply codingDist_zero_of_e_ge hb_mem.1
    · intro s hβ₁s hsb
      exact hR.contour_le s ⟨hβ₁s, hsb.trans hb_mem.2⟩
    · exact hR.contour_eq.symm
  have hzβ₁b : z β₁ = z b := z_eq_of_codingDist_zero h hβ₁b_zero
  have hDβ₁b : D (β₁, b) = 0 := h.eq_zero_of_codingDist β₁ b hβ₁b_zero
  have hb_a₁_abs : |(b : ℝ) - a₁| < ρ := by
    have hb_le : (b : ℝ) ≤ (a₁ : ℝ) := hba₁
    have hb_gt : (a₁ : ℝ) - ρ < (b : ℝ) := lt_of_lt_of_le hk hbk
    rw [abs_of_nonpos (sub_nonpos.mpr hb_le)]
    linarith
  have hDba₁ : D (b, a₁) ≤ K * ρ ^ α := by
    have hle := hK b a₁
    have hpow : |(b : ℝ) - a₁| ^ α ≤ ρ ^ α :=
      Real.rpow_le_rpow (abs_nonneg _) hb_a₁_abs.le hα.le
    have hmul : K * |(b : ℝ) - a₁| ^ α ≤ K * ρ ^ α :=
      mul_le_mul_of_nonneg_left hpow hKpos.le
    exact hle.trans hmul
  have hDβ₁a₁ : D (β₁, a₁) ≤ K * ρ ^ α := by
    have htri := h.isPseudoDist.triangle β₁ b a₁
    rw [hDβ₁b, zero_add] at htri
    exact htri.trans hDba₁
  have hnzβ₁ : t₀ - K * ρ ^ α ≤ -z β₁ := by
    have habs := h.abs_sub_le β₁ a₁
    rw [abs_le] at habs
    dsimp [t₀]
    linarith [habs.2, hDβ₁a₁]
  have h2Kpow : 2 * K * ρ ^ α ≤ t₀ / 4 := by
    have hρpow_lt : ρ ^ α < ρ₁ ^ α :=
      Real.rpow_lt_rpow hρ0.le hρρ₁ hα
    rw [hρ₁pow] at hρpow_lt
    have : K * ρ ^ α < K * (t₀ / (8 * K)) := mul_lt_mul_of_pos_left hρpow_lt hKpos
    have : K * ρ ^ α < t₀ / 8 := by
      have : K * (t₀ / (8 * K)) = t₀ / 8 := by field_simp
      linarith
    linarith
  have hKpow_le : K * ρ ^ α ≤ t₀ / 4 := by linarith
  have hε₀_pos : 0 < K * ρ ^ α := mul_pos hKpos (Real.rpow_pos_of_pos hρ0 α)
  -- lower bounds on `β₁`, `lam`, `θ`
  have hβ₁_ge_c : c ≤ β₁ := by
    have hzpos : 0 < -z β₁ := by
      have : t₀ - K * ρ ^ α ≥ t₀ / 2 := by linarith [hKpow_le]
      linarith [hnzβ₁]
    have habs : -(z β₁) = |z 0 - z β₁| := by
      rw [h.label_zero, zero_sub, abs_neg, abs_of_neg (by linarith : z β₁ < 0)]
    have h0β₁ := h.abs_sub_le 0 β₁
    have hK0 := hK 0 β₁
    have habs0 : |((0 : I) : ℝ) - (β₁ : ℝ)| = (β₁ : ℝ) := by
      rw [show ((0 : I) : ℝ) = 0 from rfl, zero_sub, abs_neg, abs_of_nonneg β₁.2.1]
    have hle : t₀ / 2 ≤ K * β₁ ^ α := by
      have h1 : t₀ / 2 ≤ -z β₁ := by linarith
      have h2 : -z β₁ ≤ D (0, β₁) := by
        rw [← habs] at h0β₁
        exact h0β₁
      have h3 : D (0, β₁) ≤ K * β₁ ^ α := by
        rw [habs0] at hK0
        exact hK0
      linarith
    have hβpow : t₀ / (2 * K) ≤ β₁ ^ α := by
      rw [div_le_iff₀ (by positivity : 0 < 2 * K)]
      have : K * β₁ ^ α * 2 ≥ t₀ := by linarith
      linarith
    have hbase_nonneg : 0 ≤ (t₀ / (2 * K)) ^ (1 / α) :=
      Real.rpow_nonneg (div_pos ht₀ (by linarith : 0 < 2 * K)).le _
    have hle_rpow : (t₀ / (2 * K)) ^ (1 / α) ≤ β₁ := by
      rw [← Real.rpow_le_rpow_iff hbase_nonneg β₁.2.1 hα]
      rw [← Real.rpow_mul (div_pos ht₀ (by linarith : 0 < 2 * K)).le,
        div_mul_cancel₀ (1 : ℝ) (ne_of_gt hα), Real.rpow_one]
      exact hβpow
    exact hc_le.trans hle_rpow
  have hlam_ge : β₁ ≤ lam := by
    have hβ₂1 : (β₂ : ℝ) ≤ 1 := β₂.2.2
    dsimp [d, lam]
    linarith
  have hlam_pos : 0 < lam := lt_of_lt_of_le (lt_of_lt_of_le hc_pos hβ₁_ge_c) hlam_ge
  let θ : ℝ := lam ^ (1 / 4 : ℝ)
  have hθ_pos : 0 < θ := Real.rpow_pos_of_pos hlam_pos (1 / 4 : ℝ)
  have hθ_ge : C ≤ θ := by
    have hcβ : c ≤ lam := le_trans hβ₁_ge_c hlam_ge
    have := Real.rpow_le_rpow hc_pos.le hcβ (by norm_num : (0 : ℝ) ≤ (1 / 4 : ℝ))
    simpa [C, θ] using this
  have hθ_le_one : θ ≤ 1 := by
    have := Real.rpow_le_rpow hlam_pos.le hlam_le_one (by norm_num : (0 : ℝ) ≤ (1 / 4 : ℝ))
    simpa [θ] using this
  have hε₀θ : 2 * (K * ρ ^ α) ≤ (i : ℝ) * ρ ^ α * θ := by
    have h1 : 2 * K ≤ (i : ℝ) * θ :=
      hi2K.trans (mul_le_mul_of_nonneg_left hθ_ge (Nat.cast_nonneg i))
    have h2 : 2 * K * ρ ^ α ≤ (i : ℝ) * θ * ρ ^ α :=
      mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hρ0.le α)
    linarith
  have ht₀θ : t₀ / θ ≤ (i : ℝ) := by
    rw [div_le_iff₀ hθ_pos]
    have h1 : t₀ ≤ (i : ℝ) * C := hit₀
    have h2 : (i : ℝ) * C ≤ (i : ℝ) * θ := mul_le_mul_of_nonneg_left hθ_ge (Nat.cast_nonneg i)
    linarith
  -- `β₂ < m`
  have hβ₂m : β₂ < m := by
    by_contra hnot
    have hmβ₂ : m ≤ β₂ := le_of_not_gt hnot
    have hμ_attained : ∃ r ∈ Icc a₂ m, e r = intervalMin e a₂ m := by
      obtain ⟨r, hr, hmin⟩ := exists_intervalMin e a₂ m
      rw [uIcc_of_le (le_of_lt ha₂m)] at hr
      exact ⟨r, hr, hmin.symm⟩
    obtain ⟨r, hr, hre⟩ := hμ_attained
    have hrβ₂ : r ∈ Icc β₁ β₂ :=
      ⟨le_trans (le_of_lt hβ₁a₂) hr.1, hr.2.trans hmβ₂⟩
    have hebr : e b ≤ e r := by
      rw [hR.contour_eq]
      exact hR.contour_le r hrβ₂
    have hμb : intervalMin e a₂ m < e b := by
      have hb_gt : (a₁ : ℝ) - ρ < (b : ℝ) := lt_of_lt_of_le hk hbk
      have hdist : dist b a₁ < δ := by
        rw [Subtype.dist_eq, Real.dist_eq]
        rw [abs_of_nonpos (sub_nonpos.mpr (show (b : ℝ) ≤ (a₁ : ℝ) from hba₁))]
        linarith
      exact hδ b hdist
    have hμr : intervalMin e a₂ m ≤ e r := by
      have hrmem : r ∈ uIcc a₂ m := by
        rw [uIcc_of_le (le_of_lt ha₂m)]
        exact hr
      exact intervalMin_le e a₂ m hrmem
    linarith
  -- `ω r ≤ β₁` for `0 ≤ r ≤ t₀ - 2 ε₀`
  have hω_le_β₁ : ∀ r : ℝ, 0 ≤ r → r ≤ t₀ - 2 * (K * ρ ^ α) → ω r ≤ β₁ := by
    intro r hr0 hrle
    have hε₀pos : 0 < K * ρ ^ α :=
      mul_pos hKpos (Real.rpow_pos_of_pos hρ0 α)
    have hbound_pos : 0 < t₀ - 2 * (K * ρ ^ α) := by linarith
    have hrt₀ : r ≤ -z a₁ := by
      have : t₀ - 2 * (K * ρ ^ α) ≤ t₀ := by linarith
      dsimp [t₀] at this
      linarith
    have hmem : r ∈ Icc 0 (-z a₁) := ⟨hr0, hrt₀⟩
    have hωt_a₁ : ω r ≤ a₁ := hω.path_le r hmem
    by_contra hnot
    have hβ₁ω : β₁ < ω r := lt_of_not_ge hnot
    have hωβ₂ : ω r ∈ Icc β₁ β₂ :=
      ⟨le_of_lt hβ₁ω, hωt_a₁.trans (le_of_lt ha₁β₂)⟩
    have hsum : codingDist e 0 β₁ + codingDist e β₁ (ω r) =
        codingDist e 0 (ω r) := by
      rw [codingDist_zero_time h.contour_zero (e_nonneg h) β₁,
        codingDist_removed_root hR hωβ₂,
        codingDist_zero_time h.contour_zero (e_nonneg h) (ω r)]
      ring
    have hsub := h.sub_le 0 β₁ (ω r) hsum
    have hz0 : z 0 = 0 := h.label_zero
    have hzω : z (ω r) = -r := hω.label_path r hmem
    have hD0ω : D (0, ω r) = r := hω.dist_zero_path r hmem
    have hle : -z β₁ ≤ r := by linarith
    have hge : t₀ - K * ρ ^ α ≤ -z β₁ := hnzβ₁
    linarith
  -- a section of the remaining tree and its scales
  let ε : ℝ := (i : ℝ) * ρ ^ α
  have hi_pos : 0 < i := by
    by_contra hnot
    have hi0 : i = 0 := Nat.eq_zero_of_not_pos hnot
    have : 2 * K ≤ 0 := by simpa [hi0] using hi2K
    linarith
  have hε_pos : 0 < ε :=
    mul_pos (by exact_mod_cast hi_pos : (0 : ℝ) < (i : ℝ))
      (Real.rpow_pos_of_pos hρ0 α)
  have hεθ_pos : 0 < ε * θ := mul_pos hε_pos hθ_pos
  have hε₀θdiv : (K * ρ ^ α) / θ ≤ ε / 2 := by
    have h1 : 2 * (K * ρ ^ α) / θ ≤ ε := by
      rw [div_le_iff₀ hθ_pos]
      nlinarith [hε₀θ]
    have h2 : 2 * ((K * ρ ^ α) / θ) = 2 * (K * ρ ^ α) / θ := by ring
    linarith
  have hε_le : ε ≤ t₀ / 4 := by
    have hpow_lt : ρ ^ α < ρ₂ ^ α := Real.rpow_lt_rpow hρ0.le hρρ₂ hα
    rw [hρ₂pow] at hpow_lt
    have h1 : ε < (i : ℝ) * (t₀ / (4 * ((i : ℝ) + 1))) := by
      dsimp [ε]
      exact mul_lt_mul_of_pos_left hpow_lt
        (by exact_mod_cast hi_pos : (0 : ℝ) < (i : ℝ))
    have h2 : (i : ℝ) * (t₀ / (4 * ((i : ℝ) + 1))) ≤ t₀ / 4 := by
      have hden : 0 < 4 * ((i : ℝ) + 1) := by positivity
      rw [mul_div_assoc', div_le_iff₀ hden]
      have hle : (i : ℝ) ≤ (i : ℝ) + 1 := le_add_of_nonneg_right zero_le_one
      have h3 : (i : ℝ) * t₀ ≤ ((i : ℝ) + 1) * t₀ :=
        mul_le_mul_of_nonneg_right hle ht₀.le
      linarith
    linarith
  have hεθ_le : ε * θ ≤ t₀ / 4 := by
    have h1 : ε * θ ≤ ε * 1 := mul_le_mul_of_nonneg_left hθ_le_one hε_pos.le
    have h2 : ε * 1 ≤ t₀ / 4 := by linarith
    exact h1.trans h2
  let x : ℝ := (t₀ - 2 * (K * ρ ^ α)) / (ε * θ)
  let j : ℕ := ⌊x⌋₊
  have hx_ge_one : (1 : ℝ) ≤ x := by
    rw [show x = (t₀ - 2 * (K * ρ ^ α)) / (ε * θ) from rfl,
      le_div_iff₀ hεθ_pos]
    linarith
  have hj_ge_one : 1 ≤ j := by
    dsimp [j]
    exact Nat.le_floor (by simpa using hx_ge_one)
  have hx_nonneg : 0 ≤ x := le_trans zero_le_one hx_ge_one
  have hxj_le : (j : ℝ) ≤ x := by
    dsimp [j]
    exact Nat.floor_le hx_nonneg
  have hxj_lt : x < (j : ℝ) + 1 := by
    dsimp [j]
    exact Nat.lt_floor_add_one x
  have hx_sub_lt : x - 1 < (j : ℝ) := by
    dsimp [j]
    exact Nat.sub_one_lt_floor x
  have hx_mul : x * (ε * θ) = t₀ - 2 * (K * ρ ^ α) := by
    dsimp [x]
    exact div_mul_cancel₀ (t₀ - 2 * (K * ρ ^ α)) hεθ_pos.ne'
  let r : ℝ := (j : ℝ) * ε * θ
  have hr_le : r ≤ t₀ - 2 * (K * ρ ^ α) := by
    have h1 : (j : ℝ) * (ε * θ) ≤ x * (ε * θ) :=
      mul_le_mul_of_nonneg_right hxj_le hεθ_pos.le
    have h2 : (j : ℝ) * (ε * θ) = r := by dsimp [r]; ring
    linarith [hx_mul]
  have hr_gt : t₀ - 2 * (K * ρ ^ α) - ε * θ < r := by
    have h1 : (x - 1) * (ε * θ) < (j : ℝ) * (ε * θ) :=
      mul_lt_mul_of_pos_right hx_sub_lt hεθ_pos
    rw [sub_mul, one_mul, hx_mul] at h1
    have h2 : (j : ℝ) * (ε * θ) = r := by dsimp [r]; ring
    linarith
  have hr_pos : 0 < r := by
    have : 0 < t₀ - 2 * (K * ρ ^ α) - ε * θ := by linarith
    linarith
  have hr_lt_t₀ : r < t₀ := by
    have := mul_pos hKpos (Real.rpow_pos_of_pos hρ0 α)
    linarith
  have hrmem : r ∈ Icc (0 : ℝ) (-z a₁) := by
    refine ⟨hr_pos.le, ?_⟩
    dsimp [t₀] at hr_lt_t₀
    linarith
  have hRθ : r / θ = (j : ℝ) * ε := by
    dsimp [r]
    exact mul_div_cancel_right₀ ((j : ℝ) * ε) hθ_pos.ne'
  let y : I := ω r
  have hy_le_β₁ : y ≤ β₁ := by
    dsimp [y]
    exact hω_le_β₁ r hr_pos.le hr_le
  let y₀ : I := ⟨(y : ℝ) / lam,
    div_nonneg y.2.1 hlam_pos.le,
    (div_le_one hlam_pos).mpr (le_trans hy_le_β₁ hlam_ge)⟩
  have hy₀_val : (y₀ : ℝ) = (y : ℝ) / lam := rfl
  have hy_time : IsTimeAfterRemoval β₁ β₂ y y₀ := by
    left
    constructor
    · exact hy_le_β₁
    · change lam * (y₀ : ℝ) = (y : ℝ)
      rw [hy₀_val]
      exact mul_div_cancel₀ (y : ℝ) hlam_pos.ne'
  have hlabel_y₀ : θ * z₀ y₀ = z y := by
    have := hR.label_eq y y₀ hy_time
    simpa [θ, lam, d] using this
  have hz₀y₀ : z₀ y₀ = -((j : ℝ) * ε) := by
    have hzy : z y = -r := by
      dsimp [y]
      exact hω.label_path r hrmem
    have hmul : θ * z₀ y₀ = θ * (-((j : ℝ) * ε)) := by
      rw [hlabel_y₀, hzy]
      dsimp [r]
      ring
    exact mul_left_cancel₀ hθ_pos.ne' hmul
  have hβ₂m_lt_m : (β₂ : ℝ) < (m : ℝ) := hβ₂m
  let m₀ : I := ⟨((m : ℝ) - d) / lam,
    div_nonneg (by dsimp [d]; linarith [hβ₂m_lt_m, β₁.2.1]) hlam_pos.le,
    by
      rw [div_le_one hlam_pos]
      dsimp [lam]
      linarith [m.2.2]⟩
  have hm₀_val : (m₀ : ℝ) = ((m : ℝ) - d) / lam := rfl
  have hlam_m₀_val : lam * (m₀ : ℝ) = (m : ℝ) - d := by
    rw [hm₀_val]
    exact mul_div_cancel₀ ((m : ℝ) - d) hlam_pos.ne'
  have hm₀_time : IsTimeAfterRemoval β₁ β₂ m m₀ := by
    right
    constructor
    · exact le_of_lt hβ₂m
    · change lam * (m₀ : ℝ) = (m : ℝ) - d
      exact hlam_m₀_val
  have hlam_m₀_gt : (β₁ : ℝ) < lam * (m₀ : ℝ) := by
    rw [hlam_m₀_val]
    dsimp [d]
    linarith [hβ₂m_lt_m]
  have hd_nonneg : 0 ≤ d := sub_nonneg.mpr (le_of_lt hβ₁β₂)
  have hlam_add_d : lam + d = 1 := by dsimp [lam]; ring
  let smap : I → I := fun t =>
    if h : lam * (t : ℝ) ≤ (β₁ : ℝ) then
      ⟨lam * (t : ℝ), mul_nonneg hlam_pos.le t.2.1, h.trans β₁.2.2⟩
    else
      ⟨lam * (t : ℝ) + d,
        add_nonneg (mul_nonneg hlam_pos.le t.2.1) hd_nonneg,
        by
          have hle := mul_le_mul_of_nonneg_left t.2.2 hlam_pos.le
          linarith⟩
  have hsmap_spec : ∀ t : I, IsTimeAfterRemoval β₁ β₂ (smap t) t := by
    intro t
    by_cases h : lam * (t : ℝ) ≤ (β₁ : ℝ)
    · left
      constructor
      · change (smap t : ℝ) ≤ (β₁ : ℝ)
        have hsmapval : (smap t : ℝ) = lam * (t : ℝ) := by simp [smap, h]
        rw [hsmapval]
        exact h
      · change lam * (t : ℝ) = (smap t : ℝ)
        simp [smap, h]
    · right
      have hgt : (β₁ : ℝ) < lam * (t : ℝ) := lt_of_not_ge h
      have hsmapval : (smap t : ℝ) = lam * (t : ℝ) + d := by simp [smap, h]
      constructor
      · change (β₂ : ℝ) ≤ (smap t : ℝ)
        rw [hsmapval]
        dsimp [d] at hgt ⊢
        linarith
      · change lam * (t : ℝ) = (smap t : ℝ) - d
        rw [hsmapval]
        ring
  have hsmap_m₀ : smap m₀ = m := by
    apply Subtype.ext
    have hsmapval : (smap m₀ : ℝ) = lam * (m₀ : ℝ) + d := by
      simp [smap, not_le.mpr hlam_m₀_gt]
    rw [hsmapval, hlam_m₀_val]
    ring
  have hsmap_le_m : ∀ t : I, t ≤ m₀ → smap t ≤ m := by
    intro t ht
    have h1 : lam * (t : ℝ) ≤ lam * (m₀ : ℝ) :=
      mul_le_mul_of_nonneg_left ht hlam_pos.le
    have hm_eq : (m : ℝ) = lam * (m₀ : ℝ) + d := by linarith
    by_cases h : lam * (t : ℝ) ≤ (β₁ : ℝ)
    · have hsmapval : (smap t : ℝ) = lam * (t : ℝ) := by simp [smap, h]
      change (smap t : ℝ) ≤ (m : ℝ)
      rw [hsmapval, hm_eq]
      linarith
    · have hsmapval : (smap t : ℝ) = lam * (t : ℝ) + d := by simp [smap, h]
      change (smap t : ℝ) ≤ (m : ℝ)
      rw [hsmapval, hm_eq]
      linarith
  have hy₀_le_m₀ : y₀ ≤ m₀ := by
    have hβ₁_lt_md : (β₁ : ℝ) < (m : ℝ) - d := by
      dsimp [d]
      linarith
    have h1 : (y : ℝ) ≤ (m : ℝ) - d := le_of_lt (lt_of_le_of_lt hy_le_β₁ hβ₁_lt_md)
    have h2 : (y : ℝ) / lam ≤ ((m : ℝ) - d) / lam :=
      div_le_div_of_nonneg_right h1 hlam_pos.le
    change (y₀ : ℝ) ≤ (m₀ : ℝ)
    rw [hy₀_val, hm₀_val]
    exact h2
  have hβ₁_lt_md : (β₁ : ℝ) < (m : ℝ) - d := by
    dsimp [d]
    linarith [hβ₂m_lt_m]
  -- the radial point `y₀` of the remaining tree
  let scale : I → I := fun s =>
    if h : (s : ℝ) / lam ≤ 1 then
      ⟨(s : ℝ) / lam, div_nonneg s.2.1 hlam_pos.le, h⟩
    else 0
  have hscale_val : ∀ s : I, s ≤ β₁ → (scale s : ℝ) = (s : ℝ) / lam := by
    intro s hs
    have hle1 : (s : ℝ) / lam ≤ 1 := (div_le_one hlam_pos).mpr (le_trans hs hlam_ge)
    simp [scale, hle1]
  let ω₀' : ℝ → I := fun r' => scale (ω (θ * r'))
  have h0_time : IsTimeAfterRemoval β₁ β₂ 0 0 := by
    left
    constructor
    · exact β₁.2.1
    · change lam * (0 : ℝ) = (0 : ℝ)
      ring
  have hz₀0 : z₀ 0 = 0 := by
    have hlabel := hR.label_eq 0 0 h0_time
    have h : θ * z₀ 0 = θ * 0 := by
      simpa [θ, lam, d, h.label_zero] using hlabel
    exact mul_left_cancel₀ hθ_pos.ne' h
  have hz₀_min : ∀ s, z₀ m₀ ≤ z₀ s := by
    intro s
    have hlabel_s : θ * z₀ s = z (smap s) := by
      have := hR.label_eq (smap s) s (hsmap_spec s)
      simpa [θ, lam, d] using this
    have hlabel_m : θ * z₀ m₀ = z m := by
      have := hR.label_eq m m₀ hm₀_time
      simpa [θ, lam, d] using this
    have hzle : z m ≤ z (smap s) := by
      by_cases hsm : smap s = m
      · rw [hsm]
      · exact le_of_lt (hω.label_lt (smap s) hsm)
    have hmul : θ * z₀ m₀ ≤ θ * z₀ s := by
      rw [hlabel_m, hlabel_s]
      exact hzle
    exact le_of_mul_le_mul_left hmul hθ_pos
  have hω₀'_end : ω₀' (-(z₀ y₀)) = y₀ := by
    have hθr : θ * (-(z₀ y₀)) = r := by
      rw [hz₀y₀]
      dsimp [r]
      ring
    apply Subtype.ext
    change (scale (ω (θ * (-(z₀ y₀)))) : ℝ) = (y₀ : ℝ)
    rw [hθr, hscale_val y hy_le_β₁, hy₀_val]
  have hy₀_radial : IsRadialPoint z₀ D₀ y₀ := by
    refine ⟨?_, m₀, ω₀', hz₀_min, hω₀'_end, ?_⟩
    · rw [hz₀y₀]
      have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      have hpos : 0 ≤ (j : ℝ) * ε := mul_nonneg hj0 hε_pos.le
      linarith
    · intro r' hr'
      have hr'_le : r' ≤ (j : ℝ) * ε := by
        have := hr'.2
        rw [hz₀y₀] at this
        linarith
      have hθr'_le_r : θ * r' ≤ r := by
        have h1 : θ * r' ≤ θ * ((j : ℝ) * ε) :=
          mul_le_mul_of_nonneg_left hr'_le hθ_pos.le
        have h2 : θ * ((j : ℝ) * ε) = r := by dsimp [r]; ring
        linarith
      have hθr'_mem : θ * r' ∈ Icc (0 : ℝ) (-z a₁) := by
        refine ⟨mul_nonneg hθ_pos.le hr'.1, ?_⟩
        have hr_t₀ : r < -z a₁ := by
          dsimp [t₀] at hr_lt_t₀
          linarith
        linarith
      have hωθβ₁ : ω (θ * r') ≤ β₁ :=
        hω_le_β₁ (θ * r') (mul_nonneg hθ_pos.le hr'.1) (hθr'_le_r.trans hr_le)
      have hω₀'_val : (ω₀' r' : ℝ) = (ω (θ * r') : ℝ) / lam := by
        change (scale (ω (θ * r')) : ℝ) = (ω (θ * r') : ℝ) / lam
        exact hscale_val (ω (θ * r')) hωθβ₁
      have hω₀'_le_m₀ : ω₀' r' ≤ m₀ := by
        have hle_md : (ω (θ * r') : ℝ) ≤ (m : ℝ) - d :=
          le_of_lt (lt_of_le_of_lt hωθβ₁ hβ₁_lt_md)
        have hdiv : (ω (θ * r') : ℝ) / lam ≤ ((m : ℝ) - d) / lam :=
          div_le_div_of_nonneg_right hle_md hlam_pos.le
        change (ω₀' r' : ℝ) ≤ (m₀ : ℝ)
        rw [hω₀'_val, hm₀_val]
        exact hdiv
      have hs_time : IsTimeAfterRemoval β₁ β₂ (ω (θ * r')) (ω₀' r') := by
        left
        constructor
        · exact hωθβ₁
        · change lam * (ω₀' r' : ℝ) = (ω (θ * r') : ℝ)
          rw [hω₀'_val]
          exact mul_div_cancel₀ (ω (θ * r') : ℝ) hlam_pos.ne'
      have hω₀'_z : z₀ (ω₀' r') = -r' := by
        have hlabel_s : θ * z₀ (ω₀' r') = z (ω (θ * r')) := by
          have := hR.label_eq (ω (θ * r')) (ω₀' r') hs_time
          simpa [θ, lam, d] using this
        have hz_s : z (ω (θ * r')) = -(θ * r') := hω.label_path (θ * r') hθr'_mem
        have hmul : θ * z₀ (ω₀' r') = θ * (-r') := by
          rw [hlabel_s, hz_s]
          ring
        exact mul_left_cancel₀ hθ_pos.ne' hmul
      have hω₀'_D0 : D₀ (0, ω₀' r') = r' := by
        have hup : D₀ (0, ω₀' r') ≤ r' := by
          have h := hR.dist_le 0 0 (ω (θ * r')) (ω₀' r') h0_time hs_time
          have hθ : θ * D₀ (0, ω₀' r') ≤ D (0, ω (θ * r')) := by
            simpa [θ, lam, d] using h
          rw [hω.dist_zero_path (θ * r') hθr'_mem] at hθ
          exact le_of_mul_le_mul_left hθ hθ_pos
        have hlow : r' ≤ D₀ (0, ω₀' r') := by
          have habs := hR.abs_sub_le 0 (ω₀' r')
          rw [hz₀0, hω₀'_z] at habs
          have hval : |(0 : ℝ) - (-r')| = r' := by
            rw [zero_sub, neg_neg, abs_of_nonneg hr'.1]
          rwa [hval] at habs
        exact le_antisymm hup hlow
      refine ⟨hω₀'_le_m₀, hω₀'_z, hω₀'_D0, ?_⟩
      intro r'' hr''
      have hr''_le : r'' ≤ (j : ℝ) * ε := by
        have := hr''.2
        rw [hz₀y₀] at this
        linarith
      have hθr''_le_r : θ * r'' ≤ r := by
        have h1 : θ * r'' ≤ θ * ((j : ℝ) * ε) :=
          mul_le_mul_of_nonneg_left hr''_le hθ_pos.le
        have h2 : θ * ((j : ℝ) * ε) = r := by dsimp [r]; ring
        linarith
      have hθr''_mem : θ * r'' ∈ Icc (0 : ℝ) (-z a₁) := by
        refine ⟨mul_nonneg hθ_pos.le hr''.1, ?_⟩
        have hr_t₀ : r < -z a₁ := by
          dsimp [t₀] at hr_lt_t₀
          linarith
        linarith
      have hωθ''β₁ : ω (θ * r'') ≤ β₁ :=
        hω_le_β₁ (θ * r'') (mul_nonneg hθ_pos.le hr''.1) (hθr''_le_r.trans hr_le)
      have hω₀''_val : (ω₀' r'' : ℝ) = (ω (θ * r'') : ℝ) / lam := by
        change (scale (ω (θ * r'')) : ℝ) = (ω (θ * r'') : ℝ) / lam
        exact hscale_val (ω (θ * r'')) hωθ''β₁
      have hs''_time : IsTimeAfterRemoval β₁ β₂ (ω (θ * r'')) (ω₀' r'') := by
        left
        constructor
        · exact hωθ''β₁
        · change lam * (ω₀' r'' : ℝ) = (ω (θ * r'') : ℝ)
          rw [hω₀''_val]
          exact mul_div_cancel₀ (ω (θ * r'') : ℝ) hlam_pos.ne'
      have hω₀''_z : z₀ (ω₀' r'') = -r'' := by
        have hlabel_s : θ * z₀ (ω₀' r'') = z (ω (θ * r'')) := by
          have := hR.label_eq (ω (θ * r'')) (ω₀' r'') hs''_time
          simpa [θ, lam, d] using this
        have hz_s : z (ω (θ * r'')) = -(θ * r'') :=
          hω.label_path (θ * r'') hθr''_mem
        have hmul : θ * z₀ (ω₀' r'') = θ * (-r'') := by
          rw [hlabel_s, hz_s]
          ring
        exact mul_left_cancel₀ hθ_pos.ne' hmul
      have hup : D₀ (ω₀' r', ω₀' r'') ≤ |r' - r''| := by
        have h := hR.dist_le (ω (θ * r')) (ω₀' r') (ω (θ * r'')) (ω₀' r'')
          hs_time hs''_time
        have hθ : θ * D₀ (ω₀' r', ω₀' r'') ≤ D (ω (θ * r'), ω (θ * r'')) := by
          simpa [θ, lam, d] using h
        rw [hω.dist_path (θ * r') (θ * r'') hθr'_mem hθr''_mem] at hθ
        have habsθ : |θ * r' - θ * r''| = θ * |r' - r''| := by
          rw [← mul_sub, abs_mul, abs_of_pos hθ_pos]
        rw [habsθ] at hθ
        exact le_of_mul_le_mul_left hθ hθ_pos
      have hlow : |r' - r''| ≤ D₀ (ω₀' r', ω₀' r'') := by
        have habs := hR.abs_sub_le (ω₀' r') (ω₀' r'')
        rw [hω₀'_z, hω₀''_z] at habs
        have hval : |(-r') - (-r'')| = |r' - r''| := by
          rw [show (-r') - (-r'') = -(r' - r'') by ring, abs_neg]
        rwa [hval] at habs
      exact le_antisymm hup hlow
  -- the greatest radial point of the level `j ε`
  have hgreat : IsGreatest {y' : I | IsRadialPoint z₀ D₀ y' ∧
      z₀ y' = -((j : ℝ) * ε)} y₀ := by
    refine ⟨⟨hy₀_radial, hz₀y₀⟩, ?_⟩
    intro y' ⟨hy'_rad, hy'_label⟩
    obtain ⟨-, m₀', ω₀'', hm₀'_min, hω₀''_end, hω₀''_spec⟩ := hy'_rad
    have hm₀'_val : z₀ m₀' = z₀ m₀ := le_antisymm (hm₀'_min m₀) (hz₀_min m₀')
    have hz_smap_m₀' : z (smap m₀') = z m := by
      have h1 : θ * z₀ m₀' = z (smap m₀') := by
        have := hR.label_eq (smap m₀') m₀' (hsmap_spec m₀')
        simpa [θ, lam, d] using this
      have h2 : θ * z₀ m₀ = z m := by
        have := hR.label_eq m m₀ hm₀_time
        simpa [θ, lam, d] using this
      rw [← h1, hm₀'_val, h2]
    have hsmap_m₀' : smap m₀' = m := by
      by_contra hne
      have hlt := hω.label_lt (smap m₀') hne
      linarith only [hlt, hz_smap_m₀']
    have hbranch' : ¬ lam * (m₀' : ℝ) ≤ (β₁ : ℝ) := by
      intro hle
      have hσval : (smap m₀' : ℝ) = lam * (m₀' : ℝ) := by simp [smap, hle]
      have hm_le : (m : ℝ) ≤ (β₁ : ℝ) := by
        rw [← congrArg Subtype.val hsmap_m₀']
        rw [hσval]
        exact hle
      have hβ₁_lt_m : (β₁ : ℝ) < (m : ℝ) :=
        lt_of_lt_of_le hβ₁a₁ (le_of_lt (hω.lt.trans hω.lt_least))
      linarith only [hm_le, hβ₁_lt_m]
    have hm₀'_val_lam : lam * (m₀' : ℝ) + d = (m : ℝ) := by
      have hσval : (smap m₀' : ℝ) = lam * (m₀' : ℝ) + d := by
        simp [smap, hbranch']
      have hval := congrArg Subtype.val hsmap_m₀'
      linarith only [hσval, hval]
    have hm₀'_m₀ : m₀' = m₀ := by
      apply Subtype.ext
      have h1 : lam * (m₀' : ℝ) = lam * (m₀ : ℝ) := by
        have hm0 : lam * (m₀ : ℝ) = (m : ℝ) - d := hlam_m₀_val
        linarith only [hm₀'_val_lam, hm0]
      exact mul_left_cancel₀ hlam_pos.ne' h1
    let ω₁ : ℝ → I := fun r' =>
      if hr : r' ∈ Icc (0 : ℝ) r then smap (ω₀'' (r' / θ)) else 0
    have hy'_smap_z : z (smap y') = -r := by
      have hlabel : θ * z₀ y' = z (smap y') := by
        have := hR.label_eq (smap y') y' (hsmap_spec y')
        simpa [θ, lam, d] using this
      rw [← hlabel, hy'_label]
      dsimp [r]
      ring
    have hneg_smap : -(z (smap y')) = r := by rw [hy'_smap_z]; ring
    have hsmap_radial : IsRadialPoint z D (smap y') := by
      refine ⟨?_, m, ω₁, ?_, ?_, ?_⟩
      · rw [hy'_smap_z]
        linarith only [hr_pos]
      · intro s
        by_cases hsm : s = m
        · rw [hsm]
        · exact le_of_lt (hω.label_lt s hsm)
      · have hω₁_r : ω₁ r = smap (ω₀'' (r / θ)) := by
          simp [ω₁, hr_pos.le]
        have hy'_end : ω₀'' ((j : ℝ) * ε) = y' := by
          have hjeq : (j : ℝ) * ε = -(z₀ y') := by
            rw [hy'_label]
            ring
          rw [hjeq]
          exact hω₀''_end
        rw [hneg_smap, hω₁_r, hRθ, hy'_end]
      · intro r' hr'
        have hr'_r : r' ∈ Icc (0 : ℝ) r := by
          have := hr'.2
          rw [hneg_smap] at this
          exact ⟨hr'.1, this⟩
        have hω₁_val : ω₁ r' = smap (ω₀'' (r' / θ)) := by
          change (if hr : r' ∈ Icc (0 : ℝ) r then
            smap (ω₀'' (r' / θ)) else 0) = smap (ω₀'' (r' / θ))
          rw [dite_eq_left hr'_r]
        have hdiv_mem : r' / θ ∈ Icc (0 : ℝ) (-(z₀ y')) := by
          have hneg₀ : -(z₀ y') = r / θ := by
            rw [hy'_label, neg_neg, hRθ]
          rw [hneg₀]
          refine ⟨div_nonneg hr'.1 hθ_pos.le, ?_⟩
          exact div_le_div_of_nonneg_right hr'_r.2 hθ_pos.le
        obtain ⟨hs_le_m₀', hs_z, hs_D0, hs_D⟩ := hω₀''_spec (r' / θ) hdiv_mem
        have hs_le_m₀ : ω₀'' (r' / θ) ≤ m₀ := by
          rw [← hm₀'_m₀]
          exact hs_le_m₀'
        have hle_m : ω₁ r' ≤ m := by
          rw [hω₁_val]
          exact hsmap_le_m (ω₀'' (r' / θ)) hs_le_m₀
        have hz_ω₁ : z (ω₁ r') = -r' := by
          rw [hω₁_val]
          have hlabel_s : θ * z₀ (ω₀'' (r' / θ)) = z (smap (ω₀'' (r' / θ))) := by
            have := hR.label_eq (smap (ω₀'' (r' / θ))) (ω₀'' (r' / θ))
              (hsmap_spec (ω₀'' (r' / θ)))
            simpa [θ, lam, d] using this
          rw [← hlabel_s, hs_z, mul_neg, mul_div_cancel₀ r' hθ_pos.ne']
        have hzβ₁_le : r' < -z β₁ := by
          have h1 : r' ≤ r := hr'_r.2
          have h2 : r ≤ t₀ - 2 * (K * ρ ^ α) := hr_le
          have h3 : t₀ - K * ρ ^ α ≤ -z β₁ := hnzβ₁
          linarith only [h1, h2, h3, hε₀_pos]
        have hD0_ω : D (0, ω₁ r') = r' := by
          have hup : D (0, ω₁ r') ≤ r' := by
            have hcond : 2 * z β₁ < z 0 + z (ω₁ r') -
                θ * D₀ (0, ω₀'' (r' / θ)) := by
              rw [h.label_zero, hz_ω₁, hs_D0]
              have hθr : θ * (r' / θ) = r' := mul_div_cancel₀ r' hθ_pos.ne'
              rw [hθr]
              linarith only [hzβ₁_le]
            have hs_time' : IsTimeAfterRemoval β₁ β₂ (ω₁ r') (ω₀'' (r' / θ)) := by
              rw [hω₁_val]
              exact hsmap_spec (ω₀'' (r' / θ))
            have h := hR.le_dist 0 0 (ω₁ r') (ω₀'' (r' / θ))
              h0_time hs_time' hcond
            have hθ : D (0, ω₁ r') ≤ θ * D₀ (0, ω₀'' (r' / θ)) := by
              simpa [θ, lam, d] using h
            rw [hs_D0] at hθ
            have hθ' : D (0, ω₁ r') ≤ θ * (r' / θ) := hθ
            rw [show θ * (r' / θ) = r' from mul_div_cancel₀ r' hθ_pos.ne'] at hθ'
            exact hθ'
          have hlow : r' ≤ D (0, ω₁ r') := by
            have habs := h.abs_sub_le 0 (ω₁ r')
            rw [h.label_zero, hz_ω₁] at habs
            have hval : |(0 : ℝ) - (-r')| = r' := by
              rw [zero_sub, neg_neg, abs_of_nonneg hr'.1]
            rwa [hval] at habs
          exact le_antisymm hup hlow
        refine ⟨hle_m, hz_ω₁, hD0_ω, ?_⟩
        intro r'' hr''
        have hr''_r : r'' ∈ Icc (0 : ℝ) r := by
          have := hr''.2
          rw [hneg_smap] at this
          exact ⟨hr''.1, this⟩
        have hω₁_val'' : ω₁ r'' = smap (ω₀'' (r'' / θ)) := by
          change (if hr : r'' ∈ Icc (0 : ℝ) r then
            smap (ω₀'' (r'' / θ)) else 0) = smap (ω₀'' (r'' / θ))
          rw [dite_eq_left hr''_r]
        have hdiv_mem'' : r'' / θ ∈ Icc (0 : ℝ) (-(z₀ y')) := by
          have hneg₀ : -(z₀ y') = r / θ := by
            rw [hy'_label, neg_neg, hRθ]
          rw [hneg₀]
          refine ⟨div_nonneg hr''.1 hθ_pos.le, ?_⟩
          exact div_le_div_of_nonneg_right hr''_r.2 hθ_pos.le
        obtain ⟨hs''_le_m₀', hs''_z, hs''_D0, hs''_D⟩ :=
          hω₀''_spec (r'' / θ) hdiv_mem''
        have hz_ω₁'' : z (ω₁ r'') = -r'' := by
          rw [hω₁_val'']
          have hlabel_s : θ * z₀ (ω₀'' (r'' / θ)) = z (smap (ω₀'' (r'' / θ))) := by
            have := hR.label_eq (smap (ω₀'' (r'' / θ))) (ω₀'' (r'' / θ))
              (hsmap_spec (ω₀'' (r'' / θ)))
            simpa [θ, lam, d] using this
          rw [← hlabel_s, hs''_z, mul_neg, mul_div_cancel₀ r'' hθ_pos.ne']
        have hrz : r'' < -z β₁ := by
          have h1 : r'' ≤ r := hr''_r.2
          have h2 : r ≤ t₀ - 2 * (K * ρ ^ α) := hr_le
          have h3 : t₀ - K * ρ ^ α ≤ -z β₁ := hnzβ₁
          linarith only [h1, h2, h3, hε₀_pos]
        have hup : D (ω₁ r', ω₁ r'') ≤ |r' - r''| := by
          have hcond : 2 * z β₁ < z (ω₁ r') + z (ω₁ r'') -
              θ * D₀ (ω₀'' (r' / θ), ω₀'' (r'' / θ)) := by
            rw [hz_ω₁, hz_ω₁'', hs_D (r'' / θ) hdiv_mem'']
            have hθabs : θ * |r' / θ - r'' / θ| = |r' - r''| := by
              rw [← sub_div, abs_div, abs_of_pos hθ_pos]
              exact mul_div_cancel₀ |r' - r''| hθ_pos.ne'
            rw [hθabs]
            rcases le_total r' r'' with hle | hle
            · rw [abs_of_nonpos (sub_nonpos.mpr hle)]
              linarith only [hrz]
            · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
              linarith only [hzβ₁_le]
          have hs_time' : IsTimeAfterRemoval β₁ β₂ (ω₁ r') (ω₀'' (r' / θ)) := by
            rw [hω₁_val]
            exact hsmap_spec (ω₀'' (r' / θ))
          have hs''_time' : IsTimeAfterRemoval β₁ β₂ (ω₁ r'') (ω₀'' (r'' / θ)) := by
            rw [hω₁_val'']
            exact hsmap_spec (ω₀'' (r'' / θ))
          have h := hR.le_dist (ω₁ r') (ω₀'' (r' / θ)) (ω₁ r'') (ω₀'' (r'' / θ))
            hs_time' hs''_time' hcond
          have hθ : D (ω₁ r', ω₁ r'') ≤
              θ * D₀ (ω₀'' (r' / θ), ω₀'' (r'' / θ)) := by
            simpa [θ, lam, d] using h
          rw [hs_D (r'' / θ) hdiv_mem''] at hθ
          have hθabs : θ * |r' / θ - r'' / θ| = |r' - r''| := by
            rw [← sub_div, abs_div, abs_of_pos hθ_pos]
            exact mul_div_cancel₀ |r' - r''| hθ_pos.ne'
          rw [hθabs] at hθ
          exact hθ
        have hlow : |r' - r''| ≤ D (ω₁ r', ω₁ r'') := by
          have habs := h.abs_sub_le (ω₁ r') (ω₁ r'')
          rw [hz_ω₁, hz_ω₁''] at habs
          have hval : |(-r') - (-r'')| = |r' - r''| := by
            rw [show (-r') - (-r'') = -(r' - r'') by ring, abs_neg]
          rwa [hval] at habs
        exact le_antisymm hup hlow
    have hlt_za₁ : z a₁ < z (smap y') := by
      rw [hy'_smap_z]
      dsimp [t₀] at hr_lt_t₀
      linarith only [hr_lt_t₀]
    have hneg_z : z (smap y') < 0 := by
      rw [hy'_smap_z]
      linarith only [hr_pos]
    have hp : smap y' ≤ y := by
      have h := hω.le_path (smap y') hsmap_radial hlt_za₁ hneg_z
      rw [hneg_smap] at h
      exact h
    have hbranch : lam * (y' : ℝ) ≤ (β₁ : ℝ) := by
      by_contra hnot
      have hgt : (β₁ : ℝ) < lam * (y' : ℝ) := lt_of_not_ge hnot
      have hσval : (smap y' : ℝ) = lam * (y' : ℝ) + d := by simp [smap, hnot]
      have hβ₁_lt : (β₁ : ℝ) < (smap y' : ℝ) := by
        rw [hσval]
        linarith only [hgt, hd_nonneg]
      have hle : (smap y' : ℝ) ≤ (y : ℝ) := hp
      have hy_le_β₁' : (y : ℝ) ≤ (β₁ : ℝ) := hy_le_β₁
      linarith only [hβ₁_lt, hle, hy_le_β₁']
    have hσval : (smap y' : ℝ) = lam * (y' : ℝ) := by simp [smap, hbranch]
    have hle_y : lam * (y' : ℝ) ≤ (y : ℝ) := by
      have hval : (smap y' : ℝ) ≤ (y : ℝ) := hp
      linarith only [hσval, hval]
    have h2 : (y' : ℝ) ≤ (y : ℝ) / lam :=
      (le_div_iff₀ hlam_pos).mpr (by linarith only [hle_y])
    change (y' : ℝ) ≤ (y₀ : ℝ)
    rw [hy₀_val]
    exact h2
  have hgreat_eq : greatestRadial z₀ D₀ ((j : ℝ) * ε) = y₀ := hgreat.csSup_eq
  -- the graft point is near the greatest radial point
  have hθD : θ * D₀ (u, y₀) ≤ D (β₁, y) := by
    have h := hR.dist_le β₁ u y y₀ hR.isTimeAfterRemoval hy_time
    simpa [θ, lam, d] using h
  have htri : D (β₁, y) ≤ D (β₁, a₁) + D (a₁, y) := h.isPseudoDist.triangle β₁ a₁ y
  have hDa₁y : D (a₁, y) = t₀ - r := by
    have hmem_t₀ : (-z a₁) ∈ Icc (0 : ℝ) (-z a₁) := ⟨le_of_lt hω.t₀_pos, le_rfl⟩
    have hdist := hω.dist_path r (-z a₁) hrmem hmem_t₀
    rw [hω.path_end] at hdist
    have habs : |r - (-z a₁)| = t₀ - r := by
      rw [show r - (-z a₁) = -(t₀ - r) by dsimp [t₀]; ring, abs_neg,
        abs_of_nonneg (sub_nonneg.mpr hr_lt_t₀.le)]
    rw [habs] at hdist
    rw [h.isPseudoDist.symm a₁ y]
    exact hdist
  have hbound : θ * D₀ (u, y₀) ≤ 3 * (K * ρ ^ α) + ε * θ := by
    have h1 : D (β₁, y) ≤ (K * ρ ^ α) + (t₀ - r) := by
      linarith only [htri, hDβ₁a₁, hDa₁y]
    have h2 : t₀ - r ≤ 2 * (K * ρ ^ α) + ε * θ := by
      linarith only [hr_gt]
    linarith only [hθD, h1, h2]
  have hD₀uy₀ : D₀ (u, y₀) ≤ 4 * ε := by
    have hε₀_le : K * ρ ^ α ≤ (ε / 2) * θ := by
      have h := hε₀θdiv
      rw [div_le_iff₀ hθ_pos] at h
      exact h
    have h1 : 3 * (K * ρ ^ α) ≤ (3 / 2 : ℝ) * (ε * θ) := by
      linarith only [hε₀_le]
    have hεθ_nonneg : 0 ≤ ε * θ := (mul_pos hε_pos hθ_pos).le
    have hsum : 3 * (K * ρ ^ α) + ε * θ ≤ 4 * (ε * θ) := by
      linarith only [h1, hεθ_nonneg]
    have h4 : 4 * (ε * θ) = θ * (4 * ε) := by ring
    have hprod : θ * D₀ (u, y₀) ≤ θ * (4 * ε) := by
      linarith only [hbound, hsum, h4]
    exact le_of_mul_le_mul_left hprod hθ_pos
  have hjε_le_i : (j : ℝ) * ε ≤ (i : ℝ) := by
    rw [← hRθ]
    have h1 : r / θ ≤ t₀ / θ := div_le_div_of_nonneg_right hr_lt_t₀.le hθ_pos.le
    exact h1.trans ht₀θ
  refine ⟨hkb_abs, ?_⟩
  refine ⟨j, hjε_le_i, ⟨y₀, hy₀_radial, hz₀y₀⟩, ?_⟩
  rw [hgreat_eq]
  exact hD₀uy₀

end BrownianMap

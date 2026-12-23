/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Snake.ScaledCode
public import BrownianMap.Snake.IncreaseTime
public import BrownianMap.Snake.RerootMap
public import BrownianMap.Snake.CommonIncrease
public import BrownianMap.Snake.UniqueMinimumTime
public import BrownianMap.Snake.LimitArcs
public import BrownianMap.Geometry.TreeArc
public import BrownianMap.Geodesics.PositiveCode
public import BGW.ContinuumTrees.CodingReroot

/-!
# Codes rerooted at the least label

We give the conditions of a positive code on the contour function and the labels alone, show that
a compatible pseudometric makes such a code positive, and prove that the code rerooted at the
unique time of the least label is positive. As a consequence, limits of rescaled codes, rerooted
at the time of the least label, satisfy these conditions almost surely.
-/

@[expose] public section

open MeasureTheory Set BGW BGW.ContinuumTrees.Coding
open scoped unitInterval

namespace BrownianMap

/-- The conditions of `IsPositiveCode` on the contour function `e` and the labels `z` alone,
together with two consequences of `IsPositiveCode`, `label_zero` and `label_eq`. -/
structure IsPositiveTreeCode (e z : C(I, ℝ)) : Prop where
  /-- The contour function vanishes at `0`. -/
  contour_zero : e 0 = 0
  /-- The contour function vanishes at `1`. -/
  contour_one : e 1 = 0
  /-- The contour function is positive on `(0, 1)`. -/
  contour_pos (t : I) : t ≠ 0 → t ≠ 1 → 0 < e t
  /-- The label vanishes at `0`. -/
  label_zero : z 0 = 0
  /-- The labels are positive on `(0, 1)`. -/
  label_pos (t : I) : t ≠ 0 → t ≠ 1 → 0 < z t
  /-- Two times that code the same point of the tree have the same label. -/
  label_eq (s t : I) : codingDist e s t = 0 → z s = z t
  /-- No time of `(0, 1)` is identified both with another time of the same point of the tree and
  with another time of the same label. -/
  eq_zero_or_eq_one (s t u : I) : t ≠ s → u ≠ s → codingDist e s t = 0 → z s = z u →
    z s = intervalMin z s u → s = 0 ∨ s = 1
  /-- The labels are not nondecreasing on a segment of an ancestral line. -/
  not_monotoneOn (t : I) (r r' : ℝ) : 0 ≤ r → r < r' → r' ≤ e t →
    ¬ MonotoneOn (fun x => z (ancestorTime e t x)) (Icc r r')
  /-- The labels are not nonincreasing on a segment of an ancestral line. -/
  not_antitoneOn (t : I) (r r' : ℝ) : 0 ≤ r → r < r' → r' ≤ e t →
    ¬ AntitoneOn (fun x => z (ancestorTime e t x)) (Icc r r')

/-- A pseudometric on the times that is compatible with the labels makes a positive code. -/
theorem IsPositiveTreeCode.isPositiveCode {e z : C(I, ℝ)} (h : IsPositiveTreeCode e z)
    {D : I → I → ℝ} (hD : IsPseudoDist D) (h0 : ∀ t, D 0 t = z t)
    (hle : ∀ s t, D s t ≤ z s + z t - 2 * intervalMin z s t)
    (hiff : ∀ s t, D s t = 0 ↔ codingDist e s t = 0 ∨ (z s = z t ∧ z s = intervalMin z s t)) :
    IsPositiveCode e z D :=
  { hD with
    zero_left := h0
    le_label := hle
    eq_zero_iff := hiff
    contour_zero := h.contour_zero
    contour_one := h.contour_one
    contour_pos := h.contour_pos
    label_pos := h.label_pos
    eq_zero_or_eq_one := h.eq_zero_or_eq_one
    not_monotoneOn := h.not_monotoneOn
    not_antitoneOn := h.not_antitoneOn }

private lemma codingDist_eq_zero_iff_aux {g : C(I, ℝ)} {s t : I} :
    codingDist g s t = 0 ↔ g s = intervalMin g s t ∧ g t = intervalMin g s t := by
  have h1 := intervalMin_le_left g s t
  have h2 := intervalMin_le_right g s t
  constructor
  · intro h
    rw [codingDist] at h
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hs, ht⟩
    rw [codingDist, hs, ht]
    ring

private lemma nonneg_of_pos_ends {e : C(I, ℝ)} (h0 : e 0 = 0) (h1 : e 1 = 0)
    (hpos : ∀ t ∈ Ioo (0 : I) 1, 0 < e t) : ∀ t, 0 ≤ e t := by
  intro t
  by_cases ht0 : t = 0
  · rw [ht0, h0]
  · by_cases ht1 : t = 1
    · rw [ht1, h1]
    · exact (hpos t ⟨lt_of_le_of_ne t.2.1 (by exact_mod_cast Ne.symm ht0),
        lt_of_le_of_ne t.2.2 (by exact_mod_cast ht1)⟩).le

private lemma circularShift_zero {u : I} (hu0 : 0 < (u : ℝ)) (hu1 : (u : ℝ) < 1) :
    circularShift u 0 = u := by
  apply Subtype.ext
  change Int.fract ((u : ℝ) + ((0 : I) : ℝ)) = (u : ℝ)
  rw [Set.Icc.coe_zero, add_zero, Int.fract_eq_self.mpr ⟨hu0.le, hu1⟩]

private lemma circularShift_one {u : I} (hu0 : 0 < (u : ℝ)) (hu1 : (u : ℝ) < 1) :
    circularShift u 1 = u := by
  apply Subtype.ext
  change Int.fract ((u : ℝ) + ((1 : I) : ℝ)) = (u : ℝ)
  rw [Set.Icc.coe_one, Int.fract_add_one, Int.fract_eq_self.mpr ⟨hu0.le, hu1⟩]

private lemma circularShift_ne_one (u s : I) : circularShift u s ≠ 1 := by
  intro h
  have hval : (circularShift u s : ℝ) = 1 := by rw [h]; rfl
  have hlt : (circularShift u s : ℝ) < 1 := Int.fract_lt_one _
  linarith

private lemma circularShift_eq_u_iff {u : I} (hu0 : 0 < (u : ℝ)) (hu1 : (u : ℝ) < 1)
    (s : I) : circularShift u s = u ↔ s = 0 ∨ s = 1 := by
  constructor
  · intro h
    have hf : Int.fract ((u : ℝ) + (s : ℝ)) = (u : ℝ) := by
      simpa [circularShift] using congrArg (fun x : I => (x : ℝ)) h
    have hfract : Int.fract ((u : ℝ) + (s : ℝ)) = Int.fract (u : ℝ) := by
      rw [hf, Int.fract_eq_self.mpr ⟨hu0.le, hu1⟩]
    obtain ⟨z, hz⟩ := Int.fract_eq_fract.mp hfract
    have hzs : (s : ℝ) = (z : ℝ) := by linarith
    have hz_ge : (0 : ℝ) ≤ (z : ℝ) := by linarith [s.2.1]
    have hz_le : (z : ℝ) ≤ 1 := by linarith [s.2.2]
    have hz0 : (0 : ℤ) ≤ z := by exact_mod_cast hz_ge
    have hz1 : z ≤ 1 := by exact_mod_cast hz_le
    rcases (show z = 0 ∨ z = 1 by omega) with hz0' | hz1'
    · left
      apply Subtype.ext
      rw [hzs, hz0']
      norm_num
    · right
      apply Subtype.ext
      rw [hzs, hz1']
      norm_num
  · rintro (rfl | rfl)
    · exact circularShift_zero hu0 hu1
    · exact circularShift_one hu0 hu1

private lemma circularShift_eq_zero_iff {u : I} (hu0 : 0 < (u : ℝ)) (hu1 : (u : ℝ) < 1)
    (s : I) : circularShift u s = 0 ↔ s = unitInterval.symm u := by
  constructor
  · intro h
    have hf : Int.fract ((u : ℝ) + (s : ℝ)) = 0 := by
      simpa [circularShift] using congrArg (fun x : I => (x : ℝ)) h
    obtain ⟨-, -, z, hz⟩ := Int.fract_eq_iff.mp hf
    have hsum : (u : ℝ) + (s : ℝ) = (z : ℝ) := by linarith
    have hz_pos : (0 : ℝ) < (z : ℝ) := by linarith [hu0, s.2.1]
    have hz_lt : (z : ℝ) < 2 := by linarith [hu1, s.2.2]
    have hz0 : (0 : ℤ) < z := by exact_mod_cast hz_pos
    have hz2 : z < 2 := by exact_mod_cast hz_lt
    have hz1 : z = 1 := by omega
    apply Subtype.ext
    rw [unitInterval.coe_symm_eq]
    have hsum1 : (u : ℝ) + (s : ℝ) = 1 := by rw [hsum, hz1]; norm_num
    linarith
  · intro h
    apply Subtype.ext
    change Int.fract ((u : ℝ) + (s : ℝ)) = 0
    rw [h, unitInterval.coe_symm_eq]
    have hsum1 : (u : ℝ) + (1 - (u : ℝ)) = 1 := by ring
    rw [hsum1, Int.fract_one]

private lemma circularShift_inj {u : I} {s t : I} (hs : s ≠ 1) (ht : t ≠ 1)
    (h : circularShift u s = circularShift u t) : s = t := by
  have hf : Int.fract ((u : ℝ) + (s : ℝ)) = Int.fract ((u : ℝ) + (t : ℝ)) := by
    simpa [circularShift] using congrArg (fun x : I => (x : ℝ)) h
  obtain ⟨z, hz⟩ := Int.fract_eq_fract.mp hf
  have hzs : (s : ℝ) - (t : ℝ) = (z : ℝ) := by linarith
  have hslt : (s : ℝ) < 1 :=
    unitInterval.coe_lt_one.mpr (unitInterval.lt_one_iff_ne_one.mpr hs)
  have htlt : (t : ℝ) < 1 :=
    unitInterval.coe_lt_one.mpr (unitInterval.lt_one_iff_ne_one.mpr ht)
  have hz_lt : (z : ℝ) < 1 := by linarith [hslt, t.2.1]
  have hz_gt : (-1 : ℝ) < (z : ℝ) := by linarith [s.2.1, htlt]
  have hz_lt1 : z < 1 := by exact_mod_cast hz_lt
  have hz_gt1 : (-1 : ℤ) < z := by exact_mod_cast hz_gt
  have hz0 : z = 0 := by omega
  have hz0R : (z : ℝ) = 0 := by exact_mod_cast hz0
  apply Subtype.ext
  have : (s : ℝ) = (t : ℝ) := by linarith [hzs, hz0R]
  exact this

private lemma circularShift_eq_add_of_near {u s : I} (hσ0 : circularShift u s ≠ 0) :
    ∃ δ > 0, ∀ (t : I), |(t : ℝ) - (s : ℝ)| < δ →
      (circularShift u t : ℝ) = (circularShift u s : ℝ) + ((t : ℝ) - (s : ℝ)) := by
  set a : ℝ := (u : ℝ) + (s : ℝ) with ha_def
  set m : ℤ := ⌊a⌋ with hm_def
  have hm_le : (m : ℝ) ≤ a := Int.floor_le a
  have ha_lt : a < (m : ℝ) + 1 := Int.lt_floor_add_one a
  have hfrac_ne : Int.fract a ≠ 0 := by
    intro h
    apply hσ0
    apply Subtype.ext
    change Int.fract ((u : ℝ) + (s : ℝ)) = 0
    exact h
  have hm_lt : (m : ℝ) < a := by
    have hne : a - (m : ℝ) ≠ 0 := by
      intro h
      apply hfrac_ne
      have : Int.fract a = a - (m : ℝ) := by
        rw [Int.fract, hm_def]
      rw [this, h]
    exact lt_of_le_of_ne hm_le (by intro hEq; apply hne; linarith)
  refine ⟨min (a - (m : ℝ)) ((m : ℝ) + 1 - a) / 2, by positivity, ?_⟩
  intro t ht
  have ht1 : -(a - (m : ℝ)) / 2 < (t : ℝ) - (s : ℝ) := by
    have h := abs_lt.mp ht
    have hmin : min (a - (m : ℝ)) ((m : ℝ) + 1 - a) / 2 ≤ (a - (m : ℝ)) / 2 := by
      gcongr
      exact min_le_left _ _
    linarith [h.1, hmin]
  have ht2 : (t : ℝ) - (s : ℝ) < ((m : ℝ) + 1 - a) / 2 := by
    have h := abs_lt.mp ht
    have hmin : min (a - (m : ℝ)) ((m : ℝ) + 1 - a) / 2 ≤ ((m : ℝ) + 1 - a) / 2 := by
      gcongr
      exact min_le_right _ _
    linarith [h.2, hmin]
  have hlow : (m : ℝ) < (u : ℝ) + (t : ℝ) := by
    have : (u : ℝ) + (t : ℝ) = a + ((t : ℝ) - (s : ℝ)) := by rw [ha_def]; ring
    rw [this]
    linarith
  have hup : (u : ℝ) + (t : ℝ) < (m : ℝ) + 1 := by
    have : (u : ℝ) + (t : ℝ) = a + ((t : ℝ) - (s : ℝ)) := by rw [ha_def]; ring
    rw [this]
    linarith
  have hfloor : ⌊(u : ℝ) + (t : ℝ)⌋ = m := by
    rw [Int.floor_eq_iff]
    exact ⟨hlow.le, hup⟩
  change Int.fract ((u : ℝ) + (t : ℝ)) =
    Int.fract ((u : ℝ) + (s : ℝ)) + ((t : ℝ) - (s : ℝ))
  rw [Int.fract, Int.fract, hfloor]
  ring

private lemma isIncreaseTime_of_codingDist_eq_zero {e : C(I, ℝ)} {a b : I}
    (hcd : codingDist e a b = 0) (hab : a ≠ b) : IsIncreaseTime e a := by
  obtain ⟨ha_min, -⟩ := codingDist_eq_zero_iff_aux.mp hcd
  have hle : ∀ r ∈ uIcc a b, e a ≤ e r := by
    intro r hr
    rw [ha_min]
    exact intervalMin_le e a b hr
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · left
    refine ⟨b, hlt, fun r hr => hle r ?_⟩
    rw [Set.uIcc_of_le hlt.le]
    exact hr
  · right
    refine ⟨b, hgt, fun r hr => hle r ?_⟩
    rw [Set.uIcc_comm, Set.uIcc_of_le hgt.le]
    exact hr

private lemma isIncreaseTime_of_local_shift {u s v : I} {z : C(I, ℝ)}
    (hs0 : s ≠ 0) (hs1 : s ≠ 1) (hσ0 : circularShift u s ≠ 0) (hvs : v ≠ s)
    (hlower : ∀ y ∈ uIcc s v, z (circularShift u s) ≤ z (circularShift u y)) :
    IsIncreaseTime z (circularShift u s) := by
  obtain ⟨δ, hδpos, hδ⟩ := circularShift_eq_add_of_near hσ0
  have hsR0 : 0 < (s : ℝ) :=
    unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hs0)
  have hsR1 : (s : ℝ) < 1 :=
    unitInterval.coe_lt_one.mpr (unitInterval.lt_one_iff_ne_one.mpr hs1)
  rcases lt_or_gt_of_ne (Ne.symm hvs) with hsv | hvs'
  · have hsvR : (s : ℝ) < (v : ℝ) := hsv
    set ε : ℝ := min (min ((v : ℝ) - (s : ℝ)) (1 - (s : ℝ))) δ / 2 with hε_def
    have hε : 0 < ε := by
      rw [hε_def]
      apply div_pos _ (by norm_num)
      exact lt_min (lt_min (by linarith [hsvR]) (by linarith [hsR1])) hδpos
    have hε_sv : ε < (v : ℝ) - (s : ℝ) := by
      have hle : ε ≤ ((v : ℝ) - (s : ℝ)) / 2 := by
        rw [hε_def]
        gcongr
        exact (min_le_left _ _).trans (min_le_left _ _)
      linarith [show (0 : ℝ) < (v : ℝ) - (s : ℝ) by linarith [hsvR]]
    have hε_1s : ε < 1 - (s : ℝ) := by
      have hle : ε ≤ (1 - (s : ℝ)) / 2 := by
        rw [hε_def]
        gcongr
        exact (min_le_left _ _).trans (min_le_right _ _)
      linarith [show (0 : ℝ) < 1 - (s : ℝ) by linarith [hsR1]]
    have hε_δ : ε < δ := by
      have hle : ε ≤ δ / 2 := by
        rw [hε_def]
        gcongr
        exact min_le_right _ _
      linarith
    let t : I := ⟨(s : ℝ) + ε, by
      constructor
      · linarith [s.2.1]
      · linarith⟩
    have ht_eq : (t : ℝ) = (s : ℝ) + ε := rfl
    have hst : s < t := by
      change (s : ℝ) < (t : ℝ)
      rw [ht_eq]
      linarith
    have htv : t ≤ v := by
      change (t : ℝ) ≤ (v : ℝ)
      rw [ht_eq]
      linarith
    have hδt : |(t : ℝ) - (s : ℝ)| < δ := by
      rw [ht_eq, add_sub_cancel_left, abs_of_pos hε]
      exact hε_δ
    have hσt : (circularShift u t : ℝ) = (circularShift u s : ℝ) + ε := by
      rw [hδ t hδt, ht_eq]
      ring
    have hσ_st : circularShift u s < circularShift u t := by
      change (circularShift u s : ℝ) < (circularShift u t : ℝ)
      rw [hσt]
      linarith
    left
    refine ⟨circularShift u t, hσ_st, ?_⟩
    intro x hx
    have hx1 : (circularShift u s : ℝ) ≤ (x : ℝ) := hx.1
    have hx2 : (x : ℝ) ≤ (circularShift u t : ℝ) := hx.2
    let y : I := ⟨(s : ℝ) + ((x : ℝ) - (circularShift u s : ℝ)), by
      constructor
      · linarith [s.2.1]
      · rw [hσt] at hx2
        linarith⟩
    have hy_eq : (y : ℝ) = (s : ℝ) + ((x : ℝ) - (circularShift u s : ℝ)) := rfl
    have hs_y : s ≤ y := by
      change (s : ℝ) ≤ (y : ℝ)
      rw [hy_eq]
      linarith
    have hy_t : y ≤ t := by
      change (y : ℝ) ≤ (t : ℝ)
      rw [hy_eq, ht_eq]
      linarith [hx2, hσt]
    have hy_uIcc : y ∈ uIcc s v := by
      rw [Set.uIcc_of_le hsv.le]
      exact ⟨hs_y, hy_t.trans htv⟩
    have hσy : circularShift u y = x := by
      apply Subtype.ext
      have hdiff : |(y : ℝ) - (s : ℝ)| < δ := by
        rw [hy_eq, add_sub_cancel_left, abs_lt]
        constructor <;> linarith [hx1, hx2, hσt, hε]
      rw [hδ y hdiff, hy_eq]
      ring
    have := hlower y hy_uIcc
    rwa [hσy] at this
  · have hvsR : (v : ℝ) < (s : ℝ) := hvs'
    set ε : ℝ := min (min ((s : ℝ) - (v : ℝ)) (s : ℝ)) δ / 2 with hε_def
    have hε : 0 < ε := by
      rw [hε_def]
      apply div_pos _ (by norm_num)
      exact lt_min (lt_min (by linarith [hvsR]) (by linarith [hsR0])) hδpos
    have hε_sv : ε < (s : ℝ) - (v : ℝ) := by
      have hle : ε ≤ ((s : ℝ) - (v : ℝ)) / 2 := by
        rw [hε_def]
        gcongr
        exact (min_le_left _ _).trans (min_le_left _ _)
      linarith [show (0 : ℝ) < (s : ℝ) - (v : ℝ) by linarith [hvsR]]
    have hε_s0 : ε < (s : ℝ) := by
      have hle : ε ≤ (s : ℝ) / 2 := by
        rw [hε_def]
        gcongr
        exact (min_le_left _ _).trans (min_le_right _ _)
      linarith [show (0 : ℝ) < (s : ℝ) by linarith [hsR0]]
    have hε_δ : ε < δ := by
      have hle : ε ≤ δ / 2 := by
        rw [hε_def]
        gcongr
        exact min_le_right _ _
      linarith
    let t : I := ⟨(s : ℝ) - ε, by
      constructor
      · linarith [v.2.1]
      · linarith [s.2.2]⟩
    have ht_eq : (t : ℝ) = (s : ℝ) - ε := rfl
    have hvt : v ≤ t := by
      change (v : ℝ) ≤ (t : ℝ)
      rw [ht_eq]
      linarith
    have hts : t < s := by
      change (t : ℝ) < (s : ℝ)
      rw [ht_eq]
      linarith
    have hδt : |(t : ℝ) - (s : ℝ)| < δ := by
      rw [ht_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hε]
      exact hε_δ
    have hσt : (circularShift u t : ℝ) = (circularShift u s : ℝ) - ε := by
      rw [hδ t hδt, ht_eq]
      ring
    have hσ_ts : circularShift u t < circularShift u s := by
      change (circularShift u t : ℝ) < (circularShift u s : ℝ)
      rw [hσt]
      linarith
    right
    refine ⟨circularShift u t, hσ_ts, ?_⟩
    intro x hx
    have hx1 : (circularShift u t : ℝ) ≤ (x : ℝ) := hx.1
    have hx2 : (x : ℝ) ≤ (circularShift u s : ℝ) := hx.2
    let y : I := ⟨(s : ℝ) + ((x : ℝ) - (circularShift u s : ℝ)), by
      constructor
      · rw [hσt] at hx1
        linarith
      · linarith [s.2.2]⟩
    have hy_eq : (y : ℝ) = (s : ℝ) + ((x : ℝ) - (circularShift u s : ℝ)) := rfl
    have hty : t ≤ y := by
      change (t : ℝ) ≤ (y : ℝ)
      rw [hy_eq, ht_eq]
      linarith [hx1, hσt]
    have hy_s : y ≤ s := by
      change (y : ℝ) ≤ (s : ℝ)
      rw [hy_eq]
      linarith
    have hy_uIcc : y ∈ uIcc s v := by
      rw [Set.uIcc_comm, Set.uIcc_of_le hvs'.le]
      exact ⟨hvt.trans hty, hy_s⟩
    have hσy : circularShift u y = x := by
      apply Subtype.ext
      have hdiff : |(y : ℝ) - (s : ℝ)| < δ := by
        rw [hy_eq, add_sub_cancel_left, abs_lt]
        constructor <;> linarith [hx1, hx2, hσt, hε]
      rw [hδ y hdiff, hy_eq]
      ring
    have := hlower y hy_uIcc
    rwa [hσy] at this

/-- **The code rerooted at the least label.** Let `e` vanish at both ends and be positive inside,
let `z` be constant on the points of the tree, let the least label be attained at the time `u` only,
and let `u` code a leaf. If the labels are monotone on no arc and if the contour and the labels have
no common increase time, then the code rerooted at `u` satisfies the conditions of a positive
code. -/
theorem isPositiveTreeCode_of_forall_lt {e z e' z' : C(I, ℝ)} {u : I}
    (h0 : e 0 = 0) (h1 : e 1 = 0)
    (hpos : ∀ t ∈ Ioo (0 : I) 1, 0 < e t)
    (hfib : ∀ s t, codingDist e s t = 0 → z s = z t)
    (hinc : ∀ t, ¬ (IsIncreaseTime e t ∧ IsIncreaseTime z t))
    (harc : ∀ (f : ℝ → I) (a b : ℝ), a < b → IsTreeArc e f a b →
      ¬ MonotoneOn (fun x => z (f x)) (Icc a b) ∧
        ¬ AntitoneOn (fun x => z (f x)) (Icc a b))
    (hu : u ∈ Ioo (0 : I) 1) (hlt : ∀ s, s ≠ u → z u < z s)
    (hleaf : ∀ s, codingDist e u s = 0 → s = u)
    (he' : ∀ s, e' s = codingDist e u (circularShift u s))
    (hz' : ∀ s, z' s = z (circularShift u s) - z u) :
    IsPositiveTreeCode e' z' := by
  have hu0 : 0 < (u : ℝ) := unitInterval.coe_pos.mpr hu.1
  have hu1 : (u : ℝ) < 1 := unitInterval.coe_lt_one.mpr hu.2
  have hv : ∀ t, 0 ≤ e t := nonneg_of_pos_ends h0 h1 hpos
  have heq : e' = reroot e u hv h0 h1 := by
    ext s
    rw [he', reroot_apply]
  have hcd_reroot : ∀ s t, codingDist e' s t =
      codingDist e (circularShift u s) (circularShift u t) := by
    intro s t
    rw [heq, codingDist_reroot e u hv h0 h1 s t]
  have hσ0 : circularShift u 0 = u := circularShift_zero hu0 hu1
  have hσ1 : circularShift u 1 = u := circularShift_one hu0 hu1
  have h0' : e' 0 = 0 := by rw [he', hσ0, codingDist_self]
  have h1' : e' 1 = 0 := by rw [he', hσ1, codingDist_self]
  refine
    { contour_zero := h0'
      contour_one := h1'
      contour_pos := ?_
      label_zero := ?_
      label_pos := ?_
      label_eq := ?_
      eq_zero_or_eq_one := ?_
      not_monotoneOn := ?_
      not_antitoneOn := ?_ }
  · intro t ht0 ht1
    rw [he']
    rcases lt_or_eq_of_le (codingDist_nonneg e u (circularShift u t)) with hpos' | hzero
    · exact hpos'
    · exfalso
      have hσu : circularShift u t = u := hleaf _ hzero.symm
      rcases (circularShift_eq_u_iff hu0 hu1 t).mp hσu with ht | ht
      · exact ht0 ht
      · exact ht1 ht
  · rw [hz', hσ0, sub_self]
  · intro t ht0 ht1
    have hσne : circularShift u t ≠ u := by
      intro h
      rcases (circularShift_eq_u_iff hu0 hu1 t).mp h with ht | ht
      · exact ht0 ht
      · exact ht1 ht
    have := hlt (circularShift u t) hσne
    rw [hz']
    linarith
  · intro s t hcd
    have hcd' : codingDist e (circularShift u s) (circularShift u t) = 0 := by
      rwa [← hcd_reroot s t]
    have hz := hfib _ _ hcd'
    rw [hz' s, hz' t, hz]
  · intro s t v hts hvs hcd hzs hmin
    by_contra hs
    have hs0 : s ≠ 0 := fun h => hs (Or.inl h)
    have hs1 : s ≠ 1 := fun h => hs (Or.inr h)
    have hcd' : codingDist e (circularShift u s) (circularShift u t) = 0 := by
      rwa [← hcd_reroot s t]
    have hσt_err : circularShift u t = u → False := by
      intro htu
      rw [htu, codingDist_comm] at hcd'
      have hσs : circularShift u s = u := hleaf _ hcd'
      rcases (circularShift_eq_u_iff hu0 hu1 s).mp hσs with h | h
      · exact hs0 h
      · exact hs1 h
    have ht0 : t ≠ 0 := fun ht => hσt_err (by rw [ht, hσ0])
    have ht1 : t ≠ 1 := fun ht => hσt_err (by rw [ht, hσ1])
    have hσ_ne : circularShift u s ≠ circularShift u t := by
      intro h
      exact hts (circularShift_inj hs1 ht1 h).symm
    have hσs0 : circularShift u s ≠ 0 := by
      intro h0s
      have hcd0 : codingDist e 0 (circularShift u t) = 0 := by
        rw [← h0s]
        exact hcd'
      obtain ⟨hmin0, hmin1⟩ := codingDist_eq_zero_iff_aux.mp hcd0
      have heσt : e (circularShift u t) = 0 := by
        rw [hmin1, ← hmin0, h0]
      have hσt_ne1 : circularShift u t ≠ 1 := circularShift_ne_one u t
      have hσt0 : circularShift u t = 0 := by
        by_contra hne
        have hmem : circularShift u t ∈ Ioo (0 : I) 1 :=
          ⟨unitInterval.pos_iff_ne_zero.mpr hne,
            unitInterval.lt_one_iff_ne_one.mpr hσt_ne1⟩
        have := hpos _ hmem
        linarith
      exact hσ_ne (h0s.trans hσt0.symm)
    have hlower : ∀ y ∈ uIcc s v, z (circularShift u s) ≤ z (circularShift u y) := by
      intro y hy
      have hle : intervalMin z' s v ≤ z' y := intervalMin_le z' s v hy
      rw [← hmin] at hle
      rw [hz' s, hz' y] at hle
      linarith
    have hIncE : IsIncreaseTime e (circularShift u s) :=
      isIncreaseTime_of_codingDist_eq_zero hcd' hσ_ne
    have hIncZ : IsIncreaseTime z (circularShift u s) :=
      isIncreaseTime_of_local_shift hs0 hs1 hσs0 hvs hlower
    exact hinc (circularShift u s) ⟨hIncE, hIncZ⟩
  · intro t r r' hr0 hrr' hr'e
    have harc' : IsTreeArc e' (ancestorTime e' t) r r' :=
      isTreeArc_ancestorTime h0' hr0 hr'e
    have harc'' :
        IsTreeArc e (fun x => circularShift u (ancestorTime e' t x)) r r' := by
      intro x hx y hy
      have h := harc' x hx y hy
      rw [← hcd_reroot (ancestorTime e' t x) (ancestorTime e' t y)]
      exact h
    have hnot := (harc _ r r' hrr' harc'').1
    intro hM
    apply hnot
    intro x hx y hy hxy
    have h := hM hx hy hxy
    change z' (ancestorTime e' t x) ≤ z' (ancestorTime e' t y) at h
    rw [hz' (ancestorTime e' t x), hz' (ancestorTime e' t y)] at h
    change z (circularShift u (ancestorTime e' t x)) ≤
      z (circularShift u (ancestorTime e' t y))
    linarith
  · intro t r r' hr0 hrr' hr'e
    have harc' : IsTreeArc e' (ancestorTime e' t) r r' :=
      isTreeArc_ancestorTime h0' hr0 hr'e
    have harc'' :
        IsTreeArc e (fun x => circularShift u (ancestorTime e' t x)) r r' := by
      intro x hx y hy
      have h := harc' x hx y hy
      rw [← hcd_reroot (ancestorTime e' t x) (ancestorTime e' t y)]
      exact h
    have hnot := (harc _ r r' hrr' harc'').2
    intro hA
    apply hnot
    intro x hx y hy hxy
    have h := hA hx hy hxy
    change z' (ancestorTime e' t y) ≤ z' (ancestorTime e' t x) at h
    rw [hz' (ancestorTime e' t y), hz' (ancestorTime e' t x)] at h
    change z (circularShift u (ancestorTime e' t y)) ≤
      z (circularShift u (ancestorTime e' t x))
    linarith

/-- **Limits of rescaled codes, rerooted at the time of the least label**, satisfy the
conditions of a positive code almost surely. -/
theorem IsScaledCodeLimit.ae_exists_isPositiveTreeCode
    {μ : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))} (hμ : IsScaledCodeLimit μ) :
    ∀ᵐ p ∂(μ : Measure (C(I, ℝ) × C(I, ℝ))),
      ∃ u ∈ Ioo (0 : I) 1, (∀ s, s ≠ u → p.2 u < p.2 s) ∧ ∃ e' z' : C(I, ℝ),
        (∀ s, e' s = codingDist p.1 u (circularShift u s)) ∧
          (∀ s, z' s = p.2 (circularShift u s) - p.2 u) ∧ IsPositiveTreeCode e' z' := by
  filter_upwards [hμ.ae_exists_forall_lt, hμ.ae_apply_ends,
    hμ.ae_forall_eq_of_codingDist_eq_zero, hμ.ae_forall_not_isIncreaseTime,
    IsScaledCodeLimit.ae_forall_isTreeArc_not_monotoneOn hμ, hμ.ae_mem_codeBase]
    with p hmin_p hends_p hfib_p hinc_p harc_p hbase_p
  obtain ⟨u, hu, hlt, hleaf⟩ := hmin_p
  refine ⟨u, hu, hlt, (rerootCode u p).1, (rerootCode u p).2, ?_, ?_, ?_⟩
  · intro s
    exact rerootCode_fst_apply hbase_p u s
  · intro s
    exact rerootCode_snd_apply hbase_p u s
  · exact isPositiveTreeCode_of_forall_lt hends_p.2.1 hends_p.2.2.1 hends_p.1 hfib_p
      hinc_p harc_p hu hlt hleaf (fun s => rerootCode_fst_apply hbase_p u s)
      (fun s => rerootCode_snd_apply hbase_p u s)

end BrownianMap

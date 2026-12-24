/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Geometry.SimpleGeodesic
public import BrownianMap.Geometry.PseudometricCode
public import BrownianMap.Identification.LimitCode
public import BrownianMap.Geodesics.PositiveCode
public import BGW.ContinuumTrees.CodingReroot

/-!
# Simple geodesics of the Brownian sphere

For a coded pseudometric bounded by the cyclic label cost, such as `dStar`, the simple geodesics
from the times that code a point are the geodesics from this point to the point of least label,
given a description of the radial geodesics of the codes read from that time.
-/

@[expose] public section

open Set BGW.ContinuumTrees.Coding
open scoped unitInterval

namespace BrownianMap

/-- The two ends of the unit interval have the same label. -/
theorem IsLimitCode.label_zero_eq_label_one {e z : C(I, ℝ)} {D : C(I × I, ℝ)}
    (hcode : IsLimitCode e z D) : z 0 = z 1 := by
  have h₀ (t : I) : 0 ≤ e t := by
    rcases eq_or_ne t 0 with rfl | ht₀
    · exact hcode.contour_zero.ge
    rcases eq_or_ne t 1 with rfl | ht₁
    · exact hcode.contour_one.ge
    exact (hcode.contour_pos t ⟨lt_of_le_of_ne unitInterval.nonneg' ht₀.symm,
      lt_of_le_of_ne unitInterval.le_one' ht₁⟩).le
  have h₁ : codingDist e 0 1 = 0 := by
    have hmin₀ := le_intervalMin e 0 1 fun t _ => h₀ t
    have hmin₁ := intervalMin_le_left e 0 1
    have he₀ := hcode.contour_zero
    unfold codingDist
    rw [hcode.contour_one, he₀]
    linarith
  have h₂ := hcode.abs_sub_le 0 1
  rw [hcode.eq_zero_of_codingDist 0 1 h₁] at h₂
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h₂)

/-- The first time after `a` at which `z` takes a value `ℓ ≤ z a`, before a time with value at most
`ℓ`: the values before it are at least `ℓ`. -/
private theorem sInf_level_spec {z : C(I, ℝ)} {a b c : I} {ℓ : ℝ} (ha : ℓ ≤ z a) (hac : a ≤ c)
    (hcb : c ≤ b) (hc : z c ≤ ℓ) {T : Set I} (hT : ∀ t, t ∈ T ↔ a ≤ t ∧ t ≤ b ∧ z t = ℓ) :
    a ≤ sInf T ∧ sInf T ≤ b ∧ z (sInf T) = ℓ ∧ ∀ u, a ≤ u → u ≤ sInf T → ℓ ≤ z u := by
  have hivt {d : I} (had : a ≤ d) (hd : z d ≤ ℓ) : ∃ v, a ≤ v ∧ v ≤ d ∧ z v = ℓ := by
    obtain ⟨v, hv, hzv⟩ := intermediate_value_Icc' had z.continuous.continuousOn ⟨hd, ha⟩
    exact ⟨v, hv.1, hv.2, hzv⟩
  have hTeq : T = Icc a b ∩ z ⁻¹' {ℓ} := by
    ext t
    rw [hT]
    exact and_assoc.symm
  have hclosed : IsClosed T := by
    rw [hTeq]
    exact isClosed_Icc.inter (isClosed_singleton.preimage z.continuous)
  have hne : T.Nonempty := by
    obtain ⟨v, h₁, h₂, h₃⟩ := hivt hac hc
    exact ⟨v, (hT v).2 ⟨h₁, h₂.trans hcb, h₃⟩⟩
  obtain ⟨h₁, h₂, h₃⟩ := (hT _).1 (hclosed.csInf_mem hne (OrderBot.bddBelow T))
  refine ⟨h₁, h₂, h₃, fun u hau hu => ?_⟩
  by_contra hlt
  obtain ⟨v, hav, hvu, hzv⟩ := hivt hau (not_le.1 hlt).le
  have hle : sInf T ≤ v :=
    csInf_le (OrderBot.bddBelow T) ((hT v).2 ⟨hav, hvu.trans (hu.trans h₂), hzv⟩)
  have huv : u = v := le_antisymm (hu.trans hle) hvu
  rw [huv, hzv] at hlt
  exact hlt le_rfl

/-- The label of the time `simpleTime z s r` is `z s - r`, and the labels on one of the two arcs
between `s` and this time are at least `z s - r`. -/
theorem simpleTime_spec {z : C(I, ℝ)} (h01 : z 0 = z 1) {m s : I} {r : ℝ} (hr : 0 ≤ r)
    (hrm : r ≤ z s - z m) :
    z (simpleTime z s r) = z s - r ∧ z s - r ≤ cyclicMin z s (simpleTime z s r) := by
  unfold simpleTime
  split_ifs with h
  · obtain ⟨t, hst, ht⟩ := h
    obtain ⟨h₁, _, h₃, h₄⟩ := sInf_level_spec (ℓ := z s - r) (by linarith) hst le_top ht
      (T := {t | s ≤ t ∧ z t = z s - r})
      fun t => ⟨fun h => ⟨h.1, le_top, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
    refine ⟨h₃, le_cyclicMin_iff.2 (.inl fun u hu hu' => ?_)⟩
    rw [min_eq_left h₁] at hu
    rw [max_eq_right h₁] at hu'
    exact h₄ u hu hu'
  · push Not at h
    have hms : m ≤ s := le_of_not_ge fun hsm => absurd (h m hsm) (by linarith)
    have h0 : z s - r ≤ z 0 := by
      rw [h01]
      exact (h 1 le_top).le
    obtain ⟨_, h₂, h₃, h₄⟩ := sInf_level_spec h0 bot_le hms (by linarith : z m ≤ z s - r)
      (T := {t | t ≤ s ∧ z t = z s - r}) fun t => ⟨fun h => ⟨bot_le, h⟩, fun h => h.2⟩
    refine ⟨h₃, le_cyclicMin_iff.2 (.inr fun u hu => ?_)⟩
    rw [min_eq_right h₂, max_eq_left h₂] at hu
    exact hu.elim (h₄ u bot_le) fun hu => (h u hu).le

/-- A lower bound of `z` on `[a, b]` is a lower bound of the cyclic minimum. -/
private theorem le_cyclicMin_of_forall_Icc {z : C(I, ℝ)} {a b : I} (hab : a ≤ b) {ℓ : ℝ}
    (h : ∀ r ∈ Icc a b, ℓ ≤ z r) : ℓ ≤ cyclicMin z a b := by
  refine le_cyclicMin_iff.2 (.inl fun r hr hr' => h r ⟨?_, ?_⟩)
  · rwa [min_eq_left hab] at hr
  · rwa [max_eq_right hab] at hr'

/-- A lower bound of the labels on the times of `[a, b]`, read from the time `m`, is a lower bound
of the cyclic minimum between the two shifted times. -/
theorem le_cyclicMin_circularShift {z : C(I, ℝ)} (h01 : z 0 = z 1) {m : I} (hm : m < 1)
    {a b : I} (hab : a ≤ b) {ℓ : ℝ} (h : ∀ r ∈ Icc a b, ℓ ≤ z (circularShift m r)) :
    ℓ ≤ cyclicMin z (circularShift m a) (circularShift m b) := by
  have hm₀ : (0 : ℝ) ≤ m := m.2.1
  have hm₁ : (m : ℝ) < 1 := hm
  have hab' : (a : ℝ) ≤ b := hab
  have ha₀ : (0 : ℝ) ≤ a := a.2.1
  have hb₁ : (b : ℝ) ≤ 1 := b.2.2
  -- the part of the arc before the time `1`, and the part after it
  have hlow (w : I) (h₁ : (m : ℝ) + a ≤ w) (h₂ : (w : ℝ) ≤ m + b) (h₃ : (w : ℝ) < 1) : ℓ ≤ z w := by
    have hw : circularShift m ⟨w - m, by linarith, by linarith⟩ = w :=
      Subtype.ext (Int.fract_eq_iff.2 ⟨w.2.1, h₃, 0, by push_cast; ring⟩)
    rw [← hw]
    exact h _ ⟨show (a : ℝ) ≤ w - m by linarith, show (w : ℝ) - m ≤ b by linarith⟩
  have hhigh (w : I) (h₁ : (m : ℝ) + a - 1 ≤ w) (h₂ : (w : ℝ) ≤ m + b - 1) : ℓ ≤ z w := by
    have hw₀ : (0 : ℝ) ≤ w := w.2.1
    have hw : circularShift m ⟨w - m + 1, by linarith, by linarith⟩ = w :=
      Subtype.ext (Int.fract_eq_iff.2 ⟨hw₀, by linarith, 1, by push_cast; ring⟩)
    rw [← hw]
    exact h _ ⟨show (a : ℝ) ≤ w - m + 1 by linarith, show (w : ℝ) - m + 1 ≤ b by linarith⟩
  have hcoe_low {r : I} (hr : (m : ℝ) + r < 1) : (circularShift m r : ℝ) = m + r :=
    Int.fract_eq_iff.2 ⟨add_nonneg hm₀ r.2.1, hr, 0, by push_cast; ring⟩
  have hcoe_high {r : I} (hr : 1 ≤ (m : ℝ) + r) : (circularShift m r : ℝ) = m + r - 1 :=
    Int.fract_eq_iff.2 ⟨by linarith, by linarith [r.2.2], 1, by push_cast; ring⟩
  rcases lt_or_ge ((m : ℝ) + b) 1 with hb | hb
  · have hα := hcoe_low (r := a) (by linarith)
    have hβ := hcoe_low hb
    refine le_cyclicMin_of_forall_Icc (Subtype.coe_le_coe.1 (by linarith)) fun w hw => ?_
    have h₁ : (circularShift m a : ℝ) ≤ w := hw.1
    have h₂ : (w : ℝ) ≤ circularShift m b := hw.2
    exact hlow w (by linarith) (by linarith) (by linarith)
  · have hβ := hcoe_high hb
    rcases lt_or_ge ((m : ℝ) + a) 1 with ha | ha
    · have hα := hcoe_low ha
      have hle : circularShift m b ≤ circularShift m a := Subtype.coe_le_coe.1 (by linarith)
      refine le_cyclicMin_iff.2 (.inr fun w hw => ?_)
      rw [min_eq_right hle, max_eq_left hle] at hw
      rcases hw with hw | hw
      · have h₂ : (w : ℝ) ≤ circularShift m b := hw
        exact hhigh w (by linarith [w.2.1]) (by linarith)
      · have h₁ : (circularShift m a : ℝ) ≤ w := hw
        rcases w.2.2.lt_or_eq with hw₁ | hw₁
        · exact hlow w (by linarith) (by linarith) hw₁
        · have hw' : w = 1 := Subtype.ext hw₁
          rw [hw', ← h01]
          exact hhigh 0 (show (m : ℝ) + a - 1 ≤ 0 by linarith)
            (show (0 : ℝ) ≤ m + b - 1 by linarith)
    · have hα := hcoe_high ha
      refine le_cyclicMin_of_forall_Icc (Subtype.coe_le_coe.1 (by linarith)) fun w hw => ?_
      have h₁ : (circularShift m a : ℝ) ≤ w := hw.1
      have h₂ : (w : ℝ) ≤ circularShift m b := hw.2
      exact hhigh w (by linarith) (by linarith)

/-- Let `m < 1` and `z 0 = z 1`. Let a coded pseudometric be at most the cyclic label cost, with
`1`-Lipschitz labels, and let its distance from `m` to `t` be `z t - z m`. Suppose that, for the
codes read from `m`, with labels `z'`, every radial geodesic to a time `s` follows the ancestor
times, for `z'`, of a time `s'` that codes the same point as `s`. Then the geodesics from a point
`x` to the point of `m` are the simple geodesics from the times that code `x`. -/
theorem PseudometricCode.isGeodesicBetween_iff_simpleTime (c : PseudometricCode) {z z' : C(I, ℝ)}
    {m : I} (hm : m < 1) (h01 : z 0 = z 1) (hcost : ∀ s t, c.1 (s, t) ≤ cyclicCost z s t)
    (hlip : ∀ s t, |z s - z t| ≤ c.1 (s, t)) (hrad : ∀ t, c.1 (m, t) = z t - z m)
    (hz' : ∀ s, z' s = z (circularShift m s) - z m)
    (hclass : ∀ (s : I) (ω : ℝ → I),
      IsRadialGeodesic z' (fun s t => c.1 (circularShift m s, circularShift m t)) s ω →
        ∃ s', c.1 (circularShift m s, circularShift m s') = 0 ∧ ∀ t ∈ Icc 0 (z' s),
          c.1 (circularShift m (ω t), circularShift m (ancestorTime z' s' t)) = 0)
    (x : c.Quotient) (γ : ℝ → c.Quotient) :
    IsGeodesicBetween x (c.proj m) γ ↔ ∃ s, c.proj s = x ∧
      ∀ r ∈ Icc 0 (dist x (c.proj m)), γ r = c.proj (simpleTime z s r) := by
  -- two times with the same label, on an arc with larger labels, code the same point
  have hle {a b : I} {ℓ : ℝ} (h : ℓ ≤ cyclicMin z a b) : dist (c.proj a) (c.proj b) ≤
      z a + z b - 2 * ℓ := by
    rw [c.dist_proj]
    refine (hcost a b).trans ?_
    unfold cyclicCost
    linarith
  have heq {a b : I} {ℓ : ℝ} (ha : z a = ℓ) (hb : z b = ℓ) (h : ℓ ≤ cyclicMin z a b) :
      c.proj a = c.proj b :=
    dist_le_zero.1 ((hle h).trans (by rw [ha, hb]; linarith))
  have hlabel {a b : I} (h : c.proj a = c.proj b) : z a = z b := by
    have h₁ := hlip a b
    rw [c.proj_eq_proj_iff.1 h] at h₁
    exact sub_eq_zero.1 (abs_nonpos_iff.1 h₁)
  have hdist (s : I) : dist (c.proj s) (c.proj m) = z s - z m := by
    rw [dist_comm, c.dist_proj, hrad]
  have hmin (s : I) : z m ≤ z s := by
    linarith [hdist s, dist_nonneg (x := c.proj s) (y := c.proj m)]
  constructor
  · rintro ⟨hpath, h₀, h₁⟩
    -- every point is coded by a time read from `m`
    have hsurj (y : c.Quotient) : ∃ v, c.proj (circularShift m v) = y := by
      have hlt (w : I) (hw : (w : ℝ) < 1) : ∃ v, circularShift m v = w := by
        have hm₀ : (0 : ℝ) ≤ m := m.2.1
        have hm₁ : (m : ℝ) < 1 := hm
        have hw₀ : (0 : ℝ) ≤ w := w.2.1
        rcases le_total (m : ℝ) w with h | h
        · exact ⟨⟨w - m, by linarith, by linarith⟩,
            Subtype.ext (Int.fract_eq_iff.2 ⟨hw₀, hw, 0, by push_cast; ring⟩)⟩
        · exact ⟨⟨w - m + 1, by linarith, by linarith⟩,
            Subtype.ext (Int.fract_eq_iff.2 ⟨hw₀, hw, 1, by push_cast; ring⟩)⟩
      obtain ⟨w, rfl⟩ := c.proj_surjective y
      rcases w.2.2.lt_or_eq with hw | hw
      · obtain ⟨v, hv⟩ := hlt w hw
        exact ⟨v, congrArg c.proj hv⟩
      · obtain ⟨v, hv⟩ := hlt 0 one_pos
        have hw' : w = 1 := Subtype.ext hw
        refine ⟨v, ?_⟩
        rw [hv, hw']
        refine heq rfl h01.symm (le_cyclicMin_iff.2 (.inr fun r hr => ?_))
        have h01' : (0 : I) ≤ 1 := unitInterval.nonneg'
        rw [min_eq_left h01', max_eq_right h01'] at hr
        rcases hr with hr | hr
        · rw [le_antisymm hr unitInterval.nonneg']
        · rw [le_antisymm unitInterval.le_one' hr, h01]
    obtain ⟨a, rfl⟩ := hsurj x
    have hL : dist (c.proj (circularShift m a)) (c.proj m) = z' a := by rw [hdist, hz']
    rw [hL] at hpath h₁
    rw [hL]
    choose ω hω using fun t => hsurj (γ (z' a - t))
    have ha₀ : 0 ≤ z' a := hL ▸ dist_nonneg
    have hz₀ : circularShift m 0 = m :=
      Subtype.ext (Int.fract_eq_iff.2 ⟨m.2.1, hm, 0, by simp⟩)
    have hrgeo : IsRadialGeodesic z'
        (fun s t => c.1 (circularShift m s, circularShift m t)) a ω := by
      refine ⟨?_, ?_, fun r hr t ht => ?_⟩
      · change dist (c.proj (circularShift m 0)) (c.proj (circularShift m (ω 0))) = 0
        rw [hω, sub_zero, h₁, hz₀, dist_self]
      · change dist (c.proj (circularShift m (ω (z' a)))) (c.proj (circularShift m a)) = 0
        rw [hω, sub_self, h₀, dist_self]
      · change dist (c.proj (circularShift m (ω r))) (c.proj (circularShift m (ω t))) = _
        rw [hω, hω, hpath _ ⟨by linarith [hr.2], by linarith [hr.1]⟩ _
          ⟨by linarith [ht.2], by linarith [ht.1]⟩]
        congr 1
        ring
    obtain ⟨s', hs', hω'⟩ := hclass a ω hrgeo
    have hs : c.proj (circularShift m a) = c.proj (circularShift m s') := c.proj_eq_proj_iff.2 hs'
    have hzs : z' s' = z' a := by rw [hz', hz', hlabel hs]
    refine ⟨circularShift m s', hs.symm, fun r hr => ?_⟩
    have ht : z' a - r ∈ Icc 0 (z' a) := ⟨by linarith [hr.2], by linarith [hr.1]⟩
    have hz'₀ : z' 0 = 0 := by rw [hz', hz₀, sub_self]
    have hanc := apply_ancestorTime hz'₀ ht.1 (ht.2.trans hzs.ge)
    have hγ : γ r = c.proj (circularShift m (ancestorTime z' s' (z' a - r))) := by
      rw [← c.proj_eq_proj_iff.2 (hω' _ ht), hω, sub_sub_cancel]
    obtain ⟨h₂, h₃⟩ := simpleTime_spec h01 (m := m) (s := circularShift m s') hr.1
      (by rw [← hz', hzs]; exact hr.2)
    have hlev : z (circularShift m s') - r = z' a - r + z m := by rw [← hzs, hz']; ring
    rw [hγ]
    refine heq (ℓ := z (circularShift m s') - r) ?_ h₂ ?_
    · linarith [hz' (ancestorTime z' s' (z' a - r))]
    · refine le_trans (le_min ?_ h₃) (min_cyclicMin_le z _ (circularShift m s') _)
      refine le_cyclicMin_circularShift h01 hm (ancestorTime_le _ _ _) fun v hv => ?_
      have hv' : z' a - r ≤ z' v := by
        rcases hv.1.eq_or_lt with h | h
        · rw [← h, hanc]
        · exact (lt_apply_of_ancestorTime_lt h hv.2).le
      linarith [hz' v]
  · rintro ⟨s, rfl, hγ⟩
    rw [hdist] at hγ
    have hs := hmin s
    have hspec {r : ℝ} (hr : r ∈ Icc 0 (z s - z m)) :=
      simpleTime_spec h01 (m := m) (s := s) hr.1 hr.2
    have h₀ : (0 : ℝ) ∈ Icc 0 (z s - z m) := ⟨le_rfl, by linarith⟩
    have hL : z s - z m ∈ Icc 0 (z s - z m) := ⟨by linarith, le_rfl⟩
    have key {r t : ℝ} (hr : r ∈ Icc 0 (z s - z m)) (ht : t ∈ Icc 0 (z s - z m)) (hrt : r ≤ t) :
        dist (γ r) (γ t) = t - r := by
      obtain ⟨h₁, h₂⟩ := hspec hr
      obtain ⟨h₃, h₄⟩ := hspec ht
      rw [hγ r hr, hγ t ht]
      refine le_antisymm ((hle (ℓ := z s - t) ?_).trans ?_) ?_
      · refine le_trans (le_min ?_ h₄) (min_cyclicMin_le z _ s _)
        rw [cyclicMin_comm]
        linarith
      · rw [h₁, h₃]
        linarith
      · rw [c.dist_proj]
        refine le_trans ?_ (hlip _ _)
        rw [h₁, h₃]
        exact (le_abs_self _).trans' (by linarith)
    refine ⟨fun r hr t ht => ?_, ?_, ?_⟩
    · rw [hdist] at hr ht
      rcases le_total r t with h | h
      · rw [key hr ht h, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
      · rw [dist_comm, key ht hr h, abs_of_nonneg (sub_nonneg.2 h)]
    · rw [hγ 0 h₀]
      obtain ⟨h₁, h₂⟩ := hspec h₀
      rw [sub_zero] at h₁ h₂
      exact (heq rfl h₁ h₂).symm
    · rw [hdist, hγ _ hL]
      obtain ⟨h₁, _⟩ := hspec hL
      refine dist_eq_zero.1 ?_
      rw [hdist, h₁]
      ring

end BrownianMap

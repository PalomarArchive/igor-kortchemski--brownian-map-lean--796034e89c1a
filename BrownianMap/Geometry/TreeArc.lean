/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Geometry.AncestralLine

/-!
# Arcs in a coded tree

For a continuous coding function on the unit interval, we define arcs of the coded tree and
construct the arc between two times. We prove its endpoint, uniqueness and density properties.
-/

@[expose] public section

open Set Topology
open scoped unitInterval
open BGW.ContinuumTrees.Coding

namespace BrownianMap

/-- The times `f x`, `a ≤ x ≤ b`, represent an arc of the tree coded by `e`, parametrized by
its length. -/
def IsTreeArc (e : C(I, ℝ)) (f : ℝ → I) (a b : ℝ) : Prop :=
  ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, codingDist e (f x) (f y) = |x - y|

/-- Times that represent the arc from the point of `s` to the point of `t`: down the
ancestral line of `s` to the last common ancestor, then up the ancestral line of `t`. -/
noncomputable def treeArc (e : C(I, ℝ)) (s t : I) (x : ℝ) : I :=
  if x ≤ e s - intervalMin e s t then ancestorTime e s (e s - x)
  else ancestorTime e t (e t - (codingDist e s t - x))

private lemma intervalMin_nonneg {e : C(I, ℝ)} (he : ∀ t, 0 ≤ e t) (s t : I) :
    0 ≤ intervalMin e s t := by
  obtain ⟨r, _, hr⟩ := exists_intervalMin e s t
  rw [hr]
  exact he r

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

private lemma e_eq_of_codingDist_eq_zero {e : C(I, ℝ)} {s t : I}
    (h : codingDist e s t = 0) : e s = e t := by
  rw [codingDist_eq_zero_iff] at h
  rw [h.1, h.2]

private lemma intervalMin_eq_left_of_codingDist_eq_zero {e : C(I, ℝ)} {s t : I}
    (h : codingDist e s t = 0) (u : I) : intervalMin e s u = intervalMin e t u := by
  have he := e_eq_of_codingDist_eq_zero h
  rw [codingDist_eq_zero_iff] at h
  have hst : intervalMin e s t = e s := h.1.symm
  have hts : intervalMin e t s = e s := by
    rw [intervalMin_comm]
    exact hst
  have hsu : intervalMin e s u ≤ e s := intervalMin_le_left e s u
  have htu : intervalMin e t u ≤ e s := by
    have hle := intervalMin_le_left e t u
    have het : e t = e s := he.symm
    linarith
  apply le_antisymm
  · have hm := min_intervalMin_le e t s u
    rw [hts, min_eq_right hsu] at hm
    exact hm
  · have hm := min_intervalMin_le e s t u
    rw [hst, min_eq_right htu] at hm
    exact hm

private lemma intervalMin_eq_right_of_codingDist_eq_zero {e : C(I, ℝ)} {s t : I}
    (h : codingDist e s t = 0) (u : I) : intervalMin e u s = intervalMin e u t := by
  have h' : codingDist e t s = 0 := by rwa [codingDist_comm] at h
  have hleft := intervalMin_eq_left_of_codingDist_eq_zero h' u
  rw [intervalMin_comm e u s, intervalMin_comm e u t, hleft]

private lemma codingDist_eq_left_of_codingDist_eq_zero {e : C(I, ℝ)} {s t : I}
    (h : codingDist e s t = 0) (u : I) : codingDist e s u = codingDist e t u := by
  have he := e_eq_of_codingDist_eq_zero h
  have hm := intervalMin_eq_left_of_codingDist_eq_zero h u
  rw [codingDist, codingDist, he, hm]

private lemma codingDist_eq_right_of_codingDist_eq_zero {e : C(I, ℝ)} {s t : I}
    (h : codingDist e s t = 0) (u : I) : codingDist e u s = codingDist e u t := by
  have he := e_eq_of_codingDist_eq_zero h
  have hm := intervalMin_eq_right_of_codingDist_eq_zero h u
  rw [codingDist, codingDist, he, hm]

private def IsAnc (e : C(I, ℝ)) (u t : I) : Prop := intervalMin e u t = e u

private lemma IsAncestorTime.isAnc {e : C(I, ℝ)} {u t : I} (h : IsAncestorTime e u t) :
    IsAnc e u t := h.2.symm

private lemma isAnc_of_codingDist_eq_zero {e : C(I, ℝ)} {s t : I}
    (h : codingDist e s t = 0) : IsAnc e s t ∧ IsAnc e t s := by
  rw [codingDist_eq_zero_iff] at h
  refine ⟨h.1.symm, ?_⟩
  show intervalMin e t s = e t
  rw [intervalMin_comm]
  exact h.2.symm

private lemma IsAnc.of_codingDist_zero_right {e : C(I, ℝ)} {u s t : I}
    (hu : IsAnc e u s) (hst : codingDist e s t = 0) : IsAnc e u t := by
  rw [codingDist_eq_zero_iff] at hst
  have heu : e u ≤ e s := by
    have hnonneg := codingDist_nonneg e u s
    rw [codingDist, hu] at hnonneg
    linarith
  have hlow := min_intervalMin_le e u s t
  rw [hu, hst.1.symm, min_eq_left heu] at hlow
  exact le_antisymm (intervalMin_le_left e u t) hlow

private lemma IsAnc.codingDist_eq_zero_of_eq_height {e : C(I, ℝ)} {u v t : I}
    (hu : IsAnc e u t) (hv : IsAnc e v t) (h : e u = e v) :
    codingDist e u v = 0 := by
  have hlow := min_intervalMin_le e u t v
  rw [hu, intervalMin_comm e t v, hv, ← h] at hlow
  have hmin : intervalMin e u v = e u :=
    le_antisymm (intervalMin_le_left e u v) (by simpa using hlow)
  rw [codingDist, hmin, h]
  ring

private lemma codingDist_of_anc_of_le_height {e : C(I, ℝ)} {u v t : I}
    (hu : IsAnc e u t) (hv : IsAnc e v t) (hle : e u ≤ e v) :
    codingDist e u v = e v - e u := by
  have hlow := min_intervalMin_le e u t v
  rw [hu, intervalMin_comm e t v, hv] at hlow
  have hmin : intervalMin e u v = e u :=
    le_antisymm (intervalMin_le_left e u v) (by simpa [min_eq_left hle] using hlow)
  rw [codingDist, hmin]
  ring

private lemma codingDist_of_anc_eq_abs {e : C(I, ℝ)} {u v t : I}
    (hu : IsAnc e u t) (hv : IsAnc e v t) :
    codingDist e u v = |e v - e u| := by
  rcases le_total (e u) (e v) with h | h
  · rw [codingDist_of_anc_of_le_height hu hv h, abs_of_nonneg (sub_nonneg.mpr h)]
  · have hvu : codingDist e v u = e u - e v :=
      codingDist_of_anc_of_le_height hv hu h
    rw [codingDist_comm, hvu, abs_of_nonpos (sub_nonpos.mpr h)]
    ring

private lemma min3_intervalMin_le (e : C(I, ℝ)) (a b c d : I) :
    min (min (intervalMin e a b) (intervalMin e b c)) (intervalMin e c d) ≤
      intervalMin e a d := by
  have h1 := min_intervalMin_le e a b c
  have h2 := min_intervalMin_le e a c d
  exact (min_le_min h1 le_rfl).trans h2

private lemma intervalMin_of_anc_of_levels_ge {e : C(I, ℝ)} {s t u v : I}
    (hsu : IsAnc e u s) (htv : IsAnc e v t)
    (hu : intervalMin e s t ≤ e u) (hv : intervalMin e s t ≤ e v) :
    intervalMin e u v = intervalMin e s t := by
  have hlow := min3_intervalMin_le e u s t v
  rw [hsu, intervalMin_comm e t v, htv, min_eq_right hu, min_eq_left hv] at hlow
  have hup := min3_intervalMin_le e s u v t
  have hsu' : intervalMin e s u = e u := by rw [intervalMin_comm]; exact hsu
  have huv_u : intervalMin e u v ≤ e u := intervalMin_le_left e u v
  have huv_v : intervalMin e u v ≤ e v := intervalMin_le_right e u v
  rw [hsu', htv] at hup
  have hinner : min (e u) (intervalMin e u v) = intervalMin e u v :=
    min_eq_right huv_u
  have houter : min (intervalMin e u v) (e v) = intervalMin e u v :=
    min_eq_left huv_v
  rw [hinner, houter] at hup
  exact le_antisymm hup hlow

private lemma codingDist_of_anc_of_levels_ge {e : C(I, ℝ)} {s t u v : I}
    (hsu : IsAnc e u s) (htv : IsAnc e v t)
    (hu : intervalMin e s t ≤ e u) (hv : intervalMin e s t ≤ e v) :
    codingDist e u v = e u + e v - 2 * intervalMin e s t := by
  rw [codingDist, intervalMin_of_anc_of_levels_ge hsu htv hu hv]

private lemma codingDist_eq_zero_of_anc_of_levels_eq_min {e : C(I, ℝ)} {s t u v : I}
    (hsu : IsAnc e u s) (htv : IsAnc e v t)
    (hu : e u = intervalMin e s t) (hv : e v = intervalMin e s t) :
    codingDist e u v = 0 := by
  have hmin := intervalMin_of_anc_of_levels_ge hsu htv hu.ge hv.ge
  rw [codingDist, hmin, hu, hv]
  ring

/-- An ancestral line is an arc of the tree. -/
theorem isTreeArc_ancestorTime {e : C(I, ℝ)} (h0 : e 0 = 0) {t : I} {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ e t) :
    IsTreeArc e (ancestorTime e t) a b := by
  intro x hx y hy
  have hx0 : 0 ≤ x := ha.trans hx.1
  have hxb : x ≤ e t := hx.2.trans hb
  have hy0 : 0 ≤ y := ha.trans hy.1
  have hyb : y ≤ e t := hy.2.trans hb
  have hancx : IsAnc e (ancestorTime e t x) t :=
    (isAncestorTime_ancestorTime h0 t hx0).isAnc
  have hancy : IsAnc e (ancestorTime e t y) t :=
    (isAncestorTime_ancestorTime h0 t hy0).isAnc
  have hex : e (ancestorTime e t x) = x := apply_ancestorTime h0 hx0 hxb
  have hey : e (ancestorTime e t y) = y := apply_ancestorTime h0 hy0 hyb
  rw [codingDist_of_anc_eq_abs hancx hancy, hex, hey, abs_sub_comm]

private lemma treeArc_left_mem {e : C(I, ℝ)} (h0 : e 0 = 0) (he : ∀ t, 0 ≤ e t)
    (s t : I) {x : ℝ} (hx : x ∈ Icc 0 (codingDist e s t))
    (hxL : x ≤ e s - intervalMin e s t) :
    IsAnc e (treeArc e s t x) s ∧ e (treeArc e s t x) = e s - x ∧
      intervalMin e s t ≤ e (treeArc e s t x) := by
  have hm := intervalMin_nonneg he s t
  have hlevel0 : 0 ≤ e s - x := by linarith [hxL, hm]
  have hlevel_le : e s - x ≤ e s := by linarith [hx.1]
  rw [treeArc, ite_eq_left hxL]
  have hanc : IsAnc e (ancestorTime e s (e s - x)) s :=
    (isAncestorTime_ancestorTime h0 s hlevel0).isAnc
  have hheight : e (ancestorTime e s (e s - x)) = e s - x :=
    apply_ancestorTime h0 hlevel0 hlevel_le
  refine ⟨hanc, hheight, ?_⟩
  linarith [hxL]

private lemma treeArc_right_mem {e : C(I, ℝ)} (h0 : e 0 = 0) (he : ∀ t, 0 ≤ e t)
    (s t : I) {x : ℝ} (hx : x ∈ Icc 0 (codingDist e s t))
    (hxR : ¬ x ≤ e s - intervalMin e s t) :
    IsAnc e (treeArc e s t x) t ∧
      e (treeArc e s t x) = e t - (codingDist e s t - x) ∧
      intervalMin e s t ≤ e (treeArc e s t x) := by
  have hm := intervalMin_nonneg he s t
  have hlevel : e t - (codingDist e s t - x) =
      intervalMin e s t + (x - (e s - intervalMin e s t)) := by
    rw [codingDist]
    ring
  have hpos : 0 ≤ x - (e s - intervalMin e s t) := by linarith
  have hlevel0 : 0 ≤ e t - (codingDist e s t - x) := by
    rw [hlevel]
    linarith
  have hlevel_le : e t - (codingDist e s t - x) ≤ e t := by
    linarith [hx.2]
  rw [treeArc, ite_eq_right hxR]
  have hanc : IsAnc e (ancestorTime e t (e t - (codingDist e s t - x))) t :=
    (isAncestorTime_ancestorTime h0 t hlevel0).isAnc
  have hheight : e (ancestorTime e t (e t - (codingDist e s t - x))) =
      e t - (codingDist e s t - x) :=
    apply_ancestorTime h0 hlevel0 hlevel_le
  refine ⟨hanc, hheight, ?_⟩
  rw [hlevel] at hheight ⊢
  linarith

/-- The arc between two times. -/
theorem isTreeArc_treeArc {e : C(I, ℝ)} (h0 : e 0 = 0) (he : ∀ t, 0 ≤ e t) (s t : I) :
    IsTreeArc e (treeArc e s t) 0 (codingDist e s t) := by
  intro x hx y hy
  by_cases hxL : x ≤ e s - intervalMin e s t
  · by_cases hyL : y ≤ e s - intervalMin e s t
    · obtain ⟨hancx, hex, _⟩ := treeArc_left_mem h0 he s t hx hxL
      obtain ⟨hancy, hey, _⟩ := treeArc_left_mem h0 he s t hy hyL
      rw [codingDist_of_anc_eq_abs hancx hancy, hex, hey]
      congr 1
      ring
    · obtain ⟨hancx, hex, hlevx⟩ := treeArc_left_mem h0 he s t hx hxL
      obtain ⟨hancy, hey, hlevy⟩ := treeArc_right_mem h0 he s t hy hyL
      have hxy : x < y := lt_of_le_of_lt hxL (not_le.mp hyL)
      have hdist := codingDist_of_anc_of_levels_ge hancx hancy hlevx hlevy
      rw [hdist, hex, hey, codingDist]
      rw [abs_of_nonpos (sub_nonpos.mpr hxy.le)]
      ring
  · by_cases hyL : y ≤ e s - intervalMin e s t
    · obtain ⟨hancx, hex, hlevx⟩ := treeArc_right_mem h0 he s t hx hxL
      obtain ⟨hancy, hey, hlevy⟩ := treeArc_left_mem h0 he s t hy hyL
      have hyx : y < x := lt_of_le_of_lt hyL (not_le.mp hxL)
      have hlevx' : intervalMin e t s ≤ e (treeArc e s t x) := by
        rwa [intervalMin_comm]
      have hlevy' : intervalMin e t s ≤ e (treeArc e s t y) := by
        rwa [intervalMin_comm]
      have hdist := codingDist_of_anc_of_levels_ge hancx hancy hlevx' hlevy'
      rw [intervalMin_comm e t s] at hdist
      rw [hdist, hex, hey, codingDist]
      rw [abs_of_nonneg (sub_nonneg.mpr hyx.le)]
      ring
    · obtain ⟨hancx, hex, _⟩ := treeArc_right_mem h0 he s t hx hxL
      obtain ⟨hancy, hey, _⟩ := treeArc_right_mem h0 he s t hy hyL
      rw [codingDist_of_anc_eq_abs hancx hancy, hex, hey, abs_sub_comm]
      congr 1
      ring

/-- The start of the arc between `s` and `t` is the point of `s`. -/
theorem codingDist_treeArc_zero {e : C(I, ℝ)} (s t : I) :
    codingDist e (treeArc e s t 0) s = 0 := by
  have hle : (0 : ℝ) ≤ e s - intervalMin e s t := sub_nonneg.mpr (intervalMin_le_left e s t)
  have htree : treeArc e s t 0 = s := by
    rw [treeArc, ite_eq_left hle, sub_zero, ancestorTime_eq_self le_rfl]
  rw [htree]
  exact codingDist_self e s

/-- The end of the arc between `s` and `t` is the point of `t`. -/
theorem codingDist_treeArc_codingDist {e : C(I, ℝ)} (h0 : e 0 = 0)
    (he : ∀ t, 0 ≤ e t) (s t : I) :
    codingDist e (treeArc e s t (codingDist e s t)) t = 0 := by
  by_cases h : codingDist e s t ≤ e s - intervalMin e s t
  · have hm_le_t : intervalMin e s t ≤ e t := intervalMin_le_right e s t
    have hm_le_s : intervalMin e s t ≤ e s := intervalMin_le_left e s t
    have het : e t = intervalMin e s t := by
      have := h
      rw [codingDist] at this
      linarith
    have harg : e s - codingDist e s t = intervalMin e s t := by
      rw [codingDist, het]
      ring
    have hm0 := intervalMin_nonneg he s t
    rw [treeArc, ite_eq_left h, harg]
    have hu : IsAnc e (ancestorTime e s (intervalMin e s t)) s :=
      (isAncestorTime_ancestorTime h0 s hm0).isAnc
    have hu' : e (ancestorTime e s (intervalMin e s t)) = intervalMin e s t :=
      apply_ancestorTime h0 hm0 hm_le_s
    have ht : IsAnc e t s := by
      show intervalMin e t s = e t
      rw [intervalMin_comm]
      exact het.symm
    exact hu.codingDist_eq_zero_of_eq_height ht (by rw [hu', het])
  · rw [treeArc, ite_eq_right h, sub_self, sub_zero, ancestorTime_eq_self le_rfl]
    exact codingDist_self e t

private lemma ancestorTime_codingDist_of_codingDist_zero {e : C(I, ℝ)} (h0 : e 0 = 0)
    {A s : I} (hAs : codingDist e A s = 0) {r : ℝ} (hr0 : 0 ≤ r) (hrA : r ≤ e A) :
    codingDist e (ancestorTime e A r) (ancestorTime e s r) = 0 := by
  have heq := e_eq_of_codingDist_eq_zero hAs
  have hrAs : r ≤ e s := by rwa [← heq]
  have hu : IsAnc e (ancestorTime e A r) A :=
    (isAncestorTime_ancestorTime h0 A hr0).isAnc
  have hv : IsAnc e (ancestorTime e s r) s :=
    (isAncestorTime_ancestorTime h0 s hr0).isAnc
  have hu' : e (ancestorTime e A r) = r := apply_ancestorTime h0 hr0 hrA
  have hv' : e (ancestorTime e s r) = r := apply_ancestorTime h0 hr0 hrAs
  have hu_s : IsAnc e (ancestorTime e A r) s :=
    hu.of_codingDist_zero_right hAs
  exact hu_s.codingDist_eq_zero_of_eq_height hv (by rw [hu', hv'])

private lemma treeArc_codingDist_of_endpoints {e : C(I, ℝ)} (h0 : e 0 = 0)
    (he : ∀ t, 0 ≤ e t) {A s B t : I}
    (hAs : codingDist e A s = 0) (hBt : codingDist e B t = 0)
    {z : ℝ} (hz0 : 0 ≤ z) (hzd : z ≤ codingDist e A B) :
    codingDist e (treeArc e A B z) (treeArc e s t z) = 0 := by
  have hmAB : intervalMin e A B = intervalMin e s t := by
    rw [intervalMin_eq_left_of_codingDist_eq_zero hAs B]
    exact intervalMin_eq_right_of_codingDist_eq_zero hBt s
  have heA := e_eq_of_codingDist_eq_zero hAs
  have heB := e_eq_of_codingDist_eq_zero hBt
  have hdAB : codingDist e A B = codingDist e s t := by
    rw [codingDist, codingDist, hmAB, heA, heB]
  have hthreshold : e A - intervalMin e A B = e s - intervalMin e s t := by
    rw [hmAB, heA]
  by_cases hz : z ≤ e A - intervalMin e A B
  · have hz' : z ≤ e s - intervalMin e s t := by rwa [← hthreshold]
    rw [treeArc, treeArc, ite_eq_left hz, ite_eq_left hz']
    have h := ancestorTime_codingDist_of_codingDist_zero h0 hAs
      (r := e A - z) (by linarith [intervalMin_nonneg he A B])
      (by linarith [intervalMin_le_left e A B])
    simpa [← heA] using h
  · have hz' : ¬ z ≤ e s - intervalMin e s t := by rwa [← hthreshold]
    rw [treeArc, treeArc, ite_eq_right hz, ite_eq_right hz', ← hdAB]
    have hm := intervalMin_nonneg he A B
    have hgt : e A - intervalMin e A B < z := not_le.mp hz
    have harg0 : 0 ≤ e B - (codingDist e A B - z) := by
      have harg : e B - (codingDist e A B - z) =
          intervalMin e A B + (z - (e A - intervalMin e A B)) := by
        rw [codingDist]
        ring
      rw [harg]
      linarith
    have hargB : e B - (codingDist e A B - z) ≤ e B := by linarith
    have h := ancestorTime_codingDist_of_codingDist_zero h0 hBt
      (r := e B - (codingDist e A B - z)) harg0 hargB
    simpa [← heB] using h

private lemma IsTreeArc.exists_anc_of_mem {e : C(I, ℝ)} {f : ℝ → I} {a b x : ℝ}
    (hf : IsTreeArc e f a b) (hx : x ∈ Icc a b) :
    (IsAnc e (f x) (f a) ∧ e (f x) = e (f a) - (x - a) ∧
      intervalMin e (f a) (f b) ≤ e (f x)) ∨
    (IsAnc e (f x) (f b) ∧ e (f x) = e (f b) - (b - x) ∧
      intervalMin e (f a) (f b) ≤ e (f x)) := by
  set A := f a
  set B := f b
  set y := f x
  have hab : a ≤ b := hx.1.trans hx.2
  have hAx : codingDist e A y = x - a := by
    have h := hf x hx a ⟨le_rfl, hab⟩
    change codingDist e (f x) (f a) = |x - a| at h
    rw [codingDist_comm, h, abs_of_nonneg (sub_nonneg.mpr hx.1)]
  have hyB : codingDist e y B = b - x := by
    have h := hf x hx b ⟨hab, le_rfl⟩
    change codingDist e (f x) (f b) = |x - b| at h
    rw [h, abs_of_nonpos (sub_nonpos.mpr hx.2)]
    ring
  have hAB : codingDist e A B = b - a := by
    have h := hf a ⟨le_rfl, hab⟩ b ⟨hab, le_rfl⟩
    change codingDist e (f a) (f b) = |a - b| at h
    rw [h, abs_of_nonpos (sub_nonpos.mpr hab)]
    ring
  have hsum : codingDist e A y + codingDist e y B = codingDist e A B := by
    rw [hAx, hyB, hAB]
    ring
  set mA := intervalMin e A B
  set m1 := intervalMin e A y
  set m2 := intervalMin e y B
  have halg : e y + mA = m1 + m2 := by
    rw [codingDist, codingDist, codingDist] at hsum
    linarith
  have hm1_le : m1 ≤ e y := intervalMin_le_right e A y
  have hm2_le : m2 ≤ e y := intervalMin_le_left e y B
  have hmA_le_m1 : mA ≤ m1 := by linarith
  have hmA_le_m2 : mA ≤ m2 := by linarith
  have hmin : min m1 m2 = mA :=
    le_antisymm (min_intervalMin_le e A y B) (le_min hmA_le_m1 hmA_le_m2)
  rcases le_total m1 m2 with h12 | h21
  · have hm1 : m1 = mA := by rwa [min_eq_left h12] at hmin
    have hm2 : m2 = e y := by linarith
    right
    have hanc : IsAnc e y B := hm2
    have hey : e y = e B - (b - x) := by
      rw [codingDist] at hyB
      linarith
    refine ⟨hanc, hey, ?_⟩
    linarith
  · have hm2 : m2 = mA := by rwa [min_eq_right h21] at hmin
    have hm1 : m1 = e y := by linarith
    left
    have hanc : IsAnc e y A := by
      show intervalMin e y A = e y
      rw [intervalMin_comm]
      exact hm1
    have hey : e y = e A - (x - a) := by
      rw [codingDist] at hAx
      linarith
    refine ⟨hanc, hey, ?_⟩
    linarith

/-- **Uniqueness of arcs.** An arc of the tree is the arc between its ends. -/
theorem IsTreeArc.codingDist_treeArc {e : C(I, ℝ)} (h0 : e 0 = 0)
    (he : ∀ t, 0 ≤ e t) {f : ℝ → I} {a b : ℝ} (hf : IsTreeArc e f a b)
    {s t : I} (hs : codingDist e (f a) s = 0) (ht : codingDist e (f b) t = 0)
    {x : ℝ} (hx : x ∈ Icc a b) :
    codingDist e (f x) (treeArc e s t (x - a)) = 0 := by
  set A := f a
  set B := f b
  set y := f x
  set z := x - a
  have hz0 : 0 ≤ z := sub_nonneg.mpr hx.1
  have hab : a ≤ b := hx.1.trans hx.2
  have hAB : codingDist e A B = b - a := by
    have h := hf a ⟨le_rfl, hab⟩ b ⟨hab, le_rfl⟩
    change codingDist e (f a) (f b) = |a - b| at h
    rw [h, abs_of_nonpos (sub_nonpos.mpr hab)]
    ring
  have hbx : b - x = codingDist e A B - z := by rw [hAB]; ring
  have hzd : z ≤ codingDist e A B := by rw [hAB]; linarith [hx.2]
  have hm := intervalMin_nonneg he A B
  have hdABdef : codingDist e A B = e A + e B - 2 * intervalMin e A B := rfl
  have hy_tree : codingDist e y (treeArc e A B z) = 0 := by
    rcases IsTreeArc.exists_anc_of_mem hf hx with
      ⟨hanc, hey, hlev⟩ | ⟨hanc, hey, hlev⟩
    · have hzL : z ≤ e A - intervalMin e A B := by linarith
      have harg : e A - z = e y := by linarith
      have hlevel0 : 0 ≤ e A - z := by linarith
      have hlevel_le : e A - z ≤ e A := by linarith
      have htree_anc : IsAnc e (treeArc e A B z) A := by
        rw [treeArc, ite_eq_left hzL]
        exact (isAncestorTime_ancestorTime h0 A hlevel0).isAnc
      have htree_height : e (treeArc e A B z) = e y := by
        rw [treeArc, ite_eq_left hzL]
        rw [apply_ancestorTime h0 hlevel0 (by linarith)]
        exact harg
      exact hanc.codingDist_eq_zero_of_eq_height htree_anc (by rw [htree_height])
    · have hz_ge : e A - intervalMin e A B ≤ z := by linarith
      by_cases hzL : z ≤ e A - intervalMin e A B
      · have hzeq : z = e A - intervalMin e A B := le_antisymm hzL hz_ge
        have hey_eq : e y = intervalMin e A B := by linarith
        have hlevel0 : 0 ≤ e A - z := by linarith
        have hlevel_le : e A - z ≤ e A := by linarith
        have htree_anc : IsAnc e (treeArc e A B z) A := by
          rw [treeArc, ite_eq_left hzL]
          exact (isAncestorTime_ancestorTime h0 A hlevel0).isAnc
        have htree_height : e (treeArc e A B z) = intervalMin e A B := by
          rw [treeArc, ite_eq_left hzL]
          rw [apply_ancestorTime h0 hlevel0 (by linarith)]
          linarith
        have hdist := codingDist_eq_zero_of_anc_of_levels_eq_min hanc htree_anc
          (s := B) (t := A) (by rw [hey_eq, intervalMin_comm])
          (by rw [htree_height, intervalMin_comm])
        exact hdist
      · have harg : e B - (codingDist e A B - z) = e y := by linarith
        have hlevel0 : 0 ≤ e B - (codingDist e A B - z) := by linarith
        have hlevel_le : e B - (codingDist e A B - z) ≤ e B := by linarith
        have htree_anc : IsAnc e (treeArc e A B z) B := by
          rw [treeArc, ite_eq_right hzL]
          exact (isAncestorTime_ancestorTime h0 B hlevel0).isAnc
        have htree_height : e (treeArc e A B z) = e y := by
          rw [treeArc, ite_eq_right hzL]
          rw [apply_ancestorTime h0 hlevel0 (by linarith)]
          exact harg
        exact hanc.codingDist_eq_zero_of_eq_height htree_anc (by rw [htree_height])
  have htree_class := treeArc_codingDist_of_endpoints h0 he hs ht hz0 hzd
  have htri := codingDist_triangle e y (treeArc e A B z) (treeArc e s t z)
  rw [hy_tree, htree_class, add_zero] at htri
  exact le_antisymm htri (codingDist_nonneg e y (treeArc e s t z))

private lemma dist_le_of_mem_uIcc {s t v : I} (hv : v ∈ uIcc s t) :
    dist v s ≤ dist t s := by
  rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
  rcases Set.mem_uIcc.mp hv with ⟨hsv, hvt⟩ | ⟨htv, hvs⟩
  · have hsv' : (s : ℝ) ≤ v := hsv
    have hvt' : (v : ℝ) ≤ t := hvt
    rw [abs_of_nonneg (by linarith : 0 ≤ (v : ℝ) - s),
      abs_of_nonneg (by linarith : 0 ≤ (t : ℝ) - s)]
    linarith
  · have htv' : (t : ℝ) ≤ v := htv
    have hvs' : (v : ℝ) ≤ s := hvs
    rw [abs_of_nonpos (by linarith : (v : ℝ) - s ≤ 0),
      abs_of_nonpos (by linarith : (t : ℝ) - s ≤ 0)]
    linarith

private lemma intervalMin_eq_of_gt_on_uIcc {e : C(I, ℝ)} {c B q : I} {m0 : ℝ}
    (hcb : intervalMin e c B = m0)
    (hgt : ∀ v ∈ uIcc B q, m0 < e v) :
    intervalMin e c q = m0 := by
  have hBq : m0 < intervalMin e B q := by
    obtain ⟨r, hr, hmin⟩ := exists_intervalMin e B q
    rw [hmin]
    exact hgt r hr
  apply le_antisymm
  · obtain ⟨r, hr, hmin⟩ := exists_intervalMin e c B
    have hrm : e r = m0 := by rw [← hcb, hmin]
    rcases Set.uIcc_subset_uIcc_union_uIcc hr with h | h
    · exact (intervalMin_le e c q h).trans (le_of_eq hrm)
    · have hBr : r ∈ uIcc B q := by rwa [Set.uIcc_comm q B] at h
      exact False.elim ((not_lt_of_ge (le_of_eq hrm)) (hgt r hBr))
  · have hm := min_intervalMin_le e c B q
    rw [hcb, min_eq_left (le_of_lt hBq)] at hm
    exact hm

/-- **Arcs that start at a given point, reduced to a countable family.** Except near its end, an
arc from the point of `c` is part of the arc from `c` to some time of a given dense set. -/
theorem IsTreeArc.exists_mem_codingDist_treeArc_left {e : C(I, ℝ)} (h0 : e 0 = 0)
    (he : ∀ t, 0 ≤ e t) {Q : Set I} (hQ : Dense Q)
    {f : ℝ → I} {a b b' : ℝ} (hf : IsTreeArc e f a b) {c : I}
    (hc : codingDist e (f a) c = 0) (hab : a ≤ b') (hb : b' < b) :
    ∃ q ∈ Q, b' - a ≤ codingDist e c q ∧
      ∀ x ∈ Icc a b', codingDist e (f x) (treeArc e c q (x - a)) = 0 := by
  set A := f a
  set B := f b
  have hab' : a ≤ b := hab.trans hb.le
  have hAB : codingDist e A B = b - a := by
    have h := hf a ⟨le_rfl, hab'⟩ b ⟨hab', le_rfl⟩
    change codingDist e (f a) (f b) = |a - b| at h
    rw [h, abs_of_nonpos (sub_nonpos.mpr hab')]
    ring
  have hAm : intervalMin e A B = intervalMin e c B :=
    intervalMin_eq_left_of_codingDist_eq_zero hc B
  let m0 : ℝ := intervalMin e c B
  have hAm0 : intervalMin e A B = m0 := hAm
  have heAc : e A = e c := e_eq_of_codingDist_eq_zero hc
  have hdcB : codingDist e c B = b - a := by
    rw [← codingDist_eq_left_of_codingDist_eq_zero hc B]
    exact hAB
  have hdcB_unfold : codingDist e c B = e c + e B - 2 * m0 := rfl
  have hm0_le_eB : m0 ≤ e B := intervalMin_le_right e c B
  have hm0_nonneg : 0 ≤ m0 := intervalMin_nonneg he c B
  by_cases hcase : e B ≤ m0
  · have heBm0 : e B = m0 := le_antisymm hcase hm0_le_eB
    have hRA_pos : m0 < e c - (b' - a) := by
      have hbb' : 0 < b - b' := sub_pos.mpr hb
      linarith [hdcB, hdcB_unfold, heBm0]
    have hev : ∀ᶠ v in 𝓝 B, e v < e c - (b' - a) :=
      (tendsto_order.mp e.continuous.continuousAt).2 _ (by linarith [heBm0, hRA_pos])
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.mem_nhds_iff.mp (show {v : I | e v < e c - (b' - a)} ∈ 𝓝 B from hev)
    obtain ⟨q, hqQ, hqball⟩ :=
      hQ.exists_mem_open Metric.isOpen_ball ⟨B, Metric.mem_ball_self hδ⟩
    have hq_lt : e q < e c - (b' - a) := hball hqball
    have hm_le_eq : intervalMin e c q ≤ e q := intervalMin_le_right e c q
    have hm_lt : intervalMin e c q < e c - (b' - a) := lt_of_le_of_lt hm_le_eq hq_lt
    have hdcq : b' - a ≤ codingDist e c q := by
      rw [codingDist]
      linarith
    refine ⟨q, hqQ, hdcq, ?_⟩
    intro x hx
    have hxab : x ∈ Icc a b := ⟨hx.1, le_of_lt (lt_of_le_of_lt hx.2 hb)⟩
    rcases IsTreeArc.exists_anc_of_mem hf hxab with
      ⟨hanc, hey, hlev⟩ | ⟨hanc, hey, hlev⟩
    · have hanc_c : IsAnc e (f x) c := hanc.of_codingDist_zero_right hc
      have hey_c : e (f x) = e c - (x - a) := by linarith
      have hlev_m0 : m0 ≤ e (f x) := by linarith
      have hzL : x - a ≤ e c - intervalMin e c q := by
        have hx' : x - a ≤ b' - a := by linarith [hx.2]
        linarith [hm_lt, hx']
      rw [treeArc, ite_eq_left hzL]
      have harg : e c - (x - a) = e (f x) := hey_c.symm
      have hlevel0 : 0 ≤ e c - (x - a) := by linarith [hlev_m0, hm0_nonneg]
      have hlevel_le : e c - (x - a) ≤ e c := by linarith [hx.1]
      have htree_anc : IsAnc e (ancestorTime e c (e c - (x - a))) c :=
        (isAncestorTime_ancestorTime h0 c hlevel0).isAnc
      have htree_height : e (ancestorTime e c (e c - (x - a))) = e (f x) := by
        rw [apply_ancestorTime h0 hlevel0 hlevel_le, harg]
      exact hanc_c.codingDist_eq_zero_of_eq_height htree_anc (by rw [htree_height])
    · exfalso
      have hbx : 0 < b - x := by linarith [hx.2, hb]
      linarith [hlev, hAm0, hey, heBm0, hbx]
  · have hm0_lt_eB : m0 < e B := lt_of_not_ge hcase
    let M : ℝ := max m0 (e B - (b - b'))
    have hM_lt_eB : M < e B := max_lt hm0_lt_eB (by linarith [hb])
    have hev : ∀ᶠ v in 𝓝 B, M < e v :=
      (tendsto_order.mp e.continuous.continuousAt).1 M hM_lt_eB
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.mem_nhds_iff.mp (show {v : I | M < e v} ∈ 𝓝 B from hev)
    obtain ⟨q, hqQ, hqball⟩ :=
      hQ.exists_mem_open Metric.isOpen_ball ⟨B, Metric.mem_ball_self hδ⟩
    have hqdist : dist q B < δ := hqball
    have hgt_all : ∀ v ∈ uIcc B q, M < e v := by
      intro v hv
      exact hball (lt_of_le_of_lt (dist_le_of_mem_uIcc hv) hqdist)
    have hm_cq : intervalMin e c q = m0 :=
      intervalMin_eq_of_gt_on_uIcc rfl
        (fun v hv => lt_of_le_of_lt (le_max_left _ _) (hgt_all v hv))
    have hRB_lt_mBq : e B - (b - b') < intervalMin e B q := by
      obtain ⟨r, hr, hmin⟩ := exists_intervalMin e B q
      rw [hmin]
      exact lt_of_le_of_lt (le_max_right m0 _) (hgt_all r hr)
    have hRB_lt_eq : e B - (b - b') < e q :=
      lt_of_le_of_lt (le_max_right m0 _) (hgt_all q Set.right_mem_uIcc)
    have hdcq : b' - a ≤ codingDist e c q := by
      have hdiff : codingDist e c q - (b - a) = e q - e B := by
        rw [codingDist, hm_cq, ← hdcB, codingDist]
        ring
      linarith
    refine ⟨q, hqQ, hdcq, ?_⟩
    intro x hx
    have hxab : x ∈ Icc a b := ⟨hx.1, le_of_lt (lt_of_le_of_lt hx.2 hb)⟩
    rcases IsTreeArc.exists_anc_of_mem hf hxab with
      ⟨hanc, hey, hlev⟩ | ⟨hanc, hey, hlev⟩
    · have hanc_c : IsAnc e (f x) c := hanc.of_codingDist_zero_right hc
      have hey_c : e (f x) = e c - (x - a) := by linarith
      have hlev_m0 : m0 ≤ e (f x) := by linarith
      have hzL : x - a ≤ e c - intervalMin e c q := by linarith
      rw [treeArc, ite_eq_left hzL]
      have harg : e c - (x - a) = e (f x) := hey_c.symm
      have hlevel0 : 0 ≤ e c - (x - a) := by linarith [hlev_m0, hm0_nonneg]
      have hlevel_le : e c - (x - a) ≤ e c := by linarith [hx.1]
      have htree_anc : IsAnc e (ancestorTime e c (e c - (x - a))) c :=
        (isAncestorTime_ancestorTime h0 c hlevel0).isAnc
      have htree_height : e (ancestorTime e c (e c - (x - a))) = e (f x) := by
        rw [apply_ancestorTime h0 hlevel0 hlevel_le, harg]
      exact hanc_c.codingDist_eq_zero_of_eq_height htree_anc (by rw [htree_height])
    · have hlev_m0 : m0 ≤ e (f x) := by linarith
      have hR_bound : e (f x) ≤ e B - (b - b') := by linarith [hx.2]
      have hbx : b - x = (b - a) - (x - a) := by ring
      have hz_ge : e c - m0 ≤ x - a := by
        linarith [hlev_m0, hey, hbx, hdcB, hdcB_unfold]
      by_cases hzL : x - a ≤ e c - intervalMin e c q
      · have hzeq : x - a = e c - m0 := by linarith
        have hey_m0 : e (f x) = m0 := by
          linarith [hey, hbx, hzeq, hdcB, hdcB_unfold]
        rw [treeArc, ite_eq_left hzL]
        have harg : e c - (x - a) = m0 := by linarith
        have hlevel0 : 0 ≤ e c - (x - a) := by linarith [hm0_nonneg, harg]
        have hlevel_le : e c - (x - a) ≤ e c := by linarith [hx.1]
        have htree_anc : IsAnc e (ancestorTime e c (e c - (x - a))) c :=
          (isAncestorTime_ancestorTime h0 c hlevel0).isAnc
        have htree_height : e (ancestorTime e c (e c - (x - a))) = m0 := by
          rw [apply_ancestorTime h0 hlevel0 hlevel_le, harg]
        have hdist := codingDist_eq_zero_of_anc_of_levels_eq_min hanc htree_anc
          (s := B) (t := c) (by rw [hey_m0, intervalMin_comm])
          (by rw [htree_height, intervalMin_comm])
        exact hdist
      · rw [treeArc, ite_eq_right hzL]
        have htcq : codingDist e c q = e c + e q - 2 * m0 := by
          rw [codingDist, hm_cq]
        have harg : e q - (codingDist e c q - (x - a)) = e (f x) := by
          linarith [hey, hbx, hdcB, hdcB_unfold, htcq]
        have hlevel0 : 0 ≤ e q - (codingDist e c q - (x - a)) := by
          rw [harg]
          exact le_trans hm0_nonneg hlev_m0
        have hlevel_le : e q - (codingDist e c q - (x - a)) ≤ e q := by
          rw [harg]
          have hle_mBq : intervalMin e B q ≤ e q := intervalMin_le_right e B q
          linarith
        have hlt : e (f x) < intervalMin e q B := by
          rw [intervalMin_comm]
          exact lt_of_le_of_lt hR_bound hRB_lt_mBq
        have htree_eq : ancestorTime e q (e (f x)) = ancestorTime e B (e (f x)) :=
          ancestorTime_eq_of_lt hlt
        rw [harg, htree_eq]
        have hlevel_B : e (f x) ≤ e B := by linarith
        have htree_anc : IsAnc e (ancestorTime e B (e (f x))) B :=
          (isAncestorTime_ancestorTime h0 B (le_trans hm0_nonneg hlev_m0)).isAnc
        have htree_height : e (ancestorTime e B (e (f x))) = e (f x) :=
          apply_ancestorTime h0 (le_trans hm0_nonneg hlev_m0) hlevel_B
        exact hanc.codingDist_eq_zero_of_eq_height htree_anc (by rw [htree_height])

private lemma exists_mem_dense_gt_uIcc {e : C(I, ℝ)} {Q : Set I} (hQ : Dense Q)
    {x : I} {M : ℝ} (hM : M < e x) :
    ∃ q ∈ Q, ∀ v ∈ uIcc x q, M < e v := by
  have hev : ∀ᶠ v in 𝓝 x, M < e v :=
    (tendsto_order.mp e.continuous.continuousAt).1 M hM
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.mem_nhds_iff.mp (show {v : I | M < e v} ∈ 𝓝 x from hev)
  obtain ⟨q, hqQ, hqball⟩ :=
    hQ.exists_mem_open Metric.isOpen_ball ⟨x, Metric.mem_ball_self hδ⟩
  have hqdist : dist q x < δ := hqball
  refine ⟨q, hqQ, ?_⟩
  intro v hv
  exact hball (lt_of_le_of_lt (dist_le_of_mem_uIcc hv) hqdist)

private lemma exists_mem_dense_lt {e : C(I, ℝ)} {Q : Set I} (hQ : Dense Q)
    {x : I} {M : ℝ} (hM : e x < M) :
    ∃ q ∈ Q, e q < M := by
  have hev : ∀ᶠ v in 𝓝 x, e v < M :=
    (tendsto_order.mp e.continuous.continuousAt).2 M hM
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.mem_nhds_iff.mp (show {v : I | e v < M} ∈ 𝓝 x from hev)
  obtain ⟨q, hqQ, hqball⟩ :=
    hQ.exists_mem_open Metric.isOpen_ball ⟨x, Metric.mem_ball_self hδ⟩
  refine ⟨q, hqQ, hball hqball⟩

/-- **Arcs reduced to a countable family.** Except near its two ends, an arc of the tree is part
of the arc between two times of a given dense set. -/
theorem IsTreeArc.exists_mem_codingDist_treeArc {e : C(I, ℝ)} (h0 : e 0 = 0)
    (he : ∀ t, 0 ≤ e t) {Q : Set I} (hQ : Dense Q)
    {f : ℝ → I} {a b a' b' : ℝ} (hf : IsTreeArc e f a b)
    (ha : a < a') (hab : a' ≤ b') (hb : b' < b) :
    ∃ q₁ ∈ Q, ∃ q₂ ∈ Q, ∃ u : ℝ, 0 ≤ a' + u ∧
      b' + u ≤ codingDist e q₁ q₂ ∧
      ∀ x ∈ Icc a' b', codingDist e (f x) (treeArc e q₁ q₂ (x + u)) = 0 := by
  set A := f a
  set B := f b
  have hhab : a ≤ b := (ha.le.trans hab).trans hb.le
  have hAB : codingDist e A B = b - a := by
    have h := hf a ⟨le_rfl, hhab⟩ b ⟨hhab, le_rfl⟩
    change codingDist e (f a) (f b) = |a - b| at h
    rw [h, abs_of_nonpos (sub_nonpos.mpr hhab)]
    ring
  have hsub : Icc a' b' ⊆ Icc a b := fun x hx => ⟨ha.le.trans hx.1, hx.2.trans hb.le⟩
  let m0 : ℝ := intervalMin e A B
  have hm0_nonneg : 0 ≤ m0 := intervalMin_nonneg he A B
  have hm0_le_eA : m0 ≤ e A := intervalMin_le_left e A B
  have hm0_le_eB : m0 ≤ e B := intervalMin_le_right e A B
  have hAB_unfold : codingDist e A B = e A + e B - 2 * m0 := by rw [codingDist]
  by_cases hAeq : e A ≤ m0
  · have heAm0 : e A = m0 := le_antisymm hAeq hm0_le_eA
    have heB_gt : m0 < e B := by
      by_contra hnot
      have heBe : e B = m0 := le_antisymm (le_of_not_gt hnot) hm0_le_eB
      have hzero : codingDist e A B = 0 := by rw [codingDist, heAm0, heBe]; ring
      have hltab : a < b := lt_of_lt_of_le ha (hab.trans hb.le)
      linarith [hAB, hzero, hltab]
    have hLmin_gt : m0 < e B - (b - a') := by
      have hba' : b - a' = (b - a) - (a' - a) := by ring
      linarith [hAB, hAB_unfold, heAm0, hba', ha]
    obtain ⟨q1, hq1Q, hq1lt⟩ :=
      exists_mem_dense_lt (x := A) (M := e B - (b - a')) hQ (by linarith)
    have hMB_lt : max m0 (e B - (b - b')) < e B := max_lt heB_gt (by linarith [hb])
    obtain ⟨q2, hq2Q, hq2gt⟩ :=
      exists_mem_dense_gt_uIcc (x := B) (M := max m0 (e B - (b - b'))) hQ hMB_lt
    have hmBq2_gt : e B - (b - b') < intervalMin e B q2 := by
      obtain ⟨r, hr, hmin⟩ := exists_intervalMin e B q2
      rw [hmin]
      exact lt_of_le_of_lt (le_max_right _ _) (hq2gt r hr)
    have heq2_gt : e B - (b - b') < e q2 :=
      lt_of_le_of_lt (le_max_right _ _) (hq2gt q2 Set.right_mem_uIcc)
    let u : ℝ := codingDist e q1 q2 - e q2 + e B - b
    have hbound0 : 0 ≤ a' + u := by
      have hm12_le : intervalMin e q1 q2 ≤ e q1 := intervalMin_le_left e q1 q2
      have hlin : a' + u = a' + e q1 - 2 * intervalMin e q1 q2 + e B - b := by
        dsimp [u]
        rw [codingDist]
        ring
      have hpos : 0 < a' - e q1 + e B - b := by
        have hrew : a' - e q1 + e B - b = (e B - (b - a')) - e q1 := by ring
        rw [hrew]
        linarith
      linarith
    have hbound1 : b' + u ≤ codingDist e q1 q2 := by
      have hdiff : b' + u - codingDist e q1 q2 = e B - (b - b') - e q2 := by
        dsimp [u]
        ring
      linarith
    refine ⟨q1, hq1Q, q2, hq2Q, u, hbound0, hbound1, ?_⟩
    intro x hx
    have hxab : x ∈ Icc a b := hsub hx
    rcases IsTreeArc.exists_anc_of_mem hf hxab with
      ⟨hanc, hey, hlev⟩ | ⟨hanc, hey, hlev⟩
    · exfalso
      have hxa : a < x := lt_of_lt_of_le ha hx.1
      linarith [hlev, hey, heAm0, hxa]
    · have hlevel0 : 0 ≤ e (f x) := le_trans hm0_nonneg hlev
      have hR_bound : e (f x) ≤ e B - (b - b') := by linarith [hey, hx.2]
      have hL_ge : e B - (b - a') ≤ e (f x) := by linarith [hey, hx.1]
      have hm12_lt : intervalMin e q1 q2 < e (f x) :=
        lt_of_le_of_lt (intervalMin_le_left e q1 q2)
          (lt_of_lt_of_le hq1lt hL_ge)
      have hz_gt : e q1 - intervalMin e q1 q2 < x + u := by
        have hrew : x + u - (e q1 - intervalMin e q1 q2) =
            e (f x) - intervalMin e q1 q2 := by
          dsimp [u]
          rw [codingDist]
          linarith [hey]
        linarith
      have hzR : ¬ x + u ≤ e q1 - intervalMin e q1 q2 := not_le.mpr hz_gt
      rw [treeArc, ite_eq_right hzR]
      have harg2 : e q2 - (codingDist e q1 q2 - (x + u)) = e (f x) := by
        rw [hey]
        dsimp [u]
        ring
      have hlevel_le_q2 : e (f x) ≤ e q2 := by
        have hmBq_le : intervalMin e B q2 ≤ e q2 := intervalMin_le_right e B q2
        linarith [hR_bound, hmBq2_gt, hmBq_le]
      have htree_anc : IsAnc e
          (ancestorTime e q2 (e q2 - (codingDist e q1 q2 - (x + u)))) q2 :=
        (isAncestorTime_ancestorTime h0 q2 (by rw [harg2]; exact hlevel0)).isAnc
      have htree_height : e
          (ancestorTime e q2 (e q2 - (codingDist e q1 q2 - (x + u)))) = e (f x) := by
        rw [apply_ancestorTime h0 (by rw [harg2]; exact hlevel0)
          (by rw [harg2]; exact hlevel_le_q2), harg2]
      have hlt : e (f x) < intervalMin e q2 B := by
        rw [intervalMin_comm]
        exact lt_of_le_of_lt hR_bound hmBq2_gt
      have htree_eq : ancestorTime e q2 (e (f x)) = ancestorTime e B (e (f x)) :=
        ancestorTime_eq_of_lt hlt
      rw [harg2, htree_eq]
      have hlevelB : e (f x) ≤ e B := by
        have hRB_le_eB : e B - (b - b') ≤ e B := by linarith [hb]
        linarith [hR_bound, hRB_le_eB]
      have htree_ancB : IsAnc e (ancestorTime e B (e (f x))) B :=
        (isAncestorTime_ancestorTime h0 B hlevel0).isAnc
      have htree_heightB : e (ancestorTime e B (e (f x))) = e (f x) :=
        apply_ancestorTime h0 hlevel0 hlevelB
      exact hanc.codingDist_eq_zero_of_eq_height htree_ancB (by rw [htree_heightB])
  · have heA_gt : m0 < e A := lt_of_not_ge hAeq
    by_cases hBeq : e B ≤ m0
    · have heBm0 : e B = m0 := le_antisymm hBeq hm0_le_eB
      have hRA_low_gt : m0 < e A - (b' - a) := by
        have hb'a : b' - a = (b - a) - (b - b') := by ring
        linarith [hAB, hAB_unfold, heBm0, hb'a, hb]
      have hMA_lt : max m0 (e A - (a' - a)) < e A :=
        max_lt heA_gt (by linarith [ha])
      obtain ⟨q1, hq1Q, hq1gt⟩ :=
        exists_mem_dense_gt_uIcc (x := A) (M := max m0 (e A - (a' - a))) hQ hMA_lt
      obtain ⟨q2, hq2Q, hq2lt⟩ :=
        exists_mem_dense_lt (x := B) (M := e A - (b' - a)) hQ (by linarith)
      have hmAq1_gt : e A - (a' - a) < intervalMin e A q1 := by
        obtain ⟨r, hr, hmin⟩ := exists_intervalMin e A q1
        rw [hmin]
        exact lt_of_le_of_lt (le_max_right _ _) (hq1gt r hr)
      have heq1_gt : e A - (a' - a) < e q1 :=
        lt_of_le_of_lt (le_max_right _ _) (hq1gt q1 Set.right_mem_uIcc)
      have hm12_le : intervalMin e q1 q2 ≤ e q2 := intervalMin_le_right e q1 q2
      let u : ℝ := e q1 - e A - a
      have hbound0 : 0 ≤ a' + u := by
        have hrew : a' + u = e q1 - (e A - (a' - a)) := by dsimp [u]; ring
        rw [hrew]
        linarith
      have hbound1 : b' + u ≤ codingDist e q1 q2 := by
        have hdiff : codingDist e q1 q2 - (b' + u) =
            e A + a - b' + e q2 - 2 * intervalMin e q1 q2 := by
          dsimp [u]
          rw [codingDist]
          ring
        linarith
      refine ⟨q1, hq1Q, q2, hq2Q, u, hbound0, hbound1, ?_⟩
      intro x hx
      have hxab : x ∈ Icc a b := hsub hx
      rcases IsTreeArc.exists_anc_of_mem hf hxab with
        ⟨hanc, hey, hlev⟩ | ⟨hanc, hey, hlev⟩
      · have hlevel0 : 0 ≤ e (f x) := le_trans hm0_nonneg hlev
        have hr_le_RA : e (f x) ≤ e A - (a' - a) := by linarith [hey, hx.1]
        have hr_ge_low : e A - (b' - a) ≤ e (f x) := by linarith [hey, hx.2]
        have hm12_le_r : intervalMin e q1 q2 ≤ e (f x) :=
          le_trans hm12_le (le_trans (le_of_lt hq2lt) hr_ge_low)
        have hzL : x + u ≤ e q1 - intervalMin e q1 q2 := by
          have hrew : x + u - (e q1 - intervalMin e q1 q2) =
              intervalMin e q1 q2 - e (f x) := by
            dsimp [u]
            rw [hey]
            ring
          linarith
        rw [treeArc, ite_eq_left hzL]
        have harg : e q1 - (x + u) = e (f x) := by
          dsimp [u]
          linarith [hey]
        have hlt : e (f x) < intervalMin e q1 A := by
          rw [intervalMin_comm]
          exact lt_of_le_of_lt hr_le_RA hmAq1_gt
        have htree_eq : ancestorTime e q1 (e (f x)) = ancestorTime e A (e (f x)) :=
          ancestorTime_eq_of_lt hlt
        rw [harg, htree_eq]
        have hlevelA : e (f x) ≤ e A := by
          have h : e A - (a' - a) ≤ e A := by linarith [ha]
          linarith [hr_le_RA, h]
        have htree_ancA : IsAnc e (ancestorTime e A (e (f x))) A :=
          (isAncestorTime_ancestorTime h0 A hlevel0).isAnc
        have htree_heightA : e (ancestorTime e A (e (f x))) = e (f x) :=
          apply_ancestorTime h0 hlevel0 hlevelA
        exact hanc.codingDist_eq_zero_of_eq_height htree_ancA (by rw [htree_heightA])
      · exfalso
        have hxb : x < b := lt_of_le_of_lt hx.2 hb
        linarith [hlev, hey, heBm0, hxb]
    · have heB_gt : m0 < e B := lt_of_not_ge hBeq
      have hMA_lt : max m0 (e A - (a' - a)) < e A :=
        max_lt heA_gt (by linarith [ha])
      have hMB_lt : max m0 (e B - (b - b')) < e B :=
        max_lt heB_gt (by linarith [hb])
      obtain ⟨q1, hq1Q, hq1gt⟩ :=
        exists_mem_dense_gt_uIcc (x := A) (M := max m0 (e A - (a' - a))) hQ hMA_lt
      obtain ⟨q2, hq2Q, hq2gt⟩ :=
        exists_mem_dense_gt_uIcc (x := B) (M := max m0 (e B - (b - b'))) hQ hMB_lt
      have hmAq1_gt : e A - (a' - a) < intervalMin e A q1 := by
        obtain ⟨r, hr, hmin⟩ := exists_intervalMin e A q1
        rw [hmin]
        exact lt_of_le_of_lt (le_max_right _ _) (hq1gt r hr)
      have hmBq2_gt : e B - (b - b') < intervalMin e B q2 := by
        obtain ⟨r, hr, hmin⟩ := exists_intervalMin e B q2
        rw [hmin]
        exact lt_of_le_of_lt (le_max_right _ _) (hq2gt r hr)
      have heq1_gt : e A - (a' - a) < e q1 :=
        lt_of_le_of_lt (le_max_right _ _) (hq1gt q1 Set.right_mem_uIcc)
      have heq2_gt : e B - (b - b') < e q2 :=
        lt_of_le_of_lt (le_max_right _ _) (hq2gt q2 Set.right_mem_uIcc)
      have hmBq1 : intervalMin e B q1 = m0 := by
        have hBA : intervalMin e B A = m0 := by rw [intervalMin_comm]
        exact intervalMin_eq_of_gt_on_uIcc hBA
          (fun v hv => lt_of_le_of_lt (le_max_left _ _) (hq1gt v hv))
      have hmq1B : intervalMin e q1 B = m0 := by rw [intervalMin_comm]; exact hmBq1
      have hmq1q2 : intervalMin e q1 q2 = m0 :=
        intervalMin_eq_of_gt_on_uIcc hmq1B
          (fun v hv => lt_of_le_of_lt (le_max_left _ _) (hq2gt v hv))
      let u : ℝ := e q1 - e A - a
      have hbound0 : 0 ≤ a' + u := by
        have hrew : a' + u = e q1 - (e A - (a' - a)) := by dsimp [u]; ring
        rw [hrew]
        linarith
      have hbound1 : b' + u ≤ codingDist e q1 q2 := by
        have hdiff : codingDist e q1 q2 - (b' + u) =
            e q2 - (e B - (b - b')) := by
          dsimp [u]
          rw [codingDist, hmq1q2]
          linarith [hAB, hAB_unfold]
        linarith
      refine ⟨q1, hq1Q, q2, hq2Q, u, hbound0, hbound1, ?_⟩
      intro x hx
      have hxab : x ∈ Icc a b := hsub hx
      rcases IsTreeArc.exists_anc_of_mem hf hxab with
        ⟨hanc, hey, hlev⟩ | ⟨hanc, hey, hlev⟩
      · have hlevel0 : 0 ≤ e (f x) := le_trans hm0_nonneg hlev
        have hr_le_RA : e (f x) ≤ e A - (a' - a) := by linarith [hey, hx.1]
        have hzL : x + u ≤ e q1 - intervalMin e q1 q2 := by
          have hrew : x + u - (e q1 - intervalMin e q1 q2) =
              intervalMin e q1 q2 - e (f x) := by
            dsimp [u]
            rw [hey]
            ring
          linarith
        rw [treeArc, ite_eq_left hzL]
        have harg : e q1 - (x + u) = e (f x) := by
          dsimp [u]
          linarith [hey]
        have hlt : e (f x) < intervalMin e q1 A := by
          rw [intervalMin_comm]
          exact lt_of_le_of_lt hr_le_RA hmAq1_gt
        have htree_eq : ancestorTime e q1 (e (f x)) = ancestorTime e A (e (f x)) :=
          ancestorTime_eq_of_lt hlt
        rw [harg, htree_eq]
        have hlevelA : e (f x) ≤ e A := by
          have h : e A - (a' - a) ≤ e A := by linarith [ha]
          linarith [hr_le_RA, h]
        have htree_ancA : IsAnc e (ancestorTime e A (e (f x))) A :=
          (isAncestorTime_ancestorTime h0 A hlevel0).isAnc
        have htree_heightA : e (ancestorTime e A (e (f x))) = e (f x) :=
          apply_ancestorTime h0 hlevel0 hlevelA
        exact hanc.codingDist_eq_zero_of_eq_height htree_ancA (by rw [htree_heightA])
      · have hlevel0 : 0 ≤ e (f x) := le_trans hm0_nonneg hlev
        have hR_bound : e (f x) ≤ e B - (b - b') := by linarith [hey, hx.2]
        have hrel : x + u - (e q1 - m0) = e (f x) - m0 := by
          dsimp [u]
          rw [hey]
          linarith [hAB, hAB_unfold]
        by_cases hzL : x + u ≤ e q1 - intervalMin e q1 q2
        · have hzeq : x + u = e q1 - m0 := by linarith
          have hey_m0 : e (f x) = m0 := by linarith
          rw [treeArc, ite_eq_left hzL]
          have harg : e q1 - (x + u) = m0 := by linarith
          have hm0_le_q1 : m0 ≤ e q1 := by
            rw [← hmq1q2]
            exact intervalMin_le_left e q1 q2
          have htree_anc : IsAnc e (ancestorTime e q1 m0) q1 :=
            (isAncestorTime_ancestorTime h0 q1 hm0_nonneg).isAnc
          have htree_height : e (ancestorTime e q1 m0) = m0 :=
            apply_ancestorTime h0 hm0_nonneg hm0_le_q1
          rw [harg]
          have hdist := codingDist_eq_zero_of_anc_of_levels_eq_min hanc htree_anc
            (s := B) (t := q1) (by rw [hey_m0, hmBq1])
            (by rw [htree_height, hmBq1])
          exact hdist
        · rw [treeArc, ite_eq_right hzL]
          have harg : e q2 - (codingDist e q1 q2 - (x + u)) = e (f x) := by
            rw [hey]
            dsimp [u]
            rw [codingDist, hmq1q2]
            linarith [hAB, hAB_unfold]
          have hlt : e (f x) < intervalMin e q2 B := by
            rw [intervalMin_comm]
            exact lt_of_le_of_lt hR_bound hmBq2_gt
          have htree_eq : ancestorTime e q2 (e (f x)) = ancestorTime e B (e (f x)) :=
            ancestorTime_eq_of_lt hlt
          rw [harg, htree_eq]
          have hlevelB : e (f x) ≤ e B := by
            have hRB_le_eB : e B - (b - b') ≤ e B := by linarith [hb]
            linarith [hR_bound, hRB_le_eB]
          have htree_ancB : IsAnc e (ancestorTime e B (e (f x))) B :=
            (isAncestorTime_ancestorTime h0 B hlevel0).isAnc
          have htree_heightB : e (ancestorTime e B (e (f x))) = e (f x) :=
            apply_ancestorTime h0 hlevel0 hlevelB
          exact hanc.codingDist_eq_zero_of_eq_height htree_ancB (by rw [htree_heightB])

end BrownianMap

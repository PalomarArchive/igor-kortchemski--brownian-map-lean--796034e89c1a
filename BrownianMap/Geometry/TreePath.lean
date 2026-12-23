/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Geometry.TreeArc

/-!
# Paths in the tree coded by a continuous function

For a continuous coding function on the unit interval, we study the paths between times in the
coded tree: the four-point condition, convexity of paths, branch points, and visits of a point
on both sides.
-/

@[expose] public section

open Set BGW.ContinuumTrees.Coding
open scoped unitInterval

namespace BrownianMap

variable {e : C(I, ℝ)}

private lemma intervalMin_le_left_of_le {r s t : I} (hrs : r ≤ s) (hst : s ≤ t) :
    intervalMin e r t ≤ intervalMin e r s := by
  obtain ⟨v, hv, hveq⟩ := exists_intervalMin e r s
  rw [hveq]
  apply intervalMin_le e r t
  rw [Set.uIcc_of_le hrs] at hv
  rw [Set.uIcc_of_le (hrs.trans hst)]
  exact ⟨hv.1, hv.2.trans hst⟩

private lemma intervalMin_le_right_of_le {r s t : I} (hrs : r ≤ s) (hst : s ≤ t) :
    intervalMin e r t ≤ intervalMin e s t := by
  obtain ⟨v, hv, hveq⟩ := exists_intervalMin e s t
  rw [hveq]
  apply intervalMin_le e r t
  rw [Set.uIcc_of_le hst] at hv
  rw [Set.uIcc_of_le (hrs.trans hst)]
  exact ⟨hrs.trans hv.1, hv.2⟩

private lemma intervalMin_nonneg (he : ∀ t, 0 ≤ e t) (s t : I) :
    0 ≤ intervalMin e s t := by
  obtain ⟨r, _, hr⟩ := exists_intervalMin e s t
  rw [hr]
  exact he r

private lemma le_on_Icc_trans {a b c : I} {x : ℝ}
    (h1 : ∀ u ∈ Set.Icc a b, x ≤ e u) (h2 : ∀ u ∈ Set.Icc b c, x ≤ e u) :
    ∀ u ∈ Set.Icc a c, x ≤ e u := by
  intro u hu
  rcases le_total u b with hub | hbu
  · exact h1 u ⟨hu.1, hub⟩
  · exact h2 u ⟨hbu, hu.2⟩

private lemma codingDist_eq_zero_of_le_of_le {a b : I} (hab : a ≤ b) (heq : e a = e b)
    (hge : ∀ u ∈ Set.Icc a b, e a ≤ e u) : codingDist e a b = 0 := by
  have hmin : intervalMin e a b = e a := by
    apply le_antisymm (intervalMin_le_left e a b)
    apply le_intervalMin e a b
    intro u hu
    rw [Set.uIcc_of_le hab] at hu
    exact hge u hu
  dsimp [codingDist]
  rw [hmin, heq]
  ring

private lemma min_add_min_le_right {α β γ : ℝ} :
    min α β + min β γ ≤ α + γ := by
  rcases le_total α β with hαβ | hβα <;> rcases le_total β γ with hβγ | hγβ
  · rw [min_eq_left hαβ, min_eq_left hβγ]
    linarith
  · rw [min_eq_left hαβ, min_eq_right hγβ]
  · rw [min_eq_right hβα, min_eq_left hβγ]
    linarith
  · rw [min_eq_right hβα, min_eq_right hγβ]
    linarith

private lemma min_add_min_le_min_add {α β γ : ℝ} :
    min α β + min β γ ≤ min α (min β γ) + β := by
  rw [← min_assoc]
  set u := min α β
  rcases le_total u γ with huγ | hγu
  · rw [min_eq_left huγ]
    have h1 : min β γ ≤ β := min_le_left β γ
    linarith
  · rw [min_eq_right hγu]
    have hγβ : γ ≤ β := hγu.trans (min_le_right α β)
    have hmin : min β γ = γ := min_eq_right hγβ
    have hub : u ≤ β := min_le_right α β
    rw [hmin]
    linarith

private lemma min_pairing_le_of_le {A B C D X Y : ℝ} (hAC : min A C ≤ Y)
    (hBD : min B D ≤ Y) (hBC : min B C ≤ X) (hAB : A ≤ C) :
    min (A + B) (C + D) ≤ X + Y := by
  have hAY : A ≤ Y := by rwa [min_eq_left hAB] at hAC
  rcases lt_or_ge X B with hXB | hBX
  · have hCX : C ≤ X := by
      rcases min_le_iff.mp hBC with h | h
      · exact absurd h (not_le.mpr hXB)
      · exact h
    rcases le_total B D with hBD' | hDB'
    · have hBY : B ≤ Y := by rwa [min_eq_left hBD'] at hBD
      exact le_trans (min_le_left _ _) (by linarith)
    · have hDY : D ≤ Y := by rwa [min_eq_right hDB'] at hBD
      exact le_trans (min_le_right _ _) (by linarith)
  · exact le_trans (min_le_left _ _) (by linarith)

/-- **Four points condition** for the distance of a coded tree. -/
theorem codingDist_add_le_max (e : C(I, ℝ)) (p q r s : I) :
    codingDist e p q + codingDist e r s ≤
      max (codingDist e p r + codingDist e q s) (codingDist e p s + codingDist e q r) := by
  set X := intervalMin e p q
  set Y := intervalMin e r s
  set A := intervalMin e p r
  set B := intervalMin e q s
  set C := intervalMin e p s
  set D := intervalMin e q r
  have hAC : min A C ≤ Y := by
    have h := min_intervalMin_le e r p s
    rwa [intervalMin_comm e r p] at h
  have hBD : min B D ≤ Y := by
    have h := min_intervalMin_le e s q r
    rw [intervalMin_comm e s q, intervalMin_comm e s r] at h
    exact h
  have hBC : min B C ≤ X := by
    have h := min_intervalMin_le e q s p
    rw [intervalMin_comm e s p, intervalMin_comm e q p] at h
    exact h
  have hAD : min A D ≤ X := by
    have h := min_intervalMin_le e p r q
    rw [intervalMin_comm e r q] at h
    exact h
  have htarget : min (A + B) (C + D) ≤ X + Y := by
    rcases le_total A C with hle | hle
    · exact min_pairing_le_of_le hAC hBD hBC hle
    · have h := min_pairing_le_of_le (A := C) (B := D) (C := A) (D := B) (X := X) (Y := Y)
        (by rwa [min_comm] at hAC) (by rwa [min_comm] at hBD)
        (by rwa [min_comm] at hAD) hle
      rwa [min_comm (C + D) (A + B)] at h
  rcases min_le_iff.mp htarget with h | h
  · apply le_max_of_le_left
    dsimp only [codingDist] at h ⊢
    dsimp only [X, Y, A, B, C, D] at h ⊢
    linarith
  · apply le_max_of_le_right
    dsimp only [codingDist] at h ⊢
    dsimp only [X, Y, A, B, C, D] at h ⊢
    linarith

/-- **Crossing pairs of times are the farthest.** For four times in increasing order, the sum
of the distances of the crossing pairs is the greatest of the three sums. -/
theorem codingDist_add_le_of_crossing (e : C(I, ℝ)) {p q r s : I}
    (hpq : p ≤ q) (hqr : q ≤ r) (hrs : r ≤ s) :
    codingDist e p q + codingDist e r s ≤ codingDist e p r + codingDist e q s ∧
      codingDist e p s + codingDist e q r ≤ codingDist e p r + codingDist e q s := by
  set α := intervalMin e p q
  set β := intervalMin e q r
  set γ := intervalMin e r s
  have hmpr : intervalMin e p r = min α β := intervalMin_eq_min (g := e) hpq hqr
  have hmqs : intervalMin e q s = min β γ := intervalMin_eq_min (g := e) hqr hrs
  have hmps : intervalMin e p s = min α (min β γ) := by
    have h := intervalMin_eq_min (g := e) hpq (hqr.trans hrs)
    rw [hmqs] at h
    simpa [α] using h
  have h1 := min_add_min_le_right (α := α) (β := β) (γ := γ)
  have h2 := min_add_min_le_min_add (α := α) (β := β) (γ := γ)
  constructor
  · dsimp [codingDist]
    rw [hmpr, hmqs]
    dsimp only [α, β, γ] at h1 ⊢
    linarith
  · dsimp [codingDist]
    rw [hmpr, hmqs, hmps]
    dsimp only [α, β, γ] at h2 ⊢
    linarith

/-- A point `y` of the path from `p` to `q` is on the path from any point `r` to `p` or on
that from `r` to `q`. -/
theorem codingDist_add_eq_or {p q y : I}
    (hy : codingDist e p y + codingDist e y q = codingDist e p q) (r : I) :
    codingDist e r y + codingDist e y p = codingDist e r p ∨
      codingDist e r y + codingDist e y q = codingDist e r q := by
  have h4 := codingDist_add_le_max e r y p q
  rw [← hy, codingDist_comm e p y] at h4
  have h4' : codingDist e r y + codingDist e y p + codingDist e y q ≤
      max (codingDist e r p + codingDist e y q) (codingDist e r q + codingDist e y p) := by
    linarith
  rcases le_max_iff.mp h4' with h | h
  · left
    have htri := codingDist_triangle e r y p
    linarith
  · right
    have htri := codingDist_triangle e r y q
    linarith

/-- A point `y` of the path from `p` to `q` cuts it in two: every point `w` of this path is
on the path from `p` to `y` or on that from `y` to `q`. -/
theorem codingDist_add_eq_or_of_mem {p q y w : I}
    (hy : codingDist e p y + codingDist e y q = codingDist e p q)
    (hw : codingDist e p w + codingDist e w q = codingDist e p q) :
    codingDist e p w + codingDist e w y = codingDist e p y ∨
      codingDist e y w + codingDist e w q = codingDist e y q := by
  rcases codingDist_add_eq_or hy w with h | h
  · right
    rw [codingDist_comm e y p, codingDist_comm e w p] at h
    have hwy : codingDist e w y = codingDist e p w - codingDist e p y := by linarith
    have hwq : codingDist e w q = codingDist e p q - codingDist e p w := by linarith
    rw [codingDist_comm e y w]
    linarith
  · left
    have hwy : codingDist e w y = codingDist e w q - codingDist e y q := by linarith
    have hpw : codingDist e p w = codingDist e p q - codingDist e w q := by linarith
    linarith

private lemma codingDist_eq_sub_of_mem_of_mem {p q y y' : I}
    (hy : codingDist e p y + codingDist e y q = codingDist e p q)
    (hy' : codingDist e p y' + codingDist e y' q = codingDist e p q)
    (hle : codingDist e p y ≤ codingDist e p y') :
    codingDist e y y' = codingDist e p y' - codingDist e p y ∧
      codingDist e y y' + codingDist e y' q = codingDist e y q := by
  rcases codingDist_add_eq_or_of_mem hy hy' with h | h
  · have hcomm : codingDist e y y' = codingDist e y' y := codingDist_comm e y y'
    have hnn := codingDist_nonneg e y' y
    have hy_eq : codingDist e p y = codingDist e p y' := by linarith
    have hzero : codingDist e y' y = 0 := by linarith
    have hq : codingDist e y' q = codingDist e y q := by linarith
    constructor
    · rw [hcomm, hzero, hy_eq]; ring
    · rw [hcomm, hzero, hq]
      simp
  · exact ⟨by linarith, h⟩

private lemma codingDist_add_eq_of_mem_of_mem_aux {p q y y' w : I}
    (hy : codingDist e p y + codingDist e y q = codingDist e p q)
    (hy' : codingDist e p y' + codingDist e y' q = codingDist e p q)
    (hw : codingDist e y w + codingDist e w y' = codingDist e y y')
    (hle : codingDist e p y ≤ codingDist e p y') :
    codingDist e p w + codingDist e w q = codingDist e p q ∧
      codingDist e p w ∈ uIcc (codingDist e p y) (codingDist e p y') := by
  obtain ⟨hydiff, hyq'⟩ := codingDist_eq_sub_of_mem_of_mem hy hy' hle
  have htri1 := codingDist_triangle e p w q
  have htri2 := codingDist_triangle e p y w
  have htri3 : codingDist e w q ≤ codingDist e w y' + codingDist e y' q :=
    codingDist_triangle e w y' q
  have hchain : codingDist e p w + codingDist e w q ≤
      codingDist e p y + codingDist e y w + (codingDist e w y' + codingDist e y' q) := by
    linarith
  have hchain_eq :
      codingDist e p y + codingDist e y w + (codingDist e w y' + codingDist e y' q) =
        codingDist e p q := by
    have h1 : codingDist e y w + codingDist e w y' = codingDist e y y' := hw
    have h2 : codingDist e p y + codingDist e y y' = codingDist e p y' := by linarith
    linarith
  have heq : codingDist e p w + codingDist e w q = codingDist e p q := by linarith
  constructor
  · exact heq
  · have hpw : codingDist e p w = codingDist e p y + codingDist e y w := by linarith
    have hnn_w : 0 ≤ codingDist e w y' := codingDist_nonneg e w y'
    have hnn_y : 0 ≤ codingDist e y w := codingDist_nonneg e y w
    have hle_yw : codingDist e y w ≤ codingDist e y y' := by linarith
    have hle_pw : codingDist e p w ≤ codingDist e p y' := by linarith
    rw [Set.mem_uIcc]
    exact Or.inl ⟨by linarith, hle_pw⟩

/-- The paths of a tree are convex: a point `w` of the path between two points `y` and `y'`
of the path from `p` to `q` is on this path, and its distance to `p` is between those of `y`
and `y'`. -/
theorem codingDist_add_eq_of_mem_of_mem {p q y y' w : I}
    (hy : codingDist e p y + codingDist e y q = codingDist e p q)
    (hy' : codingDist e p y' + codingDist e y' q = codingDist e p q)
    (hw : codingDist e y w + codingDist e w y' = codingDist e y y') :
    codingDist e p w + codingDist e w q = codingDist e p q ∧
      codingDist e p w ∈ uIcc (codingDist e p y) (codingDist e p y') := by
  rcases le_total (codingDist e p y) (codingDist e p y') with hle | hle
  · exact codingDist_add_eq_of_mem_of_mem_aux hy hy' hw hle
  · have hw' : codingDist e y' w + codingDist e w y = codingDist e y' y := by
      rw [codingDist_comm e y' w, codingDist_comm e w y, codingDist_comm e y' y, add_comm]
      exact hw
    have hres := codingDist_add_eq_of_mem_of_mem_aux (y := y') (y' := y) hy' hy hw' hle
    refine ⟨hres.1, ?_⟩
    simpa [Set.uIcc_comm] using hres.2

/-- **Paths between two arcs.** Let `v` be a time between `p` and `q`, and `v'` a time that
is not strictly between them, and let `y` and `y'` be the points where the paths from `v` and
`v'` reach the path from `p` to `q`. Then the path from `v` to `v'` passes through `y` and
`y'`. -/
theorem codingDist_eq_add_add_of_separated {p q v v' y y' : I}
    (hpv : p ≤ v) (hvq : v ≤ q) (hv' : v' ≤ p ∨ q ≤ v')
    (hy : codingDist e p y + codingDist e y q = codingDist e p q)
    (hyp : codingDist e v y + codingDist e y p = codingDist e v p)
    (hyq : codingDist e v y + codingDist e y q = codingDist e v q)
    (hy' : codingDist e p y' + codingDist e y' q = codingDist e p q)
    (hyp' : codingDist e v' y' + codingDist e y' p = codingDist e v' p)
    (hyq' : codingDist e v' y' + codingDist e y' q = codingDist e v' q) :
    codingDist e v v' = codingDist e v y + codingDist e y y' + codingDist e y' v' := by
  have hfirst : codingDist e v p + codingDist e v' q ≤
      codingDist e p q + codingDist e v v' := by
    rcases hv' with hvp | hqv'
    · have hc := codingDist_add_le_of_crossing e hvp hpv hvq
      have h := hc.2
      rw [codingDist_comm e p v, codingDist_comm e v' v] at h
      rw [add_comm (codingDist e v' q), add_comm (codingDist e v v')] at h
      exact h
    · have h := (codingDist_add_le_of_crossing e hpv hvq hqv').1
      rw [codingDist_comm e p v, codingDist_comm e q v'] at h
      exact h
  have hsecond : codingDist e v q + codingDist e v' p ≤
      codingDist e p q + codingDist e v v' := by
    rcases hv' with hvp | hqv'
    · have hc := codingDist_add_le_of_crossing e hvp hpv hvq
      have h := hc.1
      rw [codingDist_comm e v' v, add_comm (codingDist e v' p),
        add_comm (codingDist e v v')] at h
      exact h
    · have h := (codingDist_add_le_of_crossing e hpv hvq hqv').2
      rw [codingDist_comm e p v', add_comm (codingDist e v' p)] at h
      exact h
  have hupper : codingDist e v v' ≤
      codingDist e v y + codingDist e y y' + codingDist e y' v' := by
    have h1 := codingDist_triangle e v y v'
    have h2 := codingDist_triangle e y y' v'
    linarith
  rcases le_total (codingDist e p y) (codingDist e p y') with hle | hle
  · obtain ⟨hydiff, _⟩ := codingDist_eq_sub_of_mem_of_mem hy hy' hle
    have hlower : codingDist e v y + codingDist e y y' + codingDist e y' v' ≤
        codingDist e v v' := by
      have hpy : codingDist e y p = codingDist e p y := codingDist_comm e y p
      have hpy' : codingDist e y' p = codingDist e p y' := codingDist_comm e y' p
      have hvy' : codingDist e y' v' = codingDist e v' y' := codingDist_comm e y' v'
      linarith [hsecond, hyp, hyq, hyp', hyq', hy, hy']
    linarith
  · have hcomm : codingDist e y' y = codingDist e p y - codingDist e p y' :=
      (codingDist_eq_sub_of_mem_of_mem hy' hy hle).1
    have hydiff : codingDist e y y' = codingDist e p y - codingDist e p y' := by
      rw [codingDist_comm e y y']
      exact hcomm
    have hlower : codingDist e v y + codingDist e y y' + codingDist e y' v' ≤
        codingDist e v v' := by
      have hpy : codingDist e y p = codingDist e p y := codingDist_comm e y p
      have hpy' : codingDist e y' p = codingDist e p y' := codingDist_comm e y' p
      have hvy' : codingDist e y' v' = codingDist e v' y' := codingDist_comm e y' v'
      linarith [hfirst, hyp, hyq, hyp', hyq', hy, hy']
    linarith

private lemma exists_between_lt_of_cont {a b : I} (hab : a < b) {c : ℝ}
    (hc : e a < c) : ∃ u : I, a < u ∧ u < b ∧ e u < c := by
  have hcont := e.continuous.continuousAt (x := a)
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ, hδpos, hδ⟩ := hcont (c - e a) (sub_pos.mpr hc)
  have hb_gt : (a : ℝ) < (b : ℝ) := hab
  set η := min (δ / 2) (((b : ℝ) - (a : ℝ)) / 2)
  have hη : 0 < η := lt_min (half_pos hδpos) (half_pos (sub_pos.mpr hb_gt))
  have hη_delta : η ≤ δ / 2 := min_le_left _ _
  have hη_b : η ≤ ((b : ℝ) - (a : ℝ)) / 2 := min_le_right _ _
  have ha_ge : 0 ≤ (a : ℝ) + η := by linarith [a.2.1]
  have ha_le : (a : ℝ) + η ≤ 1 := by linarith [b.2.2]
  let u : I := ⟨(a : ℝ) + η, ha_ge, ha_le⟩
  refine ⟨u, ?_, ?_, ?_⟩
  · change (a : ℝ) < (a : ℝ) + η
    linarith
  · change (a : ℝ) + η < (b : ℝ)
    linarith
  · have hdist : dist u a < δ := by
      change dist ((a : ℝ) + η) (a : ℝ) < δ
      rw [Real.dist_eq, abs_of_pos (by change (0 : ℝ) < (a : ℝ) + η - (a : ℝ); linarith)]
      linarith
    have := hδ hdist
    rw [Real.dist_eq] at this
    have := (abs_lt.mp this).2
    linarith

private lemma exists_between_lt_of_cont_left {a b : I} (hab : a < b) {c : ℝ}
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

private lemma exists_last_le_eq {a b : I} {c : ℝ}
    (hne : ({u : I | a ≤ u ∧ u ≤ b ∧ e u ≤ c}).Nonempty) (hb : c ≤ e b) :
    ∃ w', a ≤ w' ∧ w' ≤ b ∧ e w' = c ∧ ∀ u ∈ Set.Ioc w' b, e w' < e u := by
  set S : Set I := {u : I | a ≤ u ∧ u ≤ b ∧ e u ≤ c} with hS
  have hbdd : BddAbove S := ⟨b, by rintro u ⟨_, hu, _⟩; exact hu⟩
  have hclosed : IsClosed S := by
    have h1 : IsClosed {u : I | a ≤ u} := isClosed_le continuous_const continuous_id
    have h2 : IsClosed {u : I | u ≤ b} := isClosed_le continuous_id continuous_const
    have h3 : IsClosed {u : I | e u ≤ c} := isClosed_le e.continuous continuous_const
    exact h1.inter (h2.inter h3)
  set w' : I := sSup S
  have hmem : w' ∈ S := hclosed.csSup_mem hne hbdd
  have hgt : ∀ u ∈ Set.Ioc w' b, c < e u := by
    intro u hu
    by_contra hnot
    have hle : e u ≤ c := le_of_not_gt hnot
    have huS : u ∈ S := ⟨le_trans hmem.1 hu.1.le, hu.2, hle⟩
    have hleu : u ≤ w' := le_csSup hbdd huS
    exact not_lt_of_ge hleu hu.1
  have heq : e w' = c := by
    apply le_antisymm hmem.2.2
    by_contra hnot
    have hlt : e w' < c := lt_of_not_ge hnot
    have hw'b : w' < b := by
      apply lt_of_le_of_ne hmem.2.1
      intro h
      rw [h] at hlt
      linarith
    obtain ⟨u, hw'u, hub, hult⟩ := exists_between_lt_of_cont hw'b hlt
    have hgtu := hgt u ⟨hw'u, hub.le⟩
    linarith
  exact ⟨w', hmem.1, hmem.2.1, heq, fun u hu => by rw [heq]; exact hgt u hu⟩

private lemma exists_first_le_eq {a b : I} {c : ℝ}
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

/-- A time `w` between `r` and `s` where the contour is the least on one side is a time of a
point of the path from `r` to `s`. -/
theorem codingDist_add_eq_of_intervalMin {r w s : I} (hrw : r ≤ w) (hws : w ≤ s)
    (hw : e w = intervalMin e r w ∨ e w = intervalMin e w s) :
    codingDist e r w + codingDist e w s = codingDist e r s := by
  have hmin := intervalMin_eq_min (g := e) hrw hws
  rcases hw with h | h
  · have hm : intervalMin e r s = intervalMin e w s := by
      rw [hmin, ← h]
      exact min_eq_right (intervalMin_le_left e w s)
    dsimp [codingDist]
    rw [← h, hm]
    ring
  · have hm : intervalMin e r s = intervalMin e r w := by
      rw [hmin, ← h]
      exact min_eq_left (intervalMin_le_right e r w)
    dsimp [codingDist]
    rw [← h, hm]
    ring

/-- Every point of the path from `r` to `s` is visited at a time between them where the
contour is the least on one side. -/
theorem exists_eq_intervalMin_of_codingDist_add_eq {r w s : I} (hrs : r ≤ s)
    (hw : codingDist e r w + codingDist e w s = codingDist e r s) :
    ∃ w', codingDist e w w' = 0 ∧ r ≤ w' ∧ w' ≤ s ∧
      (e w' = intervalMin e r w' ∨ e w' = intervalMin e w' s) := by
  set α := intervalMin e r w
  set β := intervalMin e w s
  set γ := intervalMin e r s
  have heq : e w + γ = α + β := by
    dsimp [codingDist] at hw
    dsimp only [α, β, γ]
    linarith
  have hmin1 : min α β ≤ γ := min_intervalMin_le e r w s
  have hmin2 : min γ α ≤ β := by
    have h := min_intervalMin_le e s r w
    rw [intervalMin_comm e s r, intervalMin_comm e s w] at h
    exact h
  have hmin3 : min γ β ≤ α := by
    have h := min_intervalMin_le e r s w
    rw [intervalMin_comm e s w] at h
    exact h
  have hαe : α ≤ e w := intervalMin_le_right e r w
  have hβe : β ≤ e w := intervalMin_le_left e w s
  dsimp only [α, β, γ] at *
  obtain ⟨z, hz_mem, hz_eq⟩ := exists_intervalMin e r s
  have hzI : z ∈ Set.Icc r s := by
    rw [Set.uIcc_of_le hrs] at hz_mem
    exact hz_mem
  rcases le_total α β with hαβ | hβα
  · have hαγ : α ≤ γ := by
      rwa [min_eq_left hαβ] at hmin1
    have hγα : γ ≤ α := by
      by_contra hnot
      have hlt : α < γ := lt_of_not_ge hnot
      have hβα' : β ≤ α := by
        rcases min_le_iff.mp hmin3 with h | h
        · linarith
        · exact h
      have hβαeq : β = α := le_antisymm hβα' hαβ
      linarith
    have hγeq : γ = α := le_antisymm hγα hαγ
    have hewβ : e w = β := by linarith
    dsimp only [α, β, γ] at *
    have hnew : ({u : I | r ≤ u ∧ u ≤ s ∧ e u ≤ e w}).Nonempty := by
      refine ⟨z, hzI.1, hzI.2, ?_⟩
      rw [← hz_eq, hγeq]
      exact hαe
    have hbs : e w ≤ e s := by
      rw [hewβ]
      exact intervalMin_le_right e w s
    obtain ⟨w', hrw', hw's, hew', hgt⟩ := exists_last_le_eq hnew hbs
    have hge : ∀ u ∈ Set.Icc w' s, e w' ≤ e u := by
      intro u hu
      rcases eq_or_lt_of_le hu.1 with h | h
      · rw [← h]
      · exact le_of_lt (hgt u ⟨h, hu.2⟩)
    have hmws' : intervalMin e w' s = e w' := by
      apply le_antisymm (intervalMin_le_left e w' s)
      apply le_intervalMin e w' s
      intro u hu
      rw [Set.uIcc_of_le hw's] at hu
      exact hge u hu
    have hmws : intervalMin e w s = e w := hewβ.symm
    have hmww' : intervalMin e w w' = e w := by
      apply le_antisymm
      · rw [← hew']
        exact intervalMin_le_right e w w'
      · have hlow := min_intervalMin_le e w s w'
        rw [hmws, intervalMin_comm e s w', hmws', hew'] at hlow
        simpa using hlow
    have hdw : codingDist e w w' = 0 := by
      dsimp [codingDist]
      rw [hmww', hew']
      ring
    exact ⟨w', hdw, hrw', hw's, Or.inr hmws'.symm⟩
  · have hβγ : β ≤ γ := by
      rwa [min_eq_right hβα] at hmin1
    have hγβ : γ ≤ β := by
      by_contra hnot
      have hlt : β < γ := lt_of_not_ge hnot
      have hαβ' : α ≤ β := by
        rcases min_le_iff.mp hmin2 with h | h
        · linarith
        · exact h
      have hαβeq : α = β := le_antisymm hαβ' hβα
      linarith
    have hγeq : γ = β := le_antisymm hγβ hβγ
    have hewα : e w = α := by linarith
    dsimp only [α, β, γ] at *
    have hnew : ({u : I | r ≤ u ∧ u ≤ s ∧ e u ≤ e w}).Nonempty := by
      refine ⟨z, hzI.1, hzI.2, ?_⟩
      rw [← hz_eq, hγeq]
      exact hβe
    have har : e w ≤ e r := by
      rw [hewα]
      exact intervalMin_le_left e r w
    obtain ⟨w', hrw', hw's, hew', hgt⟩ := exists_first_le_eq hnew har
    have hge : ∀ u ∈ Set.Icc r w', e w' ≤ e u := by
      intro u hu
      rcases eq_or_lt_of_le hu.2 with h | h
      · rw [h]
      · exact le_of_lt (hgt u ⟨hu.1, h⟩)
    have hmrw' : intervalMin e r w' = e w' := by
      apply le_antisymm (intervalMin_le_right e r w')
      apply le_intervalMin e r w'
      intro u hu
      rw [Set.uIcc_of_le hrw'] at hu
      exact hge u hu
    have hmrw : intervalMin e r w = e w := hewα.symm
    have hmww' : intervalMin e w w' = e w := by
      apply le_antisymm (intervalMin_le_left e w w')
      have hlow := min_intervalMin_le e w r w'
      rw [intervalMin_comm e w r, hmrw, hmrw'] at hlow
      rw [← hew'] at hlow ⊢
      simpa using hlow
    have hdw : codingDist e w w' = 0 := by
      dsimp [codingDist]
      rw [hmww', hew']
      ring
    exact ⟨w', hdw, hrw', hw's, Or.inl hmrw'.symm⟩

private def reverseMap : C(I, I) := ⟨unitInterval.symm, unitInterval.continuous_symm⟩

private noncomputable def reverseCoding (e : C(I, ℝ)) : C(I, ℝ) := e.comp reverseMap

private lemma reverseCoding_apply (e : C(I, ℝ)) (t : I) :
    reverseCoding e t = e (σ t) := rfl

private lemma exists_left_level {e : C(I, ℝ)} (h0 : e 0 = 0) {p : I} {x : ℝ}
    (hx0 : 0 ≤ x) (hxp : x ≤ e p) :
    ∃ a : I, a ≤ p ∧ e a = x ∧ (∀ u ∈ Set.Icc a p, x ≤ e u) ∧ (x < e p → a < p) := by
  let a := ancestorTime e p x
  have ha_eq : e a = x := apply_ancestorTime h0 hx0 hxp
  have ha_le : a ≤ p := ancestorTime_le e p x
  have ha_anc : IsAncestorTime e a p := isAncestorTime_ancestorTime h0 p hx0
  refine ⟨a, ha_le, ha_eq, ?_, ?_⟩
  · intro u hu
    have hmem : u ∈ Set.uIcc a p := by
      rw [Set.uIcc_of_le ha_le]
      exact hu
    have h := intervalMin_le e a p hmem
    rwa [← ha_anc.2, ha_eq] at h
  · intro hlt
    rcases lt_or_eq_of_le ha_le with h | h
    · exact h
    · exfalso
      rw [h] at ha_eq
      linarith

private lemma exists_right_level (e : C(I, ℝ)) (h1 : e 1 = 0) {p : I} {x : ℝ}
    (hx0 : 0 ≤ x) (hxp : x ≤ e p) :
    ∃ c : I, p ≤ c ∧ e c = x ∧ (∀ u ∈ Set.Icc p c, x ≤ e u) ∧ (x < e p → p < c) := by
  let g := reverseCoding e
  have hg0 : g 0 = 0 := by
    change reverseCoding e 0 = 0
    rw [reverseCoding_apply]
    simpa [unitInterval.symm_zero] using h1
  have hgσp : g (σ p) = e p := by
    change reverseCoding e (σ p) = e p
    rw [reverseCoding_apply, unitInterval.symm_symm]
  let u := ancestorTime g (σ p) x
  have hu_eq : g u = x := apply_ancestorTime hg0 hx0 (by rwa [hgσp])
  have hu_le : u ≤ σ p := ancestorTime_le g (σ p) x
  have hu_anc : IsAncestorTime g u (σ p) := isAncestorTime_ancestorTime hg0 (σ p) hx0
  refine ⟨σ u, ?_, ?_, ?_, ?_⟩
  · rw [← unitInterval.symm_symm p, unitInterval.symm_le_symm]
    exact hu_le
  · have hsub : g u = e (σ u) := by
      change reverseCoding e u = e (σ u)
      rw [reverseCoding_apply]
    rw [← hsub]
    exact hu_eq
  · intro w hw
    have hw' : σ w ∈ Set.uIcc u (σ p) := by
      rw [Set.uIcc_of_le hu_le]
      constructor
      · rw [← unitInterval.symm_symm u, unitInterval.symm_le_symm]
        exact hw.2
      · rw [unitInterval.symm_le_symm]
        exact hw.1
    have h := intervalMin_le g u (σ p) hw'
    rw [← hu_anc.2, hu_eq] at h
    have hsub : g (σ w) = e w := by
      change reverseCoding e (σ w) = e w
      rw [reverseCoding_apply, unitInterval.symm_symm]
    rw [← hsub]
    exact h
  · intro hlt
    have hlt' : g u < g (σ p) := by rw [hu_eq, hgσp]; exact hlt
    have hne : u ≠ σ p := by
      intro h
      rw [h] at hlt'
      exact lt_irrefl _ hlt'
    have hu_lt : u < σ p := lt_of_le_of_ne hu_le hne
    have := unitInterval.strictAnti_symm hu_lt
    rw [unitInterval.symm_symm] at this
    exact this

/-- **The branch point of three times**, and three visits of it if it is none of the three
points. -/
theorem exists_branchPoint (h0 : e 0 = 0) (h1 : e 1 = 0) (he : ∀ t, 0 ≤ e t)
    {p q r : I} (hpq : p < q) (hqr : q < r) :
    ∃ y, codingDist e p y + codingDist e y q = codingDist e p q ∧
      codingDist e q y + codingDist e y r = codingDist e q r ∧
      codingDist e p y + codingDist e y r = codingDist e p r ∧
      (codingDist e y p ≠ 0 → codingDist e y q ≠ 0 → codingDist e y r ≠ 0 →
        ∃ a b c, a < b ∧ b < c ∧ codingDist e a b = 0 ∧ codingDist e b c = 0 ∧
          codingDist e y b = 0) := by
  set α := intervalMin e p q with hα
  set β := intervalMin e q r with hβ
  have hpr : intervalMin e p r = min α β :=
    intervalMin_eq_min (g := e) hpq.le hqr.le
  have hα0 : 0 ≤ α := intervalMin_nonneg he p q
  have hβ0 : 0 ≤ β := intervalMin_nonneg he q r
  rcases le_total β α with hβα | hαβ
  · have hprβ : intervalMin e p r = β := by rw [hpr, min_eq_right hβα]
    obtain ⟨y, hy_mem, hy_eq⟩ := exists_intervalMin e p q
    have hyI : y ∈ Set.Icc p q := by
      rw [Set.uIcc_of_le hpq.le] at hy_mem
      exact hy_mem
    have hey : e y = α := hy_eq.symm
    have hge_pq : ∀ u ∈ Set.Icc p q, α ≤ e u := by
      intro u hu
      rw [← hey, ← hy_eq]
      apply intervalMin_le e p q
      rwa [Set.uIcc_of_le hpq.le]
    have hmpy : intervalMin e p y = α := by
      apply le_antisymm
      · rw [← hey]
        exact intervalMin_le_right e p y
      · apply le_intervalMin e p y
        intro u hu
        rw [Set.uIcc_of_le hyI.1] at hu
        exact hge_pq u ⟨hu.1, hu.2.trans hyI.2⟩
    have hmyq : intervalMin e y q = α := by
      apply le_antisymm
      · rw [← hey]
        exact intervalMin_le_left e y q
      · apply le_intervalMin e y q
        intro u hu
        rw [Set.uIcc_of_le hyI.2] at hu
        exact hge_pq u ⟨hyI.1.trans hu.1, hu.2⟩
    have hmyq' : intervalMin e q y = α := by
      rw [intervalMin_comm]
      exact hmyq
    have hmyr : intervalMin e y r = β := by
      rw [intervalMin_eq_min (g := e) hyI.2 hqr.le, hmyq, hβ, min_eq_right hβα]
    have hp1 : codingDist e p y + codingDist e y q = codingDist e p q := by
      dsimp [codingDist]
      rw [hmpy, hmyq, hy_eq, ← hey]
      ring
    have hp2 : codingDist e q y + codingDist e y r = codingDist e q r := by
      dsimp [codingDist]
      rw [hmyq', hmyr, ← hβ, ← hey]
      ring
    have hp3 : codingDist e p y + codingDist e y r = codingDist e p r := by
      dsimp [codingDist]
      rw [hmpy, hmyr, hprβ, ← hey]
      ring
    refine ⟨y, hp1, hp2, hp3, ?_⟩
    intro hnp hnq _hnr
    have hαp : α < e p := by
      have hle : α ≤ e p := by rw [← hmpy]; exact intervalMin_le_left e p y
      rcases lt_or_eq_of_le hle with h | h
      · exact h
      · exfalso
        apply hnp
        rw [codingDist_comm e y p]
        dsimp [codingDist]
        rw [hmpy, hey, h]
        ring
    have hαq : α < e q := by
      have hle : α ≤ e q := by rw [← hmyq]; exact intervalMin_le_right e y q
      rcases lt_or_eq_of_le hle with h | h
      · exact h
      · exfalso
        apply hnq
        dsimp [codingDist]
        rw [hmyq, hey, h]
        ring
    have hpy : p < y := lt_of_le_of_ne hyI.1 (by intro h; rw [← h] at hey; linarith)
    have hyq_lt : y < q := lt_of_le_of_ne hyI.2 (by intro h; rw [h] at hey; linarith)
    obtain ⟨a, hap, hae, hage, halt⟩ := exists_left_level h0 hα0 hαp.le
    obtain ⟨c, hqc, hce, hcge, hqlt⟩ := exists_right_level e h1 hα0 hαq.le
    have ha_p : a < p := halt hαp
    have hq_c : q < c := hqlt hαq
    have ha_y : a < y := lt_trans ha_p hpy
    have hy_c : y < c := lt_trans hyq_lt hq_c
    have hay_zero : codingDist e a y = 0 := by
      apply codingDist_eq_zero_of_le_of_le ha_y.le (hae.trans hey.symm)
      rw [hae]
      apply le_on_Icc_trans hage
      intro u hu
      exact hge_pq u ⟨hu.1, hu.2.trans hyI.2⟩
    have hyc_zero : codingDist e y c = 0 := by
      apply codingDist_eq_zero_of_le_of_le hy_c.le (hey.trans hce.symm)
      rw [hey]
      apply le_on_Icc_trans
      · intro u hu
        exact hge_pq u ⟨hyI.1.trans hu.1, hu.2⟩
      · exact hcge
    exact ⟨a, y, c, ha_y, hy_c, hay_zero, hyc_zero, codingDist_self e y⟩
  · have hprα : intervalMin e p r = α := by rw [hpr, min_eq_left hαβ]
    obtain ⟨y, hy_mem, hy_eq⟩ := exists_intervalMin e q r
    have hyI : y ∈ Set.Icc q r := by
      rw [Set.uIcc_of_le hqr.le] at hy_mem
      exact hy_mem
    have hey : e y = β := hy_eq.symm
    have hge_qr : ∀ u ∈ Set.Icc q r, β ≤ e u := by
      intro u hu
      rw [← hey, ← hy_eq]
      apply intervalMin_le e q r
      rwa [Set.uIcc_of_le hqr.le]
    have hmyr : intervalMin e y r = β := by
      apply le_antisymm
      · rw [← hey]
        exact intervalMin_le_left e y r
      · apply le_intervalMin e y r
        intro u hu
        rw [Set.uIcc_of_le hyI.2] at hu
        exact hge_qr u ⟨hyI.1.trans hu.1, hu.2⟩
    have hmyq : intervalMin e y q = β := by
      apply le_antisymm
      · rw [← hey]
        exact intervalMin_le_left e y q
      · apply le_intervalMin e y q
        intro u hu
        rw [Set.uIcc_comm, Set.uIcc_of_le hyI.1] at hu
        exact hge_qr u ⟨hu.1, hu.2.trans hyI.2⟩
    have hmqy : intervalMin e q y = β := by
      rw [intervalMin_comm]
      exact hmyq
    have hmpy : intervalMin e p y = α := by
      rw [intervalMin_eq_min (g := e) hpq.le hyI.1, hmqy, hα, min_eq_left hαβ]
    have hp1 : codingDist e p y + codingDist e y q = codingDist e p q := by
      dsimp [codingDist]
      rw [hmpy, hmyq, ← hα, hey]
      ring
    have hp2 : codingDist e q y + codingDist e y r = codingDist e q r := by
      dsimp [codingDist]
      rw [hmqy, hmyr, ← hβ, hey]
      ring
    have hp3 : codingDist e p y + codingDist e y r = codingDist e p r := by
      dsimp [codingDist]
      rw [hmpy, hmyr, hprα, hey]
      ring
    refine ⟨y, hp1, hp2, hp3, ?_⟩
    intro _hnp hnq hnr
    have hβq : β < e q := by
      have hle : β ≤ e q := by rw [← hmyq]; exact intervalMin_le_right e y q
      rcases lt_or_eq_of_le hle with h | h
      · exact h
      · exfalso
        apply hnq
        dsimp [codingDist]
        rw [hmyq, hey, h]
        ring
    have hβr : β < e r := by
      have hle : β ≤ e r := by rw [← hmyr]; exact intervalMin_le_right e y r
      rcases lt_or_eq_of_le hle with h | h
      · exact h
      · exfalso
        apply hnr
        dsimp [codingDist]
        rw [hmyr, hey, h]
        ring
    have hqy : q < y := lt_of_le_of_ne hyI.1 (by intro h; rw [← h] at hey; linarith)
    have hyr : y < r := lt_of_le_of_ne hyI.2 (by intro h; rw [h] at hey; linarith)
    obtain ⟨a, haq, hae, hage, halt⟩ := exists_left_level h0 hβ0 hβq.le
    obtain ⟨c, hrc, hce, hcge, hrlt⟩ := exists_right_level e h1 hβ0 hβr.le
    have ha_q : a < q := halt hβq
    have hr_c : r < c := hrlt hβr
    have ha_y : a < y := lt_trans ha_q hqy
    have hy_c : y < c := lt_trans hyr hr_c
    have hay_zero : codingDist e a y = 0 := by
      apply codingDist_eq_zero_of_le_of_le ha_y.le (hae.trans hey.symm)
      rw [hae]
      apply le_on_Icc_trans hage
      intro u hu
      exact hge_qr u ⟨hu.1, hu.2.trans hyI.2⟩
    have hyc_zero : codingDist e y c = 0 := by
      apply codingDist_eq_zero_of_le_of_le hy_c.le (hey.trans hce.symm)
      rw [hey]
      apply le_on_Icc_trans
      · intro u hu
        exact hge_qr u ⟨hyI.1.trans hu.1, hu.2⟩
      · exact hcge
    exact ⟨a, y, c, ha_y, hy_c, hay_zero, hyc_zero, codingDist_self e y⟩

/-- **A point of a path is visited on both sides.** If `s` is a time of a point of the path
from `p` to `q`, other than its ends, then this point is visited strictly between `p` and `q`,
and outside. -/
theorem exists_visit_of_codingDist_add_eq (h0 : e 0 = 0) (h1 : e 1 = 0)
    (he : ∀ t, 0 ≤ e t) {p q s : I} (hpq : p < q)
    (hs : codingDist e p s + codingDist e s q = codingDist e p q)
    (hsp : codingDist e s p ≠ 0) (hsq : codingDist e s q ≠ 0) :
    (∃ v ∈ Set.Ioo p q, codingDist e s v = 0) ∧
      ∃ v, v ∉ Set.Icc p q ∧ codingDist e s v = 0 := by
  obtain ⟨s', hss', hps', hs'q, hmin⟩ :=
    exists_eq_intervalMin_of_codingDist_add_eq (e := e) hpq.le hs
  have hs'p : s' ≠ p := by
    intro h
    apply hsp
    rw [h] at hss'
    exact hss'
  have hs'q_ne : s' ≠ q := by
    intro h
    apply hsq
    rw [h] at hss'
    exact hss'
  have hfirst : ∃ v ∈ Set.Ioo p q, codingDist e s v = 0 := by
    refine ⟨s', ⟨?_, ?_⟩, hss'⟩
    · exact lt_of_le_of_ne hps' (Ne.symm hs'p)
    · exact lt_of_le_of_ne hs'q hs'q_ne
  have hs'p_ne : codingDist e s' p ≠ 0 := by
    intro h
    apply hsp
    have htri := codingDist_triangle e s s' p
    have hnn := codingDist_nonneg e s p
    linarith
  have hs'q_ne_dist : codingDist e s' q ≠ 0 := by
    intro h
    apply hsq
    have htri := codingDist_triangle e s s' q
    have hnn := codingDist_nonneg e s q
    linarith
  refine ⟨hfirst, ?_⟩
  rcases hmin with hleft | hright
  · have hle_ep : e s' ≤ e p := by
      rw [hleft]
      exact intervalMin_le_left e p s'
    have hlt_ep : e s' < e p := by
      rcases lt_or_eq_of_le hle_ep with h | h
      · exact h
      · exfalso
        apply hs'p_ne
        dsimp [codingDist]
        rw [intervalMin_comm e s' p, ← hleft, h]
        ring
    obtain ⟨a, hap, hae, hage, halt⟩ := exists_left_level h0 (he s') hlt_ep.le
    have ha_p : a < p := halt hlt_ep
    have hge_ps' : ∀ u ∈ Set.Icc p s', e s' ≤ e u := by
      intro u hu
      rw [hleft]
      apply intervalMin_le e p s'
      rwa [Set.uIcc_of_le hps']
    have hge_as' : ∀ u ∈ Set.Icc a s', e a ≤ e u := by
      rw [hae]
      exact le_on_Icc_trans hage hge_ps'
    have has'_zero : codingDist e a s' = 0 :=
      codingDist_eq_zero_of_le_of_le (ha_p.le.trans hps') hae hge_as'
    have hsa_zero : codingDist e s a = 0 := by
      have htri := codingDist_triangle e s s' a
      have hnn := codingDist_nonneg e s a
      have hzero' : codingDist e s' a = 0 := by
        rwa [codingDist_comm e s' a]
      linarith
    exact ⟨a, fun hmem => (not_le_of_gt ha_p) hmem.1, hsa_zero⟩
  · have hle_eq : e s' ≤ e q := by
      rw [hright]
      exact intervalMin_le_right e s' q
    have hlt_eq : e s' < e q := by
      rcases lt_or_eq_of_le hle_eq with h | h
      · exact h
      · exfalso
        apply hs'q_ne_dist
        dsimp [codingDist]
        rw [← hright, h]
        ring
    obtain ⟨c, hqc, hce, hcge, hqlt⟩ := exists_right_level e h1 (he s') hlt_eq.le
    have hq_c : q < c := hqlt hlt_eq
    have hge_s'q : ∀ u ∈ Set.Icc s' q, e s' ≤ e u := by
      intro u hu
      rw [hright]
      apply intervalMin_le e s' q
      rwa [Set.uIcc_of_le hs'q]
    have hge_s'c : ∀ u ∈ Set.Icc s' c, e s' ≤ e u :=
      le_on_Icc_trans hge_s'q hcge
    have hs'c_zero : codingDist e s' c = 0 :=
      codingDist_eq_zero_of_le_of_le (hs'q.trans hq_c.le) hce.symm hge_s'c
    have hsc_zero : codingDist e s c = 0 := by
      have htri := codingDist_triangle e s s' c
      have hnn := codingDist_nonneg e s c
      linarith
    exact ⟨c, fun hmem => (not_le_of_gt hq_c) hmem.2, hsc_zero⟩

end BrownianMap

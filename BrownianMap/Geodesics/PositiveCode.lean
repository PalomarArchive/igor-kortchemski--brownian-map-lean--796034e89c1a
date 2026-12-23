/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Geometry.AncestralLine
public import BrownianMap.Identification.TwoMetrics

/-!
# Positive codes, the barrier, and simple geodesics

A positive code consists of a contour function, labels, and a pseudometric on the unit interval
satisfying the conditions of `IsPositiveCode`. We prove its continuity, its invariance under
reflection, the barrier property for curves, the basic properties of radial geodesics, and the
existence and properties of simple geodesics defined by ancestor times.
-/

@[expose] public section

open Set Filter Topology
open scoped unitInterval
open BGW.ContinuumTrees.Coding

namespace BrownianMap

/-- A **positive code**: a contour function `e` and labels `z`, both positive on `(0, 1)` and
zero at `0` and `1`, and a pseudometric `D` on the times. The label is the distance to the time
`0`; the distance vanishes between two times that code one point of the tree, or that have the
same label, minimal between them, and only then; for a time of `(0, 1)` the two cases exclude each
other; and the labels are monotone on no segment of an ancestral line. -/
structure IsPositiveCode (e z : C(I, ℝ)) (D : I → I → ℝ) : Prop extends IsPseudoDist D where
  /-- The label is the distance to the time `0`. -/
  zero_left (t : I) : D 0 t = z t
  /-- The upper bound of the distance by the labels. -/
  le_label (s t : I) : D s t ≤ z s + z t - 2 * intervalMin z s t
  /-- The pairs of times at distance zero. -/
  eq_zero_iff (s t : I) :
    D s t = 0 ↔ codingDist e s t = 0 ∨ (z s = z t ∧ z s = intervalMin z s t)
  /-- The contour function vanishes at `0`. -/
  contour_zero : e 0 = 0
  /-- The contour function vanishes at `1`. -/
  contour_one : e 1 = 0
  /-- The contour function is positive on `(0, 1)`. -/
  contour_pos (t : I) : t ≠ 0 → t ≠ 1 → 0 < e t
  /-- The labels are positive on `(0, 1)`. -/
  label_pos (t : I) : t ≠ 0 → t ≠ 1 → 0 < z t
  /-- No time of `(0, 1)` is identified both with another time of the same point of the tree
  and with another time of the same label. -/
  eq_zero_or_eq_one (s t u : I) : t ≠ s → u ≠ s → codingDist e s t = 0 →
    z s = z u → z s = intervalMin z s u → s = 0 ∨ s = 1
  /-- The labels are not nondecreasing on a segment of an ancestral line. -/
  not_monotoneOn (t : I) (r r' : ℝ) : 0 ≤ r → r < r' → r' ≤ e t →
    ¬ MonotoneOn (fun x => z (ancestorTime e t x)) (Icc r r')
  /-- The labels are not nonincreasing on a segment of an ancestral line. -/
  not_antitoneOn (t : I) (r r' : ℝ) : 0 ≤ r → r < r' → r' ≤ e t →
    ¬ AntitoneOn (fun x => z (ancestorTime e t x)) (Icc r r')

/-- A continuous function on `[0, 1]`, read from right to left. -/
def reflectPath (g : C(I, ℝ)) : C(I, ℝ) := ⟨fun t => g (unitInterval.symm t), by fun_prop⟩

/-- A **radial geodesic** to the time `s`: a choice of times `ω t`, `0 ≤ t ≤ z s`, that
represents a geodesic from the point of the time `0` to the point of `s`. -/
def IsRadialGeodesic (z : C(I, ℝ)) (D : I → I → ℝ) (s : I) (ω : ℝ → I) : Prop :=
  D 0 (ω 0) = 0 ∧ D (ω (z s)) s = 0 ∧
    ∀ r ∈ Icc 0 (z s), ∀ t ∈ Icc 0 (z s), D (ω r) (ω t) = |t - r|

/-- The time `s` codes a point of the skeleton of the tree: another time codes the same point. -/
def IsSkeletonTime (e : C(I, ℝ)) (s : I) : Prop := ∃ t, t ≠ s ∧ codingDist e s t = 0

private lemma D_nonneg {e z : C(I, ℝ)} {D : I → I → ℝ} (h : IsPositiveCode e z D) (s t : I) :
    0 ≤ D s t := by
  have h1 := h.triangle s t s
  rw [h.self s, h.symm t s] at h1
  linarith

private lemma abs_sub_le_of_positiveCode {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) (s t : I) : |z s - z t| ≤ D s t := by
  have h1 := h.triangle 0 t s
  have h2 := h.triangle 0 s t
  rw [h.symm t s] at h1
  rw [h.zero_left s, h.zero_left t] at h1 h2
  rw [abs_le]
  constructor <;> linarith

private lemma tendsto_D_self {e z : C(I, ℝ)} {D : I → I → ℝ} (h : IsPositiveCode e z D) (a : I) :
    Tendsto (fun s : I => D s a) (𝓝 a) (𝓝 0) := by
  have hcont_z : Continuous (fun s : I => z s) := z.continuous
  have hcont_m : Continuous (fun s : I => intervalMin z s a) :=
    (continuous_intervalMin z).comp (continuous_id.prodMk continuous_const)
  have hz : Tendsto (fun s : I => z s) (𝓝 a) (𝓝 (z a)) := hcont_z.tendsto a
  have hm : Tendsto (fun s : I => intervalMin z s a) (𝓝 a) (𝓝 (intervalMin z a a)) :=
    hcont_m.tendsto a
  have hm' : Tendsto (fun s : I => intervalMin z s a) (𝓝 a) (𝓝 (z a)) := by
    simpa using hm
  have hupper : Tendsto (fun s : I => z s + z a - 2 * intervalMin z s a) (𝓝 a) (𝓝 0) := by
    have h1 := hz.add (tendsto_const_nhds (x := z a))
    have h2 := h1.sub (hm'.const_mul 2)
    have h0 : z a + z a - 2 * z a = 0 := by ring
    rw [h0] at h2
    exact h2
  have hlower : Tendsto (fun _ : I => (0 : ℝ)) (𝓝 a) (𝓝 0) := tendsto_const_nhds
  have hle : ∀ s : I, D s a ≤ z s + z a - 2 * intervalMin z s a := fun s =>
    h.le_label s a
  have hge : ∀ s : I, (0 : ℝ) ≤ D s a := fun s => D_nonneg h s a
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlower hupper hge hle

private lemma tendsto_D_pair {e z : C(I, ℝ)} {D : I → I → ℝ} (h : IsPositiveCode e z D)
    {a b : ℕ → I} {a₀ b₀ : I} (ha : Tendsto a atTop (𝓝 a₀))
    (hb : Tendsto b atTop (𝓝 b₀)) :
    Tendsto (fun k => D (a k) (b k)) atTop (𝓝 (D a₀ b₀)) := by
  have h1 : Tendsto (fun k => D (a k) a₀) atTop (𝓝 0) :=
    (tendsto_D_self h a₀).comp ha
  have h2 : Tendsto (fun k => D (b k) b₀) atTop (𝓝 0) :=
    (tendsto_D_self h b₀).comp hb
  have hsum : Tendsto (fun k => D (a k) a₀ + D (b k) b₀) atTop (𝓝 0) := by
    simpa using h1.add h2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlower : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  have hupper : Tendsto (fun k => D (a k) a₀ + D (b k) b₀) atTop (𝓝 0) := hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlower hupper ?_ ?_
  · intro k
    exact abs_nonneg _
  · intro k
    dsimp only
    rw [Real.norm_eq_abs, abs_le]
    have h1 : D (a k) (b k) ≤ D (a k) a₀ + D a₀ (b k) := h.triangle _ _ _
    have h2 : D a₀ (b k) ≤ D a₀ b₀ + D b₀ (b k) := h.triangle _ _ _
    have h3 : D b₀ (b k) = D (b k) b₀ := h.symm _ _
    have h4 : D a₀ b₀ ≤ D a₀ (a k) + D (a k) b₀ := h.triangle _ _ _
    have h5 : D (a k) b₀ ≤ D (a k) (b k) + D (b k) b₀ := h.triangle _ _ _
    have h6 : D a₀ (a k) = D (a k) a₀ := h.symm _ _
    constructor <;> linarith

private lemma continuous_of_positiveCode {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) : Continuous fun p : I × I => D p.1 p.2 := by
  rw [continuous_iff_seqContinuous]
  intro x p hx
  have h1 : Tendsto (fun k : ℕ => (x k).1) atTop (𝓝 p.1) :=
    (continuous_fst.tendsto p).comp hx
  have h2 : Tendsto (fun k : ℕ => (x k).2) atTop (𝓝 p.2) :=
    (continuous_snd.tendsto p).comp hx
  have hp : Tendsto (fun k => D (x k).1 (x k).2) atTop (𝓝 (D p.1 p.2)) :=
    tendsto_D_pair h h1 h2
  simpa [Function.comp_def] using hp

private lemma le_apply_of_isAncestorTime {e : C(I, ℝ)} {a b u : I}
    (h : IsAncestorTime e a b) (hu : u ∈ Set.uIcc a b) : e a ≤ e u := by
  rw [h.2]
  exact intervalMin_le e a b hu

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

private lemma contour_nonneg {e z : C(I, ℝ)} {D : I → I → ℝ} (h : IsPositiveCode e z D) (t : I) :
    0 ≤ e t := by
  by_cases ht0 : t = 0
  · subst ht0; rw [h.contour_zero]
  · by_cases ht1 : t = 1
    · subst ht1; rw [h.contour_one]
    · exact (h.contour_pos t ht0 ht1).le

private lemma zero_eq_zero {e z : C(I, ℝ)} {D : I → I → ℝ} (h : IsPositiveCode e z D) :
    z 0 = 0 := by
  rw [← h.zero_left 0, h.self 0]

private lemma codingDist_zero_one {e z : C(I, ℝ)} {D : I → I → ℝ} (h : IsPositiveCode e z D) :
    codingDist e 0 1 = 0 := by
  have hm0 : 0 ≤ intervalMin e 0 1 :=
    le_intervalMin e 0 1 (fun t _ => contour_nonneg h t)
  have hm1 : intervalMin e 0 1 ≤ 0 := by
    have hle := intervalMin_le_left e 0 1
    rwa [h.contour_zero] at hle
  have hm : intervalMin e 0 1 = 0 := le_antisymm hm1 hm0
  dsimp only [codingDist]
  rw [h.contour_zero, h.contour_one, hm]
  ring

private lemma one_eq_zero {e z : C(I, ℝ)} {D : I → I → ℝ} (h : IsPositiveCode e z D) : z 1 = 0 := by
  have hcd := codingDist_zero_one h
  have hD : D 0 1 = 0 := (h.eq_zero_iff 0 1).2 (Or.inl hcd)
  rw [← h.zero_left 1, hD]

private lemma label_nonneg {e z : C(I, ℝ)} {D : I → I → ℝ} (h : IsPositiveCode e z D) (t : I) :
    0 ≤ z t := by
  rw [← h.zero_left t]
  exact D_nonneg h 0 t

private lemma label_eq_of_codingDist_zero {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) {s t : I} (hst : codingDist e s t = 0) : z s = z t := by
  have hD : D s t = 0 := (h.eq_zero_iff s t).2 (Or.inl hst)
  have habs := abs_sub_le_of_positiveCode h s t
  rw [hD] at habs
  have h0 : |z s - z t| = 0 := le_antisymm habs (abs_nonneg _)
  have hsub : z s - z t = 0 := abs_eq_zero.mp h0
  linarith

private lemma D_one_eq {e z : C(I, ℝ)} {D : I → I → ℝ} (h : IsPositiveCode e z D) (u : I) :
    D 1 u = z u := by
  have hD01 : D 0 1 = 0 := by
    exact (h.eq_zero_iff 0 1).2 (Or.inl (codingDist_zero_one h))
  have h1 : D 1 u ≤ D 1 0 + D 0 u := h.triangle 1 0 u
  rw [h.symm 1 0, hD01, h.zero_left u] at h1
  have h2 : D 0 u ≤ D 0 1 + D 1 u := h.triangle 0 1 u
  rw [hD01, h.zero_left u] at h2
  linarith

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
      have h1' : unitInterval.symm x ≤ s :=
        (unitInterval.symm_le_symm (i := s) (j := unitInterval.symm x)).1 (by simpa using h1)
      have h2' : t ≤ unitInterval.symm x :=
        (unitInterval.symm_le_symm (i := unitInterval.symm x) (j := t)).1 (by simpa using h2)
      exact ⟨h2', h1'⟩
    · left
      have h1' : unitInterval.symm x ≤ t :=
        (unitInterval.symm_le_symm (i := t) (j := unitInterval.symm x)).1 (by simpa using h1)
      have h2' : s ≤ unitInterval.symm x :=
        (unitInterval.symm_le_symm (i := unitInterval.symm x) (j := s)).1 (by simpa using h2)
      exact ⟨h2', h1'⟩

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

private lemma reflectPath_ancestorTime_label {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) (t : I) {r : ℝ} (hr0 : 0 ≤ r) (hrt : r ≤ reflectPath e t) :
    reflectPath z (ancestorTime (reflectPath e) t r) =
      z (ancestorTime e (unitInterval.symm t) r) := by
  set u := ancestorTime (reflectPath e) t r
  set v := ancestorTime e (unitInterval.symm t) r
  have hrt' : r ≤ e (unitInterval.symm t) := by simpa [reflectPath] using hrt
  have h0' : reflectPath e 0 = 0 := by
    simp [reflectPath, h.contour_one]
  have hdel : reflectPath e u = r := apply_ancestorTime h0' hr0 hrt
  have hex : e (unitInterval.symm u) = r := by
    simpa [reflectPath, u] using hdel
  have hev : e v = r := apply_ancestorTime h.contour_zero hr0 hrt'
  have huv : v ≤ unitInterval.symm u := by
    have hv_le : v ≤ unitInterval.symm t := ancestorTime_le e (unitInterval.symm t) r
    have hu_le : u ≤ t := ancestorTime_le (reflectPath e) t r
    have htu : unitInterval.symm t ≤ unitInterval.symm u :=
      unitInterval.symm_le_symm.2 hu_le
    exact le_trans hv_le htu
  have hmin : intervalMin e v (unitInterval.symm u) = r := by
    apply le_antisymm
    · rw [← hev]
      exact intervalMin_le_left e v (unitInterval.symm u)
    · apply le_intervalMin
      intro x hx
      rw [Set.uIcc_of_le huv] at hx
      rcases le_total x (unitInterval.symm t) with hxt | hxt
      · have hx' : x ∈ Set.uIcc v (unitInterval.symm t) := by
          rw [Set.uIcc_of_le (le_trans (ancestorTime_le e (unitInterval.symm t) r) (le_refl _))]
          exact ⟨hx.1, hxt⟩
        have hanc := isAncestorTime_ancestorTime h.contour_zero (unitInterval.symm t) hr0
        have hle := le_apply_of_isAncestorTime hanc hx'
        linarith
      · set w := unitInterval.symm x
        have hwu : u ≤ w := by
          simpa [w] using
            (unitInterval.symm_le_symm (i := unitInterval.symm u) (j := x)).2 (by simpa using hx.2)
        have hwt : w ≤ t :=
          (unitInterval.symm_le_symm (i := t) (j := unitInterval.symm x)).1 (by simpa using hxt)
        by_cases hwu' : w = u
        · have : x = unitInterval.symm u := by
            rw [← hwu', unitInterval.symm_symm]
          rw [this, hex]
        · have hlt : u < w := lt_of_le_of_ne hwu (fun h => hwu' h.symm)
          have hgt : r < reflectPath e w :=
            lt_apply_of_ancestorTime_lt (g := reflectPath e) (t := t) (r := r) (v := w) hlt hwt
          have : reflectPath e w = e x := by simp [reflectPath, w]
          linarith
  have hcd : codingDist e (unitInterval.symm u) v = 0 := by
    rw [codingDist_eq_zero_iff]
    have hcomm : intervalMin e (unitInterval.symm u) v = r := by
      rw [intervalMin_comm]
      exact hmin
    exact ⟨by rw [hex, hcomm], by rw [hev, hcomm]⟩
  have hz := label_eq_of_codingDist_zero h hcd
  simpa [reflectPath, u, v] using hz

private lemma intervalMin_le_intervalMin {g : C(I, ℝ)} {a b x y : I}
    (hx : x ∈ Set.uIcc a b) (hy : y ∈ Set.uIcc a b) :
    intervalMin g a b ≤ intervalMin g x y := by
  apply le_intervalMin
  intro z hz
  exact intervalMin_le g a b (Set.uIcc_subset_uIcc hx hy hz)

private lemma le_or_le_of_not_mem_Ioo {a b y : I} (hy : y ∉ Ioo a b) :
    y ≤ a ∨ b ≤ y := by
  rw [Set.mem_Ioo] at hy
  rcases le_total a y with hay | hya
  · rcases eq_or_lt_of_le hay with hEq | hlt
    · left
      exact hEq.symm.le
    · right
      by_contra hby
      have hyb : y < b := lt_of_not_ge hby
      exact hy ⟨hlt, hyb⟩
  · exact Or.inl hya

private lemma codingDist_center_of_codingDist {e : C(I, ℝ)} {a b x y : I}
    (hab : a ≤ b) (hcode : codingDist e a b = 0)
    (hx : x ∈ Icc a b) (hy : y ∉ Ioo a b) (hxy : codingDist e x y = 0) :
    codingDist e a x = 0 := by
  by_cases hab_eq : a = b
  · subst b
    have hxa : x = a := by
      rw [Icc_self] at hx
      exact hx
    rw [hxa]
    exact codingDist_self e a
  · have hab_lt : a < b := lt_of_le_of_ne hab hab_eq
    have hcode_eq := codingDist_eq_zero_iff.1 hcode
    have hxy_eq := codingDist_eq_zero_iff.1 hxy
    have hxmem : x ∈ Set.uIcc a b := by
      rw [Set.uIcc_of_le hab]
      exact hx
    have hxmem' : x ∈ Icc a b := hx
    have hm_le_ex : intervalMin e a b ≤ e x := intervalMin_le e a b hxmem
    have hmx : intervalMin e a x = intervalMin e a b := by
      apply le_antisymm
      · rw [← hcode_eq.1]
        exact intervalMin_le_left e a x
      · exact intervalMin_le_intervalMin Set.left_mem_uIcc hxmem
    have hex : e x = intervalMin e a b := by
      rcases le_or_le_of_not_mem_Ioo hy with hya | hby
      · have hamem : a ∈ Set.uIcc x y := by
          rw [Set.mem_uIcc]
          exact Or.inr ⟨hya, hx.1⟩
        have hle : intervalMin e x y ≤ e a := intervalMin_le e x y hamem
        have hle' : e x ≤ intervalMin e a b := by
          rw [hxy_eq.1, ← hcode_eq.1]
          exact hle
        exact le_antisymm hle' hm_le_ex
      · have hbmem : b ∈ Set.uIcc x y := by
          rw [Set.mem_uIcc]
          exact Or.inl ⟨hx.2, hby⟩
        have hle : intervalMin e x y ≤ e b := intervalMin_le e x y hbmem
        have hle' : e x ≤ intervalMin e a b := by
          rw [hxy_eq.1, ← hcode_eq.2]
          exact hle
        exact le_antisymm hle' hm_le_ex
    rw [codingDist_eq_zero_iff]
    refine ⟨?_, ?_⟩
    · rw [hcode_eq.1, hmx]
    · rw [hex, hmx]

private lemma barrier_point {e z : C(I, ℝ)} {D : I → I → ℝ} (h : IsPositiveCode e z D)
    {a b s y : I} (hab : a ≤ b) (hcode : codingDist e a b = 0)
    (hs : s ∈ Icc a b) (hy : y ∉ Ioo a b) (hsy : D s y = 0) :
    z s < z a ∨ D s a = 0 := by
  have hDab : D a b = 0 := (h.eq_zero_iff a b).2 (Or.inl hcode)
  have hzab : z a = z b := by
    have habs := abs_sub_le_of_positiveCode h a b
    rw [hDab] at habs
    have h0 : |z a - z b| = 0 := le_antisymm habs (abs_nonneg _)
    have hsub : z a - z b = 0 := abs_eq_zero.mp h0
    linarith
  by_cases hab_eq : a = b
  · subst b
    have hsa : s = a := by rw [Icc_self] at hs; exact hs
    rw [hsa]
    right
    exact h.self a
  · have hab_lt : a < b := lt_of_le_of_ne hab hab_eq
    rcases (h.eq_zero_iff s y).1 hsy with hcd | ⟨hzs, hzmin⟩
    · right
      have hcd' := codingDist_center_of_codingDist hab hcode hs hy hcd
      have hDsa : D s a = 0 := by
        rw [h.eq_zero_iff]
        left
        rw [codingDist_comm]
        exact hcd'
      exact hDsa
    · rcases le_or_le_of_not_mem_Ioo hy with hya | hby
      · have hamem : a ∈ Set.uIcc s y := by
          rw [Set.mem_uIcc]
          exact Or.inr ⟨hya, hs.1⟩
        have hle : z s ≤ z a := by
          rw [hzmin]
          exact intervalMin_le z s y hamem
        rcases lt_or_eq_of_le hle with hlt | heq
        · left
          exact hlt
        · right
          have hminax : intervalMin z a s = z s := by
            apply le_antisymm
            · exact intervalMin_le_right z a s
            · apply le_intervalMin
              intro u hu
              rw [Set.uIcc_of_le hs.1] at hu
              have humem : u ∈ Set.uIcc s y := by
                rw [Set.mem_uIcc]
                exact Or.inr ⟨le_trans hya hu.1, hu.2⟩
              rw [hzmin]
              exact intervalMin_le z s y humem
          have hDas : D a s = 0 := by
            rw [h.eq_zero_iff]
            right
            refine ⟨heq.symm, ?_⟩
            rw [← heq]
            exact hminax.symm
          rw [h.symm s a]
          exact hDas
      · have hbmem : b ∈ Set.uIcc s y := by
          rw [Set.mem_uIcc]
          exact Or.inl ⟨hs.2, hby⟩
        have hle : z s ≤ z b := by
          rw [hzmin]
          exact intervalMin_le z s y hbmem
        have hle' : z s ≤ z a := by rwa [← hzab] at hle
        rcases lt_or_eq_of_le hle' with hlt | heq
        · left
          exact hlt
        · right
          have hminb : intervalMin z s b = z s := by
            apply le_antisymm
            · exact intervalMin_le_left z s b
            · apply le_intervalMin
              intro u hu
              rw [Set.uIcc_of_le hs.2] at hu
              have humem : u ∈ Set.uIcc s y := by
                rw [Set.mem_uIcc]
                exact Or.inl ⟨hu.1, le_trans hu.2 hby⟩
              rw [hzmin]
              exact intervalMin_le z s y humem
          have hDsb : D s b = 0 := by
            rw [h.eq_zero_iff]
            right
            exact ⟨heq.trans hzab, hminb.symm⟩
          have hDsa : D s a ≤ D s b + D b a := h.triangle s b a
          rw [hDsb, h.symm b a, hDab] at hDsa
          have hnonneg := D_nonneg h s a
          linarith

private lemma isClosed_meet {e z : C(I, ℝ)} {D : I → I → ℝ} (h : IsPositiveCode e z D)
    {K : Set I} (hK : IsClosed K) {u v : ℝ} {ω : ℝ → I}
    (hω : ∀ t ∈ Icc u v, Tendsto (fun r => D (ω r) (ω t)) (𝓝[Icc u v] t) (𝓝 0)) :
    IsClosed {t : ℝ | t ∈ Icc u v ∧ ∃ s ∈ K, D (ω t) s = 0} := by
  rw [← isSeqClosed_iff_isClosed]
  intro ts t hts_mem hts_tend
  have hts_uv : ∀ k, ts k ∈ Icc u v := fun k => (hts_mem k).1
  have ht_uv : t ∈ Icc u v :=
    isClosed_Icc.mem_of_tendsto hts_tend (Eventually.of_forall hts_uv)
  choose s hs_mem hDs using fun k => (hts_mem k).2
  obtain ⟨s₀, hs₀, φ, hφ, hs_tend⟩ := hK.isCompact.tendsto_subseq hs_mem
  have hts_tend_sub : Tendsto (ts ∘ φ) atTop (𝓝[Icc u v] t) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (ts ∘ φ)
      (hts_tend.comp hφ.tendsto_atTop) (Eventually.of_forall fun k => hts_uv (φ k))
  have hDωt : Tendsto (fun k => D (ω (ts (φ k))) (ω t)) atTop (𝓝 0) :=
    (hω t ht_uv).comp hts_tend_sub
  have hs_D : Tendsto (fun k => D (s (φ k)) s₀) atTop (𝓝 0) :=
    (tendsto_D_self h s₀).comp hs_tend
  have hlim : Tendsto (fun k => D (ω (ts (φ k))) (ω t) + D (s (φ k)) s₀) atTop (𝓝 0) := by
    simpa using hDωt.add hs_D
  have hbound : ∀ k, D (ω t) s₀ ≤ D (ω (ts (φ k))) (ω t) + D (s (φ k)) s₀ := by
    intro k
    have h1 := h.triangle (ω t) (ω (ts (φ k))) s₀
    have h2 := h.triangle (ω (ts (φ k))) (s (φ k)) s₀
    rw [hDs (φ k)] at h2
    rw [h.symm (ω t) (ω (ts (φ k)))] at h1
    linarith
  have hD_s0 : D (ω t) s₀ = 0 :=
    le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall hbound))
      (D_nonneg h (ω t) s₀)
  exact ⟨ht_uv, s₀, hs₀, hD_s0⟩

private lemma barrier_meet {e z : C(I, ℝ)} {D : I → I → ℝ} (h : IsPositiveCode e z D)
    {a b : I} {u v : ℝ} {ω : ℝ → I}
    (hω : ∀ t ∈ Icc u v, Tendsto (fun r => D (ω r) (ω t)) (𝓝[Icc u v] t) (𝓝 0))
    (hin : ∃ t ∈ Icc u v, ∃ s ∈ Icc a b, D (ω t) s = 0)
    (hout : ∃ t ∈ Icc u v, ∃ s, s ∉ Ioo a b ∧ D (ω t) s = 0) :
    ∃ t ∈ Icc u v, (∃ s ∈ Icc a b, D (ω t) s = 0) ∧
      (∃ s, s ∉ Ioo a b ∧ D (ω t) s = 0) := by
  let A : Set ℝ := {t | t ∈ Icc u v ∧ ∃ s ∈ Icc a b, D (ω t) s = 0}
  let B : Set ℝ := {t | t ∈ Icc u v ∧ ∃ s, s ∉ Ioo a b ∧ D (ω t) s = 0}
  have hA_closed : IsClosed A := isClosed_meet h isClosed_Icc hω
  have hB_closed : IsClosed B :=
    isClosed_meet h (isClosed_compl_iff.mpr isOpen_Ioo) hω
  have hcover : Icc u v ⊆ A ∪ B := by
    intro t ht
    by_cases hmem : ω t ∈ Ioo a b
    · left
      exact ⟨ht, ω t, ⟨hmem.1.le, hmem.2.le⟩, h.self (ω t)⟩
    · right
      exact ⟨ht, ω t, hmem, h.self (ω t)⟩
  have hA_nonempty : (Icc u v ∩ A).Nonempty := by
    obtain ⟨t, ht, s, hs, hD⟩ := hin
    exact ⟨t, ht, ht, s, hs, hD⟩
  have hB_nonempty : (Icc u v ∩ B).Nonempty := by
    obtain ⟨t, ht, s, hs, hD⟩ := hout
    exact ⟨t, ht, ht, s, hs, hD⟩
  have hinter : (Icc u v ∩ (A ∩ B)).Nonempty :=
    isPreconnected_closed_iff.1 isPreconnected_Icc A B hA_closed hB_closed hcover
      hA_nonempty hB_nonempty
  obtain ⟨t, ht, htA, htB⟩ := hinter
  exact ⟨t, ht, htA.2, htB.2⟩

private lemma radial_tendsto_D {z : C(I, ℝ)} {D : I → I → ℝ} {s : I} {ω : ℝ → I}
    (hω : IsRadialGeodesic z D s ω) {t₁ t₂ : ℝ} (h₁ : 0 ≤ t₁) (h₂ : t₂ ≤ z s)
    (t : ℝ) (ht : t ∈ Icc t₁ t₂) :
    Tendsto (fun r => D (ω r) (ω t)) (𝓝[Icc t₁ t₂] t) (𝓝 0) := by
  have hsub : Icc t₁ t₂ ⊆ Icc 0 (z s) := fun r hr => ⟨le_trans h₁ hr.1, le_trans hr.2 h₂⟩
  have hcont : Tendsto (fun r : ℝ => |t - r|) (𝓝[Icc t₁ t₂] t) (𝓝 0) := by
    have hc : Continuous (fun r : ℝ => |t - r|) := by fun_prop
    have := (hc.tendsto t).mono_left (nhdsWithin_le_nhds (s := Icc t₁ t₂))
    simpa using this
  refine Tendsto.congr' ?_ hcont
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (hω.2.2 r (hsub hr) t (hsub ht)).symm

private noncomputable def nextTime (g : C(I, ℝ)) (q : I) (r : ℝ) : I :=
  unitInterval.symm (ancestorTime (reflectPath g) (unitInterval.symm q) r)

private lemma le_nextTime (g : C(I, ℝ)) (q : I) (r : ℝ) : q ≤ nextTime g q r := by
  have h := (unitInterval.symm_le_symm (i := unitInterval.symm q)
      (j := ancestorTime (reflectPath g) (unitInterval.symm q) r)).2
      (ancestorTime_le (reflectPath g) (unitInterval.symm q) r)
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

private lemma ancestorTime_lt_nextTime {e : C(I, ℝ)} (h0 : e 0 = 0)
    (h0' : reflectPath e 0 = 0) {q : I} {r : ℝ} (hr0 : 0 ≤ r) (hrq : r ≤ e q)
    (hrq' : r < e q) : ancestorTime e q r < nextTime e q r := by
  set c := ancestorTime e q r
  set c' := nextTime e q r
  have hc_le : c ≤ q := ancestorTime_le e q r
  have hc_eq : e c = r := apply_ancestorTime h0 hr0 hrq
  have hc_lt : c < q := lt_of_le_of_ne hc_le (by
    intro hEq
    rw [hEq] at hc_eq
    linarith)
  have hc'_ge : q ≤ c' := le_nextTime e q r
  have hc'_eq : e c' = r := apply_nextTime h0' hr0 hrq
  have hc'_lt : q < c' := lt_of_le_of_ne hc'_ge (by
    intro hEq
    rw [← hEq] at hc'_eq
    linarith)
  exact lt_trans hc_lt hc'_lt

private lemma codingDist_ancestorTime_nextTime {e : C(I, ℝ)} (h0 : e 0 = 0)
    (h0' : reflectPath e 0 = 0) {q : I} {r : ℝ} (hr0 : 0 ≤ r) (hrq : r ≤ e q) :
    codingDist e (ancestorTime e q r) (nextTime e q r) = 0 := by
  set c := ancestorTime e q r
  set c' := nextTime e q r
  have hc_le : c ≤ q := ancestorTime_le e q r
  have hc'_ge : q ≤ c' := le_nextTime e q r
  have hc_eq : e c = r := apply_ancestorTime h0 hr0 hrq
  have hc'_eq : e c' = r := apply_nextTime h0' hr0 hrq
  have hcc' : c ≤ c' := le_trans hc_le hc'_ge
  have hmin : intervalMin e c c' = r := by
    apply le_antisymm
    · exact le_trans (intervalMin_le_left e c c') (le_of_eq hc_eq)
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
            exact (lt_apply_of_lt_nextTime (g := e) hqx' hxc'').le
        · rw [← hEq]
          exact hrq
  rw [codingDist_eq_zero_iff]
  exact ⟨by rw [hc_eq, hmin], by rw [hc'_eq, hmin]⟩

private lemma codingDist_eq_zero_of_skeletal {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) {s t : I} (hst : D s t = 0)
    (hs : 0 < z s) (hs' : IsSkeletonTime e s) : codingDist e s t = 0 := by
  by_cases hts : t = s
  · subst hts; simp
  · rcases (h.eq_zero_iff s t).1 hst with hcd | ⟨hzt, hmin⟩
    · exact hcd
    · exfalso
      obtain ⟨w, hws, hcw⟩ := hs'
      rcases h.eq_zero_or_eq_one s w t hws hts hcw hzt hmin with h0 | h1
      · have hz0 := zero_eq_zero h
        rw [h0] at hs
        linarith
      · have hz1 := one_eq_zero h
        rw [h1] at hs
        linarith

/-- The pairs of times at distance zero form a closed set. -/
theorem IsPositiveCode.isClosed_eq_zero {e z : C(I, ℝ)} {D : I → I → ℝ} (h : IsPositiveCode e z D) :
    IsClosed {p : I × I | D p.1 p.2 = 0} := by
  have hc : Continuous fun p : I × I => D p.1 p.2 := continuous_of_positiveCode h
  simpa using isClosed_eq hc continuous_const

/-- A positive code defines a continuous pseudometric. -/
theorem IsPositiveCode.continuous {e z : C(I, ℝ)} {D : I → I → ℝ} (h : IsPositiveCode e z D) :
    Continuous fun p : I × I => D p.1 p.2 :=
  continuous_of_positiveCode h

/-- The label of a time is at most a distance away from that of another time. -/
theorem IsPositiveCode.abs_sub_le {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) (s t : I) : |z s - z t| ≤ D s t :=
  abs_sub_le_of_positiveCode h s t

/-- The reflected code is a positive code. -/
theorem IsPositiveCode.reflect {e z : C(I, ℝ)} {D : I → I → ℝ} (h : IsPositiveCode e z D) :
    IsPositiveCode (reflectPath e) (reflectPath z)
      fun s t => D (unitInterval.symm s) (unitInterval.symm t) := by
  refine
    { toIsPseudoDist :=
        { self := fun s => h.self (unitInterval.symm s)
          symm := fun s t => h.symm (unitInterval.symm s) (unitInterval.symm t)
          triangle := fun s t u =>
            h.triangle (unitInterval.symm s) (unitInterval.symm t) (unitInterval.symm u) }
      zero_left := fun t => ?_
      le_label := fun s t => ?_
      eq_zero_iff := fun s t => ?_
      contour_zero := ?_
      contour_one := ?_
      contour_pos := fun t ht0 ht1 => ?_
      label_pos := fun t ht0 ht1 => ?_
      eq_zero_or_eq_one := fun s t u hts hus hcd hz hmin => ?_
      not_monotoneOn := fun t r r' h0 hlt hle => ?_
      not_antitoneOn := fun t r r' h0 hlt hle => ?_ }
  · simpa [reflectPath] using D_one_eq h (unitInterval.symm t)
  · have hle := h.le_label (unitInterval.symm s) (unitInterval.symm t)
    rw [intervalMin_reflect z s t]
    simpa [reflectPath] using hle
  · rw [codingDist_reflect, intervalMin_reflect]
    simpa [reflectPath] using h.eq_zero_iff (unitInterval.symm s) (unitInterval.symm t)
  · simp [reflectPath, h.contour_one]
  · simp [reflectPath, h.contour_zero]
  · have h1 : unitInterval.symm t ≠ 0 :=
      fun h' => ht1 (by simpa using unitInterval.symm_eq_zero.mp h')
    have h2 : unitInterval.symm t ≠ 1 :=
      fun h' => ht0 (by simpa using unitInterval.symm_eq_one.mp h')
    simpa [reflectPath] using h.contour_pos (unitInterval.symm t) h1 h2
  · have h1 : unitInterval.symm t ≠ 0 :=
      fun h' => ht1 (by simpa using unitInterval.symm_eq_zero.mp h')
    have h2 : unitInterval.symm t ≠ 1 :=
      fun h' => ht0 (by simpa using unitInterval.symm_eq_one.mp h')
    simpa [reflectPath] using h.label_pos (unitInterval.symm t) h1 h2
  · have hcd' : codingDist e (unitInterval.symm s) (unitInterval.symm t) = 0 := by
      rwa [← codingDist_reflect]
    have hz' : z (unitInterval.symm s) = z (unitInterval.symm u) := by
      simpa [reflectPath] using hz
    have hmin' : z (unitInterval.symm s) =
        intervalMin z (unitInterval.symm s) (unitInterval.symm u) := by
      have hh := hmin
      rw [intervalMin_reflect] at hh
      simpa [reflectPath] using hh
    have hts' : unitInterval.symm t ≠ unitInterval.symm s := fun h' =>
      hts (by simpa using congrArg unitInterval.symm h')
    have hus' : unitInterval.symm u ≠ unitInterval.symm s := fun h' =>
      hus (by simpa using congrArg unitInterval.symm h')
    rcases h.eq_zero_or_eq_one (unitInterval.symm s) (unitInterval.symm t)
      (unitInterval.symm u) hts' hus' hcd' hz' hmin' with h0 | h1
    · right
      exact unitInterval.symm_eq_zero.mp h0
    · left
      exact unitInterval.symm_eq_one.mp h1
  · intro hmono
    have hle' : r' ≤ e (unitInterval.symm t) := by simpa [reflectPath] using hle
    have hmono' : MonotoneOn (fun x => z (ancestorTime e (unitInterval.symm t) x))
        (Icc r r') := by
      intro x hx y hy hxy
      have hx0 : 0 ≤ x := le_trans h0 hx.1
      have hy0 : 0 ≤ y := le_trans h0 hy.1
      have hxle : x ≤ reflectPath e t := le_trans hx.2 hle
      have hyle : y ≤ reflectPath e t := le_trans hy.2 hle
      have hxeq := reflectPath_ancestorTime_label h t hx0 hxle
      have hyeq := reflectPath_ancestorTime_label h t hy0 hyle
      have hlt' : reflectPath z (ancestorTime (reflectPath e) t x) ≤
          reflectPath z (ancestorTime (reflectPath e) t y) := hmono hx hy hxy
      rwa [hxeq, hyeq] at hlt'
    exact h.not_monotoneOn (unitInterval.symm t) r r' h0 hlt hle' hmono'
  · intro hanti
    have hle' : r' ≤ e (unitInterval.symm t) := by simpa [reflectPath] using hle
    have hanti' : AntitoneOn (fun x => z (ancestorTime e (unitInterval.symm t) x))
        (Icc r r') := by
      intro x hx y hy hxy
      have hx0 : 0 ≤ x := le_trans h0 hx.1
      have hy0 : 0 ≤ y := le_trans h0 hy.1
      have hxle : x ≤ reflectPath e t := le_trans hx.2 hle
      have hyle : y ≤ reflectPath e t := le_trans hy.2 hle
      have hxeq := reflectPath_ancestorTime_label h t hx0 hxle
      have hyeq := reflectPath_ancestorTime_label h t hy0 hyle
      have hge' : reflectPath z (ancestorTime (reflectPath e) t y) ≤
          reflectPath z (ancestorTime (reflectPath e) t x) := hanti hx hy hxy
      rwa [hxeq, hyeq] at hge'
    exact h.not_antitoneOn (unitInterval.symm t) r r' h0 hlt hle' hanti'

/-- For two times at distance zero and with a positive label, one codes a point of the
skeleton if and only if the other does. -/
theorem IsPositiveCode.isSkeletonTime_congr {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) {s t : I} (hst : D s t = 0)
    (hs : 0 < z s) : IsSkeletonTime e s ↔ IsSkeletonTime e t := by
  have hzt : z t = z s := by
    have habs := abs_sub_le_of_positiveCode h s t
    rw [hst] at habs
    have h0 : |z s - z t| = 0 := le_antisymm habs (abs_nonneg _)
    have hsub : z s - z t = 0 := abs_eq_zero.mp h0
    linarith
  constructor
  · intro hs'
    by_cases hEq : s = t
    · rwa [hEq] at hs'
    · have hcd : codingDist e s t = 0 := codingDist_eq_zero_of_skeletal h hst hs hs'
      refine ⟨s, hEq, ?_⟩
      rw [codingDist_comm]
      exact hcd
  · intro ht'
    have hts : D t s = 0 := by rw [h.symm t s]; exact hst
    have htpos : 0 < z t := by rwa [hzt]
    have hcd : codingDist e t s = 0 := codingDist_eq_zero_of_skeletal h hts htpos ht'
    by_cases hEq : t = s
    · exact hEq ▸ ht'
    · refine ⟨t, hEq, ?_⟩
      rw [codingDist_comm]
      exact hcd

/-- For two times at distance zero and with a positive label, if one codes a point of the
skeleton, then they code the same point of the tree. -/
theorem IsPositiveCode.codingDist_eq_zero {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) {s t : I} (hst : D s t = 0)
    (hs : 0 < z s) (hs' : IsSkeletonTime e s) : codingDist e s t = 0 :=
  codingDist_eq_zero_of_skeletal h hst hs hs'

/-- **Barrier.** Let `a ≤ b` code the same point of the tree. A curve that meets the image
of `[a, b]` and the image of the complement of `(a, b)` goes through the point of `a`, or
through a point with a smaller label. -/
theorem IsPositiveCode.exists_lt_or_eq_zero {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) {a b : I} (hab : a ≤ b) (hcode : codingDist e a b = 0)
    {u v : ℝ} {ω : ℝ → I}
    (hω : ∀ t ∈ Icc u v, Tendsto (fun r => D (ω r) (ω t)) (𝓝[Icc u v] t) (𝓝 0))
    (hin : ∃ t ∈ Icc u v, ∃ s ∈ Icc a b, D (ω t) s = 0)
    (hout : ∃ t ∈ Icc u v, ∃ s, s ∉ Ioo a b ∧ D (ω t) s = 0) :
    ∃ t ∈ Icc u v, z (ω t) < z a ∨ D (ω t) a = 0 := by
  obtain ⟨t, ht, ⟨s, hs, hDs⟩, ⟨y, hy, hDy⟩⟩ := barrier_meet h hω hin hout
  have hDsy : D s y = 0 := by
    have h1 := h.triangle s (ω t) y
    rw [h.symm s (ω t), hDs, hDy, zero_add] at h1
    exact le_antisymm h1 (D_nonneg h s y)
  rcases barrier_point h hab hcode hs hy hDsy with hlt | hDsa
  · refine ⟨t, ht, Or.inl ?_⟩
    have hz_eq : z (ω t) = z s := by
      have habs := abs_sub_le_of_positiveCode h (ω t) s
      rw [hDs] at habs
      have h0 : |z (ω t) - z s| = 0 := le_antisymm habs (abs_nonneg _)
      have hsub : z (ω t) - z s = 0 := abs_eq_zero.mp h0
      linarith
    rwa [hz_eq]
  · refine ⟨t, ht, Or.inr ?_⟩
    have h1 := h.triangle (ω t) s a
    rw [hDs, hDsa, zero_add] at h1
    exact le_antisymm h1 (D_nonneg h (ω t) a)

/-- On a radial geodesic the time is the label. -/
theorem IsRadialGeodesic.label_eq {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) {s : I} {ω : ℝ → I}
    (hω : IsRadialGeodesic z D s ω) {t : ℝ} (ht : t ∈ Icc 0 (z s)) : z (ω t) = t := by
  have hmem0 : (0 : ℝ) ∈ Icc 0 (z s) := ⟨le_rfl, label_nonneg h s⟩
  have hdist : D (ω 0) (ω t) = t := by
    have := hω.2.2 0 hmem0 t ht
    simpa [abs_of_nonneg ht.1] using this
  have htriangle1 := h.triangle 0 (ω 0) (ω t)
  have htriangle2 := h.triangle (ω 0) 0 (ω t)
  rw [hω.1, zero_add] at htriangle1
  rw [h.symm (ω 0) 0, hω.1, zero_add] at htriangle2
  rw [h.zero_left (ω t), hdist] at htriangle1 htriangle2
  exact le_antisymm htriangle1 htriangle2

/-- A radial geodesic stops at each of its points: its restriction is a radial geodesic to
that point. -/
theorem IsRadialGeodesic.restrict {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) {s : I} {ω : ℝ → I}
    (hω : IsRadialGeodesic z D s ω) {t : ℝ} (ht : t ∈ Icc 0 (z s)) :
    IsRadialGeodesic z D (ω t) ω := by
  have hzt : z (ω t) = t := hω.label_eq h ht
  have hzle : z (ω t) ≤ z s := by rw [hzt]; exact ht.2
  refine ⟨hω.1, ?_, ?_⟩
  · rw [hzt]
    exact h.self (ω t)
  · intro r hr u hu
    exact hω.2.2 r ⟨hr.1, le_trans hr.2 hzle⟩ u ⟨hu.1, le_trans hu.2 hzle⟩

/-- Two radial geodesics that meet at the time `x` can be concatenated there. -/
theorem IsRadialGeodesic.concat {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) {s s' : I} {ω ω' : ℝ → I}
    (hω : IsRadialGeodesic z D s ω) (hω' : IsRadialGeodesic z D s' ω')
    {x : ℝ} (hx : x ∈ Icc 0 (z s)) (hx' : x ∈ Icc 0 (z s'))
    (heq : D (ω x) (ω' x) = 0) :
    IsRadialGeodesic z D s' fun t => if t < x then ω t else ω' t := by
  set Ω : ℝ → I := fun t => if t < x then ω t else ω' t
  have hzΩ : ∀ t ∈ Icc 0 (z s'), z (Ω t) = t := by
    intro t ht
    by_cases htx : t < x
    · have htx' : t ∈ Icc 0 (z s) := ⟨ht.1, le_trans htx.le hx.2⟩
      rw [show Ω t = ω t by simp [Ω, htx], hω.label_eq h htx']
    · rw [show Ω t = ω' t by simp [Ω, htx], hω'.label_eq h ht]
  refine ⟨?_, ?_, ?_⟩
  · rcases eq_or_lt_of_le hx.1 with hx0 | hxpos
    · rw [show Ω 0 = ω' 0 by simp [Ω, ← hx0]]
      exact hω'.1
    · rw [show Ω 0 = ω 0 by simp [Ω, hxpos]]
      exact hω.1
  · rw [show Ω (z s') = ω' (z s') by simp [Ω, not_lt.mpr hx'.2]]
    exact hω'.2.1
  · have hmono_case : ∀ {r u : ℝ}, r ∈ Icc 0 (z s') → u ∈ Icc 0 (z s') → r ≤ u →
        D (Ω r) (Ω u) = u - r := by
      intro r u hr hu hru
      by_cases hux : u < x
      · have hΩr : Ω r = ω r := by simp [Ω, lt_of_le_of_lt hru hux]
        have hΩu : Ω u = ω u := by simp [Ω, hux]
        rw [hΩr, hΩu]
        have hr' : r ∈ Icc 0 (z s) := ⟨hr.1, le_trans (lt_of_le_of_lt hru hux).le hx.2⟩
        have hu' : u ∈ Icc 0 (z s) := ⟨hu.1, le_trans hux.le hx.2⟩
        have hdist := hω.2.2 r hr' u hu'
        rwa [abs_of_nonneg (sub_nonneg.mpr hru)] at hdist
      · have hxr : x ≤ u := le_of_not_gt hux
        by_cases hrx : x ≤ r
        · have hΩr : Ω r = ω' r := by simp [Ω, not_lt.mpr hrx]
          have hΩu : Ω u = ω' u := by simp [Ω, not_lt.mpr (le_trans hrx hru)]
          rw [hΩr, hΩu]
          have hdist := hω'.2.2 r hr u hu
          rwa [abs_of_nonneg (sub_nonneg.mpr hru)] at hdist
        · have hrx' : r < x := lt_of_not_ge hrx
          have hΩr : Ω r = ω r := by simp [Ω, hrx']
          have hΩu : Ω u = ω' u := by simp [Ω, hxr]
          rw [hΩr, hΩu]
          have hr' : r ∈ Icc 0 (z s) := ⟨hr.1, le_trans hrx'.le hx.2⟩
          have hlower : u - r ≤ D (ω r) (ω' u) := by
            have habs2 := abs_sub_le_of_positiveCode h (ω r) (ω' u)
            rw [hω.label_eq h hr', hω'.label_eq h hu, abs_sub_comm] at habs2
            rwa [abs_of_nonneg (sub_nonneg.mpr hru)] at habs2
          have hupper : D (ω r) (ω' u) ≤ u - r := by
            have h1 := h.triangle (ω r) (ω x) (ω' u)
            have h2 := h.triangle (ω x) (ω' x) (ω' u)
            have hwx : D (ω r) (ω x) = x - r := by
              have := hω.2.2 r hr' x hx
              rwa [abs_of_nonneg (sub_nonneg.mpr hrx'.le)] at this
            have hxu : D (ω' x) (ω' u) = u - x := by
              have := hω'.2.2 x hx' u hu
              rwa [abs_of_nonneg (sub_nonneg.mpr hxr)] at this
            rw [hwx] at h1
            rw [heq] at h2
            linarith
          exact le_antisymm hupper hlower
    intro r hr u hu
    rcases le_total r u with hru | hru
    · rw [abs_of_nonneg (sub_nonneg.mpr hru)]
      exact hmono_case hr hu hru
    · rw [abs_of_nonpos (sub_nonpos.mpr hru), h.symm (Ω r) (Ω u)]
      simpa using hmono_case hu hr hru

/-- If a radial geodesic has a point in the image of `[a, b]` and another outside, where
`a` and `b` code the same point of the tree, then the first of the two times is at most the
label of `a`, with equality only at the point of `a`. -/
theorem IsRadialGeodesic.le_label {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) {s : I} {ω : ℝ → I}
    (hω : IsRadialGeodesic z D s ω) {a b : I} (hab : a ≤ b) (hcode : codingDist e a b = 0)
    {t₁ t₂ : ℝ} (h₁ : 0 ≤ t₁) (h₁₂ : t₁ < t₂) (h₂ : t₂ ≤ z s)
    {x y : I} (hx : x ∈ Icc a b) (hy : y ∉ Ioo a b)
    (hxy : (D (ω t₁) x = 0 ∧ D (ω t₂) y = 0) ∨ (D (ω t₁) y = 0 ∧ D (ω t₂) x = 0)) :
    t₁ ≤ z a ∧ (t₁ = z a → D (ω t₁) a = 0) := by
  have hcont : ∀ t ∈ Icc t₁ t₂, Tendsto (fun r => D (ω r) (ω t)) (𝓝[Icc t₁ t₂] t) (𝓝 0) :=
    fun t ht => radial_tendsto_D hω h₁ h₂ t ht
  have hin : ∃ t ∈ Icc t₁ t₂, ∃ s ∈ Icc a b, D (ω t) s = 0 := by
    rcases hxy with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact ⟨t₁, ⟨le_rfl, h₁₂.le⟩, x, hx, h1⟩
    · exact ⟨t₂, ⟨h₁₂.le, le_rfl⟩, x, hx, h2⟩
  have hout : ∃ t ∈ Icc t₁ t₂, ∃ s, s ∉ Ioo a b ∧ D (ω t) s = 0 := by
    rcases hxy with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact ⟨t₂, ⟨h₁₂.le, le_rfl⟩, y, hy, h2⟩
    · exact ⟨t₁, ⟨le_rfl, h₁₂.le⟩, y, hy, h1⟩
  obtain ⟨t, ht, hlt | hDa⟩ := h.exists_lt_or_eq_zero hab hcode hcont hin hout
  · have hzt : z (ω t) = t := hω.label_eq h ⟨le_trans h₁ ht.1, le_trans ht.2 h₂⟩
    have hlt' : t < z a := by rwa [hzt] at hlt
    refine ⟨le_trans ht.1 hlt'.le, fun heq => ?_⟩
    exfalso
    linarith [ht.1]
  · have hzt : z (ω t) = t := hω.label_eq h ⟨le_trans h₁ ht.1, le_trans ht.2 h₂⟩
    have hzat : t = z a := by
      have habs := abs_sub_le_of_positiveCode h (ω t) a
      rw [hDa] at habs
      have h0 : |z (ω t) - z a| = 0 := le_antisymm habs (abs_nonneg _)
      have hsub : z (ω t) - z a = 0 := abs_eq_zero.mp h0
      linarith
    refine ⟨by rw [← hzat]; exact ht.1, fun heq => ?_⟩
    have hteq : t = t₁ := by rw [hzat, heq]
    rw [← hteq]
    exact hDa

/-- **A radial geodesic is on no interval contained in the skeleton.** -/
theorem IsRadialGeodesic.exists_not_isSkeletonTime {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) {s : I} {ω : ℝ → I}
    (hω : IsRadialGeodesic z D s ω) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ z s) :
    ∃ t ∈ Icc u v, ¬ IsSkeletonTime e (ω t) := by
  have hz0 : z 0 = 0 := zero_eq_zero h
  have hz0' : reflectPath z 0 = 0 := by simp [reflectPath, one_eq_zero h]
  have he0' : reflectPath e 0 = 0 := by simp [reflectPath, h.contour_one]
  set u₀ : ℝ := (u + v) / 2 with hu₀_def
  have hu₀_pos : 0 < u₀ := by rw [hu₀_def]; linarith
  have hu₀_le_v : u₀ ≤ v := by rw [hu₀_def]; linarith
  have hu_le_u₀ : u ≤ u₀ := by rw [hu₀_def]; linarith
  have hv_nonneg : 0 ≤ v := le_trans hu (le_trans hu_le_u₀ hu₀_le_v)
  have hsub_u₀ : Icc u₀ v ⊆ Icc u v := fun t ht => ⟨le_trans hu_le_u₀ ht.1, ht.2⟩
  have hu₀_mem : u₀ ∈ Icc 0 (z s) := ⟨hu₀_pos.le, le_trans hu₀_le_v hv⟩
  have hv_mem : v ∈ Icc 0 (z s) := ⟨hv_nonneg, hv⟩
  by_contra hnot
  have h_all : ∀ t ∈ Icc u₀ v, IsSkeletonTime e (ω t) := by
    intro t ht
    by_contra ht'
    exact hnot ⟨t, hsub_u₀ ht, ht'⟩
  set m := intervalMin e (ω u₀) (ω v) with hm_def
  have hm_nonneg : 0 ≤ m :=
    le_intervalMin e (ω u₀) (ω v) (fun t _ => contour_nonneg h t)
  have hD_uv : D (ω u₀) (ω v) = v - u₀ := by
    have hdist := hω.2.2 u₀ hu₀_mem v hv_mem
    rwa [abs_of_nonneg (sub_nonneg.mpr hu₀_le_v)] at hdist
  have hD_uv_pos : 0 < D (ω u₀) (ω v) := by rw [hD_uv]; linarith
  have hcd_uv : codingDist e (ω u₀) (ω v) ≠ 0 := by
    intro hcd
    have hD0 : D (ω u₀) (ω v) = 0 := (h.eq_zero_iff _ _).2 (Or.inl hcd)
    linarith
  have hnot_both : ¬ (e (ω u₀) ≤ m ∧ e (ω v) ≤ m) := by
    intro ⟨h1, h2⟩
    have h1' : e (ω u₀) = m := le_antisymm h1 (intervalMin_le_left e _ _)
    have h2' : e (ω v) = m := le_antisymm h2 (intervalMin_le_right e _ _)
    have hcd : codingDist e (ω u₀) (ω v) = 0 := by
      rw [codingDist_eq_zero_iff]
      exact ⟨h1'.trans hm_def, h2'.trans hm_def⟩
    exact hcd_uv hcd
  have hcase : m < e (ω u₀) ∨ m < e (ω v) := by
    by_cases h1 : m < e (ω u₀)
    · exact Or.inl h1
    · right
      have h1' : e (ω u₀) ≤ m := le_of_not_gt h1
      have h2' : ¬ e (ω v) ≤ m := fun h2 => hnot_both ⟨h1', h2⟩
      exact lt_of_not_ge h2'
  obtain ⟨q_in, p_out, t_in, t_out, ht_in, ht_out, hq_eq, hp_eq, hq_gt, hmin_pq⟩ :
      ∃ q_in p_out : I, ∃ t_in t_out : ℝ,
        t_in ∈ Icc u₀ v ∧ t_out ∈ Icc u₀ v ∧ ω t_in = q_in ∧ ω t_out = p_out ∧
          m < e q_in ∧ m = intervalMin e p_out q_in := by
    rcases hcase with hlt | hlt
    · refine ⟨ω u₀, ω v, u₀, v, ⟨le_rfl, hu₀_le_v⟩, ⟨hu₀_le_v, le_rfl⟩, rfl, rfl, hlt, ?_⟩
      exact intervalMin_comm e (ω u₀) (ω v)
    · refine ⟨ω v, ω u₀, v, u₀, ⟨hu₀_le_v, le_rfl⟩, ⟨le_rfl, hu₀_le_v⟩, rfl, rfl, hlt, ?_⟩
      rfl
  have hcont : ∀ t ∈ Icc u₀ v, Tendsto (fun r => D (ω r) (ω t)) (𝓝[Icc u₀ v] t) (𝓝 0) :=
    fun t ht => radial_tendsto_D hω hu₀_pos.le hv t ht
  have key : ∀ r ∈ Ioo m (e q_in),
      ∃ t ∈ Icc u₀ v, z (ancestorTime e q_in r) = t ∧
        D (ω t) (ancestorTime e q_in r) = 0 := by
    intro r hr
    have hr0 : 0 ≤ r := le_of_lt (lt_of_le_of_lt hm_nonneg hr.1)
    have hrq : r ≤ e q_in := hr.2.le
    set c := ancestorTime e q_in r with hc_def
    set c' := nextTime e q_in r with hc'_def
    have hc_eq : e c = r := apply_ancestorTime h.contour_zero hr0 hrq
    have hc_lt : c < q_in := by
      have h := ancestorTime_le e q_in r
      refine lt_of_le_of_ne h ?_
      intro hEq
      rw [hEq] at hc_eq
      linarith [hr.2]
    have hc'_eq : e c' = r := apply_nextTime he0' hr0 hrq
    have hc'_lt : q_in < c' := by
      have h := le_nextTime e q_in r
      refine lt_of_le_of_ne h ?_
      intro hEq
      rw [← hEq] at hc'_eq
      linarith [hr.2]
    have hcc' : c < c' := lt_trans hc_lt hc'_lt
    have hcd_cc' : codingDist e c c' = 0 :=
      codingDist_ancestorTime_nextTime h.contour_zero he0' hr0 hrq
    have hp_out : p_out ∉ Ioo c c' := by
      intro hp
      have hsub : intervalMin e c c' ≤ intervalMin e p_out q_in := by
        apply intervalMin_le_intervalMin
        · rw [Set.uIcc_of_le hcc'.le]
          exact ⟨hp.1.le, hp.2.le⟩
        · rw [Set.uIcc_of_le hcc'.le]
          exact ⟨hc_lt.le, hc'_lt.le⟩
      rw [← hmin_pq] at hsub
      have hmin_ge : m < intervalMin e c c' := by
        have hcd := hcd_cc'
        rw [codingDist_eq_zero_iff] at hcd
        rw [← hcd.1, hc_eq]
        exact hr.1
      linarith
    have hq_in : q_in ∈ Icc c c' := ⟨hc_lt.le, hc'_lt.le⟩
    have hin : ∃ t ∈ Icc u₀ v, ∃ s ∈ Icc c c', D (ω t) s = 0 := by
      refine ⟨t_in, ht_in, q_in, hq_in, ?_⟩
      rw [hq_eq]
      exact h.self q_in
    have hout : ∃ t ∈ Icc u₀ v, ∃ s, s ∉ Ioo c c' ∧ D (ω t) s = 0 := by
      refine ⟨t_out, ht_out, p_out, hp_out, ?_⟩
      rw [hp_eq]
      exact h.self p_out
    obtain ⟨t, ht, ⟨x, hx, hDx⟩, ⟨y, hy, hDy⟩⟩ := barrier_meet h hcont hin hout
    have ht_pos : 0 < z (ω t) := by
      have hzt := hω.label_eq h ⟨le_trans hu₀_pos.le ht.1, le_trans ht.2 hv⟩
      rw [hzt]
      exact lt_of_lt_of_le hu₀_pos ht.1
    have hskel_t : IsSkeletonTime e (ω t) := h_all t ht
    have hcd_tx : codingDist e (ω t) x = 0 := h.codingDist_eq_zero hDx ht_pos hskel_t
    have hcd_ty : codingDist e (ω t) y = 0 := h.codingDist_eq_zero hDy ht_pos hskel_t
    have hcd_xy : codingDist e x y = 0 := by
      apply codingDist_eq_zero_trans
      · rwa [codingDist_comm]
      · exact hcd_ty
    have hcd_cx : codingDist e c x = 0 :=
      codingDist_center_of_codingDist hcc'.le hcd_cc' hx hy hcd_xy
    have hcd_tc : codingDist e (ω t) c = 0 := by
      apply codingDist_eq_zero_trans hcd_tx
      rwa [codingDist_comm]
    have hD_tc : D (ω t) c = 0 := (h.eq_zero_iff _ _).2 (Or.inl hcd_tc)
    have hzc_t : z c = t := by
      have habs := abs_sub_le_of_positiveCode h (ω t) c
      rw [hD_tc] at habs
      have h0 : |z (ω t) - z c| = 0 := le_antisymm habs (abs_nonneg _)
      have hsub : z (ω t) - z c = 0 := abs_eq_zero.mp h0
      have hzt := hω.label_eq h ⟨le_trans hu₀_pos.le ht.1, le_trans ht.2 hv⟩
      linarith
    exact ⟨t, ht, hzc_t, hD_tc⟩
  have hinj : Set.InjOn (fun r => z (ancestorTime e q_in r)) (Ioo m (e q_in)) := by
    intro r hr r' hr' hz_eq
    obtain ⟨t, ht, hzt, hDt⟩ := key r hr
    obtain ⟨t', ht', hzt', hDt'⟩ := key r' hr'
    dsimp only at hz_eq
    have ht_eq : t = t' := hzt.symm.trans (hz_eq.trans hzt')
    have hD_cc' : D (ancestorTime e q_in r) (ancestorTime e q_in r') = 0 := by
      have hDt_sym : D (ancestorTime e q_in r) (ω t) = 0 := by
        rw [h.symm (ancestorTime e q_in r) (ω t)]
        exact hDt
      have hDt'_t : D (ω t) (ancestorTime e q_in r') = 0 := by
        rwa [← ht_eq] at hDt'
      have h1 := h.triangle (ancestorTime e q_in r) (ω t) (ancestorTime e q_in r')
      rw [hDt_sym, hDt'_t, zero_add] at h1
      exact le_antisymm h1 (D_nonneg h _ _)
    have hc_pos : 0 < z (ancestorTime e q_in r) := by
      rw [hzt]
      exact lt_of_lt_of_le hu₀_pos ht.1
    have hskel_c : IsSkeletonTime e (ancestorTime e q_in r) := by
      have hr0 : 0 ≤ r := le_of_lt (lt_of_le_of_lt hm_nonneg hr.1)
      have hrq : r ≤ e q_in := hr.2.le
      have hcc' : ancestorTime e q_in r < nextTime e q_in r :=
        ancestorTime_lt_nextTime h.contour_zero he0' hr0 hrq hr.2
      have hcd := codingDist_ancestorTime_nextTime h.contour_zero he0' hr0 hrq
      exact ⟨nextTime e q_in r, ne_of_gt hcc', hcd⟩
    have hcd_eq := h.codingDist_eq_zero hD_cc' hc_pos hskel_c
    have hcc_eq := codingDist_eq_zero_iff.1 hcd_eq
    have hr_eq : e (ancestorTime e q_in r) = r := by
      have hr0 : 0 ≤ r := le_of_lt (lt_of_le_of_lt hm_nonneg hr.1)
      exact apply_ancestorTime h.contour_zero hr0 hr.2.le
    have hr'_eq : e (ancestorTime e q_in r') = r' := by
      have hr0' : 0 ≤ r' := le_of_lt (lt_of_le_of_lt hm_nonneg hr'.1)
      exact apply_ancestorTime h.contour_zero hr0' hr'.2.le
    linarith [hcc_eq.1]
  have hF_cont : ContinuousOn (fun r => z (ancestorTime e q_in r)) (Ioo m (e q_in)) := by
    intro r hr
    have hr0 : 0 ≤ r := le_of_lt (lt_of_le_of_lt hm_nonneg hr.1)
    have hca := continuousAt_apply_ancestorTime (g := e) (z := z) h.contour_zero
      (contour_nonneg h) (fun s t hcd => label_eq_of_codingDist_zero h hcd) q_in hr0
    have hcont_φ : Continuous (fun r' : ℝ => (e, z, q_in, r')) :=
      continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    have hcomp : Tendsto (fun r' : ℝ => (e, z, q_in, r')) (𝓝 r) (𝓝 (e, z, q_in, r)) :=
      hcont_φ.tendsto r
    have hca_tend : Tendsto (fun r' => z (ancestorTime e q_in r')) (𝓝 r)
        (𝓝 (z (ancestorTime e q_in r))) := by
      have := hca.tendsto.comp hcomp
      simpa [Function.comp_def] using this
    exact hca_tend.mono_left (nhdsWithin_le_nhds (s := Ioo m (e q_in)))
  set a := (3 * m + e q_in) / 4 with ha_def
  set b := (m + 3 * e q_in) / 4 with hb_def
  have hma : m < a := by rw [ha_def]; linarith
  have hab : a < b := by rw [ha_def, hb_def]; linarith
  have hbq : b < e q_in := by rw [hb_def]; linarith
  have hsub_ab : Icc a b ⊆ Ioo m (e q_in) := fun r hr =>
    ⟨lt_of_lt_of_le hma hr.1, lt_of_le_of_lt hr.2 hbq⟩
  have hcont_ab : ContinuousOn (fun r => z (ancestorTime e q_in r)) (Icc a b) :=
    hF_cont.mono hsub_ab
  have hinj_ab : Set.InjOn (fun r => z (ancestorTime e q_in r)) (Icc a b) :=
    hinj.mono hsub_ab
  rcases ContinuousOn.strictMonoOn_of_injOn_Icc' hab.le hcont_ab hinj_ab with hmono | hanti
  · have hmono' : MonotoneOn (fun x => z (ancestorTime e q_in x)) (Icc a b) :=
      hmono.monotoneOn
    exact h.not_monotoneOn q_in a b (le_trans hm_nonneg hma.le) hab hbq.le hmono'
  · have hanti' : AntitoneOn (fun x => z (ancestorTime e q_in x)) (Icc a b) :=
      hanti.antitoneOn
    exact h.not_antitoneOn q_in a b (le_trans hm_nonneg hma.le) hab hbq.le hanti'

/-- The **simple geodesic** to `s`, given by the last time before `s` with label at most `t`, is a
radial geodesic to `s`. -/
theorem IsPositiveCode.isRadialGeodesic_ancestorTime {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) (s : I) :
    IsRadialGeodesic z D s (ancestorTime z s) := by
  have hz0 : z 0 = 0 := zero_eq_zero h
  have hzs_nonneg : 0 ≤ z s := label_nonneg h s
  refine ⟨?_, ?_, ?_⟩
  · have hz_ω0 : z (ancestorTime z s 0) = 0 := apply_ancestorTime hz0 le_rfl hzs_nonneg
    rw [h.zero_left]
    exact hz_ω0
  · have hωzs : ancestorTime z s (z s) = s := ancestorTime_eq_self le_rfl
    rw [hωzs]
    exact h.self s
  · have hmono_case : ∀ {r u : ℝ}, r ∈ Icc 0 (z s) → u ∈ Icc 0 (z s) → r ≤ u →
        D (ancestorTime z s r) (ancestorTime z s u) = u - r := by
      intro r u hr hu hru
      have hω_le : ancestorTime z s r ≤ ancestorTime z s u := by
        unfold ancestorTime
        apply csSup_le_csSup
        · exact ⟨s, by rintro v ⟨hvs, _⟩; exact hvs⟩
        · exact ⟨0, bot_le, by rw [hz0]; exact hr.1⟩
        · intro v hv
          exact ⟨hv.1, le_trans hv.2 hru⟩
      have hz_r : z (ancestorTime z s r) = r := apply_ancestorTime hz0 hr.1 hr.2
      have hz_u : z (ancestorTime z s u) = u := apply_ancestorTime hz0 hu.1 hu.2
      have hupper : D (ancestorTime z s r) (ancestorTime z s u) ≤ u - r := by
        have hle := h.le_label (ancestorTime z s r) (ancestorTime z s u)
        have hmin : intervalMin z (ancestorTime z s r) (ancestorTime z s u) = r := by
          apply le_antisymm
          · exact le_trans (intervalMin_le_left z (ancestorTime z s r) (ancestorTime z s u))
              (le_of_eq hz_r)
          · apply le_intervalMin
            intro v hv
            rw [Set.uIcc_of_le hω_le] at hv
            by_cases hvr : v = ancestorTime z s r
            · rw [hvr, hz_r]
            · have hlt : ancestorTime z s r < v := lt_of_le_of_ne hv.1 (Ne.symm hvr)
              have hvs : v ≤ s := le_trans hv.2 (ancestorTime_le z s u)
              exact (lt_apply_of_ancestorTime_lt (g := z) hlt hvs).le
        rw [hz_r, hz_u, hmin] at hle
        linarith
      have hlower : u - r ≤ D (ancestorTime z s r) (ancestorTime z s u) := by
        have habs := abs_sub_le_of_positiveCode h (ancestorTime z s r) (ancestorTime z s u)
        rw [hz_r, hz_u, abs_sub_comm] at habs
        rwa [abs_of_nonneg (sub_nonneg.mpr hru)] at habs
      exact le_antisymm hupper hlower
    intro r hr u hu
    rcases le_total r u with hru | hru
    · rw [abs_of_nonneg (sub_nonneg.mpr hru)]
      exact hmono_case hr hu hru
    · rw [abs_of_nonpos (sub_nonpos.mpr hru), h.symm]
      simpa using hmono_case hu hr hru

/-- A simple geodesic does not meet the skeleton strictly between its ends. -/
theorem IsPositiveCode.not_isSkeletonTime_ancestorTime {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) {s : I} {t : ℝ}
    (ht : 0 < t) (hts : t < z s) : ¬ IsSkeletonTime e (ancestorTime z s t) := by
  intro hskel
  set a := ancestorTime z s t
  have hz0 : z 0 = 0 := zero_eq_zero h
  have hza : z a = t := apply_ancestorTime hz0 ht.le hts.le
  have has : a ≤ s := ancestorTime_le z s t
  have has_lt : a < s := lt_of_le_of_ne has (by
    intro hEq
    rw [← hEq, hza] at hts
    exact lt_irrefl t hts)
  have h0' : reflectPath z 0 = 0 := by simp [reflectPath, one_eq_zero h]
  set b := nextTime z s t
  have hsb : s ≤ b := le_nextTime z s t
  have hzb : z b = t := apply_nextTime h0' ht.le hts.le
  have hsb_lt : s < b := lt_of_le_of_ne hsb (by
    intro hEq
    rw [hEq, hzb] at hts
    exact lt_irrefl t hts)
  have hzmin : z a = intervalMin z a b := by
    apply le_antisymm
    · rw [hza]
      apply le_intervalMin
      intro u hu
      rw [Set.uIcc_of_le (le_trans has hsb)] at hu
      rcases le_total u s with hus | hsu
      · have hans := isAncestorTime_ancestorTime hz0 s ht.le
        have hmem : u ∈ Set.uIcc a s := by
          rw [Set.uIcc_of_le has]
          exact ⟨hu.1, hus⟩
        have hle := le_apply_of_isAncestorTime hans hmem
        rwa [hza] at hle
      · rcases lt_or_eq_of_le hsu with hsu' | hEq
        · by_cases hub : u = b
          · rw [hub, hzb]
          · have hub' : u < b := lt_of_le_of_ne hu.2 hub
            exact (lt_apply_of_lt_nextTime (g := z) hsu' hub').le
        · rw [← hEq]
          exact hts.le
    · exact intervalMin_le_left z a b
  obtain ⟨w, hwa, hcd⟩ := hskel
  have hzab : z a = z b := hza.trans hzb.symm
  have hba : b ≠ a := by
    intro hEq
    rw [hEq] at hsb_lt
    exact lt_asymm has_lt hsb_lt
  rcases h.eq_zero_or_eq_one a w b hwa hba hcd hzab hzmin with h0 | h1
  · rw [h0, hz0] at hza
    linarith
  · rw [h1, one_eq_zero h] at hza
    linarith

/-- The simple geodesic to `s` goes through the point of each time `x` whose label is
minimal between `x` and `s`. -/
theorem IsPositiveCode.ancestorTime_eq_zero {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) {s x : I} (hx : z x = intervalMin z s x) :
    D (ancestorTime z s (z x)) x = 0 := by
  set a := ancestorTime z s (z x)
  have hz0 : z 0 = 0 := zero_eq_zero h
  have hzx_nonneg : 0 ≤ z x := label_nonneg h x
  have hzx_le : z x ≤ z s := by
    rw [hx]
    exact intervalMin_le_left z s x
  have hza : z a = z x := apply_ancestorTime hz0 hzx_nonneg hzx_le
  have hmin : z a = intervalMin z a x := by
    have hmem_le : z x ≤ intervalMin z a x := by
      apply le_intervalMin
      intro u hu
      rcases Set.uIcc_subset_uIcc_union_uIcc (a := a) (b := s) (c := x) hu with h1 | h2
      · have hans := isAncestorTime_ancestorTime hz0 s hzx_nonneg
        have := le_apply_of_isAncestorTime hans h1
        rwa [hza] at this
      · rw [hx]
        exact intervalMin_le z s x h2
    exact le_antisymm (by rw [hza]; exact hmem_le) (intervalMin_le_left z a x)
  rw [h.eq_zero_iff]
  right
  exact ⟨hza, hmin⟩

/-- Two simple geodesics are equal up to the least label between their ends. -/
theorem IsPositiveCode.ancestorTime_congr {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) {s s' : I} {t : ℝ} (ht : 0 ≤ t)
    (hts : t ≤ intervalMin z s s') :
    D (ancestorTime z s t) (ancestorTime z s' t) = 0 := by
  set a := ancestorTime z s t
  set a' := ancestorTime z s' t
  have hz0 : z 0 = 0 := zero_eq_zero h
  have hts1 : t ≤ z s := le_trans hts (intervalMin_le_left z s s')
  have hts2 : t ≤ z s' := le_trans hts (intervalMin_le_right z s s')
  have hza : z a = t := apply_ancestorTime hz0 ht hts1
  have hza' : z a' = t := apply_ancestorTime hz0 ht hts2
  have hmin : z a = intervalMin z a a' := by
    have hmem_le : t ≤ intervalMin z a a' := by
      apply le_intervalMin
      intro u hu
      have h1 : u ∈ Set.uIcc a s ∪ (Set.uIcc s s' ∪ Set.uIcc s' a') := by
        have hsub1 : u ∈ Set.uIcc a s ∪ Set.uIcc s a' :=
          Set.uIcc_subset_uIcc_union_uIcc (a := a) (b := s) (c := a') hu
        rcases hsub1 with h2 | h2
        · exact Or.inl h2
        · rcases Set.uIcc_subset_uIcc_union_uIcc (a := s) (b := s') (c := a') h2 with h3 | h3
          · exact Or.inr (Or.inl h3)
          · exact Or.inr (Or.inr h3)
      rcases h1 with h2 | h2
      · have hans := isAncestorTime_ancestorTime hz0 s ht
        have hle := le_apply_of_isAncestorTime hans h2
        rwa [hza] at hle
      · rcases h2 with h2 | h2
        · exact le_trans hts (intervalMin_le z s s' h2)
        · have hans := isAncestorTime_ancestorTime hz0 s' ht
          have hmem' : u ∈ Set.uIcc a' s' := by
            simpa [Set.uIcc_comm] using h2
          have hle := le_apply_of_isAncestorTime hans hmem'
          rwa [hza'] at hle
    exact le_antisymm (by rw [hza]; exact hmem_le) (intervalMin_le_left z a a')
  rw [h.eq_zero_iff]
  right
  exact ⟨hza.trans hza'.symm, hmin⟩

end BrownianMap

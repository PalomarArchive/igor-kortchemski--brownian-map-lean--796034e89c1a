/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Tree.ContourVertices
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Distances in the graph coded by a labelled plane tree

This module defines the corner-to-target relation of a labelled plane tree and proves metric
bounds for the resulting graph on the tree vertices together with an extra vertex.
-/

@[expose] public section

open BGW BGW.PlaneTree

namespace BrownianMap

/-- The vertex of a plane tree at the corner `i` of the contour (the root if `i` is too
large). -/
def cornerVertex (t : PlaneTree) (i : ℕ) : t.Vertex :=
  ⟨t.vertexContour.getD i [], by
    rw [List.getD_eq_getElem?_getD]
    cases h : t.vertexContour[i]? with
    | none => exact isVertex_nil _
    | some u => exact (mem_vertexContour_iff _ _).1 (List.mem_of_getElem? h)⟩

/-- The end of the edge drawn from the corner `i` of a labelled plane tree: the vertex of the
first corner after `i`, in cyclic order among the `2 (t.size - 1)` corners, whose label is
one less than that of `i`, or the extra vertex `none` when the label of `i` is minimal. -/
def IsCornerTarget {t : PlaneTree} (ℓ : t.Vertex → ℤ) (i : ℕ) : Option t.Vertex → Prop
  | some v =>
      ∃ m ∈ Finset.Icc 1 (2 * (t.size - 1)),
        cornerVertex t ((i + m) % (2 * (t.size - 1))) = v ∧
          ℓ v = ℓ (cornerVertex t i) - 1 ∧
          ∀ k < m,
            ℓ (cornerVertex t i) ≤
              ℓ (cornerVertex t ((i + k) % (2 * (t.size - 1))))
  | none => ∀ v, ℓ (cornerVertex t i) ≤ ℓ v

/-- The graph `G`, on the vertices of a labelled plane tree and an extra vertex `none`, has the
edges drawn from the corners of the tree, and no other edge. -/
def IsCornerGraph {t : PlaneTree} (ℓ : t.Vertex → ℤ)
    (G : SimpleGraph (Option t.Vertex)) : Prop :=
  ∀ a b, G.Adj a b ↔
    ∃ i < 2 * (t.size - 1),
      (a = some (cornerVertex t i) ∧ IsCornerTarget ℓ i b) ∨
        (b = some (cornerVertex t i) ∧ IsCornerTarget ℓ i a)

private abbrev cornerCount (t : PlaneTree) : ℕ := 2 * (t.size - 1)

private theorem cornerVertex_getElem {t : PlaneTree} {i : ℕ}
    (hi : i < t.vertexContour.length) :
    (cornerVertex t i).1 = t.vertexContour[i] := by
  simp [cornerVertex, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

/-- The vertex at the first corner is the root. -/
theorem cornerVertex_zero (t : PlaneTree) :
    cornerVertex t 0 = ⟨[], isVertex_nil t⟩ := by
  have h0 : t.vertexContour[0]? = some [] := by
    rw [← List.head?_eq_getElem?]
    exact head?_vertexContour t
  apply Subtype.ext
  change t.vertexContour.getD 0 [] = []
  rw [List.getD_eq_getElem?_getD, h0]
  rfl

private theorem vertexContour_getElem?_cornerCount (t : PlaneTree) :
    t.vertexContour[cornerCount t]? = some [] := by
  have hlen : t.vertexContour.length = cornerCount t + 1 := by
    simp [cornerCount]
  have hidx : cornerCount t = t.vertexContour.length - 1 := by omega
  rw [hidx, ← List.getLast?_eq_getElem?]
  exact getLast?_vertexContour t

/-- The vertex at the last corner is the root. -/
theorem cornerVertex_cornerCount (t : PlaneTree) :
    cornerVertex t (2 * (t.size - 1)) = ⟨[], isVertex_nil t⟩ := by
  have hget : t.vertexContour[2 * (t.size - 1)]? = some [] :=
    vertexContour_getElem?_cornerCount t
  apply Subtype.ext
  change t.vertexContour.getD (2 * (t.size - 1)) [] = []
  rw [List.getD_eq_getElem?_getD, hget]
  rfl

private theorem exists_cornerVertex_lt {t : PlaneTree} (ht : 1 < t.size)
    (u : t.Vertex) : ∃ i < cornerCount t, cornerVertex t i = u := by
  have hmem : u.1 ∈ t.vertexContour := (mem_vertexContour_iff t u.1).mpr u.2
  obtain ⟨k, hk, hku⟩ := List.getElem_of_mem hmem
  have hlen : t.vertexContour.length = cornerCount t + 1 := by
    simp [cornerCount]
  have hNpos : 0 < cornerCount t := by
    unfold cornerCount
    omega
  by_cases hklt : k < cornerCount t
  · refine ⟨k, hklt, ?_⟩
    apply Subtype.ext
    rw [cornerVertex_getElem (by omega), hku]
  · have hkEq : k = cornerCount t := by omega
    have hkopt : t.vertexContour[k]? = some u.1 := by
      rw [List.getElem?_eq_getElem hk, hku]
    have hopt : t.vertexContour[cornerCount t]? = some u.1 := by
      rw [← hkEq]
      exact hkopt
    have hu0 : u.1 = [] := by
      have hsome := hopt.symm.trans (vertexContour_getElem?_cornerCount t)
      exact Option.some.inj hsome
    refine ⟨0, hNpos, ?_⟩
    apply Subtype.ext
    rw [cornerVertex_zero, hu0]

private theorem eq_append_singleton_of_graphDist_eq_one {u v : List ℕ}
    (h : graphDist u v = 1) :
    (∃ i, v = u ++ [i]) ∨ (∃ i, u = v ++ [i]) := by
  obtain ⟨s, hs⟩ := lca_prefix_left u v
  obtain ⟨t, ht⟩ := lca_prefix_right u v
  have hsum : s.length + t.length = 1 := by
    have hl := congrArg List.length hs
    have hr := congrArg List.length ht
    simp only [List.length_append] at hl hr
    unfold graphDist at h
    omega
  rcases (show s.length = 0 ∨ s.length = 1 by omega) with hs0 | hs1
  · have hsz : s = [] := List.length_eq_zero_iff.mp hs0
    have ht1 : t.length = 1 := by omega
    obtain ⟨i, rfl⟩ := List.length_eq_one_iff.mp ht1
    have hlca : lca u v = u := by simpa [hsz] using hs
    left
    refine ⟨i, ?_⟩
    calc
      v = lca u v ++ [i] := ht.symm
      _ = u ++ [i] := by rw [hlca]
  · have ht0 : t.length = 0 := by omega
    have htz : t = [] := List.length_eq_zero_iff.mp ht0
    obtain ⟨i, rfl⟩ := List.length_eq_one_iff.mp hs1
    have hlca : lca u v = v := by simpa [htz] using ht
    right
    refine ⟨i, ?_⟩
    calc
      u = lca u v ++ [i] := hs.symm
      _ = v ++ [i] := by rw [hlca]

private theorem abs_label_diff_of_graphDist_eq_one {t : PlaneTree} {ℓ : t.Vertex → ℤ}
    (hℓ : ∀ (u : List ℕ) (i : ℕ) (h : t.IsVertex (u ++ [i])),
      |ℓ ⟨u ++ [i], h⟩ - ℓ ⟨u, h.prefix⟩| ≤ 1)
    {u v : t.Vertex} (h : graphDist u.1 v.1 = 1) :
    |ℓ u - ℓ v| ≤ 1 := by
  rcases eq_append_singleton_of_graphDist_eq_one h with ⟨i, hi⟩ | ⟨i, hi⟩
  · let hv : t.IsVertex (u.1 ++ [i]) := by rw [← hi]; exact v.2
    have hstep := hℓ u.1 i hv
    have htarget : (⟨u.1 ++ [i], hv⟩ : t.Vertex) = v := Subtype.ext hi.symm
    have hparent : (⟨u.1, hv.prefix⟩ : t.Vertex) = u := Subtype.ext rfl
    rw [htarget, hparent] at hstep
    rw [abs_sub_comm]
    exact hstep
  · let hv : t.IsVertex (v.1 ++ [i]) := by rw [← hi]; exact u.2
    have hstep := hℓ v.1 i hv
    have htarget : (⟨v.1 ++ [i], hv⟩ : t.Vertex) = u := Subtype.ext hi.symm
    have hparent : (⟨v.1, hv.prefix⟩ : t.Vertex) = v := Subtype.ext rfl
    rw [htarget, hparent] at hstep
    exact hstep

private theorem exists_min_label {t : PlaneTree} (ht : 1 < t.size)
    (ℓ : t.Vertex → ℤ) : ∃ w : t.Vertex, ∀ x, ℓ w ≤ ℓ x := by
  have hN : cornerCount t ≠ 0 := by
    unfold cornerCount
    omega
  obtain ⟨k, _hk, hmin⟩ := Finset.exists_min_image (Finset.range (cornerCount t))
    (fun j => ℓ (cornerVertex t j)) (Finset.nonempty_range_iff.mpr hN)
  refine ⟨cornerVertex t k, fun x => ?_⟩
  obtain ⟨i, hi, rfl⟩ := exists_cornerVertex_lt ht x
  exact hmin i (Finset.mem_range.mpr hi)

private def cyclicLabel (t : PlaneTree) (ℓ : t.Vertex → ℤ) (i : ℕ) : ℤ :=
  ℓ (cornerVertex t (i % cornerCount t))

private theorem cyclicLabel_eq_of_lt {t : PlaneTree} {ℓ : t.Vertex → ℤ} {i : ℕ}
    (hi : i < cornerCount t) : cyclicLabel t ℓ i = ℓ (cornerVertex t i) := by
  simp [cyclicLabel, Nat.mod_eq_of_lt hi]

private theorem cyclicLabel_add_period (t : PlaneTree) (ℓ : t.Vertex → ℤ) (i : ℕ) :
    cyclicLabel t ℓ (i + cornerCount t) = cyclicLabel t ℓ i := by
  simp [cyclicLabel, Nat.add_mod_right]

private theorem graphDist_cyclic_step {t : PlaneTree} (r : ℕ)
    (hr : r < cornerCount t) :
    graphDist (cornerVertex t r).1
      (cornerVertex t ((r + 1) % cornerCount t)).1 = 1 := by
  have hlen : t.vertexContour.length = cornerCount t + 1 := by
    simp [cornerCount]
  have hchain := List.isChain_iff_getElem.mp (isChain_vertexContour t) r (by omega)
  have hgetr : (cornerVertex t r).1 = t.vertexContour[r] :=
    cornerVertex_getElem (by omega)
  by_cases hlt : r + 1 < cornerCount t
  · have hgetr1 : (cornerVertex t (r + 1)).1 = t.vertexContour[r + 1] :=
      cornerVertex_getElem (by omega)
    have hmod : (r + 1) % cornerCount t = r + 1 := Nat.mod_eq_of_lt hlt
    rw [hmod, hgetr, hgetr1]
    exact hchain
  · have hreq : r + 1 = cornerCount t := by omega
    have hmod : (r + 1) % cornerCount t = 0 := by rw [hreq, Nat.mod_self]
    have hcrNopt : t.vertexContour[r + 1]? = some [] := by
      have htmp : t.vertexContour[cornerCount t]? = some [] :=
        vertexContour_getElem?_cornerCount t
      rw [← hreq] at htmp
      exact htmp
    have hcrN : t.vertexContour[r + 1] = [] := by
      have hltlen : r + 1 < t.vertexContour.length := by omega
      exact Option.some.inj ((List.getElem?_eq_getElem hltlen).symm.trans hcrNopt)
    have hc0 : (cornerVertex t 0).1 = [] := by
      rw [cornerVertex_zero]
    rw [hmod, hgetr, hc0, ← hcrN]
    exact hchain

private theorem abs_cyclicLabel_step {t : PlaneTree} {ℓ : t.Vertex → ℤ}
    (hℓ : ∀ (u : List ℕ) (i : ℕ) (h : t.IsVertex (u ++ [i])),
      |ℓ ⟨u ++ [i], h⟩ - ℓ ⟨u, h.prefix⟩| ≤ 1)
    (ht : 1 < t.size) (i : ℕ) :
    |cyclicLabel t ℓ (i + 1) - cyclicLabel t ℓ i| ≤ 1 := by
  have hNpos : 0 < cornerCount t := by unfold cornerCount; omega
  have hNge : 2 ≤ cornerCount t := by unfold cornerCount; omega
  set r := i % cornerCount t with hr
  have hrlt : r < cornerCount t := Nat.mod_lt i hNpos
  have hmod : (i + 1) % cornerCount t = (r + 1) % cornerCount t := by
    rw [Nat.add_mod]
    have h1 : 1 % cornerCount t = 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1, ← hr]
  have h1 : cyclicLabel t ℓ i = cyclicLabel t ℓ r := by
    unfold cyclicLabel
    rw [← hr, Nat.mod_eq_of_lt hrlt]
  have h2 : cyclicLabel t ℓ (i + 1) = cyclicLabel t ℓ (r + 1) := by
    unfold cyclicLabel
    rw [hmod]
  rw [h1, h2]
  unfold cyclicLabel
  rw [Nat.mod_eq_of_lt hrlt, abs_sub_comm]
  exact abs_label_diff_of_graphDist_eq_one hℓ (graphDist_cyclic_step r hrlt)

private noncomputable def firstLowOffset (t : PlaneTree) (ℓ : t.Vertex → ℤ)
    (i : ℕ) (q : ℤ) : ℕ := by
  classical
  exact if h : ∃ d : ℕ, cyclicLabel t ℓ (i + d) ≤ q then Nat.find h else 0

private theorem firstLowOffset_spec (t : PlaneTree) (ℓ : t.Vertex → ℤ) (i : ℕ) (q : ℤ)
    (h : ∃ d : ℕ, cyclicLabel t ℓ (i + d) ≤ q) :
    cyclicLabel t ℓ (i + firstLowOffset t ℓ i q) ≤ q := by
  classical
  unfold firstLowOffset
  rw [dite_eq_left h]
  exact Nat.find_spec h

private theorem firstLowOffset_min (t : PlaneTree) (ℓ : t.Vertex → ℤ) (i : ℕ) (q : ℤ)
    (h : ∃ d : ℕ, cyclicLabel t ℓ (i + d) ≤ q)
    {k : ℕ} (hk : k < firstLowOffset t ℓ i q) :
    q < cyclicLabel t ℓ (i + k) := by
  classical
  unfold firstLowOffset at hk
  rw [dite_eq_left h] at hk
  exact lt_of_not_ge (Nat.find_min h hk)

private theorem firstLowOffset_le (t : PlaneTree) (ℓ : t.Vertex → ℤ) (i : ℕ) (q : ℤ)
    (h : ∃ d : ℕ, cyclicLabel t ℓ (i + d) ≤ q) {d₀ : ℕ}
    (hd₀ : cyclicLabel t ℓ (i + d₀) ≤ q) :
    firstLowOffset t ℓ i q ≤ d₀ := by
  classical
  unfold firstLowOffset
  rw [dite_eq_left h]
  exact Nat.find_le hd₀

private theorem exists_offset_mod_eq {N r k : ℕ}
    (hr : r < N) (hk : k < N) :
    ∃ d < N, (r + d) % N = k := by
  by_cases hle : r ≤ k
  · refine ⟨k - r, by omega, ?_⟩
    rw [show r + (k - r) = k by omega, Nat.mod_eq_of_lt hk]
  · refine ⟨k + N - r, by omega, ?_⟩
    rw [show r + (k + N - r) = k + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hk]

private theorem exists_cyclicLabel_le {t : PlaneTree} (ht : 1 < t.size)
    {ℓ : t.Vertex → ℤ} {w : t.Vertex} (hw : ∀ x, ℓ w ≤ ℓ x)
    {q : ℤ} (hqw : ℓ w ≤ q) (i : ℕ) :
    ∃ d < cornerCount t, cyclicLabel t ℓ (i + d) ≤ q := by
  obtain ⟨k, hk, rfl⟩ := exists_cornerVertex_lt ht w
  have hNpos : 0 < cornerCount t := by unfold cornerCount; omega
  have hrlt : i % cornerCount t < cornerCount t := Nat.mod_lt i hNpos
  obtain ⟨d, hdlt, hmod⟩ :=
    exists_offset_mod_eq hrlt hk
  refine ⟨d, hdlt, ?_⟩
  have hdmod : d % cornerCount t = d := Nat.mod_eq_of_lt hdlt
  have hsum : (i + d) % cornerCount t = k := by
    calc
      (i + d) % cornerCount t =
          (i % cornerCount t + d % cornerCount t) % cornerCount t := Nat.add_mod i d _
      _ = (i % cornerCount t + d) % cornerCount t := by rw [hdmod]
      _ = k := hmod
  change ℓ (cornerVertex t ((i + d) % cornerCount t)) ≤ q
  rw [hsum]
  exact hqw

private theorem firstLowOffset_spec_exact {t : PlaneTree} {ℓ : t.Vertex → ℤ}
    (hℓ : ∀ (u : List ℕ) (i : ℕ) (h : t.IsVertex (u ++ [i])),
      |ℓ ⟨u ++ [i], h⟩ - ℓ ⟨u, h.prefix⟩| ≤ 1)
    (ht : 1 < t.size) {w : t.Vertex} (hw : ∀ x, ℓ w ≤ ℓ x)
    {q : ℤ} (hqw : ℓ w ≤ q) {i : ℕ} (hqL : q < cyclicLabel t ℓ i) :
    firstLowOffset t ℓ i q < cornerCount t ∧
      0 < firstLowOffset t ℓ i q ∧
      cyclicLabel t ℓ (i + firstLowOffset t ℓ i q) = q := by
  obtain ⟨d₀, hd₀lt, hd₀le⟩ := exists_cyclicLabel_le ht hw hqw i
  have hex : ∃ d : ℕ, cyclicLabel t ℓ (i + d) ≤ q := ⟨d₀, hd₀le⟩
  set d := firstLowOffset t ℓ i q
  have hdlt : d < cornerCount t :=
    lt_of_le_of_lt (firstLowOffset_le t ℓ i q hex hd₀le) hd₀lt
  have hspec : cyclicLabel t ℓ (i + d) ≤ q :=
    firstLowOffset_spec t ℓ i q hex
  have hdpos : 0 < d := by
    by_contra hnot
    have hd0 : d = 0 := by omega
    rw [hd0] at hspec
    have h0 : cyclicLabel t ℓ (i + 0) = cyclicLabel t ℓ i := by simp
    rw [h0] at hspec
    omega
  have hmin := firstLowOffset_min t ℓ i q hex (k := d - 1) (by omega)
  have hstep := abs_cyclicLabel_step hℓ ht (i + (d - 1))
  have hidx : i + (d - 1) + 1 = i + d := by omega
  rw [hidx] at hstep
  rw [abs_le] at hstep
  have hexact : cyclicLabel t ℓ (i + d) = q := by omega
  exact ⟨hdlt, hdpos, hexact⟩

private theorem isCornerTarget_firstLow {t : PlaneTree} {ℓ : t.Vertex → ℤ}
    (hℓ : ∀ (u : List ℕ) (i : ℕ) (h : t.IsVertex (u ++ [i])),
      |ℓ ⟨u ++ [i], h⟩ - ℓ ⟨u, h.prefix⟩| ≤ 1)
    (ht : 1 < t.size) {w : t.Vertex} (hw : ∀ x, ℓ w ≤ ℓ x)
    {j : ℕ} (hj : j < cornerCount t) {q : ℤ}
    (hqw : ℓ w ≤ q) (hlabel : ℓ (cornerVertex t j) = q + 1) :
    IsCornerTarget ℓ j
      (some (cornerVertex t ((j + firstLowOffset t ℓ j q) % cornerCount t))) := by
  have hqL : q < cyclicLabel t ℓ j := by
    rw [cyclicLabel_eq_of_lt hj, hlabel]
    omega
  obtain ⟨hdlt, hdpos, hdexact⟩ := firstLowOffset_spec_exact hℓ ht hw hqw hqL
  obtain ⟨d₀, hd₀lt, hd₀le⟩ := exists_cyclicLabel_le ht hw hqw j
  have hex : ∃ d : ℕ, cyclicLabel t ℓ (j + d) ≤ q := ⟨d₀, hd₀le⟩
  refine ⟨firstLowOffset t ℓ j q, ?_, rfl, ?_, ?_⟩
  · exact Finset.mem_Icc.mpr
      ⟨by omega, by simpa [cornerCount] using le_of_lt hdlt⟩
  · have hrhs : ℓ (cornerVertex t j) - 1 = q := by omega
    rw [hrhs]
    exact hdexact
  · intro k hk
    have hmin := firstLowOffset_min t ℓ j q hex hk
    change ℓ (cornerVertex t j) ≤ cyclicLabel t ℓ (j + k)
    omega

private theorem exists_isCornerTarget_some {t : PlaneTree} {ℓ : t.Vertex → ℤ}
    (hℓ : ∀ (u : List ℕ) (i : ℕ) (h : t.IsVertex (u ++ [i])),
      |ℓ ⟨u ++ [i], h⟩ - ℓ ⟨u, h.prefix⟩| ≤ 1)
    (ht : 1 < t.size) {w : t.Vertex} (hw : ∀ x, ℓ w ≤ ℓ x)
    {i : ℕ} (hi : i < cornerCount t)
    (hwlt : ℓ w < ℓ (cornerVertex t i)) :
    ∃ v, IsCornerTarget ℓ i (some v) := by
  let q := ℓ (cornerVertex t i) - 1
  have hqw : ℓ w ≤ q := by omega
  have hlabel : ℓ (cornerVertex t i) = q + 1 := by omega
  exact ⟨_, isCornerTarget_firstLow hℓ ht hw hi hqw hlabel⟩

private def extendedLabel {t : PlaneTree} (ℓ : t.Vertex → ℤ) (w : t.Vertex) :
    Option t.Vertex → ℤ
  | some u => ℓ u
  | none => ℓ w - 1

private theorem abs_extendedLabel_adj {t : PlaneTree} {ℓ : t.Vertex → ℤ}
    {G : SimpleGraph (Option t.Vertex)} (hG : IsCornerGraph ℓ G)
    {w : t.Vertex} (hw : ∀ x, ℓ w ≤ ℓ x)
    {a b : Option t.Vertex} (hab : G.Adj a b) :
    |extendedLabel ℓ w a - extendedLabel ℓ w b| ≤ 1 := by
  rw [hG] at hab
  obtain ⟨i, _hi, hdir⟩ := hab
  rcases hdir with ⟨ha, htarget⟩ | ⟨hb, htarget⟩
  · subst ha
    cases b with
    | none =>
      have hle : ℓ (cornerVertex t i) ≤ ℓ w := htarget w
      have hge : ℓ w ≤ ℓ (cornerVertex t i) := hw _
      have heq : ℓ (cornerVertex t i) = ℓ w := le_antisymm hle hge
      simp [extendedLabel, heq]
    | some v =>
      obtain ⟨m, _hm, _hcorner, hlabel, _hmin⟩ := htarget
      simp only [extendedLabel]
      rw [hlabel]
      have hdiff : ℓ (cornerVertex t i) - (ℓ (cornerVertex t i) - 1) = 1 := by omega
      rw [hdiff]
      norm_num
  · subst hb
    cases a with
    | none =>
      have hle : ℓ (cornerVertex t i) ≤ ℓ w := htarget w
      have hge : ℓ w ≤ ℓ (cornerVertex t i) := hw _
      have heq : ℓ (cornerVertex t i) = ℓ w := le_antisymm hle hge
      simp [extendedLabel, heq]
    | some u =>
      obtain ⟨m, _hm, _hcorner, hlabel, _hmin⟩ := htarget
      simp only [extendedLabel]
      rw [hlabel, abs_sub_comm]
      have hdiff : ℓ (cornerVertex t i) - (ℓ (cornerVertex t i) - 1) = 1 := by omega
      rw [hdiff]
      norm_num

private theorem walk_label_diff {t : PlaneTree} {ℓ : t.Vertex → ℤ}
    {G : SimpleGraph (Option t.Vertex)} (hG : IsCornerGraph ℓ G)
    {w : t.Vertex} (hw : ∀ x, ℓ w ≤ ℓ x)
    {A B : Option t.Vertex} (p : G.Walk A B) :
    |extendedLabel ℓ w A - extendedLabel ℓ w B| ≤ (p.length : ℤ) := by
  induction p with
  | nil => simp
  | @cons A C B hadj p ih =>
    have h1 := abs_extendedLabel_adj hG hw hadj
    calc
      |extendedLabel ℓ w A - extendedLabel ℓ w B| =
          |(extendedLabel ℓ w A - extendedLabel ℓ w C) +
            (extendedLabel ℓ w C - extendedLabel ℓ w B)| := by ring_nf
      _ ≤ |extendedLabel ℓ w A - extendedLabel ℓ w C| +
          |extendedLabel ℓ w C - extendedLabel ℓ w B| := abs_add_le _ _
      _ ≤ 1 + (p.length : ℤ) := add_le_add h1 ih
      _ = ((SimpleGraph.Walk.cons hadj p).length : ℤ) := by
        simp [SimpleGraph.Walk.length_cons]
        omega

private theorem exists_walk_corner_to_none {t : PlaneTree} {ℓ : t.Vertex → ℤ}
    {G : SimpleGraph (Option t.Vertex)} (hG : IsCornerGraph ℓ G)
    (hℓ : ∀ (u : List ℕ) (i : ℕ) (h : t.IsVertex (u ++ [i])),
      |ℓ ⟨u ++ [i], h⟩ - ℓ ⟨u, h.prefix⟩| ≤ 1)
    (ht : 1 < t.size) {w : t.Vertex} (hw : ∀ x, ℓ w ≤ ℓ x)
    (i : ℕ) (hi : i < cornerCount t) :
    ∃ p : G.Walk (some (cornerVertex t i)) none,
      (p.length : ℤ) = ℓ (cornerVertex t i) - ℓ w + 1 := by
  have hNpos : 0 < cornerCount t := by unfold cornerCount; omega
  have main : ∀ k : ℕ, ∀ i : ℕ, i < cornerCount t →
      ℓ (cornerVertex t i) - ℓ w = (k : ℤ) →
      ∃ p : G.Walk (some (cornerVertex t i)) none,
        (p.length : ℤ) = (k : ℤ) + 1 := by
    intro k
    induction k with
    | zero =>
      intro i hi hdiff
      have hLi : ℓ (cornerVertex t i) = ℓ w := by omega
      have htarget : IsCornerTarget ℓ i none := by
        intro v
        rw [hLi]
        exact hw v
      have hadj : G.Adj (some (cornerVertex t i)) none :=
        (hG _ _).mpr ⟨i, hi, Or.inl ⟨rfl, htarget⟩⟩
      refine ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil, ?_⟩
      simp
    | succ k ih =>
      intro i hi hdiff
      have hwlt : ℓ w < ℓ (cornerVertex t i) := by omega
      obtain ⟨v, hv⟩ := exists_isCornerTarget_some hℓ ht hw hi hwlt
      rcases hv with ⟨m, hm, hcm, hlabel, hmin⟩
      let j := (i + m) % cornerCount t
      have hj : j < cornerCount t := Nat.mod_lt _ hNpos
      have hdiffj : ℓ (cornerVertex t j) - ℓ w = (k : ℤ) := by
        rw [hcm, hlabel]
        omega
      obtain ⟨p', hp'⟩ := ih j hj hdiffj
      have hadj : G.Adj (some (cornerVertex t i)) (some v) :=
        (hG _ _).mpr ⟨i, hi, Or.inl ⟨rfl, ⟨m, hm, hcm, hlabel, hmin⟩⟩⟩
      have hcm' : v = cornerVertex t j := hcm.symm
      rw [hcm'] at hadj
      refine ⟨SimpleGraph.Walk.cons hadj p', ?_⟩
      have hlen := congrArg (fun n : ℕ => (n : ℤ)) (SimpleGraph.Walk.length_cons hadj p')
      simp only [Nat.cast_add, Nat.cast_one] at hlen
      rw [hlen, hp']
      omega
  have hnonneg : 0 ≤ ℓ (cornerVertex t i) - ℓ w := by
    have := hw (cornerVertex t i)
    omega
  have hk : ℓ (cornerVertex t i) - ℓ w = (((ℓ (cornerVertex t i) - ℓ w).toNat : ℕ) : ℤ) :=
    (Int.toNat_of_nonneg hnonneg).symm
  obtain ⟨p, hp⟩ := main (ℓ (cornerVertex t i) - ℓ w).toNat i hi hk
  refine ⟨p, ?_⟩
  rw [hp]
  omega

private theorem exists_walk_to_none {t : PlaneTree} {ℓ : t.Vertex → ℤ}
    {G : SimpleGraph (Option t.Vertex)} (hG : IsCornerGraph ℓ G)
    (hℓ : ∀ (u : List ℕ) (i : ℕ) (h : t.IsVertex (u ++ [i])),
      |ℓ ⟨u ++ [i], h⟩ - ℓ ⟨u, h.prefix⟩| ≤ 1)
    (ht : 1 < t.size) {w : t.Vertex} (hw : ∀ x, ℓ w ≤ ℓ x)
    (u : t.Vertex) :
    ∃ p : G.Walk (some u) none, (p.length : ℤ) = ℓ u - ℓ w + 1 := by
  obtain ⟨i, hi, hci⟩ := exists_cornerVertex_lt ht u
  subst u
  exact exists_walk_corner_to_none hG hℓ ht hw i hi

private theorem connected_of_one_lt_size {t : PlaneTree} {ℓ : t.Vertex → ℤ}
    {G : SimpleGraph (Option t.Vertex)} (hG : IsCornerGraph ℓ G)
    (hℓ : ∀ (u : List ℕ) (i : ℕ) (h : t.IsVertex (u ++ [i])),
      |ℓ ⟨u ++ [i], h⟩ - ℓ ⟨u, h.prefix⟩| ≤ 1)
    (ht : 1 < t.size) : G.Connected := by
  obtain ⟨w, hw⟩ := exists_min_label ht ℓ
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨none, fun v => ?_⟩
  have toNone : ∀ a : Option t.Vertex, G.Reachable a none := by
    intro a
    cases a with
    | none => exact SimpleGraph.Reachable.rfl
    | some u =>
      obtain ⟨p, _⟩ := exists_walk_to_none hG hℓ ht hw u
      exact p.reachable
  exact (toNone v).symm

private theorem dist_none_aux {t : PlaneTree} {ℓ : t.Vertex → ℤ}
    {G : SimpleGraph (Option t.Vertex)} (hG : IsCornerGraph ℓ G)
    (hℓ : ∀ (u : List ℕ) (i : ℕ) (h : t.IsVertex (u ++ [i])),
      |ℓ ⟨u ++ [i], h⟩ - ℓ ⟨u, h.prefix⟩| ≤ 1)
    (ht : 1 < t.size) {w : t.Vertex} (hw : ∀ x, ℓ w ≤ ℓ x)
    (u : t.Vertex) : (G.dist (some u) none : ℤ) = ℓ u - ℓ w + 1 := by
  have hconn := connected_of_one_lt_size hG hℓ ht
  obtain ⟨p, hp⟩ := exists_walk_to_none hG hℓ ht hw u
  have hupper : (G.dist (some u) none : ℤ) ≤ ℓ u - ℓ w + 1 := by
    have := SimpleGraph.dist_le p
    rw [← hp]
    exact_mod_cast this
  obtain ⟨q, hq⟩ := (hconn (some u) none).exists_walk_length_eq_dist
  have hlower : ℓ u - ℓ w + 1 ≤ (G.dist (some u) none : ℤ) := by
    have hlab := walk_label_diff hG hw q
    have hext : |extendedLabel ℓ w (some u) - extendedLabel ℓ w none| =
        ℓ u - ℓ w + 1 := by
      simp only [extendedLabel]
      ring_nf
      rw [abs_of_nonneg]
      omega
    rw [hext] at hlab
    rw [← hq]
    exact hlab
  omega

private theorem mod_add_mod (a k n : ℕ) :
    ((a % n) + k) % n = (a + k) % n := by
  rw [Nat.add_mod, Nat.add_mod]
  simp

private theorem firstLowOffset_spec_le {t : PlaneTree} {ℓ : t.Vertex → ℤ}
    (hℓ : ∀ (u : List ℕ) (i : ℕ) (h : t.IsVertex (u ++ [i])),
      |ℓ ⟨u ++ [i], h⟩ - ℓ ⟨u, h.prefix⟩| ≤ 1)
    (ht : 1 < t.size) {w : t.Vertex} (hw : ∀ x, ℓ w ≤ ℓ x)
    {q : ℤ} (hqw : ℓ w ≤ q) {i : ℕ} (hqLi : q ≤ cyclicLabel t ℓ i) :
    firstLowOffset t ℓ i q < cornerCount t ∧
      cyclicLabel t ℓ (i + firstLowOffset t ℓ i q) = q := by
  by_cases hlt : q < cyclicLabel t ℓ i
  · obtain ⟨hdlt, _hdpos, hdexact⟩ := firstLowOffset_spec_exact hℓ ht hw hqw hlt
    exact ⟨hdlt, hdexact⟩
  · have heq : q = cyclicLabel t ℓ i := le_antisymm hqLi (le_of_not_gt hlt)
    obtain ⟨d₀, _hd₀lt, hd₀le⟩ := exists_cyclicLabel_le ht hw hqw i
    have hex : ∃ d : ℕ, cyclicLabel t ℓ (i + d) ≤ q := ⟨d₀, hd₀le⟩
    have hP0 : cyclicLabel t ℓ (i + 0) ≤ q := by
      simp [heq]
    have hle : firstLowOffset t ℓ i q ≤ 0 :=
      firstLowOffset_le t ℓ i q hex hP0
    have hzero : firstLowOffset t ℓ i q = 0 := by omega
    have hdlt : firstLowOffset t ℓ i q < cornerCount t := by
      rw [hzero]
      unfold cornerCount
      omega
    refine ⟨hdlt, ?_⟩
    rw [hzero]
    simpa using heq.symm

private theorem firstLowOffset_eq_zero_of_eq {t : PlaneTree} {ℓ : t.Vertex → ℤ}
    {i : ℕ} {q : ℤ} (h : q = cyclicLabel t ℓ i)
    (hex : ∃ d : ℕ, cyclicLabel t ℓ (i + d) ≤ q) :
    firstLowOffset t ℓ i q = 0 := by
  have hP0 : cyclicLabel t ℓ (i + 0) ≤ q := by
    simp [h]
  have hle := firstLowOffset_le t ℓ i q hex hP0
  omega

private theorem firstLowOffset_shift_of_high_arc {t : PlaneTree} {ℓ : t.Vertex → ℤ}
    (ht : 1 < t.size) {w : t.Vertex} (hw : ∀ x, ℓ w ≤ ℓ x)
    {q : ℤ} (hqw : ℓ w ≤ q) {i j d : ℕ}
    (hstart : (i + d) % cornerCount t = j)
    (hhigh : ∀ k ≤ d, q < cyclicLabel t ℓ (i + k)) :
    d < firstLowOffset t ℓ i q ∧
      firstLowOffset t ℓ j q = firstLowOffset t ℓ i q - d ∧
      (j + (firstLowOffset t ℓ i q - d)) % cornerCount t =
        (i + firstLowOffset t ℓ i q) % cornerCount t := by
  have hNpos : 0 < cornerCount t := by unfold cornerCount; omega
  have hj : j < cornerCount t := by
    rw [← hstart]
    exact Nat.mod_lt _ hNpos
  obtain ⟨d₀, _hd₀lt, hd₀le⟩ := exists_cyclicLabel_le ht hw hqw i
  have hex : ∃ d : ℕ, cyclicLabel t ℓ (i + d) ≤ q := ⟨d₀, hd₀le⟩
  set a := firstLowOffset t ℓ i q with ha
  have hda : d < a := by
    by_contra hnot
    have hle : a ≤ d := by omega
    have hspec := firstLowOffset_spec t ℓ i q hex
    have hspec_a : cyclicLabel t ℓ (i + a) ≤ q := by
      rw [ha]
      exact hspec
    have hhi := hhigh a hle
    omega
  let δ := a - d
  have hdelta : d + δ = a := by omega
  have hPδ : cyclicLabel t ℓ (j + δ) ≤ q := by
    have hspec := firstLowOffset_spec t ℓ i q hex
    have hspec_a : cyclicLabel t ℓ (i + a) ≤ q := by
      rw [ha]
      exact hspec
    have hmod : (j + δ) % cornerCount t = (i + a) % cornerCount t := by
      rw [← hstart]
      rw [mod_add_mod]
      rw [show i + d + δ = i + a by omega]
    unfold cyclicLabel
    rw [hmod]
    exact hspec_a
  have hexj : ∃ k : ℕ, cyclicLabel t ℓ (j + k) ≤ q := ⟨δ, hPδ⟩
  have hshiftEq : ∀ k < δ, q < cyclicLabel t ℓ (j + k) := by
    intro k hk
    have hdk : d + k < a := by omega
    have hmin := firstLowOffset_min t ℓ i q hex hdk
    have hmod : (j + k) % cornerCount t = (i + d + k) % cornerCount t := by
      rw [← hstart]
      rw [mod_add_mod]
    unfold cyclicLabel
    rw [hmod]
    change q < cyclicLabel t ℓ (i + d + k)
    rw [show i + d + k = i + (d + k) by omega]
    exact hmin
  have hleδ : firstLowOffset t ℓ j q ≤ δ :=
    firstLowOffset_le t ℓ j q hexj hPδ
  have hnotlt : ¬ firstLowOffset t ℓ j q < δ := by
    intro hlt
    have hspecj := firstLowOffset_spec t ℓ j q hexj
    have hin := hshiftEq (firstLowOffset t ℓ j q) hlt
    omega
  have hδeq : firstLowOffset t ℓ j q = δ := by omega
  refine ⟨hda, hδeq, ?_⟩
  rw [← hstart]
  rw [mod_add_mod]
  rw [show i + d + (a - d) = i + a by omega]

private theorem exists_walk_to_firstLow {t : PlaneTree} {ℓ : t.Vertex → ℤ}
    {G : SimpleGraph (Option t.Vertex)} (hG : IsCornerGraph ℓ G)
    (hℓ : ∀ (u : List ℕ) (i : ℕ) (h : t.IsVertex (u ++ [i])),
      |ℓ ⟨u ++ [i], h⟩ - ℓ ⟨u, h.prefix⟩| ≤ 1)
    (ht : 1 < t.size) {w : t.Vertex} (hw : ∀ x, ℓ w ≤ ℓ x)
    (i : ℕ) (hi : i < cornerCount t) (q : ℤ)
    (hqw : ℓ w ≤ q) (hqL : q ≤ cyclicLabel t ℓ i) :
    ∃ p : G.Walk (some (cornerVertex t i))
        (some (cornerVertex t ((i + firstLowOffset t ℓ i q) % cornerCount t))),
      (p.length : ℤ) = cyclicLabel t ℓ i - q := by
  have hNpos : 0 < cornerCount t := by unfold cornerCount; omega
  have main : ∀ k : ℕ, ∀ i : ℕ, i < cornerCount t → ∀ q : ℤ,
      ℓ w ≤ q → q ≤ cyclicLabel t ℓ i → cyclicLabel t ℓ i - q = (k : ℤ) →
      ∃ p : G.Walk (some (cornerVertex t i))
          (some (cornerVertex t ((i + firstLowOffset t ℓ i q) % cornerCount t))),
        (p.length : ℤ) = (k : ℤ) := by
    intro k
    induction k with
    | zero =>
      intro i hi q hqw hqL hdiff
      have hqeq : q = cyclicLabel t ℓ i := by omega
      obtain ⟨d₀, _hd₀lt, hd₀le⟩ := exists_cyclicLabel_le ht hw hqw i
      have hex : ∃ d : ℕ, cyclicLabel t ℓ (i + d) ≤ q := ⟨d₀, hd₀le⟩
      have hzero := firstLowOffset_eq_zero_of_eq hqeq hex
      have hmod : (i + firstLowOffset t ℓ i q) % cornerCount t = i := by
        rw [hzero, Nat.add_zero, Nat.mod_eq_of_lt hi]
      have hvertex : cornerVertex t ((i + firstLowOffset t ℓ i q) % cornerCount t) =
          cornerVertex t i := by
        rw [hmod]
      refine ⟨SimpleGraph.Walk.nil.copy rfl (congrArg some hvertex.symm), ?_⟩
      simp [SimpleGraph.Walk.length_copy]
    | succ k ih =>
      intro i hi q hqw hqL hdiff
      let q' := q + 1
      have hq'w : ℓ w ≤ q' := by omega
      have hq'L : q' ≤ cyclicLabel t ℓ i := by omega
      have hdiff' : cyclicLabel t ℓ i - q' = (k : ℤ) := by omega
      obtain ⟨p₁, hp₁⟩ := ih i hi q' hq'w hq'L hdiff'
      obtain ⟨d₁₀, _hd₁₀lt, hd₁₀le⟩ := exists_cyclicLabel_le ht hw hq'w i
      have hex' : ∃ d : ℕ, cyclicLabel t ℓ (i + d) ≤ q' := ⟨d₁₀, hd₁₀le⟩
      obtain ⟨d₁lt, hd₁label⟩ := firstLowOffset_spec_le hℓ ht hw hq'w hq'L
      let j := (i + firstLowOffset t ℓ i q') % cornerCount t
      have hj : j < cornerCount t := Nat.mod_lt _ hNpos
      have hlabelj : ℓ (cornerVertex t j) = q + 1 := by
        change cyclicLabel t ℓ (i + firstLowOffset t ℓ i q') = q'
        exact hd₁label
      have hhigh : ∀ k ≤ firstLowOffset t ℓ i q', q < cyclicLabel t ℓ (i + k) := by
        intro k hk
        rcases lt_or_eq_of_le hk with hklt | hkeq
        · have hmin := firstLowOffset_min t ℓ i q' hex' hklt
          omega
        · rw [hkeq]
          omega
      have hshift := firstLowOffset_shift_of_high_arc ht hw hqw rfl hhigh
      set d₂ := firstLowOffset t ℓ i q
      have hdj : firstLowOffset t ℓ j q = d₂ - firstLowOffset t ℓ i q' := hshift.2.1
      have htargetmod :
          (j + firstLowOffset t ℓ j q) % cornerCount t = (i + d₂) % cornerCount t := by
        rw [hdj]
        exact hshift.2.2
      have hT := isCornerTarget_firstLow hℓ ht hw hj hqw hlabelj
      have hadj0 : G.Adj (some (cornerVertex t j))
          (some (cornerVertex t ((j + firstLowOffset t ℓ j q) % cornerCount t))) :=
        (hG _ _).mpr ⟨j, hj, Or.inl ⟨rfl, hT⟩⟩
      have hadj : G.Adj (some (cornerVertex t j))
          (some (cornerVertex t ((i + d₂) % cornerCount t))) := by
        rw [← htargetmod]
        exact hadj0
      let p₂ : G.Walk (some (cornerVertex t j))
          (some (cornerVertex t ((i + d₂) % cornerCount t))) :=
        SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil
      have hp₁' : p₁.length = k := by
        have := hp₁
        exact_mod_cast this
      refine ⟨p₁.append p₂, ?_⟩
      have hlen : (p₁.append p₂).length = p₁.length + p₂.length :=
        SimpleGraph.Walk.length_append p₁ p₂
      have hp₂len : p₂.length = 1 := by
        simp [p₂]
      rw [hlen, hp₁', hp₂len]
  have hnonneg : 0 ≤ cyclicLabel t ℓ i - q := by omega
  obtain ⟨p, hp⟩ := main (cyclicLabel t ℓ i - q).toNat i hi q hqw hqL
    (Int.toNat_of_nonneg hnonneg).symm
  refine ⟨p, ?_⟩
  rw [hp, Int.toNat_of_nonneg hnonneg]

private theorem firstLow_target_left {t : PlaneTree} {ℓ : t.Vertex → ℤ}
    (ht : 1 < t.size) {w : t.Vertex} (hw : ∀ x, ℓ w ≤ ℓ x)
    {i j : ℕ} (hij : i ≤ j) (hj : j < cornerCount t) {m : ℤ}
    (hqw : ℓ w ≤ m - 1)
    (hm : ∀ k, i ≤ k → k ≤ j → m ≤ ℓ (cornerVertex t k)) :
    (i + firstLowOffset t ℓ i (m - 1)) % cornerCount t =
      (j + firstLowOffset t ℓ j (m - 1)) % cornerCount t := by
  let q := m - 1
  let d := j - i
  have hdlt : d < cornerCount t := by omega
  have hstart : (i + d) % cornerCount t = j := by
    have hsum : i + d = j := by omega
    rw [hsum, Nat.mod_eq_of_lt hj]
  have hhigh : ∀ k ≤ d, q < cyclicLabel t ℓ (i + k) := by
    intro k hk
    have hik : i + k < cornerCount t := by omega
    have hle : m ≤ ℓ (cornerVertex t (i + k)) := hm (i + k) (by omega) (by omega)
    rw [cyclicLabel_eq_of_lt hik]
    omega
  have hshift := firstLowOffset_shift_of_high_arc ht hw hqw (i := i) (j := j) (d := d)
    hstart hhigh
  rw [hshift.2.1]
  exact hshift.2.2.symm

private theorem firstLow_target_right {t : PlaneTree} {ℓ : t.Vertex → ℤ}
    (ht : 1 < t.size) {w : t.Vertex} (hw : ∀ x, ℓ w ≤ ℓ x)
    {i j : ℕ} (hij : i ≤ j) (hj : j < cornerCount t) {m : ℤ}
    (hqw : ℓ w ≤ m - 1)
    (hm : ∀ k < cornerCount t, k ≤ i ∨ j ≤ k → m ≤ ℓ (cornerVertex t k)) :
    (i + firstLowOffset t ℓ i (m - 1)) % cornerCount t =
      (j + firstLowOffset t ℓ j (m - 1)) % cornerCount t := by
  let q := m - 1
  have hi : i < cornerCount t := by omega
  by_cases hEq : i = j
  · rw [hEq]
  · have hilt : i < j := lt_of_le_of_ne hij hEq
    let d := (cornerCount t - j) + i
    have hdlt : d < cornerCount t := by unfold d; omega
    have hstart : (j + d) % cornerCount t = i := by
      have hsum : j + d = cornerCount t + i := by unfold d; omega
      rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt hi]
    have hhigh : ∀ k ≤ d, q < cyclicLabel t ℓ (j + k) := by
      intro k hk
      have hNpos : 0 < cornerCount t := by unfold cornerCount; omega
      have hmodlt : (j + k) % cornerCount t < cornerCount t := Nat.mod_lt _ hNpos
      have hcases : (j + k) % cornerCount t ≤ i ∨ j ≤ (j + k) % cornerCount t := by
        by_cases hk1 : k < cornerCount t - j
        · right
          have hsumlt : j + k < cornerCount t := by omega
          rw [Nat.mod_eq_of_lt hsumlt]
          omega
        · left
          have hge : cornerCount t ≤ j + k := by omega
          have hlt2 : j + k < 2 * cornerCount t := by omega
          have hmodEq : (j + k) % cornerCount t = j + k - cornerCount t := by
            rw [Nat.mod_eq_sub_mod hge]
            apply Nat.mod_eq_of_lt
            omega
          rw [hmodEq]
          omega
      have hle := hm _ hmodlt hcases
      unfold cyclicLabel
      omega
    have hshift := firstLowOffset_shift_of_high_arc ht hw hqw (i := j) (j := i) (d := d)
      hstart hhigh
    rw [hshift.2.1]
    exact hshift.2.2

private theorem dist_cornerVertex_le_aux {t : PlaneTree} {ℓ : t.Vertex → ℤ}
    {G : SimpleGraph (Option t.Vertex)} (hG : IsCornerGraph ℓ G)
    (hℓ : ∀ (u : List ℕ) (i : ℕ) (h : t.IsVertex (u ++ [i])),
      |ℓ ⟨u ++ [i], h⟩ - ℓ ⟨u, h.prefix⟩| ≤ 1)
    {i j : ℕ} (hij : i ≤ j) (hj : j < 2 * (t.size - 1)) {m : ℤ}
    (hm : (∀ k, i ≤ k → k ≤ j → m ≤ ℓ (cornerVertex t k)) ∨
      ∀ k < 2 * (t.size - 1), k ≤ i ∨ j ≤ k → m ≤ ℓ (cornerVertex t k)) :
    (G.dist (some (cornerVertex t i)) (some (cornerVertex t j)) : ℤ) ≤
      ℓ (cornerVertex t i) + ℓ (cornerVertex t j) - 2 * m + 2 := by
  have hjN : j < cornerCount t := hj
  have ht : 1 < t.size := by
    unfold cornerCount at hjN
    omega
  have hi : i < cornerCount t := by omega
  obtain ⟨w, hw⟩ := exists_min_label ht ℓ
  by_cases hmle : m ≤ ℓ w
  · have hconn := connected_of_one_lt_size hG hℓ ht
    have hdi := dist_none_aux hG hℓ ht hw (cornerVertex t i)
    have hdj := dist_none_aux hG hℓ ht hw (cornerVertex t j)
    have htri := hconn.dist_triangle (u := some (cornerVertex t i)) (v := none)
      (w := some (cornerVertex t j))
    have htri' : G.dist (some (cornerVertex t i)) (some (cornerVertex t j)) ≤
        G.dist (some (cornerVertex t i)) none +
          G.dist (some (cornerVertex t j)) none := by
      calc
        G.dist (some (cornerVertex t i)) (some (cornerVertex t j)) ≤
            G.dist (some (cornerVertex t i)) none +
              G.dist none (some (cornerVertex t j)) := htri
        _ = G.dist (some (cornerVertex t i)) none +
              G.dist (some (cornerVertex t j)) none := by
          rw [SimpleGraph.dist_comm (u := none) (v := some (cornerVertex t j))]
    have hcast : (G.dist (some (cornerVertex t i)) (some (cornerVertex t j)) : ℤ) ≤
        (G.dist (some (cornerVertex t i)) none : ℤ) +
          (G.dist (some (cornerVertex t j)) none : ℤ) := by
      exact_mod_cast htri'
    rw [hdi, hdj] at hcast
    omega
  · have hltw : ℓ w < m := lt_of_not_ge hmle
    have hqw : ℓ w ≤ m - 1 := by omega
    have hmi : m ≤ ℓ (cornerVertex t i) := by
      rcases hm with h | h
      · exact h i le_rfl hij
      · exact h i hi (Or.inl le_rfl)
    have hmj : m ≤ ℓ (cornerVertex t j) := by
      rcases hm with h | h
      · exact h j hij le_rfl
      · exact h j hjN (Or.inr le_rfl)
    have hqLi : m - 1 ≤ cyclicLabel t ℓ i := by
      rw [cyclicLabel_eq_of_lt hi]
      omega
    have hqLj : m - 1 ≤ cyclicLabel t ℓ j := by
      rw [cyclicLabel_eq_of_lt hjN]
      omega
    obtain ⟨pi, hpi⟩ := exists_walk_to_firstLow hG hℓ ht hw i hi (m - 1) hqw hqLi
    obtain ⟨pj, hpj⟩ := exists_walk_to_firstLow hG hℓ ht hw j hjN (m - 1) hqw hqLj
    have htarget :
        (i + firstLowOffset t ℓ i (m - 1)) % cornerCount t =
          (j + firstLowOffset t ℓ j (m - 1)) % cornerCount t := by
      rcases hm with h | h
      · exact firstLow_target_left ht hw hij hjN hqw h
      · exact firstLow_target_right ht hw hij hjN hqw h
    let ki := (i + firstLowOffset t ℓ i (m - 1)) % cornerCount t
    let kj := (j + firstLowOffset t ℓ j (m - 1)) % cornerCount t
    have hk : ki = kj := htarget
    let pj' : G.Walk (some (cornerVertex t j)) (some (cornerVertex t ki)) :=
      pj.copy rfl (congrArg some (congrArg (cornerVertex t) hk.symm))
    let p : G.Walk (some (cornerVertex t i)) (some (cornerVertex t j)) :=
      pi.append pj'.reverse
    have hplen : (p.length : ℤ) = (pi.length : ℤ) + (pj.length : ℤ) := by
      simp [p, pj', SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
    have hple : (p.length : ℤ) = ℓ (cornerVertex t i) + ℓ (cornerVertex t j) - 2 * m + 2 := by
      rw [hplen]
      have hpi' : (pi.length : ℤ) = ℓ (cornerVertex t i) - (m - 1) := by
        simpa [cyclicLabel_eq_of_lt hi] using hpi
      have hpj' : (pj.length : ℤ) = ℓ (cornerVertex t j) - (m - 1) := by
        simpa [cyclicLabel_eq_of_lt hjN] using hpj
      rw [hpi', hpj']
      omega
    have hdist := SimpleGraph.dist_le p
    have hdist' : (G.dist (some (cornerVertex t i)) (some (cornerVertex t j)) : ℤ) ≤
        (p.length : ℤ) := by
      exact_mod_cast hdist
    omega

private noncomputable def sideOf {t : PlaneTree} (x a : t.Vertex) : Option ℕ := by
  classical
  exact if x.1 <+: a.1 then (a.1.drop x.1.length).head? else none

private theorem sideOf_eq_some_iff {t : PlaneTree} {x a : t.Vertex} {k : ℕ} (hne : a ≠ x) :
    sideOf x a = some k ↔ ∃ s : List ℕ, a.1 = x.1 ++ k :: s := by
  unfold sideOf
  by_cases hpre : x.1 <+: a.1
  · rw [ite_eq_left hpre]
    constructor
    · intro hh
      obtain ⟨s, hs⟩ := hpre
      have hsne : s ≠ [] := by
        intro hs0
        apply hne
        apply Subtype.ext
        rw [← hs, hs0]
        simp
      have hdrop : a.1.drop x.1.length = s := by
        rw [← hs, List.drop_left]
      rw [hdrop] at hh
      cases s with
      | nil => exact False.elim (hsne rfl)
      | cons t s' =>
        have htk : t = k := by simpa using hh
        refine ⟨s', ?_⟩
        rw [← hs, htk]
    · rintro ⟨s, hs⟩
      rw [hs, List.drop_left]
      simp
  · rw [ite_eq_right hpre]
    constructor
    · intro hh
      cases hh
    · rintro ⟨s, hs⟩
      exact False.elim (hpre ⟨k :: s, hs.symm⟩)

private theorem sideOf_eq_none_iff {t : PlaneTree} {x a : t.Vertex} (hne : a ≠ x) :
    sideOf x a = none ↔ ¬ x.1 <+: a.1 := by
  constructor
  · intro hnone hpre
    obtain ⟨s, hs⟩ := hpre
    have hsne : s ≠ [] := by
      intro hs0
      apply hne
      apply Subtype.ext
      rw [← hs, hs0]
      simp
    cases s with
    | nil => exact hsne rfl
    | cons k s' =>
      have hsome : sideOf x a = some k :=
        (sideOf_eq_some_iff hne).mpr ⟨s', by rw [← hs]⟩
      rw [hnone] at hsome
      cases hsome
  · intro hnot
    cases hside : sideOf x a with
    | none => rfl
    | some k =>
      exfalso
      obtain ⟨s, hs⟩ := (sideOf_eq_some_iff hne).mp hside
      exact hnot ⟨k :: s, hs.symm⟩

private theorem sideOf_append_singleton {t : PlaneTree} {x a b : t.Vertex} {k : ℕ}
    (ha : a ≠ x) (hb : b ≠ x) (hval : b.1 = a.1 ++ [k]) :
    sideOf x a = sideOf x b := by
  have hpref_iff : x.1 <+: a.1 ↔ x.1 <+: b.1 := by
    constructor
    · intro hxa
      rw [hval]
      exact hxa.trans (List.prefix_append _ _)
    · intro hxb
      by_contra hxa
      have hxb' : x.1 <+: a.1 ++ [k] := by
        rwa [hval] at hxb
      by_cases hle : x.1.length ≤ a.1.length
      · exact hxa (List.prefix_of_prefix_length_le hxb' (List.prefix_append _ _) hle)
      · have hxlen : x.1.length = (a.1 ++ [k]).length := by
          have hle' : x.1.length ≤ (a.1 ++ [k]).length := hxb'.length_le
          have hlen_eq : (a.1 ++ [k]).length = a.1.length + 1 := by simp
          rw [hlen_eq] at hle'
          rw [hlen_eq]
          omega
        have hxeq : x.1 = b.1 := by
          rw [hval]
          exact hxb'.eq_of_length hxlen
        exact hb (Subtype.ext hxeq).symm
  by_cases hxa : x.1 <+: a.1
  · have hxb : x.1 <+: b.1 := hpref_iff.mp hxa
    cases hsa : sideOf x a with
    | none =>
      exact False.elim (((sideOf_eq_none_iff ha).mp hsa) hxa)
    | some j =>
      obtain ⟨s, hs⟩ := (sideOf_eq_some_iff ha).mp hsa
      have hbform : b.1 = x.1 ++ j :: (s ++ [k]) := by
        calc
          b.1 = a.1 ++ [k] := hval
          _ = (x.1 ++ j :: s) ++ [k] := by rw [hs]
          _ = x.1 ++ j :: (s ++ [k]) := by simp [List.append_assoc]
      have hsb : sideOf x b = some j := (sideOf_eq_some_iff hb).mpr ⟨s ++ [k], hbform⟩
      exact hsb.symm
  · have hxb : ¬ x.1 <+: b.1 := fun h => hxa (hpref_iff.mpr h)
    rw [(sideOf_eq_none_iff ha).mpr hxa, (sideOf_eq_none_iff hb).mpr hxb]

private theorem sideOf_parent_child {t : PlaneTree} {x a b : t.Vertex}
    (ha : a ≠ x) (hb : b ≠ x) (hpc : graphDist a.1 b.1 = 1) :
    sideOf x a = sideOf x b := by
  rcases eq_append_singleton_of_graphDist_eq_one hpc with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact sideOf_append_singleton ha hb hk
  · exact (sideOf_append_singleton hb ha hk).symm

private theorem sideOf_corner_arc_eq {t : PlaneTree} (ht : 1 < t.size)
    (x : t.Vertex) (m i : ℕ)
    (hne : ∀ k ≤ m, cornerVertex t ((i + k) % cornerCount t) ≠ x) :
    sideOf x (cornerVertex t (i % cornerCount t)) =
      sideOf x (cornerVertex t ((i + m) % cornerCount t)) := by
  induction m generalizing i with
  | zero => simp
  | succ m ih =>
    have hNpos : 0 < cornerCount t := by unfold cornerCount; omega
    have hih := ih i (fun k hk => hne k (by omega))
    have hpc : graphDist (cornerVertex t ((i + m) % cornerCount t)).1
        (cornerVertex t ((i + (m + 1)) % cornerCount t)).1 = 1 := by
      have h := graphDist_cyclic_step (t := t) ((i + m) % cornerCount t)
        (Nat.mod_lt _ hNpos)
      have hmod : ((i + m) % cornerCount t + 1) % cornerCount t =
          (i + (m + 1)) % cornerCount t := by
        rw [show i + (m + 1) = i + m + 1 by omega]
        exact mod_add_mod (i + m) 1 (cornerCount t)
      simpa [hmod] using h
    have hside := sideOf_parent_child (hne m (by omega)) (hne (m + 1) le_rfl) hpc
    calc
      sideOf x (cornerVertex t (i % cornerCount t)) =
          sideOf x (cornerVertex t ((i + m) % cornerCount t)) := hih
      _ = sideOf x (cornerVertex t ((i + (m + 1)) % cornerCount t)) := hside

private theorem abs_label_diff_of_adj_some {t : PlaneTree} {ℓ : t.Vertex → ℤ}
    {G : SimpleGraph (Option t.Vertex)} (hG : IsCornerGraph ℓ G)
    {a b : t.Vertex} (h : G.Adj (some a) (some b)) :
    |ℓ a - ℓ b| ≤ 1 := by
  rw [hG] at h
  obtain ⟨i, _hi, hdir⟩ := h
  rcases hdir with ⟨ha, htarget⟩ | ⟨hb, htarget⟩
  · have hca : a = cornerVertex t i := Option.some.inj ha
    rcases htarget with ⟨m, _hm, _hcm, hlabel, _hmin⟩
    rw [hca, hlabel]
    have hdiff : ℓ (cornerVertex t i) - (ℓ (cornerVertex t i) - 1) = 1 := by omega
    rw [hdiff]
    norm_num
  · have hcb : b = cornerVertex t i := Option.some.inj hb
    rcases htarget with ⟨m, _hm, _hcm, hlabel, _hmin⟩
    rw [hcb, hlabel, abs_sub_comm]
    have hdiff : ℓ (cornerVertex t i) - (ℓ (cornerVertex t i) - 1) = 1 := by omega
    rw [hdiff]
    norm_num

private theorem walk_label_diff_of_avoid_none {t : PlaneTree} {ℓ : t.Vertex → ℤ}
    {G : SimpleGraph (Option t.Vertex)} (hG : IsCornerGraph ℓ G) :
    ∀ {A B : Option t.Vertex} (p : G.Walk A B), none ∉ p.support →
      ∀ {a b : t.Vertex}, A = some a → B = some b →
      |ℓ a - ℓ b| ≤ (p.length : ℤ) := by
  intro A B p
  induction p with
  | nil =>
    intro _hnone a b hA hB
    have hab : a = b := Option.some.inj (hA.symm.trans hB)
    subst hab
    simp
  | @cons A C B hadj p ih =>
    intro hnone a b hA hB
    subst hA
    have hCmem : C ∈ (SimpleGraph.Walk.cons hadj p).support := by
      rw [SimpleGraph.Walk.support_cons]
      exact List.mem_cons_of_mem _ p.start_mem_support
    have hCne : C ≠ none := by
      intro hC
      exact hnone (by simpa [hC] using hCmem)
    have htail_none : none ∉ p.support := by
      intro hmem
      exact hnone (by
        rw [SimpleGraph.Walk.support_cons]
        exact List.mem_cons_of_mem _ hmem)
    cases C with
    | none => exact False.elim (hCne rfl)
    | some c =>
      have hstep : |ℓ a - ℓ c| ≤ 1 := abs_label_diff_of_adj_some hG hadj
      have htail := ih htail_none (a := c) (b := b) rfl hB
      calc
        |ℓ a - ℓ b| = |(ℓ a - ℓ c) + (ℓ c - ℓ b)| := by ring_nf
        _ ≤ |ℓ a - ℓ c| + |ℓ c - ℓ b| := abs_add_le _ _
        _ ≤ 1 + (p.length : ℤ) := add_le_add hstep htail
        _ = ((SimpleGraph.Walk.cons hadj p).length : ℤ) := by
          rw [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
          omega

private theorem sideOf_ne_of_path_ancestor {t : PlaneTree} {x u w : t.Vertex}
    (hx : x.1 <+: u.1 ∨ x.1 <+: w.1)
    (hx' : ∀ y, y <+: u.1 → y <+: w.1 → y <+: x.1)
    (hu : u ≠ x) (hw : w ≠ x) :
    sideOf x u ≠ sideOf x w := by
  intro heq
  have hsu_ne : sideOf x u ≠ none := by
    rcases hx with hpu | hpw
    · intro h
      exact ((sideOf_eq_none_iff hu).mp h) hpu
    · intro hu_none
      have hw_none : sideOf x w = none := by
        rw [← heq]
        exact hu_none
      exact ((sideOf_eq_none_iff hw).mp hw_none) hpw
  cases hsu : sideOf x u with
  | none => exact hsu_ne hsu
  | some k =>
    have hsw : sideOf x w = some k := by
      rw [← heq]
      exact hsu
    obtain ⟨su, hsuval⟩ := (sideOf_eq_some_iff hu).mp hsu
    obtain ⟨sw, hswval⟩ := (sideOf_eq_some_iff hw).mp hsw
    have hpre_u : x.1 ++ [k] <+: u.1 :=
      ⟨su, by rw [hsuval]; simp [List.append_assoc]⟩
    have hpre_w : x.1 ++ [k] <+: w.1 :=
      ⟨sw, by rw [hswval]; simp [List.append_assoc]⟩
    have hpre_x := hx' (x.1 ++ [k]) hpre_u hpre_w
    have hlen := hpre_x.length_le
    have hxlen : (x.1 ++ [k]).length = x.1.length + 1 := by simp
    rw [hxlen] at hlen
    omega

private theorem target_labels_le {t : PlaneTree} {ℓ : t.Vertex → ℤ}
    (ht : 1 < t.size) {x a b : t.Vertex} (ha : a ≠ x) (hb : b ≠ x)
    (hside : sideOf x a ≠ sideOf x b) {i : ℕ} (hi : i < cornerCount t)
    (hai : a = cornerVertex t i) (hT : IsCornerTarget ℓ i (some b)) :
    ℓ a ≤ ℓ x ∧ ℓ b ≤ ℓ x := by
  rcases hT with ⟨m, _hm, hcm, hlabel, hmin⟩
  have hci : cornerVertex t (i % cornerCount t) = a := by
    rw [Nat.mod_eq_of_lt hi]
    exact hai.symm
  have hx_arc : ∃ k ≤ m, cornerVertex t ((i + k) % cornerCount t) = x := by
    by_contra hnone
    push Not at hnone
    have hs := sideOf_corner_arc_eq ht x m i hnone
    rw [hci, hcm] at hs
    exact hside hs
  obtain ⟨k, hkm, hck⟩ := hx_arc
  have hkpos : 0 < k := by
    by_contra hnot
    have hk0 : k = 0 := by omega
    rw [hk0, Nat.add_zero] at hck
    exact ha (hci.symm.trans hck)
  have hklt : k < m := by
    by_contra hnot
    have hk_eq : k = m := by omega
    have hcx : cornerVertex t ((i + m) % cornerCount t) = x := by
      rw [← hk_eq]
      exact hck
    exact hb (hcm.symm.trans hcx)
  have hLi : ℓ (cornerVertex t i) ≤ ℓ x := by
    simpa [hck] using hmin k hklt
  have hLa : ℓ a ≤ ℓ x := by
    rw [hai]
    exact hLi
  have hLb : ℓ b ≤ ℓ x := by
    rw [hlabel]
    omega
  exact ⟨hLa, hLb⟩

private theorem crossing_labels_le {t : PlaneTree} {ℓ : t.Vertex → ℤ}
    {G : SimpleGraph (Option t.Vertex)} (hG : IsCornerGraph ℓ G)
    (ht : 1 < t.size) {x a b : t.Vertex} (ha : a ≠ x) (hb : b ≠ x)
    (hside : sideOf x a ≠ sideOf x b) (hadj : G.Adj (some a) (some b)) :
    ℓ a ≤ ℓ x ∧ ℓ b ≤ ℓ x := by
  rw [hG] at hadj
  obtain ⟨i, hi, hdir⟩ := hadj
  rcases hdir with ⟨ha_eq, htarget⟩ | ⟨hb_eq, htarget⟩
  · have hai : a = cornerVertex t i := Option.some.inj ha_eq
    exact target_labels_le ht ha hb hside hi hai htarget
  · have hbi : b = cornerVertex t i := Option.some.inj hb_eq
    exact (target_labels_le ht hb ha hside.symm hi hbi htarget).symm

private theorem crossing_dart {t : PlaneTree} {G : SimpleGraph (Option t.Vertex)}
    {u w x : t.Vertex} (p : G.Walk (some u) (some w))
    (hnone : none ∉ p.support) (hxnot : some x ∉ p.support)
    (hsides : sideOf x u ≠ sideOf x w) :
    ∃ (a b : t.Vertex) (r : ℕ),
      r < p.length ∧ p.getVert r = some a ∧ p.getVert (r + 1) = some b ∧
        G.Adj (some a) (some b) ∧ sideOf x a ≠ sideOf x b ∧ a ≠ x ∧ b ≠ x := by
  let S : Set (Option t.Vertex) :=
    {v | ∃ a : t.Vertex, v = some a ∧ sideOf x a = sideOf x u}
  have huS : some u ∈ S := ⟨u, rfl, rfl⟩
  have hwS : some w ∉ S := by
    rintro ⟨a, hwa, hside⟩
    have haw : a = w := (Option.some.inj hwa).symm
    rw [haw] at hside
    exact hsides hside.symm
  obtain ⟨d, hdmem, hfstS, hsndS⟩ := p.exists_boundary_dart S huS hwS
  have hfmem : d.toProd.1 ∈ p.support := p.dart_fst_mem_support_of_mem_darts hdmem
  have hsmem : d.toProd.2 ∈ p.support := p.dart_snd_mem_support_of_mem_darts hdmem
  have hfne : d.toProd.1 ≠ none := by
    intro h
    exact hnone (by simpa [h] using hfmem)
  have hsne : d.toProd.2 ≠ none := by
    intro h
    exact hnone (by simpa [h] using hsmem)
  cases hf : d.toProd.1 with
  | none => exact False.elim (hfne hf)
  | some a =>
    have hax : a ≠ x := by
      intro hax
      exact hxnot (by simpa [hf, hax] using hfmem)
    cases hs : d.toProd.2 with
    | none => exact False.elim (hsne hs)
    | some b =>
      have hbx : b ≠ x := by
        intro hbx
        exact hxnot (by simpa [hs, hbx] using hsmem)
      have hside_ne : sideOf x a ≠ sideOf x b := by
        intro heq
        have hfst_side : sideOf x a = sideOf x u := by
          rcases hfstS with ⟨a', hva', hsa'⟩
          have haa' : a = a' := Option.some.inj (hf.symm.trans hva')
          rw [haa']
          exact hsa'
        have hb_side : sideOf x b = sideOf x u := by
          rw [← heq]
          exact hfst_side
        have hmemS : d.toProd.2 ∈ S := ⟨b, hs, hb_side⟩
        exact hsndS hmemS
      have hadj : G.Adj (some a) (some b) := by
        have h0 := d.adj
        rwa [hf, hs] at h0
      obtain ⟨r, hr, hrd⟩ := List.getElem_of_mem hdmem
      have hrlen : r < p.darts.length := hr
      have hdget := p.darts_getElem_eq_getVert r hrlen
      have hToProd : (p.getVert r, p.getVert (r + 1)) = d.toProd := by
        have hd_eq := hrd.symm.trans hdget
        have hprod := congrArg SimpleGraph.Dart.toProd hd_eq
        simpa [SimpleGraph.Dart.toProd] using hprod.symm
      have hvr : p.getVert r = some a := by
        have hfst := congrArg Prod.fst hToProd
        simpa [hf] using hfst
      have hvs : p.getVert (r + 1) = some b := by
        have hsnd := congrArg Prod.snd hToProd
        simpa [hs] using hsnd
      have hrp : r < p.length := by
        simpa [SimpleGraph.Walk.length_darts] using hrlen
      exact ⟨a, b, r, hrp, hvr, hvs, hadj, hside_ne, hax, hbx⟩

private theorem le_walk_length {t : PlaneTree} {ℓ : t.Vertex → ℤ}
    {G : SimpleGraph (Option t.Vertex)} (hG : IsCornerGraph ℓ G)
    (ht : 1 < t.size) {u w x : t.Vertex}
    (hx : x.1 <+: u.1 ∨ x.1 <+: w.1)
    (hx' : ∀ y, y <+: u.1 → y <+: w.1 → y <+: x.1)
    {z : t.Vertex} (hz : ∀ y, ℓ z ≤ ℓ y)
    (p : G.Walk (some u) (some w)) :
    ℓ u + ℓ w - 2 * ℓ x ≤ (p.length : ℤ) := by
  classical
  by_cases hnone : none ∈ p.support
  · let q1 := p.takeUntil none hnone
    let q2 := p.dropUntil none hnone
    have hsum : q1.length + q2.length = p.length := by
      have h_app := congrArg (fun q : G.Walk (some u) (some w) => q.length)
        (p.take_spec hnone)
      rwa [SimpleGraph.Walk.length_append] at h_app
    have hq1 : ℓ u - ℓ z + 1 ≤ (q1.length : ℤ) := by
      have hwalk := walk_label_diff hG hz q1
      have habs : |extendedLabel ℓ z (some u) - extendedLabel ℓ z none| =
          ℓ u - ℓ z + 1 := by
        simp only [extendedLabel]
        have hnonneg : 0 ≤ ℓ u - (ℓ z - 1) := by
          have := hz u
          omega
        rw [abs_of_nonneg hnonneg]
        omega
      rw [habs] at hwalk
      exact hwalk
    have hq2 : ℓ w - ℓ z + 1 ≤ (q2.length : ℤ) := by
      have hwalk := walk_label_diff hG hz q2
      have habs : |extendedLabel ℓ z none - extendedLabel ℓ z (some w)| =
          ℓ w - ℓ z + 1 := by
        simp only [extendedLabel]
        rw [abs_sub_comm]
        have hnonneg : 0 ≤ ℓ w - (ℓ z - 1) := by
          have := hz w
          omega
        rw [abs_of_nonneg hnonneg]
        omega
      rw [habs] at hwalk
      exact hwalk
    have hsumz : (q1.length : ℤ) + (q2.length : ℤ) = (p.length : ℤ) := by
      exact_mod_cast hsum
    have hzx : ℓ z ≤ ℓ x := hz x
    omega
  · by_cases hxmem : some x ∈ p.support
    · let q1 := p.takeUntil (some x) hxmem
      let q2 := p.dropUntil (some x) hxmem
      have hsum : q1.length + q2.length = p.length := by
        have h_app := congrArg (fun q : G.Walk (some u) (some w) => q.length)
          (p.take_spec hxmem)
        rwa [SimpleGraph.Walk.length_append] at h_app
      have hq1none : none ∉ q1.support := by
        intro hmem
        have hmem' : none ∈ (p.takeUntil (some x) hxmem).support := by simpa [q1] using hmem
        exact hnone (SimpleGraph.Walk.support_takeUntil_subset_support p hxmem hmem')
      have hq2none : none ∉ q2.support := by
        intro hmem
        have hmem' : none ∈ (p.dropUntil (some x) hxmem).support := by simpa [q2] using hmem
        exact hnone (SimpleGraph.Walk.support_dropUntil_subset_support p hxmem hmem')
      have h1 := walk_label_diff_of_avoid_none hG q1 hq1none (a := u) (b := x) rfl rfl
      have h2 := walk_label_diff_of_avoid_none hG q2 hq2none (a := x) (b := w) rfl rfl
      have h1' : ℓ u - ℓ x ≤ (q1.length : ℤ) :=
        le_trans (le_abs_self _) h1
      have h2abs : |ℓ w - ℓ x| ≤ (q2.length : ℤ) := by
        simpa [abs_sub_comm] using h2
      have h2' : ℓ w - ℓ x ≤ (q2.length : ℤ) :=
        le_trans (le_abs_self _) h2abs
      have hsumz : (q1.length : ℤ) + (q2.length : ℤ) = (p.length : ℤ) := by
        exact_mod_cast hsum
      omega
    · have hxnot : some x ∉ p.support := hxmem
      have hu_ne_x : u ≠ x := by
        intro h
        apply hxnot
        rw [← h]
        exact p.start_mem_support
      have hw_ne_x : w ≠ x := by
        intro h
        apply hxnot
        rw [← h]
        exact p.end_mem_support
      have hsides := sideOf_ne_of_path_ancestor hx hx' hu_ne_x hw_ne_x
      obtain ⟨a, b, r, hrp, hvr, hvs, hadj, hside_ab, ha, hb⟩ :=
        crossing_dart p hnone hxnot hsides
      have hcle := crossing_labels_le hG ht ha hb hside_ab hadj
      let p1 : G.Walk (some u) (some a) := (p.take r).copy rfl hvr
      let p2 : G.Walk (some b) (some w) := (p.drop (r + 1)).copy hvs rfl
      have hp1none : none ∉ p1.support := by
        intro hmem
        have hmem' : none ∈ (p.take r).support := by simpa [p1] using hmem
        rw [SimpleGraph.Walk.support_take] at hmem'
        exact hnone (List.mem_of_mem_take hmem')
      have hp2none : none ∉ p2.support := by
        intro hmem
        have hmem' : none ∈ (p.drop (r + 1)).support := by simpa [p2] using hmem
        rw [SimpleGraph.Walk.drop_support_eq_support_drop_min] at hmem'
        exact hnone (List.mem_of_mem_drop hmem')
      have h1 := walk_label_diff_of_avoid_none hG p1 hp1none (a := u) (b := a) rfl rfl
      have h2 := walk_label_diff_of_avoid_none hG p2 hp2none (a := b) (b := w) rfl rfl
      have h1' : ℓ u - ℓ a ≤ (p1.length : ℤ) := le_trans (le_abs_self _) h1
      have h2abs : |ℓ w - ℓ b| ≤ (p2.length : ℤ) := by
        simpa [abs_sub_comm] using h2
      have h2' : ℓ w - ℓ b ≤ (p2.length : ℤ) := le_trans (le_abs_self _) h2abs
      have hp1len : p1.length = r := by
        simp [p1, SimpleGraph.Walk.take_length]
        omega
      have hp2len : p2.length = p.length - (r + 1) := by
        simp [p2, SimpleGraph.Walk.drop_length]
      have hplen : (p1.length : ℤ) + 1 + (p2.length : ℤ) = (p.length : ℤ) := by
        rw [hp1len, hp2len]
        omega
      have hla : ℓ a ≤ ℓ x := hcle.1
      have hlb : ℓ b ≤ ℓ x := hcle.2
      omega

private theorem vertex_val_eq_nil_of_size_eq_one {t : PlaneTree} (ht : t.size = 1)
    (u : t.Vertex) : u.1 = [] := by
  have hmem : u.1 ∈ t.vertexContour := (mem_vertexContour_iff t u.1).mpr u.2
  have hlen : t.vertexContour.length = 1 := by
    simp [ht]
  obtain ⟨k, hk, hku⟩ := List.getElem_of_mem hmem
  have hk0 : k = 0 := by omega
  have hc0 : t.vertexContour[0]? = some [] := by
    have hopt := vertexContour_getElem?_cornerCount t
    have hzero : cornerCount t = 0 := by
      unfold cornerCount
      simp [ht]
    rwa [hzero] at hopt
  have hkopt : t.vertexContour[k]? = some u.1 := by
    rw [List.getElem?_eq_getElem hk, hku]
  have h0opt : t.vertexContour[0]? = some u.1 := by
    rw [← hk0]
    exact hkopt
  exact Option.some.inj (h0opt.symm.trans hc0)

namespace IsCornerGraph

variable {t : PlaneTree} {ℓ : t.Vertex → ℤ} {G : SimpleGraph (Option t.Vertex)}

/-- **Distances to the extra vertex** are the labels, shifted so that the least one is `1`. -/
theorem dist_none (hG : IsCornerGraph ℓ G)
    (hℓ : ∀ (u : List ℕ) (i : ℕ) (h : t.IsVertex (u ++ [i])),
      |ℓ ⟨u ++ [i], h⟩ - ℓ ⟨u, h.prefix⟩| ≤ 1)
    (ht : 1 < t.size) {w : t.Vertex} (hw : ∀ x, ℓ w ≤ ℓ x) (u : t.Vertex) :
    (G.dist (some u) none : ℤ) = ℓ u - ℓ w + 1 :=
  dist_none_aux hG hℓ ht hw u

/-- **Upper bound for the distances between corners.** If all labels are at least `m` between
the corners `i ≤ j`, or on the complementary arc, then the distance of their vertices is at most
the sum of their labels minus `2 m`, plus `2`. -/
theorem dist_cornerVertex_le (hG : IsCornerGraph ℓ G)
    (hℓ : ∀ (u : List ℕ) (i : ℕ) (h : t.IsVertex (u ++ [i])),
      |ℓ ⟨u ++ [i], h⟩ - ℓ ⟨u, h.prefix⟩| ≤ 1)
    {i j : ℕ} (hij : i ≤ j) (hj : j < 2 * (t.size - 1)) {m : ℤ}
    (hm : (∀ k, i ≤ k → k ≤ j → m ≤ ℓ (cornerVertex t k)) ∨
      ∀ k < 2 * (t.size - 1), k ≤ i ∨ j ≤ k → m ≤ ℓ (cornerVertex t k)) :
    (G.dist (some (cornerVertex t i)) (some (cornerVertex t j)) : ℤ) ≤
      ℓ (cornerVertex t i) + ℓ (cornerVertex t j) - 2 * m + 2 :=
  dist_cornerVertex_le_aux hG hℓ hij hj hm

/-- **Cactus bound.** For every vertex `x` on the path of the tree from `u` to `w`, the
distance is at least the sum of the labels of `u` and `w` minus twice that of `x`. -/
theorem le_dist (hG : IsCornerGraph ℓ G)
    (hℓ : ∀ (u : List ℕ) (i : ℕ) (h : t.IsVertex (u ++ [i])),
      |ℓ ⟨u ++ [i], h⟩ - ℓ ⟨u, h.prefix⟩| ≤ 1)
    {u w x : t.Vertex} (hx : x.1 <+: u.1 ∨ x.1 <+: w.1)
    (hx' : ∀ y, y <+: u.1 → y <+: w.1 → y <+: x.1) :
    ℓ u + ℓ w - 2 * ℓ x ≤ (G.dist (some u) (some w) : ℤ) := by
  by_cases ht1 : t.size = 1
  · have hu0 := vertex_val_eq_nil_of_size_eq_one ht1 u
    have hw0 := vertex_val_eq_nil_of_size_eq_one ht1 w
    have hx0 := vertex_val_eq_nil_of_size_eq_one ht1 x
    have hux : u = x := Subtype.ext (hu0.trans hx0.symm)
    have hwx : w = x := Subtype.ext (hw0.trans hx0.symm)
    rw [hux, hwx]
    have hnonneg : (0 : ℤ) ≤ (G.dist (some x) (some x) : ℤ) := by
      exact_mod_cast Nat.zero_le _
    omega
  · have ht : 1 < t.size := by
      have hp := size_pos t
      omega
    have hconn := connected_of_one_lt_size hG hℓ ht
    obtain ⟨z, hz⟩ := exists_min_label ht ℓ
    obtain ⟨p, hp⟩ := (hconn (some u) (some w)).exists_walk_length_eq_dist
    have hwalk := le_walk_length hG ht hx hx' hz p
    rw [hp] at hwalk
    exact hwalk

end IsCornerGraph

end BrownianMap

/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Quadrangulations.CornerGraph
public import BrownianMap.Quadrangulations.PlaneCoding
public import BrownianMap.Quadrangulations.Reroot
public import BrownianMap.Quadrangulations.FirstHit
public import BrownianMap.Quadrangulations.DistanceTable
public import BrownianMap.Quadrangulations.RootedLaw
public import BrownianMap.Snake.ScaledCode

/-!
# The corner graph of a labelled plane tree and its distance table

The corner graph of a labelled plane tree is the graph drawn from its corners by the
Cori--Vauquelin--Schaeffer construction, on the tree vertices and an extra vertex `none`.
The heights, labels and distances of the corners form a distance table, and uniform limits of
rescaled trees with their distances are limits of distance tables.
-/

@[expose] public section

open BGW BGW.PlaneTree
open scoped unitInterval

namespace BrownianMap

/-- The graph drawn from the corners of a labelled plane tree, on its vertices and an extra
vertex `none`. -/
def cornerGraph (t : PlaneTree) (ℓ : t.Vertex → ℤ) : SimpleGraph (Option t.Vertex) where
  Adj a b :=
    ∃ i < 2 * (t.size - 1),
      (a = some (cornerVertex t i) ∧ IsCornerTarget ℓ i b) ∨
        (b = some (cornerVertex t i) ∧ IsCornerTarget ℓ i a)
  symm := ⟨by
    intro a b h
    rcases h with ⟨i, hi, h | h⟩
    · exact ⟨i, hi, Or.inr h⟩
    · exact ⟨i, hi, Or.inl h⟩⟩
  loopless := ⟨by
    intro a h
    rcases h with ⟨i, hi, ⟨rfl, ht⟩ | ⟨rfl, ht⟩⟩
    · simp only [IsCornerTarget] at ht
      obtain ⟨m, _, _, hlabel, _⟩ := ht
      omega
    · simp only [IsCornerTarget] at ht
      obtain ⟨m, _, _, hlabel, _⟩ := ht
      omega⟩

/-- `cornerGraph t ℓ` has precisely the edges drawn from the corners of `t`. -/
theorem isCornerGraph_cornerGraph (t : PlaneTree) (ℓ : t.Vertex → ℤ) :
    IsCornerGraph ℓ (cornerGraph t ℓ) := by
  intro a b
  exact Iff.rfl

namespace IncrementTree

/-- The labels of the vertices of the plane tree of a tree with increments, with label `0` at the
root. -/
def vertexLabel (T : IncrementTree) (u : T.plane.Vertex) : ℤ := T.labelAt 0 u.1

private theorem cornerVertex_val_getElem {t : PlaneTree} {i : ℕ}
    (hi : i < t.vertexContour.length) :
    (cornerVertex t i).1 = t.vertexContour[i] := by
  simp [cornerVertex, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

/-- The label of the vertex at the corner `i` is the number `i` of the list of the labels along
the contour. -/
theorem vertexLabel_cornerVertex (T : IncrementTree) (i : ℕ) :
    T.vertexLabel (cornerVertex T.plane i) = (T.contourLabels 0).getD i 0 := by
  change T.labelAt 0 (T.plane.vertexContour.getD i []) = (T.contourLabels 0).getD i 0
  calc T.labelAt 0 (T.plane.vertexContour.getD i [])
      = (T.plane.vertexContour.map (T.labelAt 0)).getD i (T.labelAt 0 []) := by
        rw [List.getD_map]
    _ = (T.plane.vertexContour.map (T.labelAt 0)).getD i 0 := by
        rw [labelAt_nil]
    _ = (T.contourLabels 0).getD i 0 := by
        rw [map_labelAt_vertexContour]

/-- The distance of the vertices at the corners `i` and `j`, in the graph drawn from the corners. -/
noncomputable def mapDist (T : IncrementTree) (i j : ℕ) : ℕ :=
  (cornerGraph T.plane T.vertexLabel).dist
    (some (cornerVertex T.plane i)) (some (cornerVertex T.plane j))

private theorem cornerVertex_plane_numNodes (T : IncrementTree) :
    cornerVertex T.plane (2 * T.numNodes) = ⟨[], isVertex_nil T.plane⟩ := by
  have hsize : T.plane.size = T.numNodes + 1 := size_plane T
  have h : 2 * T.numNodes = 2 * (T.plane.size - 1) := by omega
  rw [h]
  exact cornerVertex_cornerCount T.plane

private theorem height_zero (T : IncrementTree) :
    (T.contourHeights 0).getD 0 0 = 0 := by
  cases T <;> simp [contourHeights]

private theorem height_last (T : IncrementTree) :
    (T.contourHeights 0).getD (2 * T.numNodes) 0 = 0 := by
  have hlen := length_contourHeights T 0
  have hlast : (T.contourHeights 0).getLast? = some 0 := by
    rw [← contour_plane]
    exact getLast?_contour T.plane
  have hidx : 2 * T.numNodes = (T.contourHeights 0).length - 1 := by omega
  rw [List.getD_eq_getElem?_getD, hidx, ← List.getLast?_eq_getElem?]
  simp [hlast]

private theorem height_step (T : IncrementTree) (i : ℕ) (hi : i < 2 * T.numNodes) :
    |(((T.contourHeights 0).getD (i + 1) 0 : ℕ) : ℤ) -
      (((T.contourHeights 0).getD i 0 : ℕ) : ℤ)| = 1 := by
  set L := T.contourHeights 0 with hL
  have hlen : L.length = 2 * T.numNodes + 1 := by rw [hL]; exact length_contourHeights T 0
  have hchain : L.IsChain (fun a b : ℕ => a + 1 = b ∨ b + 1 = a) := by
    rw [hL, ← contour_plane]
    exact isChain_contour T.plane
  have hrel := (List.isChain_iff_getElem.mp hchain) i (by omega)
  have hdi : L.getD i 0 = L[i] := List.getD_eq_getElem (d := 0) (l := L) (by omega)
  have hdi1 : L.getD (i + 1) 0 = L[i + 1] := List.getD_eq_getElem (d := 0) (l := L) (by omega)
  rw [hdi, hdi1]
  rcases hrel with h | h
  · have hcast : ((L[i + 1] : ℕ) : ℤ) - ((L[i] : ℕ) : ℤ) = 1 := by omega
    rw [hcast]
    norm_num
  · have hcast : ((L[i + 1] : ℕ) : ℤ) - ((L[i] : ℕ) : ℤ) = -1 := by omega
    rw [hcast]
    norm_num

private theorem exists_append_singleton_of_graphDist_eq_one {u v : List ℕ}
    (h : graphDist u v = 1) :
    (∃ c j, u = c ++ [j] ∧ v = c) ∨ (∃ c j, v = c ++ [j] ∧ u = c) := by
  obtain ⟨s, hs⟩ := lca_prefix_left u v
  obtain ⟨t, ht⟩ := lca_prefix_right u v
  have hsum : s.length + t.length = 1 := by
    have hl := congrArg List.length hs
    have hr := congrArg List.length ht
    simp only [List.length_append] at hl hr
    unfold graphDist at h
    omega
  have hu : u = lca u v ++ s := hs.symm
  have hv : v = lca u v ++ t := ht.symm
  rcases (show s.length = 0 ∨ s.length = 1 by omega) with hs0 | hs1
  · have ht1 : t.length = 1 := by omega
    obtain ⟨j, ht'⟩ := List.length_eq_one_iff.mp ht1
    have hs' : s = [] := List.length_eq_zero_iff.mp hs0
    right
    refine ⟨lca u v, j, ?_, ?_⟩
    · calc v = lca u v ++ t := hv
        _ = lca u v ++ [j] := by rw [ht']
    · calc u = lca u v ++ s := hu
        _ = lca u v := by rw [hs', List.append_nil]
  · have ht0 : t.length = 0 := by omega
    have ht' : t = [] := List.length_eq_zero_iff.mp ht0
    obtain ⟨j, hs'⟩ := List.length_eq_one_iff.mp hs1
    left
    refine ⟨lca u v, j, ?_, ?_⟩
    · calc u = lca u v ++ s := hu
        _ = lca u v ++ [j] := by rw [hs']
    · calc v = lca u v ++ t := hv
        _ = lca u v := by rw [ht', List.append_nil]

private theorem label_step (T : IncrementTree) (i : ℕ) (hi : i < 2 * T.numNodes) :
    |(T.contourLabels 0).getD (i + 1) 0 - (T.contourLabels 0).getD i 0| ≤ 1 := by
  set L := T.plane.vertexContour with hL
  have hlen : L.length = 2 * T.numNodes + 1 := by
    rw [hL, length_vertexContour, size_plane]
    omega
  have hiL : i < L.length := by omega
  have hi1L : i + 1 < L.length := by omega
  rw [← vertexLabel_cornerVertex T i, ← vertexLabel_cornerVertex T (i + 1)]
  change |T.labelAt 0 (cornerVertex T.plane (i + 1)).1 -
      T.labelAt 0 (cornerVertex T.plane i).1| ≤ 1
  rw [cornerVertex_val_getElem hi1L, cornerVertex_val_getElem hiL]
  have hchain : L.IsChain (fun u v => graphDist u v = 1) := by
    rw [hL]
    exact isChain_vertexContour T.plane
  have hgd : graphDist L[i] L[i + 1] = 1 :=
    (List.isChain_iff_getElem.mp hchain) i (by omega)
  rcases exists_append_singleton_of_graphDist_eq_one hgd with
    ⟨c, j, hci, hc⟩ | ⟨c, j, hc1i, hc⟩
  · rw [hc, hci]
    have hmem : c ++ [j] ∈ L := by
      rw [← hci]
      exact List.getElem_mem _
    have hver : T.plane.IsVertex (c ++ [j]) := (mem_vertexContour_iff T.plane _).mp hmem
    rw [abs_sub_comm]
    exact abs_labelAt_sub_le T 0 c j hver
  · rw [hc, hc1i]
    have hmem : c ++ [j] ∈ L := by
      rw [← hc1i]
      exact List.getElem_mem _
    have hver : T.plane.IsVertex (c ++ [j]) := (mem_vertexContour_iff T.plane _).mp hmem
    exact abs_labelAt_sub_le T 0 c j hver

private theorem abs_vertexLabel_step (T : IncrementTree) (u : List ℕ) (i : ℕ)
    (h : T.plane.IsVertex (u ++ [i])) :
    |T.vertexLabel ⟨u ++ [i], h⟩ - T.vertexLabel ⟨u, h.prefix⟩| ≤ 1 := by
  simpa only [vertexLabel] using abs_labelAt_sub_le T 0 u i h

private theorem exists_min_vertexLabel (T : IncrementTree) :
    ∃ w : T.plane.Vertex, ∀ x, T.vertexLabel w ≤ T.vertexLabel x := by
  classical
  have hne : (Finset.univ : Finset T.plane.Vertex).Nonempty :=
    ⟨⟨[], isVertex_nil T.plane⟩, Finset.mem_univ _⟩
  obtain ⟨w, -, hw⟩ := Finset.exists_min_image (Finset.univ : Finset T.plane.Vertex)
    T.vertexLabel hne
  exact ⟨w, fun x => hw x (Finset.mem_univ x)⟩

private theorem connected_cornerGraph (T : IncrementTree) (hn : 0 < T.numNodes) :
    (cornerGraph T.plane T.vertexLabel).Connected := by
  set G := cornerGraph T.plane T.vertexLabel with hGdef
  have hG : IsCornerGraph T.vertexLabel G := isCornerGraph_cornerGraph T.plane T.vertexLabel
  have ht : 1 < T.plane.size := by
    rw [size_plane]
    omega
  obtain ⟨w, hw⟩ := exists_min_vertexLabel T
  have hreach : ∀ u : T.plane.Vertex, G.Reachable (some u) none := by
    intro u
    have hdn : (G.dist (some u) none : ℤ) = T.vertexLabel u - T.vertexLabel w + 1 :=
      IsCornerGraph.dist_none hG (abs_vertexLabel_step T) ht hw u
    have hpos : 0 < G.dist (some u) none := by
      have hz : (0 : ℤ) < (G.dist (some u) none : ℤ) := by
        linarith [hw u]
      exact_mod_cast hz
    exact SimpleGraph.Reachable.of_dist_ne_zero (Nat.ne_of_gt hpos)
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨none, fun x => ?_⟩
  cases x with
  | none => exact SimpleGraph.Reachable.refl none
  | some v => exact (hreach v).symm

private theorem getD_contourHeights_eq_length (T : IncrementTree) {k : ℕ}
    (hk : k < T.plane.vertexContour.length) :
    (T.contourHeights 0).getD k 0 = (T.plane.vertexContour[k]).length := by
  have hlen : T.plane.vertexContour.length = 2 * T.numNodes + 1 := by
    rw [length_vertexContour, size_plane]
    omega
  have hopt : T.plane.vertexContour[k]? = some T.plane.vertexContour[k] :=
    List.getElem?_eq_getElem hk
  rw [← contour_plane, List.getD_eq_getElem?_getD, ← map_length_vertexContour,
    List.getElem?_map, hopt]
  rfl

private theorem cornerVertex_eq_of_height_eq (T : IncrementTree) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ 2 * T.numNodes)
    (hH : (T.contourHeights 0).getD i 0 = (T.contourHeights 0).getD j 0)
    (hmin : ∀ k, i ≤ k → k ≤ j →
      (T.contourHeights 0).getD i 0 ≤ (T.contourHeights 0).getD k 0) :
    cornerVertex T.plane i = cornerVertex T.plane j := by
  set L := T.plane.vertexContour with hL
  have hlen : L.length = 2 * T.numNodes + 1 := by
    rw [hL, length_vertexContour, size_plane]
    omega
  have hiL : i < L.length := by omega
  have hjL : j < L.length := by omega
  let u := L[i]
  let v := L[j]
  have ha : L[i]? = some u := List.getElem?_eq_getElem hiL
  have hb : L[j]? = some v := List.getElem?_eq_getElem hjL
  obtain ⟨k, hik, hkj, hk⟩ :=
    lca_visit_between_contour_visits (t := T.plane) ha hb
  have hik' : i ≤ k := by simpa [min_eq_left hij] using hik
  have hkj' : k ≤ j := by simpa [max_eq_right hij] using hkj
  have hkL : k < L.length := by omega
  have hkval : L[k] = lca u v := by
    have hopt : L[k]? = some (lca u v) := hk
    rw [List.getElem?_eq_getElem hkL] at hopt
    exact Option.some.inj hopt
  have hHi : (T.contourHeights 0).getD i 0 = u.length := by
    rw [getD_contourHeights_eq_length T hiL]
  have hHj : (T.contourHeights 0).getD j 0 = v.length := by
    rw [getD_contourHeights_eq_length T hjL]
  have hHk : (T.contourHeights 0).getD k 0 = (lca u v).length := by
    rw [getD_contourHeights_eq_length T hkL, hkval]
  have hle1 : (lca u v).length ≤ u.length := (lca_prefix_left u v).length_le
  have hle2 : u.length ≤ (lca u v).length := by
    have h := hmin k hik' hkj'
    rw [hHi, hHk] at h
    exact h
  have hlca : lca u v = u := (lca_prefix_left u v).eq_of_length (by omega)
  have huvi : u <+: v := by
    rw [← hlca]
    exact lca_prefix_right u v
  have huvlen : u.length = v.length := by
    rw [← hHi, ← hHj, hH]
  have huv : u = v := huvi.eq_of_length (by omega)
  apply Subtype.ext
  change (cornerVertex T.plane i).1 = (cornerVertex T.plane j).1
  rw [cornerVertex_val_getElem hiL, cornerVertex_val_getElem hjL]
  exact huv

private theorem cornerVertex_eq_root_of_size_eq_one {t : PlaneTree} (ht : t.size = 1) (i : ℕ) :
    cornerVertex t i = ⟨[], isVertex_nil t⟩ := by
  apply Subtype.ext
  change t.vertexContour.getD i [] = []
  by_cases hi : i < t.vertexContour.length
  · have hi0 : i = 0 := by
      rw [length_vertexContour, ht] at hi
      omega
    subst hi0
    exact congrArg Subtype.val (cornerVertex_zero t)
  · rw [List.getD_eq_default (l := t.vertexContour) (d := []) (by omega)]

private theorem dist_eq_zero (T : IncrementTree) (i j : ℕ) (hij : i ≤ j)
    (hj : j ≤ 2 * T.numNodes)
    (hH : (T.contourHeights 0).getD i 0 = (T.contourHeights 0).getD j 0)
    (hmin : ∀ k, i ≤ k → k ≤ j →
      (T.contourHeights 0).getD i 0 ≤ (T.contourHeights 0).getD k 0) :
    T.mapDist i j = 0 := by
  have hc := cornerVertex_eq_of_height_eq T hij hj hH hmin
  simp [mapDist, hc]

private theorem dist_triangle (T : IncrementTree) (i j k : ℕ) :
    T.mapDist i k ≤ T.mapDist i j + T.mapDist j k := by
  by_cases hn : T.numNodes = 0
  · have hsize : T.plane.size = 1 := by rw [size_plane, hn]
    have hall : ∀ i, cornerVertex T.plane i = ⟨[], isVertex_nil T.plane⟩ :=
      cornerVertex_eq_root_of_size_eq_one hsize
    simp [mapDist, hall]
  · have hnpos : 0 < T.numNodes := Nat.pos_of_ne_zero hn
    have hconn := connected_cornerGraph T hnpos
    exact hconn.dist_triangle

private theorem exists_cornerVertex_eq (t : PlaneTree) (u : t.Vertex) :
    ∃ k < t.vertexContour.length, cornerVertex t k = u := by
  have hmem : u.1 ∈ t.vertexContour := (mem_vertexContour_iff t u.1).mpr u.2
  obtain ⟨k, hk, hku⟩ := List.getElem_of_mem hmem
  refine ⟨k, hk, ?_⟩
  apply Subtype.ext
  rw [cornerVertex_val_getElem hk, hku]

private theorem exists_between (T : IncrementTree) (i j r : ℕ)
    (hi : i ≤ 2 * T.numNodes) (hj : j ≤ 2 * T.numNodes)
    (hr : r ≤ T.mapDist i j) :
    ∃ k ≤ 2 * T.numNodes, T.mapDist i k + T.mapDist k j = T.mapDist i j ∧
      r ≤ T.mapDist i k ∧ T.mapDist i k ≤ r + 1 := by
  by_cases hn : T.numNodes = 0
  · have hsize : T.plane.size = 1 := by rw [size_plane, hn]
    have hall : ∀ i, cornerVertex T.plane i = ⟨[], isVertex_nil T.plane⟩ :=
      cornerVertex_eq_root_of_size_eq_one hsize
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    have hr0 : r = 0 := by
      subst hi0
      subst hj0
      simp [mapDist, hall] at hr
      omega
    refine ⟨0, by omega, ?_, ?_, ?_⟩
    · simp [mapDist, hall]
    · simp [mapDist, hall, hr0]
    · simp [mapDist, hall]
  · have hnpos : 0 < T.numNodes := Nat.pos_of_ne_zero hn
    have hconn := connected_cornerGraph T hnpos
    set G := cornerGraph T.plane T.vertexLabel with hGdef
    let a := some (cornerVertex T.plane i)
    let b := some (cornerVertex T.plane j)
    have hdist : G.dist a b = T.mapDist i j := rfl
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist a b
    have hplen : p.length = T.mapDist i j := by
      rw [hp]
      exact hdist.symm
    have hsplit (q : ℕ) (hq : q ≤ p.length) :
        G.dist a (p.getVert q) = q ∧ G.dist (p.getVert q) b = p.length - q := by
      have hle1 : G.dist a (p.getVert q) ≤ q := by
        have hlen_take : (p.take q).length = q := by
          rw [SimpleGraph.Walk.take_length, Nat.min_eq_left hq]
        calc G.dist a (p.getVert q) ≤ (p.take q).length := SimpleGraph.dist_le (p.take q)
          _ = q := hlen_take
      have hle2 : G.dist (p.getVert q) b ≤ p.length - q := by
        calc G.dist (p.getVert q) b ≤ (p.drop q).length := SimpleGraph.dist_le (p.drop q)
          _ = p.length - q := SimpleGraph.Walk.drop_length p q
      have htri : G.dist a b ≤ G.dist a (p.getVert q) + G.dist (p.getVert q) b :=
        hconn.dist_triangle
      rw [← hp] at htri
      omega
    have hr_le : r ≤ p.length := by omega
    cases hv : p.getVert r with
    | some u =>
      obtain ⟨k, hkL, hk⟩ := exists_cornerVertex_eq T.plane u
      have hk_le : k ≤ 2 * T.numNodes := by
        rw [length_vertexContour, size_plane] at hkL
        omega
      have hq := hsplit r hr_le
      have hvs : G.dist a (some u) = r := by
        rw [← hv]
        exact hq.1
      have hvs2 : G.dist (some u) b = p.length - r := by
        rw [← hv]
        exact hq.2
      have hik : T.mapDist i k = r := by
        unfold mapDist
        rw [hk]
        exact hvs
      have hkj : T.mapDist k j = p.length - r := by
        unfold mapDist
        rw [hk]
        exact hvs2
      refine ⟨k, hk_le, ?_, ?_, ?_⟩
      · rw [hik, hkj, hplen]
        omega
      · rw [hik]
      · rw [hik]
        omega
    | none =>
      have hr_lt : r < p.length := by
        by_contra hge
        have hle : p.length ≤ r := by omega
        have hvr : p.getVert r = b := p.getVert_of_length_le hle
        rw [hvr] at hv
        simp at hv
      have hr1_le : r + 1 ≤ p.length := by omega
      have hnext : p.getVert (r + 1) ≠ none := by
        intro h1
        have hadj : G.Adj (p.getVert r) (p.getVert (r + 1)) :=
          p.adj_getVert_succ hr_lt
        rw [hv, h1] at hadj
        exact G.loopless.irrefl none hadj
      cases h1 : p.getVert (r + 1) with
      | none => exact absurd h1 hnext
      | some u =>
        obtain ⟨k, hkL, hk⟩ := exists_cornerVertex_eq T.plane u
        have hk_le : k ≤ 2 * T.numNodes := by
          rw [length_vertexContour, size_plane] at hkL
          omega
        have hq := hsplit (r + 1) hr1_le
        have hvs : G.dist a (some u) = r + 1 := by
          rw [← h1]
          exact hq.1
        have hvs2 : G.dist (some u) b = p.length - (r + 1) := by
          rw [← h1]
          exact hq.2
        have hik : T.mapDist i k = r + 1 := by
          unfold mapDist
          rw [hk]
          exact hvs
        have hkj : T.mapDist k j = p.length - (r + 1) := by
          unfold mapDist
          rw [hk]
          exact hvs2
        refine ⟨k, hk_le, ?_, ?_, ?_⟩
        · rw [hik, hkj, hplen]
          omega
        · rw [hik]
          omega
        · rw [hik]

private theorem abs_sub_le (T : IncrementTree) (i j : ℕ) :
    |(T.contourLabels 0).getD i 0 - (T.contourLabels 0).getD j 0| ≤ T.mapDist i j := by
  by_cases hn : T.numNodes = 0
  · have hsize : T.plane.size = 1 := by rw [size_plane, hn]
    have hall : ∀ i, cornerVertex T.plane i = ⟨[], isVertex_nil T.plane⟩ :=
      cornerVertex_eq_root_of_size_eq_one hsize
    have hlab : T.vertexLabel ⟨[], isVertex_nil T.plane⟩ = 0 := by
      unfold vertexLabel
      exact labelAt_nil T 0
    have hli : (T.contourLabels 0).getD i 0 = 0 := by
      rw [← vertexLabel_cornerVertex T i, hall i, hlab]
    have hlj : (T.contourLabels 0).getD j 0 = 0 := by
      rw [← vertexLabel_cornerVertex T j, hall j, hlab]
    have hm : T.mapDist i j = 0 := by
      simp [mapDist, hall]
    rw [hli, hlj, hm]
    simp
  · have hnpos : 0 < T.numNodes := Nat.pos_of_ne_zero hn
    have hconn := connected_cornerGraph T hnpos
    set G := cornerGraph T.plane T.vertexLabel with hGdef
    have hG : IsCornerGraph T.vertexLabel G :=
      isCornerGraph_cornerGraph T.plane T.vertexLabel
    have ht : 1 < T.plane.size := by
      rw [size_plane]
      omega
    obtain ⟨w, hw⟩ := exists_min_vertexLabel T
    let a := some (cornerVertex T.plane i)
    let b := some (cornerVertex T.plane j)
    have hda : (G.dist a none : ℤ) =
        T.vertexLabel (cornerVertex T.plane i) - T.vertexLabel w + 1 :=
      IsCornerGraph.dist_none hG (abs_vertexLabel_step T) ht hw (cornerVertex T.plane i)
    have hdb : (G.dist b none : ℤ) =
        T.vertexLabel (cornerVertex T.plane j) - T.vertexLabel w + 1 :=
      IsCornerGraph.dist_none hG (abs_vertexLabel_step T) ht hw (cornerVertex T.plane j)
    have hdiff : (G.dist a none : ℤ) - (G.dist b none : ℤ) =
        T.vertexLabel (cornerVertex T.plane i) - T.vertexLabel (cornerVertex T.plane j) := by
      rw [hda, hdb]
      ring
    have htri : |(G.dist a none : ℤ) - (G.dist b none : ℤ)| ≤ (G.dist a b : ℤ) := by
      have h1 : G.dist a none ≤ G.dist a b + G.dist b none := hconn.dist_triangle
      have h2 : G.dist b none ≤ G.dist b a + G.dist a none := hconn.dist_triangle
      rw [SimpleGraph.dist_comm (G := G) (u := b) (v := a)] at h2
      rw [abs_le]
      constructor <;> omega
    rw [← vertexLabel_cornerVertex T i, ← vertexLabel_cornerVertex T j]
    calc |T.vertexLabel (cornerVertex T.plane i) -
          T.vertexLabel (cornerVertex T.plane j)|
        = |(G.dist a none : ℤ) - (G.dist b none : ℤ)| := by rw [hdiff]
      _ ≤ (G.dist a b : ℤ) := htri
      _ = (T.mapDist i j : ℤ) := rfl

private theorem cornerVertex_le_of_height_min (T : IncrementTree) {i m : ℕ}
    (him : i ≤ m) (hm : m ≤ 2 * T.numNodes)
    (hmin : ∀ k, i ≤ k → k ≤ m →
      (T.contourHeights 0).getD m 0 ≤ (T.contourHeights 0).getD k 0) :
    (cornerVertex T.plane m).1 <+: (cornerVertex T.plane i).1 := by
  set L := T.plane.vertexContour with hL
  have hlen : L.length = 2 * T.numNodes + 1 := by
    rw [hL, length_vertexContour, size_plane]
    omega
  have hiL : i < L.length := by omega
  have hmL : m < L.length := by omega
  let u := L[i]
  let x := L[m]
  have ha : L[i]? = some u := List.getElem?_eq_getElem hiL
  have hb : L[m]? = some x := List.getElem?_eq_getElem hmL
  obtain ⟨k, hik, hkm, hk⟩ :=
    lca_visit_between_contour_visits (t := T.plane) ha hb
  have hik' : i ≤ k := by simpa [min_eq_left him] using hik
  have hkm' : k ≤ m := by simpa [max_eq_right him] using hkm
  have hkL : k < L.length := by omega
  have hkval : L[k] = lca u x := by
    have hopt : L[k]? = some (lca u x) := hk
    rw [List.getElem?_eq_getElem hkL] at hopt
    exact Option.some.inj hopt
  have hHm : (T.contourHeights 0).getD m 0 = x.length := by
    rw [getD_contourHeights_eq_length T hmL]
  have hHk : (T.contourHeights 0).getD k 0 = (lca u x).length := by
    rw [getD_contourHeights_eq_length T hkL, hkval]
  have hle1 : (lca u x).length ≤ x.length := (lca_prefix_right u x).length_le
  have hle2 : x.length ≤ (lca u x).length := by
    have h := hmin k hik' hkm'
    rw [hHm, hHk] at h
    exact h
  have hlca : lca u x = x := (lca_prefix_right u x).eq_of_length (by omega)
  have hxu : x <+: u := by
    rw [← hlca]
    exact lca_prefix_left u x
  rw [cornerVertex_val_getElem hmL, cornerVertex_val_getElem hiL]
  exact hxu

private theorem cornerVertex_prefix_of_height_min_left (T : IncrementTree) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ 2 * T.numNodes)
    (hmin : ∀ k, i ≤ k → k ≤ j →
      (T.contourHeights 0).getD i 0 ≤ (T.contourHeights 0).getD k 0) :
    (cornerVertex T.plane i).1 <+: (cornerVertex T.plane j).1 := by
  set L := T.plane.vertexContour with hL
  have hlen : L.length = 2 * T.numNodes + 1 := by
    rw [hL, length_vertexContour, size_plane]
    omega
  have hiL : i < L.length := by omega
  have hjL : j < L.length := by omega
  let u := L[i]
  let v := L[j]
  have ha : L[i]? = some u := List.getElem?_eq_getElem hiL
  have hb : L[j]? = some v := List.getElem?_eq_getElem hjL
  obtain ⟨k, hik, hkj, hk⟩ :=
    lca_visit_between_contour_visits (t := T.plane) ha hb
  have hik' : i ≤ k := by simpa [min_eq_left hij] using hik
  have hkj' : k ≤ j := by simpa [max_eq_right hij] using hkj
  have hkL : k < L.length := by omega
  have hkval : L[k] = lca u v := by
    have hopt : L[k]? = some (lca u v) := hk
    rw [List.getElem?_eq_getElem hkL] at hopt
    exact Option.some.inj hopt
  have hHi : (T.contourHeights 0).getD i 0 = u.length := by
    rw [getD_contourHeights_eq_length T hiL]
  have hHk : (T.contourHeights 0).getD k 0 = (lca u v).length := by
    rw [getD_contourHeights_eq_length T hkL, hkval]
  have hle1 : u.length ≤ (lca u v).length := by
    have h := hmin k hik' hkj'
    rw [hHi, hHk] at h
    exact h
  have hle2 : (lca u v).length ≤ u.length := (lca_prefix_left u v).length_le
  have hlca : lca u v = u := (lca_prefix_left u v).eq_of_length (by omega)
  have huv : u <+: v := by
    rw [← hlca]
    exact lca_prefix_right u v
  rw [cornerVertex_val_getElem hiL, cornerVertex_val_getElem hjL]
  exact huv

private theorem lca_cornerVertex_prefix_between (T : IncrementTree) {i m j : ℕ}
    (him : i ≤ m) (hmj : m ≤ j) (hj : j ≤ 2 * T.numNodes) :
    lca (cornerVertex T.plane i).1 (cornerVertex T.plane j).1 <+:
      (cornerVertex T.plane m).1 := by
  set L := T.plane.vertexContour with hL
  have hlen : L.length = 2 * T.numNodes + 1 := by
    rw [hL, length_vertexContour, size_plane]
    omega
  have hiL : i < L.length := by omega
  have hmL : m < L.length := by omega
  have hjL : j < L.length := by omega
  have ha : L[i]? = some (cornerVertex T.plane i).1 := by
    rw [cornerVertex_val_getElem hiL]
    exact List.getElem?_eq_getElem hiL
  have hb : L[j]? = some (cornerVertex T.plane j).1 := by
    rw [cornerVertex_val_getElem hjL]
    exact List.getElem?_eq_getElem hjL
  have hc : L[m]? = some (cornerVertex T.plane m).1 := by
    rw [cornerVertex_val_getElem hmL]
    exact List.getElem?_eq_getElem hmL
  have hlo : min i j ≤ m := by rw [min_eq_left (le_trans him hmj)]; exact him
  have hhi : m ≤ max i j := by rw [max_eq_right (le_trans him hmj)]; exact hmj
  exact lca_prefix_vertexContour_between_visits (t := T.plane) ha hb hlo hhi hc

private theorem le_dist (T : IncrementTree) (i m j : ℕ) (him : i ≤ m) (hmj : m ≤ j)
    (hj : j ≤ 2 * T.numNodes)
    (hH : (∀ k, i ≤ k → k ≤ m →
        (T.contourHeights 0).getD m 0 ≤ (T.contourHeights 0).getD k 0) ∨
      ∀ k, m ≤ k → k ≤ j →
        (T.contourHeights 0).getD m 0 ≤ (T.contourHeights 0).getD k 0) :
    (T.contourLabels 0).getD i 0 + (T.contourLabels 0).getD j 0 -
      2 * (T.contourLabels 0).getD m 0 ≤ (T.mapDist i j : ℤ) := by
  set G := cornerGraph T.plane T.vertexLabel with hGdef
  have hG : IsCornerGraph T.vertexLabel G :=
    isCornerGraph_cornerGraph T.plane T.vertexLabel
  have hx : (cornerVertex T.plane m).1 <+: (cornerVertex T.plane i).1 ∨
      (cornerVertex T.plane m).1 <+: (cornerVertex T.plane j).1 := by
    rcases hH with hH | hH
    · left
      exact cornerVertex_le_of_height_min (T := T) (i := i) (m := m) him (by omega) hH
    · right
      exact cornerVertex_prefix_of_height_min_left (T := T) (i := m) (j := j) hmj hj hH
  have hx' : ∀ y, y <+: (cornerVertex T.plane i).1 →
      y <+: (cornerVertex T.plane j).1 → y <+: (cornerVertex T.plane m).1 := by
    intro y hyu hyw
    have hlca : y <+: lca (cornerVertex T.plane i).1 (cornerVertex T.plane j).1 :=
      (prefix_lca_iff y _ _).mpr ⟨hyu, hyw⟩
    have hpref := lca_cornerVertex_prefix_between T him hmj hj
    exact hlca.trans hpref
  have h := IsCornerGraph.le_dist hG (abs_vertexLabel_step T) hx hx'
  rw [← vertexLabel_cornerVertex T i, ← vertexLabel_cornerVertex T j,
    ← vertexLabel_cornerVertex T m]
  exact h

private theorem dist_le_of_lt (T : IncrementTree) (i j : ℕ) (m : ℤ) (hij : i ≤ j)
    (hj : j < 2 * T.numNodes)
    (hm : (∀ k, i ≤ k → k ≤ j → m ≤ (T.contourLabels 0).getD k 0) ∨
      ∀ k < 2 * T.numNodes, k ≤ i ∨ j ≤ k → m ≤ (T.contourLabels 0).getD k 0) :
    (T.mapDist i j : ℤ) ≤ (T.contourLabels 0).getD i 0 +
      (T.contourLabels 0).getD j 0 - 2 * m + 2 := by
  set G := cornerGraph T.plane T.vertexLabel with hGdef
  have hG : IsCornerGraph T.vertexLabel G :=
    isCornerGraph_cornerGraph T.plane T.vertexLabel
  have hsize : 2 * (T.plane.size - 1) = 2 * T.numNodes := by
    rw [size_plane]
    omega
  have hm' : (∀ k, i ≤ k → k ≤ j → m ≤ T.vertexLabel (cornerVertex T.plane k)) ∨
      ∀ k < 2 * (T.plane.size - 1), k ≤ i ∨ j ≤ k →
        m ≤ T.vertexLabel (cornerVertex T.plane k) := by
    rcases hm with hm | hm
    · left
      intro k hik hkj
      rw [vertexLabel_cornerVertex T k]
      exact hm k hik hkj
    · right
      intro k hk hikj
      rw [hsize] at hk
      rw [vertexLabel_cornerVertex T k]
      exact hm k hk hikj
  have h := IsCornerGraph.dist_cornerVertex_le hG (abs_vertexLabel_step T) hij
    (by rw [hsize]; exact hj) hm'
  rw [← vertexLabel_cornerVertex T i, ← vertexLabel_cornerVertex T j]
  exact h

private theorem dist_le (T : IncrementTree) (i j : ℕ) (m : ℤ) (hij : i ≤ j)
    (hj : j ≤ 2 * T.numNodes)
    (hm : (∀ k, i ≤ k → k ≤ j → m ≤ (T.contourLabels 0).getD k 0) ∨
      ∀ k ≤ 2 * T.numNodes, k ≤ i ∨ j ≤ k → m ≤ (T.contourLabels 0).getD k 0) :
    (T.mapDist i j : ℤ) ≤ (T.contourLabels 0).getD i 0 +
      (T.contourLabels 0).getD j 0 - 2 * m + 2 := by
  by_cases hjN : j < 2 * T.numNodes
  · refine dist_le_of_lt T i j m hij hjN ?_
    rcases hm with hm | hm
    · exact Or.inl hm
    · exact Or.inr fun k hk => hm k (le_of_lt hk)
  · have hjEq : j = 2 * T.numNodes := by omega
    have hcN : cornerVertex T.plane j = cornerVertex T.plane 0 := by
      rw [hjEq, cornerVertex_plane_numNodes T, cornerVertex_zero T.plane]
    have hℓN : (T.contourLabels 0).getD j 0 = (T.contourLabels 0).getD 0 0 := by
      rw [← vertexLabel_cornerVertex T j, ← vertexLabel_cornerVertex T 0, hcN]
    rw [hℓN]
    by_cases hiN : i = 2 * T.numNodes
    · have hci : cornerVertex T.plane i = cornerVertex T.plane 0 := by
        rw [hiN, cornerVertex_plane_numNodes T, cornerVertex_zero T.plane]
      have hdist0 : T.mapDist i j = 0 := by
        simp [mapDist, hci, hcN]
      have hℓi : (T.contourLabels 0).getD i 0 = (T.contourLabels 0).getD 0 0 := by
        rw [← vertexLabel_cornerVertex T i, ← vertexLabel_cornerVertex T 0, hci]
      have hmi : m ≤ (T.contourLabels 0).getD j 0 := by
        rcases hm with hm | hm
        · exact hm j (by omega) le_rfl
        · exact hm j hj (Or.inr le_rfl)
      have hm0 : m ≤ (T.contourLabels 0).getD 0 0 := by
        rwa [hℓN] at hmi
      rw [hℓi, hdist0]
      omega
    · have hiNlt : i < 2 * T.numNodes := by omega
      have hm' : (∀ k, 0 ≤ k → k ≤ i → m ≤ (T.contourLabels 0).getD k 0) ∨
          ∀ k < 2 * T.numNodes, k ≤ 0 ∨ i ≤ k →
            m ≤ (T.contourLabels 0).getD k 0 := by
        rcases hm with hm | hm
        · right
          intro k hk hki
          rcases hki with hk0 | hik
          · have hk0' : k = 0 := by omega
            have hz : m ≤ (T.contourLabels 0).getD j 0 := hm j (by omega) le_rfl
            rw [hℓN, ← hk0'] at hz
            exact hz
          · exact hm k (by omega) (by omega)
        · left
          intro k hk0 hki
          exact hm k (by omega) (Or.inl hki)
      have h := dist_le_of_lt T 0 i m (by omega) hiNlt hm'
      have hcomm : T.mapDist i j = T.mapDist 0 i := by
        rw [mapDist, mapDist, hcN]
        exact SimpleGraph.dist_comm (G := cornerGraph T.plane T.vertexLabel)
          (u := some (cornerVertex T.plane i)) (v := some (cornerVertex T.plane 0))
      rw [hcomm]
      linarith [h]

/-- The heights, labels and distances of the corners of a tree form a distance table. -/
theorem isDistanceTable (T : IncrementTree) :
    IsDistanceTable (2 * T.numNodes) (fun i => (T.contourHeights 0).getD i 0)
      (fun i => (T.contourLabels 0).getD i 0) T.mapDist := by
  refine
    { height_zero := height_zero T
      height_last := height_last T
      height_step := fun i hi => height_step T i hi
      label_step := fun i hi => label_step T i hi
      dist_self := fun i => by
        unfold mapDist
        exact SimpleGraph.dist_self
      dist_comm := fun i j => by
        unfold mapDist
        exact SimpleGraph.dist_comm
      dist_triangle := fun i j k => dist_triangle T i j k
      dist_eq_zero := fun i j hij hj hH hmin => dist_eq_zero T i j hij hj hH hmin
      exists_between := fun i j r hi hj hr => exists_between T i j r hi hj hr
      abs_sub_le := fun i j _ _ => abs_sub_le T i j
      dist_le := fun i j m hij hj hm => dist_le T i j m hij hj hm
      le_dist := fun i m j him hmj hj hH => le_dist T i m j him hmj hj hH }

end IncrementTree

namespace IncrementTreeWithEdges

variable {n : ℕ}

/-- The distances between the corners, with times `2 n s`, `2 n t` and values multiplied by
`(9 / (8 n))^{1/4}`. -/
noncomputable def scaledDist (T : IncrementTreeWithEdges n) : C(I × I, ℝ) :=
  distanceScale n • interpolate₂ (2 * n) fun i j => (T.1.mapDist i j : ℝ)

/-- **Limits of rescaled trees with their distances.** If the rescaled contours, labels and
distances of trees whose numbers of edges tend to infinity converge uniformly, then the limit is a
limit of distance tables. -/
theorem isDistanceTableLimit {φ : ℕ → ℕ} (hφ : Filter.Tendsto φ Filter.atTop Filter.atTop)
    (T : ∀ k, IncrementTreeWithEdges (φ k)) {e z : C(I, ℝ)} {D : C(I × I, ℝ)}
    (he : Filter.Tendsto (fun k => (T k).scaledCode) Filter.atTop (nhds (e, z)))
    (hD : Filter.Tendsto (fun k => (T k).scaledDist) Filter.atTop (nhds D)) :
    IsDistanceTableLimit e z D := by
  obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.1 hφ 1)
  let ψ : ℕ → ℕ := fun n => φ (n + k₀)
  let U : ∀ n, IncrementTreeWithEdges (ψ n) := fun n => T (n + k₀)
  let N : ℕ → ℕ := fun n => 2 * ψ n
  let H : ℕ → ℕ → ℕ := fun n i => ((U n).1.contourHeights 0).getD i 0
  let ℓtab : ℕ → ℕ → ℤ := fun n i => ((U n).1.contourLabels 0).getD i 0
  let d : ℕ → ℕ → ℕ → ℕ := fun n i j => (U n).1.mapDist i j
  let a : ℕ → ℝ := fun n => (√(2 * ψ n))⁻¹
  let b : ℕ → ℝ := fun n => distanceScale (ψ n)
  have hψ : Filter.Tendsto ψ Filter.atTop Filter.atTop :=
    hφ.comp (Filter.tendsto_add_atTop_nat k₀)
  have hNpos : ∀ n, 1 ≤ ψ n := fun n => hk₀ (n + k₀) (by omega)
  have hN_tendsto : Filter.Tendsto N Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop] at hψ ⊢
    intro q
    filter_upwards [hψ q] with n hn
    dsimp [N]
    omega
  have ha_pos : ∀ n, 0 < a n := by
    intro n
    have hψn : (1 : ℝ) ≤ (ψ n : ℝ) := by exact_mod_cast hNpos n
    dsimp [a]
    exact inv_pos.mpr (Real.sqrt_pos_of_pos (by linarith))
  have hb_pos : ∀ n, 0 < b n := by
    intro n
    have hψn : (0 : ℝ) < (ψ n : ℝ) := by
      have := hNpos n
      exact_mod_cast (show 0 < ψ n by omega)
    unfold b distanceScale
    exact Real.rpow_pos_of_pos (div_pos (by norm_num) (mul_pos (by norm_num) hψn)) _
  have h2ψ : Filter.Tendsto (fun n => (2 : ℝ) * (ψ n : ℝ)) Filter.atTop Filter.atTop := by
    have hnat : Filter.Tendsto (fun n => ((ψ n : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.comp hψ
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      hnat.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
  have ha_zero : Filter.Tendsto a Filter.atTop (nhds 0) := by
    have hsqrt : Filter.Tendsto (fun n => √(2 * (ψ n : ℝ))) Filter.atTop Filter.atTop :=
      Real.tendsto_sqrt_atTop.comp h2ψ
    have hinv : Filter.Tendsto (fun n => (√(2 * (ψ n : ℝ)))⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp hsqrt
    simpa only [a] using hinv
  have hb_zero : Filter.Tendsto b Filter.atTop (nhds 0) := by
    have h8ψ : Filter.Tendsto (fun n => (8 : ℝ) * (ψ n : ℝ)) Filter.atTop Filter.atTop := by
      have hnat : Filter.Tendsto (fun n => ((ψ n : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
        tendsto_natCast_atTop_atTop.comp hψ
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using
        hnat.const_mul_atTop (by norm_num : (0 : ℝ) < 8)
    have hinv : Filter.Tendsto (fun n => ((8 : ℝ) * (ψ n : ℝ))⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp h8ψ
    have hzero : Filter.Tendsto (fun n => (9 : ℝ) / (8 * (ψ n : ℝ))) Filter.atTop (nhds 0) := by
      have hmul := hinv.const_mul (9 : ℝ)
      simpa only [div_eq_mul_inv, mul_zero] using hmul
    have hrpow : Filter.Tendsto (fun n => (9 / (8 * (ψ n : ℝ))) ^ (1 / 4 : ℝ))
        Filter.atTop (nhds ((0 : ℝ) ^ (1 / 4 : ℝ))) :=
      (Real.continuous_rpow_const (q := (1 / 4 : ℝ)) (by norm_num)).continuousAt.tendsto.comp hzero
    have h0pow : (0 : ℝ) ^ (1 / 4 : ℝ) = 0 := Real.zero_rpow (by norm_num)
    simpa [b, distanceScale, h0pow] using hrpow
  have hshift : Filter.Tendsto (fun n => n + k₀) Filter.atTop Filter.atTop :=
    Filter.tendsto_add_atTop_nat k₀
  have he' : Filter.Tendsto (fun n => (U n).scaledCode) Filter.atTop (nhds (e, z)) :=
    he.comp hshift
  rw [Prod.tendsto_iff] at he'
  obtain ⟨he1, he2⟩ := he'
  have hHlim : Filter.Tendsto (fun n => a n • interpolate (N n) fun i => (H n i : ℝ))
      Filter.atTop (nhds e) := by
    refine he1.congr fun n => ?_
    change (U n).scaledContour = a n • interpolate (N n) fun i => (H n i : ℝ)
    rw [IncrementTreeWithEdges.scaledContour, IncrementTreeWithEdges.contourFunction_plane]
  have hℓlim : Filter.Tendsto (fun n => b n • interpolate (N n) fun i => (ℓtab n i : ℝ))
      Filter.atTop (nhds z) := by
    refine he2.congr fun n => ?_
    change (U n).scaledLabels = b n • interpolate (N n) fun i => (ℓtab n i : ℝ)
    rw [IncrementTreeWithEdges.scaledLabels]
    rfl
  have hD' : Filter.Tendsto (fun n => (U n).scaledDist) Filter.atTop (nhds D) :=
    hD.comp hshift
  have hdlim : Filter.Tendsto (fun n => b n • interpolate₂ (N n) fun i j => (d n i j : ℝ))
      Filter.atTop (nhds D) := by
    refine hD'.congr fun n => ?_
    rfl
  refine ⟨N, H, ℓtab, d, a, b, ?_, hN_tendsto, ha_pos, ha_zero, hb_pos, hb_zero,
    hHlim, hℓlim, hdlim⟩
  intro n
  have hnum : (U n).1.numNodes = ψ n := (U n).2
  simpa [N, H, ℓtab, d, hnum] using IncrementTree.isDistanceTable (U n).1

end IncrementTreeWithEdges

end BrownianMap

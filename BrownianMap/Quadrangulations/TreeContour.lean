/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Tree.ContourMetric
public import BrownianMap.Quadrangulations.ContourBlock
public import BrownianMap.Quadrangulations.CornerGraph
public import BrownianMap.Quadrangulations.PlaneCoding

/-!
# The contour of a labelled plane tree as a labelled contour, and its subtrees as blocks

We show that the contour of a labelled plane tree is a labelled contour and draws the corner graph
of its labelling, describe ancestor relations between corners by contour heights, and show that the
first-child subtree and the remaining-child subtree of a root are contour blocks.
-/

@[expose] public section

open BGW BGW.PlaneTree

namespace BrownianMap

private theorem cornerVertex_val_eq_getElem {t : PlaneTree} {i : ℕ}
    (hi : i < t.vertexContour.length) :
    (cornerVertex t i).1 = t.vertexContour[i] := by
  simp [cornerVertex, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

private theorem vertexContour_getElem?_cornerVertex (t : PlaneTree) {i : ℕ}
    (hi : i ≤ 2 * (t.size - 1)) :
    t.vertexContour[i]? = some (cornerVertex t i).1 := by
  have hlen : t.vertexContour.length = 2 * (t.size - 1) + 1 := length_vertexContour t
  have hlt : i < t.vertexContour.length := by omega
  rw [List.getElem?_eq_getElem hlt, cornerVertex_val_eq_getElem hlt]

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

/-- The contour of a labelled plane tree is a labelled contour. -/
theorem isLabelledContour_cornerVertex (t : PlaneTree) {ℓ : t.Vertex → ℤ}
    (hℓ : ∀ (u : List ℕ) (i : ℕ) (h : t.IsVertex (u ++ [i])),
      |ℓ ⟨u ++ [i], h⟩ - ℓ ⟨u, h.prefix⟩| ≤ 1) :
    IsLabelledContour (cornerVertex t) (2 * (t.size - 1)) ℓ where
  last := by
    rw [cornerVertex_cornerCount, cornerVertex_zero]
  exists_eq v := by
    have hmem : v.1 ∈ t.vertexContour := (mem_vertexContour_iff t v.1).mpr v.2
    obtain ⟨k, hk, hkv⟩ := List.getElem_of_mem hmem
    have hlen : t.vertexContour.length = 2 * (t.size - 1) + 1 :=
      length_vertexContour t
    refine ⟨k, by omega, ?_⟩
    apply Subtype.ext
    rw [cornerVertex_val_eq_getElem (by omega), hkv]
  abs_sub_le p hp := by
    have hlen : t.vertexContour.length = 2 * (t.size - 1) + 1 :=
      length_vertexContour t
    have hsplit : t.vertexContour =
        t.vertexContour.take p ++ t.vertexContour[p]'(by omega) ::
          t.vertexContour[p + 1]'(by omega) :: t.vertexContour.drop (p + 2) := by
      conv_lhs => rw [← List.take_append_drop p t.vertexContour]
      rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]
    have hrel : graphDist (t.vertexContour[p]'(by omega))
        (t.vertexContour[p + 1]'(by omega)) = 1 :=
      (List.isChain_iff_forall_rel_of_append_cons_cons).mp
        (isChain_vertexContour t) hsplit
    have habs : |ℓ (cornerVertex t p) - ℓ (cornerVertex t (p + 1))| ≤ 1 := by
      have hrel' : graphDist (cornerVertex t p).1 (cornerVertex t (p + 1)).1 = 1 := by
        rw [cornerVertex_val_eq_getElem (by omega),
          cornerVertex_val_eq_getElem (by omega)]
        exact hrel
      exact abs_label_diff_of_graphDist_eq_one hℓ hrel'
    rwa [abs_sub_comm] at habs
  eq_of_lt i j k l hik hkj hjl hl hij hkl := by
    have hiN : i ≤ 2 * (t.size - 1) := by omega
    have hjN : j ≤ 2 * (t.size - 1) := by omega
    have hkN : k ≤ 2 * (t.size - 1) := by omega
    have hlN : l ≤ 2 * (t.size - 1) := by omega
    have h1 : (cornerVertex t i).1 <+: (cornerVertex t k).1 := by
      have h := lca_prefix_vertexContour_between_visits (t := t) (a := i) (b := j) (k := k)
        (u := (cornerVertex t i).1) (v := (cornerVertex t j).1)
        (w := (cornerVertex t k).1)
        (vertexContour_getElem?_cornerVertex t hiN)
        (vertexContour_getElem?_cornerVertex t hjN)
        (by omega) (by omega)
        (vertexContour_getElem?_cornerVertex t hkN)
      have huv : (cornerVertex t i).1 = (cornerVertex t j).1 := congrArg Subtype.val hij
      rw [← huv, lca_self] at h
      exact h
    have h2 : (cornerVertex t k).1 <+: (cornerVertex t i).1 := by
      have h := lca_prefix_vertexContour_between_visits (t := t) (a := k) (b := l) (k := j)
        (u := (cornerVertex t k).1) (v := (cornerVertex t l).1)
        (w := (cornerVertex t j).1)
        (vertexContour_getElem?_cornerVertex t hkN)
        (vertexContour_getElem?_cornerVertex t hlN)
        (by omega) (by omega)
        (vertexContour_getElem?_cornerVertex t hjN)
      have hvw : (cornerVertex t k).1 = (cornerVertex t l).1 := congrArg Subtype.val hkl
      have hji : (cornerVertex t j).1 = (cornerVertex t i).1 := congrArg Subtype.val hij.symm
      rw [← hvw, lca_self, hji] at h
      exact h
    have hval : (cornerVertex t i).1 = (cornerVertex t k).1 :=
      h1.eq_of_length_le h2.length_le
    exact Subtype.ext hval

/-- The graph drawn from the corners of a labelled plane tree is that of its contour. -/
theorem isCyclicCornerGraph_cornerVertex_iff {t : PlaneTree} {ℓ : t.Vertex → ℤ}
    {G : SimpleGraph (Option t.Vertex)} :
    IsCyclicCornerGraph (cornerVertex t) (2 * (t.size - 1)) ℓ G ↔ IsCornerGraph ℓ G := by
  have htarget : ∀ (i : ℕ) (o : Option t.Vertex),
      IsCyclicTarget (cornerVertex t) (2 * (t.size - 1)) ℓ i o ↔
        IsCornerTarget ℓ i o := by
    intro i o
    cases o <;> simp [IsCyclicTarget, IsCornerTarget]
  unfold IsCyclicCornerGraph IsCornerGraph
  constructor
  · intro h a b
    rw [h a b]
    exact exists_congr fun i => and_congr_right fun _ =>
      or_congr (and_congr_right fun _ => htarget i b)
        (and_congr_right fun _ => htarget i a)
  · intro h a b
    rw [h a b]
    exact exists_congr fun i => and_congr_right fun _ =>
      or_congr (and_congr_right fun _ => (htarget i b).symm)
        (and_congr_right fun _ => (htarget i a).symm)

namespace IncrementTree

private theorem length_vertexContour_plane (T : IncrementTree) :
    T.plane.vertexContour.length = 2 * T.numNodes + 1 := by
  rw [length_vertexContour, size_plane]
  omega

private theorem vertexContour_plane_getElem?_cornerVertex (T : IncrementTree) {i : ℕ}
    (hi : i ≤ 2 * T.numNodes) :
    T.plane.vertexContour[i]? = some (cornerVertex T.plane i).1 := by
  apply vertexContour_getElem?_cornerVertex
  rw [size_plane]
  omega

private theorem length_cornerVertex_plane (T : IncrementTree) {i : ℕ}
    (hi : i ≤ 2 * T.numNodes) :
    (cornerVertex T.plane i).1.length = (T.contourHeights 0).getD i 0 := by
  have hlen : T.plane.vertexContour.length = 2 * T.numNodes + 1 :=
    length_vertexContour_plane T
  have hlt : i < T.plane.vertexContour.length := by omega
  have hval : (cornerVertex T.plane i).1 = T.plane.vertexContour[i] :=
    cornerVertex_val_eq_getElem hlt
  rw [hval]
  have hmap : T.plane.vertexContour.map List.length = T.contourHeights 0 := by
    rw [map_length_vertexContour, contour_plane]
  have hopt : (T.plane.vertexContour.map List.length)[i]? =
      some (T.plane.vertexContour[i]).length := by
    rw [List.getElem?_map, List.getElem?_eq_getElem hlt]
    rfl
  rw [hmap] at hopt
  rw [List.getD_eq_getElem?_getD, hopt]
  rfl

/-- The vertex of the earlier corner `i` is an ancestor of that of the corner `j` if and only if
no height between them is less than that of `i`. -/
theorem cornerVertex_prefix_iff (T : IncrementTree) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ 2 * T.numNodes) :
    (cornerVertex T.plane i).1 <+: (cornerVertex T.plane j).1 ↔
      ∀ k, i ≤ k → k ≤ j →
        (T.contourHeights 0).getD i 0 ≤ (T.contourHeights 0).getD k 0 := by
  have hi : i ≤ 2 * T.numNodes := le_trans hij hj
  constructor
  · intro hpref k hik hkj
    have hk : k ≤ 2 * T.numNodes := le_trans hkj hj
    have h := lca_prefix_vertexContour_between_visits (t := T.plane) (a := i) (b := j) (k := k)
      (u := (cornerVertex T.plane i).1) (v := (cornerVertex T.plane j).1)
      (w := (cornerVertex T.plane k).1)
      (vertexContour_plane_getElem?_cornerVertex T hi)
      (vertexContour_plane_getElem?_cornerVertex T hj)
      (by omega) (by omega)
      (vertexContour_plane_getElem?_cornerVertex T hk)
    rw [(lca_eq_left_iff _ _).mpr hpref] at h
    rw [← length_cornerVertex_plane T hi, ← length_cornerVertex_plane T hk]
    exact h.length_le
  · intro hH
    have hopt_i := vertexContour_plane_getElem?_cornerVertex T hi
    have hopt_j := vertexContour_plane_getElem?_cornerVertex T hj
    obtain ⟨k, hik, hkj, hkopt⟩ :=
      lca_visit_between_contour_visits (t := T.plane) hopt_i hopt_j
    have hk : k ≤ 2 * T.numNodes := by omega
    have hck : (cornerVertex T.plane k).1 =
        lca (cornerVertex T.plane i).1 (cornerVertex T.plane j).1 := by
      exact Option.some.inj ((vertexContour_plane_getElem?_cornerVertex T hk).symm.trans hkopt)
    have hlen_le : (cornerVertex T.plane i).1.length ≤
        (lca (cornerVertex T.plane i).1 (cornerVertex T.plane j).1).length := by
      rw [← hck, length_cornerVertex_plane T hi, length_cornerVertex_plane T hk]
      have hik' : i ≤ k := by omega
      have hkj' : k ≤ j := by omega
      exact hH k hik' hkj'
    have hlca : lca (cornerVertex T.plane i).1 (cornerVertex T.plane j).1 =
        (cornerVertex T.plane i).1 :=
      (lca_prefix_left _ _).eq_of_length_le hlen_le
    exact (lca_eq_left_iff _ _).mp hlca

/-- The vertex of the later corner `j` is an ancestor of that of the corner `i` if and only if
no height between them is less than that of `j`. -/
theorem cornerVertex_prefix_iff' (T : IncrementTree) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ 2 * T.numNodes) :
    (cornerVertex T.plane j).1 <+: (cornerVertex T.plane i).1 ↔
      ∀ k, i ≤ k → k ≤ j →
        (T.contourHeights 0).getD j 0 ≤ (T.contourHeights 0).getD k 0 := by
  have hi : i ≤ 2 * T.numNodes := le_trans hij hj
  constructor
  · intro hpref k hik hkj
    have hk : k ≤ 2 * T.numNodes := le_trans hkj hj
    have h := lca_prefix_vertexContour_between_visits (t := T.plane) (a := i) (b := j) (k := k)
      (u := (cornerVertex T.plane i).1) (v := (cornerVertex T.plane j).1)
      (w := (cornerVertex T.plane k).1)
      (vertexContour_plane_getElem?_cornerVertex T hi)
      (vertexContour_plane_getElem?_cornerVertex T hj)
      (by omega) (by omega)
      (vertexContour_plane_getElem?_cornerVertex T hk)
    have hlcaeq : lca (cornerVertex T.plane i).1 (cornerVertex T.plane j).1 =
        (cornerVertex T.plane j).1 := by
      rw [lca_comm]
      exact (lca_eq_left_iff _ _).mpr hpref
    rw [hlcaeq] at h
    rw [← length_cornerVertex_plane T hj, ← length_cornerVertex_plane T hk]
    exact h.length_le
  · intro hH
    have hopt_i := vertexContour_plane_getElem?_cornerVertex T hi
    have hopt_j := vertexContour_plane_getElem?_cornerVertex T hj
    obtain ⟨k, hik, hkj, hkopt⟩ :=
      lca_visit_between_contour_visits (t := T.plane) hopt_i hopt_j
    have hk : k ≤ 2 * T.numNodes := by omega
    have hck : (cornerVertex T.plane k).1 =
        lca (cornerVertex T.plane i).1 (cornerVertex T.plane j).1 := by
      exact Option.some.inj ((vertexContour_plane_getElem?_cornerVertex T hk).symm.trans hkopt)
    have hcj_le : (cornerVertex T.plane j).1.length ≤
        (lca (cornerVertex T.plane i).1 (cornerVertex T.plane j).1).length := by
      rw [← hck, length_cornerVertex_plane T hj, length_cornerVertex_plane T hk]
      have hik' : i ≤ k := by omega
      have hkj' : k ≤ j := by omega
      exact hH k hik' hkj'
    have hlca_j : lca (cornerVertex T.plane i).1 (cornerVertex T.plane j).1 =
        (cornerVertex T.plane j).1 :=
      (lca_prefix_right _ _).eq_of_length_le hcj_le
    have hlca_ji : lca (cornerVertex T.plane j).1 (cornerVertex T.plane i).1 =
        (cornerVertex T.plane j).1 := by
      rw [lca_comm]
      exact hlca_j
    exact (lca_eq_left_iff _ _).mp hlca_ji

/-- Two corners are visits of the same vertex if and only if they have the same height and no
height between them is less. -/
theorem cornerVertex_eq_iff (T : IncrementTree) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ 2 * T.numNodes) :
    cornerVertex T.plane i = cornerVertex T.plane j ↔
      (T.contourHeights 0).getD i 0 = (T.contourHeights 0).getD j 0 ∧
        ∀ k, i ≤ k → k ≤ j →
          (T.contourHeights 0).getD i 0 ≤ (T.contourHeights 0).getD k 0 := by
  have hi : i ≤ 2 * T.numNodes := le_trans hij hj
  constructor
  · intro h
    have hlen : (cornerVertex T.plane i).1.length = (cornerVertex T.plane j).1.length :=
      congrArg (fun v : T.plane.Vertex => v.1.length) h
    refine ⟨?_, ?_⟩
    · rw [← length_cornerVertex_plane T hi, ← length_cornerVertex_plane T hj]
      exact hlen
    · intro k hik hkj
      have hpref : (cornerVertex T.plane i).1 <+: (cornerVertex T.plane j).1 := by
        rw [h]
      exact (cornerVertex_prefix_iff T hij hj).mp hpref k hik hkj
  · rintro ⟨hijH, hH⟩
    have hpref := (cornerVertex_prefix_iff T hij hj).mpr hH
    have hlen : (cornerVertex T.plane i).1.length =
        (cornerVertex T.plane j).1.length := by
      rw [length_cornerVertex_plane T hi, length_cornerVertex_plane T hj, hijH]
    exact Subtype.ext (hpref.eq_of_length_le (by omega))

private theorem cornerVertex_plane_zero (T : IncrementTree) :
    cornerVertex T.plane 0 = ⟨[], isVertex_nil T.plane⟩ := cornerVertex_zero T.plane

private theorem cornerVertex_plane_last (T : IncrementTree) :
    cornerVertex T.plane (2 * T.numNodes) = ⟨[], isVertex_nil T.plane⟩ := by
  have h := cornerVertex_cornerCount T.plane
  have hs : 2 * (T.plane.size - 1) = 2 * T.numNodes := by
    rw [size_plane]
    omega
  rwa [hs] at h

variable (ε : SignType) (t s : IncrementTree)

/-- The vertex of `node ε t s` that corresponds to a vertex of the first-child tree `t`. -/
def leftVertex (u : t.plane.Vertex) : (plane (.node ε t s)).Vertex :=
  ⟨0 :: u.1, by
    obtain ⟨r, hr⟩ := u.2
    refine ⟨r, ?_⟩
    change (PlaneTree.node (plane t :: (plane s).children)).fringe? (0 :: u.1) = some r
    simpa [PlaneTree.fringe?_node_cons] using hr⟩

/-- The vertex of `node ε t s` that corresponds to a vertex of the tree `s` of the other children of
the root. -/
def rightVertex (u : s.plane.Vertex) : (plane (.node ε t s)).Vertex :=
  ⟨u.1.modifyHead (· + 1), by
    cases hu : u.1 with
    | nil =>
      rw [List.modifyHead_nil]
      exact isVertex_nil _
    | cons j v =>
      obtain ⟨r, hr⟩ := u.2
      refine ⟨r, ?_⟩
      have hr' : (plane s).fringe? (j :: v) = some r := by simpa [hu] using hr
      rw [List.modifyHead_cons]
      change (PlaneTree.node (plane t :: (plane s).children)).fringe? ((j + 1) :: v) = some r
      simp only [PlaneTree.fringe?_node_cons, List.getElem?_cons_succ]
      exact hr'⟩

private def raiseHead (u : List ℕ) : List ℕ := u.modifyHead (· + 1)

private theorem map_raiseHead_cons (i : ℕ) (l : List (List ℕ)) :
    (l.map (List.cons i)).map raiseHead = l.map (List.cons (i + 1)) := by
  have h : (raiseHead ∘ List.cons i) = List.cons (i + 1) := by
    funext v
    cases v <;> rfl
  rw [List.map_map, h]

private theorem map_raiseHead_block (i : ℕ) (c : PlaneTree) :
    List.map raiseHead (c.vertexContour.map (List.cons i) ++ [[]]) =
      c.vertexContour.map (List.cons (i + 1)) ++ [[]] := by
  rw [List.map_append, List.map_singleton, map_raiseHead_cons]
  rfl

private theorem map_raiseHead_mapIdx (cs : List PlaneTree) :
    List.map (List.map raiseHead)
        (cs.mapIdx fun i c => c.vertexContour.map (List.cons i) ++ [[]]) =
      cs.mapIdx fun i c => c.vertexContour.map (List.cons (i + 1)) ++ [[]] := by
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    rw [List.getElem_map, List.getElem_mapIdx, List.getElem_mapIdx]
    exact map_raiseHead_block i (cs[i]'(by simpa using hi))

private theorem map_raiseHead_vertexContour_node (cs : List PlaneTree) :
    (PlaneTree.node cs).vertexContour.map raiseHead =
      [] :: (cs.mapIdx fun i c => c.vertexContour.map (List.cons (i + 1)) ++ [[]]).flatten := by
  rw [PlaneTree.vertexContour_node, List.map_cons, List.map_flatten, map_raiseHead_mapIdx]
  rfl

private theorem vertexContour_plane_node_cons (a : PlaneTree) (cs : List PlaneTree) :
    (PlaneTree.node (a :: cs)).vertexContour =
      [] :: (a.vertexContour.map (List.cons 0) ++
        (PlaneTree.node cs).vertexContour.map raiseHead) := by
  rw [PlaneTree.vertexContour_node, List.mapIdx_cons, List.flatten_cons, List.append_assoc,
    List.singleton_append, map_raiseHead_vertexContour_node cs]

private theorem vertexContour_plane_node (ε : SignType) (t s : IncrementTree) :
    (plane (.node ε t s)).vertexContour =
      [] :: ((plane t).vertexContour.map (List.cons 0) ++
        (plane s).vertexContour.map raiseHead) := by
  rw [plane]
  simpa only [PlaneTree.node_children] using
    vertexContour_plane_node_cons (plane t) (plane s).children

private theorem vertexContour_plane_node_left?_getElem (ε : SignType) (t s : IncrementTree)
    {p : ℕ} (hp : p ≤ 2 * t.numNodes) :
    (plane (.node ε t s)).vertexContour[1 + p]? =
      some (0 :: (cornerVertex t.plane p).1) := by
  rw [vertexContour_plane_node]
  have hidx : 1 + p = p + 1 := by omega
  rw [hidx, List.getElem?_cons_succ]
  have hlen : ((plane t).vertexContour.map (List.cons 0)).length = 2 * t.numNodes + 1 := by
    rw [List.length_map, length_vertexContour_plane]
  rw [List.getElem?_append_left (by omega : p < ((plane t).vertexContour.map
    (List.cons 0)).length)]
  rw [List.getElem?_map]
  have htp : p ≤ 2 * (t.plane.size - 1) := by
    rw [size_plane]
    omega
  rw [vertexContour_getElem?_cornerVertex t.plane htp]
  rfl

private theorem vertexContour_plane_node_right?_getElem (ε : SignType) (t s : IncrementTree)
    {p : ℕ} (hp : p ≤ 2 * s.numNodes) :
    (plane (.node ε t s)).vertexContour[2 * t.numNodes + 2 + p]? =
      some ((cornerVertex s.plane p).1.modifyHead (· + 1)) := by
  rw [vertexContour_plane_node]
  have hidx : 2 * t.numNodes + 2 + p = (2 * t.numNodes + 1 + p) + 1 := by omega
  rw [hidx, List.getElem?_cons_succ]
  have hlen : ((plane t).vertexContour.map (List.cons 0)).length = 2 * t.numNodes + 1 := by
    rw [List.length_map, length_vertexContour_plane]
  rw [List.getElem?_append_right
    (by omega : ((plane t).vertexContour.map (List.cons 0)).length ≤ 2 * t.numNodes + 1 + p)]
  have hsub : 2 * t.numNodes + 1 + p -
      ((plane t).vertexContour.map (List.cons 0)).length = p := by omega
  rw [hsub, List.getElem?_map]
  have hsp : p ≤ 2 * (s.plane.size - 1) := by
    rw [size_plane]
    omega
  rw [vertexContour_getElem?_cornerVertex s.plane hsp]
  rfl

private theorem cornerVertex_plane_node_left (ε : SignType) (t s : IncrementTree) {p : ℕ}
    (hp : p ≤ 2 * t.numNodes) :
    cornerVertex (plane (.node ε t s)) (1 + p) =
      leftVertex ε t s (cornerVertex t.plane p) := by
  have hN : 1 + p ≤ 2 * ((plane (.node ε t s)).size - 1) := by
    rw [size_plane]
    simp
    omega
  have h1 := vertexContour_getElem?_cornerVertex (plane (.node ε t s)) hN
  have h2 := vertexContour_plane_node_left?_getElem ε t s hp
  apply Subtype.ext
  exact Option.some.inj (h1.symm.trans h2)

private theorem cornerVertex_plane_node_right (ε : SignType) (t s : IncrementTree) {p : ℕ}
    (hp : p ≤ 2 * s.numNodes) :
    cornerVertex (plane (.node ε t s)) (2 * t.numNodes + 2 + p) =
      rightVertex ε t s (cornerVertex s.plane p) := by
  have hN : 2 * t.numNodes + 2 + p ≤ 2 * ((plane (.node ε t s)).size - 1) := by
    rw [size_plane]
    simp
    omega
  have h1 := vertexContour_getElem?_cornerVertex (plane (.node ε t s)) hN
  have h2 := vertexContour_plane_node_right?_getElem ε t s hp
  apply Subtype.ext
  exact Option.some.inj (h1.symm.trans h2)

private theorem labelAt_nil_aux' (T : IncrementTree) (x : ℤ) : T.labelAt x [] = x := by
  cases T <;> rfl

private theorem labelAt_add' (T : IncrementTree) (x c : ℤ) (u : List ℕ) :
    T.labelAt (x + c) u = T.labelAt x u + c := by
  induction T generalizing x u with
  | nil => rfl
  | node ε t s iht ihs =>
    cases u with
    | nil => rfl
    | cons k v =>
      cases k with
      | zero =>
        rw [labelAt, labelAt]
        have hex : (x + c) + (ε : ℤ) = (x + (ε : ℤ)) + c := by ring
        rw [hex, iht (x + (ε : ℤ)) v]
      | succ j =>
        rw [labelAt, labelAt]
        exact ihs x (j :: v)

/-- The label at the vertex of the first-child subtree is raised by the increment. -/
theorem labelAt_leftVertex (x : ℤ) (u : t.plane.Vertex) :
    labelAt (.node ε t s) x (leftVertex ε t s u).1 = t.labelAt x u.1 + ε := by
  change t.labelAt (x + (ε : ℤ)) u.1 = t.labelAt x u.1 + (ε : ℤ)
  exact labelAt_add' t x (ε : ℤ) u.1

/-- The label at the vertex of the remaining-child subtree is unchanged. -/
theorem labelAt_rightVertex (x : ℤ) (u : s.plane.Vertex) :
    labelAt (.node ε t s) x (rightVertex ε t s u).1 = s.labelAt x u.1 := by
  rw [show (rightVertex ε t s u).1 = u.1.modifyHead (· + 1) from rfl]
  cases hu : u.1 with
  | nil =>
    simp only [List.modifyHead_nil]
    change x = s.labelAt x []
    exact (labelAt_nil_aux' s x).symm
  | cons j v =>
    simp only [List.modifyHead_cons]
    rfl

private theorem modifyHead_add_one_injective :
    Function.Injective (fun u : List ℕ => u.modifyHead (· + 1)) := by
  intro u v h
  cases u with
  | nil =>
    cases v with
    | nil => rfl
    | cons b w => simp at h
  | cons a u =>
    cases v with
    | nil => simp at h
    | cons b w =>
      simp only [List.modifyHead_cons, List.cons.injEq] at h
      rcases h with ⟨ha, hu⟩
      have hab : a = b := by omega
      rw [hab, hu]

private theorem modifyHead_add_one_ne_nil_of_ne_nil {u : List ℕ} (hu : u ≠ []) :
    u.modifyHead (· + 1) ≠ [] := by
  cases u with
  | nil => exact absurd rfl hu
  | cons a v => simp

private theorem cons_zero_ne_modifyHead_add_one {u w : List ℕ} (hw : w ≠ []) :
    0 :: u ≠ w.modifyHead (· + 1) := by
  cases w with
  | nil => exact absurd rfl hw
  | cons a v => simp

private theorem modifyHead_add_one_ne_cons_zero (u w : List ℕ) :
    u.modifyHead (· + 1) ≠ 0 :: w := by
  cases u with
  | nil => simp
  | cons a v => simp

/-- The contour of the tree of the first child of the root is a block that starts at the corner
`1`. -/
theorem isContourBlock_leftVertex :
    IsContourBlock (cornerVertex (plane (.node ε t s)))
      (2 * (t.numNodes + s.numNodes + 1)) (cornerVertex t.plane) (2 * t.numNodes) 1
      (leftVertex ε t s) where
  add_le := by omega
  apply_add p hp := cornerVertex_plane_node_left ε t s hp
  injective := by
    intro u v h
    apply Subtype.ext
    exact (List.cons.inj (congrArg Subtype.val h)).2
  lt_of_apply_eq w p hw hpN hp := by
    have hN : 2 * (t.numNodes + s.numNodes + 1) =
        2 * ((plane (.node ε t s)).size - 1) := by
      rw [size_plane]
      simp
    have hpN' : p ≤ 2 * ((plane (.node ε t s)).size - 1) := by omega
    have hval : (cornerVertex (plane (.node ε t s)) p).1 = 0 :: w.1 :=
      congrArg Subtype.val hp
    have hwval : w.1 ≠ [] := by
      intro hnil
      apply hw
      apply Subtype.ext
      rw [cornerVertex_plane_zero]
      exact hnil
    have hp0 : p ≠ 0 := by
      intro hp0
      subst p
      have hz : (cornerVertex (plane (.node ε t s)) 0).1 = [] :=
        congrArg Subtype.val (cornerVertex_zero (plane (.node ε t s)))
      rw [hz] at hval
      exact (List.cons_ne_nil 0 w.1) hval.symm
    have hp_lt : p < 2 * t.numNodes + 2 := by
      by_contra hge
      have hge' : 2 * t.numNodes + 2 ≤ p := Nat.le_of_not_gt hge
      let q := p - (2 * t.numNodes + 2)
      have hq : q ≤ 2 * s.numNodes := by omega
      have hidx : 2 * t.numNodes + 2 + q = p := by omega
      have h1 := vertexContour_getElem?_cornerVertex (plane (.node ε t s)) hpN'
      have h2 := vertexContour_plane_node_right?_getElem ε t s hq
      rw [hidx] at h2
      have hvalp : (cornerVertex (plane (.node ε t s)) p).1 =
          raiseHead (cornerVertex s.plane q).1 :=
        Option.some.inj (h1.symm.trans h2)
      rw [hvalp] at hval
      exact modifyHead_add_one_ne_cons_zero _ _ hval
    have hp_pos : 1 ≤ p := by omega
    let q := p - 1
    have hq : q ≤ 2 * t.numNodes := by omega
    have hpq : 1 + q = p := by omega
    have h1 := vertexContour_getElem?_cornerVertex (plane (.node ε t s)) hpN'
    have h2 := vertexContour_plane_node_left?_getElem ε t s hq
    rw [hpq] at h2
    have hvalq : 0 :: (cornerVertex t.plane q).1 = 0 :: w.1 :=
      (Option.some.inj (h2.symm.trans h1)).trans hval
    have hcq : (cornerVertex t.plane q).1 = w.1 := (List.cons.inj hvalq).2
    have hq0 : q ≠ 0 := by
      intro hq0
      have hroot : (cornerVertex t.plane q).1 = [] := by
        rw [hq0]
        exact congrArg Subtype.val (cornerVertex_plane_zero t)
      exact hwval (hcq.symm.trans hroot)
    have hqlast : q ≠ 2 * t.numNodes := by
      intro hqlast
      have hroot : (cornerVertex t.plane q).1 = [] := by
        rw [hqlast]
        exact congrArg Subtype.val (cornerVertex_plane_last t)
      exact hwval (hcq.symm.trans hroot)
    constructor <;> omega

/-- The contour of the tree of the other children of the root is a block that starts at the second
visit of the root. -/
theorem isContourBlock_rightVertex :
    IsContourBlock (cornerVertex (plane (.node ε t s)))
      (2 * (t.numNodes + s.numNodes + 1)) (cornerVertex s.plane) (2 * s.numNodes)
      (2 * t.numNodes + 2) (rightVertex ε t s) where
  add_le := by omega
  apply_add p hp := cornerVertex_plane_node_right ε t s hp
  injective := by
    intro u v h
    apply Subtype.ext
    exact modifyHead_add_one_injective (congrArg Subtype.val h)
  lt_of_apply_eq w p hw hpN hp := by
    have hN : 2 * (t.numNodes + s.numNodes + 1) =
        2 * ((plane (.node ε t s)).size - 1) := by
      rw [size_plane]
      simp
    have hpN' : p ≤ 2 * ((plane (.node ε t s)).size - 1) := by omega
    have hval : (cornerVertex (plane (.node ε t s)) p).1 = raiseHead w.1 :=
      congrArg Subtype.val hp
    have hwval : w.1 ≠ [] := by
      intro hnil
      apply hw
      apply Subtype.ext
      rw [cornerVertex_plane_zero]
      exact hnil
    have hp_ge : 2 * t.numNodes + 2 ≤ p := by
      by_contra hlt
      have hlt' : p < 2 * t.numNodes + 2 := Nat.lt_of_not_ge hlt
      by_cases hp0 : p = 0
      · subst p
        have hz : (cornerVertex (plane (.node ε t s)) 0).1 = [] :=
          congrArg Subtype.val (cornerVertex_zero (plane (.node ε t s)))
        have hne : raiseHead w.1 ≠ [] :=
          modifyHead_add_one_ne_nil_of_ne_nil hwval
        exact hne (hval.symm.trans hz)
      · have hp_pos : 1 ≤ p := by omega
        let q := p - 1
        have hq : q ≤ 2 * t.numNodes := by omega
        have hpq : 1 + q = p := by omega
        have h1 := vertexContour_getElem?_cornerVertex (plane (.node ε t s)) hpN'
        have h2 := vertexContour_plane_node_left?_getElem ε t s hq
        rw [hpq] at h2
        have hv : 0 :: (cornerVertex t.plane q).1 = raiseHead w.1 :=
          (Option.some.inj (h2.symm.trans h1)).trans hval
        exact cons_zero_ne_modifyHead_add_one hwval hv
    let q := p - (2 * t.numNodes + 2)
    have hq : q ≤ 2 * s.numNodes := by omega
    have hidx : 2 * t.numNodes + 2 + q = p := by omega
    have h1 := vertexContour_getElem?_cornerVertex (plane (.node ε t s)) hpN'
    have h2 := vertexContour_plane_node_right?_getElem ε t s hq
    rw [hidx] at h2
    have hvalq : raiseHead (cornerVertex s.plane q).1 = raiseHead w.1 :=
      (Option.some.inj (h2.symm.trans h1)).trans hval
    have hcq : (cornerVertex s.plane q).1 = w.1 :=
      modifyHead_add_one_injective hvalq
    have hq0 : q ≠ 0 := by
      intro hq0
      have hroot : (cornerVertex s.plane q).1 = [] := by
        rw [hq0]
        exact congrArg Subtype.val (cornerVertex_plane_zero s)
      exact hwval (hcq.symm.trans hroot)
    have hqlast : q ≠ 2 * s.numNodes := by
      intro hqlast
      have hroot : (cornerVertex s.plane q).1 = [] := by
        rw [hqlast]
        exact congrArg Subtype.val (cornerVertex_plane_last s)
      exact hwval (hcq.symm.trans hroot)
    constructor <;> omega

end IncrementTree

end BrownianMap

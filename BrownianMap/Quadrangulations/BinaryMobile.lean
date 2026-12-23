/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.RandomMaps.LabelledMobileAuxContour
public import BrownianMap.Quadrangulations.PlaneCoding
public import BrownianMap.Quadrangulations.UniformIncrementTree
import all BGW.RandomMaps.LabelledMobileAuxBase
import all BGW.RandomMaps.LabelledMobileAuxWhite
import all BGW.RandomMaps.LabelledMobileAuxContour

/-!
# Trees with increments and binary labelled mobiles

The correspondence between trees with increments and binary well-labelled plane trees (the mobiles
of the Bouttier--Di Francesco--Guitter bijection for quadrangulations), with its depth-first and
contour descriptions and the description of successors along the contours.
-/

@[expose] public section

open BGW BGW.PlaneTree BGW.RandomMaps

namespace BrownianMap.IncrementTree

/-- The plane tree in which every vertex has zero or two children that codes a tree with
increments: `mobileTree (node ε t s)` has the two subtrees `mobileTree t` and `mobileTree s`. -/
def mobileTree : IncrementTree → PlaneTree
  | .nil => PlaneTree.leaf
  | .node _ t s => PlaneTree.node [mobileTree t, mobileTree s]

/-- The label of the vertex of address `u` of `mobileTree T` when the root has label `x`: the
first child of a vertex has the label of the new child in `T`, the second one that of its parent
(an arbitrary value if `u` is not a vertex). -/
def mobileLabelAt : IncrementTree → ℤ → List ℕ → ℤ
  | .nil, x, _ => x
  | .node _ _ _, x, [] => x
  | .node ε t _, x, 0 :: u => mobileLabelAt t (x + ε) u
  | .node _ _ s, x, (_ + 1) :: u => mobileLabelAt s x u

private theorem mobileLabelAt_nil_root (T : IncrementTree) (x : ℤ) :
    T.mobileLabelAt x [] = x := by
  cases T <;> rfl

private theorem mobileTree_node_fringe_zero (ε : SignType) (t s : IncrementTree) (u : List ℕ) :
    (mobileTree (BinaryTree.node ε t s)).fringe? (0 :: u) = (mobileTree t).fringe? u := by
  simp [mobileTree, PlaneTree.fringe?]

private theorem mobileTree_node_fringe_one (ε : SignType) (t s : IncrementTree) (u : List ℕ) :
    (mobileTree (BinaryTree.node ε t s)).fringe? (1 :: u) = (mobileTree s).fringe? u := by
  simp [mobileTree, PlaneTree.fringe?]

private theorem mobileTree_node_fringe_ge_two (ε : SignType) (t s : IncrementTree) (i : ℕ)
    (u : List ℕ) :
    (mobileTree (BinaryTree.node ε t s)).fringe? ((i + 2) :: u) = none := by
  simp [mobileTree, PlaneTree.fringe?]

private theorem mobileTree_node_isVertex_zero (ε : SignType) (t s : IncrementTree) (u : List ℕ) :
    (mobileTree (BinaryTree.node ε t s)).IsVertex (0 :: u) ↔ (mobileTree t).IsVertex u := by
  simp only [PlaneTree.IsVertex, mobileTree_node_fringe_zero]

private theorem mobileTree_node_isVertex_one (ε : SignType) (t s : IncrementTree) (u : List ℕ) :
    (mobileTree (BinaryTree.node ε t s)).IsVertex (1 :: u) ↔ (mobileTree s).IsVertex u := by
  simp only [PlaneTree.IsVertex, mobileTree_node_fringe_one]

private theorem mobileTree_node_isVertex_ge_two (ε : SignType) (t s : IncrementTree) (i : ℕ)
    (u : List ℕ) :
    ¬ (mobileTree (BinaryTree.node ε t s)).IsVertex ((i + 2) :: u) := by
  rw [PlaneTree.IsVertex, mobileTree_node_fringe_ge_two]
  simp

private theorem mobileTree_nil_isVertex (u : List ℕ) :
    (mobileTree .nil).IsVertex u ↔ u = [] := by
  cases u with
  | nil => simp [PlaneTree.isVertex_nil]
  | cons i u => simp [mobileTree, PlaneTree.IsVertex, PlaneTree.leaf, PlaneTree.fringe?]

private theorem isVertex_mobileTree_append_zero_iff_one (T : IncrementTree) (u : List ℕ) :
    (mobileTree T).IsVertex (u ++ [0]) ↔ (mobileTree T).IsVertex (u ++ [1]) := by
  induction T generalizing u with
  | nil =>
    simp [mobileTree_nil_isVertex]
  | node ε t s iht ihs =>
    cases u with
    | nil =>
      simp [mobileTree, PlaneTree.IsVertex, PlaneTree.fringe?]
    | cons k u =>
      cases k with
      | zero =>
        simp only [List.cons_append]
        rw [mobileTree_node_isVertex_zero, mobileTree_node_isVertex_zero]
        exact iht u
      | succ j =>
        cases j with
        | zero =>
          simp only [List.cons_append]
          rw [mobileTree_node_isVertex_one, mobileTree_node_isVertex_one]
          exact ihs u
        | succ i =>
          have h0 : ¬ (mobileTree (BinaryTree.node ε t s)).IsVertex ((i + 2) :: (u ++ [0])) :=
            mobileTree_node_isVertex_ge_two ε t s i _
          have h1 : ¬ (mobileTree (BinaryTree.node ε t s)).IsVertex ((i + 2) :: (u ++ [1])) :=
            mobileTree_node_isVertex_ge_two ε t s i _
          exact iff_of_false h0 h1

private theorem mobileLabelAt_succ_zero (T : IncrementTree) (u : List ℕ) (x : ℤ)
    (hu : (mobileTree T).IsVertex (u ++ [0])) :
    ∃ ε : SignType, T.mobileLabelAt x (u ++ [0]) = T.mobileLabelAt x u + (ε : ℤ) := by
  induction T generalizing u x with
  | nil =>
    exfalso
    simp only [mobileTree_nil_isVertex, List.append_eq_nil_iff, List.cons_ne_nil,
      and_false] at hu
  | node ε t s iht ihs =>
    cases u with
    | nil =>
      refine ⟨ε, ?_⟩
      simp [mobileLabelAt, mobileLabelAt_nil_root]
    | cons k u =>
      cases k with
      | zero =>
        rw [List.cons_append] at hu ⊢
        rw [mobileTree_node_isVertex_zero] at hu
        obtain ⟨ε', hε'⟩ := iht u (x + ε) hu
        refine ⟨ε', ?_⟩
        simp only [mobileLabelAt, hε']
      | succ j =>
        cases j with
        | zero =>
          rw [List.cons_append] at hu ⊢
          rw [mobileTree_node_isVertex_one] at hu
          obtain ⟨ε', hε'⟩ := ihs u x hu
          refine ⟨ε', ?_⟩
          simp only [mobileLabelAt, hε']
        | succ i =>
          exfalso
          rw [List.cons_append] at hu
          exact mobileTree_node_isVertex_ge_two ε t s i (u ++ [0]) hu

private theorem mobileLabelAt_succ_one (T : IncrementTree) (u : List ℕ) (x : ℤ)
    (hu : (mobileTree T).IsVertex (u ++ [1])) :
    T.mobileLabelAt x (u ++ [1]) = T.mobileLabelAt x u := by
  induction T generalizing u x with
  | nil =>
    exfalso
    simp only [mobileTree_nil_isVertex, List.append_eq_nil_iff, List.cons_ne_nil,
      and_false] at hu
  | node ε t s iht ihs =>
    cases u with
    | nil =>
      simp [mobileLabelAt, mobileLabelAt_nil_root]
    | cons k u =>
      cases k with
      | zero =>
        rw [List.cons_append] at hu ⊢
        rw [mobileTree_node_isVertex_zero] at hu
        simpa only [mobileLabelAt] using iht u (x + ε) hu
      | succ j =>
        cases j with
        | zero =>
          rw [List.cons_append] at hu ⊢
          rw [mobileTree_node_isVertex_one] at hu
          simpa only [mobileLabelAt] using ihs u x hu
        | succ i =>
          exfalso
          rw [List.cons_append] at hu
          exact mobileTree_node_isVertex_ge_two ε t s i (u ++ [1]) hu

private theorem outdegree_mobileTree_aux (T : IncrementTree) (u : (mobileTree T).Vertex) :
    outdegree u = 0 ∨ outdegree u = 2 := by
  induction T with
  | nil =>
    cases hu : u.1 with
    | nil =>
      have hsub : subtree u = PlaneTree.leaf := by
        have h := fringe_subtree u
        rw [hu] at h
        simp only [mobileTree] at h
        exact (Option.some.inj h).symm
      left
      simp [outdegree, hsub, PlaneTree.leaf, PlaneTree.rootDegree]
    | cons i u' =>
      exfalso
      have h := u.2
      rw [hu] at h
      simp only [mobileTree] at h
      simp [PlaneTree.IsVertex, PlaneTree.leaf, PlaneTree.fringe?] at h
  | node ε t s iht ihs =>
    cases hu : u.1 with
    | nil =>
      have hsub : subtree u = PlaneTree.node [mobileTree t, mobileTree s] := by
        have h := fringe_subtree u
        rw [hu] at h
        simp only [mobileTree] at h
        exact (Option.some.inj h).symm
      right
      simp [outdegree, hsub]
    | cons k u' =>
      cases k with
      | zero =>
        let v : (mobileTree t).Vertex := ⟨u', by
          have h := u.2
          rw [hu] at h
          exact (mobileTree_node_isVertex_zero ε t s u').mp h⟩
        have hsub : subtree u = subtree v := by
          have h1 := fringe_subtree u
          have h2 := fringe_subtree v
          rw [hu, mobileTree_node_fringe_zero] at h1
          exact Option.some.inj (h1.symm.trans h2)
        rw [outdegree, hsub]
        exact iht v
      | succ j =>
        cases j with
        | zero =>
          let v : (mobileTree s).Vertex := ⟨u', by
            have h := u.2
            rw [hu] at h
            exact (mobileTree_node_isVertex_one ε t s u').mp h⟩
          have hsub : subtree u = subtree v := by
            have h1 := fringe_subtree u
            have h2 := fringe_subtree v
            rw [hu, mobileTree_node_fringe_one] at h1
            exact Option.some.inj (h1.symm.trans h2)
          rw [outdegree, hsub]
          exact ihs v
        | succ i =>
          exfalso
          have h := u.2
          rw [hu] at h
          exact mobileTree_node_isVertex_ge_two ε t s i u' h

/-- The binary well-labelled plane tree (a mobile) that codes a tree with increments. -/
def mobile (T : IncrementTree) : WellLabelledPlaneTree where
  tree := T.mobileTree
  label u := T.mobileLabelAt 0 u.1
  label_root := by
    simpa using mobileLabelAt_nil_root T 0
  label_first := by
    intro u h
    have hout := outdegree_mobileTree_aux T u
    have h2 : outdegree u = 2 := by omega
    have haddr : (childVertex u ⟨0, h⟩).1 = u.1 ++ [0] := rfl
    have hvert : (mobileTree T).IsVertex (u.1 ++ [0]) := by
      have hv := (childVertex u ⟨0, h⟩).2
      rwa [haddr] at hv
    obtain ⟨ε, hε⟩ := mobileLabelAt_succ_zero T u.1 0 hvert
    have hlab : T.mobileLabelAt 0 (childVertex u ⟨0, h⟩).1 =
        T.mobileLabelAt 0 u.1 + (ε : ℤ) := by
      rw [haddr]
      exact hε
    have hεge : (-1 : ℤ) ≤ (ε : ℤ) := by cases ε <;> norm_num
    show T.mobileLabelAt 0 (childVertex u ⟨0, h⟩).1 ≥ T.mobileLabelAt 0 u.1 - 1
    rw [hlab]
    omega
  label_step := by
    intro u i hi
    have hout := outdegree_mobileTree_aux T u
    have h2 : outdegree u = 2 := by omega
    have hi0 : i = 0 := by omega
    have haddr1 : (childVertex u ⟨i + 1, hi⟩).1 = u.1 ++ [1] := by
      show u.1 ++ [i + 1] = u.1 ++ [1]
      rw [show i + 1 = 1 by omega]
    have haddr0 : (childVertex u ⟨i, by omega⟩).1 = u.1 ++ [0] := by
      show u.1 ++ [i] = u.1 ++ [0]
      rw [hi0]
    have hvert1 : (mobileTree T).IsVertex (u.1 ++ [1]) := by
      have hv := (childVertex u ⟨i + 1, hi⟩).2
      rwa [haddr1] at hv
    have hvert0 : (mobileTree T).IsVertex (u.1 ++ [0]) := by
      have hv := (childVertex u ⟨i, by omega⟩).2
      rwa [haddr0] at hv
    have h1 := mobileLabelAt_succ_one T u.1 0 hvert1
    obtain ⟨ε, hε⟩ := mobileLabelAt_succ_zero T u.1 0 hvert0
    have hεle : (ε : ℤ) ≤ 1 := by cases ε <;> norm_num
    show T.mobileLabelAt 0 (childVertex u ⟨i + 1, hi⟩).1 ≥
      T.mobileLabelAt 0 (childVertex u ⟨i, by omega⟩).1 - 1
    rw [haddr1, haddr0, h1, hε]
    omega
  label_last := by
    intro u h
    have hout := outdegree_mobileTree_aux T u
    have h2 : outdegree u = 2 := by omega
    have hidx : outdegree u - 1 = 1 := by omega
    have hfin : (⟨outdegree u - 1, Nat.sub_lt h zero_lt_one⟩ : Fin (outdegree u)) =
        ⟨1, by omega⟩ := Fin.ext hidx
    have haddr : (childVertex u ⟨outdegree u - 1, Nat.sub_lt h zero_lt_one⟩).1 =
        u.1 ++ [1] := by
      show u.1 ++ [outdegree u - 1] = u.1 ++ [1]
      rw [hidx]
    have hvert1 : (mobileTree T).IsVertex (u.1 ++ [1]) := by
      have hv := (childVertex u ⟨outdegree u - 1, Nat.sub_lt h zero_lt_one⟩).2
      rwa [haddr] at hv
    have h1 := mobileLabelAt_succ_one T u.1 0 hvert1
    show T.mobileLabelAt 0 (childVertex u ⟨outdegree u - 1, Nat.sub_lt h zero_lt_one⟩).1 =
      T.mobileLabelAt 0 u.1
    rw [haddr, h1]

/-- A tree with `n` edges is coded by a tree with `2 n + 1` vertices. -/
theorem size_mobileTree (T : IncrementTree) : T.mobileTree.size = 2 * T.numNodes + 1 := by
  induction T with
  | nil => simp [mobileTree, PlaneTree.leaf]
  | node ε t s iht ihs =>
    simp only [mobileTree, PlaneTree.size_node, List.map_cons, List.sum_cons, List.map_nil,
      List.sum_nil, BinaryTree.numNodes, iht, ihs]
    omega

/-- A tree with `n` edges is coded by a tree with `n + 1` leaves. -/
theorem degreeCount_mobileTree (T : IncrementTree) :
    T.mobileTree.degreeCount 0 = T.numNodes + 1 := by
  induction T with
  | nil =>
    simp [mobileTree, PlaneTree.degreeCount, PlaneTree.degrees, PlaneTree.leaf, PlaneTree.fold_node]
  | node ε t s iht ihs =>
    have hdeg : (mobileTree (BinaryTree.node ε t s)).degrees =
        2 :: ((mobileTree t).degrees ++ (mobileTree s).degrees) := by
      simp [mobileTree, PlaneTree.degrees_node]
    rw [show (mobileTree (BinaryTree.node ε t s)).degreeCount 0 =
        List.count 0 (mobileTree (BinaryTree.node ε t s)).degrees from rfl, hdeg,
      List.count_cons_of_ne (by decide : (2 : ℕ) ≠ 0), List.count_append,
      ← PlaneTree.degreeCount, ← PlaneTree.degreeCount, iht, ihs, BinaryTree.numNodes]
    omega

/-- Every vertex of the coding tree has zero or two children. -/
theorem outdegree_mobileTree (T : IncrementTree) (u : T.mobileTree.Vertex) :
    outdegree u = 0 ∨ outdegree u = 2 := outdegree_mobileTree_aux T u

private theorem mobileLabelAt_add (T : IncrementTree) (x c : ℤ) (u : List ℕ) :
    T.mobileLabelAt (x + c) u = T.mobileLabelAt x u + c := by
  induction T generalizing x u with
  | nil => rfl
  | node ε t s iht ihs =>
    cases u with
    | nil => rfl
    | cons k u =>
      cases k with
      | zero =>
        simp only [mobileLabelAt]
        have hshift : (x + c) + (ε : ℤ) = (x + (ε : ℤ)) + c := by ring
        rw [hshift, iht (x + (ε : ℤ)) u]
      | succ j =>
        simp only [mobileLabelAt]
        exact ihs x u

private theorem vertices_mobileTree_node (ε : SignType) (t s : IncrementTree) :
    (mobileTree (BinaryTree.node ε t s)).vertices =
      [] :: ((mobileTree t).vertices.map (fun u => 0 :: u) ++
        (mobileTree s).vertices.map (fun u => 1 :: u)) := by
  simp [mobileTree, PlaneTree.vertices_node, List.mapIdx_cons]

private theorem map_mobileLabelAt_vertices (T : IncrementTree) (x : ℤ) :
    (mobileTree T).vertices.map (T.mobileLabelAt x) = T.contourLabels x := by
  induction T generalizing x with
  | nil =>
    simp [mobileTree, PlaneTree.leaf, contourLabels, mobileLabelAt]
  | node ε t s iht ihs =>
    rw [vertices_mobileTree_node, List.map_cons, List.map_append, List.map_map, List.map_map]
    simp only [Function.comp_def]
    have h0 : (fun u => mobileLabelAt (BinaryTree.node ε t s) x (0 :: u)) =
        fun u => mobileLabelAt t (x + (ε : ℤ)) u := by
      funext u
      rfl
    have h1 : (fun u => mobileLabelAt (BinaryTree.node ε t s) x (1 :: u)) =
        fun u => mobileLabelAt s x u := by
      funext u
      rfl
    rw [h0, h1, iht (x + (ε : ℤ)), ihs x]
    rfl

/-- **Depth-first order and contour.** The labels of the mobile in depth-first order are the
labels along the contour of the tree. -/
theorem mobile_label_dfsEquiv (T : IncrementTree) (j : Fin T.mobile.tree.size) :
    T.mobile.label (T.mobile.tree.dfsEquiv j) = (T.contourLabels 0).getD j 0 := by
  have hmap := map_mobileLabelAt_vertices T 0
  have hlenV : j.1 < (mobileTree T).vertices.length := by
    rw [length_vertices]
    simpa only [mobile] using j.2
  have hlabel : T.mobile.label (T.mobile.tree.dfsEquiv j) =
      T.mobileLabelAt 0 ((mobileTree T).vertices.getD j.1 []) := by
    show T.mobileLabelAt 0 (T.mobile.tree.dfsEquiv j).1 = _
    rw [dfsEquiv_apply_val, List.getD_eq_getElem (l := (mobileTree T).vertices)
      (d := []) (n := j.1) hlenV]
    rfl
  rw [hlabel]
  have h0f : T.mobileLabelAt 0 [] = 0 := mobileLabelAt_nil_root T 0
  have hgetDmap : ((mobileTree T).vertices.map (T.mobileLabelAt 0)).getD j.1 0 =
      T.mobileLabelAt 0 ((mobileTree T).vertices.getD j.1 []) := by
    simpa only [h0f] using List.getD_map (d := []) (l := (mobileTree T).vertices) (n := j.1)
      (f := T.mobileLabelAt 0)
  rw [← hgetDmap, hmap]

private def rightmostAddr : PlaneTree → List ℕ :=
  PlaneTree.fold fun cs => match cs.reverse with
    | [] => []
    | c :: _ => (cs.length - 1) :: c

private theorem rightmostAddr_mobileTree_nil : rightmostAddr (mobileTree .nil) = [] := by
  simp [rightmostAddr, mobileTree, PlaneTree.leaf, PlaneTree.fold_node]

private theorem rightmostAddr_mobileTree_node (ε : SignType) (t s : IncrementTree) :
    rightmostAddr (mobileTree (BinaryTree.node ε t s)) =
      1 :: rightmostAddr (mobileTree s) := by
  simp [rightmostAddr, mobileTree, PlaneTree.fold_node]

private theorem rightmostLeafProjection_proj (L : WellLabelledPlaneTree) (j : Fin L.tree.size) :
    (rightmostLeafProjection L j).1.1 =
      (L.tree.dfsEquiv j).1 ++ rightmostAddr (subtree (L.tree.dfsEquiv j)) := rfl

private theorem rightmostLeafProjection_zero (L : WellLabelledPlaneTree) :
    (rightmostLeafProjection L ⟨0, L.tree.size_pos⟩).1.1 = rightmostAddr L.tree := by
  rw [rightmostLeafProjection_proj]
  have hu : (L.tree.dfsEquiv ⟨0, L.tree.size_pos⟩).1 = [] := dfsEquiv_zero_val L.tree
  have hsub : subtree (L.tree.dfsEquiv ⟨0, L.tree.size_pos⟩) = L.tree := by
    have h := fringe_subtree (L.tree.dfsEquiv ⟨0, L.tree.size_pos⟩)
    rw [hu, fringe?_nil] at h
    exact (Option.some.inj h).symm
  rw [hu, hsub]
  rfl

private theorem size_mobileTree_node (ε : SignType) (t s : IncrementTree) :
    (mobileTree (BinaryTree.node ε t s)).size = 2 * t.numNodes + 2 * s.numNodes + 3 := by
  rw [size_mobileTree]
  simp only [BinaryTree.numNodes]
  ring

private theorem fin_lt_two_numNodes (T : IncrementTree) (j : Fin (mobileTree T).size) :
    j.1 < 2 * T.numNodes + 1 := (j.2).trans_eq (size_mobileTree T)

private theorem getElem?_cons_add_one {α : Type*} (a : α) (l : List α) (i : ℕ) :
    (a :: l)[1 + i]? = l[i]? := by
  rw [Nat.add_comm 1 i]
  rfl

private theorem dfsEquiv_mobileTree_node_zero (ε : SignType) (t s : IncrementTree) :
    ((mobileTree (BinaryTree.node ε t s)).dfsEquiv
      ⟨0, (mobileTree (BinaryTree.node ε t s)).size_pos⟩).1 = [] := by
  have h := getElem?_vertices_dfsEquiv (mobileTree (BinaryTree.node ε t s))
    ⟨0, (mobileTree (BinaryTree.node ε t s)).size_pos⟩
  rw [vertices_mobileTree_node] at h
  simp at h
  exact h

private def fin_mobileTree_node_t (ε : SignType) (t s : IncrementTree)
    (j : Fin (mobileTree t).size) : Fin (mobileTree (BinaryTree.node ε t s)).size :=
  ⟨1 + j.1, by
    rw [size_mobileTree_node]
    have hj := fin_lt_two_numNodes t j
    omega⟩

private def fin_mobileTree_node_s (ε : SignType) (t s : IncrementTree)
    (j : Fin (mobileTree s).size) : Fin (mobileTree (BinaryTree.node ε t s)).size :=
  ⟨1 + (mobileTree t).size + j.1, by
    rw [size_mobileTree_node]
    have ht := size_mobileTree t
    have hj := fin_lt_two_numNodes s j
    omega⟩

private theorem dfsEquiv_mobileTree_node_t (ε : SignType) (t s : IncrementTree)
    (j : Fin (mobileTree t).size) :
    ((mobileTree (BinaryTree.node ε t s)).dfsEquiv (fin_mobileTree_node_t ε t s j)).1 =
      0 :: ((mobileTree t).dfsEquiv j).1 := by
  have h := getElem?_vertices_dfsEquiv (mobileTree (BinaryTree.node ε t s))
    (fin_mobileTree_node_t ε t s j)
  have hidx : (fin_mobileTree_node_t ε t s j).1 = 1 + j.1 := rfl
  rw [hidx, vertices_mobileTree_node] at h
  have hlen : j.1 < ((mobileTree t).vertices.map (fun u => 0 :: u)).length := by
    rw [List.length_map, length_vertices]
    exact j.2
  rw [getElem?_cons_add_one] at h
  rw [List.getElem?_append_left hlen] at h
  rw [List.getElem?_map, getElem?_vertices_dfsEquiv, Option.map_some, Option.some.injEq] at h
  exact h.symm

private theorem dfsEquiv_mobileTree_node_s (ε : SignType) (t s : IncrementTree)
    (j : Fin (mobileTree s).size) :
    ((mobileTree (BinaryTree.node ε t s)).dfsEquiv (fin_mobileTree_node_s ε t s j)).1 =
      1 :: ((mobileTree s).dfsEquiv j).1 := by
  have h := getElem?_vertices_dfsEquiv (mobileTree (BinaryTree.node ε t s))
    (fin_mobileTree_node_s ε t s j)
  have hidx : (fin_mobileTree_node_s ε t s j).1 = 1 + ((mobileTree t).size + j.1) := by
    show 1 + (mobileTree t).size + j.1 = 1 + ((mobileTree t).size + j.1)
    omega
  rw [hidx, vertices_mobileTree_node] at h
  have hlen : ((mobileTree t).vertices.map (fun u => 0 :: u)).length ≤
      (mobileTree t).size + j.1 := by
    rw [List.length_map, length_vertices]
    omega
  rw [getElem?_cons_add_one] at h
  rw [List.getElem?_append_right hlen] at h
  have hsub : (mobileTree t).size + j.1 -
      ((mobileTree t).vertices.map (fun u => 0 :: u)).length = j.1 := by
    rw [List.length_map, length_vertices]
    omega
  rw [hsub, List.getElem?_map, getElem?_vertices_dfsEquiv, Option.map_some,
    Option.some.injEq] at h
  exact h.symm

private theorem subtree_mobileTree_node_zero (ε : SignType) (t s : IncrementTree)
    (v : (mobileTree t).Vertex) :
    subtree (⟨0 :: v.1, (mobileTree_node_isVertex_zero ε t s v.1).mpr v.2⟩ :
      (mobileTree (BinaryTree.node ε t s)).Vertex) = subtree v := by
  apply Option.some.inj
  have h1 := fringe_subtree (⟨0 :: v.1, (mobileTree_node_isVertex_zero ε t s v.1).mpr v.2⟩ :
    (mobileTree (BinaryTree.node ε t s)).Vertex)
  have h2 := fringe_subtree v
  change (mobileTree (BinaryTree.node ε t s)).fringe? (0 :: v.1) = _ at h1
  rw [mobileTree_node_fringe_zero] at h1
  exact h1.symm.trans h2

private theorem subtree_mobileTree_node_one (ε : SignType) (t s : IncrementTree)
    (v : (mobileTree s).Vertex) :
    subtree (⟨1 :: v.1, (mobileTree_node_isVertex_one ε t s v.1).mpr v.2⟩ :
      (mobileTree (BinaryTree.node ε t s)).Vertex) = subtree v := by
  apply Option.some.inj
  have h1 := fringe_subtree (⟨1 :: v.1, (mobileTree_node_isVertex_one ε t s v.1).mpr v.2⟩ :
    (mobileTree (BinaryTree.node ε t s)).Vertex)
  have h2 := fringe_subtree v
  change (mobileTree (BinaryTree.node ε t s)).fringe? (1 :: v.1) = _ at h1
  rw [mobileTree_node_fringe_one] at h1
  exact h1.symm.trans h2

private theorem rightmostLeafProjection_mobile_node_zero (ε : SignType) (t s : IncrementTree) :
    (rightmostLeafProjection (mobile (BinaryTree.node ε t s))
      ⟨0, (mobile (BinaryTree.node ε t s)).tree.size_pos⟩).1.1 =
      1 :: (rightmostLeafProjection (mobile s)
        ⟨0, (mobile s).tree.size_pos⟩).1.1 := by
  have hL := rightmostLeafProjection_zero (mobile (BinaryTree.node ε t s))
  have hs := rightmostLeafProjection_zero (mobile s)
  change (rightmostLeafProjection (mobile (BinaryTree.node ε t s))
    ⟨0, (mobileTree (BinaryTree.node ε t s)).size_pos⟩).1.1 =
    1 :: (rightmostLeafProjection (mobile s)
      ⟨0, (mobileTree s).size_pos⟩).1.1
  rw [hL, hs]
  change rightmostAddr (mobileTree (BinaryTree.node ε t s)) = 1 :: rightmostAddr (mobileTree s)
  exact rightmostAddr_mobileTree_node ε t s

private theorem rightmostLeafProjection_mobile_node_t (ε : SignType) (t s : IncrementTree)
    (j : Fin (mobileTree t).size) :
    (rightmostLeafProjection (mobile (BinaryTree.node ε t s))
      (fin_mobileTree_node_t ε t s j)).1.1 =
      0 :: (rightmostLeafProjection (mobile t) j).1.1 := by
  have hdfs : ((mobile (BinaryTree.node ε t s)).tree.dfsEquiv
      (fin_mobileTree_node_t ε t s j)).1 = 0 :: ((mobileTree t).dfsEquiv j).1 :=
    dfsEquiv_mobileTree_node_t ε t s j
  have hvert : (mobileTree (BinaryTree.node ε t s)).IsVertex
      (0 :: ((mobileTree t).dfsEquiv j).1) :=
    (mobileTree_node_isVertex_zero ε t s _).mpr ((mobileTree t).dfsEquiv j).2
  have hu : (mobile (BinaryTree.node ε t s)).tree.dfsEquiv
      (fin_mobileTree_node_t ε t s j) =
      (⟨0 :: ((mobileTree t).dfsEquiv j).1, hvert⟩ :
        (mobileTree (BinaryTree.node ε t s)).Vertex) := Subtype.ext hdfs
  have hsub : subtree ((mobile (BinaryTree.node ε t s)).tree.dfsEquiv
      (fin_mobileTree_node_t ε t s j)) = subtree ((mobileTree t).dfsEquiv j) := by
    rw [hu]
    exact subtree_mobileTree_node_zero ε t s ((mobileTree t).dfsEquiv j)
  rw [rightmostLeafProjection_proj (mobile (BinaryTree.node ε t s))
    (fin_mobileTree_node_t ε t s j)]
  rw [hdfs, hsub]
  change (0 :: ((mobileTree t).dfsEquiv j).1) ++
      rightmostAddr (subtree ((mobileTree t).dfsEquiv j)) =
    0 :: (rightmostLeafProjection (mobile t) j).1.1
  rw [show (0 :: ((mobileTree t).dfsEquiv j).1) ++
      rightmostAddr (subtree ((mobileTree t).dfsEquiv j)) =
      0 :: (((mobileTree t).dfsEquiv j).1 ++
        rightmostAddr (subtree ((mobileTree t).dfsEquiv j))) from rfl]
  have ht := rightmostLeafProjection_proj (mobile t) j
  change ((mobileTree t).dfsEquiv j).1 ++
      rightmostAddr (subtree ((mobileTree t).dfsEquiv j)) =
      (rightmostLeafProjection (mobile t) j).1.1 at ht
  rw [ht]

private theorem rightmostLeafProjection_mobile_node_s (ε : SignType) (t s : IncrementTree)
    (j : Fin (mobileTree s).size) :
    (rightmostLeafProjection (mobile (BinaryTree.node ε t s))
      (fin_mobileTree_node_s ε t s j)).1.1 =
      1 :: (rightmostLeafProjection (mobile s) j).1.1 := by
  have hdfs : ((mobile (BinaryTree.node ε t s)).tree.dfsEquiv
      (fin_mobileTree_node_s ε t s j)).1 = 1 :: ((mobileTree s).dfsEquiv j).1 :=
    dfsEquiv_mobileTree_node_s ε t s j
  have hvert : (mobileTree (BinaryTree.node ε t s)).IsVertex
      (1 :: ((mobileTree s).dfsEquiv j).1) :=
    (mobileTree_node_isVertex_one ε t s _).mpr ((mobileTree s).dfsEquiv j).2
  have hu : (mobile (BinaryTree.node ε t s)).tree.dfsEquiv
      (fin_mobileTree_node_s ε t s j) =
      (⟨1 :: ((mobileTree s).dfsEquiv j).1, hvert⟩ :
        (mobileTree (BinaryTree.node ε t s)).Vertex) := Subtype.ext hdfs
  have hsub : subtree ((mobile (BinaryTree.node ε t s)).tree.dfsEquiv
      (fin_mobileTree_node_s ε t s j)) = subtree ((mobileTree s).dfsEquiv j) := by
    rw [hu]
    exact subtree_mobileTree_node_one ε t s ((mobileTree s).dfsEquiv j)
  rw [rightmostLeafProjection_proj (mobile (BinaryTree.node ε t s))
    (fin_mobileTree_node_s ε t s j)]
  rw [hdfs, hsub]
  change (1 :: ((mobileTree s).dfsEquiv j).1) ++
      rightmostAddr (subtree ((mobileTree s).dfsEquiv j)) =
    1 :: (rightmostLeafProjection (mobile s) j).1.1
  rw [show (1 :: ((mobileTree s).dfsEquiv j).1) ++
      rightmostAddr (subtree ((mobileTree s).dfsEquiv j)) =
      1 :: (((mobileTree s).dfsEquiv j).1 ++
        rightmostAddr (subtree ((mobileTree s).dfsEquiv j))) from rfl]
  have hs := rightmostLeafProjection_proj (mobile s) j
  change ((mobileTree s).dfsEquiv j).1 ++
      rightmostAddr (subtree ((mobileTree s).dfsEquiv j)) =
      (rightmostLeafProjection (mobile s) j).1.1 at hs
  rw [hs]

private def raiseFirst : List ℕ → List ℕ
  | [] => []
  | i :: u => (i + 1) :: u

private theorem map_raiseFirst_cons (i : ℕ) (l : List (List ℕ)) :
    (l.map (List.cons i)).map raiseFirst = l.map (List.cons (i + 1)) := by
  have h : (raiseFirst ∘ List.cons i) = List.cons (i + 1) := by
    funext v
    cases v <;> rfl
  rw [List.map_map, h]

private theorem map_raiseFirst_block (i : ℕ) (c : PlaneTree) :
    List.map raiseFirst (c.vertexContour.map (List.cons i) ++ [[]]) =
      c.vertexContour.map (List.cons (i + 1)) ++ [[]] := by
  rw [List.map_append, List.map_singleton, map_raiseFirst_cons]
  rfl

private theorem map_raiseFirst_mapIdx (cs : List PlaneTree) :
    List.map (List.map raiseFirst)
        (cs.mapIdx fun i c => c.vertexContour.map (List.cons i) ++ [[]]) =
      cs.mapIdx fun i c => c.vertexContour.map (List.cons (i + 1)) ++ [[]] := by
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    rw [List.getElem_map, List.getElem_mapIdx, List.getElem_mapIdx]
    exact map_raiseFirst_block i (cs[i]'(by simpa using hi))

private theorem map_raiseFirst_vertexContour_node (cs : List PlaneTree) :
    (PlaneTree.node cs).vertexContour.map raiseFirst =
      [] :: (cs.mapIdx fun i c => c.vertexContour.map (List.cons (i + 1)) ++ [[]]).flatten := by
  rw [PlaneTree.vertexContour_node, List.map_cons, List.map_flatten, map_raiseFirst_mapIdx]
  rfl

private theorem vertexContour_node_cons' (a : PlaneTree) (cs : List PlaneTree) :
    (PlaneTree.node (a :: cs)).vertexContour =
      [] :: (a.vertexContour.map (List.cons 0) ++
        (PlaneTree.node cs).vertexContour.map raiseFirst) := by
  rw [PlaneTree.vertexContour_node, List.mapIdx_cons, List.flatten_cons, List.append_assoc,
    List.singleton_append]
  rw [map_raiseFirst_vertexContour_node cs]

private theorem isVertex_node_zero' {a : PlaneTree} {cs : List PlaneTree} {v : List ℕ} :
    (PlaneTree.node (a :: cs)).IsVertex (0 :: v) ↔ a.IsVertex v := by
  simp [PlaneTree.IsVertex, PlaneTree.fringe?]

private theorem isVertex_node_succ' {a : PlaneTree} {cs : List PlaneTree} {i : ℕ} {v : List ℕ} :
    (PlaneTree.node (a :: cs)).IsVertex ((i + 1) :: v) ↔
      (PlaneTree.node cs).IsVertex (i :: v) := by
  simp [PlaneTree.IsVertex, PlaneTree.fringe?]

private theorem isVertex_node_raiseFirst {a : PlaneTree} {cs : List PlaneTree} {u : List ℕ} :
    (PlaneTree.node (a :: cs)).IsVertex (raiseFirst u) ↔ (PlaneTree.node cs).IsVertex u := by
  cases u with
  | nil => simp [raiseFirst, PlaneTree.isVertex_nil]
  | cons i v =>
    rw [raiseFirst, isVertex_node_succ']

private theorem isLeaf_mobileTree_nil_iff (u : List ℕ) :
    (mobileTree .nil).IsLeaf u ↔ u = [] := by
  cases u with
  | nil => simp [mobileTree, PlaneTree.IsLeaf, PlaneTree.leaf, PlaneTree.fringe?]
  | cons i u => simp [mobileTree, PlaneTree.IsLeaf, PlaneTree.leaf, PlaneTree.fringe?]

private theorem isLeaf_mobileTree_node_zero (ε : SignType) (t s : IncrementTree) (u : List ℕ) :
    (mobileTree (BinaryTree.node ε t s)).IsLeaf (0 :: u) ↔ (mobileTree t).IsLeaf u := by
  change (mobileTree (BinaryTree.node ε t s)).fringe? (0 :: u) = some PlaneTree.leaf ↔
    (mobileTree t).fringe? u = some PlaneTree.leaf
  rw [mobileTree_node_fringe_zero]

private theorem isLeaf_mobileTree_node_one (ε : SignType) (t s : IncrementTree) (u : List ℕ) :
    (mobileTree (BinaryTree.node ε t s)).IsLeaf (1 :: u) ↔ (mobileTree s).IsLeaf u := by
  change (mobileTree (BinaryTree.node ε t s)).fringe? (1 :: u) = some PlaneTree.leaf ↔
    (mobileTree s).fringe? u = some PlaneTree.leaf
  rw [mobileTree_node_fringe_one]

private theorem isLeaf_mobileTree_node_ge_two (ε : SignType) (t s : IncrementTree) (i : ℕ)
    (u : List ℕ) : ¬ (mobileTree (BinaryTree.node ε t s)).IsLeaf ((i + 2) :: u) := by
  rw [PlaneTree.IsLeaf, mobileTree_node_fringe_ge_two]
  simp

private theorem isLeaf_mobileTree_node_root (ε : SignType) (t s : IncrementTree) :
    ¬ (mobileTree (BinaryTree.node ε t s)).IsLeaf [] := by
  simp [mobileTree, PlaneTree.IsLeaf, PlaneTree.fringe?, PlaneTree.leaf]

private theorem leaf_mobileTree_node_cases (ε : SignType) (t s : IncrementTree) (u : List ℕ)
    (h : (mobileTree (BinaryTree.node ε t s)).IsLeaf u) :
    (∃ v, u = 0 :: v ∧ (mobileTree t).IsLeaf v) ∨
      (∃ v, u = 1 :: v ∧ (mobileTree s).IsLeaf v) := by
  cases u with
  | nil => exact absurd h (isLeaf_mobileTree_node_root ε t s)
  | cons k u =>
    cases k with
    | zero =>
      left
      exact ⟨u, rfl, (isLeaf_mobileTree_node_zero ε t s u).mp h⟩
    | succ j =>
      cases j with
      | zero =>
        right
        exact ⟨u, rfl, (isLeaf_mobileTree_node_one ε t s u).mp h⟩
      | succ i =>
        exact absurd h (isLeaf_mobileTree_node_ge_two ε t s i u)

private def leafAddress : IncrementTree → List ℕ → List ℕ
  | .nil, _ => []
  | .node _ t _, 0 :: u => 0 :: leafAddress t u
  | .node _ _ s, (_ + 1) :: u => raiseFirst (leafAddress s u)
  | .node _ _ _, _ => []

private theorem leafAddress_isVertex (T : IncrementTree) (u : List ℕ)
    (hu : (mobileTree T).IsLeaf u) : T.plane.IsVertex (leafAddress T u) := by
  induction T generalizing u with
  | nil =>
    have hu0 : u = [] := (isLeaf_mobileTree_nil_iff u).mp hu
    subst hu0
    simp [leafAddress, plane, PlaneTree.isVertex_nil]
  | node ε t s iht ihs =>
    cases u with
    | nil =>
      exfalso
      exact isLeaf_mobileTree_node_root ε t s hu
    | cons k u =>
      cases k with
      | zero =>
        have hu' := (isLeaf_mobileTree_node_zero ε t s u).mp hu
        have hv := iht u hu'
        simp only [leafAddress]
        rw [plane]
        exact isVertex_node_zero'.mpr hv
      | succ j =>
        cases j with
        | zero =>
          have hu' := (isLeaf_mobileTree_node_one ε t s u).mp hu
          have hv := ihs u hu'
          simp only [leafAddress]
          rw [plane]
          have hv' : (PlaneTree.node (plane s).children).IsVertex (leafAddress s u) := by
            rwa [PlaneTree.node_children]
          exact isVertex_node_raiseFirst.mpr hv'
        | succ i =>
          exfalso
          exact isLeaf_mobileTree_node_ge_two ε t s i u hu

private theorem labelAt_raiseFirst (ε : SignType) (t s : IncrementTree) (x : ℤ) (u : List ℕ) :
    labelAt (BinaryTree.node ε t s) x (raiseFirst u) = labelAt s x u := by
  cases u with
  | nil =>
    simp only [raiseFirst]
    cases s <;> rfl
  | cons i v => rfl

private theorem leafAddress_label (T : IncrementTree) (u : List ℕ) (x : ℤ)
    (hu : (mobileTree T).IsLeaf u) :
    T.mobileLabelAt x u = T.labelAt x (leafAddress T u) := by
  induction T generalizing u x with
  | nil =>
    have hu0 : u = [] := (isLeaf_mobileTree_nil_iff u).mp hu
    subst hu0
    simp [mobileLabelAt, labelAt]
  | node ε t s iht ihs =>
    cases u with
    | nil =>
      exfalso
      exact isLeaf_mobileTree_node_root ε t s hu
    | cons k u =>
      cases k with
      | zero =>
        have hu' := (isLeaf_mobileTree_node_zero ε t s u).mp hu
        have h := iht u (x + (ε : ℤ)) hu'
        simp only [leafAddress, mobileLabelAt, labelAt]
        exact h
      | succ j =>
        cases j with
        | zero =>
          have hu' := (isLeaf_mobileTree_node_one ε t s u).mp hu
          have h := ihs u x hu'
          simp only [leafAddress, mobileLabelAt]
          rw [h, labelAt_raiseFirst]
        | succ i =>
          exfalso
          exact isLeaf_mobileTree_node_ge_two ε t s i u hu

private theorem raiseFirst_injective : Function.Injective raiseFirst := by
  intro a b h
  cases a with
  | nil =>
    cases b with
    | nil => rfl
    | cons j v =>
      simp [raiseFirst] at h
  | cons i u =>
    cases b with
    | nil => simp [raiseFirst] at h
    | cons j v =>
      simp only [raiseFirst, List.cons.injEq, Nat.add_right_cancel_iff] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl

private theorem raiseFirst_ne_zero_cons (a : List ℕ) (b : List ℕ) :
    raiseFirst a ≠ 0 :: b := by
  cases a with
  | nil => simp [raiseFirst]
  | cons i v => simp [raiseFirst]

private def leafToVertex (T : IncrementTree) (u : LeafVertex (mobileTree T)) : T.plane.Vertex :=
  ⟨leafAddress T u.1.1, leafAddress_isVertex T u.1.1 u.2⟩

private theorem leafToVertex_injective (T : IncrementTree) :
    Function.Injective (leafToVertex T) := by
  intro u v h
  induction T with
  | nil =>
    have hu : u.1.1 = [] := (isLeaf_mobileTree_nil_iff u.1.1).mp u.2
    have hv : v.1.1 = [] := (isLeaf_mobileTree_nil_iff v.1.1).mp v.2
    exact Subtype.ext (Subtype.ext (hu.trans hv.symm))
  | node ε t s iht ihs =>
    have hval : leafAddress (BinaryTree.node ε t s) u.1.1 =
        leafAddress (BinaryTree.node ε t s) v.1.1 := congrArg Subtype.val h
    rcases leaf_mobileTree_node_cases ε t s u.1.1 u.2 with ⟨au, hu, hleafu⟩ |
        ⟨au, hu, hleafu⟩
    · rcases leaf_mobileTree_node_cases ε t s v.1.1 v.2 with ⟨av, hv, hleafv⟩ |
          ⟨av, hv, hleafv⟩
      · rw [hu, hv] at hval
        simp only [leafAddress, List.cons.injEq, true_and] at hval
        let u' : LeafVertex (mobileTree t) := ⟨⟨au, hleafu.isVertex⟩, hleafu⟩
        let v' : LeafVertex (mobileTree t) := ⟨⟨av, hleafv.isVertex⟩, hleafv⟩
        have hval' : leafToVertex t u' = leafToVertex t v' := Subtype.ext hval
        have huv : u' = v' := @iht u' v' hval'
        have hau : au = av := congrArg (fun w : LeafVertex (mobileTree t) => w.1.1) huv
        exact Subtype.ext (Subtype.ext (by rw [hu, hv, hau]))
      · rw [hu, hv] at hval
        simp only [leafAddress] at hval
        exfalso
        exact raiseFirst_ne_zero_cons _ _ hval.symm
    · rcases leaf_mobileTree_node_cases ε t s v.1.1 v.2 with ⟨av, hv, hleafv⟩ |
          ⟨av, hv, hleafv⟩
      · rw [hu, hv] at hval
        simp only [leafAddress] at hval
        exfalso
        exact raiseFirst_ne_zero_cons _ _ hval
      · rw [hu, hv] at hval
        simp only [leafAddress] at hval
        have hraise : leafAddress s au = leafAddress s av := raiseFirst_injective hval
        let u' : LeafVertex (mobileTree s) := ⟨⟨au, hleafu.isVertex⟩, hleafu⟩
        let v' : LeafVertex (mobileTree s) := ⟨⟨av, hleafv.isVertex⟩, hleafv⟩
        have hraise' : leafToVertex s u' = leafToVertex s v' := Subtype.ext hraise
        have huv : u' = v' := @ihs u' v' hraise'
        have hau : au = av := congrArg (fun w : LeafVertex (mobileTree s) => w.1.1) huv
        exact Subtype.ext (Subtype.ext (by rw [hu, hv, hau]))

private theorem natCard_leaves (t : PlaneTree) : Nat.card (LeafVertex t) = t.degreeCount 0 := by
  classical
  let E : LeafVertex t ≃ {u // u ∈ t.vertices.toFinset.filter (fun u => t.IsLeaf u)} :=
    { toFun := fun v => ⟨v.1.1, Finset.mem_filter.mpr
        ⟨List.mem_toFinset.mpr ((mem_vertices_iff t v.1.1).mpr v.1.2), v.2⟩⟩
      invFun := fun u =>
        have hu := Finset.mem_filter.mp u.2
        ⟨⟨u.1, (mem_vertices_iff t u.1).mp (List.mem_toFinset.mp hu.1)⟩, hu.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let degree (a : List ℕ) := ((t.fringe? a).map PlaneTree.rootDegree).getD 0
  have hd : t.degrees = t.vertices.map degree := by
    have h := congrArg (List.map (fun d : Option ℕ => d.getD 0))
      (map_fringe?_vertices_rootDegree t)
    simpa [degree, List.map_map, Function.comp_def] using h.symm
  calc
    Nat.card (LeafVertex t) = (t.vertices.toFinset.filter (fun u => t.IsLeaf u)).card := by
      rw [Nat.card_congr E, Nat.card_eq_fintype_card, Fintype.card_coe]
    _ = List.countP (fun u => decide (t.IsLeaf u)) t.vertices :=
      (nodup_vertices t).card_eq_countP
    _ = t.degreeCount 0 := by
      rw [PlaneTree.degreeCount, hd, List.count, List.countP_map]
      apply List.countP_congr
      intro a ha
      obtain ⟨r, hr⟩ := (mem_vertices_iff t a).mp ha
      have hleaf : t.IsLeaf a ↔ degree a = 0 := by
        change t.fringe? a = some leaf ↔ ((t.fringe? a).map PlaneTree.rootDegree).getD 0 = 0
        rw [hr]
        cases r with
        | node ts => simp [PlaneTree.leaf, PlaneTree.node_inj]
      simp [hleaf]

private theorem natCard_plane_Vertex (T : IncrementTree) :
    Nat.card T.plane.Vertex = T.numNodes + 1 := by
  classical
  rw [Nat.card_eq_fintype_card, BGW.ContinuumTrees.FiniteTree.card_vertex, size_plane]

private theorem leafToVertex_bijective (T : IncrementTree) :
    Function.Bijective (leafToVertex T) := by
  classical
  rw [Fintype.bijective_iff_injective_and_card (leafToVertex T)]
  refine ⟨leafToVertex_injective T, ?_⟩
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  rw [natCard_leaves (mobileTree T), degreeCount_mobileTree T, natCard_plane_Vertex T]

private theorem length_plane_vertexContour (T : IncrementTree) :
    T.plane.vertexContour.length = (mobileTree T).size := by
  rw [PlaneTree.length_vertexContour, size_plane, size_mobileTree]
  omega

private theorem fin_mobileTree_node_cases (ε : SignType) (t s : IncrementTree)
    (j : Fin (mobileTree (BinaryTree.node ε t s)).size) :
    j = ⟨0, (mobileTree (BinaryTree.node ε t s)).size_pos⟩ ∨
      (∃ jt : Fin (mobileTree t).size, j = fin_mobileTree_node_t ε t s jt) ∨
      (∃ js : Fin (mobileTree s).size, j = fin_mobileTree_node_s ε t s js) := by
  by_cases h0 : j.1 = 0
  · left
    exact Fin.ext h0
  · cases h : j.1 with
    | zero => exact absurd h h0
    | succ k =>
      by_cases hk : k < (mobileTree t).size
      · right
        left
        refine ⟨⟨k, hk⟩, Fin.ext ?_⟩
        simp only [fin_mobileTree_node_t]
        omega
      · right
        right
        have hj : j.1 < 2 * t.numNodes + 2 * s.numNodes + 3 :=
          (j.2).trans_eq (size_mobileTree_node ε t s)
        have ht := size_mobileTree t
        have hs := size_mobileTree s
        have hk' : k - (mobileTree t).size < (mobileTree s).size := by omega
        refine ⟨⟨k - (mobileTree t).size, hk'⟩, Fin.ext ?_⟩
        simp only [fin_mobileTree_node_s]
        omega

private theorem plane_node (ε : SignType) (t s : IncrementTree) :
    plane (BinaryTree.node ε t s) = PlaneTree.node (plane t :: (plane s).children) := rfl

private noncomputable def mobileProjAddr (T : IncrementTree) (j : Fin (mobileTree T).size) :
    List ℕ :=
  (rightmostLeafProjection (mobile T) j).1.1

private theorem mobileProjAddr_zero (T : IncrementTree) :
    mobileProjAddr T ⟨0, (mobileTree T).size_pos⟩ = rightmostAddr (mobileTree T) := by
  rw [mobileProjAddr]
  change (rightmostLeafProjection (mobile T) ⟨0, (mobile T).tree.size_pos⟩).1.1 =
    rightmostAddr (mobile T).tree
  exact rightmostLeafProjection_zero (mobile T)

private theorem mobileProjAddr_mobile_node_zero (ε : SignType) (t s : IncrementTree) :
    mobileProjAddr (BinaryTree.node ε t s)
      ⟨0, (mobileTree (BinaryTree.node ε t s)).size_pos⟩ =
      1 :: mobileProjAddr s ⟨0, (mobileTree s).size_pos⟩ := by
  rw [mobileProjAddr, mobileProjAddr]
  exact rightmostLeafProjection_mobile_node_zero ε t s

private theorem mobileProjAddr_mobile_node_t (ε : SignType) (t s : IncrementTree)
    (j : Fin (mobileTree t).size) :
    mobileProjAddr (BinaryTree.node ε t s) (fin_mobileTree_node_t ε t s j) =
      0 :: mobileProjAddr t j := by
  rw [mobileProjAddr, mobileProjAddr]
  exact rightmostLeafProjection_mobile_node_t ε t s j

private theorem mobileProjAddr_mobile_node_s (ε : SignType) (t s : IncrementTree)
    (j : Fin (mobileTree s).size) :
    mobileProjAddr (BinaryTree.node ε t s) (fin_mobileTree_node_s ε t s j) =
      1 :: mobileProjAddr s j := by
  rw [mobileProjAddr, mobileProjAddr]
  exact rightmostLeafProjection_mobile_node_s ε t s j

private theorem vertexContour_zero? (t : PlaneTree) : t.vertexContour[0]? = some [] := by
  cases t with
  | node ts => simp [PlaneTree.vertexContour_node]

private theorem plane_vertexContour_eq_leafAddress (T : IncrementTree)
    (j : Fin (mobileTree T).size) :
    T.plane.vertexContour[j.1]? =
      some (leafAddress T (mobileProjAddr T j)) := by
  induction T with
  | nil =>
    have hsize : (mobileTree .nil).size = 1 := by
      rw [size_mobileTree]
      simp
    have hj : j = ⟨0, (mobileTree .nil).size_pos⟩ := by
      apply Fin.ext
      show j.1 = 0
      have h : j.1 < 1 := (j.2).trans_eq hsize
      omega
    rw [hj]
    have hright : mobileProjAddr .nil ⟨0, (mobileTree .nil).size_pos⟩ = [] := by
      rw [mobileProjAddr_zero]
      exact rightmostAddr_mobileTree_nil
    rw [hright]
    simp [plane, PlaneTree.leaf, leafAddress]
  | node ε t s iht ihs =>
    rcases fin_mobileTree_node_cases ε t s j with hj | ⟨jt, hj⟩ | ⟨js, hj⟩
    · -- j = 0
      rw [hj]
      have h_s := @ihs ⟨0, (mobileTree s).size_pos⟩
      have h_s_zero : leafAddress s (mobileProjAddr s ⟨0, (mobileTree s).size_pos⟩) = [] := by
        have h := h_s
        rw [vertexContour_zero?] at h
        exact Option.some.inj h.symm
      rw [show (plane (BinaryTree.node ε t s)).vertexContour =
        [] :: ((plane t).vertexContour.map (List.cons 0) ++
          (plane s).vertexContour.map raiseFirst) from by
        rw [plane_node, vertexContour_node_cons' (plane t) (plane s).children,
          PlaneTree.node_children (plane s)]]
      simp only [List.getElem?_cons_zero, Option.some.injEq]
      rw [mobileProjAddr_mobile_node_zero]
      simp only [leafAddress, h_s_zero, raiseFirst]
    · -- j in the t block
      rw [hj]
      rw [show (plane (BinaryTree.node ε t s)).vertexContour =
        [] :: ((plane t).vertexContour.map (List.cons 0) ++
          (plane s).vertexContour.map raiseFirst) from by
        rw [plane_node, vertexContour_node_cons' (plane t) (plane s).children,
          PlaneTree.node_children (plane s)]]
      have hlen : jt.1 < ((plane t).vertexContour.map (List.cons 0)).length := by
        rw [List.length_map, length_plane_vertexContour]
        exact jt.2
      have hA := @iht jt
      rw [show (fin_mobileTree_node_t ε t s jt).1 = 1 + jt.1 from rfl]
      rw [getElem?_cons_add_one, List.getElem?_append_left hlen, List.getElem?_map, hA]
      simp only [Option.map_some]
      rw [mobileProjAddr_mobile_node_t]
      simp only [leafAddress]
    · -- j in the s block
      rw [hj]
      rw [show (plane (BinaryTree.node ε t s)).vertexContour =
        [] :: ((plane t).vertexContour.map (List.cons 0) ++
          (plane s).vertexContour.map raiseFirst) from by
        rw [plane_node, vertexContour_node_cons' (plane t) (plane s).children,
          PlaneTree.node_children (plane s)]]
      have hlen : ((plane t).vertexContour.map (List.cons 0)).length ≤
          (mobileTree t).size + js.1 := by
        rw [List.length_map, length_plane_vertexContour]
        omega
      have hsub : (mobileTree t).size + js.1 -
          ((plane t).vertexContour.map (List.cons 0)).length = js.1 := by
        rw [List.length_map, length_plane_vertexContour]
        omega
      have hidx : (fin_mobileTree_node_s ε t s js).1 =
          1 + ((mobileTree t).size + js.1) := by
        show 1 + (mobileTree t).size + js.1 = 1 + ((mobileTree t).size + js.1)
        omega
      have hB := @ihs js
      rw [hidx]
      rw [getElem?_cons_add_one, List.getElem?_append_right hlen, hsub,
        List.getElem?_map, hB]
      simp only [Option.map_some]
      rw [mobileProjAddr_mobile_node_s]
      simp only [leafAddress]

private noncomputable def leafToVertexEquiv (T : IncrementTree) :
    LeafVertex (mobileTree T) ≃ T.plane.Vertex :=
  Equiv.ofBijective (leafToVertex T) (leafToVertex_bijective T)

/-- **Leaves of the mobile and vertices of the tree.** The last leaf above the vertex `j` of the
mobile, in depth-first order, corresponds to the vertex of the tree at the corner `j`. -/
theorem exists_leafEquiv (T : IncrementTree) :
    ∃ v : LeafVertex T.mobile.tree ≃ T.plane.Vertex,
      (∀ j : Fin T.mobile.tree.size,
        T.plane.vertexContour[j.1]? = some (v (rightmostLeafProjection T.mobile j)).1) ∧
        ∀ u, T.mobile.label u.1 = T.labelAt 0 (v u).1 := by
  refine ⟨leafToVertexEquiv T, ?_, ?_⟩
  · intro j
    have hvc := plane_vertexContour_eq_leafAddress T j
    change (plane T).vertexContour[j.1]? =
      some (leafAddress T (rightmostLeafProjection T.mobile j).1.1) at hvc
    rw [hvc]
    congr 1
  · intro u
    change T.mobileLabelAt 0 u.1.1 = labelAt T 0 (leafAddress T u.1.1)
    exact leafAddress_label T u.1.1 0 u.2

private noncomputable def whiteLabel (L : WellLabelledPlaneTree) (i : Fin (L.tree.size - 1)) : ℤ :=
  L.label (bdgjsWhiteContourLeaf L ⟨i.1, by have hi := i.2; omega⟩).1

private theorem bdgjsSuccessor_eq (L : WellLabelledPlaneTree) (i : Fin (L.tree.size - 1)) :
    bdgjsSuccessor L i =
      if whiteLabel L i = minLabel L then none else
        ((List.range (L.tree.size - 1)).map fun s =>
          (⟨(i.1 + 1 + s) % (L.tree.size - 1), Nat.mod_lt _ (by have hi := i.2; omega)⟩ :
            Fin (L.tree.size - 1))).find? fun j =>
          decide (whiteLabel L j = whiteLabel L i - 1) := by
  rfl

private theorem whiteLabel_mobile (T : IncrementTree) (i : Fin (T.mobile.tree.size - 1)) :
    whiteLabel T.mobile i = (T.contourLabels 0).getD i.1 0 := by
  rw [whiteLabel, bdgjs_whiteContour_label, mobile_label_dfsEquiv]

private theorem minLabel_le_label (L : WellLabelledPlaneTree) (u : L.tree.Vertex) :
    minLabel L ≤ L.label u := by
  unfold minLabel
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩)

private theorem exists_label_eq_minLabel (L : WellLabelledPlaneTree) :
    ∃ u : L.tree.Vertex, L.label u = minLabel L := by
  have hne : (Finset.univ.image L.label).Nonempty :=
    ⟨L.label ⟨[], PlaneTree.isVertex_nil _⟩, Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩
  have hm := Finset.min'_mem (Finset.univ.image L.label) hne
  rcases Finset.mem_image.mp hm with ⟨u, _, hu⟩
  exact ⟨u, hu⟩

private theorem getD_mem_contourLabels (T : IncrementTree) {k : ℕ}
    (hk : k < (T.contourLabels 0).length) :
    (T.contourLabels 0).getD k 0 ∈ T.contourLabels 0 := by
  rw [List.getD_eq_getElem (l := T.contourLabels 0) (d := 0) (n := k) hk]
  exact List.getElem_mem _

private theorem length_contourLabels_eq_mobile_size (T : IncrementTree) :
    (T.contourLabels 0).length = T.mobile.tree.size := by
  rw [length_contourLabels]
  change 2 * T.numNodes + 1 = (mobileTree T).size
  rw [size_mobileTree]

private theorem minLabel_mobile_le_mem (T : IncrementTree) {y : ℤ}
    (hy : y ∈ T.contourLabels 0) : minLabel T.mobile ≤ y := by
  obtain ⟨k, hk, hky⟩ := List.getElem_of_mem hy
  have hsize : k < T.mobile.tree.size := by
    rw [← length_contourLabels_eq_mobile_size T]
    exact hk
  let j : Fin T.mobile.tree.size := ⟨k, hsize⟩
  have hlen : j.1 < (T.contourLabels 0).length := by
    rw [length_contourLabels_eq_mobile_size]
    exact j.2
  have hlabel := mobile_label_dfsEquiv T j
  have hgetD : (T.contourLabels 0).getD j.1 0 = y := by
    rw [List.getD_eq_getElem (l := T.contourLabels 0) (d := 0) (n := j.1) hlen]
    exact hky
  calc
    minLabel T.mobile ≤ T.mobile.label (T.mobile.tree.dfsEquiv j) :=
      minLabel_le_label T.mobile _
    _ = (T.contourLabels 0).getD j.1 0 := hlabel
    _ = y := hgetD

private theorem minLabel_mobile_mem_contourLabels (T : IncrementTree) :
    minLabel T.mobile ∈ T.contourLabels 0 := by
  obtain ⟨u, hu⟩ := exists_label_eq_minLabel T.mobile
  let j : Fin T.mobile.tree.size := T.mobile.tree.dfsEquiv.symm u
  have hlabel : T.mobile.label (T.mobile.tree.dfsEquiv j) = (T.contourLabels 0).getD j.1 0 :=
    mobile_label_dfsEquiv T j
  have hlabel' : T.mobile.label (T.mobile.tree.dfsEquiv j) = minLabel T.mobile := by
    change T.mobile.label (T.mobile.tree.dfsEquiv (T.mobile.tree.dfsEquiv.symm u)) =
      minLabel T.mobile
    rw [Equiv.apply_symm_apply]
    exact hu
  have hmin : (T.contourLabels 0).getD j.1 0 = minLabel T.mobile := by
    rw [← hlabel]
    exact hlabel'
  rw [← hmin]
  apply getD_mem_contourLabels
  rw [length_contourLabels_eq_mobile_size]
  exact j.2

private theorem whiteLabel_mobile_min_iff (T : IncrementTree)
    (i : Fin (T.mobile.tree.size - 1)) :
    whiteLabel T.mobile i = minLabel T.mobile ↔
      ∀ y ∈ T.contourLabels 0, (T.contourLabels 0).getD i.1 0 ≤ y := by
  rw [whiteLabel_mobile]
  constructor
  · intro h y hy
    rw [h]
    exact minLabel_mobile_le_mem T hy
  · intro h
    have hlen : i.1 < (T.contourLabels 0).length := by
      rw [length_contourLabels_eq_mobile_size]
      have hi := i.2
      have hs : T.mobile.tree.size - 1 < T.mobile.tree.size := by
        have hp : 0 < T.mobile.tree.size := T.mobile.tree.size_pos
        omega
      omega
    have h1 : (T.contourLabels 0).getD i.1 0 ≤ minLabel T.mobile :=
      h _ (minLabel_mobile_mem_contourLabels T)
    have h2 : minLabel T.mobile ≤ (T.contourLabels 0).getD i.1 0 :=
      minLabel_mobile_le_mem T (getD_mem_contourLabels T hlen)
    omega

private theorem contourLabels_head? (T : IncrementTree) (x : ℤ) :
    (T.contourLabels x).head? = some x := by
  cases T <;> simp [contourLabels]

private theorem contourLabels_ne_nil (T : IncrementTree) (x : ℤ) :
    T.contourLabels x ≠ [] := by
  cases T <;> simp [contourLabels]

private theorem contourLabels_getLast? (T : IncrementTree) (x : ℤ) :
    (T.contourLabels x).getLast? = some x := by
  induction T generalizing x with
  | nil => simp [contourLabels]
  | node ε t s iht ihs =>
    rw [show contourLabels (BinaryTree.node ε t s) x =
      x :: (contourLabels t (x + (ε : ℤ)) ++ contourLabels s x) from rfl]
    have hs : contourLabels s x ≠ [] := contourLabels_ne_nil s x
    have htail : contourLabels t (x + (ε : ℤ)) ++ contourLabels s x ≠ [] :=
      List.append_ne_nil_of_right_ne_nil _ hs
    rw [List.getLast?_cons_of_ne_nil htail, List.getLast?_append]
    simp [ihs]

private theorem contourLabels_getD_last (T : IncrementTree) (x : ℤ) :
    (T.contourLabels x).getD (2 * T.numNodes) 0 = x := by
  have hlen : (T.contourLabels x).length = 2 * T.numNodes + 1 :=
    length_contourLabels T x
  have hlt : 2 * T.numNodes < (T.contourLabels x).length := by omega
  have hne : T.contourLabels x ≠ [] := contourLabels_ne_nil T x
  have hgt : (T.contourLabels x).getLast hne = x := by
    have h := contourLabels_getLast? T x
    rw [List.getLast?_eq_some_getLast hne] at h
    exact Option.some.inj h
  have h' : (T.contourLabels x)[2 * T.numNodes]'hlt =
      (T.contourLabels x).getLast hne := by
    rw [List.getLast_eq_getElem hne]
    congr 1
    omega
  rw [List.getD_eq_getElem (l := T.contourLabels x) (d := 0) (n := 2 * T.numNodes) hlt]
  exact h'.trans hgt

private theorem contourLabels_isChain (T : IncrementTree) (x : ℤ) :
    (T.contourLabels x).IsChain (fun a b : ℤ => b ≥ a - 1) := by
  induction T generalizing x with
  | nil => simp [contourLabels]
  | node ε t s iht ihs =>
    rw [show contourLabels (BinaryTree.node ε t s) x =
      x :: (contourLabels t (x + (ε : ℤ)) ++ contourLabels s x) from rfl]
    set A := contourLabels t (x + (ε : ℤ))
    set B := contourLabels s x
    have hA : A.IsChain (fun a b : ℤ => b ≥ a - 1) := iht (x + (ε : ℤ))
    have hB : B.IsChain (fun a b : ℤ => b ≥ a - 1) := ihs x
    have hAhead : A.head? = some (x + (ε : ℤ)) := contourLabels_head? t _
    have hAlast : A.getLast? = some (x + (ε : ℤ)) := contourLabels_getLast? t _
    have hBhead : B.head? = some x := contourLabels_head? s x
    have hAne : A ≠ [] := contourLabels_ne_nil t _
    have hεge : (-1 : ℤ) ≤ (ε : ℤ) := by cases ε <;> norm_num
    have hεle : (ε : ℤ) ≤ 1 := by cases ε <;> norm_num
    have hxA : (x :: A).IsChain (fun a b : ℤ => b ≥ a - 1) :=
      List.IsChain.cons hA (by
        intro y hy
        rw [hAhead] at hy
        simp only [Option.mem_def, Option.some.injEq] at hy
        subst hy
        omega)
    have hcross : ∀ a ∈ (x :: A).getLast?,
        ∀ b ∈ B.head?, b ≥ a - 1 := by
      intro a ha b hb
      rw [List.getLast?_cons_of_ne_nil hAne, hAlast] at ha
      rw [hBhead] at hb
      simp only [Option.mem_def, Option.some.injEq] at ha hb
      subst ha
      subst hb
      omega
    have hchain := List.IsChain.append hxA hB hcross
    simpa only [List.cons_append] using hchain

private theorem contourLabels_step (T : IncrementTree) (x : ℤ) {k : ℕ}
    (hk : k + 1 < (T.contourLabels x).length) :
    (T.contourLabels x).getD (k + 1) 0 ≥ (T.contourLabels x).getD k 0 - 1 := by
  have hk0 : k < (T.contourLabels x).length := by omega
  have hrel := List.isChain_iff_getElem.mp (contourLabels_isChain T x) k hk
  rw [List.getD_eq_getElem (l := T.contourLabels x) (d := 0) (n := k) hk0,
    List.getD_eq_getElem (l := T.contourLabels x) (d := 0) (n := k + 1) hk]
  exact hrel

private theorem contourLabels_cyclic_step (T : IncrementTree) (t : ℕ)
    (ht : t < 2 * T.numNodes) :
    (T.contourLabels 0).getD ((t + 1) % (2 * T.numNodes)) 0 ≥
      (T.contourLabels 0).getD t 0 - 1 := by
  have hlen : (T.contourLabels 0).length = 2 * T.numNodes + 1 :=
    length_contourLabels T 0
  by_cases hlast : t + 1 = 2 * T.numNodes
  · have hmod : (t + 1) % (2 * T.numNodes) = 0 := by rw [hlast, Nat.mod_self]
    rw [hmod]
    have hstep := contourLabels_step T 0 (k := t) (by omega)
    have hlast_val : (T.contourLabels 0).getD (t + 1) 0 = 0 := by
      rw [hlast]
      exact contourLabels_getD_last T 0
    have hzero : (T.contourLabels 0).getD 0 0 = 0 := by
      have hlen0 : 0 < (T.contourLabels 0).length := by
        rw [length_contourLabels]
        omega
      rw [List.getD_eq_getElem (l := T.contourLabels 0) (d := 0) (n := 0) hlen0]
      have hhead := contourLabels_head? T 0
      rw [List.head?_eq_getElem?] at hhead
      rw [List.getElem?_eq_getElem hlen0] at hhead
      exact Option.some.inj hhead
    have hstep' : (0 : ℤ) ≥ (T.contourLabels 0).getD t 0 - 1 := by
      simpa only [hlast_val] using hstep
    rw [hzero]
    exact hstep'
  · have hlt : t + 1 < 2 * T.numNodes := by omega
    have hmod : (t + 1) % (2 * T.numNodes) = t + 1 := Nat.mod_eq_of_lt hlt
    rw [hmod]
    exact contourLabels_step T 0 (k := t) (by omega)

private theorem mobile_size_sub_one_eq (T : IncrementTree) :
    T.mobile.tree.size - 1 = 2 * T.numNodes := by
  change (mobileTree T).size - 1 = 2 * T.numNodes
  rw [size_mobileTree]
  omega

private theorem contourLabels_cyclic_step_M (T : IncrementTree) (t : ℕ)
    (ht : t < T.mobile.tree.size - 1) :
    (T.contourLabels 0).getD ((t + 1) % (T.mobile.tree.size - 1)) 0 ≥
      (T.contourLabels 0).getD t 0 - 1 := by
  have hM := mobile_size_sub_one_eq T
  have ht' : t < 2 * T.numNodes := by omega
  simpa only [← hM] using contourLabels_cyclic_step T t ht'

private def cyclicList (T : IncrementTree) (i : Fin (T.mobile.tree.size - 1)) :
    List (Fin (T.mobile.tree.size - 1)) :=
  (List.range (T.mobile.tree.size - 1)).map fun s =>
    ⟨(i.1 + 1 + s) % (T.mobile.tree.size - 1),
      Nat.mod_lt _ (by have hi := i.2; omega)⟩

private theorem cyclicList_length (T : IncrementTree) (i : Fin (T.mobile.tree.size - 1)) :
    (cyclicList T i).length = T.mobile.tree.size - 1 := by
  simp [cyclicList]

private theorem cyclicList_getElem (T : IncrementTree) (i : Fin (T.mobile.tree.size - 1))
    {s : ℕ} (hs : s < T.mobile.tree.size - 1) :
    ((cyclicList T i)[s]'(by rw [cyclicList_length]; exact hs)).1 =
      (i.1 + 1 + s) % (T.mobile.tree.size - 1) := by
  simp [cyclicList]

private def cyclicPred (T : IncrementTree) (i j : Fin (T.mobile.tree.size - 1)) : Bool :=
  decide ((T.contourLabels 0).getD j.1 0 = (T.contourLabels 0).getD i.1 0 - 1)

private theorem find_cyclic_iff_M (T : IncrementTree)
    (i j : Fin (T.mobile.tree.size - 1)) :
    (cyclicList T i).find? (cyclicPred T i) = some j ↔
      ∃ m ∈ Finset.Icc 1 (T.mobile.tree.size - 1),
        j.1 = (i.1 + m) % (T.mobile.tree.size - 1) ∧
        (T.contourLabels 0).getD j.1 0 = (T.contourLabels 0).getD i.1 0 - 1 ∧
        ∀ k < m, (T.contourLabels 0).getD i.1 0 ≤
          (T.contourLabels 0).getD ((i.1 + k) % (T.mobile.tree.size - 1)) 0 := by
  have hiM : i.1 < T.mobile.tree.size - 1 := i.2
  have hMpos : 0 < T.mobile.tree.size - 1 := by omega
  have hlenl : (cyclicList T i).length = T.mobile.tree.size - 1 :=
    cyclicList_length T i
  have getElem_eq_of_look {s : ℕ} {x : Fin (T.mobile.tree.size - 1)}
      (h : (cyclicList T i)[s]? = some x)
      (hs : s < (cyclicList T i).length) :
      (cyclicList T i)[s]'hs = x := by
    rw [List.getElem?_eq_getElem hs] at h
    exact Option.some.inj h
  constructor
  · intro hfind
    rcases List.find?_eq_some_iff_append.mp hfind with ⟨hpj, as, bs, hsplit, hnotp⟩
    have has_len : as.length < T.mobile.tree.size - 1 := by
      have h : as.length < (cyclicList T i).length := by rw [hsplit]; simp
      omega
    have hm_mem : as.length + 1 ∈ Finset.Icc 1 (T.mobile.tree.size - 1) :=
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hjval : j.1 = (i.1 + (as.length + 1)) % (T.mobile.tree.size - 1) := by
      have hlook : (cyclicList T i)[as.length]? = some j := by
        rw [hsplit]
        simp
      have hj_eq : j = (cyclicList T i)[as.length]'(by rw [hlenl]; exact has_len) :=
        (getElem_eq_of_look hlook (by rw [hlenl]; exact has_len)).symm
      rw [hj_eq, cyclicList_getElem T i has_len]
      congr 1
      omega
    have hjlabel : (T.contourLabels 0).getD j.1 0 =
        (T.contourLabels 0).getD i.1 0 - 1 := by
      exact of_decide_eq_true hpj
    have hlook_s : ∀ s < as.length,
        (cyclicList T i)[s]? = as[s]? := by
      intro s hs
      rw [hsplit]
      exact List.getElem?_append_left (by omega)
    have hprev : ∀ k < as.length + 1,
        (T.contourLabels 0).getD i.1 0 ≤
          (T.contourLabels 0).getD ((i.1 + k) % (T.mobile.tree.size - 1)) 0 := by
      intro k hk
      by_cases hk0 : k = 0
      · subst hk0
        rw [Nat.add_zero, Nat.mod_eq_of_lt hiM]
      · have hk1 : 1 ≤ k := by omega
        let s := k - 1
        have hs_len : s < as.length := by omega
        have hls_eq : (cyclicList T i)[s]'(by rw [hlenl]; omega) =
            as[s]'(by omega) := by
          have hlook := hlook_s s hs_len
          rw [List.getElem?_eq_getElem (by rw [hlenl]; omega),
            List.getElem?_eq_getElem (by omega : s < as.length)] at hlook
          exact Option.some.inj hlook
        have hmem_as : (cyclicList T i)[s]'(by rw [hlenl]; omega) ∈ as := by
          rw [hls_eq]
          exact List.getElem_mem _
        have hnotp_s := hnotp ((cyclicList T i)[s]'(by rw [hlenl]; omega)) hmem_as
        have hp_false : cyclicPred T i ((cyclicList T i)[s]'(by rw [hlenl]; omega)) = false := by
          simpa using hnotp_s
        have hnot_eq : ¬ ((T.contourLabels 0).getD
            ((cyclicList T i)[s]'(by rw [hlenl]; omega)).1 0 =
            (T.contourLabels 0).getD i.1 0 - 1) :=
          decide_eq_false_iff_not.mp hp_false
        have hls_val : ((cyclicList T i)[s]'(by rw [hlenl]; omega)).1 =
            (i.1 + k) % (T.mobile.tree.size - 1) := by
          rw [cyclicList_getElem T i (by omega)]
          congr 1
          omega
        by_contra hlt
        have hlt' : (T.contourLabels 0).getD ((i.1 + k) % (T.mobile.tree.size - 1)) 0 <
            (T.contourLabels 0).getD i.1 0 := by omega
        let Q (s' : ℕ) : Prop :=
          ∃ hs' : s' < as.length,
            (T.contourLabels 0).getD
              ((cyclicList T i)[s']'(by rw [hlenl]; exact lt_of_lt_of_le hs' has_len.le)).1 0 <
              (T.contourLabels 0).getD i.1 0
        have hex : ∃ s', Q s' := by
          refine ⟨s, hs_len, ?_⟩
          rwa [hls_val]
        let s0 := Nat.find hex
        have hs0_spec := Nat.find_spec hex
        rcases hs0_spec with ⟨hs0_len, hs0_lt⟩
        have hs0_len' : s0 < (cyclicList T i).length := by rw [hlenl]; omega
        have hs0_lt' : (T.contourLabels 0).getD
            ((cyclicList T i)[s0]'hs0_len').1 0 <
            (T.contourLabels 0).getD i.1 0 := hs0_lt
        have hmin_prev : ∀ s' (hs' : s' < s0),
            (T.contourLabels 0).getD i.1 0 ≤
              (T.contourLabels 0).getD
                ((cyclicList T i)[s']'(by rw [hlenl]; omega)).1 0 := by
          intro s' hs'
          have hs'_len : s' < as.length := by omega
          have hnot := Nat.find_min hex hs'
          simp only [Q, not_lt, not_exists] at hnot
          have hge := hnot hs'_len
          omega
        have hlabel_s0_eq : (T.contourLabels 0).getD
            ((cyclicList T i)[s0]'hs0_len').1 0 =
            (T.contourLabels 0).getD i.1 0 - 1 := by
          have hls0_val : ((cyclicList T i)[s0]'hs0_len').1 =
              (i.1 + 1 + s0) % (T.mobile.tree.size - 1) :=
            cyclicList_getElem T i (by omega)
          rw [hls0_val]
          by_cases hs0_zero : s0 = 0
          · have hval0 : ((cyclicList T i)[s0]'hs0_len').1 =
                (i.1 + 1) % (T.mobile.tree.size - 1) := by
              rw [hls0_val, hs0_zero, Nat.add_zero]
            have hlt_cur : (T.contourLabels 0).getD
                ((i.1 + 1) % (T.mobile.tree.size - 1)) 0 <
                (T.contourLabels 0).getD i.1 0 := by
              rw [← hval0]
              exact hs0_lt'
            rw [hs0_zero]
            have hstep := contourLabels_cyclic_step_M T i.1 hiM
            have hmod : (i.1 + 1 + 0) % (T.mobile.tree.size - 1) =
                (i.1 + 1) % (T.mobile.tree.size - 1) := by rw [Nat.add_zero]
            rw [hmod]
            omega
          · have hs0_pos : 0 < s0 := by omega
            let sp := s0 - 1
            have hsp_lt : sp < s0 := by omega
            have hsp_ge : (T.contourLabels 0).getD i.1 0 ≤
                (T.contourLabels 0).getD
                  ((cyclicList T i)[sp]'(by rw [hlenl]; omega)).1 0 :=
              hmin_prev sp hsp_lt
            have hlsp_val : ((cyclicList T i)[sp]'(by rw [hlenl]; omega)).1 =
                (i.1 + 1 + sp) % (T.mobile.tree.size - 1) :=
              cyclicList_getElem T i (by omega)
            have hstep := contourLabels_cyclic_step_M T
              ((i.1 + 1 + sp) % (T.mobile.tree.size - 1))
              (Nat.mod_lt _ hMpos)
            have hmod_eq : (((i.1 + 1 + sp) % (T.mobile.tree.size - 1)) + 1) %
                  (T.mobile.tree.size - 1) =
                (i.1 + 1 + s0) % (T.mobile.tree.size - 1) := by
              rw [Nat.mod_add_mod]
              congr 1
              omega
            have hs0_lt_mod : (T.contourLabels 0).getD
                ((i.1 + 1 + s0) % (T.mobile.tree.size - 1)) 0 <
                (T.contourLabels 0).getD i.1 0 := by
              rw [← hls0_val]
              exact hs0_lt'
            rw [hmod_eq] at hstep
            rw [← hlsp_val] at hstep
            omega
        have hp_true : cyclicPred T i ((cyclicList T i)[s0]'hs0_len') = true :=
          decide_eq_true hlabel_s0_eq
        have hmem0 : (cyclicList T i)[s0]'hs0_len' ∈ as := by
          have hlook := hlook_s s0 hs0_len
          have hget : (cyclicList T i)[s0]'hs0_len' = as[s0]'(by omega) := by
            rw [List.getElem?_eq_getElem hs0_len',
              List.getElem?_eq_getElem (by omega : s0 < as.length)] at hlook
            exact Option.some.inj hlook
          rw [hget]
          exact List.getElem_mem _
        have hnotp0 := hnotp ((cyclicList T i)[s0]'hs0_len') hmem0
        simp [hp_true] at hnotp0
    exact ⟨as.length + 1, hm_mem, hjval, hjlabel, by simpa using hprev⟩
  · rintro ⟨m, hm_mem, hjval, hjlabel, hprev⟩
    rw [Finset.mem_Icc] at hm_mem
    have hm1 : 1 ≤ m := hm_mem.1
    have hmM : m ≤ T.mobile.tree.size - 1 := hm_mem.2
    let s := m - 1
    have hsM : s < T.mobile.tree.size - 1 := by omega
    have hjs : (cyclicList T i)[s]'(by rw [hlenl]; exact hsM) = j := by
      apply Fin.ext
      rw [cyclicList_getElem T i hsM]
      have hidx : i.1 + 1 + s = i.1 + m := by omega
      rw [hidx]
      exact hjval.symm
    have hpj : cyclicPred T i j = true := decide_eq_true hjlabel
    refine List.find?_eq_some_iff_append.mpr
      ⟨hpj, (cyclicList T i).take s, (cyclicList T i).drop (s + 1), ?_, ?_⟩
    · have hdrop : (cyclicList T i).drop s =
          (cyclicList T i)[s]'(by rw [hlenl]; exact hsM) ::
            (cyclicList T i).drop (s + 1) :=
        List.drop_eq_getElem_cons (by rw [hlenl]; exact hsM)
      calc
        cyclicList T i = (cyclicList T i).take s ++ (cyclicList T i).drop s :=
          (List.take_append_drop s (cyclicList T i)).symm
        _ = (cyclicList T i).take s ++
              (cyclicList T i)[s]'(by rw [hlenl]; exact hsM) ::
                (cyclicList T i).drop (s + 1) := by
          rw [hdrop]
        _ = (cyclicList T i).take s ++ j :: (cyclicList T i).drop (s + 1) := by rw [hjs]
    · intro a ha
      obtain ⟨s', hs'lt, rfl⟩ := List.getElem_of_mem ha
      have hs'_lt_take : s' < ((cyclicList T i).take s).length := hs'lt
      have hs' : s' < s := by
        have hlen_take : ((cyclicList T i).take s).length = s := by
          rw [List.length_take, hlenl]
          omega
        rwa [hlen_take] at hs'_lt_take
      have hget_take : ((cyclicList T i).take s)[s']'hs'lt =
          (cyclicList T i)[s']'(by rw [hlenl]; omega) :=
        List.getElem_take
      rw [hget_take]
      have hk : s' + 1 < m := by omega
      have hle := hprev (s' + 1) hk
      have hls'_val : ((cyclicList T i)[s']'(by rw [hlenl]; omega)).1 =
          (i.1 + (s' + 1)) % (T.mobile.tree.size - 1) := by
        rw [cyclicList_getElem T i (by omega)]
        congr 1
        omega
      rw [← hls'_val] at hle
      have hnot_eq : ¬ ((T.contourLabels 0).getD
          ((cyclicList T i)[s']'(by rw [hlenl]; omega)).1 0 =
          (T.contourLabels 0).getD i.1 0 - 1) := by omega
      have hp_false : cyclicPred T i ((cyclicList T i)[s']'(by rw [hlenl]; omega)) = false :=
        decide_eq_false_iff_not.mpr hnot_eq
      simpa using hp_false

private theorem icc_mod_eq (T : IncrementTree) (iv jv : ℕ) :
    (∃ m ∈ Finset.Icc 1 (T.mobile.tree.size - 1),
        jv = (iv + m) % (T.mobile.tree.size - 1) ∧
        (T.contourLabels 0).getD jv 0 = (T.contourLabels 0).getD iv 0 - 1 ∧
        ∀ k < m, (T.contourLabels 0).getD iv 0 ≤
          (T.contourLabels 0).getD ((iv + k) % (T.mobile.tree.size - 1)) 0)
    ↔ ∃ m ∈ Finset.Icc 1 (2 * T.numNodes), jv = (iv + m) % (2 * T.numNodes) ∧
        (T.contourLabels 0).getD jv 0 = (T.contourLabels 0).getD iv 0 - 1 ∧
        ∀ k < m, (T.contourLabels 0).getD iv 0 ≤
          (T.contourLabels 0).getD ((iv + k) % (2 * T.numNodes)) 0 := by
  rw [mobile_size_sub_one_eq T]

/-- **The successor of a corner** is the first corner after it, in cyclic order, whose label is
one less, and the labels met before are not smaller. -/
theorem bdgjsSuccessor_mobile_eq_some_iff (T : IncrementTree)
    (i j : Fin (T.mobile.tree.size - 1)) :
    bdgjsSuccessor T.mobile i = some j ↔
      ∃ m ∈ Finset.Icc 1 (2 * T.numNodes), (j : ℕ) = (i + m) % (2 * T.numNodes) ∧
        (T.contourLabels 0).getD j 0 = (T.contourLabels 0).getD i 0 - 1 ∧
          ∀ k < m, (T.contourLabels 0).getD i 0 ≤
            (T.contourLabels 0).getD ((i + k) % (2 * T.numNodes)) 0 := by
  have hsucc' : bdgjsSuccessor T.mobile i =
      if whiteLabel T.mobile i = minLabel T.mobile then none else
        (cyclicList T i).find? (cyclicPred T i) := by
    rw [bdgjsSuccessor_eq]
    have hpred_eq : (fun j : Fin (T.mobile.tree.size - 1) =>
        decide (whiteLabel T.mobile j = whiteLabel T.mobile i - 1)) = cyclicPred T i := by
      funext j
      simp [cyclicPred, whiteLabel_mobile]
    rw [← hpred_eq]
    rfl
  rw [hsucc']
  by_cases hmin : whiteLabel T.mobile i = minLabel T.mobile
  · simp only [hmin, ite_true]
    constructor
    · intro h
      cases h
    · intro hex
      rcases hex with ⟨m, hm, hjval, hjlabel, hprev⟩
      have hlenj : j.1 < (T.contourLabels 0).length := by
        rw [length_contourLabels]
        have hjlt := j.2
        have hM := mobile_size_sub_one_eq T
        omega
      have hmem := getD_mem_contourLabels T hlenj
      have hle := (whiteLabel_mobile_min_iff T i).mp hmin
      have hge := hle _ hmem
      omega
  · simp only [hmin, ite_false]
    exact (find_cyclic_iff_M T i j).trans (icc_mod_eq T i.1 j.1)

/-- A corner has no successor if and only if its label is minimal. -/
theorem bdgjsSuccessor_mobile_eq_none_iff (T : IncrementTree)
    (i : Fin (T.mobile.tree.size - 1)) :
    bdgjsSuccessor T.mobile i = none ↔
      ∀ y ∈ T.contourLabels 0, (T.contourLabels 0).getD i 0 ≤ y := by
  rw [bdgjsSuccessor_none_iff]
  change whiteLabel T.mobile i = minLabel T.mobile ↔ _
  exact whiteLabel_mobile_min_iff T i

private theorem exists_signType_cast_eq {z : ℤ} (h : |z| ≤ 1) :
    ∃ ε : SignType, (ε : ℤ) = z := by
  have h1 : -1 ≤ z := (abs_le.mp h).1
  have h2 : z ≤ 1 := (abs_le.mp h).2
  interval_cases z
  · exact ⟨SignType.neg, by simp⟩
  · exact ⟨SignType.zero, by simp⟩
  · exact ⟨SignType.pos, by simp⟩

private noncomputable def labelAtAddr (L : WellLabelledPlaneTree) (u : List ℕ) : ℤ := by
  classical
  exact if h : L.tree.IsVertex u then L.label ⟨u, h⟩ else 0

private theorem wellLabelled_ext {L₁ L₂ : WellLabelledPlaneTree}
    (htree : L₁.tree = L₂.tree)
    (hlabel : ∀ u : List ℕ, labelAtAddr L₁ u = labelAtAddr L₂ u) :
    L₁ = L₂ := by
  cases L₁ with
  | mk t₁ l₁ p₁ p₂ p₃ p₄ =>
    cases L₂ with
    | mk t₂ l₂ q₁ q₂ q₃ q₄ =>
      simp only at htree
      subst htree
      have hl : l₁ = l₂ := by
        funext u
        have hu := hlabel u.1
        simp only [labelAtAddr, u.2, dite_true] at hu
        exact hu
      subst hl
      rfl

private theorem plane_node2_isVertex_zero {a b : PlaneTree} {v : List ℕ} :
    (PlaneTree.node [a, b]).IsVertex (0 :: v) ↔ a.IsVertex v := by
  simpa only [List.cons.injEq, and_true, List.nil_eq] using
    (isVertex_node_zero' (a := a) (cs := [b]) (v := v))

private theorem plane_node2_isVertex_one {a b : PlaneTree} {v : List ℕ} :
    (PlaneTree.node [a, b]).IsVertex (1 :: v) ↔ b.IsVertex v := by
  have h := isVertex_node_succ' (a := a) (cs := [b]) (i := 0) (v := v)
  have h2 := isVertex_node_zero' (a := b) (cs := []) (v := v)
  simpa only [Nat.zero_add, Nat.zero_eq, List.nil_eq] using h.trans h2

private theorem plane_node2_subtree_zero {a b : PlaneTree} (v : a.Vertex) :
    subtree (⟨0 :: v.1, (plane_node2_isVertex_zero).mpr v.2⟩ :
      (PlaneTree.node [a, b]).Vertex) = subtree v := by
  apply Option.some.inj
  have h1 := fringe_subtree (⟨0 :: v.1, (plane_node2_isVertex_zero).mpr v.2⟩ :
    (PlaneTree.node [a, b]).Vertex)
  have h2 := fringe_subtree v
  change (PlaneTree.node [a, b]).fringe? (0 :: v.1) = _ at h1
  simp only [PlaneTree.fringe?, PlaneTree.children_node, List.getElem?_cons_zero,
    Option.bind_some] at h1
  exact h1.symm.trans h2

private theorem plane_node2_subtree_one {a b : PlaneTree} (v : b.Vertex) :
    subtree (⟨1 :: v.1, (plane_node2_isVertex_one).mpr v.2⟩ :
      (PlaneTree.node [a, b]).Vertex) = subtree v := by
  apply Option.some.inj
  have h1 := fringe_subtree (⟨1 :: v.1, (plane_node2_isVertex_one).mpr v.2⟩ :
    (PlaneTree.node [a, b]).Vertex)
  have h2 := fringe_subtree v
  change (PlaneTree.node [a, b]).fringe? (1 :: v.1) = _ at h1
  simp only [PlaneTree.fringe?, PlaneTree.children_node, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Option.bind_some] at h1
  exact h1.symm.trans h2

private theorem plane_node2_outdegree_zero {a b : PlaneTree} (v : a.Vertex) :
    outdegree (⟨0 :: v.1, (plane_node2_isVertex_zero).mpr v.2⟩ :
      (PlaneTree.node [a, b]).Vertex) = outdegree v := by
  simp only [outdegree, plane_node2_subtree_zero]

private theorem plane_node2_outdegree_one {a b : PlaneTree} (v : b.Vertex) :
    outdegree (⟨1 :: v.1, (plane_node2_isVertex_one).mpr v.2⟩ :
      (PlaneTree.node [a, b]).Vertex) = outdegree v := by
  simp only [outdegree, plane_node2_subtree_one]

private theorem childVertex_plane_node2_zero {a b : PlaneTree} (v : a.Vertex)
    (i : Fin (outdegree v)) :
    childVertex (⟨0 :: v.1, (plane_node2_isVertex_zero).mpr v.2⟩ :
        (PlaneTree.node [a, b]).Vertex)
        (Fin.cast (plane_node2_outdegree_zero v).symm i) =
      (⟨0 :: (childVertex v i).1,
        (plane_node2_isVertex_zero).mpr (childVertex v i).2⟩ :
        (PlaneTree.node [a, b]).Vertex) := by
  apply Subtype.ext
  simp [childVertex]

private theorem childVertex_plane_node2_one {a b : PlaneTree} (v : b.Vertex)
    (i : Fin (outdegree v)) :
    childVertex (⟨1 :: v.1, (plane_node2_isVertex_one).mpr v.2⟩ :
        (PlaneTree.node [a, b]).Vertex)
        (Fin.cast (plane_node2_outdegree_one v).symm i) =
      (⟨1 :: (childVertex v i).1,
        (plane_node2_isVertex_one).mpr (childVertex v i).2⟩ :
        (PlaneTree.node [a, b]).Vertex) := by
  apply Subtype.ext
  simp [childVertex]

private theorem subtree_root (t : PlaneTree) :
    subtree (⟨[], PlaneTree.isVertex_nil t⟩ : t.Vertex) = t := by
  have h := fringe_subtree (⟨[], PlaneTree.isVertex_nil t⟩ : t.Vertex)
  have h2 : t.fringe? [] = some t := rfl
  rw [h2] at h
  exact (Option.some.inj h).symm

private theorem outdegree_root_node2 (a b : PlaneTree) :
    outdegree (⟨[], PlaneTree.isVertex_nil (PlaneTree.node [a, b])⟩ :
      (PlaneTree.node [a, b]).Vertex) = 2 := by
  simp [outdegree, subtree_root, PlaneTree.rootDegree]

private theorem childVertex_plane_node2_zero' {a b : PlaneTree} (v : a.Vertex)
    (k : ℕ) (hk : k < outdegree v)
    (hk' : k < outdegree (⟨0 :: v.1, (plane_node2_isVertex_zero).mpr v.2⟩ :
      (PlaneTree.node [a, b]).Vertex)) :
    childVertex (⟨0 :: v.1, (plane_node2_isVertex_zero).mpr v.2⟩ :
        (PlaneTree.node [a, b]).Vertex) ⟨k, hk'⟩ =
      (⟨0 :: (childVertex v ⟨k, hk⟩).1,
        (plane_node2_isVertex_zero).mpr (childVertex v ⟨k, hk⟩).2⟩ :
        (PlaneTree.node [a, b]).Vertex) := by
  apply Subtype.ext
  simp [childVertex]

private theorem childVertex_plane_node2_one' {a b : PlaneTree} (v : b.Vertex)
    (k : ℕ) (hk : k < outdegree v)
    (hk' : k < outdegree (⟨1 :: v.1, (plane_node2_isVertex_one).mpr v.2⟩ :
      (PlaneTree.node [a, b]).Vertex)) :
    childVertex (⟨1 :: v.1, (plane_node2_isVertex_one).mpr v.2⟩ :
        (PlaneTree.node [a, b]).Vertex) ⟨k, hk'⟩ =
      (⟨1 :: (childVertex v ⟨k, hk⟩).1,
        (plane_node2_isVertex_one).mpr (childVertex v ⟨k, hk⟩).2⟩ :
        (PlaneTree.node [a, b]).Vertex) := by
  apply Subtype.ext
  simp [childVertex]

private theorem signType_cast_injective : Function.Injective (fun ε : SignType => (ε : ℤ)) := by
  intro a b h
  cases a <;> cases b <;> simp_all

private theorem labelAtAddr_of_isVertex (L : WellLabelledPlaneTree) (u : List ℕ)
    (h : L.tree.IsVertex u) : labelAtAddr L u = L.label ⟨u, h⟩ := by
  simp [labelAtAddr, h]

private theorem labelAtAddr_mobile_of_isVertex (T : IncrementTree) (u : List ℕ)
    (h : (mobileTree T).IsVertex u) :
    labelAtAddr T.mobile u = T.mobileLabelAt 0 u := by
  unfold labelAtAddr
  have hh : T.mobile.tree.IsVertex u := h
  rw [dite_eq_left hh]
  rfl

private theorem isVertex_leaf_eq_nil {u : List ℕ} (h : PlaneTree.leaf.IsVertex u) : u = [] := by
  cases u with
  | nil => rfl
  | cons i v => simp [PlaneTree.IsVertex, PlaneTree.leaf, PlaneTree.fringe?] at h

private theorem plane_node2_isVertex_ge_two {a b : PlaneTree} (i : ℕ) (v : List ℕ) :
    ¬ (PlaneTree.node [a, b]).IsVertex ((i + 2) :: v) := by
  rw [PlaneTree.IsVertex]
  simp [PlaneTree.fringe?]

private theorem labelAtAddr_of_not_isVertex (L : WellLabelledPlaneTree) (u : List ℕ)
    (h : ¬ L.tree.IsVertex u) : labelAtAddr L u = 0 := by
  simp [labelAtAddr, h]

private theorem mobileLabelAt_eq_of_mobile_eq {T : IncrementTree} {L : WellLabelledPlaneTree}
    (h : T.mobile = L) {v : List ℕ} (hv : L.tree.IsVertex v) :
    T.mobileLabelAt 0 v = L.label ⟨v, hv⟩ := by
  have ht : (mobileTree T).IsVertex v := by
    change T.mobile.tree.IsVertex v
    rw [h]
    exact hv
  rw [← labelAtAddr_mobile_of_isVertex T v ht, ← labelAtAddr_of_isVertex L v hv, h]

private theorem mobile_node_inj {ε ε' : SignType} {t s t' s' : IncrementTree}
    (h : mobile (BinaryTree.node ε t s) = mobile (BinaryTree.node ε' t' s')) :
    ε = ε' ∧ t.mobile = t'.mobile ∧ s.mobile = s'.mobile := by
  have htree := congrArg WellLabelledPlaneTree.tree h
  have hnode : PlaneTree.node [t.mobile.tree, s.mobile.tree] =
      PlaneTree.node [t'.mobile.tree, s'.mobile.tree] := by
    simpa [mobile, mobileTree] using htree
  have hlist : [t.mobile.tree, s.mobile.tree] = [t'.mobile.tree, s'.mobile.tree] :=
    PlaneTree.node_inj.mp hnode
  have ht_tree : t.mobile.tree = t'.mobile.tree := (List.cons.inj hlist).1
  have hs_tree : s.mobile.tree = s'.mobile.tree := by
    have htail := (List.cons.inj hlist).2
    simpa using htail
  have hv0 : (mobileTree (BinaryTree.node ε t s)).IsVertex (0 :: []) :=
    (mobileTree_node_isVertex_zero ε t s []).mpr (PlaneTree.isVertex_nil (mobileTree t))
  have hv0' : (mobileTree (BinaryTree.node ε' t' s')).IsVertex (0 :: []) :=
    (mobileTree_node_isVertex_zero ε' t' s' []).mpr (PlaneTree.isVertex_nil (mobileTree t'))
  have hlab0 : labelAtAddr (mobile (BinaryTree.node ε t s)) (0 :: []) =
      labelAtAddr (mobile (BinaryTree.node ε' t' s')) (0 :: []) := by rw [h]
  rw [labelAtAddr_mobile_of_isVertex _ _ hv0,
    labelAtAddr_mobile_of_isVertex _ _ hv0'] at hlab0
  have hε_l : mobileLabelAt (BinaryTree.node ε t s) 0 (0 :: []) = (ε : ℤ) := by
    simp [mobileLabelAt, mobileLabelAt_nil_root]
  have hε_r : mobileLabelAt (BinaryTree.node ε' t' s') 0 (0 :: []) = (ε' : ℤ) := by
    simp [mobileLabelAt, mobileLabelAt_nil_root]
  have hεeq : ε = ε' := signType_cast_injective (by
    change (ε : ℤ) = (ε' : ℤ)
    rw [← hε_l, ← hε_r]
    exact hlab0)
  have ht_mobile : t.mobile = t'.mobile := by
    apply wellLabelled_ext (htree := ht_tree)
    intro u
    by_cases hu : t.mobile.tree.IsVertex u
    · have hu' : t'.mobile.tree.IsVertex u := by rwa [← ht_tree]
      rw [labelAtAddr_mobile_of_isVertex t u hu,
        labelAtAddr_mobile_of_isVertex t' u hu']
      have hvert : (mobileTree (BinaryTree.node ε t s)).IsVertex (0 :: u) :=
        (mobileTree_node_isVertex_zero ε t s u).mpr hu
      have hvert' : (mobileTree (BinaryTree.node ε' t' s')).IsVertex (0 :: u) :=
        (mobileTree_node_isVertex_zero ε' t' s' u).mpr hu'
      have hlabels : labelAtAddr (mobile (BinaryTree.node ε t s)) (0 :: u) =
          labelAtAddr (mobile (BinaryTree.node ε' t' s')) (0 :: u) := by rw [h]
      rw [labelAtAddr_mobile_of_isVertex _ _ hvert,
        labelAtAddr_mobile_of_isVertex _ _ hvert'] at hlabels
      have hL : mobileLabelAt (BinaryTree.node ε t s) 0 (0 :: u) =
          t.mobileLabelAt 0 u + (ε : ℤ) := by
        simp only [mobileLabelAt]
        exact mobileLabelAt_add t 0 (ε : ℤ) u
      have hR : mobileLabelAt (BinaryTree.node ε' t' s') 0 (0 :: u) =
          t'.mobileLabelAt 0 u + (ε' : ℤ) := by
        simp only [mobileLabelAt]
        exact mobileLabelAt_add t' 0 (ε' : ℤ) u
      rw [hL, hR, hεeq] at hlabels
      omega
    · have hu' : ¬ t'.mobile.tree.IsVertex u := by rwa [← ht_tree]
      rw [labelAtAddr_of_not_isVertex _ _ hu, labelAtAddr_of_not_isVertex _ _ hu']
  have hs_mobile : s.mobile = s'.mobile := by
    apply wellLabelled_ext (htree := hs_tree)
    intro u
    by_cases hu : s.mobile.tree.IsVertex u
    · have hu' : s'.mobile.tree.IsVertex u := by rwa [← hs_tree]
      rw [labelAtAddr_mobile_of_isVertex s u hu,
        labelAtAddr_mobile_of_isVertex s' u hu']
      have hvert : (mobileTree (BinaryTree.node ε t s)).IsVertex (1 :: u) :=
        (mobileTree_node_isVertex_one ε t s u).mpr hu
      have hvert' : (mobileTree (BinaryTree.node ε' t' s')).IsVertex (1 :: u) :=
        (mobileTree_node_isVertex_one ε' t' s' u).mpr hu'
      have hlabels : labelAtAddr (mobile (BinaryTree.node ε t s)) (1 :: u) =
          labelAtAddr (mobile (BinaryTree.node ε' t' s')) (1 :: u) := by rw [h]
      rw [labelAtAddr_mobile_of_isVertex _ _ hvert,
        labelAtAddr_mobile_of_isVertex _ _ hvert'] at hlabels
      simp only [mobileLabelAt] at hlabels
      exact hlabels
    · have hu' : ¬ s'.mobile.tree.IsVertex u := by rwa [← hs_tree]
      rw [labelAtAddr_of_not_isVertex _ _ hu, labelAtAddr_of_not_isVertex _ _ hu']
  exact ⟨hεeq, ht_mobile, hs_mobile⟩

private theorem existsUnique_mobile_aux (n : ℕ) :
    ∀ (L : WellLabelledPlaneTree), L.tree.size = n →
      (∀ u : L.tree.Vertex, outdegree u = 0 ∨ outdegree u = 2) →
      ∃! T : IncrementTree, T.mobile = L := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro L hsize hbin
    rcases L with ⟨tree, label, lroot, lfirst, lstep, llast⟩
    cases tree with
    | node ts =>
      cases ts with
      | nil =>
        let L0 : WellLabelledPlaneTree :=
          ⟨PlaneTree.node [], label, lroot, lfirst, lstep, llast⟩
        change ∃! T : IncrementTree, T.mobile = L0
        refine ⟨.nil, ?_, ?_⟩
        · change mobile (BinaryTree.nil : IncrementTree) = L0
          refine wellLabelled_ext (L₁ := mobile (BinaryTree.nil : IncrementTree))
            (L₂ := L0) rfl ?_
          intro u
          have hleft : labelAtAddr (mobile (BinaryTree.nil : IncrementTree)) u = 0 := by
            unfold labelAtAddr
            split
            · rename_i h
              have h' : PlaneTree.leaf.IsVertex u := h
              have hu := isVertex_leaf_eq_nil h'
              subst hu
              simp [mobile, mobileTree, mobileLabelAt, PlaneTree.leaf]
            · rfl
          have hright : labelAtAddr L0 u = 0 := by
            unfold labelAtAddr
            split
            · rename_i h
              have h' : PlaneTree.leaf.IsVertex u := by
                simpa [L0, PlaneTree.leaf] using h
              have hu := isVertex_leaf_eq_nil h'
              subst hu
              simp [L0, lroot]
            · rfl
          rw [hleft, hright]
        · intro T hT
          cases T with
          | nil => rfl
          | node ε t s =>
            have htree := congrArg WellLabelledPlaneTree.tree hT
            simp [mobile, mobileTree, L0] at htree
      | cons a rest =>
        cases rest with
        | nil =>
          exfalso
          have hroot := hbin ⟨[], PlaneTree.isVertex_nil (PlaneTree.node [a])⟩
          have hout : outdegree (⟨[], PlaneTree.isVertex_nil (PlaneTree.node [a])⟩ :
              (PlaneTree.node [a]).Vertex) = 1 := by
            simp [outdegree, subtree_root, PlaneTree.rootDegree]
          omega
        | cons b rest' =>
          cases rest' with
          | cons c rest'' =>
            exfalso
            have hroot := hbin ⟨[], PlaneTree.isVertex_nil
              (PlaneTree.node (a :: b :: c :: rest''))⟩
            have hout : outdegree (⟨[], PlaneTree.isVertex_nil
                (PlaneTree.node (a :: b :: c :: rest''))⟩ :
                (PlaneTree.node (a :: b :: c :: rest'')).Vertex) =
                (a :: b :: c :: rest'').length := by
              simp [outdegree, subtree_root, PlaneTree.rootDegree]
            have hlen : 3 ≤ (a :: b :: c :: rest'').length := by simp
            omega
          | nil =>
            let L0 : WellLabelledPlaneTree :=
              ⟨PlaneTree.node [a, b], label, lroot, lfirst, lstep, llast⟩
            change ∃! T : IncrementTree, T.mobile = L0
            let u0 : (PlaneTree.node [a, b]).Vertex :=
              ⟨[], PlaneTree.isVertex_nil (PlaneTree.node [a, b])⟩
            let v0 : (PlaneTree.node [a, b]).Vertex :=
              ⟨0 :: [], (plane_node2_isVertex_zero).mpr (PlaneTree.isVertex_nil a)⟩
            let v1 : (PlaneTree.node [a, b]).Vertex :=
              ⟨1 :: [], (plane_node2_isVertex_one).mpr (PlaneTree.isVertex_nil b)⟩
            have hout0 : outdegree u0 = 2 := outdegree_root_node2 a b
            have hlu0 : label u0 = 0 := lroot
            have hc_lo : (-1 : ℤ) ≤ label v0 := by
              have h := lfirst u0 (by omega : 0 < outdegree u0)
              have hcv : childVertex u0 ⟨0, by omega⟩ = v0 := by
                apply Subtype.ext
                simp [childVertex, u0, v0]
              rw [hcv] at h
              omega
            have hc_hi : label v0 ≤ 1 := by
              have hlast := llast u0 (by omega : 0 < outdegree u0)
              have hidx : outdegree u0 - 1 = 1 := by omega
              have hcvlast : childVertex u0 ⟨outdegree u0 - 1,
                  Nat.sub_lt (by omega) zero_lt_one⟩ = v1 := by
                apply Subtype.ext
                simp [childVertex, u0, v1, hidx]
              rw [hcvlast] at hlast
              rw [hlu0] at hlast
              have hstep := lstep u0 0 (by omega : 0 + 1 < outdegree u0)
              have hcv0 : childVertex u0 ⟨0, by omega⟩ = v0 := by
                apply Subtype.ext
                simp [childVertex, u0, v0]
              have hcv1 : childVertex u0 ⟨0 + 1, by omega⟩ = v1 := by
                apply Subtype.ext
                simp [childVertex, u0, v1]
              rw [hcv0, hcv1, hlast] at hstep
              omega
            have hc_abs : |label v0| ≤ 1 := abs_le.mpr ⟨hc_lo, hc_hi⟩
            obtain ⟨ε, hε⟩ := exists_signType_cast_eq hc_abs
            let labelA : a.Vertex → ℤ := fun v =>
              label ⟨0 :: v.1, (plane_node2_isVertex_zero).mpr v.2⟩ - (ε : ℤ)
            have hrootA : labelA ⟨[], PlaneTree.isVertex_nil a⟩ = 0 := by
              simp only [labelA]
              have hv0 : (⟨0 :: ([] : List ℕ),
                  (plane_node2_isVertex_zero).mpr (PlaneTree.isVertex_nil a)⟩ :
                  (PlaneTree.node [a, b]).Vertex) = v0 := rfl
              rw [hv0]
              omega
            have hlu : ∀ v : a.Vertex,
                label ⟨0 :: v.1, (plane_node2_isVertex_zero).mpr v.2⟩ =
                  labelA v + (ε : ℤ) := by
              intro v
              simp only [labelA]
              ring
            have hfirstA : ∀ (v : a.Vertex) (h : 0 < outdegree v),
                labelA (childVertex v ⟨0, h⟩) ≥ labelA v - 1 := by
              intro v h
              have hL := lfirst (⟨0 :: v.1, (plane_node2_isVertex_zero).mpr v.2⟩ :
                (PlaneTree.node [a, b]).Vertex) (by
                  rw [plane_node2_outdegree_zero (a := a) (b := b) v]
                  exact h)
              have hcv := childVertex_plane_node2_zero' v 0 h (by
                rw [plane_node2_outdegree_zero (a := a) (b := b) v]; exact h)
              rw [hcv] at hL
              simp only [labelA]
              omega
            have hstepA : ∀ (v : a.Vertex) (i : ℕ) (hi : i + 1 < outdegree v),
                labelA (childVertex v ⟨i + 1, hi⟩) ≥
                  labelA (childVertex v ⟨i, by omega⟩) - 1 := by
              intro v i hi
              have hout := plane_node2_outdegree_zero (a := a) (b := b) v
              have hL := lstep (⟨0 :: v.1, (plane_node2_isVertex_zero).mpr v.2⟩ :
                (PlaneTree.node [a, b]).Vertex) i (by omega : i + 1 < outdegree
                  (⟨0 :: v.1, (plane_node2_isVertex_zero).mpr v.2⟩ :
                    (PlaneTree.node [a, b]).Vertex))
              have hcv1 := childVertex_plane_node2_zero' v (i + 1) hi
                (by omega : i + 1 < outdegree
                  (⟨0 :: v.1, (plane_node2_isVertex_zero).mpr v.2⟩ :
                    (PlaneTree.node [a, b]).Vertex))
              have hcv0 := childVertex_plane_node2_zero' v i (by omega)
                (by omega : i < outdegree
                  (⟨0 :: v.1, (plane_node2_isVertex_zero).mpr v.2⟩ :
                    (PlaneTree.node [a, b]).Vertex))
              rw [hcv1, hcv0] at hL
              simp only [labelA]
              omega
            have hlastA : ∀ (v : a.Vertex) (h : 0 < outdegree v),
                labelA (childVertex v ⟨outdegree v - 1, Nat.sub_lt h zero_lt_one⟩) =
                  labelA v := by
              intro v h
              have hout := plane_node2_outdegree_zero (a := a) (b := b) v
              have hL := llast (⟨0 :: v.1, (plane_node2_isVertex_zero).mpr v.2⟩ :
                (PlaneTree.node [a, b]).Vertex) (by omega : 0 < outdegree
                  (⟨0 :: v.1, (plane_node2_isVertex_zero).mpr v.2⟩ :
                    (PlaneTree.node [a, b]).Vertex))
              have hfin : (⟨outdegree (⟨0 :: v.1, (plane_node2_isVertex_zero).mpr v.2⟩ :
                    (PlaneTree.node [a, b]).Vertex) - 1,
                  Nat.sub_lt (by omega) zero_lt_one⟩ : Fin (outdegree
                    (⟨0 :: v.1, (plane_node2_isVertex_zero).mpr v.2⟩ :
                      (PlaneTree.node [a, b]).Vertex))) =
                  ⟨outdegree v - 1, by omega⟩ := by
                apply Fin.ext
                change outdegree (⟨0 :: v.1, (plane_node2_isVertex_zero).mpr v.2⟩ :
                  (PlaneTree.node [a, b]).Vertex) - 1 = outdegree v - 1
                omega
              rw [hfin] at hL
              have hcv := childVertex_plane_node2_zero' v (outdegree v - 1)
                (Nat.sub_lt h zero_lt_one) (by omega : outdegree v - 1 < outdegree
                  (⟨0 :: v.1, (plane_node2_isVertex_zero).mpr v.2⟩ :
                    (PlaneTree.node [a, b]).Vertex))
              rw [hcv] at hL
              simp only [labelA]
              omega
            have hbinA : ∀ v : a.Vertex, outdegree v = 0 ∨ outdegree v = 2 := by
              intro v
              have h := hbin ⟨0 :: v.1, (plane_node2_isVertex_zero).mpr v.2⟩
              rwa [plane_node2_outdegree_zero (a := a) (b := b) v] at h
            let La : WellLabelledPlaneTree :=
              { tree := a
                label := labelA
                label_root := hrootA
                label_first := hfirstA
                label_step := hstepA
                label_last := hlastA }
            let labelB : b.Vertex → ℤ := fun v =>
              label ⟨1 :: v.1, (plane_node2_isVertex_one).mpr v.2⟩
            have hlabel_v1 : label v1 = 0 := by
              have hlast := llast u0 (by omega : 0 < outdegree u0)
              have hidx : outdegree u0 - 1 = 1 := by omega
              have hcvlast : childVertex u0 ⟨outdegree u0 - 1,
                  Nat.sub_lt (by omega) zero_lt_one⟩ = v1 := by
                apply Subtype.ext
                simp [childVertex, u0, v1, hidx]
              rw [hcvlast] at hlast
              rw [hlu0] at hlast
              exact hlast
            have hrootB : labelB ⟨[], PlaneTree.isVertex_nil b⟩ = 0 := by
              simp only [labelB]
              have hv1 : (⟨1 :: ([] : List ℕ),
                  (plane_node2_isVertex_one).mpr (PlaneTree.isVertex_nil b)⟩ :
                  (PlaneTree.node [a, b]).Vertex) = v1 := rfl
              rw [hv1]
              exact hlabel_v1
            have hfirstB : ∀ (v : b.Vertex) (h : 0 < outdegree v),
                labelB (childVertex v ⟨0, h⟩) ≥ labelB v - 1 := by
              intro v h
              have hL := lfirst (⟨1 :: v.1, (plane_node2_isVertex_one).mpr v.2⟩ :
                (PlaneTree.node [a, b]).Vertex) (by
                  rw [plane_node2_outdegree_one (a := a) (b := b) v]
                  exact h)
              have hcv := childVertex_plane_node2_one' v 0 h (by
                rw [plane_node2_outdegree_one (a := a) (b := b) v]; exact h)
              rw [hcv] at hL
              simp only [labelB] at hL ⊢
              exact hL
            have hstepB : ∀ (v : b.Vertex) (i : ℕ) (hi : i + 1 < outdegree v),
                labelB (childVertex v ⟨i + 1, hi⟩) ≥
                  labelB (childVertex v ⟨i, by omega⟩) - 1 := by
              intro v i hi
              have hout := plane_node2_outdegree_one (a := a) (b := b) v
              have hL := lstep (⟨1 :: v.1, (plane_node2_isVertex_one).mpr v.2⟩ :
                (PlaneTree.node [a, b]).Vertex) i (by omega : i + 1 < outdegree
                  (⟨1 :: v.1, (plane_node2_isVertex_one).mpr v.2⟩ :
                    (PlaneTree.node [a, b]).Vertex))
              have hcv1 := childVertex_plane_node2_one' v (i + 1) hi
                (by omega : i + 1 < outdegree
                  (⟨1 :: v.1, (plane_node2_isVertex_one).mpr v.2⟩ :
                    (PlaneTree.node [a, b]).Vertex))
              have hcv0 := childVertex_plane_node2_one' v i (by omega)
                (by omega : i < outdegree
                  (⟨1 :: v.1, (plane_node2_isVertex_one).mpr v.2⟩ :
                    (PlaneTree.node [a, b]).Vertex))
              rw [hcv1, hcv0] at hL
              simp only [labelB]
              exact hL
            have hlastB : ∀ (v : b.Vertex) (h : 0 < outdegree v),
                labelB (childVertex v ⟨outdegree v - 1, Nat.sub_lt h zero_lt_one⟩) =
                  labelB v := by
              intro v h
              have hout := plane_node2_outdegree_one (a := a) (b := b) v
              have hL := llast (⟨1 :: v.1, (plane_node2_isVertex_one).mpr v.2⟩ :
                (PlaneTree.node [a, b]).Vertex) (by omega : 0 < outdegree
                  (⟨1 :: v.1, (plane_node2_isVertex_one).mpr v.2⟩ :
                    (PlaneTree.node [a, b]).Vertex))
              have hfin : (⟨outdegree (⟨1 :: v.1, (plane_node2_isVertex_one).mpr v.2⟩ :
                    (PlaneTree.node [a, b]).Vertex) - 1,
                  Nat.sub_lt (by omega) zero_lt_one⟩ : Fin (outdegree
                    (⟨1 :: v.1, (plane_node2_isVertex_one).mpr v.2⟩ :
                      (PlaneTree.node [a, b]).Vertex))) =
                  ⟨outdegree v - 1, by omega⟩ := by
                apply Fin.ext
                change outdegree (⟨1 :: v.1, (plane_node2_isVertex_one).mpr v.2⟩ :
                  (PlaneTree.node [a, b]).Vertex) - 1 = outdegree v - 1
                omega
              rw [hfin] at hL
              have hcv := childVertex_plane_node2_one' v (outdegree v - 1)
                (Nat.sub_lt h zero_lt_one) (by omega : outdegree v - 1 < outdegree
                  (⟨1 :: v.1, (plane_node2_isVertex_one).mpr v.2⟩ :
                    (PlaneTree.node [a, b]).Vertex))
              rw [hcv] at hL
              simp only [labelB]
              exact hL
            have hbinB : ∀ v : b.Vertex, outdegree v = 0 ∨ outdegree v = 2 := by
              intro v
              have h := hbin ⟨1 :: v.1, (plane_node2_isVertex_one).mpr v.2⟩
              rwa [plane_node2_outdegree_one (a := a) (b := b) v] at h
            let Lb : WellLabelledPlaneTree :=
              { tree := b
                label := labelB
                label_root := hrootB
                label_first := hfirstB
                label_step := hstepB
                label_last := hlastB }
            have hs : a.size + b.size + 1 = n := by
              have h := hsize
              simp only [PlaneTree.size_node, List.map_cons, List.sum_cons, List.map_nil,
                List.sum_nil] at h
              omega
            have ha_lt : a.size < n := by omega
            have hb_lt : b.size < n := by omega
            obtain ⟨t, ht, htuniq⟩ := ih a.size ha_lt La rfl hbinA
            obtain ⟨s, hs0, hsuniq⟩ := ih b.size hb_lt Lb rfl hbinB
            have htt : t.mobile.tree = a := by rw [ht]
            have hst : s.mobile.tree = b := by rw [hs0]
            have hT_ex : mobile (BinaryTree.node ε t s) = L0 := by
              refine wellLabelled_ext (L₁ := mobile (BinaryTree.node ε t s))
                (L₂ := L0) ?_ ?_
              · change PlaneTree.node [t.mobile.tree, s.mobile.tree] = L0.tree
                simp [L0, htt, hst]
              · intro u
                match u with
                | [] =>
                  rw [labelAtAddr_mobile_of_isVertex _ [] (PlaneTree.isVertex_nil _),
                    labelAtAddr_of_isVertex L0 [] (PlaneTree.isVertex_nil _)]
                  change (0 : ℤ) = L0.label ⟨[], PlaneTree.isVertex_nil _⟩
                  simp [L0, lroot]
                | 0 :: v =>
                  by_cases hv : a.IsVertex v
                  · have htv : (mobileTree t).IsVertex v := by
                      change t.mobile.tree.IsVertex v
                      rw [htt]
                      exact hv
                    have hTv : (mobileTree (BinaryTree.node ε t s)).IsVertex (0 :: v) :=
                      (mobileTree_node_isVertex_zero ε t s v).mpr htv
                    have hLv : L0.tree.IsVertex (0 :: v) := by
                      change (PlaneTree.node [a, b]).IsVertex (0 :: v)
                      exact (plane_node2_isVertex_zero).mpr hv
                    rw [labelAtAddr_mobile_of_isVertex _ _ hTv,
                      labelAtAddr_of_isVertex L0 _ hLv]
                    simp only [mobileLabelAt]
                    rw [mobileLabelAt_add]
                    have htlab : t.mobileLabelAt 0 v = labelA ⟨v, hv⟩ :=
                      mobileLabelAt_eq_of_mobile_eq ht hv
                    rw [htlab]
                    change labelA ⟨v, hv⟩ + (ε : ℤ) = L0.label ⟨0 :: v, hLv⟩
                    have hL0label : L0.label ⟨0 :: v, hLv⟩ =
                        label ⟨0 :: v, (plane_node2_isVertex_zero).mpr hv⟩ := rfl
                    rw [hL0label, ← hlu ⟨v, hv⟩]
                  · have htv : ¬ (mobileTree t).IsVertex v := by
                      change ¬ t.mobile.tree.IsVertex v
                      rw [htt]
                      exact hv
                    have hTv : ¬ (mobileTree (BinaryTree.node ε t s)).IsVertex (0 :: v) := by
                      rwa [mobileTree_node_isVertex_zero]
                    have hLv : ¬ L0.tree.IsVertex (0 :: v) := by
                      change ¬ (PlaneTree.node [a, b]).IsVertex (0 :: v)
                      rwa [plane_node2_isVertex_zero]
                    rw [labelAtAddr_of_not_isVertex _ _ hTv,
                      labelAtAddr_of_not_isVertex _ _ hLv]
                | 1 :: v =>
                  by_cases hv : b.IsVertex v
                  · have hsv : (mobileTree s).IsVertex v := by
                      change s.mobile.tree.IsVertex v
                      rw [hst]
                      exact hv
                    have hTv : (mobileTree (BinaryTree.node ε t s)).IsVertex (1 :: v) :=
                      (mobileTree_node_isVertex_one ε t s v).mpr hsv
                    have hLv : L0.tree.IsVertex (1 :: v) := by
                      change (PlaneTree.node [a, b]).IsVertex (1 :: v)
                      exact (plane_node2_isVertex_one).mpr hv
                    rw [labelAtAddr_mobile_of_isVertex _ _ hTv,
                      labelAtAddr_of_isVertex L0 _ hLv]
                    simp only [mobileLabelAt]
                    have hslab : s.mobileLabelAt 0 v = labelB ⟨v, hv⟩ :=
                      mobileLabelAt_eq_of_mobile_eq hs0 hv
                    rw [hslab]
                  · have hsv : ¬ (mobileTree s).IsVertex v := by
                      change ¬ s.mobile.tree.IsVertex v
                      rw [hst]
                      exact hv
                    have hTv : ¬ (mobileTree (BinaryTree.node ε t s)).IsVertex (1 :: v) := by
                      rwa [mobileTree_node_isVertex_one]
                    have hLv : ¬ L0.tree.IsVertex (1 :: v) := by
                      change ¬ (PlaneTree.node [a, b]).IsVertex (1 :: v)
                      rwa [plane_node2_isVertex_one]
                    rw [labelAtAddr_of_not_isVertex _ _ hTv,
                      labelAtAddr_of_not_isVertex _ _ hLv]
                | (i + 2) :: v =>
                  have hTv : ¬ (mobileTree (BinaryTree.node ε t s)).IsVertex ((i + 2) :: v) :=
                    mobileTree_node_isVertex_ge_two ε t s i v
                  have hLv : ¬ L0.tree.IsVertex ((i + 2) :: v) := by
                    change ¬ (PlaneTree.node [a, b]).IsVertex ((i + 2) :: v)
                    exact plane_node2_isVertex_ge_two i v
                  rw [labelAtAddr_of_not_isVertex _ _ hTv,
                    labelAtAddr_of_not_isVertex _ _ hLv]
            refine ⟨BinaryTree.node ε t s, hT_ex, ?_⟩
            intro T' hT'
            cases T' with
            | nil =>
              have htree := congrArg WellLabelledPlaneTree.tree hT'
              simp [mobile, mobileTree, L0, PlaneTree.leaf] at htree
            | node ε' t' s' =>
              have heq : mobile (BinaryTree.node ε' t' s') =
                  mobile (BinaryTree.node ε t s) := hT'.trans hT_ex.symm
              obtain ⟨hε', ht', hs'⟩ := mobile_node_inj heq
              have ht'_uniq : t' = t := htuniq t' (ht'.trans ht)
              have hs'_uniq : s' = s := hsuniq s' (hs'.trans hs0)
              rw [hε', ht'_uniq, hs'_uniq]

private theorem existsUnique_mobile (L : WellLabelledPlaneTree)
    (hbin : ∀ u : L.tree.Vertex, outdegree u = 0 ∨ outdegree u = 2) :
    ∃! T : IncrementTree, T.mobile = L :=
  existsUnique_mobile_aux L.tree.size L rfl hbin

/-- The mobile of a tree with `n` edges, with its numbers of vertices and leaves. -/
def _root_.BrownianMap.IncrementTreeWithEdges.mobileCell {n : ℕ}
    (T : IncrementTreeWithEdges n) : LabelledMobileCell (2 * n + 1) (n + 1) :=
  ⟨T.1.mobile, T.1.size_mobileTree.trans (by rw [T.2]),
    T.1.degreeCount_mobileTree.trans (by rw [T.2])⟩

/-- **Trees with increments and binary mobiles.** The trees with `n` edges and increments are in
bijection with the mobiles with `2 n + 1` vertices in which every vertex has zero or two
children. -/
theorem bijective_mobile (n : ℕ) :
    Function.Bijective fun T : IncrementTreeWithEdges n =>
      (⟨T.1.mobile, T.1.size_mobileTree.trans (by rw [T.2]), T.1.outdegree_mobileTree⟩ :
        {L : WellLabelledPlaneTree //
          L.tree.size = 2 * n + 1 ∧ ∀ u : L.tree.Vertex, outdegree u = 0 ∨ outdegree u = 2}) := by
  let f : IncrementTreeWithEdges n →
      {L : WellLabelledPlaneTree //
        L.tree.size = 2 * n + 1 ∧ ∀ u : L.tree.Vertex, outdegree u = 0 ∨ outdegree u = 2} :=
    fun T => ⟨T.1.mobile, T.1.size_mobileTree.trans (by rw [T.2]), T.1.outdegree_mobileTree⟩
  constructor
  · intro T₁ T₂ h
    have hmobile : T₁.1.mobile = T₂.1.mobile := by
      exact congrArg (fun X => X.1) h
    have huniq := existsUnique_mobile T₁.1.mobile T₁.1.outdegree_mobileTree
    rcases huniq with ⟨T₀, _, hTuniq⟩
    have h1 : T₁.1 = T₀ := hTuniq T₁.1 rfl
    have h2 : T₂.1 = T₀ := hTuniq T₂.1 hmobile.symm
    exact Subtype.ext (h1.trans h2.symm)
  · intro X
    rcases X with ⟨L, hsize, hbin⟩
    obtain ⟨T, hT, _⟩ := existsUnique_mobile L hbin
    have hnum : T.numNodes = n := by
      have hs : (mobileTree T).size = L.tree.size :=
        congrArg PlaneTree.size (congrArg WellLabelledPlaneTree.tree hT)
      rw [size_mobileTree, hsize] at hs
      omega
    refine ⟨⟨T, hnum⟩, ?_⟩
    exact Subtype.ext hT

end BrownianMap.IncrementTree

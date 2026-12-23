/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Quadrangulations.BinaryMobile
public import BrownianMap.Quadrangulations.MobileQuadrangulation
public import BrownianMap.Quadrangulations.CornerTable
import all BrownianMap.Quadrangulations.Pointing
import all BGW.RandomMaps.LabelledMobileAuxBase
import all BGW.RandomMaps.LabelledMobileAuxContour
import all BGW.RandomMaps.LabelledMobileAuxInsertion
import all BGW.RandomMaps.LabelledMobileAuxForward
import all BGW.RandomMaps.LabelledMobileAuxGeometry
import all BGW.RandomMaps.LabelledMobileAuxReconstruction
import all BGW.RandomMaps.LabelledMobile

/-!
# Edges of the map coded by a mobile in cyclic order around the vertices

The `2 n` corners of a tree with `n` edges index the edges of the quadrangulation coded by its
mobile. This file records their darts, their endpoints, their positions in the rotation, and the
cyclic order of the darts around each vertex.
-/

@[expose] public section

open BGW BGW.PlaneTree BGW.RandomMaps

namespace BrownianMap

private theorem finRange_pairwise_lt (N : ℕ) :
    List.Pairwise (fun a b : Fin N => a < b) (List.finRange N) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  rw [List.getElem_finRange hi, List.getElem_finRange hj]
  exact Fin.mk_lt_mk.mpr hij

private theorem offset_sub_mod {N i j m : ℕ} (hi : i < N) (hj : j < N)
    (hm2 : m ≤ N) (hmod : j = (i + m) % N) (hne : j ≠ i) :
    (j + N - i) % N = m := by
  have hm_lt : m < N := by
    by_contra h
    have hmN : m = N := by omega
    subst hmN
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt hi] at hmod
    exact hne hmod
  have hmod' : (i + m) % N = j := hmod.symm
  by_cases hlt : i + m < N
  · rw [Nat.mod_eq_of_lt hlt] at hmod'
    have h1 : j + N - i = m + N := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hm_lt]
  · have hge : N ≤ i + m := by omega
    have hsub : i + m - N < N := by omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub] at hmod'
    have h1 : j + N - i = m := by omega
    rw [h1, Nat.mod_eq_of_lt hm_lt]

private theorem pos_preceding_offset {N j k : ℕ} (hj : j < N) (hk : k < N - 1) :
    (j + N - (j + N - 1 - k) % N) % N = k + 1 := by
  have hN : 0 < N := by omega
  by_cases hkj : k < j
  · have hge : N ≤ j + N - 1 - k := by omega
    have hlt : j + N - 1 - k < 2 * N := by omega
    have hsub : j + N - 1 - k - N < N := by omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub]
    have h1 : j + N - (j + N - 1 - k - N) = N + k + 1 := by omega
    rw [h1, show N + k + 1 = (k + 1) + N by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  · have hlt : j + N - 1 - k < N := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have h1 : j + N - (j + N - 1 - k) = k + 1 := by omega
    rw [h1, Nat.mod_eq_of_lt (by omega)]

private theorem cellSource_val {n K : ℕ} (T : LabelledMobileCell n K) (i : Fin (n - 1)) :
    (cellSource T i).1 = i.1 := rfl

private theorem size_mobile_sub_one {T : IncrementTree} :
    T.mobile.tree.size - 1 = 2 * T.numNodes := by
  change T.mobileTree.size - 1 = 2 * T.numNodes
  rw [IncrementTree.size_mobileTree]
  omega

private theorem size_mobile_sub_one_eq {T : IncrementTree} {n : ℕ}
    (hT : T.numNodes = n) : T.mobile.tree.size - 1 = 2 * n := by
  rw [size_mobile_sub_one, hT]

private def dartOfCorner {n : ℕ} (hN : 0 < 2 * n) (i : ℕ) : Fin (2 * (2 * n)) :=
  if h : i < 2 * n then sourceDart ⟨i, h⟩ else sourceDart ⟨0, hN⟩

private theorem dartOfCorner_of_lt {n : ℕ} (hN : 0 < 2 * n) {i : ℕ}
    (h : i < 2 * n) : dartOfCorner hN i = sourceDart ⟨i, h⟩ := by
  simp [dartOfCorner, h]

private noncomputable def dartPos {n : ℕ}
    (L : LabelledMobileCell (2 * n + 1) (n + 1)) (d : Fin (2 * (2 * n))) : ℕ :=
  if _h : d.1 % 2 = 0 then
    2 * n * (d.1 / 2 + 1)
  else
    let i : Fin (2 * n) := ⟨d.1 / 2, by have hd := d.2; omega⟩
    match cellSuccessor L i with
    | some j => 2 * n * j.1 + ((j.1 + 2 * n - i.1) % (2 * n))
    | none => 2 * n - i.1

private theorem dartPos_source {n : ℕ}
    (L : LabelledMobileCell (2 * n + 1) (n + 1)) (i : Fin (2 * n)) :
    dartPos L (sourceDart i) = 2 * n * (i.1 + 1) := by
  unfold dartPos
  have h1 : (sourceDart i).1 % 2 = 0 := by simp [sourceDart]
  have h2 : (sourceDart i).1 / 2 = i.1 := by simp [sourceDart]
  rw [dite_eq_left h1, h2]

private theorem dartPos_target_some {n : ℕ}
    (L : LabelledMobileCell (2 * n + 1) (n + 1)) (i j : Fin (2 * n))
    (hs : cellSuccessor L i = some j) :
    dartPos L (targetDart i) =
      2 * n * j.1 + ((j.1 + 2 * n - i.1) % (2 * n)) := by
  unfold dartPos
  have h1 : (targetDart i).1 % 2 ≠ 0 := by simp [targetDart]
  have h2 : (targetDart i).1 / 2 = i.1 := by
    change (2 * i.1 + 1) / 2 = i.1
    omega
  rw [dite_eq_right h1]
  simp only [h2, hs]

private theorem dartPos_target_none {n : ℕ}
    (L : LabelledMobileCell (2 * n + 1) (n + 1)) (i : Fin (2 * n))
    (hs : cellSuccessor L i = none) :
    dartPos L (targetDart i) = 2 * n - i.1 := by
  unfold dartPos
  have h1 : (targetDart i).1 % 2 ≠ 0 := by simp [targetDart]
  have h2 : (targetDart i).1 / 2 = i.1 := by
    change (2 * i.1 + 1) / 2 = i.1
    omega
  rw [dite_eq_right h1]
  simp only [h2, hs]

private theorem cellSuccessor_eq {n : ℕ} (T : IncrementTreeWithEdges n) (i : Fin (2 * n)) :
    cellSuccessor T.mobileCell i =
      Option.map (Fin.cast (congrArg (fun k : ℕ => k - 1) T.mobileCell.2.1))
        (bdgjsSuccessor T.1.mobile (cellSource T.mobileCell i)) := rfl

private theorem cellSuccessor_some_iff {n : ℕ} (T : IncrementTreeWithEdges n)
    (L : LabelledMobileCell (2 * n + 1) (n + 1)) (hL : L.1 = T.1.mobile)
    (i j : Fin (2 * n)) :
    cellSuccessor L i = some j ↔
      ∃ m ∈ Finset.Icc 1 (2 * n),
        j.1 = (i.1 + m) % (2 * n) ∧
        T.1.vertexLabel (cornerVertex T.1.plane j.1) =
          T.1.vertexLabel (cornerVertex T.1.plane i.1) - 1 ∧
        ∀ k < m, T.1.vertexLabel (cornerVertex T.1.plane i.1) ≤
          T.1.vertexLabel (cornerVertex T.1.plane ((i.1 + k) % (2 * n))) := by
  rcases L with ⟨L1, hsize, hdeg⟩
  change L1 = T.1.mobile at hL
  subst L1
  have hsucc : cellSuccessor ⟨T.1.mobile, hsize, hdeg⟩ i =
      Option.map (Fin.cast (congrArg (fun k : ℕ => k - 1) hsize))
        (bdgjsSuccessor T.1.mobile (cellSource ⟨T.1.mobile, hsize, hdeg⟩ i)) := rfl
  rw [hsucc]
  constructor
  · intro hs
    cases hb : bdgjsSuccessor T.1.mobile (cellSource ⟨T.1.mobile, hsize, hdeg⟩ i) with
    | none => simp [hb] at hs
    | some j' =>
      have hj' : (Fin.cast (congrArg (fun k : ℕ => k - 1) hsize) j') = j := by
        simpa [hb] using hs
      have hval : j'.1 = j.1 := by
        rw [← hj']
        exact Fin.val_cast (congrArg (fun k : ℕ => k - 1) hsize) j'
      obtain ⟨m, hm, hjmod, hjlab, hmin⟩ :=
        (IncrementTree.bdgjsSuccessor_mobile_eq_some_iff T.1
          (cellSource ⟨T.1.mobile, hsize, hdeg⟩ i) j').mp hb
      have hi : (cellSource ⟨T.1.mobile, hsize, hdeg⟩ i).1 = i.1 :=
        cellSource_val _ _
      have hnum : BinaryTree.numNodes T.1 = n := T.2
      refine ⟨m, ?_, ?_, ?_, ?_⟩
      · simpa [hnum] using hm
      · rw [← hval]
        simpa [hi, hnum] using hjmod
      · rw [IncrementTree.vertexLabel_cornerVertex, IncrementTree.vertexLabel_cornerVertex]
        simpa [hval, hi] using hjlab
      · intro k hk
        rw [IncrementTree.vertexLabel_cornerVertex, IncrementTree.vertexLabel_cornerVertex]
        simpa [hi, hnum] using hmin k hk
  · rintro ⟨m, hm, hjmod, hjlab, hmin⟩
    have hnum : BinaryTree.numNodes T.1 = n := T.2
    have hm' : m ∈ Finset.Icc 1 (2 * BinaryTree.numNodes T.1) := by
      simpa [hnum] using hm
    let j' : Fin ((T.1.mobile).tree.size - 1) :=
      Fin.cast (congrArg (fun k : ℕ => k - 1) hsize).symm j
    have hjval : j'.1 = j.1 := Fin.val_cast _ _
    have hjmod' : j'.1 =
        ((cellSource ⟨T.1.mobile, hsize, hdeg⟩ i).1 + m) %
          (2 * BinaryTree.numNodes T.1) := by
      rw [hjval, cellSource_val, hnum, hjmod]
    have hjlab' : (T.1.contourLabels 0).getD j'.1 0 =
        (T.1.contourLabels 0).getD
          (cellSource ⟨T.1.mobile, hsize, hdeg⟩ i).1 0 - 1 := by
      rw [hjval, cellSource_val,
        ← IncrementTree.vertexLabel_cornerVertex T.1 j.1,
        ← IncrementTree.vertexLabel_cornerVertex T.1 i.1]
      exact hjlab
    have hmin' : ∀ k < m,
        (T.1.contourLabels 0).getD
          (cellSource ⟨T.1.mobile, hsize, hdeg⟩ i).1 0 ≤
        (T.1.contourLabels 0).getD
          (((cellSource ⟨T.1.mobile, hsize, hdeg⟩ i).1 + k) %
            (2 * BinaryTree.numNodes T.1)) 0 := by
      intro k hk
      have hkmod : (i.1 + k) % (2 * BinaryTree.numNodes T.1) = (i.1 + k) % (2 * n) := by
        rw [hnum]
      rw [cellSource_val, hkmod,
        ← IncrementTree.vertexLabel_cornerVertex T.1 ((i.1 + k) % (2 * n)),
        ← IncrementTree.vertexLabel_cornerVertex T.1 i.1]
      exact hmin k hk
    have hb := (IncrementTree.bdgjsSuccessor_mobile_eq_some_iff T.1
      (cellSource ⟨T.1.mobile, hsize, hdeg⟩ i) j').mpr
      ⟨m, hm', hjmod', hjlab', hmin'⟩
    rw [hb]
    rfl

private theorem cellSuccessor_none_iff {n : ℕ} (T : IncrementTreeWithEdges n)
    (L : LabelledMobileCell (2 * n + 1) (n + 1)) (hL : L.1 = T.1.mobile)
    (i : Fin (2 * n)) :
    cellSuccessor L i = none ↔
      ∀ u, T.1.vertexLabel (cornerVertex T.1.plane i.1) ≤ T.1.vertexLabel u := by
  rcases L with ⟨L1, hsize, hdeg⟩
  change L1 = T.1.mobile at hL
  subst L1
  have hsucc : cellSuccessor ⟨T.1.mobile, hsize, hdeg⟩ i =
      Option.map (Fin.cast (congrArg (fun k : ℕ => k - 1) hsize))
        (bdgjsSuccessor T.1.mobile (cellSource ⟨T.1.mobile, hsize, hdeg⟩ i)) := rfl
  rw [hsucc]
  constructor
  · intro hs u
    rw [Option.map_eq_none_iff] at hs
    have hnone := (IncrementTree.bdgjsSuccessor_mobile_eq_none_iff T.1
      (cellSource ⟨T.1.mobile, hsize, hdeg⟩ i)).mp hs
    have hmem : u.1 ∈ T.1.plane.vertexContour :=
      (PlaneTree.mem_vertexContour_iff T.1.plane u.1).mpr u.2
    have hmemlab : T.1.vertexLabel u ∈ T.1.contourLabels 0 := by
      rw [← IncrementTree.map_labelAt_vertexContour T.1 0]
      exact List.mem_map.mpr ⟨u.1, hmem, rfl⟩
    have hle := hnone (T.1.vertexLabel u) hmemlab
    rw [cellSource_val] at hle
    rw [IncrementTree.vertexLabel_cornerVertex T.1 i.1]
    exact hle
  · intro h
    rw [Option.map_eq_none_iff]
    apply (IncrementTree.bdgjsSuccessor_mobile_eq_none_iff T.1
      (cellSource ⟨T.1.mobile, hsize, hdeg⟩ i)).mpr
    intro y hy
    rw [← IncrementTree.map_labelAt_vertexContour T.1 0] at hy
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
    let vv : T.1.plane.Vertex := ⟨v, (PlaneTree.mem_vertexContour_iff T.1.plane v).mp hv⟩
    have hvlab : T.1.vertexLabel vv = T.1.labelAt 0 v := rfl
    rw [cellSource_val, ← IncrementTree.vertexLabel_cornerVertex T.1 i.1, ← hvlab]
    exact h vv

private theorem pointing_b_eq_cellSuccessor_map {n : ℕ} (T : IncrementTreeWithEdges n)
    (L : LabelledMobileCell (2 * n + 1) (n + 1)) (hL : L.1 = T.1.mobile)
    (i : Fin (2 * n)) :
    pointing_b T.1 L.1 L.2.1 i =
      (cellSuccessor L i).map (fun j => cornerVertex T.1.plane j.1) := by
  rcases L with ⟨L1, hsize, hdeg⟩
  change L1 = T.1.mobile at hL
  subst L1
  unfold pointing_b
  rw [show cellSuccessor ⟨T.1.mobile, hsize, hdeg⟩ i =
      Option.map (Fin.cast (congrArg (fun k : ℕ => k - 1) hsize))
        (bdgjsSuccessor T.1.mobile (cellSource ⟨T.1.mobile, hsize, hdeg⟩ i)) from rfl]
  have ha : pointing_a (T.1.mobile) hsize i =
      cellSource ⟨T.1.mobile, hsize, hdeg⟩ i := Fin.ext rfl
  rw [ha]
  cases hb : bdgjsSuccessor T.1.mobile (cellSource ⟨T.1.mobile, hsize, hdeg⟩ i) with
  | none => rfl
  | some j =>
    simp only [Option.map_some, Fin.val_cast]

private theorem whiteContourLeaf_cornerVertex {n : ℕ} (T : IncrementTreeWithEdges n)
    (L : LabelledMobileCell (2 * n + 1) (n + 1))
    (eLeaf : LeafVertex L.1.tree ≃ T.1.plane.Vertex)
    (hvLeaf : ∀ j : Fin L.1.tree.size,
      T.1.plane.vertexContour[j.1]? = some (eLeaf (rightmostLeafProjection L.1 j)).1)
    (i : Fin (L.1.tree.size - 1)) :
    eLeaf (whiteContourLeaf L.1 i) = cornerVertex T.1.plane i.1 := by
  have hwc : whiteContourLeaf L.1 i =
      rightmostLeafProjection L.1 (sourceCorner L.1 i) := by
    unfold whiteContourLeaf
    exact bdgjs_whiteContour_projection L.1 (sourceCorner L.1 i)
  rw [hwc]
  have hcv := pointing_cornerVertex_eq_leaf T.1 L.1 eLeaf hvLeaf (sourceCorner L.1 i)
  rw [← hcv]
  rfl

private theorem cellSuccessor_ne_self {n : ℕ} (T : IncrementTreeWithEdges n)
    (L : LabelledMobileCell (2 * n + 1) (n + 1)) (hL : L.1 = T.1.mobile)
    (j : Fin (2 * n)) : cellSuccessor L j ≠ some j := by
  intro hs
  obtain ⟨m, _hm, _hjmod, hjlab, _hmin⟩ :=
    (cellSuccessor_some_iff T L hL j j).mp hs
  omega

private theorem dartPos_target_precedingCorner {n : ℕ} (T : IncrementTreeWithEdges n)
    (L : LabelledMobileCell (2 * n + 1) (n + 1)) (hL : L.1 = T.1.mobile)
    {j k : Fin (2 * n)} (hgood : cellSuccessor L (precedingCorner j k) = some j) :
    dartPos L (targetDart (precedingCorner j k)) = 2 * n * j.1 + (k.1 + 1) := by
  have hklt : k.1 < 2 * n - 1 := by
    by_contra h
    have hk : k.1 = 2 * n - 1 := by have := k.2; omega
    have hjk : precedingCorner j k = j := by
      apply Fin.ext
      change (j.1 + 2 * n - 1 - k.1) % (2 * n) = j.1
      rw [hk]
      have hj := j.2
      have hsub : j.1 + 2 * n - 1 - (2 * n - 1) = j.1 := by omega
      rw [hsub, Nat.mod_eq_of_lt hj]
    rw [hjk] at hgood
    exact cellSuccessor_ne_self T L hL j hgood
  have hoff : (j.1 + 2 * n - (precedingCorner j k).1) % (2 * n) = k.1 + 1 := by
    unfold precedingCorner
    exact pos_preceding_offset j.2 hklt
  rw [dartPos_target_some L _ _ hgood, hoff]

private theorem dartPos_target_of_some {n : ℕ} (T : IncrementTreeWithEdges n)
    (L : LabelledMobileCell (2 * n + 1) (n + 1)) (hL : L.1 = T.1.mobile)
    {i j : Fin (2 * n)} (hs : cellSuccessor L i = some j) :
    2 * n * j.1 < dartPos L (targetDart i) ∧
      dartPos L (targetDart i) < 2 * n * (j.1 + 1) := by
  have hN : 0 < 2 * n := by have := i.2; omega
  have hne : j.1 ≠ i.1 := by
    intro h
    have hji : j = i := Fin.ext h
    rw [hji] at hs
    exact cellSuccessor_ne_self T L hL i hs
  have hoff_ne : (j.1 + 2 * n - i.1) % (2 * n) ≠ 0 := by
    have hi := i.2
    have hj := j.2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hlt' : j.1 + 2 * n - i.1 < 2 * n := by omega
      have hpos : 0 < j.1 + 2 * n - i.1 := by omega
      rw [Nat.mod_eq_of_lt hlt']
      omega
    · have hge : 2 * n ≤ j.1 + 2 * n - i.1 := by omega
      have hsub : j.1 + 2 * n - i.1 - 2 * n < 2 * n := by omega
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub]
      omega
  have hpos_off : 0 < (j.1 + 2 * n - i.1) % (2 * n) := Nat.pos_of_ne_zero hoff_ne
  have hlt_off : (j.1 + 2 * n - i.1) % (2 * n) < 2 * n := Nat.mod_lt _ hN
  rw [dartPos_target_some L i j hs]
  constructor
  · have h : 2 * n * j.1 + 0 < 2 * n * j.1 + (j.1 + 2 * n - i.1) % (2 * n) :=
      Nat.add_lt_add_left hpos_off _
    simpa using h
  · have h : 2 * n * j.1 + (j.1 + 2 * n - i.1) % (2 * n) < 2 * n * j.1 + 2 * n :=
      Nat.add_lt_add_left hlt_off _
    have h2 : 2 * n * j.1 + 2 * n = 2 * n * (j.1 + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
    omega

private theorem cornerDarts_split {n : ℕ} (L : LabelledMobileCell (2 * n + 1) (n + 1))
    (j : Fin (2 * n)) :
    cornerDarts L j =
      ((List.finRange (2 * n)).filter
        (fun k => cellSuccessor L (precedingCorner j k) == some j)).map
          (fun k => targetDart (precedingCorner j k)) ++ [sourceDart j] := by
  rw [cornerDarts_eq]
  congr 1
  rw [List.filter_map (f := precedingCorner j)]
  rw [List.map_map]
  rfl

private theorem dartPos_gt_of_mem_cornerDarts {n : ℕ} (T : IncrementTreeWithEdges n)
    (L : LabelledMobileCell (2 * n + 1) (n + 1)) (hL : L.1 = T.1.mobile)
    {j : Fin (2 * n)} {x : Fin (2 * (2 * n))} (hx : x ∈ cornerDarts L j) :
    2 * n * j.1 < dartPos L x := by
  rw [cornerDarts_split] at hx
  rcases List.mem_append.mp hx with hxA | hxs
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hxA
    have hgood : cellSuccessor L (precedingCorner j k) = some j :=
      beq_iff_eq.mp (List.mem_filter.mp hk).2
    exact (dartPos_target_of_some T L hL hgood).1
  · rw [List.mem_singleton] at hxs
    rw [hxs, dartPos_source]
    have h2 : 2 * n * (j.1 + 1) = 2 * n * j.1 + 2 * n := by
      rw [Nat.mul_add, Nat.mul_one]
    rw [h2]
    have hpos : 0 < 2 * n := by have := j.2; omega
    omega

private theorem dartPos_le_of_mem_cornerDarts {n : ℕ} (T : IncrementTreeWithEdges n)
    (L : LabelledMobileCell (2 * n + 1) (n + 1)) (hL : L.1 = T.1.mobile)
    {j : Fin (2 * n)} {x : Fin (2 * (2 * n))} (hx : x ∈ cornerDarts L j) :
    dartPos L x ≤ 2 * n * (j.1 + 1) := by
  rw [cornerDarts_split] at hx
  rcases List.mem_append.mp hx with hxA | hxs
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hxA
    have hgood : cellSuccessor L (precedingCorner j k) = some j :=
      beq_iff_eq.mp (List.mem_filter.mp hk).2
    exact le_of_lt (dartPos_target_of_some T L hL hgood).2
  · rw [List.mem_singleton] at hxs
    rw [hxs, dartPos_source]

private theorem dartPos_lt_of_mem_filterTargets {n : ℕ} (T : IncrementTreeWithEdges n)
    (L : LabelledMobileCell (2 * n + 1) (n + 1)) (hL : L.1 = T.1.mobile)
    {j : Fin (2 * n)} {x : Fin (2 * (2 * n))}
    (hx : x ∈ ((List.finRange (2 * n)).filter
      (fun k => cellSuccessor L (precedingCorner j k) == some j)).map
        (fun k => targetDart (precedingCorner j k))) :
    dartPos L x < 2 * n * (j.1 + 1) := by
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
  have hgood : cellSuccessor L (precedingCorner j k) = some j :=
    beq_iff_eq.mp (List.mem_filter.mp hk).2
  exact (dartPos_target_of_some T L hL hgood).2

private theorem cornerDarts_pairwise {n : ℕ} (T : IncrementTreeWithEdges n)
    (L : LabelledMobileCell (2 * n + 1) (n + 1)) (hL : L.1 = T.1.mobile)
    (j : Fin (2 * n)) :
    List.Pairwise (fun x y => dartPos L x < dartPos L y)
      (cornerDarts L j) := by
  rw [cornerDarts_split]
  rw [List.pairwise_append]
  refine ⟨?_, List.pairwise_singleton _ _, ?_⟩
  · rw [List.pairwise_map]
    let filt := (List.finRange (2 * n)).filter
      (fun k => cellSuccessor L (precedingCorner j k) == some j)
    have hbase := finRange_pairwise_lt (2 * n)
    have hfilt : List.Pairwise (fun a b : Fin (2 * n) => a < b) filt :=
      List.Pairwise.filter _ hbase
    rw [List.pairwise_iff_getElem] at hfilt ⊢
    intro a b ha hb hab
    have hlt : filt[a] < filt[b] := hfilt a b ha hb hab
    have hlt' : filt[a].1 < filt[b].1 := hlt
    have ha_mem : filt[a] ∈ filt := List.getElem_mem _
    have hb_mem : filt[b] ∈ filt := List.getElem_mem _
    have hgood_a : cellSuccessor L (precedingCorner j filt[a]) = some j :=
      beq_iff_eq.mp (List.mem_filter.mp ha_mem).2
    have hgood_b : cellSuccessor L (precedingCorner j filt[b]) = some j :=
      beq_iff_eq.mp (List.mem_filter.mp hb_mem).2
    rw [dartPos_target_precedingCorner T L hL hgood_a,
      dartPos_target_precedingCorner T L hL hgood_b]
    apply Nat.add_lt_add_left
    omega
  · intro x hx y hy
    rw [List.mem_singleton] at hy
    rw [hy, dartPos_source]
    exact dartPos_lt_of_mem_filterTargets T L hL hx

private theorem flatMap_cornerDarts_pairwise {n : ℕ} (T : IncrementTreeWithEdges n)
    (L : LabelledMobileCell (2 * n + 1) (n + 1)) (hL : L.1 = T.1.mobile) :
    List.Pairwise (fun x y => dartPos L x < dartPos L y)
      ((List.finRange (2 * n)).flatMap (cornerDarts L)) := by
  rw [List.pairwise_flatMap]
  refine ⟨?_, ?_⟩
  · intro j _
    exact cornerDarts_pairwise T L hL j
  · have hbase := finRange_pairwise_lt (2 * n)
    rw [List.pairwise_iff_getElem] at hbase ⊢
    intro a b ha hb hab x hx y hy
    let j1 := (List.finRange (2 * n))[a]'ha
    let j2 := (List.finRange (2 * n))[b]'hb
    have hjlt : j1 < j2 := hbase a b ha hb hab
    have hjlt' : j1.1 < j2.1 := hjlt
    have hle := dartPos_le_of_mem_cornerDarts T L hL (j := j1) hx
    have hgt := dartPos_gt_of_mem_cornerDarts T L hL (j := j2) hy
    have hmul : 2 * n * (j1.1 + 1) ≤ 2 * n * j2.1 := by
      apply Nat.mul_le_mul_left
      omega
    omega

private theorem insertedVertexDarts_pairwise {n : ℕ} (hn : 2 ≤ 2 * n + 1)
    (T : IncrementTreeWithEdges n) (L : LabelledMobileCell (2 * n + 1) (n + 1))
    (hL : L.1 = T.1.mobile) (w : Option (LeafVertex L.1.tree)) :
    List.Pairwise (fun x y => dartPos L x < dartPos L y)
      (insertedVertexDarts hn L w) := by
  classical
  cases w with
  | none =>
    show List.Pairwise (fun x y => dartPos L x < dartPos L y)
      (((List.finRange (2 * n)).filter (fun i => (cellSuccessor L i).isNone)).reverse.map
        targetDart)
    rw [List.pairwise_map, List.pairwise_reverse]
    let filt := (List.finRange (2 * n)).filter (fun i => (cellSuccessor L i).isNone)
    have hbase := finRange_pairwise_lt (2 * n)
    have hfilt : List.Pairwise (fun a b : Fin (2 * n) => a < b) filt :=
      List.Pairwise.filter _ hbase
    rw [List.pairwise_iff_getElem] at hfilt ⊢
    intro a b ha hb hab
    have hlt : filt[a] < filt[b] := hfilt a b ha hb hab
    have hlt' : filt[a].1 < filt[b].1 := hlt
    have ha_mem : filt[a] ∈ filt := List.getElem_mem _
    have hb_mem : filt[b] ∈ filt := List.getElem_mem _
    have ha_none : cellSuccessor L filt[a] = none :=
      Option.isNone_iff_eq_none.mp (List.mem_filter.mp ha_mem).2
    have hb_none : cellSuccessor L filt[b] = none :=
      Option.isNone_iff_eq_none.mp (List.mem_filter.mp hb_mem).2
    rw [dartPos_target_none L _ ha_none, dartPos_target_none L _ hb_none]
    omega
  | some u =>
    show List.Pairwise (fun x y => dartPos L x < dartPos L y)
      (((List.finRange (2 * n)).flatMap (cornerDarts L)).filter
        (fun d => decide (cellDartVertex L d = some u)))
    exact List.Pairwise.filter _ (flatMap_cornerDarts_pairwise T L hL)

private theorem not_between_of_pairwise {N : ℕ} (l : List (Fin (2 * N)))
    (pos : Fin (2 * N) → ℕ) (hl : l.Nodup) (hpos : l.Pairwise (fun a b => pos a < pos b))
    (σ : Fin (2 * N) → Fin (2 * N)) (hσ : ∀ a ∈ l, σ a = l.formPerm a)
    {x y : Fin (2 * N)} (hx : x ∈ l) (hy : y ∈ l) :
    ¬ ((pos x < pos y ∧ pos y < pos (σ x)) ∨
      (pos (σ x) < pos x ∧ (pos x < pos y ∨ pos y < pos (σ x)))) := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
  have hlen : 0 < l.length := by omega
  have hpos_iff : ∀ a b (ha : a < l.length) (hb : b < l.length),
      pos l[a] < pos l[b] ↔ a < b := by
    intro a b ha hb
    constructor
    · intro h
      by_contra hle
      have hba_le : b ≤ a := Nat.le_of_not_lt hle
      rcases lt_or_eq_of_le hba_le with hba | hba
      · have h' : pos l[b] < pos l[a] :=
          (List.pairwise_iff_getElem.mp hpos) b a hb ha hba
        omega
      · subst hba
        omega
    · intro hab
      exact (List.pairwise_iff_getElem.mp hpos) a b ha hb hab
  have hle_iff : ∀ a b (ha : a < l.length) (hb : b < l.length),
      pos l[b] ≤ pos l[a] ↔ b ≤ a := by
    intro a b ha hb
    constructor
    · intro h
      by_contra hnot
      have hab : a < b := Nat.lt_of_not_le hnot
      have hlt := (hpos_iff a b ha hb).mpr hab
      omega
    · intro hba
      by_contra hnot
      have hlt : pos l[a] < pos l[b] := Nat.lt_of_not_le hnot
      have hab : a < b := (hpos_iff a b ha hb).mp hlt
      omega
  rw [hσ l[i] (List.getElem_mem hi), List.formPerm_apply_getElem l hl i hi]
  by_cases hnext : i + 1 < l.length
  · have hmod : (i + 1) % l.length = i + 1 := Nat.mod_eq_of_lt hnext
    simp only [hmod]
    have hσ_gt : pos l[i] < pos l[i + 1] := (hpos_iff i (i + 1) hi hnext).mpr (by omega)
    by_cases hki : k ≤ i
    · have hy_le : pos l[k] ≤ pos l[i] := (hle_iff i k hi hk).mpr hki
      omega
    · have hik : i < k := by omega
      have hσ_le : pos l[i + 1] ≤ pos l[k] :=
        (hle_iff k (i + 1) hk (by omega)).mpr (by omega)
      omega
  · have hidx : i + 1 = l.length := by omega
    have hmod : (i + 1) % l.length = 0 := by rw [hidx, Nat.mod_self]
    simp only [hmod]
    have h0 : 0 < l.length := hlen
    have hσ_le : pos l[0] ≤ pos l[k] := (hle_iff k 0 hk h0).mpr (by omega)
    have hy_le : pos l[k] ≤ pos l[i] := (hle_iff i k hi hk).mpr (by omega)
    omega

private theorem eLeaf_symm_cornerVertex {n : ℕ} (T : IncrementTreeWithEdges n)
    (L : LabelledMobileCell (2 * n + 1) (n + 1))
    (eLeaf : LeafVertex L.1.tree ≃ T.1.plane.Vertex)
    (hvLeaf : ∀ j : Fin L.1.tree.size,
      T.1.plane.vertexContour[j.1]? = some (eLeaf (rightmostLeafProjection L.1 j)).1)
    (j : Fin (2 * n)) :
    eLeaf.symm (cornerVertex T.1.plane j.1) = whiteContourLeaf L.1 (cellSource L j) := by
  have hcv := whiteContourLeaf_cornerVertex T L eLeaf hvLeaf (cellSource L j)
  rw [cellSource_val] at hcv
  rw [← hcv, Equiv.symm_apply_apply]

private theorem plane_corner_count {n : ℕ} (T : IncrementTreeWithEdges n) :
    2 * (T.1.plane.size - 1) = 2 * n := by
  rw [IncrementTree.size_plane, T.2]
  omega

private theorem dart_order_raw {n : ℕ} (hn : 2 ≤ 2 * n + 1)
    (T : IncrementTreeWithEdges n) (L : LabelledMobileCell (2 * n + 1) (n + 1))
    (hL : L.1 = T.1.mobile)
    (eLeaf : LeafVertex L.1.tree ≃ T.1.plane.Vertex)
    (hvLeaf : ∀ j : Fin L.1.tree.size,
      T.1.plane.vertexContour[j.1]? = some (eLeaf (rightmostLeafProjection L.1 j)).1)
    (ε : Bool) :
    let S : RawOrientedPointedMap (2 * n) := bdgjsRawMap hn L ε
    ∃ (v : Option T.1.plane.Vertex ≃ OrbitClass S.rotation.vertex)
      (d : ℕ → Fin (2 * (2 * n)))
      (pos : Fin (2 * (2 * n)) → ℕ),
      v none = S.point ∧
      (∀ x, ∃! i, i < 2 * n ∧ (x = d i ∨ x = S.rotation.edge (d i))) ∧
      (∀ i < 2 * n, orbit S.rotation.vertex (d i) =
          v (some (cornerVertex T.1.plane i)) ∧
        ∃ a, IsCornerTarget T.1.vertexLabel i a ∧
          orbit S.rotation.vertex (S.rotation.edge (d i)) = v a) ∧
      d 0 = (if ε then S.rootDart else S.rotation.edge S.rootDart) ∧
      (∀ i < 2 * n, pos (d i) = 2 * n * (i + 1) ∧
        ((∃ m ∈ Finset.Icc 1 (2 * n),
            T.1.vertexLabel (cornerVertex T.1.plane ((i + m) % (2 * n))) =
              T.1.vertexLabel (cornerVertex T.1.plane i) - 1 ∧
            (∀ k < m, T.1.vertexLabel (cornerVertex T.1.plane i) ≤
              T.1.vertexLabel (cornerVertex T.1.plane ((i + k) % (2 * n)))) ∧
            pos (S.rotation.edge (d i)) = 2 * n * ((i + m) % (2 * n)) + m) ∨
          (∀ u, T.1.vertexLabel (cornerVertex T.1.plane i) ≤ T.1.vertexLabel u) ∧
            pos (S.rotation.edge (d i)) = 2 * n - i)) ∧
      (∀ x y, orbit S.rotation.vertex x = orbit S.rotation.vertex y →
        ¬ ((pos x < pos y ∧ pos y < pos (S.rotation.vertex x)) ∨
          (pos (S.rotation.vertex x) < pos x ∧
            (pos x < pos y ∨ pos y < pos (S.rotation.vertex x))))) ∧
      ∀ a b, (mapSimpleGraph S.rotation).dist (v a) (v b) =
        (cornerGraph T.1.plane T.1.vertexLabel).dist a b := by
  intro S
  have hN : 0 < 2 * n := by have := T.2; omega
  have hnum : BinaryTree.numNodes T.1 = n := T.2
  have hEdge : S.rotation.edge = pairedDartPerm (2 * n) := rfl
  have hVert : S.rotation.vertex = insertedCornerPermutation hn L := rfl
  let E : OrbitClass S.rotation.vertex ≃ Option (LeafVertex L.1.tree) := insertedOrbitEquiv hn L
  let vS : Option T.1.plane.Vertex ≃ OrbitClass S.rotation.vertex :=
    (Equiv.optionCongr eLeaf).symm.trans E.symm
  let dS : ℕ → Fin (2 * (2 * n)) := dartOfCorner hN
  let posS : Fin (2 * (2 * n)) → ℕ := dartPos L
  have hE_none : E S.point = none := rawForwardPoint_none hn L ε
  have hEvS : ∀ x : Option T.1.plane.Vertex, E (vS x) = Option.map eLeaf.symm x := by
    intro x
    cases x with
    | none =>
      change E (E.symm none) = none
      rw [E.apply_symm_apply]
    | some u =>
      change E (E.symm (some (eLeaf.symm u))) = some (eLeaf.symm u)
      rw [E.apply_symm_apply]
  have hv_none : vS none = S.point := by
    change E.symm none = S.point
    rw [← hE_none, E.symm_apply_apply]
  have hsource (i : Fin (2 * n)) :
      orbit S.rotation.vertex (sourceDart i) =
        vS (some (cornerVertex T.1.plane i.1)) := by
    apply E.injective
    have hE_src : E (orbit S.rotation.vertex (sourceDart i)) =
        some (whiteContourLeaf L.1 (cellSource L i)) := by
      change cellDartVertex L (sourceDart i) = _
      rw [cellDartVertex, cellCorner_source, Option.map_some]
    have hE_vS : E (vS (some (cornerVertex T.1.plane i.1))) =
        some (eLeaf.symm (cornerVertex T.1.plane i.1)) := by
      rw [hEvS, Option.map_some]
    rw [hE_src, hE_vS]
    congr 1
    have hcv := whiteContourLeaf_cornerVertex T L eLeaf hvLeaf (cellSource L i)
    rw [cellSource_val] at hcv
    rw [← hcv, Equiv.symm_apply_apply]
  let aS (i : Fin (2 * n)) : Option T.1.plane.Vertex := pointing_b T.1 L.1 L.2.1 i
  have haS_eq (i : Fin (2 * n)) :
      aS i = (cellSuccessor L i).map (fun j => cornerVertex T.1.plane j.1) :=
    pointing_b_eq_cellSuccessor_map T L hL i
  have hisTarget (i : Fin (2 * n)) :
      IsCornerTarget T.1.vertexLabel i.1 (aS i) :=
    pointing_b_isCornerTarget T.1 T.2 L.1 L.2.1 hL i
  have htarget (i : Fin (2 * n)) :
      orbit S.rotation.vertex (targetDart i) = vS (aS i) := by
    apply E.injective
    have hLHS : E (orbit S.rotation.vertex (targetDart i)) =
        (cellSuccessor L i).map (fun j => whiteContourLeaf L.1 (cellSource L j)) := by
      change cellDartVertex L (targetDart i) = _
      rw [cellDartVertex, cellCorner_target]
    have hRHS : E (vS (aS i)) =
        (cellSuccessor L i).map (fun j => whiteContourLeaf L.1 (cellSource L j)) := by
      rw [haS_eq, hEvS, Option.map_map]
      congr 1
      funext j
      exact eLeaf_symm_cornerVertex T L eLeaf hvLeaf j
    rw [hLHS, hRHS]
  have huniq : ∀ x : Fin (2 * (2 * n)),
      ∃! i, i < 2 * n ∧ (x = dS i ∨ x = S.rotation.edge (dS i)) := by
    intro x
    obtain ⟨i, hx | hx⟩ := source_or_target x
    · refine ⟨i.1, ⟨i.2, Or.inl ?_⟩, ?_⟩
      · rw [hx]
        exact (dartOfCorner_of_lt hN i.2).symm
      · rintro j ⟨hj, hxj | hxj⟩
        · have hd : dS j = sourceDart ⟨j, hj⟩ := dartOfCorner_of_lt hN hj
          rw [hd] at hxj
          rw [hx] at hxj
          have hij := sourceDart_injective (2 * n) hxj
          exact (Fin.ext_iff.mp hij).symm
        · have hd : dS j = sourceDart ⟨j, hj⟩ := dartOfCorner_of_lt hN hj
          rw [hd, hEdge, paired_source] at hxj
          rw [hx] at hxj
          exact ((targetDart_ne_sourceDart ⟨j, hj⟩ i).symm hxj).elim
    · refine ⟨i.1, ⟨i.2, Or.inr ?_⟩, ?_⟩
      · have hd : dS i.1 = sourceDart i := dartOfCorner_of_lt hN i.2
        rw [hd, hEdge, paired_source, hx]
      · rintro j ⟨hj, hxj | hxj⟩
        · have hd : dS j = sourceDart ⟨j, hj⟩ := dartOfCorner_of_lt hN hj
          rw [hd] at hxj
          rw [hx] at hxj
          exact (targetDart_ne_sourceDart i ⟨j, hj⟩ hxj).elim
        · have hd : dS j = sourceDart ⟨j, hj⟩ := dartOfCorner_of_lt hN hj
          rw [hd, hEdge, paired_source] at hxj
          rw [hx] at hxj
          have hij := targetDart_injective (2 * n) hxj
          exact (Fin.ext_iff.mp hij).symm
  have hvertex_target : ∀ i < 2 * n,
      orbit S.rotation.vertex (dS i) = vS (some (cornerVertex T.1.plane i)) ∧
        ∃ a, IsCornerTarget T.1.vertexLabel i a ∧
          orbit S.rotation.vertex (S.rotation.edge (dS i)) = vS a := by
    intro i hi
    let iF : Fin (2 * n) := ⟨i, hi⟩
    have hd : dS i = sourceDart iF := dartOfCorner_of_lt hN hi
    constructor
    · rw [hd]
      exact hsource iF
    · refine ⟨aS iF, ?_, ?_⟩
      · exact hisTarget iF
      · rw [hd, hEdge, paired_source]
        exact htarget iF
  have hroot : dS 0 = (if ε then S.rootDart else S.rotation.edge S.rootDart) := by
    have hd0 : dS 0 = sourceDart ⟨0, hN⟩ := dartOfCorner_of_lt hN hN
    rw [hd0]
    cases ε
    · change sourceDart (⟨0, hN⟩ : Fin (2 * n)) =
        S.rotation.edge (targetDart (⟨0, hN⟩ : Fin (2 * n)))
      rw [hEdge, paired_target]
    · rfl
  have hpos : ∀ i < 2 * n, posS (dS i) = 2 * n * (i + 1) ∧
      ((∃ m ∈ Finset.Icc 1 (2 * n),
          T.1.vertexLabel (cornerVertex T.1.plane ((i + m) % (2 * n))) =
            T.1.vertexLabel (cornerVertex T.1.plane i) - 1 ∧
          (∀ k < m, T.1.vertexLabel (cornerVertex T.1.plane i) ≤
            T.1.vertexLabel (cornerVertex T.1.plane ((i + k) % (2 * n)))) ∧
          posS (S.rotation.edge (dS i)) = 2 * n * ((i + m) % (2 * n)) + m) ∨
        (∀ u, T.1.vertexLabel (cornerVertex T.1.plane i) ≤ T.1.vertexLabel u) ∧
          posS (S.rotation.edge (dS i)) = 2 * n - i) := by
    intro i hi
    let iF : Fin (2 * n) := ⟨i, hi⟩
    have hd : dS i = sourceDart iF := dartOfCorner_of_lt hN hi
    have hpos_d : posS (dS i) = 2 * n * (i + 1) := by
      change dartPos L (dS i) = 2 * n * (i + 1)
      rw [hd, dartPos_source]
    refine ⟨hpos_d, ?_⟩
    have hedge : S.rotation.edge (dS i) = targetDart iF := by
      rw [hd, hEdge, paired_source]
    cases hs : cellSuccessor L iF with
    | some j =>
      left
      obtain ⟨m, hm, hjmod, hjlab, hmin⟩ :=
        (cellSuccessor_some_iff T L hL iF j).mp hs
      have hne : j.1 ≠ iF.1 := by
        intro h
        have hji : j = iF := Fin.ext h
        rw [hji] at hs
        exact cellSuccessor_ne_self T L hL iF hs
      have hm2 : m ≤ 2 * n := (Finset.mem_Icc.mp hm).2
      have hoff := offset_sub_mod iF.2 j.2 hm2 hjmod hne
      have hpos_e : posS (S.rotation.edge (dS i)) =
          2 * n * j.1 + ((j.1 + 2 * n - iF.1) % (2 * n)) := by
        change dartPos L (S.rotation.edge (dS i)) = _
        rw [hedge]
        exact dartPos_target_some L iF j hs
      have hpos_e' : posS (S.rotation.edge (dS i)) =
          2 * n * ((i + m) % (2 * n)) + m := by
        rw [hpos_e, hoff, ← hjmod]
      refine ⟨m, hm, ?_, ?_, hpos_e'⟩
      · have : (i + m) % (2 * n) = j.1 := by
          rw [← hjmod]
        rw [this]
        exact hjlab
      · intro k hk
        have hk' : (i + k) % (2 * n) = (iF.1 + k) % (2 * n) := rfl
        rw [hk']
        exact hmin k hk
    | none =>
      right
      have hnone := (cellSuccessor_none_iff T L hL iF).mp hs
      have hpos_e : posS (S.rotation.edge (dS i)) = 2 * n - i := by
        change dartPos L (S.rotation.edge (dS i)) = _
        rw [hedge]
        exact dartPos_target_none L iF hs
      refine ⟨?_, hpos_e⟩
      intro u
      exact hnone u
  have hcyclic : ∀ x y : Fin (2 * (2 * n)),
      orbit S.rotation.vertex x = orbit S.rotation.vertex y →
        ¬ ((posS x < posS y ∧ posS y < posS (S.rotation.vertex x)) ∨
          (posS (S.rotation.vertex x) < posS x ∧
            (posS x < posS y ∨ posS y < posS (S.rotation.vertex x)))) := by
    intro x y horb
    have hcell : cellDartVertex L x = cellDartVertex L y := by
      change E (orbit S.rotation.vertex x) = E (orbit S.rotation.vertex y)
      rw [horb]
    let l := insertedVertexDarts hn L (cellDartVertex L x)
    have hl_nodup : l.Nodup := insertedVertexDarts_nodup hn L _
    have hl_pos : l.Pairwise (fun a b => posS a < posS b) :=
      insertedVertexDarts_pairwise hn T L hL (cellDartVertex L x)
    have hσ : ∀ a ∈ l, S.rotation.vertex a = l.formPerm a := by
      intro a ha
      have hca : cellDartVertex L a = cellDartVertex L x :=
        (mem_insertedVertexDarts_iff hn L _ a).mp ha
      rw [hVert]
      change insertedCornerSuccessor hn L a = _
      rw [insertedCornerSuccessor_eq_formPerm, hca]
    have hx : x ∈ l := (mem_insertedVertexDarts_iff hn L _ x).mpr rfl
    have hy : y ∈ l := (mem_insertedVertexDarts_iff hn L _ y).mpr hcell.symm
    exact not_between_of_pairwise l posS hl_nodup hl_pos S.rotation.vertex hσ hx hy
  have hdist : ∀ a b : Option T.1.plane.Vertex,
      (mapSimpleGraph S.rotation).dist (vS a) (vS b) =
        (cornerGraph T.1.plane T.1.vertexLabel).dist a b := by
    have hcorners := plane_corner_count T
    let f : cornerGraph T.1.plane T.1.vertexLabel ≃g mapSimpleGraph S.rotation :=
      { toEquiv := vS
        map_rel_iff' := by
          intro a b
          change mapAdj S.rotation (vS a) (vS b) ↔
            (cornerGraph T.1.plane T.1.vertexLabel).Adj a b
          constructor
          · rintro ⟨d, hda, hdb⟩
            obtain ⟨i, rfl | rfl⟩ := source_or_target d
            · have ha : a = some (cornerVertex T.1.plane i.1) :=
                vS.injective (hda.symm.trans (hsource i))
              have hb : b = aS i :=
                vS.injective (by
                  rw [← hdb, hEdge, paired_source]
                  exact htarget i)
              refine (isCornerGraph_cornerGraph T.1.plane T.1.vertexLabel _ _).mpr
                ⟨i.1, by omega, Or.inl ⟨ha, hb ▸ hisTarget i⟩⟩
            · have ha : a = aS i := vS.injective (hda.symm.trans (htarget i))
              have hb : b = some (cornerVertex T.1.plane i.1) :=
                vS.injective (by
                  rw [← hdb, hEdge, paired_target]
                  exact hsource i)
              refine (isCornerGraph_cornerGraph T.1.plane T.1.vertexLabel _ _).mpr
                ⟨i.1, by omega, Or.inr ⟨hb, ha ▸ hisTarget i⟩⟩
          · intro hcorner
            obtain ⟨i, hi, hcase⟩ :=
              (isCornerGraph_cornerGraph T.1.plane T.1.vertexLabel a b).mp hcorner
            have hiN : i < 2 * n := by rw [hcorners] at hi; exact hi
            let iF : Fin (2 * n) := ⟨i, hiN⟩
            rcases hcase with ⟨ha, hbt⟩ | ⟨hb, hat⟩
            · have hb : b = aS iF :=
                pointing_isCornerTarget_unique T.1 T.2 L.1 L.2.1 hL iF hbt
              refine ⟨sourceDart iF, ?_, ?_⟩
              · rw [ha]
                exact hsource iF
              · rw [hb, ← htarget iF]
                rw [hEdge, paired_source]
            · have ha : a = aS iF :=
                pointing_isCornerTarget_unique T.1 T.2 L.1 L.2.1 hL iF hat
              refine ⟨targetDart iF, ?_, ?_⟩
              · rw [ha]
                exact htarget iF
              · rw [hb]
                rw [hEdge, paired_target]
                exact hsource iF }
    have hconnH : (mapSimpleGraph S.rotation).Connected := mapSimpleGraph_connected _
    have hconnG : (cornerGraph T.1.plane T.1.vertexLabel).Connected :=
      SimpleGraph.Connected.map f.symm.toHom f.symm.toEquiv.surjective hconnH
    intro a b
    exact graphIso_dist f hconnG hconnH a b
  exact ⟨vS, dS, posS, hv_none, huniq, hvertex_target, hroot, hpos, hcyclic, hdist⟩

/-- **The edges of the map coded by a mobile and their cyclic order around the vertices.** Let `n ≥
1` and let `R` represent the quadrangulation coded by the mobile of a tree `T` with `n` edges and a
sign. Its vertices are those of the tree and the distinguished one. Each of the `2 n` corners `i`
has its own edge, whose dart `d i` is at the vertex of the corner; it leads to the vertex of the
successor of the corner, or to the distinguished vertex if the label of the corner is minimal. The
root edge is that of the corner `0`, from the root of the tree if the sign is `true`. Turning around
a vertex, the darts come in the cyclic order of their positions `pos`: around a vertex of the tree
the corners come in the order of the contour; at the corner `j`, the edges that arrive there come
first, starting with the one drawn from the closest corner before `j`, and then the edge drawn from
`j`. Around the distinguished vertex, the edges come in the decreasing order of the corners from
which they are drawn. The graph distances of the map are those of the graph drawn from the corners
of the tree. -/
theorem IncrementTreeWithEdges.exists_dart_order {n : ℕ} (hn : 2 ≤ 2 * n + 1)
    (T : IncrementTreeWithEdges n) (ε : Bool) (R : RawOrientedPointedMap (2 * n))
    (hR : OrientedRootedPointedBipartiteMap.ofRaw R = (bdgjsMap hn T.mobileCell ε).1) :
    ∃ (v : Option T.1.plane.Vertex ≃ OrbitClass R.rotation.vertex)
      (d : ℕ → Fin (2 * (2 * n))) (pos : Fin (2 * (2 * n)) → ℕ),
      v none = R.point ∧
      (∀ x, ∃! i, i < 2 * n ∧ (x = d i ∨ x = R.rotation.edge (d i))) ∧
      (∀ i < 2 * n, orbit R.rotation.vertex (d i) =
          v (some (cornerVertex T.1.plane i)) ∧
        ∃ a, IsCornerTarget T.1.vertexLabel i a ∧
          orbit R.rotation.vertex (R.rotation.edge (d i)) = v a) ∧
      d 0 = (if ε then R.rootDart else R.rotation.edge R.rootDart) ∧
      (∀ i < 2 * n, pos (d i) = 2 * n * (i + 1) ∧
        ((∃ m ∈ Finset.Icc 1 (2 * n),
            T.1.vertexLabel (cornerVertex T.1.plane ((i + m) % (2 * n))) =
              T.1.vertexLabel (cornerVertex T.1.plane i) - 1 ∧
            (∀ k < m, T.1.vertexLabel (cornerVertex T.1.plane i) ≤
              T.1.vertexLabel (cornerVertex T.1.plane ((i + k) % (2 * n)))) ∧
            pos (R.rotation.edge (d i)) = 2 * n * ((i + m) % (2 * n)) + m) ∨
          (∀ u, T.1.vertexLabel (cornerVertex T.1.plane i) ≤ T.1.vertexLabel u) ∧
            pos (R.rotation.edge (d i)) = 2 * n - i)) ∧
      (∀ x y, orbit R.rotation.vertex x = orbit R.rotation.vertex y →
        ¬ ((pos x < pos y ∧ pos y < pos (R.rotation.vertex x)) ∨
          (pos (R.rotation.vertex x) < pos x ∧
            (pos x < pos y ∨ pos y < pos (R.rotation.vertex x))))) ∧
      ∀ a b, (mapSimpleGraph R.rotation).dist (v a) (v b) =
        (cornerGraph T.1.plane T.1.vertexLabel).dist a b := by
  classical
  let L : LabelledMobileCell (2 * n + 1) (n + 1) :=
    ⟨T.1.mobile, by
      change T.1.mobileTree.size = 2 * n + 1
      rw [IncrementTree.size_mobileTree, T.2], by
      change T.1.mobileTree.degreeCount 0 = n + 1
      rw [IncrementTree.degreeCount_mobileTree, T.2]⟩
  have hLcell : T.mobileCell = L := by apply Subtype.ext; rfl
  have hL : L.1 = T.1.mobile := rfl
  rw [hLcell] at hR
  let S : RawOrientedPointedMap (2 * n) := bdgjsRawMap hn L ε
  have hR' : OrientedRootedPointedBipartiteMap.ofRaw R =
      OrientedRootedPointedBipartiteMap.ofRaw S := hR
  obtain ⟨p, hα, hσ, hr, hp⟩ :=
    OrientedRootedPointedBipartiteMap.ofRaw_eq_iff.mp hR'.symm
  obtain ⟨eLeaf, hvLeaf, _⟩ := IncrementTree.exists_leafEquiv T.1
  obtain ⟨vS, dS, posS, hv_none, huniqS, hvtS, hrootS, hposS, hcycS, hdistS⟩ :=
    dart_order_raw hn T L hL eLeaf hvLeaf ε
  let V : OrbitClass S.rotation.vertex ≃ OrbitClass R.rotation.vertex := orbitEquiv p hσ
  let vR : Option T.1.plane.Vertex ≃ OrbitClass R.rotation.vertex := vS.trans V
  let dR : ℕ → Fin (2 * (2 * n)) := fun i => p (dS i)
  let posR : Fin (2 * (2 * n)) → ℕ := fun x => posS (p.symm x)
  have hvR_none : vR none = R.point := by
    change V (vS none) = R.point
    rw [hv_none]
    exact hp
  have huniqR : ∀ x : Fin (2 * (2 * n)),
      ∃! i, i < 2 * n ∧ (x = dR i ∨ x = R.rotation.edge (dR i)) := by
    intro x
    let y := p.symm x
    obtain ⟨i, hiP, hiuniq⟩ := huniqS y
    refine ⟨i, ?_, ?_⟩
    · refine ⟨hiP.1, ?_⟩
      rcases hiP.2 with hy | hy
      · left
        change x = p (dS i)
        rw [← p.apply_symm_apply x]
        change p y = p (dS i)
        rw [hy]
      · right
        change x = R.rotation.edge (p (dS i))
        rw [← p.apply_symm_apply x]
        change p y = R.rotation.edge (p (dS i))
        rw [hy, hα]
    · intro j hjP
      rcases hjP.2 with hxj | hxj
      · apply hiuniq j
        refine ⟨hjP.1, Or.inl ?_⟩
        change p.symm x = dS j
        rw [hxj]
        exact p.symm_apply_apply (dS j)
      · apply hiuniq j
        refine ⟨hjP.1, Or.inr ?_⟩
        change p.symm x = S.rotation.edge (dS j)
        rw [hxj]
        change p.symm (R.rotation.edge (p (dS j))) = S.rotation.edge (dS j)
        rw [← hα]
        exact p.symm_apply_apply (S.rotation.edge (dS j))
  have hV_orbit (d : Fin (2 * (2 * n))) :
      V (orbit S.rotation.vertex d) = orbit R.rotation.vertex (p d) := rfl
  have hvtR : ∀ i < 2 * n, orbit R.rotation.vertex (dR i) =
      vR (some (cornerVertex T.1.plane i)) ∧
        ∃ a, IsCornerTarget T.1.vertexLabel i a ∧
          orbit R.rotation.vertex (R.rotation.edge (dR i)) = vR a := by
    intro i hi
    obtain ⟨hsrc, a, htarget, hedge⟩ := hvtS i hi
    constructor
    · change orbit R.rotation.vertex (p (dS i)) = V (vS (some (cornerVertex T.1.plane i)))
      rw [← hV_orbit (dS i), hsrc]
    · refine ⟨a, htarget, ?_⟩
      change orbit R.rotation.vertex (R.rotation.edge (p (dS i))) =
        V (vS a)
      rw [← hα (dS i), ← hV_orbit (S.rotation.edge (dS i)), hedge]
  have hrootR : dR 0 = (if ε then R.rootDart else R.rotation.edge R.rootDart) := by
    change p (dS 0) = _
    rw [hrootS]
    cases ε with
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      rw [hα, hr]
    | true =>
      simp only [ite_true]
      exact hr
  have hpos_edge (i : ℕ) :
      posR (R.rotation.edge (dR i)) = posS (S.rotation.edge (dS i)) := by
    change posS (p.symm (R.rotation.edge (p (dS i)))) = _
    rw [← hα (dS i)]
    exact congrArg posS (p.symm_apply_apply (S.rotation.edge (dS i)))
  have hposR : ∀ i < 2 * n, posR (dR i) = 2 * n * (i + 1) ∧
      ((∃ m ∈ Finset.Icc 1 (2 * n),
          T.1.vertexLabel (cornerVertex T.1.plane ((i + m) % (2 * n))) =
            T.1.vertexLabel (cornerVertex T.1.plane i) - 1 ∧
          (∀ k < m, T.1.vertexLabel (cornerVertex T.1.plane i) ≤
            T.1.vertexLabel (cornerVertex T.1.plane ((i + k) % (2 * n)))) ∧
          posR (R.rotation.edge (dR i)) = 2 * n * ((i + m) % (2 * n)) + m) ∨
        (∀ u, T.1.vertexLabel (cornerVertex T.1.plane i) ≤ T.1.vertexLabel u) ∧
          posR (R.rotation.edge (dR i)) = 2 * n - i) := by
    intro i hi
    obtain ⟨hpos_d, hdisj⟩ := hposS i hi
    constructor
    · change posS (p.symm (p (dS i))) = _
      rw [p.symm_apply_apply]
      exact hpos_d
    · rcases hdisj with ⟨m, hm, hlab, hmin, hpos_e⟩ | ⟨hmin, hpos_e⟩
      · left
        refine ⟨m, hm, hlab, hmin, ?_⟩
        rw [hpos_edge i, hpos_e]
      · right
        refine ⟨hmin, ?_⟩
        rw [hpos_edge i, hpos_e]
  have hcycR : ∀ x y : Fin (2 * (2 * n)),
      orbit R.rotation.vertex x = orbit R.rotation.vertex y →
        ¬ ((posR x < posR y ∧ posR y < posR (R.rotation.vertex x)) ∨
          (posR (R.rotation.vertex x) < posR x ∧
            (posR x < posR y ∨ posR y < posR (R.rotation.vertex x)))) := by
    intro x y horb
    let x' := p.symm x
    let y' := p.symm y
    have hVx : V (orbit S.rotation.vertex x') = orbit R.rotation.vertex x := by
      rw [hV_orbit x']
      change orbit R.rotation.vertex (p (p.symm x)) = orbit R.rotation.vertex x
      rw [p.apply_symm_apply]
    have hVy : V (orbit S.rotation.vertex y') = orbit R.rotation.vertex y := by
      rw [hV_orbit y']
      change orbit R.rotation.vertex (p (p.symm y)) = orbit R.rotation.vertex y
      rw [p.apply_symm_apply]
    have horbS : orbit S.rotation.vertex x' = orbit S.rotation.vertex y' := by
      apply V.injective
      rw [hVx, hVy, horb]
    have hvert : p.symm (R.rotation.vertex x) = S.rotation.vertex x' := by
      have hx' : p x' = x := p.apply_symm_apply x
      have h := hσ x'
      rw [hx'] at h
      rw [← h]
      exact p.symm_apply_apply (S.rotation.vertex x')
    have h := hcycS x' y' horbS
    change ¬ ((posS x' < posS y' ∧ posS y' < posS (p.symm (R.rotation.vertex x))) ∨
      (posS (p.symm (R.rotation.vertex x)) < posS x' ∧
        (posS x' < posS y' ∨ posS y' < posS (p.symm (R.rotation.vertex x)))))
    rw [hvert]
    exact h
  have hdistR : ∀ a b : Option T.1.plane.Vertex,
      (mapSimpleGraph R.rotation).dist (vR a) (vR b) =
        (cornerGraph T.1.plane T.1.vertexLabel).dist a b := by
    intro a b
    have h := graphIso_dist (vertexRotationIso p hα hσ)
      (mapSimpleGraph_connected S.rotation) (mapSimpleGraph_connected R.rotation)
      (vS a) (vS b)
    change (mapSimpleGraph R.rotation).dist (vR a) (vR b) =
      (mapSimpleGraph S.rotation).dist (vS a) (vS b) at h
    rw [h, hdistS a b]
  exact ⟨vR, dR, posR, hvR_none, huniqR, hvtR, hrootR, hposR, hcycR, hdistR⟩

end BrownianMap

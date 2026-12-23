/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Quadrangulations.UniformIncrementTree
public import BrownianMap.Quadrangulations.Reroot
public import BrownianMap.Quadrangulations.TreeLaw
public import BGW.Tree.ContourVertices

/-!
# Plane trees and labels coded by binary trees

A tree with increments is sent to a plane tree, and the labels read along its contour are compared
with the vertex labels of the plane tree. A plane tree with a compatible integer labelling comes
from a unique tree with increments, each plane tree with `n` edges has `3 ^ n` increment families,
and the image of the uniform tree with increments is the uniform plane tree.
-/

@[expose] public section

open MeasureTheory BGW
open scoped ENNReal

namespace BrownianMap.IncrementTree

/-- The plane tree of a tree with increments. -/
def plane : IncrementTree → PlaneTree
  | .nil => PlaneTree.leaf
  | .node _ t s => PlaneTree.node (plane t :: (plane s).children)

/-- The label of the vertex of address `u` when the root has label `x` (an arbitrary value if `u` is
not a vertex). -/
def labelAt : IncrementTree → ℤ → List ℕ → ℤ
  | .nil, x, _ => x
  | .node _ _ _, x, [] => x
  | .node ε t _, x, 0 :: u => labelAt t (x + ε) u
  | .node _ _ s, x, (i + 1) :: u => labelAt s x (i :: u)

private def raiseIdx : List ℕ → List ℕ
  | [] => []
  | i :: u => (i + 1) :: u

private theorem map_raiseIdx_cons (i : ℕ) (l : List (List ℕ)) :
    (l.map (List.cons i)).map raiseIdx = l.map (List.cons (i + 1)) := by
  have h : (raiseIdx ∘ List.cons i) = List.cons (i + 1) := by
    funext v
    cases v <;> rfl
  rw [List.map_map, h]

private theorem map_raiseIdx_block (i : ℕ) (c : PlaneTree) :
    List.map raiseIdx (c.vertexContour.map (List.cons i) ++ [[]]) =
      c.vertexContour.map (List.cons (i + 1)) ++ [[]] := by
  rw [List.map_append, List.map_singleton, map_raiseIdx_cons]
  rfl

private theorem map_raiseIdx_mapIdx (cs : List PlaneTree) :
    List.map (List.map raiseIdx)
        (cs.mapIdx fun i c => c.vertexContour.map (List.cons i) ++ [[]]) =
      cs.mapIdx fun i c => c.vertexContour.map (List.cons (i + 1)) ++ [[]] := by
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    rw [List.getElem_map, List.getElem_mapIdx, List.getElem_mapIdx]
    exact map_raiseIdx_block i (cs[i]'(by simpa using hi))

private theorem contour_node_cons (a : PlaneTree) (cs : List PlaneTree) :
    (PlaneTree.node (a :: cs)).contour =
      0 :: (a.contour.map Nat.succ ++ (PlaneTree.node cs).contour) := by
  rw [PlaneTree.contour_node, List.map_cons, List.flatten_cons, List.append_assoc,
    PlaneTree.contour_node]
  simp

private theorem map_raise_vertexContour_node (cs : List PlaneTree) :
    (PlaneTree.node cs).vertexContour.map raiseIdx =
      [] :: (cs.mapIdx fun i c => c.vertexContour.map (List.cons (i + 1)) ++ [[]]).flatten := by
  rw [PlaneTree.vertexContour_node, List.map_cons, List.map_flatten, map_raiseIdx_mapIdx]
  rfl

private theorem vertexContour_node_cons (a : PlaneTree) (cs : List PlaneTree) :
    (PlaneTree.node (a :: cs)).vertexContour =
      [] :: (a.vertexContour.map (List.cons 0) ++
        (PlaneTree.node cs).vertexContour.map raiseIdx) := by
  rw [PlaneTree.vertexContour_node, List.mapIdx_cons, List.flatten_cons, List.append_assoc,
    List.singleton_append]
  rw [map_raise_vertexContour_node cs]

private theorem contourHeights_succ (T : IncrementTree) (h : ℕ) :
    T.contourHeights (h + 1) = (T.contourHeights h).map Nat.succ := by
  induction T generalizing h with
  | nil => rfl
  | node ε t s iht ihs =>
    rw [contourHeights, contourHeights, List.map_cons, List.map_append,
      iht (h + 1), ihs h]

/-- The plane tree of a tree with increments has one more vertex than its number of edges. -/
theorem size_plane (T : IncrementTree) : T.plane.size = T.numNodes + 1 := by
  induction T with
  | nil => rfl
  | node ε t s iht ihs =>
    simp only [plane, PlaneTree.size_node, BinaryTree.numNodes, List.map_cons, List.sum_cons,
      iht]
    have hs : 1 + (List.map PlaneTree.size (plane s).children).sum = (plane s).size := by
      rw [← PlaneTree.size_node, PlaneTree.node_children]
    rw [ihs] at hs
    omega

/-- The contour of the plane tree is the contour heights of the tree with increments. -/
theorem contour_plane (T : IncrementTree) : T.plane.contour = T.contourHeights 0 := by
  induction T with
  | nil => rfl
  | node ε t s iht ihs =>
    rw [plane, contour_node_cons, PlaneTree.node_children, iht, ihs, contourHeights,
      ← contourHeights_succ t 0]

private theorem labelAt_nil_aux (T : IncrementTree) (x : ℤ) : T.labelAt x [] = x := by
  cases T <;> rfl

private theorem labelAt_add (T : IncrementTree) (x c : ℤ) (u : List ℕ) :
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

private theorem labelAt_node_raise (ε : SignType) (t s : IncrementTree) (x : ℤ)
    (u : List ℕ) : labelAt (.node ε t s) x (raiseIdx u) = labelAt s x u := by
  cases u with
  | nil => cases s <;> rfl
  | cons i v => rfl

/-- The contour labels are the labels read along the vertex contour. -/
theorem map_labelAt_vertexContour (T : IncrementTree) (x : ℤ) :
    T.plane.vertexContour.map (T.labelAt x) = T.contourLabels x := by
  induction T generalizing x with
  | nil => rfl
  | node ε t s iht ihs =>
    rw [plane, vertexContour_node_cons, PlaneTree.node_children]
    rw [show contourLabels (BinaryTree.node ε t s) x =
        x :: (contourLabels t (x + (ε : ℤ)) ++ contourLabels s x) from rfl]
    simp only [List.map_cons, labelAt_nil_aux, List.map_append]
    congr 1
    congr 1
    · rw [List.map_map]
      change List.map (fun a => labelAt (.node ε t s) x (0 :: a))
          (plane t).vertexContour = contourLabels t (x + (ε : ℤ))
      have h0 : (fun a => labelAt (.node ε t s) x (0 :: a)) =
          fun a => labelAt t (x + (ε : ℤ)) a := by
        funext a
        rfl
      rw [h0]
      exact iht (x + (ε : ℤ))
    · rw [List.map_map]
      change List.map (fun a => labelAt (.node ε t s) x (raiseIdx a))
          (plane s).vertexContour = contourLabels s x
      have hr : (fun a => labelAt (.node ε t s) x (raiseIdx a)) =
          fun a => labelAt s x a := by
        funext a
        exact labelAt_node_raise ε t s x a
      rw [hr]
      exact ihs x

private theorem isVertex_leaf_iff (u : List ℕ) :
    PlaneTree.leaf.IsVertex u ↔ u = [] := by
  cases u with
  | nil => simp [PlaneTree.isVertex_nil]
  | cons j v => simp [PlaneTree.IsVertex, PlaneTree.leaf]

private theorem isVertex_node_zero {a : PlaneTree} {cs : List PlaneTree} {u : List ℕ} :
    (PlaneTree.node (a :: cs)).IsVertex (0 :: u) ↔ a.IsVertex u := by
  simp [PlaneTree.IsVertex]

private theorem isVertex_node_succ {a : PlaneTree} {cs : List PlaneTree} {j : ℕ}
    {u : List ℕ} :
    (PlaneTree.node (a :: cs)).IsVertex ((j + 1) :: u) ↔
      (PlaneTree.node cs).IsVertex (j :: u) := by
  simp [PlaneTree.IsVertex]

private theorem signType_abs_le_one (ε : SignType) : |(ε : ℤ)| ≤ 1 := by
  cases ε <;> norm_num

/-- The label at the root address is the root label. -/
theorem labelAt_nil (T : IncrementTree) (x : ℤ) : T.labelAt x [] = x :=
  labelAt_nil_aux T x

/-- Labels at the two ends of an edge of the plane tree differ by at most one. -/
theorem abs_labelAt_sub_le (T : IncrementTree) (x : ℤ) (u : List ℕ) (i : ℕ)
    (h : T.plane.IsVertex (u ++ [i])) :
    |T.labelAt x (u ++ [i]) - T.labelAt x u| ≤ 1 := by
  induction T generalizing x u i with
  | nil =>
    have hu := (isVertex_leaf_iff (u ++ [i])).mp (by simpa [plane] using h)
    simp at hu
  | node ε t s iht ihs =>
    rw [plane] at h
    cases u with
    | nil =>
      simp only [List.nil_append] at h ⊢
      cases i with
      | zero =>
        have ht : (plane t).IsVertex [] := isVertex_node_zero.mp h
        rw [show labelAt (.node ε t s) x [0] = labelAt t (x + (ε : ℤ)) [] from rfl]
        rw [labelAt_nil, labelAt_nil_aux]
        have hx : x + (ε : ℤ) - x = (ε : ℤ) := by ring
        rw [hx]
        exact signType_abs_le_one ε
      | succ j =>
        have hsvertex : (plane s).IsVertex [j] := by
          have h0 : (PlaneTree.node (plane s).children).IsVertex (j :: []) :=
            isVertex_node_succ.mp h
          simpa only [List.nil_append, PlaneTree.node_children] using h0
        have hgoal := ihs x [] j (by simpa only [List.nil_append] using hsvertex)
        have hgoal' : |labelAt s x [j] - labelAt s x []| ≤ 1 := by
          simpa only [List.nil_append] using hgoal
        simpa only [labelAt, labelAt_nil, labelAt_nil_aux] using hgoal'
    | cons k v =>
      cases k with
      | zero =>
        have htvertex : (plane t).IsVertex (v ++ [i]) := by
          apply isVertex_node_zero.mp
          simpa only [List.cons_append] using h
        have hgoal := iht (x + (ε : ℤ)) v i htvertex
        simpa only [labelAt, List.cons_append] using hgoal
      | succ j =>
        have hsvertex : (plane s).IsVertex ((j :: v) ++ [i]) := by
          have h0 : (PlaneTree.node (plane s).children).IsVertex (j :: (v ++ [i])) :=
            isVertex_node_succ.mp h
          simpa only [PlaneTree.node_children, List.cons_append] using h0
        have hgoal := ihs x (j :: v) i hsvertex
        simpa only [labelAt, List.cons_append, List.append_assoc] using hgoal

private theorem exists_signType_cast_eq {z : ℤ} (h : |z| ≤ 1) :
    ∃ ε : SignType, (ε : ℤ) = z := by
  have h1 : -1 ≤ z := (abs_le.mp h).1
  have h2 : z ≤ 1 := (abs_le.mp h).2
  interval_cases z
  · exact ⟨SignType.neg, by simp⟩
  · exact ⟨SignType.zero, by simp⟩
  · exact ⟨SignType.pos, by simp⟩

private theorem signType_cast_injective : Function.Injective (fun ε : SignType => (ε : ℤ)) := by
  intro a b h
  cases a <;> cases b <;> simp_all

private theorem raiseIdx_isVertex {a : PlaneTree} {rest : List PlaneTree} {u : List ℕ}
    (hu : (PlaneTree.node rest).IsVertex u) :
    (PlaneTree.node (a :: rest)).IsVertex (raiseIdx u) := by
  cases u with
  | nil => simp [raiseIdx]
  | cons j v => exact (isVertex_node_succ (a := a)).mpr hu

private theorem isVertex_zero_singleton_node (a : PlaneTree) (rest : List PlaneTree) :
    (PlaneTree.node (a :: rest)).IsVertex [0] := by
  rw [PlaneTree.isVertex_singleton_iff]
  simp [PlaneTree.rootDegree_node]

/-- A plane tree with labels on its vertices, equal to `0` at the root and varying by at most `1`
along each edge, comes from a unique tree with increments. -/
theorem existsUnique_plane_labelAt (t : PlaneTree) (f : List ℕ → ℤ) (h0 : f [] = 0)
    (hstep : ∀ (u : List ℕ) (i : ℕ), t.IsVertex (u ++ [i]) → |f (u ++ [i]) - f u| ≤ 1) :
    ∃! T : IncrementTree, T.plane = t ∧ ∀ u, t.IsVertex u → T.labelAt 0 u = f u := by
  have main : ∀ n (t : PlaneTree), t.size = n → ∀ (f : List ℕ → ℤ),
      f [] = 0 →
      (∀ (u : List ℕ) (i : ℕ), t.IsVertex (u ++ [i]) → |f (u ++ [i]) - f u| ≤ 1) →
      ∃! T : IncrementTree, T.plane = t ∧ ∀ u, t.IsVertex u → T.labelAt 0 u = f u := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro t ht f h0 hstep
      cases t with
      | node ts =>
        cases ts with
        | nil =>
          refine ⟨.nil, ⟨?_, ?_⟩, ?_⟩
          · rfl
          · intro u hu
            have hu0 := (isVertex_leaf_iff u).mp (by simpa [PlaneTree.leaf] using hu)
            subst u
            rw [labelAt_nil, h0]
          · intro T' hT'
            rcases hT' with ⟨hplane, _⟩
            cases T' with
            | nil => rfl
            | node ε T₁ S => simp [plane] at hplane
        | cons a rest =>
          let s : PlaneTree := PlaneTree.node rest
          have ha_lt : a.size < n := by
            rw [← ht]
            simp only [PlaneTree.size_node, List.map_cons, List.sum_cons]
            omega
          have hs_lt : s.size < n := by
            rw [← ht]
            change (PlaneTree.node rest).size < (PlaneTree.node (a :: rest)).size
            simp only [PlaneTree.size_node, List.map_cons, List.sum_cons]
            have hpos := PlaneTree.size_pos a
            omega
          let c : ℤ := f [0]
          have hc_abs : |c| ≤ 1 := by
            have hv : (PlaneTree.node (a :: rest)).IsVertex ([] ++ [0]) := by
              simpa only [List.nil_append] using isVertex_zero_singleton_node a rest
            have hh := hstep [] 0 hv
            simpa only [List.nil_append, h0, sub_zero, c] using hh
          obtain ⟨ε, hε⟩ := exists_signType_cast_eq hc_abs
          let f₁ : List ℕ → ℤ := fun u => f (0 :: u) - (ε : ℤ)
          have hf₁0 : f₁ [] = 0 := by
            simp only [f₁, hε, c]
            ring
          have hf₁step : ∀ (u : List ℕ) (i : ℕ), a.IsVertex (u ++ [i]) →
              |f₁ (u ++ [i]) - f₁ u| ≤ 1 := by
            intro u i hu
            have htvert : (PlaneTree.node (a :: rest)).IsVertex ((0 :: u) ++ [i]) := by
              rw [List.cons_append]
              exact isVertex_node_zero.mpr hu
            have hh := hstep (0 :: u) i htvert
            have hsub : f₁ (u ++ [i]) - f₁ u =
                f ((0 :: u) ++ [i]) - f (0 :: u) := by
              simp only [f₁, List.cons_append]
              ring
            rw [hsub]
            exact hh
          let f₂ : List ℕ → ℤ := fun u => f (raiseIdx u)
          have hf₂0 : f₂ [] = 0 := by
            simp only [f₂, raiseIdx, h0]
          have hf₂step : ∀ (u : List ℕ) (i : ℕ), s.IsVertex (u ++ [i]) →
              |f₂ (u ++ [i]) - f₂ u| ≤ 1 := by
            intro u i hu
            cases u with
            | nil =>
              have hs' : s.IsVertex [i] := by simpa only [List.nil_append] using hu
              have htvert : (PlaneTree.node (a :: rest)).IsVertex ([] ++ [i + 1]) := by
                rw [List.nil_append]
                have h0' : (PlaneTree.node (a :: rest)).IsVertex ((i + 1) :: []) := by
                  apply isVertex_node_succ.mpr
                  simpa [s] using hs'
                simpa using h0'
              have hh := hstep [] (i + 1) htvert
              simpa only [f₂, raiseIdx, List.nil_append, h0] using hh
            | cons j v =>
              have htvert : (PlaneTree.node (a :: rest)).IsVertex
                  (raiseIdx (j :: v) ++ [i]) := by
                have h0' : (PlaneTree.node (a :: rest)).IsVertex
                    ((j + 1) :: (v ++ [i])) := by
                  apply isVertex_node_succ.mpr
                  simpa [s, List.cons_append] using hu
                simpa only [raiseIdx, List.cons_append] using h0'
              have hh := hstep (raiseIdx (j :: v)) i htvert
              have hdiff : f₂ ((j :: v) ++ [i]) - f₂ (j :: v) =
                  f (raiseIdx (j :: v) ++ [i]) - f (raiseIdx (j :: v)) := by
                simp only [f₂, raiseIdx, List.cons_append]
              rw [hdiff]
              exact hh
          obtain ⟨T₁, ⟨hT₁plane, hT₁label⟩, hT₁unique⟩ :=
            ih a.size ha_lt a rfl f₁ hf₁0 hf₁step
          obtain ⟨S, ⟨hSplane, hSlabel⟩, hSunique⟩ :=
            ih s.size hs_lt s rfl f₂ hf₂0 hf₂step
          refine ⟨.node ε T₁ S, ⟨?_, ?_⟩, ?_⟩
          · show plane (BinaryTree.node ε T₁ S) = PlaneTree.node (a :: rest)
            simp only [plane, hT₁plane, hSplane]
            change PlaneTree.node (a :: (PlaneTree.node rest).children) =
              PlaneTree.node (a :: rest)
            rw [PlaneTree.children_node]
          · intro u hu
            cases u with
            | nil =>
              rw [labelAt_nil]
              exact h0.symm
            | cons k v =>
              cases k with
              | zero =>
                have hv : a.IsVertex v := isVertex_node_zero.mp hu
                have hlab := hT₁label v hv
                change labelAt T₁ (0 + (ε : ℤ)) v = f (0 :: v)
                rw [labelAt_add T₁ 0 (ε : ℤ) v, hlab]
                simp only [f₁]
                ring
              | succ j =>
                have hv : s.IsVertex (j :: v) := isVertex_node_succ.mp hu
                have hlab := hSlabel (j :: v) hv
                change S.labelAt 0 (j :: v) = f ((j + 1) :: v)
                rw [hlab]
                rfl
          · intro T' hT'
            rcases hT' with ⟨hT'plane, hT'label⟩
            cases T' with
            | nil => simp [plane, PlaneTree.leaf] at hT'plane
            | node ε' T₁' S' =>
              have hch := congrArg PlaneTree.children hT'plane
              simp only [plane, PlaneTree.children_node] at hch
              obtain ⟨hT₁plane', hSchildren⟩ := List.cons.inj hch
              have hSplane' : plane S' = s := by
                change plane S' = PlaneTree.node rest
                rw [← PlaneTree.node_children (plane S'), hSchildren]
              have hε'cast : (ε' : ℤ) = (ε : ℤ) := by
                have hv : (PlaneTree.node (a :: rest)).IsVertex [0] :=
                  isVertex_zero_singleton_node a rest
                have hlab := hT'label [0] hv
                have hleft : labelAt (BinaryTree.node ε' T₁' S') 0 [0] = (ε' : ℤ) := by
                  change labelAt T₁' (0 + (ε' : ℤ)) [] = (ε' : ℤ)
                  rw [zero_add, labelAt_nil]
                rw [hleft] at hlab
                calc
                  (ε' : ℤ) = f [0] := hlab
                  _ = c := rfl
                  _ = (ε : ℤ) := hε.symm
              have hεeq : ε' = ε := signType_cast_injective hε'cast
              have hT₁eq : T₁' = T₁ := by
                apply hT₁unique
                refine ⟨hT₁plane', ?_⟩
                intro v hv
                have hv_t : (PlaneTree.node (a :: rest)).IsVertex (0 :: v) :=
                  isVertex_node_zero.mpr hv
                have hlab := hT'label (0 :: v) hv_t
                have hleft : labelAt (BinaryTree.node ε' T₁' S') 0 (0 :: v) =
                    labelAt T₁' 0 v + (ε' : ℤ) := by
                  change labelAt T₁' (0 + (ε' : ℤ)) v = _
                  rw [labelAt_add T₁' 0 (ε' : ℤ) v]
                rw [hleft] at hlab
                rw [hεeq] at hlab
                simp only [f₁]
                omega
              have hSeq : S' = S := by
                apply hSunique
                refine ⟨hSplane', ?_⟩
                intro u hu
                have hraisev : (PlaneTree.node (a :: rest)).IsVertex (raiseIdx u) :=
                  raiseIdx_isVertex hu
                have hlab := hT'label (raiseIdx u) hraisev
                have hleft : labelAt (BinaryTree.node ε' T₁' S') 0 (raiseIdx u) =
                    labelAt S' 0 u := labelAt_node_raise ε' T₁' S' 0 u
                rw [hleft] at hlab
                simpa only [f₂] using hlab
              rw [hεeq, hT₁eq, hSeq]
  exact main t.size t rfl f h0 hstep

private theorem natCard_signType : Nat.card SignType = 3 := by
  rw [Nat.card_congr SignType.fin3Equiv.toEquiv]
  simp

private theorem card_plane_eq_size (t : PlaneTree) :
    Nat.card {T : IncrementTree // T.plane = t} = 3 ^ (t.size - 1) := by
  have main : ∀ n (t : PlaneTree), t.size = n →
      Nat.card {T : IncrementTree // T.plane = t} = 3 ^ (t.size - 1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro t ht
      cases t with
      | node ts =>
        cases ts with
        | nil =>
          let e : {T : IncrementTree // T.plane = PlaneTree.node []} ≃ Unit :=
          {
            toFun := fun _ => ()
            invFun := fun _ => ⟨.nil, rfl⟩
            left_inv := by
              intro T
              rcases T with ⟨T, hT⟩
              cases T with
              | nil => rfl
              | node ε T₁ S => simp [plane] at hT
            right_inv := by
              intro u
              cases u
              rfl
          }
          rw [Nat.card_congr e]
          simp [PlaneTree.size_node]
        | cons a rest =>
          let s : PlaneTree := PlaneTree.node rest
          have ha_lt : a.size < n := by
            rw [← ht]
            simp only [PlaneTree.size_node, List.map_cons, List.sum_cons]
            omega
          have hs_lt : s.size < n := by
            rw [← ht]
            change (PlaneTree.node rest).size < (PlaneTree.node (a :: rest)).size
            simp only [PlaneTree.size_node, List.map_cons, List.sum_cons]
            have hpos := PlaneTree.size_pos a
            omega
          let e : {T : IncrementTree // T.plane = PlaneTree.node (a :: rest)} ≃
              SignType × ({T₁ : IncrementTree // T₁.plane = a} ×
                {S : IncrementTree // S.plane = s}) :=
          {
            toFun := fun T => by
              rcases T with ⟨T, hT⟩
              cases T with
              | nil => simp [plane, PlaneTree.leaf] at hT
              | node ε T₁ S =>
                have hch := congrArg PlaneTree.children hT
                simp only [plane, PlaneTree.children_node] at hch
                obtain ⟨hT₁, hSc⟩ := List.cons.inj hch
                have hS : plane S = s := by
                  change plane S = PlaneTree.node rest
                  rw [← PlaneTree.node_children (plane S), hSc]
                exact (ε, (⟨T₁, hT₁⟩, ⟨S, hS⟩))
            invFun := fun x =>
              ⟨.node x.1 x.2.1.1 x.2.2.1, by
                have hT₁ : plane x.2.1.1 = a := x.2.1.2
                have hS : plane x.2.2.1 = s := x.2.2.2
                simp only [plane, hT₁, hS]
                change PlaneTree.node (a :: (PlaneTree.node rest).children) =
                  PlaneTree.node (a :: rest)
                rw [PlaneTree.children_node]⟩
            left_inv := by
              intro T
              rcases T with ⟨T, hT⟩
              cases T with
              | nil => simp [plane, PlaneTree.leaf] at hT
              | node ε T₁ S =>
                apply Subtype.ext
                rfl
            right_inv := by
              intro x
              rcases x with ⟨ε, ⟨T₁, S⟩⟩
              rfl
          }
          rw [Nat.card_congr e, Nat.card_prod, Nat.card_prod, natCard_signType,
            ih a.size ha_lt a rfl, ih s.size hs_lt s rfl]
          have ha_pos : 0 < a.size := PlaneTree.size_pos a
          have hs_pos : 0 < s.size := PlaneTree.size_pos s
          have ht_size : (PlaneTree.node (a :: rest)).size =
              1 + (a.size + (rest.map PlaneTree.size).sum) := by
            simp [PlaneTree.size_node]
          have hs_size : s.size = 1 + (rest.map PlaneTree.size).sum := by
            simp [s, PlaneTree.size_node]
          have hexp : (PlaneTree.node (a :: rest)).size - 1 =
              (a.size - 1) + (s.size - 1) + 1 := by
            rw [ht_size, hs_size]
            omega
          rw [hexp, pow_add, pow_add, pow_one]
          ring
  exact main t.size t rfl

/-- Each plane tree with `n` edges carries `3 ^ n` families of increments. -/
theorem card_plane_eq (n : ℕ) (t : PlaneTree) (ht : t.size = n + 1) :
    Nat.card {T : IncrementTree // T.plane = t} = 3 ^ n := by
  rw [card_plane_eq_size t, ht, Nat.add_sub_cancel]

private theorem uniformLaw_measure_set {α : Type*} [Finite α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (s : Set α) :
    (uniformLaw α : Measure α) s =
      (Nat.card s : ℝ≥0∞) / (Nat.card α : ℝ≥0∞) := by
  classical
  let U : Finset α := @Finset.univ α (Fintype.ofFinite α)
  change (@Measure.uniformOfFinset α _ U) s = _
  rw [Measure.uniformOfFinset_apply]
  have hnum : (U.filter (fun x => x ∈ s)).card = Nat.card s := by
    rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card]
    congr 1
    ext x
    simp [U]
  have hden : U.card = Nat.card α := by
    rw [show U = @Finset.univ α (Fintype.ofFinite α) from rfl,
      @Finset.card_univ α (Fintype.ofFinite α)]
    exact @Fintype.card_eq_nat_card α (Fintype.ofFinite α)
  change (↑(U.filter (fun x => x ∈ s)).card : ℝ≥0∞) / (↑U.card : ℝ≥0∞) = _
  rw [hnum, hden]

private theorem uniformLaw_singleton {α : Type*} [Finite α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (a : α) :
    (uniformLaw α : Measure α) {a} = (Nat.card α : ℝ≥0∞)⁻¹ := by
  classical
  let U : Finset α := @Finset.univ α (Fintype.ofFinite α)
  change (@Measure.uniformOfFinset α _ U) {a} = _
  rw [Measure.uniformOfFinset_apply_singleton_of_mem
    (@Finset.mem_univ α (Fintype.ofFinite α) a)]
  have hden : U.card = Nat.card α := by
    rw [show U = @Finset.univ α (Fintype.ofFinite α) from rfl,
      @Finset.card_univ α (Fintype.ofFinite α)]
    exact @Fintype.card_eq_nat_card α (Fintype.ofFinite α)
  rw [hden]

private theorem card_fiber_plane (n : ℕ) (b : PlaneTreeWithEdges n) :
    Nat.card {T : IncrementTreeWithEdges n //
      (⟨T.1.plane, by rw [size_plane, T.2]⟩ : PlaneTreeWithEdges n) = b} = 3 ^ n := by
  classical
  let g : IncrementTreeWithEdges n → PlaneTreeWithEdges n :=
    fun T => ⟨T.1.plane, by rw [size_plane, T.2]⟩
  change Nat.card {T : IncrementTreeWithEdges n // g T = b} = 3 ^ n
  let e : {T : IncrementTreeWithEdges n // g T = b} ≃
      {T : IncrementTree // T.plane = b.1} :=
  {
    toFun := fun x =>
      ⟨x.1.1, by
        have h := congrArg Subtype.val x.2
        simpa [g] using h⟩
    invFun := fun T =>
      ⟨⟨T.1, by
          have hs := size_plane T.1
          rw [T.2, b.2] at hs
          omega⟩, by
        apply Subtype.ext
        change T.1.plane = b.1
        exact T.2⟩
    left_inv := by
      intro x
      rcases x with ⟨⟨T, hT⟩, hx⟩
      apply Subtype.ext
      rfl
    right_inv := by
      intro x
      rcases x with ⟨T, hT⟩
      apply Subtype.ext
      rfl
  }
  rw [Nat.card_congr e]
  exact card_plane_eq n b.1 b.2

private theorem ennreal_pow_div_card_mul_pow (c n : ℕ) :
    ((3 ^ n : ℕ) : ℝ≥0∞) / ((c * 3 ^ n : ℕ) : ℝ≥0∞) =
      (c : ℝ≥0∞)⁻¹ := by
  have hk0 : ((3 ^ n : ℕ) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (pow_pos (by norm_num) n).ne'
  have hktop : ((3 ^ n : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  calc
    ((3 ^ n : ℕ) : ℝ≥0∞) / ((c * 3 ^ n : ℕ) : ℝ≥0∞)
        = (1 * ((3 ^ n : ℕ) : ℝ≥0∞)) /
            ((c : ℝ≥0∞) * ((3 ^ n : ℕ) : ℝ≥0∞)) := by
          rw [Nat.cast_mul]
          simp
    _ = 1 / (c : ℝ≥0∞) := ENNReal.mul_div_mul_right _ _ hk0 hktop
    _ = (c : ℝ≥0∞)⁻¹ := by simp

/-- The plane tree of a uniform tree with increments is uniform. -/
theorem uniformLaw_map_plane (n : ℕ) :
    (uniformLaw (IncrementTreeWithEdges n)).map
        (fun T => (⟨T.1.plane, by rw [size_plane, T.2]⟩ : PlaneTreeWithEdges n)) =
      uniformLaw (PlaneTreeWithEdges n) := by
  classical
  let α := IncrementTreeWithEdges n
  let β := PlaneTreeWithEdges n
  let g : α → β := fun T => ⟨T.1.plane, by rw [size_plane, T.2]⟩
  have hfib : ∀ b : β, Nat.card {T : α // g T = b} = 3 ^ n := by
    intro b
    exact card_fiber_plane n b
  have hpre : ∀ b : β, Nat.card (g ⁻¹' {b} : Set α) =
      Nat.card {T : α // g T = b} := by
    intro b
    apply Nat.card_congr
    exact
    {
      toFun := fun x => ⟨x.1, by
        have hx := x.2
        simpa only [Set.mem_preimage, Set.mem_singleton_iff] using hx⟩
      invFun := fun x => ⟨x.1, by
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        exact x.2⟩
      left_inv := by intro x; rfl
      right_inv := by intro x; rfl
    }
  have hcard_alpha : Nat.card α = Nat.card β * 3 ^ n := by
    let _ : Fintype β := Fintype.ofFinite β
    calc
      Nat.card α = Nat.card (Σ b : β, {T : α // g T = b}) := by
        exact (Nat.card_congr (Equiv.sigmaFiberEquiv g)).symm
      _ = ∑ b : β, Nat.card {T : α // g T = b} := by rw [Nat.card_sigma]
      _ = ∑ _b : β, 3 ^ n := by
        apply Finset.sum_congr rfl
        intro b _
        exact hfib b
      _ = Nat.card β * 3 ^ n := by
        simp [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card]
  apply Subtype.ext
  change (uniformLaw α : Measure α).map g = (uniformLaw β : Measure β)
  apply Measure.ext_of_singleton
  intro b
  rw [Measure.map_apply (Measurable.of_discrete) (MeasurableSet.of_discrete)]
  rw [uniformLaw_measure_set (g ⁻¹' {b}), uniformLaw_singleton b, hpre b, hfib b,
    hcard_alpha]
  exact ennreal_pow_div_card_mul_pow (Nat.card β) n

end BrownianMap.IncrementTree

/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Quadrangulations.TreeContour
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Steps of the contour and vertices

For a tree with increments, assigns to each step of its contour an endpoint so that every vertex
other than the root is assigned to exactly two steps, and the root to none.
-/

@[expose] public section

open BGW BGW.PlaneTree
open scoped ENNReal

namespace BrownianMap

open IncrementTree

private theorem cornerVertex_plane_zero (T : IncrementTree) :
    cornerVertex T.plane 0 = ⟨[], isVertex_nil T.plane⟩ := by
  have h0 : T.plane.vertexContour[0]? = some [] := by
    rw [← List.head?_eq_getElem?]
    exact head?_vertexContour T.plane
  apply Subtype.ext
  change T.plane.vertexContour.getD 0 [] = []
  rw [List.getD_eq_getElem?_getD, h0]
  rfl

private theorem cornerVertex_plane_last (T : IncrementTree) :
    cornerVertex T.plane (2 * T.numNodes) = ⟨[], isVertex_nil T.plane⟩ := by
  apply Subtype.ext
  change T.plane.vertexContour.getD (2 * T.numNodes) [] = []
  have hlen : T.plane.vertexContour.length = 2 * T.numNodes + 1 := by
    rw [length_vertexContour, size_plane]
    omega
  rw [List.getD_eq_getElem?_getD]
  have hlt : 2 * T.numNodes < T.plane.vertexContour.length := by omega
  rw [List.getElem?_eq_getElem hlt]
  have hlast : T.plane.vertexContour[2 * T.numNodes] = [] := by
    have h := getLast?_vertexContour T.plane
    rw [List.getLast?_eq_getElem?] at h
    have hidx : T.plane.vertexContour.length - 1 = 2 * T.numNodes := by omega
    rw [hidx] at h
    exact Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans h)
  rw [hlast]
  rfl

private lemma isVertex_node_zero {ε : SignType} {t s : IncrementTree} (v : List ℕ) :
    (plane (.node ε t s)).IsVertex (0 :: v) ↔ t.plane.IsVertex v := by
  simp only [PlaneTree.IsVertex, plane, PlaneTree.fringe?_cons, List.getElem?_cons_zero,
    PlaneTree.children_node]
  rfl

private lemma isVertex_node_succ {ε : SignType} {t s : IncrementTree} (i : ℕ) (v : List ℕ) :
    (plane (.node ε t s)).IsVertex ((i + 1) :: v) ↔ s.plane.IsVertex (i :: v) := by
  simp only [PlaneTree.IsVertex, plane, PlaneTree.fringe?_cons, List.getElem?_cons_succ,
    PlaneTree.children_node]

private def invStepVertex (ε : SignType) (t s : IncrementTree)
    (u : (plane (.node ε t s)).Vertex) : t.plane.Vertex ⊕ s.plane.Vertex :=
  match u with
  | ⟨[], _⟩ => Sum.inr ⟨[], isVertex_nil s.plane⟩
  | ⟨0 :: v, h⟩ => Sum.inl ⟨v, (isVertex_node_zero v).1 h⟩
  | ⟨(i + 1) :: v, h⟩ => Sum.inr ⟨i :: v, (isVertex_node_succ i v).1 h⟩

private noncomputable def stepVertexEquiv (ε : SignType) (t s : IncrementTree) :
    t.plane.Vertex ⊕ s.plane.Vertex ≃ (plane (.node ε t s)).Vertex where
  toFun := Sum.elim (leftVertex ε t s) (rightVertex ε t s)
  invFun := invStepVertex ε t s
  left_inv := by
    intro x
    cases x with
    | inl u =>
      apply congrArg Sum.inl
      apply Subtype.ext
      rfl
    | inr u =>
      rcases u with ⟨l, h⟩
      cases l with
      | nil =>
        apply congrArg Sum.inr
        apply Subtype.ext
        rfl
      | cons i v =>
        apply congrArg Sum.inr
        apply Subtype.ext
        rfl
  right_inv := by
    intro y
    rcases y with ⟨l, h⟩
    cases l with
    | nil =>
      apply Subtype.ext
      rfl
    | cons a v =>
      cases a with
      | zero =>
        apply Subtype.ext
        rfl
      | succ i =>
        apply Subtype.ext
        rfl

private lemma tsum_vertex_node (ε : SignType) (t s : IncrementTree)
    (g : (plane (.node ε t s)).Vertex → ℝ≥0∞) :
    ∑' v : (plane (.node ε t s)).Vertex, g v
      = (∑' u : t.plane.Vertex, g (leftVertex ε t s u))
        + (∑' u : s.plane.Vertex, g (rightVertex ε t s u)) := by
  let e := stepVertexEquiv ε t s
  calc
    ∑' v : (plane (.node ε t s)).Vertex, g v
        = ∑' x : t.plane.Vertex ⊕ s.plane.Vertex, g (e x) := (e.tsum_eq g).symm
    _ = (∑' u : t.plane.Vertex, g (e (Sum.inl u)))
          + (∑' u : s.plane.Vertex, g (e (Sum.inr u))) :=
          Summable.tsum_sum (f := fun x => g (e x)) ENNReal.summable ENNReal.summable
    _ = (∑' u : t.plane.Vertex, g (leftVertex ε t s u))
          + (∑' u : s.plane.Vertex, g (rightVertex ε t s u)) := rfl

private lemma cornerVertex_node_zero (ε : SignType) (t s : IncrementTree) :
    cornerVertex (plane (.node ε t s)) 0 = rightVertex ε t s (cornerVertex s.plane 0) := by
  apply Subtype.ext
  rw [cornerVertex_plane_zero (.node ε t s), cornerVertex_plane_zero s]
  rfl

private lemma vertex_eq_root_nil (v : (plane (BinaryTree.nil : IncrementTree)).Vertex) :
    v = cornerVertex (plane (BinaryTree.nil : IncrementTree)) 0 := by
  apply Subtype.ext
  have hmem : v.1 ∈ PlaneTree.leaf.vertexContour :=
    (mem_vertexContour_iff _ _).mpr v.2
  rw [PlaneTree.vertexContour_leaf, List.mem_singleton] at hmem
  rw [cornerVertex_plane_zero (BinaryTree.nil : IncrementTree)]
  exact hmem

private def stepVertex (ε : SignType) (t s : IncrementTree)
    (wt : ℕ → t.plane.Vertex) (ws : ℕ → s.plane.Vertex) :
    ℕ → (plane (.node ε t s)).Vertex :=
  fun k =>
    if k = 0 then leftVertex ε t s (cornerVertex t.plane 0)
    else if k ≤ 2 * t.numNodes then leftVertex ε t s (wt (k - 1))
    else if k = 2 * t.numNodes + 1 then leftVertex ε t s (cornerVertex t.plane 0)
    else rightVertex ε t s (ws (k - (2 * t.numNodes + 2)))

private lemma stepVertex_zero (ε : SignType) (t s : IncrementTree)
    (wt : ℕ → t.plane.Vertex) (ws : ℕ → s.plane.Vertex) :
    stepVertex ε t s wt ws 0 = leftVertex ε t s (cornerVertex t.plane 0) := by
  simp [stepVertex]

private lemma stepVertex_succ (ε : SignType) (t s : IncrementTree)
    (wt : ℕ → t.plane.Vertex) (ws : ℕ → s.plane.Vertex) {k : ℕ}
    (hk : k < 2 * t.numNodes) :
    stepVertex ε t s wt ws (k + 1) = leftVertex ε t s (wt k) := by
  simp only [stepVertex]
  rw [ite_eq_right (by omega : k + 1 ≠ 0), ite_eq_left (by omega : k + 1 ≤ 2 * t.numNodes)]
  rw [show k + 1 - 1 = k by omega]

private lemma stepVertex_last (ε : SignType) (t s : IncrementTree)
    (wt : ℕ → t.plane.Vertex) (ws : ℕ → s.plane.Vertex) :
    stepVertex ε t s wt ws (2 * t.numNodes + 1) =
      leftVertex ε t s (cornerVertex t.plane 0) := by
  simp only [stepVertex]
  rw [ite_eq_right (by omega : 2 * t.numNodes + 1 ≠ 0),
    ite_eq_right (by omega : ¬ (2 * t.numNodes + 1 ≤ 2 * t.numNodes))]
  simp

private lemma stepVertex_right (ε : SignType) (t s : IncrementTree)
    (wt : ℕ → t.plane.Vertex) (ws : ℕ → s.plane.Vertex) (k : ℕ) :
    stepVertex ε t s wt ws (2 * t.numNodes + 2 + k) =
      rightVertex ε t s (ws k) := by
  simp only [stepVertex]
  rw [ite_eq_right (by omega : 2 * t.numNodes + 2 + k ≠ 0),
    ite_eq_right (by omega : ¬ (2 * t.numNodes + 2 + k ≤ 2 * t.numNodes)),
    ite_eq_right (by omega : 2 * t.numNodes + 2 + k ≠ 2 * t.numNodes + 1)]
  rw [show 2 * t.numNodes + 2 + k - (2 * t.numNodes + 2) = k by omega]

private lemma stepVertex_end (ε : SignType) (t s : IncrementTree)
    (wt : ℕ → t.plane.Vertex) (ws : ℕ → s.plane.Vertex)
    (hwt : ∀ k < 2 * t.numNodes,
      wt k = cornerVertex t.plane k ∨ wt k = cornerVertex t.plane (k + 1))
    (hws : ∀ k < 2 * s.numNodes,
      ws k = cornerVertex s.plane k ∨ ws k = cornerVertex s.plane (k + 1)) :
    ∀ k < 2 * (t.numNodes + s.numNodes + 1),
      stepVertex ε t s wt ws k = cornerVertex (plane (.node ε t s)) k ∨
        stepVertex ε t s wt ws k = cornerVertex (plane (.node ε t s)) (k + 1) := by
  have hL := isContourBlock_leftVertex (ε := ε) (t := t) (s := s)
  have hR := isContourBlock_rightVertex (ε := ε) (t := t) (s := s)
  intro k hk
  by_cases hk0 : k = 0
  · subst k
    right
    rw [stepVertex_zero]
    simpa using (hL.apply_add 0 (by omega)).symm
  · by_cases hkle : k ≤ 2 * t.numNodes
    · let j := k - 1
      have hjk : k = j + 1 := by omega
      have hstep : stepVertex ε t s wt ws k = leftVertex ε t s (wt j) := by
        rw [hjk]
        exact stepVertex_succ _ _ _ _ _ (by omega)
      rw [hstep]
      rcases hwt j (by omega) with hj | hj
      · left
        rw [hj]
        have h := (hL.apply_add j (by omega)).symm
        rw [show 1 + j = k by omega] at h
        exact h
      · right
        rw [hj]
        have h := (hL.apply_add (j + 1) (by omega)).symm
        rw [show 1 + (j + 1) = k + 1 by omega] at h
        exact h
    · by_cases hkm : k = 2 * t.numNodes + 1
      · subst k
        left
        rw [stepVertex_last]
        have hlast0 : cornerVertex t.plane (2 * t.numNodes) =
            cornerVertex t.plane 0 := by
          rw [cornerVertex_plane_last, cornerVertex_plane_zero]
        rw [← hlast0]
        have h := (hL.apply_add (2 * t.numNodes) (by omega)).symm
        rw [show 1 + 2 * t.numNodes = 2 * t.numNodes + 1 by omega] at h
        exact h
      · let j := k - (2 * t.numNodes + 2)
        have hjk : k = 2 * t.numNodes + 2 + j := by omega
        have hjl : j < 2 * s.numNodes := by omega
        have hstep : stepVertex ε t s wt ws k = rightVertex ε t s (ws j) := by
          rw [hjk]
          exact stepVertex_right _ _ _ _ _ j
        rw [hstep]
        rcases hws j hjl with hj | hj
        · left
          rw [hj]
          have h := (hR.apply_add j (by omega)).symm
          rw [show 2 * t.numNodes + 2 + j = k by omega] at h
          exact h
        · right
          rw [hj]
          have h := (hR.apply_add (j + 1) (by omega)).symm
          rw [show 2 * t.numNodes + 2 + (j + 1) = k + 1 by omega] at h
          exact h

private lemma sum_range_stepVertex (ε : SignType) (t s : IncrementTree)
    (wt : ℕ → t.plane.Vertex) (ws : ℕ → s.plane.Vertex)
    (g : (plane (.node ε t s)).Vertex → ℝ≥0∞) :
    ∑ k ∈ Finset.range (2 * (t.numNodes + s.numNodes + 1)),
        g (stepVertex ε t s wt ws k)
      = g (leftVertex ε t s (cornerVertex t.plane 0))
        + ∑ k ∈ Finset.range (2 * t.numNodes),
            g (leftVertex ε t s (wt k))
        + g (leftVertex ε t s (cornerVertex t.plane 0))
        + ∑ k ∈ Finset.range (2 * s.numNodes),
            g (rightVertex ε t s (ws k)) := by
  have hN : 2 * (t.numNodes + s.numNodes + 1) =
      (2 * t.numNodes + 2) + 2 * s.numNodes := by omega
  have hsum_t :
      ∑ k ∈ Finset.range (2 * t.numNodes),
          g (stepVertex ε t s wt ws (k + 1))
        = ∑ k ∈ Finset.range (2 * t.numNodes),
            g (leftVertex ε t s (wt k)) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    rw [stepVertex_succ _ _ _ _ _ hk]
  have hsum_s :
      ∑ k ∈ Finset.range (2 * s.numNodes),
          g (stepVertex ε t s wt ws (2 * t.numNodes + 2 + k))
        = ∑ k ∈ Finset.range (2 * s.numNodes),
            g (rightVertex ε t s (ws k)) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    rw [stepVertex_right _ _ _ _ _ k]
  calc
    ∑ k ∈ Finset.range (2 * (t.numNodes + s.numNodes + 1)),
        g (stepVertex ε t s wt ws k)
        = ∑ k ∈ Finset.range ((2 * t.numNodes + 2) + 2 * s.numNodes),
            g (stepVertex ε t s wt ws k) := by rw [hN]
    _ = (∑ k ∈ Finset.range (2 * t.numNodes + 2),
            g (stepVertex ε t s wt ws k))
          + ∑ k ∈ Finset.range (2 * s.numNodes),
              g (stepVertex ε t s wt ws (2 * t.numNodes + 2 + k)) :=
          Finset.sum_range_add (fun k => g (stepVertex ε t s wt ws k))
            (2 * t.numNodes + 2) (2 * s.numNodes)
    _ = ((∑ k ∈ Finset.range (2 * t.numNodes + 1),
            g (stepVertex ε t s wt ws (k + 1)))
          + g (stepVertex ε t s wt ws 0))
          + ∑ k ∈ Finset.range (2 * s.numNodes),
              g (stepVertex ε t s wt ws (2 * t.numNodes + 2 + k)) := by
          rw [show 2 * t.numNodes + 2 = (2 * t.numNodes + 1) + 1 by omega,
            Finset.sum_range_succ' (fun k => g (stepVertex ε t s wt ws k))
              (2 * t.numNodes + 1)]
    _ = (((∑ k ∈ Finset.range (2 * t.numNodes),
            g (stepVertex ε t s wt ws (k + 1)))
          + g (stepVertex ε t s wt ws (2 * t.numNodes + 1)))
          + g (stepVertex ε t s wt ws 0))
          + ∑ k ∈ Finset.range (2 * s.numNodes),
              g (stepVertex ε t s wt ws (2 * t.numNodes + 2 + k)) := by
          rw [Finset.sum_range_succ (fun k => g (stepVertex ε t s wt ws (k + 1)))
            (2 * t.numNodes)]
    _ = g (leftVertex ε t s (cornerVertex t.plane 0))
          + ∑ k ∈ Finset.range (2 * t.numNodes),
              g (leftVertex ε t s (wt k))
          + g (leftVertex ε t s (cornerVertex t.plane 0))
          + ∑ k ∈ Finset.range (2 * s.numNodes),
              g (rightVertex ε t s (ws k)) := by
          rw [hsum_t, hsum_s, stepVertex_zero, stepVertex_last]
          ac_rfl

/-- **Steps of the contour and vertices.** To each step of the contour of a tree one can assign
one of its two ends in such a way that each vertex other than the root is assigned to exactly two
steps, and the root to none: this is the end that is farther from the root. The property is stated
for the sums of a function over the steps and over the vertices. -/
theorem IncrementTree.exists_stepVertex (T : IncrementTree) :
    ∃ w : ℕ → T.plane.Vertex,
      (∀ k < 2 * T.numNodes,
        w k = cornerVertex T.plane k ∨ w k = cornerVertex T.plane (k + 1)) ∧
      ∀ g : T.plane.Vertex → ℝ≥0∞,
        ∑ k ∈ Finset.range (2 * T.numNodes), g (w k) +
            2 * g (cornerVertex T.plane 0) =
          2 * ∑' v, g v := by
  induction T with
  | nil =>
    refine ⟨fun _ => cornerVertex (plane (BinaryTree.nil : IncrementTree)) 0, ?_, ?_⟩
    · intro k hk
      have h0 : (BinaryTree.nil : IncrementTree).numNodes = 0 := rfl
      omega
    · intro g
      have htsum : ∑' v : (plane (BinaryTree.nil : IncrementTree)).Vertex, g v =
          g (cornerVertex (plane (BinaryTree.nil : IncrementTree)) 0) := by
        calc
          ∑' v : (plane (BinaryTree.nil : IncrementTree)).Vertex, g v
              = ∑' _v : (plane (BinaryTree.nil : IncrementTree)).Vertex,
                  g (cornerVertex (plane (BinaryTree.nil : IncrementTree)) 0) :=
                tsum_congr fun v => by rw [vertex_eq_root_nil v]
          _ = g (cornerVertex (plane (BinaryTree.nil : IncrementTree)) 0) :=
                tsum_eq_single (cornerVertex (plane (BinaryTree.nil : IncrementTree)) 0)
                  (fun v hv => (hv (vertex_eq_root_nil v)).elim)
      have hzero : 2 * (BinaryTree.nil : IncrementTree).numNodes = 0 := rfl
      rw [hzero]
      simp only [Finset.range_zero, Finset.sum_empty, zero_add]
      rw [htsum]
  | node ε t₀ s₀ iht ihs =>
    let t : IncrementTree := t₀
    let s : IncrementTree := s₀
    obtain ⟨wt, hwt_end, hwt_sum⟩ := iht
    obtain ⟨ws, hws_end, hws_sum⟩ := ihs
    refine ⟨stepVertex ε t s wt ws, ?_, ?_⟩
    · intro k hk
      exact stepVertex_end ε t s wt ws hwt_end hws_end k hk
    · intro g
      have hsplit := sum_range_stepVertex ε t s wt ws g
      have hroot : cornerVertex (plane (.node ε t s)) 0 =
          rightVertex ε t s (cornerVertex s.plane 0) := cornerVertex_node_zero ε t s
      have hsum_t := hwt_sum (fun u : t.plane.Vertex => g (leftVertex ε t s u))
      have hsum_s := hws_sum (fun u : s.plane.Vertex => g (rightVertex ε t s u))
      have htsum := tsum_vertex_node ε t s g
      change ∑ k ∈ Finset.range (2 * (t.numNodes + s.numNodes + 1)),
          g (stepVertex ε t s wt ws k) +
          2 * g (cornerVertex (plane (.node ε t s)) 0) =
        2 * ∑' v : (plane (.node ε t s)).Vertex, g v
      rw [hsplit, hroot]
      calc
        (g (leftVertex ε t s (cornerVertex t.plane 0))
            + ∑ k ∈ Finset.range (2 * t.numNodes), g (leftVertex ε t s (wt k))
            + g (leftVertex ε t s (cornerVertex t.plane 0))
            + ∑ k ∈ Finset.range (2 * s.numNodes), g (rightVertex ε t s (ws k)))
          + 2 * g (rightVertex ε t s (cornerVertex s.plane 0))
            = (∑ k ∈ Finset.range (2 * t.numNodes), g (leftVertex ε t s (wt k))
                + 2 * g (leftVertex ε t s (cornerVertex t.plane 0)))
              + (∑ k ∈ Finset.range (2 * s.numNodes), g (rightVertex ε t s (ws k))
                + 2 * g (rightVertex ε t s (cornerVertex s.plane 0))) := by
              ring
        _ = 2 * (∑' u : t.plane.Vertex, g (leftVertex ε t s u))
              + 2 * (∑' u : s.plane.Vertex, g (rightVertex ε t s u)) := by
              rw [hsum_t, hsum_s]
        _ = 2 * ((∑' u : t.plane.Vertex, g (leftVertex ε t s u))
              + (∑' u : s.plane.Vertex, g (rightVertex ε t s u))) := by
              rw [mul_add]
        _ = 2 * ∑' v : (plane (.node ε t s)).Vertex, g v := by
              rw [htsum]

end BrownianMap

/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Quadrangulations.Interpolation
public import BrownianMap.Quadrangulations.RootedLaw
public import BGW.Tree.ContourInterpolation
public import BGW.Tree.ContourVertices
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-!
# Labelled plane trees and the quadrangulation they code

A `LabelledTree n` is a plane tree with `n` edges and integer labels on its vertices, equal to `0`
at the root and varying by at most `1` along each edge. Its contour visits `2 n` corners in cyclic
order. The Cori--Vauquelin--Schaeffer construction joins each corner to its successor, the first
later corner, in cyclic order, whose label is one less, or to an extra vertex when the label is
minimal. `graph T` is the simple graph so obtained on the vertices of the tree and the extra vertex,
`none`.

`codingTriple T` collects the rescaled contour function, the rescaled labels along the contour and
the rescaled graph distances between corners, as continuous functions. -/

@[expose] public section

open MeasureTheory BGW BGW.PlaneTree BGW.RandomMaps
open scoped unitInterval

namespace BrownianMap

/-- A plane tree with `n` edges and integer labels on its vertices, equal to `0` at the root and
varying by at most `1` along each edge. -/
@[ext]
structure LabelledTree (n : ℕ) where
  /-- The plane tree. -/
  tree : PlaneTree
  size_eq : tree.size = n + 1
  /-- The label of a vertex. -/
  label : tree.Vertex → ℤ
  label_root : label ⟨[], isVertex_nil tree⟩ = 0
  label_step : ∀ (u : List ℕ) (i : ℕ) (h : tree.IsVertex (u ++ [i])),
    |label ⟨u ++ [i], h⟩ - label ⟨u, h.prefix⟩| ≤ 1

namespace LabelledTree

variable {n : ℕ} (T : LabelledTree n)

/-- The address at position `i` of the contour of a plane tree, or the root address if `i` is too
large, is that of a vertex. -/
theorem isVertex_getD_vertexContour (t : PlaneTree) (i : ℕ) :
    t.IsVertex (t.vertexContour.getD i []) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : t.vertexContour[i]? with
  | none => exact isVertex_nil _
  | some u => exact (mem_vertexContour_iff _ _).1 (List.mem_of_getElem? h)

/-- The vertex at corner `i` of the tree, for `0 ≤ i ≤ 2 n`; the corners `0` and `2 n` are the root
corner. Beyond `2 n` the value is the root, by convention. -/
def corner (i : ℕ) : T.tree.Vertex :=
  ⟨T.tree.vertexContour.getD i [], isVertex_getD_vertexContour T.tree i⟩

/-- The label of corner `i`. -/
def cornerLabel (i : ℕ) : ℤ := T.label (T.corner i)

/-- Corner `k` is met strictly after `i` and strictly before `j` when the corners are visited in
cyclic order from `i`. -/
def CyclicallyBetween (i k j : ℕ) : Prop := (i < k ∧ k < j) ∨ (j < i ∧ (i < k ∨ k < j))

/-- Corner `j` is the successor of corner `i`, both among the `2 n` corners `0, …, 2 n - 1`: the
first corner after `i`, in cyclic order, whose label is one less. Labels decrease by at most one
from a corner to the next, so all labels met before the successor are at least that of `i`. -/
def IsSuccessor (i j : ℕ) : Prop :=
  i < 2 * n ∧ j < 2 * n ∧ T.cornerLabel j = T.cornerLabel i - 1 ∧
    ∀ k < 2 * n, CyclicallyBetween i k j → T.cornerLabel i ≤ T.cornerLabel k

/-- The edge drawn from corner `i` ends at the vertex `x`: the vertex of the successor of `i`, or
the extra vertex `none` when the label of `i` is minimal. -/
def CornerTarget (i : ℕ) : Option T.tree.Vertex → Prop
  | some v => ∃ j, T.IsSuccessor i j ∧ T.corner j = v
  | none => ∀ v, T.cornerLabel i ≤ T.label v

/-- `k` is the position, around its far end, of the edge drawn from corner `i`. Around a vertex of
the tree, corners come in contour order; at corner `j`, the edges that arrive there come first,
starting with the one drawn from the corner closest before `j`, at positions between `2 n j` and `2
n (j + 1)`, and the edge drawn from `j` comes last, at position `2 n (j + 1)`. Around the extra
vertex, edges come in decreasing order of the corners they are drawn from. -/
def FarPosition (i k : ℕ) : Prop :=
  (∃ j, T.IsSuccessor i j ∧ k = 2 * n * j + (j + 2 * n - i) % (2 * n)) ∨
    ((∀ v, T.cornerLabel i ≤ T.label v) ∧ k = 2 * n - i)

/-- The edges of the coded quadrangulation, oriented from a corner to its successor. -/
def SuccessorEdge : Option T.tree.Vertex → Option T.tree.Vertex → Prop
  | some u, x => ∃ i < 2 * n, T.corner i = u ∧ T.CornerTarget i x
  | none, _ => False

/-- The graph of the quadrangulation coded by a labelled tree, on the vertices of the tree and one
extra vertex `none`. Multiple edges are forgotten: only distances are used. -/
def graph : SimpleGraph (Option T.tree.Vertex) := SimpleGraph.fromRel T.SuccessorEdge

/-- The contour function of the tree, with time `2 n t` and heights divided by `√(2 n)`. -/
noncomputable def contourCode : C(I, ℝ) := (√(2 * n))⁻¹ • T.tree.contourFunction

/-- The labels along the contour, with time `2 n t` and values multiplied by `(9 / (8 n))^{1/4}`. -/
noncomputable def labelCode : C(I, ℝ) :=
  distanceScale n • interpolate (2 * n) fun i => T.cornerLabel i

/-- The graph distances between corners in the coded quadrangulation, with times `2 n s, 2 n t` and
values multiplied by `(9 / (8 n))^{1/4}`. -/
noncomputable def distanceCode : C(I × I, ℝ) :=
  distanceScale n • interpolate₂ (2 * n) fun i j =>
    T.graph.dist (some (T.corner i)) (some (T.corner j))

/-- The rescaled contour, labels and corner distances. -/
noncomputable def codingTriple : C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ) :=
  (T.contourCode, T.labelCode, T.distanceCode)

theorem abs_label_le (u : T.tree.Vertex) : |T.label u| ≤ u.1.length := by
  obtain ⟨u, hu⟩ := u
  induction u using List.reverseRecOn with
  | nil => exact (congrArg abs T.label_root).le.trans (by simp)
  | append_singleton u i ih =>
    have h₁ : |T.label ⟨u, hu.prefix⟩| ≤ (u.length : ℤ) := ih hu.prefix
    have h₂ := T.label_step u i hu
    simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
    rw [abs_le] at h₁ h₂ ⊢
    omega

instance instFinite : Finite (LabelledTree n) := by
  have _ : Finite {t : PlaneTree // t.size = n + 1} := (PlaneTree.finite_size_eq (n + 1)).to_subtype
  let B (t : PlaneTree) : ℕ := ∑ u : t.Vertex, u.1.length
  let f (T : LabelledTree n) :
      Σ t : {t : PlaneTree // t.size = n + 1}, t.1.Vertex → Set.Icc (-(B t.1 : ℤ)) (B t.1) :=
    ⟨⟨T.tree, T.size_eq⟩, fun u => ⟨T.label u, abs_le.1 ((T.abs_label_le u).trans (by
      exact_mod_cast Finset.single_le_sum (f := fun u : T.tree.Vertex => u.1.length)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)))⟩⟩
  refine Finite.of_injective f ?_
  rintro ⟨t, ht, l, _, _⟩ ⟨t', ht', l', _, _⟩ h
  obtain ⟨h₁, h₂⟩ := Sigma.mk.inj h
  obtain rfl : t = t' := congrArg Subtype.val h₁
  obtain rfl : l = l' := funext fun u => congrArg Subtype.val (congrFun (eq_of_heq h₂) u)
  rfl

instance instNonempty : Nonempty (LabelledTree n) :=
  ⟨{ tree := node (List.replicate n leaf)
     size_eq := by
      have hl : leaf.size = 1 := rfl
      simp [size_node, hl, add_comm]
     label := fun _ => 0
     label_root := rfl
     label_step := by intros; simp }⟩

instance instMeasurableSpace : MeasurableSpace (LabelledTree n) := ⊤

end LabelledTree

/-- The joint law of the rescaled contour, labels and corner distances for a uniform labelled tree
with `n` edges. -/
noncomputable def codingTripleLaw (n : ℕ) :
    ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)) :=
  (uniformLaw (LabelledTree n)).map LabelledTree.codingTriple

end BrownianMap

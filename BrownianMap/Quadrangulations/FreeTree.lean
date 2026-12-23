/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Basic.Sign.Basic
public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Data.Multiset.Count
public import Mathlib.Data.Tree.Basic

/-!
# Plane trees with increments

A finite plane tree with an increment `-1`, `0` or `1` on each edge is coded by a binary tree: `nil`
is the tree with one vertex, and `node ε t s` is the tree `s` with one more child of its root,
placed first, whose subtree is `t` and whose edge has increment `ε`. The label of the root is a
parameter of the functions below. The number of edges is `BinaryTree.numNodes`.
-/

@[expose] public section

open scoped ENNReal

namespace BrownianMap

/-- Finite plane trees with an increment `-1`, `0` or `1` on each edge, coded by binary trees. -/
abbrev IncrementTree : Type := BinaryTree SignType

namespace IncrementTree

/-- The labels of the vertices, with multiplicity, when the root has label `x`. -/
def vertexLabels : IncrementTree → ℤ → Multiset ℤ
  | .nil, x => {x}
  | .node ε t s, x => vertexLabels t (x + ε) + vertexLabels s x

/-- The one-vertex tree has only the root label. -/
@[simp] theorem vertexLabels_nil (x : ℤ) : vertexLabels .nil x = {x} := rfl

/-- The labels of the first subtree, shifted by its increment, and those of the rest. -/
@[simp] theorem vertexLabels_node (ε : SignType) (t s : IncrementTree) (x : ℤ) :
    vertexLabels (.node ε t s) x = vertexLabels t (x + ε) + vertexLabels s x := rfl

/-- A tree with `n` edges has `n + 1` labels. -/
theorem card_vertexLabels (T : IncrementTree) (x : ℤ) :
    (T.vertexLabels x).card = T.numNodes + 1 := by
  induction T generalizing x with
  | nil => simp
  | node ε t s iht ihs =>
    rw [vertexLabels_node, Multiset.card_add, iht, ihs, BinaryTree.numNodes]
    omega

/-- The root label is a label. -/
theorem self_mem_vertexLabels (T : IncrementTree) (x : ℤ) : x ∈ T.vertexLabels x := by
  induction T with
  | nil => simp
  | node ε t s _ ihs => exact Multiset.mem_add.2 (Or.inr ihs)

/-- Adding `c` to the root label adds `c` to every label. -/
theorem vertexLabels_add (T : IncrementTree) (x c : ℤ) :
    T.vertexLabels (x + c) = (T.vertexLabels x).map (· + c) := by
  induction T generalizing x with
  | nil => simp
  | node ε t s iht ihs =>
    rw [vertexLabels_node, vertexLabels_node, Multiset.map_add, ← iht, ← ihs, add_right_comm]

/-- All labels are positive when the root has label `x`. -/
def AllPos (T : IncrementTree) (x : ℤ) : Prop := ∀ y ∈ T.vertexLabels x, 0 < y

/-- Positivity of all labels is decidable. -/
instance decidableAllPos (T : IncrementTree) (x : ℤ) : Decidable (T.AllPos x) :=
  inferInstanceAs (Decidable (∀ y ∈ T.vertexLabels x, 0 < y))

/-- The one-vertex tree has positive labels when its root label is positive. -/
@[simp] theorem allPos_nil (x : ℤ) : AllPos .nil x ↔ 0 < x := by simp [AllPos]

/-- All labels are positive when those of both parts are. -/
@[simp] theorem allPos_node (ε : SignType) (t s : IncrementTree) (x : ℤ) :
    AllPos (.node ε t s) x ↔ t.AllPos (x + ε) ∧ s.AllPos x := by
  simp only [AllPos, vertexLabels_node, Multiset.mem_add, or_imp, forall_and]

/-- The number of vertices with label at most `r` when the root has label `x`. -/
def countLE (T : IncrementTree) (x r : ℤ) : ℕ := (T.vertexLabels x).countP (· ≤ r)

/-- The count of small labels is additive over the two parts. -/
@[simp] theorem countLE_node (ε : SignType) (t s : IncrementTree) (x r : ℤ) :
    countLE (.node ε t s) x r = t.countLE (x + ε) r + s.countLE x r := Multiset.countP_add _ _ _

/-- The number of vertices whose label exceeds the least label by at most `r`. -/
def countNearMin (T : IncrementTree) (r : ℤ) : ℕ :=
  (T.vertexLabels 0).countP fun y => ∀ z ∈ T.vertexLabels 0, y ≤ z + r

/-- The weight `12 ^ (-n) / 2` of a tree with `n` edges. It is the probability of the tree when the
numbers of children are independent and geometric of parameter `1 / 2` and the increments are
independent and uniform. -/
noncomputable def weight (T : IncrementTree) : ℝ≥0∞ := 2⁻¹ * 12⁻¹ ^ T.numNodes

/-- The weight of the one-vertex tree is `1 / 2`. -/
@[simp] theorem weight_nil : weight .nil = 2⁻¹ := by simp [weight]

/-- The weight of a node is a sixth of the product of the weights of its two parts. -/
theorem weight_node (ε : SignType) (t s : IncrementTree) :
    weight (.node ε t s) = 6⁻¹ * (t.weight * s.weight) := by
  have h : (12⁻¹ : ℝ≥0∞) = 6⁻¹ * 2⁻¹ := by
    rw [← ENNReal.mul_inv (by simp) (by simp)]; norm_num
  have key (a b c : ℝ≥0∞) (hc : c = 6⁻¹ * 2⁻¹) :
      2⁻¹ * (a * b * c) = 6⁻¹ * (2⁻¹ * a * (2⁻¹ * b)) := by
    rw [hc]; ring
  simp only [weight, BinaryTree.numNodes, pow_succ, pow_add]
  exact key _ _ _ h

end IncrementTree

end BrownianMap

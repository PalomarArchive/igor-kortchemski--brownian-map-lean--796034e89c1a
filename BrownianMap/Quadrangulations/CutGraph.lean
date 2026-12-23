/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Int.Order.Lemmas
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Lattice.Nat

/-!
# The graph of a labelled contour, and its cut version

A *labelled contour* is a finite closed sequence of corners `c 0, …, c N = c 0` with values in a set
of labelled vertices, such as the contour of a labelled plane tree. Two graphs are drawn from it.

* In the *cyclic* graph, an edge joins each corner to the next corner, in cyclic order, whose label
  is one less, or to an extra vertex `none` when the label is minimal. For labelled trees this is
  the pointed quadrangulation coded by the tree.
* In the *cut* graph, the corners are followed by an infinite chain of new vertices with decreasing
  labels, and an edge joins each position to the first later position whose label is one less.
  For labelled trees this is the quadrangulation cut along its leftmost geodesic from the root to
  the extra vertex, with an infinite chain attached to the extra vertex.

The left and right boundaries of the cut graph are `cutLeft` and `cutRight`.
-/

@[expose] public section

namespace BrownianMap

variable {V : Type*}

/-- The sequence `c 0, …, c N` is a **labelled contour**: it is closed, visits all vertices, its
labels vary by at most one at each step, and its visits to two different vertices do not cross. -/
structure IsLabelledContour (c : ℕ → V) (N : ℕ) (ℓ : V → ℤ) : Prop where
  /-- The contour ends at its starting point. -/
  last : c N = c 0
  /-- The contour visits all vertices. -/
  exists_eq (v : V) : ∃ p ≤ N, c p = v
  /-- The labels vary by at most one at each step. -/
  abs_sub_le (p : ℕ) : p < N → |ℓ (c (p + 1)) - ℓ (c p)| ≤ 1
  /-- The visits to two different vertices do not cross. -/
  eq_of_lt (i j k l : ℕ) :
    i < k → k < j → j < l → l ≤ N → c i = c j → c k = c l → c i = c k

/-- The end of the edge drawn from the corner `i` in cyclic order: the first corner after `i` whose
label is one less than that of `i`, or `none` when the label of `i` is minimal. -/
def IsCyclicTarget (c : ℕ → V) (N : ℕ) (ℓ : V → ℤ) (i : ℕ) : Option V → Prop
  | some v => ∃ m ∈ Finset.Icc 1 N, c ((i + m) % N) = v ∧ ℓ v = ℓ (c i) - 1 ∧
      ∀ k < m, ℓ (c i) ≤ ℓ (c ((i + k) % N))
  | none => ∀ v, ℓ (c i) ≤ ℓ v

/-- The graph `G`, on the vertices of a labelled contour and an extra vertex `none`, has the edges
drawn from the corners in cyclic order, and no other edge. -/
def IsCyclicCornerGraph (c : ℕ → V) (N : ℕ) (ℓ : V → ℤ) (G : SimpleGraph (Option V)) : Prop :=
  ∀ a b, G.Adj a b ↔ ∃ i < N, (a = some (c i) ∧ IsCyclicTarget c N ℓ i b) ∨
    (b = some (c i) ∧ IsCyclicTarget c N ℓ i a)

/-- The vertex at the position `p` of the cut contour: the corners `c 0, …, c N` are followed by new
vertices `0, 1, 2, …`. -/
def cutVertex (c : ℕ → V) (N p : ℕ) : V ⊕ ℕ :=
  if p ≤ N then .inl (c p) else .inr (p - N - 1)

/-- The labels of the cut graph: the labels of the new vertices decrease by one at each step, from
the label of the root `c 0`. -/
def cutLabel (c : ℕ → V) (ℓ : V → ℤ) : V ⊕ ℕ → ℤ :=
  Sum.elim ℓ fun r => ℓ (c 0) - r - 1

/-- The label at the position `p` of the cut contour. -/
def cutLabelAt (c : ℕ → V) (N : ℕ) (ℓ : V → ℤ) (p : ℕ) : ℤ :=
  cutLabel c ℓ (cutVertex c N p)

/-- The position `j` is the first position after `i` whose label is one less than that of `i`. -/
def IsCutArc (c : ℕ → V) (N : ℕ) (ℓ : V → ℤ) (i j : ℕ) : Prop :=
  i < j ∧ cutLabelAt c N ℓ j = cutLabelAt c N ℓ i - 1 ∧
    ∀ k, i ≤ k → k < j → cutLabelAt c N ℓ i ≤ cutLabelAt c N ℓ k

/-- The **cut graph** of a labelled contour: each position of the cut contour is joined to the first
later position whose label is one less. -/
def cutGraph (c : ℕ → V) (N : ℕ) (ℓ : V → ℤ) : SimpleGraph (V ⊕ ℕ) where
  Adj x y := ∃ i j, IsCutArc c N ℓ i j ∧
    ((cutVertex c N i = x ∧ cutVertex c N j = y) ∨ (cutVertex c N i = y ∧ cutVertex c N j = x))
  symm := ⟨fun _ _ ⟨i, j, h, h'⟩ => ⟨i, j, h, h'.symm⟩⟩
  loopless := ⟨fun x ⟨i, j, h, h'⟩ => by
    have hx : cutVertex c N i = cutVertex c N j := by
      rcases h' with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂]
    have := h.2.1
    simp only [cutLabelAt, hx] at this
    omega⟩

/-- The **right boundary** of the cut graph, from the root: the last corner, then the new
vertices. -/
def cutRight (c : ℕ → V) (N r : ℕ) : V ⊕ ℕ := cutVertex c N (N + r)

/-- The **left boundary** of the cut graph, from the root: the vertex of the first position whose
label is `r` less than that of the root. -/
noncomputable def cutLeft (c : ℕ → V) (N : ℕ) (ℓ : V → ℤ) (r : ℕ) : V ⊕ ℕ :=
  cutVertex c N (sInf {p | cutLabelAt c N ℓ p = ℓ (c 0) - r})

/-- The projection of the cut graph onto the cyclic graph: the right boundary is glued to the left
boundary, and the vertices whose label is less than all labels of the contour are sent to `none`. -/
noncomputable def cutProj (c : ℕ → V) (N : ℕ) (ℓ : V → ℤ) : V ⊕ ℕ → Option V :=
  Sum.elim some fun r => (cutLeft c N ℓ (r + 1)).getLeft?

section Basic

variable (c : ℕ → V) (N : ℕ) (ℓ : V → ℤ)

/-- Up to the position `N`, the cut contour is the contour. -/
theorem cutVertex_of_le {p : ℕ} (hp : p ≤ N) : cutVertex c N p = .inl (c p) := by
  simp only [cutVertex, hp, ite_true]

/-- The position `N + r + 1` of the cut contour is the new vertex `r`. -/
theorem cutVertex_add_add_one (r : ℕ) : cutVertex c N (N + r + 1) = .inr r := by
  have h : ¬ N + r + 1 ≤ N := by omega
  simp only [cutVertex, h, ite_false]
  congr 1
  omega

/-- The cut label of a vertex of the contour is its label. -/
@[simp]
theorem cutLabel_inl (v : V) : cutLabel c ℓ (.inl v) = ℓ v := rfl

/-- The label of the new vertex `r` is `ℓ (c 0) - r - 1`. -/
@[simp]
theorem cutLabel_inr (r : ℕ) : cutLabel c ℓ (.inr r) = ℓ (c 0) - r - 1 := rfl

/-- Up to the position `N`, the labels of the cut contour are those of the contour. -/
theorem cutLabelAt_of_le {p : ℕ} (hp : p ≤ N) : cutLabelAt c N ℓ p = ℓ (c p) := by
  rw [cutLabelAt, cutVertex_of_le c N hp, cutLabel_inl]

/-- The right boundary starts at the last corner. -/
theorem cutRight_zero : cutRight c N 0 = .inl (c N) := cutVertex_of_le c N le_rfl

/-- After the last corner, the right boundary follows the new vertices. -/
theorem cutRight_add_one (r : ℕ) : cutRight c N (r + 1) = .inr r := cutVertex_add_add_one c N r

variable {c N ℓ}

/-- The labels on the right boundary. -/
theorem IsLabelledContour.cutLabelAt_add (h : IsLabelledContour c N ℓ) (r : ℕ) :
    cutLabelAt c N ℓ (N + r) = ℓ (c 0) - r := by
  cases r with
  | zero => simp [cutLabelAt_of_le c N ℓ le_rfl, h.last]
  | succ r =>
    rw [cutLabelAt, ← add_assoc, cutVertex_add_add_one, cutLabel_inr]
    push_cast
    omega

/-- The labels of the cut contour go down by at most one at each step. -/
theorem IsLabelledContour.sub_one_le_cutLabelAt (h : IsLabelledContour c N ℓ) (p : ℕ) :
    cutLabelAt c N ℓ p - 1 ≤ cutLabelAt c N ℓ (p + 1) := by
  rcases lt_or_ge p N with hp | hp
  · rw [cutLabelAt_of_le c N ℓ hp.le, cutLabelAt_of_le c N ℓ (p := p + 1) hp]
    have := abs_le.1 (h.abs_sub_le p hp)
    omega
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hp
    rw [add_assoc, h.cutLabelAt_add, h.cutLabelAt_add]
    push_cast
    omega

/-- **No edge goes over a low position.** If all positions of `x` are before `k`, all positions of
`y` are after `k`, and the label at `k` is at most that of `y`, then `x` and `y` are not
adjacent. -/
theorem not_adj_cutGraph {x y : V ⊕ ℕ} {k : ℕ} (hx : ∀ p, cutVertex c N p = x → p < k)
    (hy : ∀ q, cutVertex c N q = y → k < q) (hk : cutLabelAt c N ℓ k ≤ cutLabel c ℓ y) :
    ¬ (cutGraph c N ℓ).Adj x y := by
  rintro ⟨i, j, h, ⟨hi, hj⟩ | ⟨hi, hj⟩⟩
  · have h₁ := h.2.2 k (hx i hi).le (hy j hj)
    have h₂ := h.2.1
    rw [← hj] at hk
    simp only [cutLabelAt] at h₁ h₂ hk
    omega
  · have := hx j hj
    have := hy i hi
    have := h.1
    omega

end Basic

end BrownianMap

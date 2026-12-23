/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Quadrangulations.CutGraph
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Order.Bounds.Basic

/-!
# Traversal, confluence and gates in slices

The cut graph of a labelled contour has two boundaries, which are geodesics that coincide from one
level below the least label on. We define the properties of the distances between these boundaries
that are used to compare the geodesics of a map with those of its slices. Heights are counted from
the least label: when it is `ℓ (c 0) - μ`, the points of height `i` of the boundaries are
`cutLeft c N ℓ (μ - i)` and `cutRight c N (μ - i)`. These are the points of height `i` when `i ≤ μ`.
For `i > μ` the difference `μ - i` is `0`, and both points are the root.
-/

@[expose] public section

namespace BrownianMap

variable {V : Type*}

/-- The least label of the contour is `ℓ (c 0) - μ`. -/
def IsDepth (c : ℕ → V) (ℓ : V → ℤ) (μ : ℕ) : Prop := IsLeast (Set.range ℓ) (ℓ (c 0) - μ)

/-- **Traversal from the right.** In the cut graph, going from a point of the right boundary of
height at most `B` to the point of height `i ∈ [Q, B]` of the left boundary costs, up to `δ`, as
much as going to the point of height `Q` of the left boundary and then along this boundary. -/
def IsRightTraversal (c : ℕ → V) (N : ℕ) (ℓ : V → ℤ) (μ Q B δ : ℕ) : Prop :=
  ∀ i' ≤ B, ∀ i, Q ≤ i → i ≤ B →
    (cutGraph c N ℓ).dist (cutRight c N (μ - i')) (cutLeft c N ℓ (μ - Q)) + (i - Q) ≤
      (cutGraph c N ℓ).dist (cutRight c N (μ - i')) (cutLeft c N ℓ (μ - i)) + δ

/-- **Traversal from the left**: the same with the two boundaries exchanged. -/
def IsLeftTraversal (c : ℕ → V) (N : ℕ) (ℓ : V → ℤ) (μ Q B δ : ℕ) : Prop :=
  ∀ i' ≤ B, ∀ i, Q ≤ i → i ≤ B →
    (cutGraph c N ℓ).dist (cutLeft c N ℓ (μ - i')) (cutRight c N (μ - Q)) + (i - Q) ≤
      (cutGraph c N ℓ).dist (cutLeft c N ℓ (μ - i')) (cutRight c N (μ - i)) + δ

/-- **Confluence at the left boundary.** From every vertex of height at most `C₁`, going to the
point of height `i ∈ [Q, B]` of the left boundary costs, up to `δ`, as much as going to its point of
height `Q` and then along the boundary. From the point of height `i' ∈ [C₁, B]` of the right
boundary, reaching the point of height `i ∈ [Q, B]` of the left boundary costs at least `C₂` more
than `i - i'`. -/
structure IsLeftConfluent (c : ℕ → V) (N : ℕ) (ℓ : V → ℤ) (μ Q B C₁ C₂ δ : ℕ) : Prop where
  /-- From the low vertices, the points of the left boundary are reached along it. -/
  dist_add_le (y : V ⊕ ℕ) (i : ℕ) : cutLabel c ℓ y ≤ ℓ (c 0) - μ + C₁ → Q ≤ i → i ≤ B →
    (cutGraph c N ℓ).dist y (cutLeft c N ℓ (μ - Q)) + (i - Q) ≤
      (cutGraph c N ℓ).dist y (cutLeft c N ℓ (μ - i)) + δ
  /-- The points of the right boundary are far from the left boundary. -/
  add_le_dist (i' i : ℕ) : C₁ ≤ i' → i' ≤ B → Q ≤ i → i ≤ B →
    i + C₂ ≤ i' + (cutGraph c N ℓ).dist (cutRight c N (μ - i')) (cutLeft c N ℓ (μ - i))

/-- **Confluence at the right boundary**: the same with the two boundaries exchanged. -/
structure IsRightConfluent (c : ℕ → V) (N : ℕ) (ℓ : V → ℤ) (μ Q B C₁ C₂ δ : ℕ) : Prop where
  /-- From the low vertices, the points of the right boundary are reached along it. -/
  dist_add_le (y : V ⊕ ℕ) (i : ℕ) : cutLabel c ℓ y ≤ ℓ (c 0) - μ + C₁ → Q ≤ i → i ≤ B →
    (cutGraph c N ℓ).dist y (cutRight c N (μ - Q)) + (i - Q) ≤
      (cutGraph c N ℓ).dist y (cutRight c N (μ - i)) + δ
  /-- The points of the left boundary are far from the right boundary. -/
  add_le_dist (i' i : ℕ) : C₁ ≤ i' → i' ≤ B → Q ≤ i → i ≤ B →
    i + C₂ ≤ i' + (cutGraph c N ℓ).dist (cutLeft c N ℓ (μ - i')) (cutRight c N (μ - i))

/-- **Gate.** Crossing the cut graph from a point of one boundary to a point of the other one, of
heights in `[A, B]`, costs at least `m`. -/
def IsGate (c : ℕ → V) (N : ℕ) (ℓ : V → ℤ) (μ A B m : ℕ) : Prop :=
  ∀ i' i, A ≤ i' → i' ≤ B → A ≤ i → i ≤ B →
    m ≤ (cutGraph c N ℓ).dist (cutRight c N (μ - i')) (cutLeft c N ℓ (μ - i))

end BrownianMap

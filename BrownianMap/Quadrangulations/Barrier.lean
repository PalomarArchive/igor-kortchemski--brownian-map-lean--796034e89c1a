/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Quadrangulations.ContourSegment
public import BrownianMap.Quadrangulations.SliceTraversal

/-!
# Barriers on the two sides of a geodesic

Let a labelled contour start at a vertex whose label is larger than `y`. The first positions of the
labels of the contour give the simple geodesic from the root to the point of least label. We define
the **barriers** at the point of label `y` of this geodesic: a part of the contour after the first
visit of the label `y`, whose slice has the traversal property from the right, and a part of the
contour before the last visit of the label `y`, whose slice has the traversal property from the
left. Both are contained in a part of the contour between two visits of an ancestor.
-/

@[expose] public section

namespace BrownianMap

variable {V : Type*}

/-- The position `s` is the **first position** of the label `y`: all labels before it are larger. -/
def IsFirstPosition (L : ℕ → ℤ) (y : ℤ) (s : ℕ) : Prop := L s = y ∧ ∀ p < s, y < L p

/-- The position `s ≤ N` is the **last position** of the label `y`: all labels after it, up to `N`,
are larger. -/
def IsLastPosition (L : ℕ → ℤ) (N : ℕ) (y : ℤ) (s : ℕ) : Prop :=
  s ≤ N ∧ L s = y ∧ ∀ p, s < p → p ≤ N → y < L p

/-- The position `t` is **far from the position `s`, at the level `x`**: between them, the contour
visits an ancestor of the vertex visited at `s` whose label is at least `x`. Here `H` and `L` are
the heights and the labels along the contour. -/
def IsFarPosition (H : ℕ → ℕ) (L : ℕ → ℤ) (x : ℤ) (t s : ℕ) : Prop :=
  ∃ q ∈ Set.uIcc t s, (∀ p ∈ Set.uIcc q s, H q ≤ H p) ∧ x ≤ L q

/-- The numbers that describe a barrier. -/
structure BarrierData where
  /-- The first position of the block. -/
  start : ℕ
  /-- The length of the block. -/
  length : ℕ
  /-- The depth of the block. -/
  depth : ℕ
  /-- The least label of the block is `y - drop`. -/
  drop : ℕ
  /-- The lower height in the traversal property. -/
  low : ℕ
  /-- The upper height in the traversal property. -/
  high : ℕ
  /-- The label of the ancestor is at most `y + rise`. -/
  rise : ℕ
  /-- A visit of the ancestor before the block. -/
  left : ℕ
  /-- A visit of the ancestor after the block. -/
  right : ℕ

/-- The inequalities between the numbers that describe a barrier for a point at distance `ε`. -/
structure BarrierData.IsAdmissible (b : BarrierData) (ε : ℕ) : Prop where
  /-- The least label of the block is much less than `y - ε`. -/
  add_low_le : ε + b.low ≤ b.drop
  /-- The heights of the points of the geodesic near `y` are in the range of the traversal. -/
  drop_add_le : b.drop + ε ≤ b.high
  /-- The heights in the range of the traversal exist on the boundaries. -/
  high_le_depth : b.high ≤ b.depth
  /-- The entrance into the block is in the range of the traversal. -/
  two_mul_drop_add_le : 2 * b.drop + b.rise + ε ≤ b.high

/-- The positions and the labels of a barrier **on the right** of the geodesic, at the label `y` and
for the distance `ε`. Here `s₀` is the first position of the label `y + ε`, `s` that of the label
`y`, and `m` a position of least label. That `s₀`, `s` and `m` are such positions is not part of
this structure, and is assumed where it is needed. -/
structure IsRightBarrierShape (c : ℕ → V) (ℓ : V → ℤ) (y : ℤ) (ε s₀ s m : ℕ) (b : BarrierData) :
    Prop where
  /-- The inequalities between the numbers. -/
  isAdmissible : b.IsAdmissible ε
  /-- The ancestor is visited before `s₀`. -/
  left_lt : b.left < s₀
  /-- The block is after the first position of the label `y`. -/
  le_start : s ≤ b.start
  /-- The ancestor is visited after the block. -/
  start_add_lt : b.start + b.length < b.right
  /-- This visit is before the least label. -/
  right_le : b.right ≤ m
  /-- The two visits of the ancestor. -/
  left_eq_right : c b.left = c b.right
  /-- The label of the ancestor is not large. -/
  label_right_le : ℓ (c b.right) ≤ y + b.rise
  /-- The block is between two visits of the same vertex. -/
  start_eq : c b.start = c (b.start + b.length)
  /-- The root of the block is visited before `s₀`. -/
  exists_visit : ∃ p < s₀, c p = c b.start
  /-- The depth of the block. -/
  isDepth : IsDepth (contourSegment c b.start b.length) (ℓ ∘ Subtype.val) b.depth
  /-- The least label of the block. -/
  label_start_eq : ℓ (c b.start) = y - b.drop + b.depth
  /-- The labels before the block are high. -/
  lt_label (p : ℕ) : s ≤ p → p ≤ b.start → y - b.drop + b.low < ℓ (c p)
  /-- The labels after the block are not less than those of the block. -/
  le_label (p : ℕ) : b.start + b.length ≤ p → p ≤ b.right → y - b.drop ≤ ℓ (c p)

/-- **Right barrier** at the label `y`, for the distance `ε` and the error `δ`: the slice of the
block has the traversal property from the right. -/
structure IsRightBarrier (c : ℕ → V) (ℓ : V → ℤ) (y : ℤ) (ε δ s₀ s m : ℕ) (b : BarrierData) : Prop
    extends IsRightBarrierShape c ℓ y ε s₀ s m b where
  /-- The traversal property from the right. -/
  isRightTraversal : IsRightTraversal (contourSegment c b.start b.length) b.length
    (ℓ ∘ Subtype.val) b.depth b.low b.high δ

/-- The positions and the labels of a barrier **on the left** of the geodesic, at the label `y` and
for the distance `ε`. Here `s₀` is the last position of the label `y + ε` up to `N`, `s` that of the
label `y`, and `m` a position of least label. That `s₀`, `s` and `m` are such positions is not part
of this structure, and is assumed where it is needed. -/
structure IsLeftBarrierShape (c : ℕ → V) (N : ℕ) (ℓ : V → ℤ) (y : ℤ) (ε s₀ s m : ℕ)
    (b : BarrierData) : Prop where
  /-- The inequalities between the numbers. -/
  isAdmissible : b.IsAdmissible ε
  /-- The ancestor is visited after the least label. -/
  le_left : m ≤ b.left
  /-- This visit is before the block. -/
  left_lt : b.left < b.start
  /-- The block is before the last position of the label `y`. -/
  start_add_le : b.start + b.length ≤ s
  /-- The ancestor is visited after `s₀`. -/
  lt_right : s₀ < b.right
  /-- The visits are visits of the contour. -/
  right_le : b.right ≤ N
  /-- The two visits of the ancestor. -/
  left_eq_right : c b.left = c b.right
  /-- The label of the ancestor is not large. -/
  label_left_le : ℓ (c b.left) ≤ y + b.rise
  /-- The block is between two visits of the same vertex. -/
  start_eq : c b.start = c (b.start + b.length)
  /-- The root of the block is visited after `s₀`. -/
  exists_visit : ∃ p, s₀ < p ∧ p ≤ N ∧ c p = c b.start
  /-- The depth of the block. -/
  isDepth : IsDepth (contourSegment c b.start b.length) (ℓ ∘ Subtype.val) b.depth
  /-- The least label of the block. -/
  label_start_eq : ℓ (c b.start) = y - b.drop + b.depth
  /-- The labels after the block are high. -/
  lt_label (p : ℕ) : b.start + b.length ≤ p → p ≤ s → y - b.drop + b.low < ℓ (c p)
  /-- The labels before the block are not less than those of the block. -/
  le_label (p : ℕ) : b.left ≤ p → p ≤ b.start → y - b.drop ≤ ℓ (c p)

/-- **Left barrier** at the label `y`, for the distance `ε` and the error `δ`: the slice of the
block has the traversal property from the left. -/
structure IsLeftBarrier (c : ℕ → V) (N : ℕ) (ℓ : V → ℤ) (y : ℤ) (ε δ s₀ s m : ℕ)
    (b : BarrierData) : Prop extends IsLeftBarrierShape c N ℓ y ε s₀ s m b where
  /-- The traversal property from the left. -/
  isLeftTraversal : IsLeftTraversal (contourSegment c b.start b.length) b.length
    (ℓ ∘ Subtype.val) b.depth b.low b.high δ

end BrownianMap

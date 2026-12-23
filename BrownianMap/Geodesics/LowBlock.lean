/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Snake.ScaledCode
public import BrownianMap.Quadrangulations.ContourSegment
public import BrownianMap.Quadrangulations.CornerTable
public import BrownianMap.Quadrangulations.SliceTraversal

/-!
# Low blocks

A low block of a pair of functions `(e, z)` on the unit interval is an interval `[a, b]` with
`e a = e b = min e` on `[a, b]`, whose labels `z` go lower than the labels just before and just
after it, but not as low as the least label, which is attained later. For a labelled tree, it is a
part of the contour between two visits of the same vertex. The two boundaries of the slice of this
part are read on the first hits of the labels from the times `a` and `b`.

This file contains the definitions, and the sets of the triples `(e, z, D)` for which a low block
does not have the properties of `BrownianMap.Quadrangulations.SliceTraversal`, read on the
distances `D`.
-/

@[expose] public section

open Set
open scoped unitInterval

namespace BrownianMap

/-- The time `s ≥ a` is a **first hit from** `a`: the labels between `a` and `s` are at least that
of `s`. Later times that return to this least value are first hits too. -/
def IsFirstHitFrom (z : C(I, ℝ)) (a s : I) : Prop := a ≤ s ∧ ∀ r ∈ Icc a s, z s ≤ z r

/-- The interval `[a, b]`, before the time `τ`, is a **low block** of `(e, z)`: it separates a part
of the tree coded by `e`, its least label is attained at the time `o`, the labels on `[0, a]` and on
`[b, τ]` are higher by at least `lam`, and the least of all labels, attained at the time `m`, is
lower by at least `lam`. -/
structure IsLowBlock (τ : I) (lam : ℝ) (e z : C(I, ℝ)) (a b o m : I) : Prop where
  /-- The times `a` and `b` are in this order. -/
  left_le_right : a ≤ b
  /-- The block ends before the time `τ`. -/
  right_le : b ≤ τ
  /-- The times `a` and `b` have the same height. -/
  contour_eq : e a = e b
  /-- The heights in the block are at least that of its ends. -/
  contour_le (r : I) : r ∈ Icc a b → e a ≤ e r
  /-- The time `o` is in the block. -/
  mem : o ∈ Icc a b
  /-- The least label in the block is that of `o`. -/
  label_le (r : I) : r ∈ Icc a b → z o ≤ z r
  /-- The labels before the block are high. -/
  add_le_of_le (r : I) : r ≤ a → z o + lam ≤ z r
  /-- The labels between the block and the time `τ` are high. -/
  add_le_of_mem (r : I) : r ∈ Icc b τ → z o + lam ≤ z r
  /-- The least label is that of `m`. -/
  min_le (r : I) : z m ≤ z r
  /-- The least label is low. -/
  min_add_le : z m + lam ≤ z o

/-- The time `v ∈ [b, m]` codes a point of the path of the tree from the point of `b` to the point
of `m`. -/
def IsLineTime (e : C(I, ℝ)) (b m v : I) : Prop :=
  v ∈ Icc b m ∧ ((∀ r ∈ Icc b v, e v ≤ e r) ∨ ∀ r ∈ Icc v m, e v ≤ e r)

/-- **Failures of the confluence.** For a low block and a time `y` at distance at most `r` from its
least label, the distance from `y` to the first hits from `a`, or from `b`, does not grow like the
label between the heights `q` and `h` above the least label of the block. -/
def lowBlockConfluenceFailures (τ : I) (lam q h r : ℝ) :
    Set (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)) :=
  {x | ∃ a b o m, IsLowBlock τ lam x.1 x.2.1 a b o m ∧ ∃ y s t : I, x.2.2 (y, o) ≤ r ∧
    ((s ∈ Icc a b ∧ t ∈ Icc a b ∧ IsFirstHitFrom x.2.1 a s ∧ IsFirstHitFrom x.2.1 a t) ∨
      (s ∈ Icc b m ∧ t ∈ Icc b m ∧ IsFirstHitFrom x.2.1 b s ∧ IsFirstHitFrom x.2.1 b t)) ∧
    x.2.1 o + q ≤ x.2.1 s ∧ x.2.1 s ≤ x.2.1 t ∧ x.2.1 t ≤ x.2.1 o + h ∧
    x.2.2 (y, t) ≠ x.2.2 (y, s) + (x.2.1 t - x.2.1 s)}

/-- **Failures of the avoidance of the line.** For a low block and a time `y` at distance at most
`r` from its least label, a point of the path of the tree from the block to the least label is on a
geodesic from `y` to a first hit `s` from `a`, or from `b`, whose height above the least label of
the block is between `q` and `h`. -/
def lowBlockLineFailures (τ : I) (lam q h r : ℝ) : Set (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)) :=
  {x | ∃ a b o m, IsLowBlock τ lam x.1 x.2.1 a b o m ∧ ∃ y s v : I, x.2.2 (y, o) ≤ r ∧
    ((s ∈ Icc a b ∧ IsFirstHitFrom x.2.1 a s) ∨ (s ∈ Icc b m ∧ IsFirstHitFrom x.2.1 b s)) ∧
    x.2.1 o + q ≤ x.2.1 s ∧ x.2.1 s ≤ x.2.1 o + h ∧ IsLineTime x.1 b m v ∧
    x.2.2 (y, v) + x.2.2 (v, s) ≤ x.2.2 (y, s)}

/-- **Failures of the gaps.** For a low block, a first hit `s` from `a` and a first hit `t` from
`b`, of heights at most `h` above the least label of the block: the distance between `s` and `t`
exceeds `z s - z t` by at most `r` although `t` has height at least `η`, or exceeds `z t - z s` by
at most `r` although `s` has height at least `η`. -/
def lowBlockGapFailures (τ : I) (lam η h r : ℝ) : Set (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)) :=
  {x | ∃ a b o m, IsLowBlock τ lam x.1 x.2.1 a b o m ∧ ∃ s ∈ Icc a b, ∃ t ∈ Icc b m,
    IsFirstHitFrom x.2.1 a s ∧ IsFirstHitFrom x.2.1 b t ∧
    x.2.1 s ≤ x.2.1 o + h ∧ x.2.1 t ≤ x.2.1 o + h ∧
    ((x.2.1 o + η ≤ x.2.1 t ∧ x.2.1 t + x.2.2 (s, t) ≤ x.2.1 s + r) ∨
      (x.2.1 o + η ≤ x.2.1 s ∧ x.2.1 s + x.2.2 (s, t) ≤ x.2.1 t + r))}

/-- The part of the contour of the tree `T` between the corners `α` and `β` is a **low segment**:
the two corners visit the same vertex, the rescaled times form a low block of the rescaled code, and
the least label of the part is less than that of its ends by `μ`. -/
structure IncrementTreeWithEdges.IsLowSegment {n : ℕ} (T : IncrementTreeWithEdges n) (τ : I)
    (lam : ℝ) (α β μ : ℕ) : Prop where
  /-- The corners are in this order. -/
  left_le_right : α ≤ β
  /-- The corner `β` is a corner of the contour. -/
  right_le : β ≤ 2 * n
  /-- The two corners have the same height. -/
  height_eq : (T.1.contourHeights 0).getD α 0 = (T.1.contourHeights 0).getD β 0
  /-- The heights between the two corners are at least theirs. -/
  height_le (i : ℕ) : α ≤ i → i ≤ β →
    (T.1.contourHeights 0).getD α 0 ≤ (T.1.contourHeights 0).getD i 0
  /-- The rescaled times form a low block. -/
  exists_isLowBlock : ∃ a b o m : I, ((2 * n : ℕ) : ℝ) * a = α ∧ ((2 * n : ℕ) : ℝ) * b = β ∧
    IsLowBlock τ lam T.scaledContour T.scaledLabels a b o m
  /-- The depth of the part of the contour. -/
  isDepth : IsDepth (contourSegment (cornerVertex T.1.plane) α (β - α))
    (T.1.vertexLabel ∘ Subtype.val) μ

end BrownianMap

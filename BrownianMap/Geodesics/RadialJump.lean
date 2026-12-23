/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Identification.LimitCode

/-!
# Jumps of the extremal geodesic to the point of least label

Let `e`, `z` and `D` be the contour, the labels and the distances of a limit of uniform labelled
trees. The geodesics from the time `0` to the time `m` of least label are the paths along which the
label decreases at unit speed. This file defines the times that such paths can reach before `m`, the
greatest one at each level, and a jump of the greatest path over the times of a subtree. It also
defines the relations between a limit of trees and the limit of these trees with a grafted part
removed.
-/

@[expose] public section

open Set BGW.ContinuumTrees.Coding
open scoped unitInterval

namespace BrownianMap

/-- A **radial point** is a time `y` that ends a path from the point of the time `0` along which the
label decreases at unit speed, a geodesic for `D`, and which stays before a time of least label. -/
def IsRadialPoint (z : C(I, ℝ)) (D : C(I × I, ℝ)) (y : I) : Prop :=
  z y ≤ 0 ∧ ∃ (m : I) (ω : ℝ → I), (∀ s, z m ≤ z s) ∧ ω (-z y) = y ∧
    ∀ r ∈ Icc 0 (-z y), ω r ≤ m ∧ z (ω r) = -r ∧ D (0, ω r) = r ∧
      ∀ r' ∈ Icc 0 (-z y), D (ω r, ω r') = |r - r'|

/-- The greatest radial point of label `-r`, or `0` if there is none. -/
noncomputable def greatestRadial (z : C(I, ℝ)) (D : C(I × I, ℝ)) (r : ℝ) : I :=
  sSup {y | IsRadialPoint z D y ∧ z y = -r}

/-- The time `u` is at distance at most `4 ε` from the greatest radial point of label `-(j ε)`, for
some multiple `j ε` of `ε` at most `K`. -/
def IsNearRadial (z : C(I, ℝ)) (D : C(I × I, ℝ)) (K ε : ℝ) (u : I) : Prop :=
  ∃ j : ℕ, j * ε ≤ K ∧ (∃ y, IsRadialPoint z D y ∧ z y = -(j * ε)) ∧
    D (u, greatestRadial z D (j * ε)) ≤ 4 * ε

/-- **The extremal path jumps over a subtree.** The times `a₁ < a₂`, before the only time `m`
of least label, code the same point of the tree, of negative label, and `ω` is a path from the point
of `0` to `a₁` along which the label decreases at unit speed, a geodesic for `D`, which is after
every radial point whose label is negative and greater than that of `a₁`. -/
structure IsRadialJump (e z : C(I, ℝ)) (D : C(I × I, ℝ)) (a₁ a₂ m : I) (ω : ℝ → I) :
    Prop where
  /-- The two times are different. -/
  lt : a₁ < a₂
  /-- They are before the time of least label. -/
  lt_least : a₂ < m
  /-- The label is the least at the time `m` only. -/
  label_lt (s : I) : s ≠ m → z m < z s
  /-- The two times code the same point of the tree. -/
  codingDist_eq_zero : codingDist e a₁ a₂ = 0
  /-- Their label is negative. -/
  label_neg : z a₁ < 0
  /-- The path ends at the time `a₁`. -/
  path_end : ω (-z a₁) = a₁
  /-- The path stays before `a₁`. -/
  path_le (r : ℝ) : r ∈ Icc 0 (-z a₁) → ω r ≤ a₁
  /-- The label decreases at unit speed. -/
  label_path (r : ℝ) : r ∈ Icc 0 (-z a₁) → z (ω r) = -r
  /-- The path starts at the point of the time `0`. -/
  dist_zero_path (r : ℝ) : r ∈ Icc 0 (-z a₁) → D (0, ω r) = r
  /-- The path is a geodesic. -/
  dist_path (r r' : ℝ) : r ∈ Icc 0 (-z a₁) → r' ∈ Icc 0 (-z a₁) → D (ω r, ω r') = |r - r'|
  /-- The path is after the radial points. -/
  le_path (y : I) : IsRadialPoint z D y → z a₁ < z y → z y < 0 → y ≤ ω (-z y)

/-- The time `s`, not strictly between `β₁` and `β₂`, becomes the time `t` when the times between
`β₁` and `β₂` are removed and the length is rescaled to `1`. -/
def IsTimeAfterRemoval (β₁ β₂ s t : I) : Prop :=
  (s ≤ β₁ ∧ (1 - (β₂ - β₁) : ℝ) * t = s) ∨
    (β₂ ≤ s ∧ (1 - (β₂ - β₁) : ℝ) * t = s - (β₂ - β₁))

/-- **Relations between a limit of trees and the limit without a grafted part.** The part visited
between `β₁` and `β₂` is removed from the tree coded by `e`. It contains the times `k` and `v`, and
its root is visited at the time `b` between them. What remains has labels `z₀`, distances `D₀` and
is rescaled, and the removed part was grafted at the time `u`. The rescaled distances
`λ ^ (1 / 4) D₀`, with `λ = 1 - (β₂ - β₁)`, are at most those before the removal, and equal to them
between two times `s`, `s'` with `2 z β₁ < z s + z s' - λ ^ (1 / 4) D₀`: then the labels on a
geodesic of `D₀` between them stay above the label of the root of the removed part. -/
structure IsRemoval (e z : C(I, ℝ)) (D : C(I × I, ℝ)) (k v β₁ β₂ b : I) (z₀ : C(I, ℝ))
    (D₀ : C(I × I, ℝ)) (u : I) : Prop where
  /-- The time `k` belongs to the removed part. -/
  left_mem : k ∈ Icc β₁ β₂
  /-- The time `v` belongs to the removed part. -/
  right_mem : v ∈ Icc β₁ β₂
  /-- The time `b` is between `k` and `v`. -/
  mem_uIcc : b ∈ uIcc k v
  /-- The time `b` is a visit of the root of the removed part. -/
  contour_eq : e b = e β₁
  /-- The last time of the removed part is a visit of its root. -/
  contour_eq' : e β₂ = e β₁
  /-- The contour of the removed part is above its root. -/
  contour_le (s : I) : s ∈ Icc β₁ β₂ → e β₁ ≤ e s
  /-- The removed part was grafted at the time `u`. -/
  isTimeAfterRemoval : IsTimeAfterRemoval β₁ β₂ β₁ u
  /-- The labels that remain are `1`-Lipschitz for the distances. -/
  abs_sub_le (s t : I) : |z₀ s - z₀ t| ≤ D₀ (s, t)
  /-- The labels do not change, up to the scale. -/
  label_eq (s t : I) : IsTimeAfterRemoval β₁ β₂ s t →
    (1 - (β₂ - β₁) : ℝ) ^ (1 / 4 : ℝ) * z₀ t = z s
  /-- The removal does not increase the distances. -/
  dist_le (s t s' t' : I) : IsTimeAfterRemoval β₁ β₂ s t → IsTimeAfterRemoval β₁ β₂ s' t' →
    (1 - (β₂ - β₁) : ℝ) ^ (1 / 4 : ℝ) * D₀ (t, t') ≤ D (s, s')
  /-- The removal does not change the distances that are reached above the label of the root of the
  removed part. -/
  le_dist (s t s' t' : I) : IsTimeAfterRemoval β₁ β₂ s t → IsTimeAfterRemoval β₁ β₂ s' t' →
    2 * z β₁ < z s + z s' - (1 - (β₂ - β₁) : ℝ) ^ (1 / 4 : ℝ) * D₀ (t, t') →
      D (s, s') ≤ (1 - (β₂ - β₁) : ℝ) ^ (1 / 4 : ℝ) * D₀ (t, t')

end BrownianMap

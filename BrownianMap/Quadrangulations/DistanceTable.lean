/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Quadrangulations.Interpolation
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Topology.ContinuousMap.Compact

/-!
# Heights, labels and distances of the corners of a tree

A labelled plane tree with `n` edges has the corners `0, 1, …, 2 n`. `IsDistanceTable` collects what
is used of the heights `H`, the labels `ℓ` and the distances `d` of these corners in the
quadrangulation coded by the tree. `IsDistanceTableLimit e z D` says that the functions `e`, `z`
and `D` are uniform limits of the interpolations of such tables, with scales that tend to `0`.
-/

@[expose] public section

open Filter Topology
open scoped unitInterval

namespace BrownianMap

/-- Heights `H`, labels `ℓ` and distances `d` of the corners `0, …, N` of a labelled plane tree. -/
structure IsDistanceTable (N : ℕ) (H : ℕ → ℕ) (ℓ : ℕ → ℤ) (d : ℕ → ℕ → ℕ) : Prop where
  /-- The contour starts at the root. -/
  height_zero : H 0 = 0
  /-- The contour ends at the root. -/
  height_last : H N = 0
  /-- The heights vary by one at each step. -/
  height_step (i : ℕ) : i < N → |(H (i + 1) : ℤ) - H i| = 1
  /-- The labels vary by at most one at each step. -/
  label_step (i : ℕ) : i < N → |ℓ (i + 1) - ℓ i| ≤ 1
  /-- The distance of a corner to itself is `0`. -/
  dist_self (i : ℕ) : d i i = 0
  /-- Distances are symmetric. -/
  dist_comm (i j : ℕ) : d i j = d j i
  /-- The triangle inequality. -/
  dist_triangle (i j k : ℕ) : d i k ≤ d i j + d j k
  /-- Two corners of the same vertex are at distance `0`. -/
  dist_eq_zero (i j : ℕ) : i ≤ j → j ≤ N → H i = H j → (∀ k, i ≤ k → k ≤ j → H i ≤ H k) →
    d i j = 0
  /-- Between two corners there are corners at all distances, up to one unit: a geodesic visits
  vertices of the tree, except perhaps the extra vertex. -/
  exists_between (i j r : ℕ) : i ≤ N → j ≤ N → r ≤ d i j →
    ∃ k ≤ N, d i k + d k j = d i j ∧ r ≤ d i k ∧ d i k ≤ r + 1
  /-- The labels are `1`-Lipschitz for the distance. -/
  abs_sub_le (i j : ℕ) : i ≤ N → j ≤ N → |ℓ i - ℓ j| ≤ d i j
  /-- The upper bound for the distance given by the least label between two corners, in cyclic
  order. -/
  dist_le (i j : ℕ) (m : ℤ) : i ≤ j → j ≤ N →
    ((∀ k, i ≤ k → k ≤ j → m ≤ ℓ k) ∨ ∀ k ≤ N, k ≤ i ∨ j ≤ k → m ≤ ℓ k) →
      (d i j : ℤ) ≤ ℓ i + ℓ j - 2 * m + 2
  /-- The lower bound for the distance given by a vertex on the path of the tree between two
  corners: `m` is a corner of an ancestor of the corner `i` or of the corner `j`. -/
  le_dist (i m j : ℕ) : i ≤ m → m ≤ j → j ≤ N →
    ((∀ k, i ≤ k → k ≤ m → H m ≤ H k) ∨ ∀ k, m ≤ k → k ≤ j → H m ≤ H k) →
      ℓ i + ℓ j - 2 * ℓ m ≤ d i j

/-- The functions `e`, `z` and `D` are uniform limits of the interpolations of the heights, labels
and distances of the corners of labelled plane trees, with scales that tend to `0`. -/
def IsDistanceTableLimit (e z : C(I, ℝ)) (D : C(I × I, ℝ)) : Prop :=
  ∃ (N : ℕ → ℕ) (H : ℕ → ℕ → ℕ) (ℓ : ℕ → ℕ → ℤ) (d : ℕ → ℕ → ℕ → ℕ) (a b : ℕ → ℝ),
    (∀ n, IsDistanceTable (N n) (H n) (ℓ n) (d n)) ∧ Tendsto N atTop atTop ∧
      (∀ n, 0 < a n) ∧ Tendsto a atTop (𝓝 0) ∧ (∀ n, 0 < b n) ∧ Tendsto b atTop (𝓝 0) ∧
        Tendsto (fun n => a n • interpolate (N n) fun i => (H n i : ℝ)) atTop (𝓝 e) ∧
          Tendsto (fun n => b n • interpolate (N n) fun i => (ℓ n i : ℝ)) atTop (𝓝 z) ∧
            Tendsto (fun n => b n • interpolate₂ (N n) fun i j => (d n i j : ℝ)) atTop (𝓝 D)

end BrownianMap

/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.ContinuumTrees.Coding

/-!
# Separation of geodesics by two corners

Two corners of a labelled plane tree separate the other corners into two arcs. A geodesic of the
quadrangulation between the two arcs either crosses the path of the tree between the vertices of
these two corners, or uses an edge drawn from one arc to the other. This edge passes over one of the
two corners, and the simple geodesic drawn from that corner meets the geodesic. We define this
property for the heights, labels and distances of the corners, and the corresponding property of
their limits.
-/

@[expose] public section

open Set BGW.ContinuumTrees.Coding
open scoped unitInterval

namespace BrownianMap

/-- **Separation by two corners**, for heights `H`, labels `ℓ` and distances `d` of the corners
`0, …, N`. Let `i` be a corner between `p₁` and `p₂`, let `j` be a corner that is not strictly
between them, and let their distance be less than the difference between the label of `i` and the
least label. Then there is a corner `k` on a geodesic between them such that the distance from `p₁`
to `k` is the difference of their labels, or that from `p₂` to `k` is, or `k` is a corner of a
vertex on the path of the tree from `p₁` to `p₂`. -/
def IsSeparatedTable (N : ℕ) (H : ℕ → ℕ) (ℓ : ℕ → ℤ) (d : ℕ → ℕ → ℕ) : Prop :=
  ∀ p₁ p₂ i j, p₁ ≤ i → i ≤ p₂ → p₂ ≤ N → j ≤ N → (j ≤ p₁ ∨ p₂ ≤ j) →
    (∃ u ≤ N, ℓ u + d i j < ℓ i) →
      ∃ k ≤ N, d i k + d k j = d i j ∧ ((d p₁ k : ℤ) = ℓ p₁ - ℓ k ∨ (d p₂ k : ℤ) = ℓ p₂ - ℓ k ∨
        (p₁ ≤ k ∧ k ≤ p₂ ∧
          ((∀ q, p₁ ≤ q → q ≤ k → H k ≤ H q) ∨ ∀ q, k ≤ q → q ≤ p₂ → H k ≤ H q)))

/-- **Separation by two times**, for a contour `e`, labels `z` and distances `D`: the property that
`IsSeparatedTable` gives in the limit. -/
def IsSeparated (e z : C(I, ℝ)) (D : C(I × I, ℝ)) : Prop :=
  ∀ r₁ r₂ s t : I, r₁ ≤ s → s ≤ r₂ → (t ≤ r₁ ∨ r₂ ≤ t) → (∃ u, z u + D (s, t) < z s) →
    ∃ w, D (s, w) + D (w, t) = D (s, t) ∧ (D (r₁, w) = z r₁ - z w ∨ D (r₂, w) = z r₂ - z w ∨
      (r₁ ≤ w ∧ w ≤ r₂ ∧ (e w = intervalMin e r₁ w ∨ e w = intervalMin e w r₂)))

end BrownianMap

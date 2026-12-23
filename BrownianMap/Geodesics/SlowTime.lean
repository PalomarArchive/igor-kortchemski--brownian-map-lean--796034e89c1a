/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Geodesics.LowBlock

/-!
# Points from which the distance to a geodesic varies slowly

Let `e` be the contour of a tree and `z` its labels. The first times of the labels `-r` code the
points of the simple geodesic `Γ` from the root to the point of least label. We say that a time `t`
is far from the first time `s` of a label if the contour visits, between `t` and `s`, an ancestor of
the point of `s` with a larger label. The set `slowTriples` contains the triples `(e, z, D)` for
which there are a point `Γ r` and a time, far from it on both sides, whose distance to the points of
`Γ` decreases at full speed from `Γ r` towards neither of the two neighbouring points.
-/

@[expose] public section

open Set
open scoped unitInterval

namespace BrownianMap

/-- The time `s` is the **first time** of its label: all labels before it are larger. -/
def IsFirstTime (z : C(I, ℝ)) (s : I) : Prop := ∀ p < s, z s < z p

/-- The time `s` is the **last time** of its label: all labels after it are larger. -/
def IsLastTime (z : C(I, ℝ)) (s : I) : Prop := ∀ p, s < p → z s < z p

/-- The time `t` is **far from the time `s`, at the level `x`**: between them, the contour visits an
ancestor of the point visited at `s` whose label is larger than `x`. -/
def IsFarTime (e z : C(I, ℝ)) (x : ℝ) (t s : I) : Prop :=
  ∃ q ∈ uIcc t s, (∀ p ∈ uIcc q s, e q ≤ e p) ∧ x < z q

/-- The triples `(e, z, D)` for which there is a time `t` such that the distance from `t` does not
decrease at full speed when one moves along the geodesic to the point of least label from its point
of label `-r` to its point of label `-r + x`, nor to its point of label `-r - x`: with `s`, `s₀`,
`s₁` the first times of the labels `-r`, `-r + x`, `-r - x`, one has `D (t, s) < D (t, s₀) + x` and
`D (t, s) < D (t, s₁) + x`. Moreover `s < 1 - κ`, the last time `s'` of the label `-r` is greater
than `κ`, some label is less than `-r - μ`, and `t` is far from `s` and from `s'` at the level
`-r + μ`. -/
def slowTriples (κ μ r x : ℝ) : Set (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)) :=
  {w | ∃ s s₀ s₁ s' t : I, IsFirstTime w.2.1 s ∧ w.2.1 s = -r ∧
    IsFirstTime w.2.1 s₀ ∧ w.2.1 s₀ = -r + x ∧ IsFirstTime w.2.1 s₁ ∧ w.2.1 s₁ = -r - x ∧
    IsLastTime w.2.1 s' ∧ w.2.1 s' = -r ∧ (s : ℝ) < 1 - κ ∧ κ < (s' : ℝ) ∧
    (∃ p, w.2.1 p < -r - μ) ∧ IsFarTime w.1 w.2.1 (-r + μ) t s ∧ IsFarTime w.1 w.2.1 (-r + μ) t s' ∧
    w.2.2 (t, s) < w.2.2 (t, s₀) + x ∧ w.2.2 (t, s) < w.2.2 (t, s₁) + x}

end BrownianMap

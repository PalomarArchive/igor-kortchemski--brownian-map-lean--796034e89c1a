/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.UnitInterval

/-!
# Increase times of a continuous function

A time is an increase time of a function if the function stays above its value at this time just
after or just before it.
-/

@[expose] public section

open Set
open scoped unitInterval

namespace BrownianMap

/-- The function `f` stays above its value at `t` during some interval that starts or ends at
`t`. -/
def IsIncreaseTime (f : C(I, ℝ)) (t : I) : Prop :=
  (∃ u, t < u ∧ ∀ s ∈ Icc t u, f t ≤ f s) ∨ ∃ u, u < t ∧ ∀ s ∈ Icc u t, f t ≤ f s

end BrownianMap

/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Identification.TwoMetrics
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.UnitInterval

/-!
# Simple geodesics

Geodesics between two points, and the time of a label function that the simple geodesic from a given
time visits at a given distance.
-/

@[expose] public section

open Set
open scoped unitInterval

namespace BrownianMap

/-- The path `γ`, on `[0, dist x y]`, is a geodesic from `x` to `y`. -/
def IsGeodesicBetween {M : Type*} [PseudoMetricSpace M] (x y : M) (γ : ℝ → M) : Prop :=
  IsGeodesicPath γ (dist x y) ∧ γ 0 = x ∧ γ (dist x y) = y

open scoped Classical in
/-- For `0 ≤ r ≤ z s - min z`, the first time with label `z s - r` that is met from the time `s` in
cyclic order: the first one at or after `s` if some label at or after `s` is at most `z s - r`, and
otherwise the first one at or after `0`. -/
noncomputable def simpleTime (z : C(I, ℝ)) (s : I) (r : ℝ) : I :=
  if ∃ t, s ≤ t ∧ z t ≤ z s - r then sInf {t | s ≤ t ∧ z t = z s - r}
  else sInf {t | t ≤ s ∧ z t = z s - r}

end BrownianMap

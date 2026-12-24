/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Snake.Law
public import BrownianMap.Geometry.PseudometricCode
public import Mathlib.Topology.MetricSpace.HausdorffDimension
import BrownianMap.Sphere.DimensionBounds
import BrownianMap.Sphere.Transfer
import BrownianMap.Sphere.Volume
import BrownianMap.Limits.DistanceModulus

/-!
# The Hausdorff dimension of the Brownian sphere

Almost surely, the Hausdorff dimension of the Brownian sphere is `4`. The upper bound comes from the
modulus of continuity of the distance, and the lower bound from the volume of balls.
-/

@[expose] public section

open MeasureTheory Set
open scoped unitInterval

namespace BrownianMap

/-- **The Hausdorff dimension of the Brownian sphere is `4`**, almost surely. -/
theorem ae_dimH_eq_four :
    ∀ L : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ)), IsLabelledExcursionLaw L →
      ∀ᵐ (p : C(I, ℝ) × C(I, ℝ)) ∂(L : Measure (C(I, ℝ) × C(I, ℝ))),
        dimH (univ : Set (dStarCode p.1 p.2).Quotient) = 4 := by
  intro L hL
  have hα (n : ℕ) : (4 + 1 / ((n : ℝ) + 1))⁻¹ < 1 / 4 := by
    rw [one_div 4]
    exact inv_strictAnti₀ four_pos (lt_add_of_pos_right 4 (by positivity))
  have hdist := hL.ae_of_forall_isScaledTripleLimit
    (Q := fun _ _ D => ∀ n : ℕ, ∃ K : ℝ, ∀ s t : I,
      D (s, t) ≤ K * |(s : ℝ) - t| ^ (4 + 1 / ((n : ℝ) + 1))⁻¹)
    fun π hπ => ae_all_iff.2 fun n =>
      hπ.ae_exists_dist_le_rpow (inv_pos.2 (by positivity)) (hα n)
  filter_upwards [hdist, ae_forall_exists_mass_closedBall_le L hL] with p h₁ h₂
  exact (dStarCode p.1 p.2).dimH_quotient_eq_four h₁ h₂

end BrownianMap

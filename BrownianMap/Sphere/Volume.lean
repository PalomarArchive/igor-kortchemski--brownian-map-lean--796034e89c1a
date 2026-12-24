/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Snake.Law
public import BrownianMap.Geometry.PseudometricCode
import BrownianMap.Sphere.Transfer
import BrownianMap.Limits.LabelGeodesic

/-!
# Volume of the balls of the Brownian sphere

Almost surely, the mass of the balls of radius `r` of the Brownian sphere is at most a constant
times `r ^ (4 - δ)`, for each `δ ∈ (0, 1)`.
-/

@[expose] public section

open MeasureTheory Metric Set
open scoped unitInterval

namespace BrownianMap

/-- **Volume of balls.** Almost surely, for each `δ ∈ (0, 1)`, there is a constant `C` such that
every closed ball of the Brownian sphere, of radius `r > 0`, has mass at most `C * r ^ (4 - δ)`. -/
theorem ae_forall_exists_mass_closedBall_le :
    ∀ L : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ)), IsLabelledExcursionLaw L →
      ∀ᵐ (p : C(I, ℝ) × C(I, ℝ)) ∂(L : Measure (C(I, ℝ) × C(I, ℝ))),
        ∀ δ ∈ Ioo (0 : ℝ) 1, ∃ C : ℝ, ∀ (x : (dStarCode p.1 p.2).Quotient) (r : ℝ), 0 < r →
          ((dStarCode p.1 p.2).mass : Measure (dStarCode p.1 p.2).Quotient).real
            (closedBall x r) ≤ C * r ^ (4 - δ) := by
  intro L hL
  filter_upwards [hL.ae_of_forall_isScaledTripleLimit
    (Q := fun _ _ D => ∀ δ ∈ Ioo (0 : ℝ) 1, ∃ C : ℝ, ∀ s : I, ∀ r : ℝ, 0 < r →
      volume.real {t : I | D (s, t) ≤ r} ≤ C * r ^ (4 - δ))
    fun _ hπ => hπ.ae_forall_exists_volume_le] with p hp δ hδ
  obtain ⟨C, hC⟩ := hp δ hδ
  refine ⟨C, fun x r hr => ?_⟩
  obtain ⟨s, rfl⟩ := (dStarCode p.1 p.2).proj_surjective x
  rw [PseudometricCode.real_mass_closedBall]
  exact hC s r hr

end BrownianMap

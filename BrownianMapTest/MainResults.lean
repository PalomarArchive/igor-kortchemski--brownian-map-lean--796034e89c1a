/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BrownianMap.Identification.DStarLimit
import BrownianMap.Identification.QuadrangulationLimit
import BrownianMap.Identification.TwoPointLaw
import BrownianMap.Snake.Existence

/-!
# Using the main results

Each example combines a main result of the library with Mathlib or with another main result.
-/

open BrownianMap MeasureTheory Filter Topology
open scoped unitInterval

/-- The Gromov--Hausdorff--Prokhorov limit of uniform quadrangulations, for every law of the
labelled Brownian excursion: the law whose existence the theorem states is the only one. -/
example (L : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))) (hL : IsLabelledExcursionLaw L) :
    Tendsto (fun n : ℕ => quadrangulationSpaceLaw (n + 1)) atTop (𝓝 (sphereLaw L)) := by
  obtain ⟨L', hL', h⟩ := uniformQuadrangulation_tendsto_ghp
  rwa [existsUnique_isLabelledExcursionLaw.unique hL hL']

/-- For fixed times `s` and `t`, the rescaled corner distances of a uniform labelled tree,
interpolated at `(s, t)`, converge in law to `D*(s, t)`. -/
example (L : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))) (hL : IsLabelledExcursionLaw L) (s t : I) :
    Tendsto (fun n => (codingTripleLaw n).map fun x => x.2.2 (s, t)) atTop
      (𝓝 ((L.map fun p => (p.1, p.2, (dStarCode p.1 p.2).1)).map fun x => x.2.2 (s, t))) :=
  ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ (tendsto_codingTripleLaw L hL)
    (by fun_prop)

/-- Almost surely, the distance `D*` between any two times is at most the sum of their labels above
the least label: go through a time of least label. -/
example (L : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))) (hL : IsLabelledExcursionLaw L) :
    ∀ᵐ p ∂(L : Measure (C(I, ℝ) × C(I, ℝ))), ∃ m : I, (∀ r, p.2 m ≤ p.2 r) ∧
      ∀ s t : I, dStar p.1 p.2 s t ≤ (p.2 s - p.2 m) + (p.2 t - p.2 m) := by
  filter_upwards [ae_dStar_eq_sub_of_isMin L hL] with p hp
  obtain ⟨m, -, hm⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty p.2.continuous.continuousOn
  have hm' : ∀ r, p.2 m ≤ p.2 r := fun r => hm (Set.mem_univ r)
  refine ⟨m, hm', fun s t => ?_⟩
  rw [← hp m s hm', ← hp m t hm', dStar_comm p.1 p.2 m s]
  exact dStar_triangle p.1 p.2 s m t

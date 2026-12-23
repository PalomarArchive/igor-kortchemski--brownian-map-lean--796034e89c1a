/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Quadrangulations.RootedLaw
public import BrownianMap.Snake.Law
import BrownianMap.Identification.UniformLimit
import BrownianMap.Limits.SpaceLimit
import BrownianMap.Quadrangulations.SpaceLaw
import BrownianMap.Snake.Existence

/-!
# Convergence of uniform quadrangulations to the Brownian sphere

Uniform rooted quadrangulations, with rescaled graph distances and the uniform probability measure
on their vertices, converge in law to the Brownian sphere for the Gromov--Hausdorff--Prokhorov
topology (Le Gall, *Uniqueness and universality of the Brownian map*, Theorem 1.1, for
quadrangulations, with the measures added). -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped unitInterval

namespace BrownianMap

/-- **Convergence of uniform quadrangulations.** There is a law of the labelled Brownian excursion
such that, for uniform rooted quadrangulations with `n + 1` faces, the vertex set with the graph
distance multiplied by `(9 / (8 (n + 1)))^{1/4}` and the uniform probability measure converges in
law, in the Gromov--Hausdorff--Prokhorov topology, to the Brownian sphere coded by this excursion.
This law is unique by `existsUnique_isLabelledExcursionLaw`. -/
theorem uniformQuadrangulation_tendsto_ghp :
  ∃ L : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ)), IsLabelledExcursionLaw L ∧
    Tendsto (fun n : ℕ => quadrangulationSpaceLaw (n + 1)) atTop (𝓝 (sphereLaw L)) := by
  obtain ⟨L, hL⟩ := existsUnique_isLabelledExcursionLaw.exists
  refine ⟨L, hL, ?_⟩
  simp only [quadrangulationSpaceLaw_eq_map_cornerSpace]
  exact tendsto_uniformLaw_map_cornerSpace
    (hL.tendsto_scaledTripleLaw fun _ h => h.ae_forall_eq_dStar)

end BrownianMap

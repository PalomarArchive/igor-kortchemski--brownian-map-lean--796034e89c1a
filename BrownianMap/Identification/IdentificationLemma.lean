/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import BrownianMap.Identification.ComparisonLaws

/-!
# The identification lemma

Two random continuous real-valued functions on the unit square that are almost surely ordered and
have the same law at a uniform point independent of the pair are almost surely equal. This is the
first step of the proof of Theorem 7.2 of Le Gall, *Uniqueness and universality of the Brownian
map*. -/

@[expose] public section

open MeasureTheory
open scoped unitInterval

namespace BrownianMap

/-- **Identification lemma.** Let `d` and `f` be random continuous real-valued functions on the unit
square. Suppose that almost surely `d ≤ f` everywhere, and that their values at a uniform point
independent of the pair have the same law. Then almost surely `d = f`. -/
theorem ae_eq_of_ae_le_of_map_eq :
  ∀ (μ : ProbabilityMeasure (C(I × I, ℝ) × C(I × I, ℝ))),
    (∀ᵐ p ∂(μ : Measure (C(I × I, ℝ) × C(I × I, ℝ))), ∀ q, p.1 q ≤ p.2 q) →
    ((μ : Measure (C(I × I, ℝ) × C(I × I, ℝ))).prod (volume : Measure (I × I))).map
        (fun x => x.1.1 x.2) =
      ((μ : Measure (C(I × I, ℝ) × C(I × I, ℝ))).prod (volume : Measure (I × I))).map
        (fun x => x.1.2 x.2) →
    ∀ᵐ p ∂(μ : Measure (C(I × I, ℝ) × C(I × I, ℝ))), p.1 = p.2 := by
  intro μ hle h
  have := isOpenPosMeasure_volume_unitInterval
  exact ae_eq_of_ae_le_of_map_eval_eq hle h

end BrownianMap

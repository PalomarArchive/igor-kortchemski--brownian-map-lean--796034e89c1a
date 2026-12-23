/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Geometry.ChainMeasurable
public import BGW.ContinuumTrees.StandardBrownianExcursion
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# The labelled Brownian excursion and the law of the Brownian sphere

`IsLabelledExcursionLaw L` says that `L` is the law of a pair `(e, z)` of continuous functions on
the unit interval, where `e` is the standard Brownian excursion and, given `e`, the process `z` is
centred Gaussian with covariance `min_{[s,t]} e`. The Brownian sphere coded by `(e, z)` is the
metric quotient of the unit interval by the chain pseudometric `dStar e z`, with the image of
Lebesgue measure.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory BGW.MetricMeasure BGW.ContinuumTrees
open scoped unitInterval

namespace BrownianMap

/-- The law `ν` on label paths is that of a centred Gaussian process with covariance
`min_{[s,t]} e`. -/
structure IsBrownianLabelLaw (e : C(I, ℝ)) (ν : Measure C(I, ℝ)) : Prop where
  gaussian : IsGaussianProcess (fun (t : I) (z : C(I, ℝ)) => z t) ν
  mean : ∀ t, ∫ z, z t ∂ν = 0
  covariance : ∀ s t, ∫ z, z s * z t ∂ν = Coding.intervalMin e s t

/-- `L` is the law of the standard Brownian excursion together with its Brownian labels. -/
def IsLabelledExcursionLaw (L : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))) : Prop :=
  ∃ κ : Kernel C(I, ℝ) C(I, ℝ), IsMarkovKernel κ ∧
    (L : Measure (C(I, ℝ) × C(I, ℝ))) = (StandardBrownianExcursion.law : Measure C(I, ℝ)) ⊗ₘ κ ∧
    ∀ᵐ e ∂(StandardBrownianExcursion.law : Measure C(I, ℝ)), IsBrownianLabelLaw e (κ e)

/-- The compact measured metric space coded by a tree code and a label function. -/
noncomputable def sphere (p : C(I, ℝ) × C(I, ℝ)) : MeasuredGHSpace.{0} := (dStarCode p.1 p.2).space

theorem measurable_sphere : Measurable sphere :=
  PseudometricCode.measurable_space.comp measurable_dStarCode

/-- The law of the coded space, for a law on pairs of codes. For a labelled excursion law, this is
the law of the Brownian sphere. -/
noncomputable def sphereLaw (L : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))) :
    ProbabilityMeasure MeasuredGHSpace.{0} :=
  L.map sphere

end BrownianMap

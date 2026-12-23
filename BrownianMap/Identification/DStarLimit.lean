/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Quadrangulations.LabelledTree
public import BrownianMap.Snake.Law
import BrownianMap.Identification.UniformLimit

/-!
# The limits of uniform labelled trees with their distances

A uniform labelled tree with `n ≥ 1` edges and an independent fair sign code a uniform rooted
pointed quadrangulation with `n` faces. Its rescaled contour, labels and corner distances do not
depend on the sign.

The triples are relatively compact in law. In every limit, the first two coordinates form a labelled
Brownian excursion and almost surely the third is their chain pseudometric `dStar`. The whole
sequence therefore converges in law. -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped unitInterval

namespace BrownianMap

/-- **Compactness.** Every sequence of sizes tending to infinity has a subsequence along which the
triples converge in law. -/
theorem exists_tendsto_codingTripleLaw :
  ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
    ∃ π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)),
      Tendsto (fun k => codingTripleLaw (φ (ψ k))) atTop (𝓝 π) :=
  fun _ hφ => exists_tendsto_codingTripleLaw_comp hφ

/-- **Convergence of the contour and the labels.** The rescaled contour and labels converge jointly
in law to the labelled Brownian excursion. -/
theorem tendsto_codingTripleLaw_map_code :
  ∀ L : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ)), IsLabelledExcursionLaw L →
    Tendsto (fun n => (codingTripleLaw n).map fun x => (x.1, x.2.1)) atTop (𝓝 L) :=
  fun _ hL => hL.tendsto_codingTripleLaw_map

/-- **The limit of the distances is `D*`.** In every joint subsequential limit in law `(e, z, d)` of
the rescaled contour, labels and corner distances of the uniform labelled trees with `n` edges,
almost surely `d = D*_{e,z}` on the whole square. By `exists_codingEquiv` these are the corner
distances of the uniform rooted pointed quadrangulation with `n` faces. -/
theorem quadrangulation_limit_eq_dStar :
  ∀ (φ : ℕ → ℕ), Tendsto φ atTop atTop →
    ∀ π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)),
      Tendsto (fun k => codingTripleLaw (φ k)) atTop (𝓝 π) →
        ∀ᵐ x ∂(π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))),
          ∀ s t : I, x.2.2 (s, t) = dStar x.1 x.2.1 s t :=
  fun _ hφ _ h => (isScaledTripleLimit_of_tendsto_codingTripleLaw hφ h).ae_forall_eq_dStar

/-- **Convergence in law.** The rescaled contour, labels and corner distances of a uniform labelled
tree with `n` edges converge jointly in law to `(e, z, D*_{e,z})`, where `(e, z)` is a labelled
Brownian excursion. -/
theorem tendsto_codingTripleLaw :
  ∀ L : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ)), IsLabelledExcursionLaw L →
    Tendsto codingTripleLaw atTop (𝓝 (L.map fun p => (p.1, p.2, (dStarCode p.1 p.2).1))) :=
  fun _ hL => hL.tendsto_codingTripleLaw_dStarCode

end BrownianMap

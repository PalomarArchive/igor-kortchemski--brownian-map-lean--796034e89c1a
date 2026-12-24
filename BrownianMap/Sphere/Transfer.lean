/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Identification.SphereLimit
import BrownianMap.Identification.UniformLimit

/-!
# From limits of uniform trees to the Brownian sphere

A property of almost every limit of the rescaled contour, labels and distances of uniform trees
holds for the labelled Brownian excursion with its chain pseudometric `dStar`. The mass of a ball of
a coded space is the Lebesgue measure of a set of times.
-/

@[expose] public section

open MeasureTheory Metric Set
open scoped unitInterval

namespace BrownianMap

/-- A property of the contour, the labels and the distance that holds almost surely for every limit
of the rescaled codes of uniform labelled trees holds almost surely for the labelled Brownian
excursion with its chain pseudometric. -/
theorem IsLabelledExcursionLaw.ae_of_forall_isScaledTripleLimit
    {L : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))} (hL : IsLabelledExcursionLaw L)
    {Q : C(I, ℝ) → C(I, ℝ) → C(I × I, ℝ) → Prop}
    (h : ∀ π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)), IsScaledTripleLimit π →
      ∀ᵐ x ∂(π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))), Q x.1 x.2.1 x.2.2) :
    ∀ᵐ (p : C(I, ℝ) × C(I, ℝ)) ∂(L : Measure (C(I, ℝ) × C(I, ℝ))),
      Q p.1 p.2 (dStarCode p.1 p.2).1 := by
  obtain ⟨π, hπ, _⟩ := hL.exists_isScaledTripleLimit
  have hm : Measurable fun p : C(I, ℝ) × C(I, ℝ) => (p.1, p.2, (dStarCode p.1 p.2).1) :=
    measurable_fst.prodMk (measurable_snd.prodMk
      (measurable_subtype_coe.comp measurable_dStarCode))
  have hQ := h π hπ
  rw [hπ.eq_map_dStarCode hπ.ae_forall_eq_dStar hL,
    ProbabilityMeasure.toMeasure_map] at hQ
  exact ae_of_ae_map hm.aemeasurable hQ

/-- The mass of a closed ball of the space coded by a pseudometric is the Lebesgue measure of the
times at distance at most `r` from a time that codes its centre. -/
theorem PseudometricCode.real_mass_closedBall (c : PseudometricCode) (s : I) (r : ℝ) :
    (c.mass : Measure c.Quotient).real (closedBall (c.proj s) r) =
      volume.real {t : I | c.1 (s, t) ≤ r} := by
  have h : c.proj ⁻¹' closedBall (c.proj s) r = {t : I | c.1 (s, t) ≤ r} := by
    ext t
    rw [mem_preimage, mem_closedBall, dist_comm, c.dist_proj, mem_ofPred_eq]
  rw [← h]
  exact map_measureReal_apply c.continuous_proj.measurable isClosed_closedBall.measurableSet

end BrownianMap

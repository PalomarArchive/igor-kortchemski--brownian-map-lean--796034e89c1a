/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BrownianMap.Identification.Criterion
import BrownianMap.Identification.DStarLimit
import BrownianMap.Identification.QuadrangulationLimit
import BrownianMap.Identification.TwoPointLaw
import BrownianMap.Snake.Existence
import BrownianMap.Sphere.Dimension
import BrownianMap.Sphere.Volume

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

/-- Almost surely, the Brownian sphere is uncountable: a countable set has Hausdorff dimension
`0`. -/
example (L : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))) (hL : IsLabelledExcursionLaw L) :
    ∀ᵐ (p : C(I, ℝ) × C(I, ℝ)) ∂(L : Measure (C(I, ℝ) × C(I, ℝ))),
      Uncountable (dStarCode p.1 p.2).Quotient := by
  filter_upwards [ae_dimH_eq_four L hL] with p hp
  by_contra h
  have h₀ := (Set.countable_univ_iff.2 (not_uncountable_iff.1 h)).dimH_zero
  rw [hp] at h₀
  norm_num at h₀

/-- Almost surely, no point of the Brownian sphere has positive mass. -/
example (L : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))) (hL : IsLabelledExcursionLaw L) :
    ∀ᵐ (p : C(I, ℝ) × C(I, ℝ)) ∂(L : Measure (C(I, ℝ) × C(I, ℝ))),
      ∀ x, ((dStarCode p.1 p.2).mass : Measure (dStarCode p.1 p.2).Quotient).real {x} = 0 := by
  filter_upwards [ae_forall_exists_mass_closedBall_le L hL] with p hp x
  obtain ⟨C, hC⟩ := hp (1 / 2) ⟨by norm_num, by norm_num⟩
  have h₀ : Tendsto (fun r : ℝ => C * r ^ (4 - 1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (4 - 1 / 2) (.inr (by norm_num))).tendsto
    rw [Real.zero_rpow (by norm_num)] at h
    simpa using (h.mono_left nhdsWithin_le_nhds).const_mul C
  refine le_antisymm (ge_of_tendsto h₀ ?_) measureReal_nonneg
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (measureReal_mono (Set.singleton_subset_iff.2 (Metric.mem_closedBall_self hr.le))).trans
    (hC x r hr)

/-- The hypotheses of the identification criterion are satisfied: they hold for `D*` itself. -/
example (L : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))) (hL : IsLabelledExcursionLaw L)
    {D : C(I, ℝ) × C(I, ℝ) → C(I × I, ℝ)} (hD : Measurable D)
    (hDstar : ∀ p s t, D p (s, t) = dStar p.1 p.2 s t) :
    ∀ᵐ p ∂(L : Measure (C(I, ℝ) × C(I, ℝ))), ∀ s t, D p (s, t) = dStar p.1 p.2 s t := by
  refine ae_forall_eq_dStar_of_map_eq measurable_fst.aemeasurable measurable_snd.aemeasurable
    hD.aemeasurable hL Measure.map_id (ae_of_all _ fun p s t u => ?_) (ae_of_all _ fun p s t => ?_)
    (ae_of_all _ fun p s t h => ?_) ?_
  · simpa only [hDstar] using dStar_triangle p.1 p.2 s t u
  · exact (hDstar p s t).trans_le (dStar_le_cyclicCost p.1 p.2 s t)
  · exact (hDstar p s t).trans (dStar_eq_zero_of_codingDist h p.2)
  · simpa only [← hDstar] using dStar_twoPoint_law L hL

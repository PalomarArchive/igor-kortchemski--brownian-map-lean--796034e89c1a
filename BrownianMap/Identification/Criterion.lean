/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Snake.Law
import BrownianMap.Identification.EqualityInLaw
import BrownianMap.Identification.TwoPointLaw
import BrownianMap.Identification.UniformLimit

/-!
# Identification of a random distance by the law of one distance

A random continuous function that satisfies the triangle inequality, is at most the cyclic label
cost and vanishes on the fibres of the tree is the chain pseudometric `dStar` of the labelled
Brownian excursion, if its value at two independent uniform times has the law of the label of a
uniform time minus the least label. This is an identification criterion for limits of random maps.
It proves no convergence.
-/

@[expose] public section

open MeasureTheory BGW.ContinuumTrees.Coding
open scoped unitInterval

namespace BrownianMap

/-- **Identification of `D*` by the law of one distance.** Let `(e, z)` be a labelled Brownian
excursion and let `D` be a random continuous function on the unit square, on the same probability
space. Suppose that almost surely `D` satisfies the triangle inequality, is at most the cyclic label
cost of `z`, and vanishes at two times that code the same point of the tree of `e`. Let `u, v` be
independent uniform times, the pair being independent of `(e, z, D)`. If `D (u, v)` has the law of
`z u - min z`, then almost surely `D` is the chain pseudometric `D*` of `(e, z)`. -/
theorem ae_forall_eq_dStar_of_map_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {e z : Ω → C(I, ℝ)} {D : Ω → C(I × I, ℝ)}
    (he : AEMeasurable e P) (hz : AEMeasurable z P) (hD : AEMeasurable D P)
    {L : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))} (hL : IsLabelledExcursionLaw L)
    (hlaw : P.map (fun ω => (e ω, z ω)) = (L : Measure (C(I, ℝ) × C(I, ℝ))))
    (htriangle : ∀ᵐ ω ∂P, ∀ s t u, D ω (s, u) ≤ D ω (s, t) + D ω (t, u))
    (hcost : ∀ᵐ ω ∂P, ∀ s t, D ω (s, t) ≤ cyclicCost (z ω) s t)
    (htree : ∀ᵐ ω ∂P, ∀ s t, codingDist (e ω) s t = 0 → D ω (s, t) = 0)
    (hpoint : (P.prod (volume : Measure (I × I))).map (fun x => D x.1 x.2) =
      (P.prod (volume : Measure (I × I))).map (fun x => z x.1 x.2.1 - ⨅ r, z x.1 r)) :
    ∀ᵐ ω ∂P, ∀ s t, D ω (s, t) = dStar (e ω) (z ω) s t := by
  have hez : AEMeasurable (fun ω => (e ω, z ω)) P := he.prodMk hz
  obtain ⟨K, hK, hKeq⟩ : ∃ K : C(I, ℝ) × C(I, ℝ) → C(I × I, ℝ),
      Measurable K ∧ ∀ p s t, K p (s, t) = dStar p.1 p.2 s t :=
    ⟨fun p => (dStarCode p.1 p.2).1, measurable_subtype_coe.comp measurable_dStarCode,
      fun p s t => dStarCode_apply p.1 p.2 s t⟩
  have hle : ∀ᵐ ω ∂P, ∀ x, D ω x ≤ K (e ω, z ω) x := by
    filter_upwards [htriangle, hcost, htree] with ω h₁ h₂ h₃ ⟨s, t⟩
    rw [hKeq]
    exact le_dStar (ρ := fun s t => D ω (s, t)) h₁ h₂ (fun s t hst => (h₃ s t hst).le) s t
  have hprod : (P.prod (volume : Measure (I × I))).map
      (fun x : Ω × (I × I) => ((e x.1, z x.1), x.2.1, x.2.2)) =
        (L : Measure (C(I, ℝ) × C(I, ℝ))).prod (volume : Measure (I × I)) := by
    rw [← hlaw]
    exact map_prodMk_fst_snd hez
  have hm : AEMeasurable (fun x : Ω × (I × I) => ((e x.1, z x.1), x.2.1, x.2.2))
      (P.prod (volume : Measure (I × I))) :=
    aemeasurable_prodMk_fst_snd (G := fun ω => (e ω, z ω)) hez
  have hstar := hL.map_dStar_eq_of_map_eq
    (e := fun x : Ω × (I × I) => e x.1) (z := fun x : Ω × (I × I) => z x.1)
    (u := fun x : Ω × (I × I) => x.2.1) (v := fun x : Ω × (I × I) => x.2.2) hm hprod
  have hmap : (P.prod (volume : Measure (I × I))).map (fun x => D x.1 x.2) =
      (P.prod (volume : Measure (I × I))).map (fun x => K (e x.1, z x.1) x.2) := by
    refine (hpoint.trans hstar.symm).trans
      (congrArg (fun f => (P.prod (volume : Measure (I × I))).map f) (funext fun x => ?_))
    exact (hKeq (e x.1, z x.1) x.2.1 x.2.2).symm
  filter_upwards [ae_eq_of_ae_le_of_map_prod_eq hD (hK.comp_aemeasurable hez) hle hmap]
    with ω hω s t
  rw [hω]
  exact hKeq (e ω, z ω) s t

end BrownianMap

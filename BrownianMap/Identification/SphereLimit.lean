/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Snake.LabelledExcursion
public import BrownianMap.Snake.CodeLimit
public import BrownianMap.Limits.TripleLaw
public import BrownianMap.Limits.TwoPointLaw
public import BrownianMap.Limits.LimitCode
public import BrownianMap.Identification.ChainLimit
public import BrownianMap.Geometry.ChainMeasurable
public import BrownianMap.Geometry.PseudometricCode

/-!
# Laws of the limits of uniform trees under the chain pseudometric

We identify the law of a limit of the rescaled contour, labels and distances of uniform trees with
the law of the labelled Brownian excursion equipped with the chain pseudometric `dStar`. We derive
the radial identity for `dStar`, the convergence in law of the rescaled triples, the laws of the
chain pseudometric between two independent uniform times, and its zero set.

The identification of the law of the limit, the convergence of the triples, the two-point laws and
the zero set assume that the distance of each limit is almost surely `dStar`.
-/

@[expose] public section

open MeasureTheory Filter Topology BGW.ContinuumTrees.Coding
open scoped unitInterval

namespace BrownianMap

/-- The contour and the labels of a limit of uniform trees have the law of the labelled Brownian
excursion. -/
theorem IsScaledTripleLimit.map_code_eq
    {π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))}
    (h : IsScaledTripleLimit π)
    {L : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))} (hL : IsLabelledExcursionLaw L) :
    π.map (fun x : C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ) => (x.1, x.2.1)) = L :=
  IsLabelledExcursionLaw.eq
    (IsScaledCodeLimit.isLabelledExcursionLaw h.isScaledCodeLimit) hL

/-- Every law of a labelled Brownian excursion is that of the contour and the labels of a limit of
uniform trees. -/
theorem IsLabelledExcursionLaw.exists_isScaledTripleLimit
    {L : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))} (hL : IsLabelledExcursionLaw L) :
    ∃ π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)),
      IsScaledTripleLimit π ∧
        π.map (fun x : C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ) => (x.1, x.2.1)) = L := by
  obtain ⟨_, _, π, hπ, _⟩ := BrownianMap.exists_isScaledTripleLimit (φ := id) tendsto_id
  exact ⟨π, hπ, hπ.map_code_eq hL⟩

/-- **Radial identity.** Almost surely, the distance `D*` from a time of least label to any time is
the label of this time minus the least label. -/
theorem IsLabelledExcursionLaw.ae_dStar_eq_sub
    {L : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))} (hL : IsLabelledExcursionLaw L) :
    ∀ᵐ p ∂(L : Measure (C(I, ℝ) × C(I, ℝ))), ∀ m t : I,
      (∀ r, p.2 m ≤ p.2 r) → dStar p.1 p.2 m t = p.2 t - p.2 m := by
  obtain ⟨π, hπ, hπL⟩ := hL.exists_isScaledTripleLimit
  rw [← hπL]
  have hcode : IsScaledCodeLimit
      (π.map fun x : C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ) => (x.1, x.2.1)) :=
    hπ.isScaledCodeLimit
  filter_upwards [hcode.ae_forall_eq_of_codingDist_eq_zero] with p hp m t hm
  exact dStar_eq_sub_of_isMin hp hm t

private noncomputable def sphereTripleMap (p : C(I, ℝ) × C(I, ℝ)) :
    C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ) :=
  (p.1, p.2, (dStarCode p.1 p.2).1)

private lemma measurable_sphereTripleMap : Measurable sphereTripleMap :=
  measurable_fst.prodMk (measurable_snd.prodMk
    (measurable_subtype_coe.comp measurable_dStarCode))

/-- Let the distance of a limit of uniform trees be almost surely the chain pseudometric of its
contour and labels. Then the law of the limit is the law of the labelled Brownian excursion with
its chain pseudometric. -/
theorem IsScaledTripleLimit.eq_map_dStarCode
    {π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))}
    (h : IsScaledTripleLimit π)
    (hD : ∀ᵐ x ∂(π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))),
      ∀ s t : I, x.2.2 (s, t) = dStar x.1 x.2.1 s t)
    {L : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))} (hL : IsLabelledExcursionLaw L) :
    π = L.map fun p => (p.1, p.2, (dStarCode p.1 p.2).1) := by
  apply ProbabilityMeasure.toMeasure_injective
  have hc : Measurable
      (fun x : C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ) => (x.1, x.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hae : (sphereTripleMap ∘
      (fun x : C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ) => (x.1, x.2.1)))
      =ᵐ[(π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)))] id := by
    filter_upwards [hD] with x hx
    refine Prod.ext rfl (Prod.ext rfl ?_)
    exact ContinuousMap.ext fun p => by
      change dStar x.1 x.2.1 p.1 p.2 = x.2.2 p
      exact (hx p.1 p.2).symm
  have h1 : ((π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))).map
      (fun x : C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ) => (x.1, x.2.1))).map
      sphereTripleMap = (π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))) := by
    rw [Measure.map_map measurable_sphereTripleMap hc]
    rw [Measure.map_congr hae, Measure.map_id]
  have hmap : ((π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))).map
      (fun x : C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ) => (x.1, x.2.1))) =
      (L : Measure (C(I, ℝ) × C(I, ℝ))) := by
    rw [← ProbabilityMeasure.toMeasure_map, h.map_code_eq hL]
  rw [← h1, hmap, ProbabilityMeasure.toMeasure_map]
  rfl

/-- Let the distances of the limits of uniform trees be almost surely the chain pseudometrics of
their contours and labels. Then the rescaled contour, labels and distances of uniform trees
converge in law. -/
theorem IsLabelledExcursionLaw.tendsto_scaledTripleLaw
    {L : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))} (hL : IsLabelledExcursionLaw L)
    (hD : ∀ π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)),
      IsScaledTripleLimit π →
        ∀ᵐ x ∂(π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))),
          ∀ s t : I, x.2.2 (s, t) = dStar x.1 x.2.1 s t) :
    Tendsto scaledTripleLaw atTop
      (𝓝 (L.map fun p => (p.1, p.2, (dStarCode p.1 p.2).1))) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨ψ, _, π, hπ, hlim⟩ := BrownianMap.exists_isScaledTripleLimit hns
  have hπeq : π = L.map sphereTripleMap := hπ.eq_map_dStarCode (hD π hπ) hL
  exact ⟨ψ, by rwa [hπeq] at hlim⟩

/-- The infimum of a continuous function on the unit interval depends continuously on the
function. -/
theorem continuous_iInf_eval_code :
    Continuous fun z : C(I, ℝ) => ⨅ r : I, z r := by
  have heval : Continuous fun p : C(I, ℝ) × I => p.1 p.2 := continuous_eval
  have h := isCompact_univ.continuous_sInf
    (f := fun (z : C(I, ℝ)) (r : I) => z r) heval
  have hfun : (fun z : C(I, ℝ) => sInf (z '' Set.univ)) =
      fun z : C(I, ℝ) => ⨅ r : I, z r := by
    funext z
    congr 1
    exact Set.image_univ
  rwa [hfun] at h

private lemma measurable_FD_T :
    Measurable fun x : (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)) × (I × I) =>
      x.1.2.2 (x.2.1, x.2.2) := by
  have heval : Continuous fun p : C(I × I, ℝ) × (I × I) => p.1 p.2 := continuous_eval
  have hpair : Continuous fun x : (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)) × (I × I) =>
      (x.1.2.2, (x.2.1, x.2.2)) :=
    ((continuous_snd.comp continuous_snd).comp continuous_fst).prodMk
      ((continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp continuous_snd))
  exact (heval.comp hpair).measurable

private lemma measurable_FZ_T :
    Measurable fun x : (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)) × (I × I) =>
      x.1.2.1 x.2.1 - ⨅ r, x.1.2.1 r := by
  have heval : Continuous fun p : C(I, ℝ) × I => p.1 p.2 := continuous_eval
  have hlabel : Continuous
      fun x : (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)) × (I × I) =>
      x.1.2.1 := (continuous_fst.comp continuous_snd).comp continuous_fst
  have hfirst : Continuous
      fun x : (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)) × (I × I) =>
      x.1.2.1 x.2.1 := heval.comp (hlabel.prodMk (continuous_fst.comp continuous_snd))
  have hsecond : Continuous
      fun x : (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)) × (I × I) =>
      ⨅ r, x.1.2.1 r := continuous_iInf_eval_code.comp hlabel
  exact (hfirst.sub hsecond).measurable

private lemma measurable_FD_L :
    Measurable fun x : (C(I, ℝ) × C(I, ℝ)) × (I × I) =>
      dStar x.1.1 x.1.2 x.2.1 x.2.2 :=
  measurable_dStar_joint

private lemma measurable_FZ_L :
    Measurable fun x : (C(I, ℝ) × C(I, ℝ)) × (I × I) =>
      x.1.2 x.2.1 - ⨅ r, x.1.2 r := by
  have heval : Continuous fun p : C(I, ℝ) × I => p.1 p.2 := continuous_eval
  have hlabel : Continuous fun x : (C(I, ℝ) × C(I, ℝ)) × (I × I) => x.1.2 :=
    continuous_snd.comp continuous_fst
  have hfirst : Continuous fun x : (C(I, ℝ) × C(I, ℝ)) × (I × I) =>
      x.1.2 x.2.1 := heval.comp (hlabel.prodMk (continuous_fst.comp continuous_snd))
  have hsecond : Continuous fun x : (C(I, ℝ) × C(I, ℝ)) × (I × I) =>
      ⨅ r, x.1.2 r := continuous_iInf_eval_code.comp hlabel
  exact (hfirst.sub hsecond).measurable

private noncomputable def tripleProdMap : (C(I, ℝ) × C(I, ℝ)) × (I × I) →
    (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)) × (I × I) :=
  fun x => (sphereTripleMap x.1, x.2)

private lemma measurable_tripleProdMap : Measurable tripleProdMap :=
  (measurable_sphereTripleMap.comp measurable_fst).prodMk measurable_snd

private lemma prod_map_sphereTripleMap
    (L : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))) :
    (((L.map sphereTripleMap :
        ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))) :
        Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))).prod
        (volume : Measure (I × I))) =
      ((L : Measure (C(I, ℝ) × C(I, ℝ))).prod (volume : Measure (I × I))).map
        tripleProdMap := by
  have h := Measure.map_prod_map (L : Measure (C(I, ℝ) × C(I, ℝ)))
    (volume : Measure (I × I)) measurable_sphereTripleMap measurable_id
  rw [Measure.map_id] at h
  have hfun : Prod.map sphereTripleMap id = tripleProdMap := by
    funext x
    rfl
  rw [hfun] at h
  simpa using h

private lemma measurable_neg_iInf :
    Measurable fun x : C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ) => -⨅ r, x.2.1 r :=
  (continuous_iInf_eval_code.comp (continuous_fst.comp continuous_snd)).neg.measurable

/-- Let the distances of the limits of uniform trees be almost surely the chain pseudometrics of
their contours and labels. Then the chain pseudometric between two independent uniform times has the
law of the label of a uniform time minus the least label. -/
theorem IsLabelledExcursionLaw.map_dStar_eq
    {L : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))} (hL : IsLabelledExcursionLaw L)
    (hD : ∀ π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)),
      IsScaledTripleLimit π →
        ∀ᵐ x ∂(π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))),
          ∀ s t : I, x.2.2 (s, t) = dStar x.1 x.2.1 s t) :
    ((L : Measure (C(I, ℝ) × C(I, ℝ))).prod (volume : Measure (I × I))).map
        (fun x => dStar x.1.1 x.1.2 x.2.1 x.2.2) =
      ((L : Measure (C(I, ℝ) × C(I, ℝ))).prod (volume : Measure (I × I))).map
        (fun x => x.1.2 x.2.1 - ⨅ r, x.1.2 r) := by
  obtain ⟨π, hπ, _⟩ := hL.exists_isScaledTripleLimit
  have hπeq : π = L.map sphereTripleMap := hπ.eq_map_dStarCode (hD π hπ) hL
  have hprod := prod_map_sphereTripleMap L
  have hleft : (((π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))).prod
        (volume : Measure (I × I))).map
        (fun x : (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)) × (I × I) =>
          x.1.2.2 (x.2.1, x.2.2))) =
      ((L : Measure (C(I, ℝ) × C(I, ℝ))).prod (volume : Measure (I × I))).map
        (fun x => dStar x.1.1 x.1.2 x.2.1 x.2.2) := by
    rw [hπeq, hprod, Measure.map_map measurable_FD_T measurable_tripleProdMap]
    congr 1
  have hright : (((π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))).prod
        (volume : Measure (I × I))).map
        (fun x : (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)) × (I × I) =>
          x.1.2.1 x.2.1 - ⨅ r, x.1.2.1 r)) =
      ((L : Measure (C(I, ℝ) × C(I, ℝ))).prod (volume : Measure (I × I))).map
        (fun x => x.1.2 x.2.1 - ⨅ r, x.1.2 r) := by
    rw [hπeq, hprod, Measure.map_map measurable_FZ_T measurable_tripleProdMap]
    congr 1
  rw [← hleft, ← hright]
  exact hπ.map_dist_eq

/-- Let the distances of the limits of uniform trees be almost surely the chain pseudometrics of
their contours and labels. Then the chain pseudometric between two independent uniform times has the
law of the opposite of the least label. -/
theorem IsLabelledExcursionLaw.map_dStar_eq_neg_iInf
    {L : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))} (hL : IsLabelledExcursionLaw L)
    (hD : ∀ π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)),
      IsScaledTripleLimit π →
        ∀ᵐ x ∂(π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))),
          ∀ s t : I, x.2.2 (s, t) = dStar x.1 x.2.1 s t) :
    ((L : Measure (C(I, ℝ) × C(I, ℝ))).prod (volume : Measure (I × I))).map
        (fun x => dStar x.1.1 x.1.2 x.2.1 x.2.2) =
      (L : Measure (C(I, ℝ) × C(I, ℝ))).map (fun p => -⨅ r, p.2 r) := by
  obtain ⟨π, hπ, _⟩ := hL.exists_isScaledTripleLimit
  have hπeq : π = L.map sphereTripleMap := hπ.eq_map_dStarCode (hD π hπ) hL
  have hleft : (((π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))).prod
        (volume : Measure (I × I))).map
        (fun x : (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)) × (I × I) =>
          x.1.2.2 (x.2.1, x.2.2))) =
      ((L : Measure (C(I, ℝ) × C(I, ℝ))).prod (volume : Measure (I × I))).map
        (fun x => dStar x.1.1 x.1.2 x.2.1 x.2.2) := by
    rw [hπeq, prod_map_sphereTripleMap L,
      Measure.map_map measurable_FD_T measurable_tripleProdMap]
    congr 1
  rw [← hleft, hπ.map_dist_eq, hπ.map_label_sub_iInf_eq]
  have h4 : (π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))).map
        (fun x => -⨅ r, x.2.1 r) =
      ((L.map sphereTripleMap :
          ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))) :
        Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))).map
        (fun x => -⨅ r, x.2.1 r) := by
    rw [hπeq]
  rw [h4, ProbabilityMeasure.toMeasure_map,
    Measure.map_map measurable_neg_iInf measurable_sphereTripleMap]
  rfl

/-- Let the distances of the limits of uniform trees be almost surely the chain pseudometrics of
their contours and labels. Then almost surely, two times are at zero distance if and only if some
times that code the same two points of the tree have zero cyclic label cost. -/
theorem IsLabelledExcursionLaw.ae_dStar_eq_zero_iff
    {L : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))} (hL : IsLabelledExcursionLaw L)
    (hD : ∀ π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)),
      IsScaledTripleLimit π →
        ∀ᵐ x ∂(π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))),
          ∀ s t : I, x.2.2 (s, t) = dStar x.1 x.2.1 s t) :
    ∀ᵐ p ∂(L : Measure (C(I, ℝ) × C(I, ℝ))), ∀ s t : I,
      dStar p.1 p.2 s t = 0 ↔
        ∃ s' t', codingDist p.1 s s' = 0 ∧ codingDist p.1 t t' = 0 ∧
          cyclicCost p.2 s' t' = 0 := by
  obtain ⟨π, hπ, _⟩ := hL.exists_isScaledTripleLimit
  have hπeq : π = L.map sphereTripleMap := hπ.eq_map_dStarCode (hD π hπ) hL
  have hπae := hπ.ae_eq_zero_iff
  have hmap : (π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))) =
      (L : Measure (C(I, ℝ) × C(I, ℝ))).map sphereTripleMap := by
    rw [hπeq, ProbabilityMeasure.toMeasure_map]
  rw [hmap] at hπae
  have hLae := MeasureTheory.ae_of_ae_map measurable_sphereTripleMap.aemeasurable hπae
  filter_upwards [hLae] with p hp s t
  simpa [sphereTripleMap, dStarCode_apply] using hp s t

end BrownianMap

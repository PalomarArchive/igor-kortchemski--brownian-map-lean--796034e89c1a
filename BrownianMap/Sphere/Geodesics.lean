/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Snake.Law
public import BrownianMap.Geometry.PseudometricCode
public import BrownianMap.Geometry.SimpleGeodesic
import BrownianMap.Sphere.Transfer
import BrownianMap.Sphere.UniqueGeodesic
import BrownianMap.Sphere.SimpleGeodesicPath
import BrownianMap.Geometry.GeodesicQuotient
import BrownianMap.Geodesics.UniformSlowCount
import BrownianMap.Geodesics.RadialUnique

/-!
# Geodesics of the Brownian sphere

Almost surely, the Brownian sphere is a geodesic space, two typical points are joined by one
geodesic, and the geodesics to the point of least label are the simple geodesics.
-/

@[expose] public section

open MeasureTheory Set
open scoped unitInterval

namespace BrownianMap

/-- **The Brownian sphere is a geodesic space**, almost surely. -/
theorem ae_hasGeodesics :
    ∀ L : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ)), IsLabelledExcursionLaw L →
      ∀ᵐ (p : C(I, ℝ) × C(I, ℝ)) ∂(L : Measure (C(I, ℝ) × C(I, ℝ))),
        HasGeodesics (dStarCode p.1 p.2).Quotient := by
  intro L hL
  filter_upwards [hL.ae_of_forall_isScaledTripleLimit (Q := IsLimitCode)
    fun _ hπ => hπ.ae_isLimitCode] with p hp
  exact hp.hasGeodesics

/-- **Two typical points are joined by one geodesic.** Almost surely, for almost all pairs of points
of the Brownian sphere, for the product of the mass measure with itself, there is one and only one
geodesic from the first point to the second. -/
theorem ae_ae_exists_unique_geodesic :
    ∀ L : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ)), IsLabelledExcursionLaw L →
      ∀ᵐ (p : C(I, ℝ) × C(I, ℝ)) ∂(L : Measure (C(I, ℝ) × C(I, ℝ))),
        ∀ᵐ (q : (dStarCode p.1 p.2).Quotient × (dStarCode p.1 p.2).Quotient)
            ∂(((dStarCode p.1 p.2).mass : Measure (dStarCode p.1 p.2).Quotient).prod
              ((dStarCode p.1 p.2).mass : Measure (dStarCode p.1 p.2).Quotient)),
          ∃ γ, IsGeodesicBetween q.1 q.2 γ ∧
            ∀ γ', IsGeodesicBetween q.1 q.2 γ' → EqOn γ' γ (Icc 0 (dist q.1 q.2)) := by
  intro L hL
  filter_upwards [ae_hasGeodesics L hL, hL.ae_of_forall_isScaledTripleLimit
    (Q := fun _ _ D => ∀ᵐ p ∂(volume : Measure (I × I)), ∀ v w : I, D (p.1, v) = D (p.1, w) →
      D (p.1, v) + D (v, p.2) = D p → D (p.1, w) + D (w, p.2) = D p → D (v, w) = 0)
    fun _ hπ => hπ.ae_ae_eq_zero_of_add_eq] with p h₁ h₂
  exact (dStarCode p.1 p.2).ae_exists_unique_geodesic h₁ h₂

/-- **All geodesics to the point of least label are simple.** Almost surely, if the label is least
at the time `m`, the geodesics of the Brownian sphere from a point `x` to the point of `m` are the
simple geodesics from the times `s` that code `x`. At distance `r` from `x`, the one from `s` is at
the point of the first time at or after `s`, in cyclic order, with label `z s - r`. -/
theorem ae_isGeodesicBetween_iff_simpleTime :
    ∀ L : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ)), IsLabelledExcursionLaw L →
      ∀ᵐ (p : C(I, ℝ) × C(I, ℝ)) ∂(L : Measure (C(I, ℝ) × C(I, ℝ))),
        ∀ m : I, (∀ t, p.2 m ≤ p.2 t) →
          ∀ (x : (dStarCode p.1 p.2).Quotient) (γ : ℝ → (dStarCode p.1 p.2).Quotient),
            IsGeodesicBetween x ((dStarCode p.1 p.2).proj m) γ ↔
              ∃ s, (dStarCode p.1 p.2).proj s = x ∧
                ∀ r ∈ Icc 0 (dist x ((dStarCode p.1 p.2).proj m)),
                  γ r = (dStarCode p.1 p.2).proj (simpleTime p.2 s r) := by
  intro L hL
  open BGW.ContinuumTrees.Coding in
  have h := hL.ae_of_forall_isScaledTripleLimit
    (Q := fun e z D => IsLimitCode e z D ∧ ∃ m ∈ Ioo (0 : I) 1, (∀ s, s ≠ m → z m < z s) ∧
      ∃ z' : C(I, ℝ), (∀ s, z' s = z (circularShift m s) - z m) ∧ ∀ (s : I) (ω : ℝ → I),
        IsRadialGeodesic z' (fun s t => D (circularShift m s, circularShift m t)) s ω →
          ∃ s', D (circularShift m s, circularShift m s') = 0 ∧ ∀ t ∈ Icc 0 (z' s),
            D (circularShift m (ω t), circularShift m (ancestorTime z' s' t)) = 0)
    fun π hπ => by
      filter_upwards [hπ.ae_isLimitCode, hπ.ae_forall_isRadialGeodesic_eq,
        hπ.ae_rerootTriple_apply] with x h₁ h₂ h₃
      obtain ⟨m, hm, hmin, _, hgeo⟩ := h₂
      refine ⟨h₁, m, hm, hmin, (rerootTriple m x).2.1, fun s => (h₃ m s s).2.1, fun s ω hω => ?_⟩
      have hD : (fun s t => (rerootTriple m x).2.2 (s, t)) =
          fun s t => x.2.2 (circularShift m s, circularShift m t) :=
        funext fun s => funext fun t => (h₃ m s t).2.2
      obtain ⟨s', hs', hω'⟩ := hgeo s ω (hD ▸ hω)
      exact ⟨s', (h₃ m s s').2.2 ▸ hs', fun t ht => (h₃ m _ _).2.2 ▸ hω' t ht⟩
  filter_upwards [h, hL.ae_dStar_eq_sub] with p hp hrad m' hm'
  obtain ⟨hcode, m, hm, hmin, z', hz', hclass⟩ := hp
  have hmm : m' = m := by
    by_contra hne
    exact (hm' m).not_gt (hmin m' hne)
  subst hmm
  exact (dStarCode p.1 p.2).isGeodesicBetween_iff_simpleTime hm.2 hcode.label_zero_eq_label_one
    (fun s t => (dStarCode_apply p.1 p.2 s t).trans_le (dStar_le_cyclicCost p.1 p.2 s t))
    hcode.abs_sub_le (fun t => (dStarCode_apply p.1 p.2 m' t).trans (hrad m' t hm')) hz' hclass

end BrownianMap

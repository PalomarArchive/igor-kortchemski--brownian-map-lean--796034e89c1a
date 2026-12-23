/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Geometry.ChainDistance
public import BrownianMap.Limits.PositiveLimit

/-!
# The limit distance against the chain pseudometric

For a limit code `(e, z, D)`, the limit distance `D` is bounded above by the chain pseudometric
`dStar e z` built from the contour `e` and the labels `z`. Almost surely in a limit of rescaled
uniform trees, two times are at distance zero exactly when some times coding the same two points
of the tree have zero cyclic label cost.
-/

@[expose] public section

open Filter MeasureTheory Set Topology BGW.ContinuumTrees.Coding
open scoped unitInterval

namespace BrownianMap

/-- The chain pseudometric is a pseudodistance. -/
theorem isPseudoDist_dStar (e z : C(I, ℝ)) : IsPseudoDist (dStar e z) where
  self := dStar_self e z
  symm := dStar_comm e z
  triangle := dStar_triangle e z

/-- The upper bound for the chain pseudometric given by the least label on one of the two arcs
between two times. -/
theorem dStar_le_add_sub (e z : C(I, ℝ)) {s t : I} {a : ℝ} (hst : s ≤ t)
    (ha : (∀ r, s ≤ r → r ≤ t → a ≤ z r) ∨ ∀ r, r ≤ s ∨ t ≤ r → a ≤ z r) :
    dStar e z s t ≤ z s + z t - 2 * a := by
  have hmin : a ≤ cyclicMin z s t := by
    rw [le_cyclicMin_iff, min_eq_left hst, max_eq_right hst]
    exact ha
  calc
    dStar e z s t ≤ cyclicCost z s t := dStar_le_cyclicCost e z s t
    _ = z s + z t - 2 * cyclicMin z s t := rfl
    _ ≤ z s + z t - 2 * a := by linarith

/-- The labels of a limit code are constant on the points of the tree. -/
theorem IsLimitCode.label_eq {e z : C(I, ℝ)} {D : C(I × I, ℝ)} (h : IsLimitCode e z D)
    {s t : I} (hst : codingDist e s t = 0) : z s = z t := by
  have hD : D (s, t) = 0 := h.eq_zero_of_codingDist s t hst
  have hle := h.abs_sub_le s t
  rw [hD] at hle
  have h0 : |z s - z t| = 0 := le_antisymm hle (abs_nonneg _)
  exact sub_eq_zero.mp (abs_eq_zero.mp h0)

/-- The distance of a limit code is at most the chain pseudometric. -/
theorem IsLimitCode.le_dStar {e z : C(I, ℝ)} {D : C(I × I, ℝ)} (h : IsLimitCode e z D)
    (s t : I) : D (s, t) ≤ dStar e z s t := by
  have hcost : ∀ s t : I, D (s, t) ≤ cyclicCost z s t := by
    have hle_of_le : ∀ s t : I, s ≤ t → D (s, t) ≤ cyclicCost z s t := by
      intro s t hst
      have hmin : (∀ r, s ≤ r → r ≤ t → cyclicMin z s t ≤ z r) ∨
          ∀ r, r ≤ s ∨ t ≤ r → cyclicMin z s t ≤ z r := by
        have h' := le_cyclicMin_iff.1 (le_refl (cyclicMin z s t))
        rw [min_eq_left hst, max_eq_right hst] at h'
        exact h'
      simpa [cyclicCost] using h.le_add_sub s t (cyclicMin z s t) hst hmin
    intro s t
    rcases le_total s t with hst | hts
    · exact hle_of_le s t hst
    · rw [h.isPseudoDist.symm s t, cyclicCost_comm z s t]
      exact hle_of_le t s hts
  exact BrownianMap.le_dStar (ρ := fun s t => D (s, t))
    (fun s t u => h.isPseudoDist.triangle s t u) hcost
    (fun s t hst => by rw [h.eq_zero_of_codingDist s t hst]) s t

/-- **The zero set of the limit distance.** Almost surely, in a limit of the rescaled contour,
labels and distances of uniform trees, two times are at distance zero if and only if some times
that code the same two points of the tree have zero cyclic label cost. -/
theorem IsScaledTripleLimit.ae_eq_zero_iff
    {π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))}
    (h : IsScaledTripleLimit π) :
    ∀ᵐ x ∂(π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))),
      ∀ s t : I, x.2.2 (s, t) = 0 ↔ ∃ s' t',
        codingDist x.1 s s' = 0 ∧ codingDist x.1 t t' = 0 ∧
          cyclicCost x.2.1 s' t' = 0 := by
  filter_upwards [h.ae_isLimitCode, h.ae_exists_forall_volume_le] with x hL hvol
  obtain ⟨C, hC⟩ := hvol
  have hV : ∀ s : I, ∃ C : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      volume.real {t : I | x.2.2 (s, t) ≤ ε} ≤ C * ε ^ (7 / 2 : ℝ) := by
    intro s
    exact ⟨C, by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact hC s ε hε⟩
  intro s t
  constructor
  · intro hD
    by_cases hcd : codingDist x.1 s t = 0
    · exact ⟨t, t, hcd, codingDist_self x.1 t, cyclicCost_self x.2.1 t⟩
    · obtain ⟨-, -, harc⟩ := hL.leaf_and_forall_le_of_eq_zero hV hD hcd
      have hzst : x.2.1 s = x.2.1 t := by
        have hle := hL.abs_sub_le s t
        rw [hD] at hle
        have h0 : |x.2.1 s - x.2.1 t| = 0 := le_antisymm hle (abs_nonneg _)
        exact sub_eq_zero.mp (abs_eq_zero.mp h0)
      have hmin : x.2.1 s ≤ cyclicMin x.2.1 s t := by
        apply le_cyclicMin_iff.2
        rcases harc with harc | harc
        · left
          intro r hr₁ hr₂
          apply harc r
          rw [Set.mem_uIcc]
          rcases le_total s t with hst | hts
          · exact Or.inl ⟨by simpa [min_eq_left hst] using hr₁,
              by simpa [max_eq_right hst] using hr₂⟩
          · exact Or.inr ⟨by simpa [min_eq_right hts] using hr₁,
              by simpa [max_eq_left hts] using hr₂⟩
        · right
          intro r hr
          apply harc r
          simpa only [Set.mem_Ioo, not_and_or, not_lt] using hr
      have hKle : cyclicCost x.2.1 s t ≤ 0 := by
        unfold cyclicCost
        linarith
      exact ⟨s, t, codingDist_self x.1 s, codingDist_self x.1 t,
        le_antisymm hKle (cyclicCost_nonneg x.2.1 s t)⟩
  · rintro ⟨s', t', hs', ht', hK⟩
    have hDss' : x.2.2 (s, s') = 0 := hL.eq_zero_of_codingDist s s' hs'
    have hDtt' : x.2.2 (t, t') = 0 := hL.eq_zero_of_codingDist t t' ht'
    have hDs't' : x.2.2 (s', t') ≤ 0 := by
      refine (IsLimitCode.le_dStar hL s' t').trans ?_
      exact (dStar_le_cyclicCost x.1 x.2.1 s' t').trans_eq hK
    have htri1 := hL.isPseudoDist.triangle s s' t
    have htri2 := hL.isPseudoDist.triangle s' t' t
    have ht't : x.2.2 (t', t) = 0 := by
      rw [hL.isPseudoDist.symm t' t]
      exact hDtt'
    have hle0 : x.2.2 (s, t) ≤ 0 := by
      linarith
    have hnonneg : 0 ≤ x.2.2 (s, t) :=
      (abs_nonneg (x.2.1 s - x.2.1 t)).trans (hL.abs_sub_le s t)
    exact le_antisymm hle0 hnonneg

end BrownianMap

/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Geometry.GeodesicSpace
public import BrownianMap.Geometry.PseudometricCode
public import BrownianMap.Identification.LimitCode

/-!
# The space coded by a limit code

The distance of a limit code is a pseudometric on the unit interval. We show that the compact metric
space that it codes is geodesic, and that the first times of the labels give geodesic paths from
the root towards the point of least label.
-/

@[expose] public section

open Set
open scoped unitInterval

namespace BrownianMap

variable {e z : C(I, ℝ)} {D : C(I × I, ℝ)}

/-- The distance of a limit code is a pseudometric on the unit interval. -/
theorem IsLimitCode.isPseudometricCode (h : IsLimitCode e z D) : IsPseudometricCode D :=
  ⟨h.isPseudoDist.self, h.isPseudoDist.symm, h.isPseudoDist.triangle⟩

/-- **The space coded by a limit code is geodesic.** -/
theorem IsLimitCode.hasGeodesics (h : IsLimitCode e z D) :
    HasGeodesics (PseudometricCode.Quotient ⟨D, h.isPseudometricCode⟩) := by
  refine hasGeodesics_of_exists_between fun x y r hr => ?_
  obtain ⟨s, rfl⟩ := PseudometricCode.proj_surjective _ x
  obtain ⟨t, rfl⟩ := PseudometricCode.proj_surjective _ y
  rw [PseudometricCode.dist_proj] at hr ⊢
  obtain ⟨m, hsm, hmt⟩ := h.exists_between s t r hr.1 hr.2
  exact ⟨PseudometricCode.proj _ m, hsm, hmt⟩

/-- The simple geodesic towards the point of least label, in the space coded by a limit code: if
`τ r` is the first time with label `-r` for all `0 ≤ r ≤ Δ`, the points of the times `τ r` form a
geodesic path of length `Δ` from the root. -/
theorem IsLimitCode.isGeodesicPath (h : IsLimitCode e z D) {τ : ℝ → I} {Δ : ℝ}
    (hτ : ∀ r ∈ Icc 0 Δ, (∀ p < τ r, z (τ r) < z p) ∧ z (τ r) = -r) :
    IsGeodesicPath (fun r => PseudometricCode.proj ⟨D, h.isPseudometricCode⟩ (τ r)) Δ := by
  have key : ∀ r ∈ Icc 0 Δ, ∀ r' ∈ Icc 0 Δ, r ≤ r' → D (τ r, τ r') = r' - r := by
    intro r hr r' hr' hle
    obtain ⟨-, hzr⟩ := hτ r hr
    obtain ⟨hlt', hzr'⟩ := hτ r' hr'
    have hττ : τ r ≤ τ r' := by
      by_contra hcon
      have := (hτ r hr).1 _ (not_le.1 hcon)
      linarith
    refine le_antisymm ?_ ?_
    · have := h.le_add_sub (τ r) (τ r') (-r') hττ (Or.inl fun p _ hp => ?_)
      · linarith
      · rcases hp.lt_or_eq with hp | rfl
        · exact hzr' ▸ (hlt' p hp).le
        · exact hzr'.ge
    · have := (le_abs_self _).trans (h.abs_sub_le (τ r) (τ r'))
      linarith
  intro r hr r' hr'
  change D (τ r, τ r') = |r - r'|
  rcases le_total r r' with hle | hle
  · rw [key r hr r' hr' hle, abs_of_nonpos (sub_nonpos.2 hle), neg_sub]
  · rw [show D (τ r, τ r') = D (τ r', τ r) from h.isPseudoDist.symm _ _, key r' hr' r hr hle,
      abs_of_nonneg (sub_nonneg.2 hle)]

/-- A dense sequence of times gives a dense sequence of points. -/
theorem PseudometricCode.denseRange_proj_comp (c : PseudometricCode) {w : ℕ → I}
    (hw : DenseRange w) : DenseRange fun n => c.proj (w n) :=
  c.proj_surjective.denseRange.comp hw c.continuous_proj

end BrownianMap

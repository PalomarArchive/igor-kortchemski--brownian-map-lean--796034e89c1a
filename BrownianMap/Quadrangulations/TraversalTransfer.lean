/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Quadrangulations.SameContour

/-!
# The traversal property of two contours with the same pattern

The traversal property depends only on the pattern of the visits and on the labels up to a constant.
Two parts of contours that visit the same vertices in the same order have the same pattern.
-/

@[expose] public section

namespace BrownianMap

variable {V V' : Type*}

namespace IsSameContour

variable {c : ℕ → V} {ℓ : V → ℤ} {c' : ℕ → V'} {ℓ' : V' → ℤ} {N : ℕ} {x : ℤ}

/-- The traversal property from the right is the same for the two contours. -/
theorem isRightTraversal_iff (hs : IsSameContour c ℓ c' ℓ' N x)
    (h : IsLabelledContour c N ℓ) (h' : IsLabelledContour c' N ℓ') {μ Q B δ : ℕ} :
    IsRightTraversal c' N ℓ' μ Q B δ ↔ IsRightTraversal c N ℓ μ Q B δ := by
  simp only [IsRightTraversal, dist_cutRight_cutLeft hs h h']

/-- The traversal property from the left is the same for the two contours. -/
theorem isLeftTraversal_iff (hs : IsSameContour c ℓ c' ℓ' N x)
    (h : IsLabelledContour c N ℓ) (h' : IsLabelledContour c' N ℓ') {μ Q B δ : ℕ} :
    IsLeftTraversal c' N ℓ' μ Q B δ ↔ IsLeftTraversal c N ℓ μ Q B δ := by
  simp only [IsLeftTraversal, SimpleGraph.dist_comm (u := cutLeft _ _ _ _),
    dist_cutRight_cutLeft hs h h']

end IsSameContour

/-- Two parts of contours that visit the same vertices in the same order have the same pattern. -/
theorem isSameContour_contourSegment {c c' : ℕ → V} (ℓ : V → ℤ) {a a' M : ℕ}
    (h : ∀ p ≤ M, c' (a' + p) = c (a + p)) :
    IsSameContour (contourSegment c a M) (ℓ ∘ Subtype.val) (contourSegment c' a' M)
      (ℓ ∘ Subtype.val) M 0 where
  eq_iff p q hp hq := by
    simp only [Subtype.ext_iff, coe_contourSegment _ _ hp, coe_contourSegment _ _ hq, h p hp,
      h q hq]
  label_eq p hp := by
    simp only [Function.comp_apply, coe_contourSegment _ _ hp, h p hp, add_zero]

end BrownianMap

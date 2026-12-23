/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Quadrangulations.ContourBlock

/-!
# The part of a contour between two visits of a vertex

The part of a labelled contour between two visits of the same vertex is a block of this contour, and
a labelled contour.
-/

@[expose] public section

namespace BrownianMap

variable {V : Type*} {c : ℕ → V} {N : ℕ} {ℓ : V → ℤ}

/-- The contour `c` read from the position `a` to the position `a + M`, as a sequence of elements of
the set of the vertices visited between these positions. -/
def contourSegment (c : ℕ → V) (a M p : ℕ) : {v : V // ∃ q ≤ M, c (a + q) = v} :=
  ⟨c (a + min p M), min p M, min_le_right p M, rfl⟩

theorem coe_contourSegment (c : ℕ → V) (a : ℕ) {M p : ℕ} (hp : p ≤ M) :
    (contourSegment c a M p : V) = c (a + p) := by
  simp only [contourSegment, min_eq_left hp]

namespace IsLabelledContour

/-- The part of a labelled contour between two visits of the same vertex is a block. -/
theorem isContourBlock_contourSegment (h : IsLabelledContour c N ℓ) {a M : ℕ} (hN : a + M ≤ N)
    (ha : c a = c (a + M)) : IsContourBlock c N (contourSegment c a M) M a Subtype.val where
  add_le := hN
  apply_add p hp := (coe_contourSegment c a hp).symm
  injective := Subtype.val_injective
  lt_of_apply_eq := by
    rintro ⟨v, q, hq, rfl⟩ p hw hp hpv
    replace hpv : c p = c (a + q) := hpv
    have hne : c (a + q) ≠ c a := fun hv => hw <| Subtype.ext <| by
      rw [coe_contourSegment c a (Nat.zero_le M)]
      exact hv
    have hq0 : q ≠ 0 := fun hq0 => hne (by rw [hq0, add_zero])
    have hqM : q ≠ M := fun hqM => hne (by rw [hqM, ha])
    have hpa : p ≠ a := fun hpa => hne (hpv.symm.trans (by rw [hpa]))
    have hpM : p ≠ a + M := fun hpM => hne (hpv.symm.trans (by rw [hpM, ha]))
    constructor
    · by_contra hlt
      exact hne (hpv.symm.trans (h.eq_of_lt p (a + q) a (a + M) (by omega) (by omega) (by omega) hN
        hpv ha))
    · by_contra hlt
      exact hne (h.eq_of_lt a (a + M) (a + q) p (by omega) (by omega) (by omega) hp ha
        hpv.symm).symm

/-- The part of a labelled contour between two visits of the same vertex is a labelled contour. -/
theorem isLabelledContour_contourSegment (h : IsLabelledContour c N ℓ) {a M : ℕ} (hN : a + M ≤ N)
    (ha : c a = c (a + M)) :
    IsLabelledContour (contourSegment c a M) M (ℓ ∘ Subtype.val) where
  last := Subtype.ext <| by
    rw [coe_contourSegment c a le_rfl, coe_contourSegment c a (Nat.zero_le M), add_zero, ha]
  exists_eq := by
    rintro ⟨v, q, hq, rfl⟩
    exact ⟨q, hq, Subtype.ext (coe_contourSegment c a hq)⟩
  abs_sub_le p hp := by
    simp only [Function.comp_apply, coe_contourSegment c a hp.le,
      coe_contourSegment c a (Nat.succ_le_of_lt hp)]
    exact h.abs_sub_le (a + p) (by omega)
  eq_of_lt i j k l hik hkj hjl hl hij hkl := Subtype.ext <| by
    have hij' := congrArg Subtype.val hij
    have hkl' := congrArg Subtype.val hkl
    rw [coe_contourSegment c a (by omega), coe_contourSegment c a (by omega)] at hij' hkl' ⊢
    exact h.eq_of_lt (a + i) (a + j) (a + k) (a + l) (by omega) (by omega) (by omega) (by omega)
      hij' hkl'

end IsLabelledContour

end BrownianMap

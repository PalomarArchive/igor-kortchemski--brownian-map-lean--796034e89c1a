/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Geometry.TreeArc
public import BrownianMap.Identification.TwoMetrics
public import BrownianMap.Quadrangulations.SeparatedTable
public import BrownianMap.Snake.IncreaseTime
public import Mathlib.MeasureTheory.Constructions.UnitInterval

/-!
# Limit codes

A limit code is a triple formed by a contour, labels and distances with the properties that hold
almost surely for the limits of the rescaled contour, labels and distances of uniform labelled
trees. The study of the limit distance uses these properties only, so it is deterministic.
-/

@[expose] public section

open Filter MeasureTheory Set Topology BGW.ContinuumTrees.Coding
open scoped unitInterval

namespace BrownianMap

/-- The properties of the contour `e`, the labels `z` and the distances `D` in the limits of uniform
labelled trees that are used to study the limit distance. -/
structure IsLimitCode (e z : C(I, ℝ)) (D : C(I × I, ℝ)) : Prop where
  /-- The contour vanishes at `0`. -/
  contour_zero : e 0 = 0
  /-- The contour vanishes at `1`. -/
  contour_one : e 1 = 0
  /-- The contour is positive inside the interval. -/
  contour_pos (t : I) : t ∈ Ioo (0 : I) 1 → 0 < e t
  /-- No point of the tree is visited more than three times. -/
  not_four_visits (a b c d : I) : a < b → b < c → c < d →
    ¬ (codingDist e a b = 0 ∧ codingDist e b c = 0 ∧ codingDist e c d = 0)
  /-- The root has label `0`. -/
  label_zero : z 0 = 0
  /-- The function `D` is a pseudodistance. -/
  isPseudoDist : IsPseudoDist fun s t => D (s, t)
  /-- Two times of the same point of the tree are at distance `0`. -/
  eq_zero_of_codingDist (s t : I) : codingDist e s t = 0 → D (s, t) = 0
  /-- The labels are `1`-Lipschitz for `D`. -/
  abs_sub_le (s t : I) : |z s - z t| ≤ D (s, t)
  /-- The upper bound for `D` given by the least label on one of the two arcs between two times. -/
  le_add_sub (s t : I) (m : ℝ) : s ≤ t →
    ((∀ r, s ≤ r → r ≤ t → m ≤ z r) ∨ ∀ r, r ≤ s ∨ t ≤ r → m ≤ z r) →
      D (s, t) ≤ z s + z t - 2 * m
  /-- The **cactus bound**: the lower bound for `D` given by the label of a point on the path of the
  tree between two times. -/
  sub_le (s r t : I) : codingDist e s r + codingDist e r t = codingDist e s t →
    z s + z t - 2 * z r ≤ D (s, t)
  /-- Between two times there are times at all distances. -/
  exists_between (s t : I) (x : ℝ) : 0 ≤ x → x ≤ D (s, t) →
    ∃ r, D (s, r) = x ∧ D (r, t) = D (s, t) - x
  /-- Two times separate the geodesics between the two arcs that they define. -/
  isSeparated : IsSeparated e z D
  /-- The contour and the labels have no common increase time. -/
  not_isIncreaseTime (t : I) : ¬ (IsIncreaseTime e t ∧ IsIncreaseTime z t)
  /-- The least label is attained at one time, which codes a leaf of the tree. -/
  exists_forall_lt : ∃ t ∈ Ioo (0 : I) 1, (∀ s, s ≠ t → z t < z s) ∧
    ∀ s, codingDist e t s = 0 → s = t
  /-- The labels attain the minimum over an arc of the tree at no two interior points. -/
  arc_exists_lt (f : ℝ → I) (a b : ℝ) : IsTreeArc e f a b → ∀ x y, a < x → x < y → y < b →
    z (f x) = z (f y) → ∃ w ∈ Icc a b, z (f w) < z (f x)
  /-- On an arc of the tree that starts at a point visited three times, the label goes at once below
  its first value. -/
  branch_exists_lt (r s t : I) : r < s → s < t → codingDist e r s = 0 → codingDist e s t = 0 →
    ∀ (f : ℝ → I) (a b : ℝ), a < b → IsTreeArc e f a b → codingDist e (f a) s = 0 →
      ∃ w ∈ Ioc a b, z (f w) < z s
  /-- **Mass near all levels in all components.** For each point `c`, each component of the
  complement of `c` in the tree (that of the point visited at time `u`) and each level `x` between
  the least label of this component and the label of `c`, the points of the component with label at
  most `x + ε` whose path to `c` stays above `x` have a mass large compared to `ε ^ (7 / 2)`. -/
  tendsto_volume (c u : I) (x : ℝ) : 0 < codingDist e c u → x < z c →
    (∃ t, codingDist e u t < codingDist e u c + codingDist e c t ∧ z t < x) →
      Tendsto (fun ε : ℝ => ε ^ (-(7 / 2) : ℝ) * volume.real {t : I |
        codingDist e u t < codingDist e u c + codingDist e c t ∧ z t ≤ x + ε ∧
          ∀ s, codingDist e c s + codingDist e s t = codingDist e c t → x < z s}) (𝓝[>] 0) atTop

/-- The pseudodistance `D` of a limit code is nonnegative. -/
lemma IsLimitCode.D_nonneg {e z : C(I, ℝ)} {D : C(I × I, ℝ)} (h : IsLimitCode e z D)
    (a b : I) : 0 ≤ D (a, b) := by
  have htri := h.isPseudoDist.triangle a b a
  have hself := h.isPseudoDist.self a
  have hsym := h.isPseudoDist.symm b a
  linarith

/-- The contour `e` of a limit code is nonnegative. -/
lemma IsLimitCode.e_nonneg {e z : C(I, ℝ)} {D : C(I × I, ℝ)} (h : IsLimitCode e z D) :
    ∀ u : I, 0 ≤ e u := by
  intro u
  by_cases h0 : u = 0
  · rw [h0, h.contour_zero]
  · by_cases h1 : u = 1
    · rw [h1, h.contour_one]
    · exact le_of_lt (h.contour_pos u ⟨lt_of_le_of_ne u.property.1 (Ne.symm h0),
        lt_of_le_of_ne u.property.2 h1⟩)

/-- Two times of the same point of the tree code the same contour value. -/
lemma e_eq_of_codingDist_zero {e : C(I, ℝ)} {s t : I}
    (h : codingDist e s t = 0) : e s = e t := by
  have hl := intervalMin_le_left e s t
  have hr := intervalMin_le_right e s t
  change e s + e t - 2 * intervalMin e s t = 0 at h
  linarith

/-- The contour values between two times coding the same point are at least the common value. -/
lemma le_e_of_mem_uIcc_of_codingDist_zero {e : C(I, ℝ)} {s t : I}
    (h : codingDist e s t = 0) : ∀ r ∈ uIcc s t, e s ≤ e r := by
  intro r hr
  have heq := e_eq_of_codingDist_zero h
  have hmin : intervalMin e s t = e s := by
    have hl := intervalMin_le_left e s t
    have hr' := intervalMin_le_right e s t
    change e s + e t - 2 * intervalMin e s t = 0 at h
    linarith
  rw [← hmin]
  exact intervalMin_le e s t hr

end BrownianMap

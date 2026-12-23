/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.ContinuumTrees.Coding
public import Mathlib.Topology.ContinuousMap.Compact
import BGW.ContinuumTrees.CodingScaling
import Mathlib.Tactic.Linarith

/-!
# The cyclic label cost on times

For a continuous function `z` on the unit interval, read as a function on the circle obtained by
joining `1` to `0`, two times `s, t` are joined by two arcs: the interval between them, and the
complementary arc `[0, min s t] ∪ [max s t, 1]`. `cyclicMin z s t` is the larger of the minima of
`z` on these two arcs, and `cyclicCost z s t = z s + z t - 2 * cyclicMin z s t`.

This is a cost on **times**. It is a pseudometric for every continuous `z`, with no condition at the
endpoints. The cost of two vertices of the coded tree, a minimum over their representatives, is a
different function, which can fail the triangle inequality; it has its own name elsewhere.
-/

@[expose] public section

open Set BGW.ContinuumTrees.Coding
open scoped unitInterval

namespace BrownianMap

/-- The larger of the minima of `z` on the two closed arcs of the circle joining `s` and `t`. -/
noncomputable def cyclicMin (z : C(I, ℝ)) (s t : I) : ℝ :=
  max (intervalMin z s t) (min (intervalMin z 0 (min s t)) (intervalMin z (max s t) 1))

/-- The cyclic label cost `z s + z t - 2 max (min_{[s,t]} z, min_{[0,s] ∪ [t,1]} z)` for `s ≤ t`,
extended by symmetry. -/
noncomputable def cyclicCost (z : C(I, ℝ)) (s t : I) : ℝ :=
  z s + z t - 2 * cyclicMin z s t

theorem le_intervalMin_iff {z : C(I, ℝ)} {s t : I} {a : ℝ} :
    a ≤ intervalMin z s t ↔ ∀ r ∈ Set.uIcc s t, a ≤ z r :=
  ⟨fun h _ hr => h.trans (intervalMin_le z s t hr), le_intervalMin z s t⟩

/-- A number is at most the cyclic minimum when it bounds `z` from below on one of the two arcs. -/
theorem le_cyclicMin_iff {z : C(I, ℝ)} {s t : I} {a : ℝ} :
    a ≤ cyclicMin z s t ↔
      (∀ r, min s t ≤ r → r ≤ max s t → a ≤ z r) ∨ ∀ r, r ≤ min s t ∨ max s t ≤ r → a ≤ z r := by
  rw [cyclicMin, le_max_iff, le_min_iff, le_intervalMin_iff, le_intervalMin_iff, le_intervalMin_iff,
    Set.uIcc_of_le (unitInterval.nonneg' : 0 ≤ min s t),
    Set.uIcc_of_le (unitInterval.le_one' : max s t ≤ 1)]
  constructor
  · rintro (h | ⟨h₀, h₁⟩)
    · exact .inl fun r hr hr' => h r ⟨hr, hr'⟩
    · exact .inr fun r hr => hr.elim (fun hr => h₀ r ⟨unitInterval.nonneg', hr⟩)
        fun hr => h₁ r ⟨hr, unitInterval.le_one'⟩
  · rintro (h | h)
    · exact .inl fun r hr => h r hr.1 hr.2
    · exact .inr ⟨fun r hr => h r (.inl hr.2), fun r hr => h r (.inr hr.1)⟩

theorem cyclicMin_comm (z : C(I, ℝ)) (s t : I) : cyclicMin z s t = cyclicMin z t s := by
  simp only [cyclicMin, intervalMin_comm z s t, min_comm s t, max_comm s t]

theorem cyclicMin_le_left (z : C(I, ℝ)) (s t : I) : cyclicMin z s t ≤ z s := by
  rcases le_cyclicMin_iff.1 (le_refl (cyclicMin z s t)) with h | h
  · exact h s (min_le_left _ _) (le_max_left _ _)
  · exact h s ((le_total s t).imp (fun h => (min_eq_left h).ge) fun h => (max_eq_left h).le)

theorem cyclicMin_le_right (z : C(I, ℝ)) (s t : I) : cyclicMin z s t ≤ z t :=
  cyclicMin_comm z s t ▸ cyclicMin_le_left z t s

@[simp] theorem cyclicMin_self (z : C(I, ℝ)) (s : I) : cyclicMin z s s = z s :=
  (cyclicMin_le_left z s s).antisymm <| le_cyclicMin_iff.2 <| .inl fun r h h' => by
    rw [le_antisymm (h'.trans (max_self s).le) ((min_self s).ge.trans h)]

/-- Two points avoided by an arc from `s` to `t` are separated by neither or both of `s, t`. -/
private theorem arc_avoid {α : Type*} [LinearOrder α] {P : α → Prop} {s t : α}
    (h : (∀ r, min s t ≤ r → r ≤ max s t → P r) ∨ ∀ r, r ≤ min s t ∨ max s t ≤ r → P r) :
    P s ∧ P t ∧ ∀ a b, ¬P a → ¬P b → ((s < a ↔ t < a) ↔ (s < b ↔ t < b)) := by
  simp only [min_le_iff, le_max_iff, le_min_iff, max_le_iff] at h
  rcases h with h | h
  · refine ⟨h s (by simp) (by simp), h t (by simp) (by simp), fun a b ha hb => ?_⟩
    have ha := mt (h a)
    have hb := mt (h b)
    grind
  · refine ⟨h s (by grind), h t (by grind), fun a b ha hb => ?_⟩
    have ha := mt (h a) ha
    have hb := mt (h b) hb
    grind

/-- The union of an arc from `s` to `t` and an arc from `t` to `u` contains an arc from `s` to
`u`. -/
private theorem arc_union {α : Type*} [LinearOrder α] {P : α → Prop} {s t u : α}
    (h₁ : (∀ r, min s t ≤ r → r ≤ max s t → P r) ∨ ∀ r, r ≤ min s t ∨ max s t ≤ r → P r)
    (h₂ : (∀ r, min t u ≤ r → r ≤ max t u → P r) ∨ ∀ r, r ≤ min t u ∨ max t u ≤ r → P r) :
    (∀ r, min s u ≤ r → r ≤ max s u → P r) ∨ ∀ r, r ≤ min s u ∨ max s u ≤ r → P r := by
  obtain ⟨hs, -, h₁⟩ := arc_avoid h₁
  obtain ⟨-, hu, h₂⟩ := arc_avoid h₂
  by_contra! h
  simp only [min_le_iff, le_max_iff, le_min_iff, max_le_iff] at h
  obtain ⟨⟨a, ha₁, ha₂, ha⟩, b, hb₁, hb⟩ := h
  have h₁ := h₁ a b ha hb
  have h₂ := h₂ a b ha hb
  have hsa : s ≠ a := fun h => ha (h ▸ hs)
  have hua : u ≠ a := fun h => ha (h ▸ hu)
  have hsb : s ≠ b := fun h => hb (h ▸ hs)
  have hub : u ≠ b := fun h => hb (h ▸ hu)
  clear hs hu ha hb
  have h₃ : (s < a ↔ u < a) ↔ (s < b ↔ u < b) := by
    by_cases h₃ : t < a <;> by_cases h₄ : t < b <;>
      simp only [h₃, h₄, iff_true, iff_false] at h₁ h₂ <;> grind
  grind

/-- The ultrametric-type inequality behind the triangle inequality of the cyclic cost. -/
theorem min_cyclicMin_le (z : C(I, ℝ)) (s t u : I) :
    min (cyclicMin z s t) (cyclicMin z t u) ≤ cyclicMin z s u :=
  le_cyclicMin_iff.2 <| arc_union (le_cyclicMin_iff.1 (min_le_left _ _))
    (le_cyclicMin_iff.1 (min_le_right _ _))

@[simp] theorem cyclicCost_self (z : C(I, ℝ)) (s : I) : cyclicCost z s s = 0 := by
  simp [cyclicCost, two_mul]

theorem cyclicCost_comm (z : C(I, ℝ)) (s t : I) : cyclicCost z s t = cyclicCost z t s := by
  simp only [cyclicCost, cyclicMin_comm z s t, add_comm]

theorem cyclicCost_triangle (z : C(I, ℝ)) (s t u : I) :
    cyclicCost z s u ≤ cyclicCost z s t + cyclicCost z t u := by
  have h := min_cyclicMin_le z s t u
  have h₁ := cyclicMin_le_right z s t
  have h₂ := cyclicMin_le_left z t u
  simp only [cyclicCost]
  rcases min_le_iff.1 h with h | h <;> linarith

/-- The labels are Lipschitz for the cyclic cost. -/
theorem abs_sub_le_cyclicCost (z : C(I, ℝ)) (s t : I) : |z s - z t| ≤ cyclicCost z s t := by
  have h₁ := cyclicMin_le_left z s t
  have h₂ := cyclicMin_le_right z s t
  simp only [cyclicCost, abs_le]
  constructor <;> linarith

theorem cyclicCost_nonneg (z : C(I, ℝ)) (s t : I) : 0 ≤ cyclicCost z s t :=
  (abs_nonneg _).trans (abs_sub_le_cyclicCost z s t)

theorem continuous_cyclicMin (z : C(I, ℝ)) : Continuous fun p : I × I => cyclicMin z p.1 p.2 := by
  have h := continuous_intervalMin z
  have h₀ : Continuous fun p : I × I => intervalMin z 0 (min p.1 p.2) :=
    h.comp (f := fun p : I × I => ((0 : I), min p.1 p.2)) (by fun_prop)
  have h₁ : Continuous fun p : I × I => intervalMin z (max p.1 p.2) 1 :=
    h.comp (f := fun p : I × I => (max p.1 p.2, (1 : I))) (by fun_prop)
  exact h.max (h₀.min h₁)

theorem continuous_cyclicCost (z : C(I, ℝ)) : Continuous fun p : I × I => cyclicCost z p.1 p.2 := by
  have h := continuous_cyclicMin z
  unfold cyclicCost
  fun_prop

/-- At a time `m` where `z` is minimal, the cyclic cost is the label above the minimum. -/
theorem cyclicCost_eq_sub_of_isMin {z : C(I, ℝ)} {m : I} (hm : ∀ r, z m ≤ z r) (t : I) :
    cyclicCost z m t = z t - z m := by
  have h : cyclicMin z m t = z m :=
    (cyclicMin_le_left z m t).antisymm (le_cyclicMin_iff.2 (.inl fun r _ _ => hm r))
  rw [cyclicCost, h]
  ring

/-- A uniform perturbation of the labels by `ε` moves the cyclic minimum by at most `ε`. -/
theorem abs_cyclicMin_sub_le {z z' : C(I, ℝ)} {ε : ℝ} (h : ∀ r, |z r - z' r| ≤ ε) (s t : I) :
    |cyclicMin z s t - cyclicMin z' s t| ≤ ε := by
  have key : ∀ {w w' : C(I, ℝ)},
      (∀ r, w r ≤ w' r + ε) → cyclicMin w s t ≤ cyclicMin w' s t + ε := by
    intro w w' hw
    rw [← sub_le_iff_le_add, le_cyclicMin_iff]
    refine (le_cyclicMin_iff.1 (le_refl (cyclicMin w s t))).imp
      (fun H r hr hr' => ?_) fun H r hr => ?_
    · linarith [H r hr hr', hw r]
    · linarith [H r hr, hw r]
  have h₁ := key (w := z) (w' := z') fun r => by linarith [(abs_le.1 (h r)).2]
  have h₂ := key (w := z') (w' := z) fun r => by linarith [(abs_le.1 (h r)).1]
  rw [abs_le]
  constructor <;> linarith

/-- The cyclic cost is `4`-Lipschitz in the labels for the supremum norm. -/
theorem abs_cyclicCost_sub_le (z z' : C(I, ℝ)) (s t : I) :
    |cyclicCost z s t - cyclicCost z' s t| ≤ 4 * dist z z' := by
  have h : ∀ r, |z r - z' r| ≤ dist z z' := fun r => by
    simpa [Real.dist_eq] using ContinuousMap.dist_apply_le_dist (f := z) (g := z') r
  have hm := abs_le.1 (abs_cyclicMin_sub_le h s t)
  have h₁ := abs_le.1 (h s)
  have h₂ := abs_le.1 (h t)
  simp only [cyclicCost, abs_le]
  constructor <;> linarith

/-- The cyclic label cost is homogeneous in the labels. -/
theorem cyclicCost_smul (z : C(I, ℝ)) {b : ℝ} (hb : 0 ≤ b) (s t : I) :
    cyclicCost (b • z) s t = b * cyclicCost z s t := by
  simp only [cyclicCost, cyclicMin, intervalMin_smul z b hb, ← mul_min_of_nonneg _ _ hb,
    ← mul_max_of_nonneg _ _ hb, ContinuousMap.smul_apply, smul_eq_mul]
  ring

end BrownianMap

/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Geodesics.PositiveCode
public import BrownianMap.Geodesics.RadialJump
import all BrownianMap.Geodesics.PositiveCode

/-!
# Limit codes read from right to left

We read a limit code and the relations between a limit of trees and the limit without a grafted
part from right to left in the time interval, and show that the properties are preserved.
-/

@[expose] public section

open Filter MeasureTheory Set Topology BGW.ContinuumTrees.Coding
open scoped unitInterval

namespace BrownianMap

/-- A continuous function on the square, read from right to left in both variables. -/
def reflectDist (D : C(I × I, ℝ)) : C(I × I, ℝ) :=
  ⟨fun x => D (unitInterval.symm x.1, unitInterval.symm x.2), by fun_prop⟩

private lemma symm_mem_Ioo_iff (t : I) : σ t ∈ Ioo (0 : I) 1 ↔ t ∈ Ioo (0 : I) 1 := by
  rw [mem_Ioo, mem_Ioo]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · rw [← unitInterval.symm_one, unitInterval.symm_lt_comm]
      exact h2
    · rw [← unitInterval.symm_zero, unitInterval.lt_symm_comm]
      exact h1
  · rintro ⟨h1, h2⟩
    constructor
    · rw [← unitInterval.symm_one, unitInterval.symm_lt_symm]
      exact h2
    · rw [← unitInterval.symm_zero, unitInterval.symm_lt_symm]
      exact h1

private lemma symm_mem_Icc {a b s : I} (h : s ∈ Icc a b) : σ s ∈ Icc (σ b) (σ a) := by
  rw [mem_Icc] at h ⊢
  exact ⟨unitInterval.symm_le_symm.2 h.2, unitInterval.symm_le_symm.2 h.1⟩

private lemma contour_nonneg_of_isLimitCode {e z : C(I, ℝ)} {D : C(I × I, ℝ)}
    (h : IsLimitCode e z D) (t : I) : 0 ≤ e t := by
  by_cases h0 : t = 0
  · rw [h0, h.contour_zero]
  by_cases h1 : t = 1
  · rw [h1, h.contour_one]
  · exact (h.contour_pos t ⟨lt_of_le_of_ne t.2.1 (Ne.symm h0),
      lt_of_le_of_ne t.2.2 h1⟩).le

private lemma isIncreaseTime_reflect (f : C(I, ℝ)) (t : I) :
    IsIncreaseTime (reflectPath f) t ↔ IsIncreaseTime f (σ t) := by
  constructor
  · rintro (⟨u, htu, hu⟩ | ⟨u, hut, hu⟩)
    · right
      refine ⟨σ u, unitInterval.symm_lt_symm.2 htu, ?_⟩
      intro s hs
      rw [mem_Icc] at hs
      have hmem : σ s ∈ Icc t u := by
        rw [mem_Icc]
        exact ⟨unitInterval.le_symm_comm.1 hs.2, unitInterval.symm_le_comm.1 hs.1⟩
      have := hu (σ s) hmem
      simpa [reflectPath, unitInterval.symm_symm] using this
    · left
      refine ⟨σ u, unitInterval.symm_lt_symm.2 hut, ?_⟩
      intro s hs
      rw [mem_Icc] at hs
      have hmem : σ s ∈ Icc u t := by
        rw [mem_Icc]
        exact ⟨unitInterval.le_symm_comm.1 hs.2, unitInterval.symm_le_comm.1 hs.1⟩
      have := hu (σ s) hmem
      simpa [reflectPath, unitInterval.symm_symm] using this
  · rintro (⟨u, htu, hu⟩ | ⟨u, hut, hu⟩)
    · right
      refine ⟨σ u, ?_, ?_⟩
      · simpa [unitInterval.symm_symm] using (unitInterval.symm_lt_symm.2 htu :
          σ u < σ (σ t))
      · intro s hs
        rw [mem_Icc] at hs
        have hmem : σ s ∈ Icc (σ t) u := by
          rw [mem_Icc]
          exact ⟨unitInterval.symm_le_symm.2 hs.2, unitInterval.symm_le_comm.1 hs.1⟩
        have := hu (σ s) hmem
        simpa [reflectPath] using this
    · left
      refine ⟨σ u, ?_, ?_⟩
      · simpa [unitInterval.symm_symm] using (unitInterval.symm_lt_symm.2 hut :
          σ (σ t) < σ u)
      · intro s hs
        rw [mem_Icc] at hs
        have hmem : σ s ∈ Icc u (σ t) := by
          rw [mem_Icc]
          exact ⟨unitInterval.le_symm_comm.1 hs.2, unitInterval.symm_le_symm.2 hs.1⟩
        have := hu (σ s) hmem
        simpa [reflectPath] using this

private lemma isTreeArc_reflect_iff (g : C(I, ℝ)) (f : ℝ → I) (a b : ℝ) :
    IsTreeArc (reflectPath g) f a b ↔ IsTreeArc g (fun x => σ (f x)) a b := by
  simp only [IsTreeArc, codingDist_reflect]

private lemma isTimeAfterRemoval_reflect (β₁ β₂ s t : I) :
    IsTimeAfterRemoval (σ β₂) (σ β₁) s t ↔ IsTimeAfterRemoval β₁ β₂ (σ s) (σ t) := by
  have hd : ((σ β₁ : I) : ℝ) - ((σ β₂ : I) : ℝ) = (β₂ : ℝ) - (β₁ : ℝ) := by
    rw [unitInterval.coe_symm_eq, unitInterval.coe_symm_eq]
    ring
  have hle1 : s ≤ σ β₂ ↔ β₂ ≤ σ s := unitInterval.le_symm_comm
  have hle2 : σ β₁ ≤ s ↔ σ s ≤ β₁ := unitInterval.symm_le_comm
  have hst : ((σ s : I) : ℝ) = 1 - (s : ℝ) := unitInterval.coe_symm_eq s
  have htt : ((σ t : I) : ℝ) = 1 - (t : ℝ) := unitInterval.coe_symm_eq t
  simp only [IsTimeAfterRemoval]
  rw [hd, hst, htt]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · right
      refine ⟨hle1.mp h1, ?_⟩
      calc (1 - ((β₂ : ℝ) - (β₁ : ℝ))) * (1 - (t : ℝ))
          = (1 - ((β₂ : ℝ) - (β₁ : ℝ))) - (1 - ((β₂ : ℝ) - (β₁ : ℝ))) * (t : ℝ) := by
              ring
        _ = (1 - ((β₂ : ℝ) - (β₁ : ℝ))) - (s : ℝ) := by rw [h2]
        _ = (1 - (s : ℝ)) - ((β₂ : ℝ) - (β₁ : ℝ)) := by ring
    · left
      refine ⟨hle2.mp h1, ?_⟩
      calc (1 - ((β₂ : ℝ) - (β₁ : ℝ))) * (1 - (t : ℝ))
          = (1 - ((β₂ : ℝ) - (β₁ : ℝ))) - (1 - ((β₂ : ℝ) - (β₁ : ℝ))) * (t : ℝ) := by
              ring
        _ = (1 - ((β₂ : ℝ) - (β₁ : ℝ))) - ((s : ℝ) - ((β₂ : ℝ) - (β₁ : ℝ))) := by rw [h2]
        _ = 1 - (s : ℝ) := by ring
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · right
      refine ⟨hle2.mpr h1, ?_⟩
      calc (1 - ((β₂ : ℝ) - (β₁ : ℝ))) * (t : ℝ)
          = (1 - ((β₂ : ℝ) - (β₁ : ℝ))) - (1 - ((β₂ : ℝ) - (β₁ : ℝ))) * (1 - (t : ℝ)) := by
              ring
        _ = (1 - ((β₂ : ℝ) - (β₁ : ℝ))) - (1 - (s : ℝ)) := by rw [h2]
        _ = (s : ℝ) - ((β₂ : ℝ) - (β₁ : ℝ)) := by ring
    · left
      refine ⟨hle1.mpr h1, ?_⟩
      calc (1 - ((β₂ : ℝ) - (β₁ : ℝ))) * (t : ℝ)
          = (1 - ((β₂ : ℝ) - (β₁ : ℝ))) - (1 - ((β₂ : ℝ) - (β₁ : ℝ))) * (1 - (t : ℝ)) := by
              ring
        _ = (1 - ((β₂ : ℝ) - (β₁ : ℝ))) - ((1 - (s : ℝ)) - ((β₂ : ℝ) - (β₁ : ℝ))) := by
              rw [h2]
        _ = (s : ℝ) := by ring

private lemma IsRemoval.isTimeAfterRemoval_right {e z z₀ : C(I, ℝ)} {D D₀ : C(I × I, ℝ)}
    {k v β₁ β₂ b u : I} (h : IsRemoval e z D k v β₁ β₂ b z₀ D₀ u) :
    IsTimeAfterRemoval β₁ β₂ β₂ u := by
  rcases h.isTimeAfterRemoval with ⟨h1, h2⟩ | ⟨h2, h3⟩
  · right
    refine ⟨le_rfl, ?_⟩
    calc (1 - ((β₂ : ℝ) - (β₁ : ℝ))) * (u : ℝ) = (β₁ : ℝ) := h2
      _ = (β₂ : ℝ) - ((β₂ : ℝ) - (β₁ : ℝ)) := by ring
  · have h12 : β₁ = β₂ := le_antisymm (le_trans h.left_mem.1 h.left_mem.2) h2
    left
    refine ⟨h2, ?_⟩
    rw [← h12] at h3 ⊢
    simpa using h3

private lemma IsRemoval.label_eq_beta {e z z₀ : C(I, ℝ)} {D D₀ : C(I × I, ℝ)}
    {k v β₁ β₂ b u : I} (h : IsRemoval e z D k v β₁ β₂ b z₀ D₀ u) :
    z β₂ = z β₁ := by
  have h1 := h.label_eq β₁ u h.isTimeAfterRemoval
  have h2 := h.label_eq β₂ u h.isTimeAfterRemoval_right
  rw [← h2, h1]

/-- A limit code read from right to left is a limit code. -/
theorem IsLimitCode.reflect {e z : C(I, ℝ)} {D : C(I × I, ℝ)} (h : IsLimitCode e z D) :
    IsLimitCode (reflectPath e) (reflectPath z) (reflectDist D) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [reflectPath, h.contour_one]
  · simp [reflectPath, h.contour_zero]
  · intro t ht
    have ht' : σ t ∈ Ioo (0 : I) 1 := (symm_mem_Ioo_iff t).2 ht
    simpa [reflectPath] using h.contour_pos (σ t) ht'
  · intro a b c d hab hbc hcd hvis
    obtain ⟨h1, h2, h3⟩ := hvis
    rw [codingDist_reflect] at h1 h2 h3
    rw [codingDist_comm] at h1 h2 h3
    exact h.not_four_visits (σ d) (σ c) (σ b) (σ a)
      (unitInterval.symm_lt_symm.2 hcd) (unitInterval.symm_lt_symm.2 hbc)
      (unitInterval.symm_lt_symm.2 hab) ⟨h3, h2, h1⟩
  · have hmin_le : intervalMin e 0 1 ≤ 0 := by
      have h1 := intervalMin_le_left e 0 1
      rwa [h.contour_zero] at h1
    have hmin_ge : 0 ≤ intervalMin e 0 1 :=
      le_intervalMin e 0 1 (fun r _ => contour_nonneg_of_isLimitCode h r)
    have hmin : intervalMin e 0 1 = 0 := le_antisymm hmin_le hmin_ge
    have hcd : codingDist e 0 1 = 0 := by
      dsimp [codingDist]
      rw [h.contour_zero, h.contour_one, hmin]
      ring
    have hD01 : D (0, 1) = 0 := h.eq_zero_of_codingDist 0 1 hcd
    have habs := h.abs_sub_le 0 1
    rw [hD01] at habs
    have hz1 : z 1 = 0 := by
      have h0 : |z 0 - z 1| = 0 := le_antisymm habs (abs_nonneg _)
      have h1 := abs_eq_zero.mp h0
      rw [h.label_zero] at h1
      linarith
    simpa [reflectPath, unitInterval.symm_zero] using hz1
  · refine ⟨fun x => h.isPseudoDist.self (σ x),
      fun x y => h.isPseudoDist.symm (σ x) (σ y),
      fun x y z => h.isPseudoDist.triangle (σ x) (σ y) (σ z)⟩
  · intro s t hst
    rw [codingDist_reflect] at hst
    exact h.eq_zero_of_codingDist (σ s) (σ t) hst
  · intro s t
    simpa [reflectPath, reflectDist] using h.abs_sub_le (σ s) (σ t)
  · intro s t m hst hcond
    have hst' : σ t ≤ σ s := unitInterval.symm_le_symm.2 hst
    have hcond' : (∀ r, σ t ≤ r → r ≤ σ s → m ≤ z r) ∨
        ∀ r, r ≤ σ t ∨ σ s ≤ r → m ≤ z r := by
      rcases hcond with h1 | h2
      · left
        intro r hr1 hr2
        have h1' : s ≤ σ r := unitInterval.le_symm_comm.mpr hr2
        have h2' : σ r ≤ t := unitInterval.symm_le_comm.mp hr1
        have := h1 (σ r) h1' h2'
        simpa [reflectPath, unitInterval.symm_symm] using this
      · right
        intro r hr
        rcases hr with hr | hr
        · have h1' : t ≤ σ r := unitInterval.le_symm_comm.mpr hr
          have := h2 (σ r) (Or.inr h1')
          simpa [reflectPath, unitInterval.symm_symm] using this
        · have h1' : σ r ≤ s := unitInterval.symm_le_comm.mp hr
          have := h2 (σ r) (Or.inl h1')
          simpa [reflectPath, unitInterval.symm_symm] using this
    have hle := h.le_add_sub (σ t) (σ s) m hst' hcond'
    rw [h.isPseudoDist.symm (σ t) (σ s)] at hle
    simpa [reflectPath, reflectDist, add_comm] using hle
  · intro s r t hst
    rw [codingDist_reflect, codingDist_reflect, codingDist_reflect] at hst
    simpa [reflectPath, reflectDist] using h.sub_le (σ s) (σ r) (σ t) hst
  · intro s t x hx0 hxle
    obtain ⟨r, hr1, hr2⟩ := h.exists_between (σ s) (σ t) x hx0 hxle
    refine ⟨σ r, ?_, ?_⟩
    · simpa [reflectPath, reflectDist, unitInterval.symm_symm] using hr1
    · simpa [reflectPath, reflectDist, unitInterval.symm_symm] using hr2
  · intro r₁ r₂ s t hr₁s hsr₂ htr hs
    have hr₁s' : σ r₂ ≤ σ s := unitInterval.symm_le_symm.2 hsr₂
    have hsr₂' : σ s ≤ σ r₁ := unitInterval.symm_le_symm.2 hr₁s
    have htr' : σ t ≤ σ r₂ ∨ σ r₁ ≤ σ t := by
      rcases htr with htr | htr
      · right
        exact unitInterval.symm_le_symm.2 htr
      · left
        exact unitInterval.symm_le_symm.2 htr
    obtain ⟨u, hu⟩ := hs
    have hs' : ∃ u', z u' + D (σ s, σ t) < z (σ s) := by
      refine ⟨σ u, ?_⟩
      simpa [reflectPath, reflectDist] using hu
    obtain ⟨w', hw'dist, hw'⟩ :=
      h.isSeparated (σ r₂) (σ r₁) (σ s) (σ t) hr₁s' hsr₂' htr' hs'
    refine ⟨σ w', ?_, ?_⟩
    · simpa [reflectPath, reflectDist, unitInterval.symm_symm] using hw'dist
    · rcases hw' with h1 | h2 | h3
      · right; left
        simpa [reflectPath, reflectDist, unitInterval.symm_symm] using h1
      · left
        simpa [reflectPath, reflectDist, unitInterval.symm_symm] using h2
      · right; right
        rcases h3 with ⟨h3a, h3b, h3c⟩
        have h3a' : r₁ ≤ σ w' := by
          simpa [unitInterval.symm_symm] using unitInterval.symm_le_symm.2 h3b
        have h3b' : σ w' ≤ r₂ := by
          simpa [unitInterval.symm_symm] using unitInterval.symm_le_symm.2 h3a
        refine ⟨h3a', h3b', ?_⟩
        rcases h3c with h3c | h3c
        · right
          change e (σ (σ w')) = intervalMin (reflectPath e) (σ w') r₂
          rw [intervalMin_reflect e (σ w') r₂, unitInterval.symm_symm,
            intervalMin_comm]
          exact h3c
        · left
          change e (σ (σ w')) = intervalMin (reflectPath e) r₁ (σ w')
          rw [intervalMin_reflect e r₁ (σ w'), unitInterval.symm_symm,
            intervalMin_comm]
          exact h3c
  · intro t
    rw [isIncreaseTime_reflect, isIncreaseTime_reflect]
    exact h.not_isIncreaseTime (σ t)
  · obtain ⟨t₀, ht₀, hmin, huniq⟩ := h.exists_forall_lt
    refine ⟨σ t₀, (symm_mem_Ioo_iff t₀).2 ht₀, ?_, ?_⟩
    · intro s hs
      have hs' : σ s ≠ t₀ := by
        intro hEq
        apply hs
        rw [← unitInterval.symm_symm s, hEq]
      have := hmin (σ s) hs'
      simpa [reflectPath, unitInterval.symm_symm] using this
    · intro s hs
      rw [codingDist_reflect, unitInterval.symm_symm] at hs
      have := huniq (σ s) hs
      rw [← this, unitInterval.symm_symm]
  · intro f a b harc x y hax hxy hyb hzy
    rw [isTreeArc_reflect_iff] at harc
    obtain ⟨w, hw, hlt⟩ := h.arc_exists_lt (fun x => σ (f x)) a b harc x y hax hxy hyb
      (by simpa [reflectPath] using hzy)
    exact ⟨w, hw, by simpa [reflectPath] using hlt⟩
  · intro r s t hrs hst hc1 hc2 f a b hab harc hc3
    rw [isTreeArc_reflect_iff] at harc
    rw [codingDist_reflect] at hc1 hc2 hc3
    rw [codingDist_comm] at hc1
    rw [codingDist_comm] at hc2
    obtain ⟨w, hw, hlt⟩ := h.branch_exists_lt (σ t) (σ s) (σ r)
      (unitInterval.symm_lt_symm.2 hst) (unitInterval.symm_lt_symm.2 hrs) hc2 hc1
      (fun x => σ (f x)) a b hab harc (by simpa [unitInterval.symm_symm] using hc3)
    exact ⟨w, hw, by simpa [reflectPath] using hlt⟩
  · intro c u x hcdu hxc hex
    have hcdu' : 0 < codingDist e (σ c) (σ u) := by
      rwa [← codingDist_reflect e c u]
    have hxc' : x < z (σ c) := by
      simpa [reflectPath] using hxc
    have hex' : ∃ t, codingDist e (σ u) t <
        codingDist e (σ u) (σ c) + codingDist e (σ c) t ∧ z t < x := by
      obtain ⟨t, ht1, ht2⟩ := hex
      refine ⟨σ t, ?_, ?_⟩
      · rw [codingDist_reflect e u t, codingDist_reflect e u c,
          codingDist_reflect e c t] at ht1
        exact ht1
      · simpa [reflectPath] using ht2
    have hB := h.tendsto_volume (σ c) (σ u) x hcdu' hxc' hex'
    let A : ℝ → Set I := fun ε => {t : I | codingDist (reflectPath e) u t <
      codingDist (reflectPath e) u c + codingDist (reflectPath e) c t ∧
      (reflectPath z) t ≤ x + ε ∧ ∀ s, codingDist (reflectPath e) c s +
        codingDist (reflectPath e) s t = codingDist (reflectPath e) c t →
        x < (reflectPath z) s}
    let B : ℝ → Set I := fun ε => {t : I | codingDist e (σ u) t <
      codingDist e (σ u) (σ c) + codingDist e (σ c) t ∧ z t ≤ x + ε ∧
      ∀ s, codingDist e (σ c) s + codingDist e s t =
        codingDist e (σ c) t → x < z s}
    have hA : ∀ ε, A ε = σ ⁻¹' B ε := by
      intro ε
      ext t
      simp only [A, B, mem_ofPred_eq, mem_preimage]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨?_, ?_, ?_⟩
        · rwa [codingDist_reflect e u t, codingDist_reflect e u c,
            codingDist_reflect e c t] at h1
        · simpa [reflectPath] using h2
        · intro s hs
          have h3' := h3 (σ s) ?_
          · simpa [reflectPath, unitInterval.symm_symm] using h3'
          · rw [codingDist_reflect e c (σ s), codingDist_reflect e (σ s) t,
              codingDist_reflect e c t]
            simpa [unitInterval.symm_symm] using hs
      · rintro ⟨h1, h2, h3⟩
        refine ⟨?_, ?_, ?_⟩
        · rwa [codingDist_reflect e u t, codingDist_reflect e u c,
            codingDist_reflect e c t]
        · simpa [reflectPath] using h2
        · intro s hs
          have h3' := h3 (σ s) ?_
          · simpa [reflectPath, unitInterval.symm_symm] using h3'
          · rwa [codingDist_reflect e c s, codingDist_reflect e s t,
              codingDist_reflect e c t] at hs
    have hvol : ∀ ε, volume.real (A ε) = volume.real (B ε) := by
      intro ε
      have hpre : volume (σ ⁻¹' B ε) = volume (B ε) :=
        unitInterval.measurePreserving_symm.measure_preimage_equiv
          (f := unitInterval.symmMeasurableEquiv) (B ε)
      rw [Measure.real_def, Measure.real_def, hA ε, hpre]
    convert hB using 1
    funext ε
    rw [hvol ε]

/-- The relations between a limit of trees and the limit without a grafted part, read from right
to left. -/
theorem IsRemoval.reflect {e z z₀ : C(I, ℝ)} {D D₀ : C(I × I, ℝ)} {k v β₁ β₂ b u : I}
    (h : IsRemoval e z D k v β₁ β₂ b z₀ D₀ u) :
    IsRemoval (reflectPath e) (reflectPath z) (reflectDist D) (unitInterval.symm k)
      (unitInterval.symm v) (unitInterval.symm β₂) (unitInterval.symm β₁)
      (unitInterval.symm b) (reflectPath z₀) (reflectDist D₀) (unitInterval.symm u) := by
  have hscale : (1 - (((σ β₁ : I) : ℝ) - ((σ β₂ : I) : ℝ))) =
      (1 - ((β₂ : ℝ) - (β₁ : ℝ))) := by
    rw [unitInterval.coe_symm_eq, unitInterval.coe_symm_eq]
    ring
  have hzβ : reflectPath z (σ β₂) = z β₁ := by
    rw [reflectPath]
    change z (σ (σ β₂)) = z β₁
    rw [unitInterval.symm_symm, h.label_eq_beta]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact symm_mem_Icc h.left_mem
  · exact symm_mem_Icc h.right_mem
  · rcases Set.mem_uIcc.1 h.mem_uIcc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Set.mem_uIcc.2 (Or.inr ⟨unitInterval.symm_le_symm.2 h2,
        unitInterval.symm_le_symm.2 h1⟩)
    · exact Set.mem_uIcc.2 (Or.inl ⟨unitInterval.symm_le_symm.2 h2,
        unitInterval.symm_le_symm.2 h1⟩)
  · have h1 : (reflectPath e) (σ b) = e b := by
      simp [reflectPath, unitInterval.symm_symm]
    have h2 : (reflectPath e) (σ β₂) = e β₂ := by
      simp [reflectPath, unitInterval.symm_symm]
    rw [h1, h2]
    exact h.contour_eq.trans h.contour_eq'.symm
  · have h1 : (reflectPath e) (σ β₁) = e β₁ := by
      simp [reflectPath, unitInterval.symm_symm]
    have h2 : (reflectPath e) (σ β₂) = e β₂ := by
      simp [reflectPath, unitInterval.symm_symm]
    rw [h1, h2]
    exact h.contour_eq'.symm
  · intro s hs
    have hs' : σ s ∈ Icc β₁ β₂ := by
      simpa [unitInterval.symm_symm] using symm_mem_Icc hs
    have h1 : (reflectPath e) (σ β₂) = e β₂ := by
      simp [reflectPath, unitInterval.symm_symm]
    rw [h1, h.contour_eq']
    exact h.contour_le (σ s) hs'
  · rw [isTimeAfterRemoval_reflect]
    simpa [unitInterval.symm_symm] using h.isTimeAfterRemoval_right
  · intro s t
    simpa [reflectPath, reflectDist] using h.abs_sub_le (σ s) (σ t)
  · intro s t hst
    rw [hscale]
    have hst' : IsTimeAfterRemoval β₁ β₂ (σ s) (σ t) :=
      (isTimeAfterRemoval_reflect β₁ β₂ s t).1 hst
    simpa [reflectPath] using h.label_eq (σ s) (σ t) hst'
  · intro s t s' t' hs hs'
    rw [hscale]
    have hs'1 : IsTimeAfterRemoval β₁ β₂ (σ s) (σ t) :=
      (isTimeAfterRemoval_reflect β₁ β₂ s t).1 hs
    have hs'2 : IsTimeAfterRemoval β₁ β₂ (σ s') (σ t') :=
      (isTimeAfterRemoval_reflect β₁ β₂ s' t').1 hs'
    simpa [reflectPath, reflectDist] using h.dist_le (σ s) (σ t) (σ s') (σ t') hs'1 hs'2
  · intro s t s' t' hs hs' hcond
    rw [hscale] at hcond
    rw [hzβ] at hcond
    have hs'1 : IsTimeAfterRemoval β₁ β₂ (σ s) (σ t) :=
      (isTimeAfterRemoval_reflect β₁ β₂ s t).1 hs
    have hs'2 : IsTimeAfterRemoval β₁ β₂ (σ s') (σ t') :=
      (isTimeAfterRemoval_reflect β₁ β₂ s' t').1 hs'
    have hcond' : 2 * z β₁ < z (σ s) + z (σ s') -
        (1 - ((β₂ : ℝ) - (β₁ : ℝ))) ^ (1 / 4 : ℝ) * D₀ (σ t, σ t') := by
      simpa [reflectPath, reflectDist] using hcond
    have hle := h.le_dist (σ s) (σ t) (σ s') (σ t') hs'1 hs'2 hcond'
    rw [hscale]
    simpa [reflectPath, reflectDist] using hle

end BrownianMap

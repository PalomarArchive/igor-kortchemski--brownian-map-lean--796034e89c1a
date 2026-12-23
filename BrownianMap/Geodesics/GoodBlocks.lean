/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Geodesics.LowBlock
public import BrownianMap.Geodesics.LowBlockConstants
public import BrownianMap.Limits.TripleLaw
public import BrownianMap.Quadrangulations.CornerTable
public import BrownianMap.Quadrangulations.GoodBlock
public import BrownianMap.Quadrangulations.PlantedCount
public import BrownianMap.Quadrangulations.SameContour
public import BrownianMap.Quadrangulations.SliceTraversal
import BrownianMap.Limits.LowBlockTemplate
import BrownianMap.Limits.EventLimit
import all BrownianMap.Geodesics.SegmentLimit
import all BrownianMap.Geodesics.ConfluenceLimit
import all BrownianMap.Quadrangulations.ScaleShape

/-!
# Good blocks

The weight of the good blocks at scale `R` is bounded below by a constant times `R⁻²`, uniformly in
the confluence error.
-/

@[expose] public section

open MeasureTheory
open Set
open Topology
open scoped unitInterval
open Filter
open scoped ENNReal

namespace BrownianMap

private def contourHeight (T : IncrementTree) (i : ℕ) : ℕ :=
  (T.contourHeights 0).getD i 0

private def contourLabel (T : IncrementTree) (i : ℕ) : ℤ :=
  (T.contourLabels 0).getD i 0

private lemma contourHeight_zero (T : IncrementTree) : contourHeight T 0 = 0 :=
  (IncrementTree.isDistanceTable T).height_zero

private lemma contourHeight_last (T : IncrementTree) :
    contourHeight T (2 * T.numNodes) = 0 :=
  (IncrementTree.isDistanceTable T).height_last

private lemma contourHeight_step (T : IncrementTree) {i : ℕ} (hi : i < 2 * T.numNodes) :
    |((contourHeight T (i + 1) : ℕ) : ℤ) - ((contourHeight T i : ℕ) : ℤ)| = 1 :=
  (IncrementTree.isDistanceTable T).height_step i hi

private lemma contourHeight_step_disj (T : IncrementTree) {i : ℕ} (hi : i < 2 * T.numNodes) :
    contourHeight T (i + 1) = contourHeight T i + 1 ∨
      contourHeight T i = contourHeight T (i + 1) + 1 := by
  have h := contourHeight_step T hi
  rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)] at h
  omega

private lemma exists_height_between (H : ℕ → ℕ) : ∀ {a b k : ℕ}, a ≤ b →
    (∀ q, a ≤ q → q < b → H (q + 1) = H q + 1 ∨ H q = H (q + 1) + 1) →
    H a ≤ k → k ≤ H b → ∃ q, a ≤ q ∧ q ≤ b ∧ H q = k := by
  intro a b
  induction b with
  | zero =>
      intro k hab _ hlo hhi
      have ha0 : a = 0 := Nat.le_zero.mp hab
      subst ha0
      exact ⟨0, le_rfl, le_rfl, le_antisymm hlo hhi⟩
  | succ b ih =>
      intro k hab hstep hlo hhi
      rcases lt_or_eq_of_le hab with hlt | heq
      · have hab' : a ≤ b := by omega
        by_cases hle : k ≤ H b
        · obtain ⟨q, hq1, hq2, hq3⟩ :=
            ih (k := k) hab' (fun q h1 h2 => hstep q h1 (by omega)) hlo hle
          exact ⟨q, hq1, by omega, hq3⟩
        · have hltk : H b < k := Nat.lt_of_not_ge hle
          have hstepb := hstep b hab' (by omega)
          rcases hstepb with hup | hdown
          · have hk : H (b + 1) = k := by omega
            exact ⟨b + 1, by omega, le_rfl, hk⟩
          · omega
      · have hhi' : k ≤ H a := by rw [heq]; exact hhi
        exact ⟨a, le_rfl, by omega, le_antisymm hlo hhi'⟩

private lemma exists_height_between_desc (H : ℕ → ℕ) : ∀ {a b k : ℕ}, a ≤ b →
    (∀ q, a ≤ q → q < b → H (q + 1) = H q + 1 ∨ H q = H (q + 1) + 1) →
    H b ≤ k → k ≤ H a → ∃ q, a ≤ q ∧ q ≤ b ∧ H q = k := by
  intro a b
  induction b with
  | zero =>
      intro k hab _ hlo hhi
      have ha0 : a = 0 := Nat.le_zero.mp hab
      subst ha0
      exact ⟨0, le_rfl, le_rfl, le_antisymm hlo hhi⟩
  | succ b ih =>
      intro k hab hstep hlo hhi
      rcases lt_or_eq_of_le hab with hlt | heq
      · have hab' : a ≤ b := by omega
        by_cases hkb : k < H b
        · have hstepb := hstep b hab' (by omega)
          have hnext : H (b + 1) = k := by
            rcases hstepb with hup | hdown <;> omega
          exact ⟨b + 1, by omega, le_rfl, hnext⟩
        · have hbk : H b ≤ k := by omega
          obtain ⟨q, hq1, hq2, hq3⟩ :=
            ih (k := k) hab' (fun q h1 h2 => hstep q h1 (by omega)) hbk hhi
          exact ⟨q, hq1, by omega, hq3⟩
      · have hlo' : H a ≤ k := by rwa [heq]
        exact ⟨a, le_rfl, by omega, le_antisymm hlo' hhi⟩

private lemma exists_last_height_of_le (T : IncrementTree) {s k : ℕ}
    (hsN : s ≤ 2 * T.numNodes) (hk : k ≤ contourHeight T s) :
    ∃ π ≤ s, contourHeight T π = k ∧
      ∀ p, π < p → p ≤ s → k < contourHeight T p := by
  classical
  let H : ℕ → ℕ := contourHeight T
  have hH0 : H 0 = 0 := contourHeight_zero T
  have hstep' : ∀ q, 0 ≤ q → q < s →
      H (q + 1) = H q + 1 ∨ H q = H (q + 1) + 1 := by
    intro q _ hq
    exact contourHeight_step_disj T (by omega)
  obtain ⟨p, -, hp2, hp3⟩ :=
    exists_height_between H (a := 0) (b := s) (k := k) (Nat.zero_le _) hstep'
      (by omega) hk
  let π := Nat.findGreatest (fun p => H p = k) s
  have hπH : H π = k :=
    Nat.findGreatest_spec (P := fun p => H p = k) (n := s) (m := p) hp2 hp3
  have hπs : π ≤ s := Nat.findGreatest_le s
  refine ⟨π, hπs, hπH, ?_⟩
  intro q hπq hqs
  have hqne : H q ≠ k :=
    Nat.findGreatest_is_greatest (P := fun p => H p = k) (k := q) hπq hqs
  rcases lt_or_ge (H q) k with hlt | hge
  · obtain ⟨r, hqr, hrs, hrk⟩ :=
      exists_height_between H (a := q) (b := s) (k := k) hqs
        (fun t ht1 ht2 => hstep' t (by omega) ht2) (le_of_lt hlt) hk
    have hπr : π < r := by omega
    exact absurd hrk
      (Nat.findGreatest_is_greatest (P := fun p => H p = k) (k := r) hπr hrs)
  · exact lt_of_le_of_ne hge (Ne.symm hqne)

private lemma exists_first_height_of_gt (T : IncrementTree) {s k : ℕ}
    (hsN : s ≤ 2 * T.numNodes) (hk : k < contourHeight T s) :
    ∃ β, s ≤ β ∧ β ≤ 2 * T.numNodes ∧ contourHeight T β = k ∧
      ∀ p, s ≤ p → p < β → k < contourHeight T p := by
  classical
  let H : ℕ → ℕ := fun p => contourHeight T p
  have hlast : H (2 * T.numNodes) = 0 := contourHeight_last T
  have hstep : ∀ q, s ≤ q → q < 2 * T.numNodes →
      H (q + 1) = H q + 1 ∨ H q = H (q + 1) + 1 := by
    intro q _ hq
    exact contourHeight_step_disj T hq
  obtain ⟨p, hsp, hpN, hpk⟩ :=
    exists_height_between_desc H (a := s) (b := 2 * T.numNodes) (k := k) hsN
      hstep (by rw [hlast]; omega) (le_of_lt hk)
  let β := Nat.find (p := fun q => s ≤ q ∧ H q = k) ⟨p, hsp, hpk⟩
  have hβspec := Nat.find_spec (p := fun q => s ≤ q ∧ H q = k) ⟨p, hsp, hpk⟩
  have hβN : β ≤ 2 * T.numNodes := by
    have hmin : β ≤ p := Nat.find_min' _ ⟨hsp, hpk⟩
    omega
  refine ⟨β, hβspec.1, hβN, hβspec.2, ?_⟩
  intro q hsq hqβ
  have hqne : H q ≠ k := fun hqk => by
    have hle : β ≤ q := Nat.find_min' _ ⟨hsq, hqk⟩
    omega
  rcases lt_or_ge (H q) k with hqlt | hqge
  · obtain ⟨r, hsr, hrq, hrk⟩ :=
      exists_height_between_desc H (a := s) (b := q) (k := k) (by omega)
        (fun t ht1 ht2 => hstep t (by omega) (by omega)) (le_of_lt hqlt) (le_of_lt hk)
    have hβr : β ≤ r := Nat.find_min' _ ⟨hsr, hrk⟩
    omega
  · exact lt_of_le_of_ne hqge (Ne.symm hqne)

private lemma interpolate_le_of_adjacent_grid (N : ℕ) (a : ℕ → ℝ) {s : I} {k : ℕ}
    (hk : k < N) (hs0 : (k : ℝ) ≤ (N : ℝ) * (s : ℝ))
    (hs1 : (N : ℝ) * (s : ℝ) ≤ ((k + 1 : ℕ) : ℝ)) {B : ℝ}
    (hak : a k ≤ B) (hak1 : a (k + 1) ≤ B) :
    interpolate N a s ≤ B := by
  have hterm : ∀ i ∈ Finset.range (N + 1),
      a i * tent ((N : ℝ) * (s : ℝ) - i) ≤ B * tent ((N : ℝ) * (s : ℝ) - i) := by
    intro i hi
    have hiN : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases hik : i = k
    · subst hik
      exact mul_le_mul_of_nonneg_right hak (tent_nonneg' _)
    · by_cases hik1 : i = k + 1
      · subst hik1
        exact mul_le_mul_of_nonneg_right hak1 (tent_nonneg' _)
      · have hzero : tent ((N : ℝ) * (s : ℝ) - i) = 0 := by
          rw [tent_eq_zero_of_one_le_abs']
          rcases lt_or_gt_of_ne hik with hlt | hgt
          · have hile : i + 1 ≤ k := by omega
            have hnonneg : 0 ≤ (N : ℝ) * (s : ℝ) - i := by
              have : (i : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hile
              linarith
            rw [abs_of_nonneg hnonneg]
            have : (i : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hile
            linarith
          · have hkgt : k + 1 < i := by omega
            have hge : (k + 1 : ℕ) + 1 ≤ i := by omega
            have : ((k + 1 : ℕ) : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hge
            have hnonpos : (N : ℝ) * (s : ℝ) - i ≤ 0 := by linarith
            rw [abs_of_nonpos hnonpos]
            linarith
        rw [hzero, mul_zero, mul_zero]
  calc
    interpolate N a s = ∑ i ∈ Finset.range (N + 1),
        a i * tent ((N : ℝ) * (s : ℝ) - i) := rfl
    _ ≤ ∑ i ∈ Finset.range (N + 1), B * tent ((N : ℝ) * (s : ℝ) - i) :=
        Finset.sum_le_sum hterm
    _ = B * ∑ i ∈ Finset.range (N + 1), tent ((N : ℝ) * (s : ℝ) - i) := by
        rw [Finset.mul_sum]
    _ = B := by rw [sum_tent_range' N s, mul_one]

private lemma exists_grid_height_gt {n : ℕ} (T : IncrementTreeWithEdges n) (hn : 0 < n)
    {c : I} (hc1 : (c : ℝ) < 1) {b : ℝ} (hb : b < T.scaledContour c) :
    ∃ i0, i0 ≤ 2 * n ∧
      b * √(2 * n) < (contourHeight T.1 i0 : ℝ) ∧
      ⌊((2 * n : ℕ) : ℝ) * (c : ℝ)⌋₊ ≤ i0 ∧
      i0 ≤ ⌊((2 * n : ℕ) : ℝ) * (c : ℝ)⌋₊ + 1 := by
  classical
  let N : ℕ := 2 * n
  let f : ℕ := ⌊(N : ℝ) * (c : ℝ)⌋₊
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    dsimp [N]
    exact_mod_cast (show 0 < 2 * n by omega)
  have hsqrt_pos : 0 < √(N : ℝ) := Real.sqrt_pos.mpr hNpos
  have hc0 : (0 : ℝ) ≤ (c : ℝ) := c.2.1
  have hNc_nonneg : 0 ≤ (N : ℝ) * (c : ℝ) := mul_nonneg hNpos.le hc0
  have hf_le : (f : ℝ) ≤ (N : ℝ) * (c : ℝ) := Nat.floor_le hNc_nonneg
  have hf_ltN : f < N := by
    have hlt : (f : ℝ) < (N : ℝ) := by
      have : (N : ℝ) * (c : ℝ) < (N : ℝ) := by nlinarith
      linarith
    exact_mod_cast hlt
  have hNc_lt : (N : ℝ) * (c : ℝ) < (f : ℝ) + 1 := Nat.lt_floor_add_one _
  have hsqrt_eq : √(N : ℝ) = √(2 * (n : ℝ)) := by simp [N]
  have hsc : T.scaledContour c =
      (√(N : ℝ))⁻¹ * interpolate N (fun i => (contourHeight T.1 i : ℝ)) c := by
    dsimp [contourHeight]
    rw [IncrementTreeWithEdges.scaledContour, IncrementTreeWithEdges.contourFunction_plane,
      ContinuousMap.smul_apply, smul_eq_mul]
    rw [hsqrt_eq]
  have hchoose : (b * √(N : ℝ) < (contourHeight T.1 f : ℝ)) ∨
      (b * √(N : ℝ) < (contourHeight T.1 (f + 1) : ℝ)) := by
    by_contra hnot
    have h1 : (contourHeight T.1 f : ℝ) ≤ b * √(N : ℝ) :=
      le_of_not_gt (fun h => hnot (Or.inl h))
    have h2 : (contourHeight T.1 (f + 1) : ℝ) ≤ b * √(N : ℝ) :=
      le_of_not_gt (fun h => hnot (Or.inr h))
    have hle := interpolate_le_of_adjacent_grid N
      (fun i => (contourHeight T.1 i : ℝ)) (s := c) (k := f) hf_ltN
      (by simpa [N] using hf_le) (by simpa [N] using hNc_lt.le) h1 h2
    have hcontra : T.scaledContour c ≤ b := by
      rw [hsc]
      calc
        (√(N : ℝ))⁻¹ * interpolate N (fun i => (contourHeight T.1 i : ℝ)) c
            ≤ (√(N : ℝ))⁻¹ * (b * √(N : ℝ)) :=
              mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hsqrt_pos.le)
        _ = b := by
          calc
            (√(N : ℝ))⁻¹ * (b * √(N : ℝ)) = b * ((√(N : ℝ))⁻¹ * √(N : ℝ)) := by ring
            _ = b * 1 := by rw [inv_mul_cancel₀ hsqrt_pos.ne']
            _ = b := by ring
    exact (not_lt_of_ge hcontra) hb
  rcases hchoose with hf | hf1
  · rw [hsqrt_eq] at hf
    refine ⟨f, ?_, hf, le_rfl, Nat.le_succ f⟩
    simpa [f, N] using hf_ltN.le
  · rw [hsqrt_eq] at hf1
    refine ⟨f + 1, ?_, hf1, Nat.le_succ f, le_rfl⟩
    simpa [f, N] using hf_ltN

private lemma le_mul_inv_of_pos {s x k : ℝ} (hs : 0 < s) (h : x * s ≤ k) :
    x ≤ s⁻¹ * k := by
  calc
    x = x * (s * s⁻¹) := by rw [mul_inv_cancel₀ hs.ne', mul_one]
    _ = (x * s) * s⁻¹ := by ring
    _ ≤ k * s⁻¹ := mul_le_mul_of_nonneg_right h (inv_nonneg.mpr hs.le)
    _ = s⁻¹ * k := by ring

private lemma mul_inv_le_of_pos {s x k : ℝ} (hs : 0 < s) (h : k ≤ x * s) :
    s⁻¹ * k ≤ x := by
  calc
    s⁻¹ * k ≤ s⁻¹ * (x * s) := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hs.le)
    _ = x * (s⁻¹ * s) := by ring
    _ = x := by rw [inv_mul_cancel₀ hs.ne', mul_one]

private lemma sqrt_two_mul_nat (n : ℕ) :
    √(((2 * n : ℕ) : ℝ)) = √(2 * (n : ℝ)) := by
  congr 1
  push_cast
  ring

private lemma exists_block_segment {n : ℕ} (T : IncrementTreeWithEdges n) (hn : 0 < n)
    {τ : I} {lam h₁ h₂ κ d w : ℝ} {c : I} {k : ℕ}
    (hc1 : (c : ℝ) < 1)
    (hk1 : h₁ * √(((2 * n : ℕ) : ℝ)) ≤ (k : ℝ))
    (hk2 : (k : ℝ) ≤ h₂ * √(((2 * n : ℕ) : ℝ)))
    {i0 : ℕ} (hi0N : i0 ≤ 2 * n)
    (hi0gt : h₂ * √(((2 * n : ℕ) : ℝ)) < (contourHeight T.1 i0 : ℝ))
    (hi0lo : ⌊((2 * n : ℕ) : ℝ) * (c : ℝ)⌋₊ ≤ i0)
    (hi0hi : i0 ≤ ⌊((2 * n : ℕ) : ℝ) * (c : ℝ)⌋₊ + 1)
    (hUblock : ∀ a b : I, a ≤ c → c ≤ b →
      T.scaledContour a = T.scaledContour b → h₁ ≤ T.scaledContour a →
      T.scaledContour a ≤ h₂ → (∀ r ∈ Icc a b, T.scaledContour a ≤ T.scaledContour r) →
      κ ≤ (b : ℝ) - (a : ℝ) ∧ (b : ℝ) - (a : ℝ) ≤ 1 - κ ∧
        ∃ o m : I, IsLowBlock τ lam T.scaledContour T.scaledLabels a b o m ∧
          |T.scaledLabels a - T.scaledLabels o - d| ≤ w / 2) :
    ∃ (α β : ℕ) (T₀ J : IncrementTree) (μ : ℕ),
      α < i0 ∧ i0 < β ∧ β ≤ 2 * n ∧ contourHeight T.1 α = k ∧
      T.1 = IncrementTree.graft T₀ α J ∧ α ≤ 2 * T₀.numNodes ∧
      β = α + 2 * J.numNodes ∧
      J.IsPlanted ∧
      T.IsLowSegment τ lam α β μ ∧
      |distanceScale n * (μ : ℝ) - d| ≤ w / 2 ∧
      κ ≤ ((β : ℝ) - (α : ℝ)) / (((2 * n : ℕ) : ℝ)) ∧
      ((β : ℝ) - (α : ℝ)) / (((2 * n : ℕ) : ℝ)) ≤ 1 - κ := by
  classical
  let N : ℕ := 2 * n
  have hNposN : 0 < N := by
    dsimp [N]
    omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNposN
  have hNpos2 : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by
    simpa [N] using hNpos
  have hsqrt_pos : 0 < √(2 * (n : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have hkN : k < contourHeight T.1 i0 := by
    have h : (k : ℝ) < (contourHeight T.1 i0 : ℝ) := lt_of_le_of_lt hk2 hi0gt
    exact_mod_cast h
  obtain ⟨α, hαle, hαk, hαafter⟩ := exists_last_height_of_le T.1 (by simpa [T.2] using hi0N) hkN.le
  obtain ⟨β, hi0leβ, hβN, hβk, hβbefore⟩ :=
    exists_first_height_of_gt T.1 (by simpa [T.2] using hi0N) hkN
  have hαi0 : α < i0 := by
    refine lt_of_le_of_ne hαle ?_
    intro h
    rw [h] at hαk
    rw [hαk] at hkN
    omega
  have hi0β : i0 < β := by
    refine lt_of_le_of_ne hi0leβ ?_
    intro h
    rw [← h] at hβk
    rw [hβk] at hkN
    omega
  have hαβ : α ≤ β := by omega
  have hmin : ∀ q, α ≤ q → q ≤ β → contourHeight T.1 α ≤ contourHeight T.1 q := by
    intro q hαq hqβ
    rw [hαk]
    by_cases hqα : q = α
    · subst hqα
      rw [hαk]
    · by_cases hqβ' : q = β
      · subst hqβ'
        rw [hβk]
      · have hαqlt : α < q := lt_of_le_of_ne hαq (fun h => hqα h.symm)
        have hqβlt : q < β := lt_of_le_of_ne hqβ (fun h => hqβ' h)
        by_cases hqi0 : q ≤ i0
        · exact (hαafter q hαqlt hqi0).le
        · have hi0q : i0 ≤ q := le_of_lt (lt_of_not_ge hqi0)
          exact (hβbefore q hi0q hqβlt).le
  let f : ℕ := ⌊((2 * n : ℕ) : ℝ) * (c : ℝ)⌋₊
  have hf_le : (f : ℝ) ≤ ((2 * n : ℕ) : ℝ) * (c : ℝ) := by
    dsimp [f]
    exact Nat.floor_le (mul_nonneg hNpos2.le c.2.1)
  have hf_lt : ((2 * n : ℕ) : ℝ) * (c : ℝ) < (f : ℝ) + 1 := Nat.lt_floor_add_one _
  have hfN : f ≤ N := by
    have hlt : (f : ℝ) < (N : ℝ) := by
      have hc : ((2 * n : ℕ) : ℝ) * (c : ℝ) < ((2 * n : ℕ) : ℝ) := by
        have := hNpos2
        nlinarith [c.2.1, hc1]
      have hleN : ((2 * n : ℕ) : ℝ) = (N : ℝ) := by simp [N]
      linarith
    exact_mod_cast hlt.le
  have hαN : α ≤ N := by omega
  have hαN' : α ≤ 2 * n := by omega
  have hβN' : β ≤ 2 * n := by omega
  let a : I := segGridPoint N α hαN
  let b : I := segGridPoint N β (by simpa [N] using hβN')
  have ha_mul : ((2 * n : ℕ) : ℝ) * (a : ℝ) = (α : ℝ) := by
    have h := mul_segGridPoint N α hαN
    simpa [a, N] using h
  have hb_mul : ((2 * n : ℕ) : ℝ) * (b : ℝ) = (β : ℝ) := by
    have h := mul_segGridPoint N β (by simpa [N] using hβN')
    simpa [b, N] using h
  have hsc_a : T.scaledContour a = (√(2 * (n : ℝ)))⁻¹ * (k : ℝ) := by
    have hkα : ((T.1.contourHeights 0).getD α 0) = k := by
      simpa [contourHeight] using hαk
    have h := IncrementTreeWithEdges.scaledContour_apply_of_eq T hαN' ha_mul
    rw [hkα] at h
    exact h
  have hsc_b : T.scaledContour b = (√(2 * (n : ℝ)))⁻¹ * (k : ℝ) := by
    have hkβ : ((T.1.contourHeights 0).getD β 0) = k := by
      simpa [contourHeight] using hβk
    have h := IncrementTreeWithEdges.scaledContour_apply_of_eq T hβN' hb_mul
    rw [hkβ] at h
    exact h
  have ha_le_c : a ≤ c := by
    have hαf : α ≤ f := by omega
    have hgrid := segGridPoint_mono hαf hαN hfN
    have hfc : segGridPoint N f hfN ≤ c := by
      show (segGridPoint N f hfN : ℝ) ≤ (c : ℝ)
      rw [segGridPoint_coe]
      exact (div_le_iff₀ hNpos).mpr (by
        rw [mul_comm]
        simpa [N] using hf_le)
    exact le_trans (by simpa [a] using hgrid) hfc
  have hc_le_b : c ≤ b := by
    have hf1N : f + 1 ≤ N := by omega
    have hf1β : f + 1 ≤ β := by omega
    have hcf : c ≤ segGridPoint N (f + 1) hf1N := by
      show (c : ℝ) ≤ (segGridPoint N (f + 1) hf1N : ℝ)
      rw [segGridPoint_coe]
      exact le_of_lt ((lt_div_iff₀ hNpos).mpr (by
        rw [mul_comm]
        simpa [N] using hf_lt))
    have hgrid := segGridPoint_mono hf1β hf1N (by simpa [N] using hβN')
    exact le_trans hcf (by simpa [b] using hgrid)
  have ha_le_b : a ≤ b := by
    exact segGridPoint_mono hαβ hαN (by simpa [N] using hβN')
  have hmid : ∀ r ∈ Icc a b, T.scaledContour a ≤ T.scaledContour r := by
    intro r hr
    have hH : ∀ q, α ≤ q → q ≤ β →
        contourHeight T.1 α ≤ contourHeight T.1 q := hmin
    have hs0 : (α : ℝ) ≤ (((2 * n : ℕ) : ℝ)) * (r : ℝ) := by
      have hr' : (a : ℝ) ≤ (r : ℝ) := hr.1
      calc
        (α : ℝ) = (((2 * n : ℕ) : ℝ)) * (a : ℝ) := ha_mul.symm
        _ ≤ (((2 * n : ℕ) : ℝ)) * (r : ℝ) :=
          mul_le_mul_of_nonneg_left hr' hNpos2.le
    have hs1 : (((2 * n : ℕ) : ℝ)) * (r : ℝ) ≤ (β : ℝ) := by
      have hr' : (r : ℝ) ≤ (b : ℝ) := hr.2
      calc
        (((2 * n : ℕ) : ℝ)) * (r : ℝ) ≤ (((2 * n : ℕ) : ℝ)) * (b : ℝ) :=
          mul_le_mul_of_nonneg_left hr' hNpos2.le
        _ = (β : ℝ) := hb_mul
    have hge := scaledContour_ge_grid_left T hn (i₀ := α) (i₁ := β) hαN' hH hs0 hs1
    simpa [a, N] using hge
  have he_a_eq_b : T.scaledContour a = T.scaledContour b := by
    rw [hsc_a, hsc_b]
  have hlow_a : h₁ ≤ T.scaledContour a := by
    rw [hsc_a]
    have hk1' : h₁ * √(2 * (n : ℝ)) ≤ (k : ℝ) := by
      simpa [sqrt_two_mul_nat] using hk1
    exact le_mul_inv_of_pos hsqrt_pos hk1'
  have hhigh_a : T.scaledContour a ≤ h₂ := by
    rw [hsc_a]
    have hk2' : (k : ℝ) ≤ h₂ * √(2 * (n : ℝ)) := by
      simpa [sqrt_two_mul_nat] using hk2
    exact mul_inv_le_of_pos hsqrt_pos hk2'
  obtain ⟨hκle, hκge, o, m, hblock, hdepth_close⟩ := hUblock a b ha_le_c hc_le_b
    he_a_eq_b hlow_a hhigh_a hmid
  -- The discrete least label of the segment.
  let M : ℕ := β - α
  let L : ℕ → ℤ := fun p => contourLabel T.1 (α + p)
  obtain ⟨j0, hj0M, hLmin⟩ := exists_min_corner' L M
  let m0 : ℤ := L j0
  let μ : ℕ := (contourLabel T.1 α - m0).toNat
  have hm0le : m0 ≤ contourLabel T.1 α := by
    simpa [L, m0] using hLmin 0 (Nat.zero_le M)
  have hμcast : (μ : ℤ) = contourLabel T.1 α - m0 := by
    dsimp [μ]
    exact Int.toNat_of_nonneg (sub_nonneg.mpr hm0le)
  let cseg := contourSegment (cornerVertex T.1.plane) α M
  let ℓ' : {v : T.1.plane.Vertex // ∃ q ≤ M, cornerVertex T.1.plane (α + q) = v} → ℤ :=
    T.1.vertexLabel ∘ Subtype.val
  have hseg0val : (cseg 0).val = cornerVertex T.1.plane α := by
    change cornerVertex T.1.plane (α + min 0 M) = _
    have hmin0 : min 0 M = 0 := Nat.min_eq_left (Nat.zero_le M)
    rw [hmin0, add_zero]
  have hℓ0 : ℓ' (cseg 0) = contourLabel T.1 α := by
    change T.1.vertexLabel (cseg 0).val = _
    rw [hseg0val]
    exact IncrementTree.vertexLabel_cornerVertex T.1 α
  have htarget : ℓ' (cseg 0) - (μ : ℤ) = m0 := by
    rw [hℓ0, hμcast]
    ring
  have hmem : m0 ∈ Set.range ℓ' := by
    refine ⟨cseg j0, ?_⟩
    have hvalj : (cseg j0).val = cornerVertex T.1.plane (α + j0) := by
      change cornerVertex T.1.plane (α + min j0 M) = _
      rw [Nat.min_eq_left hj0M]
    change T.1.vertexLabel (cseg j0).val = m0
    rw [hvalj]
    exact IncrementTree.vertexLabel_cornerVertex T.1 (α + j0)
  have hleast : ∀ y ∈ Set.range ℓ', m0 ≤ y := by
    rintro y ⟨v, rfl⟩
    obtain ⟨q, hqM, hvq⟩ := v.2
    have hval : v.val = cornerVertex T.1.plane (α + q) := hvq.symm
    change m0 ≤ T.1.vertexLabel v
    rw [hval, IncrementTree.vertexLabel_cornerVertex]
    exact hLmin q hqM
  have hdepth : IsDepth cseg ℓ' μ := by
    unfold IsDepth
    rw [htarget]
    exact ⟨hmem, hleast⟩
  have hseg : T.IsLowSegment τ lam α β μ := by
    refine
      { left_le_right := hαβ
        right_le := hβN'
        height_eq := by
          change contourHeight T.1 α = contourHeight T.1 β
          rw [hαk, hβk]
        height_le := by
          intro q hαq hqβ
          simpa [contourHeight] using hmin q hαq hqβ
        exists_isLowBlock := ?_
        isDepth := hdepth }
    refine ⟨a, b, o, m, ha_mul, hb_mul, hblock⟩
  -- The depth read from the least label of the block.
  let ℓ0 : {v : T.1.plane.Vertex // ∃ q ≤ M, cornerVertex T.1.plane (α + q) = v} → ℤ :=
    T.1.vertexLabel ∘ Subtype.val
  have hzo_eq := IncrementTreeWithEdges.IsLowSegment.scaledLabels_eq_min hseg (n := n) hn
    (by simpa [N] using ha_mul) (by simpa [N] using hb_mul) hblock
  have hza : T.scaledLabels a = distanceScale n * (contourLabel T.1 α : ℝ) := by
    have h := scaledLabels_apply_grid T hαN'
    simpa [a, contourLabel, N] using h
  have hdiff : T.scaledLabels a - T.scaledLabels o = distanceScale n * (μ : ℝ) := by
    rw [hza, hzo_eq]
    have hcast : (((((T.1.contourLabels 0).getD α 0) - (μ : ℤ) : ℤ)) : ℝ) =
        (contourLabel T.1 α : ℝ) - (μ : ℝ) := by
      simp [contourLabel]
    rw [hcast]
    ring
  have hdepth_close' : |distanceScale n * (μ : ℝ) - d| ≤ w / 2 := by
    have h := hdepth_close
    rw [← hdiff]
    exact h
  -- Grafting decomposition at the two visits of height `k`.
  obtain ⟨T₀, J, hTeq, hαT₀, hbeq⟩ :=
    IncrementTree.exists_eq_graft T.1 hαβ (by simpa [T.2] using hβN')
      (by
        change contourHeight T.1 α = contourHeight T.1 β
        rw [hαk, hβk])
      (by
        intro q hαq hqβ
        simpa [contourHeight] using hmin q hαq hqβ)
  have hJplant : J.IsPlanted := by
    rw [IncrementTree.isPlanted_iff]
    refine ⟨?_, ?_⟩
    · omega
    · intro q hq0 hq2
      have hqM : α + q ≤ 2 * (T₀.numNodes + J.numNodes) := by omega
      have hg := IncrementTree.getD_contourHeights_graft T₀ J hαT₀ (i := α + q) hqM
      rw [ite_eq_right (by omega : ¬ α + q < α),
        ite_eq_left (by omega : α + q ≤ α + 2 * J.numNodes),
        Nat.add_sub_cancel_left] at hg
      have hTval : contourHeight T.1 (α + q) =
          contourHeight T₀ α + contourHeight J q := by
        rw [hTeq]
        exact hg
      have hg0 := IncrementTree.getD_contourHeights_graft T₀ J hαT₀ (i := α)
        (by omega : α ≤ 2 * (T₀.numNodes + J.numNodes))
      rw [ite_eq_right (by omega : ¬ α < α),
        ite_eq_left (by omega : α ≤ α + 2 * J.numNodes),
        Nat.sub_self] at hg0
      have hzeroJ : (J.contourHeights 0).getD 0 0 = 0 := contourHeight_zero J
      rw [hzeroJ, add_zero] at hg0
      have hT0α : contourHeight T₀ α = k := by
        have hTα : ((T.1.contourHeights 0).getD α 0) = k := by
          simpa [contourHeight] using hαk
        rw [hTeq] at hTα
        rw [hg0] at hTα
        change ((T₀.contourHeights 0).getD α 0) = k
        exact hTα
      have hgt : k < contourHeight T.1 (α + q) := by
        by_cases hleq : α + q ≤ i0
        · exact hαafter (α + q) (by omega) hleq
        · exact hβbefore (α + q) (by omega) (by omega)
      rw [hTval, hT0α] at hgt
      change 0 < contourHeight J q
      omega
  have ha_div : (a : ℝ) = (α : ℝ) / ((2 * n : ℕ) : ℝ) := by
    rw [eq_div_iff hNpos2.ne']
    rw [mul_comm]
    exact ha_mul
  have hb_div : (b : ℝ) = (β : ℝ) / ((2 * n : ℕ) : ℝ) := by
    rw [eq_div_iff hNpos2.ne']
    rw [mul_comm]
    exact hb_mul
  have hba_eq : (b : ℝ) - (a : ℝ) =
      ((β : ℝ) - (α : ℝ)) / ((2 * n : ℕ) : ℝ) := by
    rw [hb_div, ha_div]
    ring
  have hTαk : contourHeight T.1 α = k := hαk
  refine ⟨α, β, T₀, J, μ, hαi0, hi0β, hβN', hTαk, hTeq, hαT₀, hbeq, hJplant, hseg,
    hdepth_close', ?_, ?_⟩
  · calc
      κ ≤ (b : ℝ) - (a : ℝ) := hκle
      _ = ((β : ℝ) - (α : ℝ)) / ((2 * n : ℕ) : ℝ) := hba_eq
  · calc
      ((β : ℝ) - (α : ℝ)) / ((2 * n : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) := hba_eq.symm
      _ ≤ 1 - κ := hκge

private lemma contourHeight_eq_zero_of_gt (T : IncrementTree) {i : ℕ}
    (hi : 2 * T.numNodes < i) : contourHeight T i = 0 := by
  unfold contourHeight
  apply List.getD_eq_default
  rw [IncrementTree.length_contourHeights]
  omega

private lemma distanceScale_pos_n {n : ℕ} (hn : 0 < n) : 0 < distanceScale n := by
  unfold distanceScale
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  exact Real.rpow_pos_of_pos (div_pos (by norm_num) (by positivity)) _

private lemma contourHeight_le_of_scaledContour_le {n : ℕ} (T : IncrementTreeWithEdges n)
    (hn : 0 < n) {B : ℝ} (hB : ∀ s, T.scaledContour s ≤ B) {i : ℕ} (hi : i ≤ 2 * n) :
    (contourHeight T.1 i : ℝ) ≤ B * √(2 * (n : ℝ)) := by
  let s : I := segGridPoint (2 * n) i hi
  have hm := mul_segGridPoint (2 * n) i hi
  have hval := IncrementTreeWithEdges.scaledContour_apply_of_eq T hi hm
  have hle := hB s
  rw [hval] at hle
  have hsqrt : 0 < √(2 * (n : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have hmul := mul_le_mul_of_nonneg_right hle hsqrt.le
  calc
    (contourHeight T.1 i : ℝ) = ((√(2 * (n : ℝ)))⁻¹ * (contourHeight T.1 i : ℝ)) *
        √(2 * (n : ℝ)) := by
      field_simp [hsqrt.ne']
    _ ≤ B * √(2 * (n : ℝ)) := by simpa [s, contourHeight] using hmul

private lemma isGoodBlock_of_segment {q c₁ c₂ c₃ η δ κ d w R : ℝ} {τ : I} {lam : ℝ}
    {n : ℕ} (T : IncrementTreeWithEdges n) {α β μ : ℕ} {T₀ J : IncrementTree}
    (hseg : T.IsLowSegment τ lam α β μ)
    (hTeq : T.1 = IncrementTree.graft T₀ α J)
    (hαT₀ : α ≤ 2 * T₀.numNodes) (hbeq : β = α + 2 * J.numNodes)
    (hJplant : J.IsPlanted)
    (hκnum : κ * R ^ 4 ≤ (J.numNodes : ℝ))
    (hnum : ((J.numNodes : ℕ) : ℝ) ≤ 2 * R ^ 4)
    (hheight : ∀ i, ((contourHeight J i : ℕ) : ℝ) ≤ 5 * R ^ 2)
    (hμR : |(μ : ℝ) - d * R| ≤ w * R)
    (hLseg : IsLeftConfluent (contourSegment (cornerVertex T.1.plane) α (β - α))
      (β - α) (T.1.vertexLabel ∘ Subtype.val) μ
      ⌈q * R⌉₊ ⌈4 * q * R⌉₊ ⌊c₁ * R⌋₊ ⌈c₂ * R⌉₊ ⌈δ * R⌉₊)
    (hRseg : IsRightConfluent (contourSegment (cornerVertex T.1.plane) α (β - α))
      (β - α) (T.1.vertexLabel ∘ Subtype.val) μ
      ⌈q * R⌉₊ ⌈4 * q * R⌉₊ ⌊c₁ * R⌋₊ ⌈c₂ * R⌉₊ ⌈δ * R⌉₊)
    (hGseg : IsGate (contourSegment (cornerVertex T.1.plane) α (β - α))
      (β - α) (T.1.vertexLabel ∘ Subtype.val) μ ⌈η * R⌉₊ ⌊8 * q * R⌋₊ ⌈c₃ * R⌉₊) :
    IsGoodBlock q c₁ c₂ c₃ η δ κ d w R J := by
  have hM : β - α = 2 * J.numNodes := by omega
  let cS := contourSegment (cornerVertex T.1.plane) α (2 * J.numNodes)
  let ℓS : {v : T.1.plane.Vertex // ∃ q ≤ 2 * J.numNodes,
      cornerVertex T.1.plane (α + q) = v} → ℤ :=
    T.1.vertexLabel ∘ Subtype.val
  have hsame : IsSameContour (cornerVertex J.plane) J.vertexLabel cS ℓS
      (2 * J.numNodes) ((T₀.contourLabels 0).getD α 0) := by
    have h := IncrementTree.isSameContour_graft T₀ J hαT₀
    rw [← hTeq] at h
    exact h
  have hJlab : IsLabelledContour (cornerVertex J.plane) (2 * J.numNodes) J.vertexLabel :=
    isLabelledContour_cornerVertex_vertexLabel' J
  have hSlab : IsLabelledContour cS (2 * J.numNodes) ℓS := by
    have h := isLabelledContour_segment hseg
    rw [hM] at h
    exact h
  have hdepth_seg : IsDepth (contourSegment (cornerVertex T.1.plane) α (β - α))
      (T.1.vertexLabel ∘ Subtype.val) μ := hseg.isDepth
  rw [hM] at hdepth_seg
  have hdepth : IsDepth (cornerVertex J.plane) J.vertexLabel μ :=
    (IsSameContour.isDepth_iff hsame hJlab hSlab).mp (by simpa [cS, ℓS] using hdepth_seg)
  have hL' : IsLeftConfluent cS (2 * J.numNodes) ℓS μ
      ⌈q * R⌉₊ ⌈4 * q * R⌉₊ ⌊c₁ * R⌋₊ ⌈c₂ * R⌉₊ ⌈δ * R⌉₊ := by
    have h := hLseg
    rw [hM] at h
    simpa [cS, ℓS] using h
  have hR' : IsRightConfluent cS (2 * J.numNodes) ℓS μ
      ⌈q * R⌉₊ ⌈4 * q * R⌉₊ ⌊c₁ * R⌋₊ ⌈c₂ * R⌉₊ ⌈δ * R⌉₊ := by
    have h := hRseg
    rw [hM] at h
    simpa [cS, ℓS] using h
  have hG' : IsGate cS (2 * J.numNodes) ℓS μ ⌈η * R⌉₊ ⌊8 * q * R⌋₊ ⌈c₃ * R⌉₊ := by
    have h := hGseg
    rw [hM] at h
    simpa [cS, ℓS] using h
  have hL : IsLeftConfluent (cornerVertex J.plane) (2 * J.numNodes) J.vertexLabel μ
      ⌈q * R⌉₊ ⌈4 * q * R⌉₊ ⌊c₁ * R⌋₊ ⌈c₂ * R⌉₊ ⌈δ * R⌉₊ :=
    (IsSameContour.isLeftConfluent_iff hsame hJlab hSlab).mp hL'
  have hR : IsRightConfluent (cornerVertex J.plane) (2 * J.numNodes) J.vertexLabel μ
      ⌈q * R⌉₊ ⌈4 * q * R⌉₊ ⌊c₁ * R⌋₊ ⌈c₂ * R⌉₊ ⌈δ * R⌉₊ :=
    (IsSameContour.isRightConfluent_iff hsame hJlab hSlab).mp hR'
  have hG : IsGate (cornerVertex J.plane) (2 * J.numNodes) J.vertexLabel μ
      ⌈η * R⌉₊ ⌊8 * q * R⌋₊ ⌈c₃ * R⌉₊ :=
    (IsSameContour.isGate_iff hsame hJlab hSlab).mp hG'
  exact
    { isPlanted := hJplant
      le_numNodes := hκnum
      numNodes_le := hnum
      height_le := hheight
      exists_isDepth := ⟨μ, hdepth, hμR, hL, hR, hG⟩ }

-- Real estimates with many nonlinear steps.
set_option maxHeartbeats 400000 in
private lemma eventually_depth_bound {d w : ℝ} (hd : 0 < d) (hw : 0 < w) :
    ∀ᶠ R : ℝ in atTop, ∀ (n : ℕ) (μ : ℕ),
      n = ⌊(9 / 8 : ℝ) * R ^ 4⌋₊ →
      |distanceScale n * (μ : ℝ) - d| ≤ w / 2 →
      |(μ : ℝ) - d * R| ≤ w * R := by
  let R0 : ℝ := max 2 (16 * d / (9 * w))
  filter_upwards [eventually_ge_atTop R0] with R hR n μ hn hclose
  have hR2 : (2 : ℝ) ≤ R := le_trans (le_max_left _ _) hR
  have hRd : 16 * d / (9 * w) ≤ R := le_trans (le_max_right _ _) hR
  have hRpos : 0 < R := by linarith
  have hR1 : (1 : ℝ) ≤ R := by linarith
  have hR4geR : R ≤ R ^ 4 := by
    have hR2ge : 1 ≤ R ^ 2 := by nlinarith
    have hR3ge : R ≤ R ^ 3 := by nlinarith
    nlinarith [sq_nonneg (R ^ 2 - 1)]
  let X : ℝ := (9 / 8 : ℝ) * R ^ 4
  have hX_nonneg : 0 ≤ X := by dsimp [X]; positivity
  have hnleX : (n : ℝ) ≤ X := by
    rw [hn]
    exact Nat.floor_le hX_nonneg
  have hXlt : X < (n : ℝ) + 1 := by
    rw [hn]
    exact Nat.lt_floor_add_one X
  have hR4ge1 : (1 : ℝ) ≤ R ^ 4 := by
    have hR2ge : (1 : ℝ) ≤ R ^ 2 := by nlinarith
    nlinarith [sq_nonneg (R ^ 2 - 1)]
  have hXge : (1 : ℝ) ≤ X := by dsimp [X]; nlinarith
  have hnpos : 0 < n := by
    have h1 : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by simpa using hXge)
    rw [hn]
    exact lt_of_lt_of_le Nat.zero_lt_one h1
  have hnRpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
  let x : ℝ := 8 * (n : ℝ) / 9
  have hxpos : 0 < x := by dsimp [x]; positivity
  let a : ℝ := x ^ (1 / 4 : ℝ)
  have ha_nonneg : 0 ≤ a := Real.rpow_nonneg hxpos.le _
  have ha4 : a ^ 4 = x := by
    have h := Real.rpow_mul hxpos.le (1 / 4 : ℝ) (4 : ℝ)
    rw [show (1 / 4 : ℝ) * 4 = 1 by norm_num, Real.rpow_one] at h
    have h4 : (4 : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
    rw [h4, Real.rpow_natCast] at h
    exact h.symm
  have hsigma : distanceScale n = (9 / (8 * (n : ℝ))) ^ (1 / 4 : ℝ) := rfl
  have hxinv : 9 / (8 * (n : ℝ)) = x⁻¹ := by
    dsimp [x]
    field_simp [hnRpos.ne']
  have hσa : distanceScale n * a = 1 := by
    rw [hsigma, hxinv, Real.inv_rpow hxpos.le]
    exact inv_mul_cancel₀ (Real.rpow_pos_of_pos hxpos _).ne'
  have hσpos : 0 < distanceScale n := distanceScale_pos_n hnpos
  have ha_le_R : a ≤ R := by
    have hxle : x ≤ R ^ 4 := by
      dsimp [x, X] at *
      nlinarith [hnleX]
    have hpow := Real.rpow_le_rpow hxpos.le hxle (by norm_num : (0 : ℝ) ≤ (1 / 4 : ℝ))
    have hRpow : (R ^ 4) ^ (1 / 4 : ℝ) = R := by
      rw [← Real.rpow_natCast R 4, ← Real.rpow_mul hRpos.le]
      norm_num
    rw [hRpow] at hpow
    exact hpow
  have hR4_lt : R ^ 4 < x + 8 / 9 := by
    dsimp [x, X] at *
    nlinarith [hXlt]
  have hRdiff_lt : R ^ 4 - a ^ 4 < 8 / 9 := by
    rw [ha4]
    linarith
  have hRdiff_nonneg : 0 ≤ R - a := sub_nonneg.mpr ha_le_R
  have hfactor : R ^ 4 - a ^ 4 =(R - a) * (R ^ 3 + R ^ 2 * a + R * a ^ 2 + a ^ 3) := by
    ring
  have hsum_ge : R ^ 3 ≤ R ^ 3 + R ^ 2 * a + R * a ^ 2 + a ^ 3 := by
    have h1 : 0 ≤ R ^ 2 * a := by positivity
    have h2 : 0 ≤ R * a ^ 2 := by positivity
    have h3 : 0 ≤ a ^ 3 := by positivity
    linarith
  have hprod_le : (R - a) * R ^ 3 ≤ 8 / 9 := by
    calc
      (R - a) * R ^ 3 ≤ (R - a) * (R ^ 3 + R ^ 2 * a + R * a ^ 2 + a ^ 3) :=
        mul_le_mul_of_nonneg_left hsum_ge hRdiff_nonneg
      _ = R ^ 4 - a ^ 4 := hfactor.symm
      _ ≤ 8 / 9 := hRdiff_lt.le
  have hR3pos : 0 < R ^ 3 := by positivity
  have hRa_le : R - a ≤ (8 / 9) / R ^ 3 := by
    rw [le_div_iff₀ hR3pos]
    linarith
  have h16 : 16 * d ≤ 9 * w * R ^ 4 := by
    have hw9pos : 0 < 9 * w := by positivity
    have h := (div_le_iff₀ hw9pos).mp hRd
    have hR4 : R ≤ R ^ 4 := hR4geR
    nlinarith
  have hdRa : d * (R - a) ≤ w * R / 2 := by
    have h1 : d * (R - a) ≤ d * ((8 / 9) / R ^ 3) :=
      mul_le_mul_of_nonneg_left hRa_le hd.le
    have h2 : d * ((8 / 9) / R ^ 3) = (8 * d / 9) / R ^ 3 := by field_simp
    have h3 : (8 * d / 9) / R ^ 3 ≤ w * R / 2 := by
      rw [div_le_iff₀ hR3pos]
      have h9 : 8 * d / 9 ≤ w * R ^ 4 / 2 := by nlinarith
      have hreq : w * R ^ 4 / 2 = (w * R / 2) * R ^ 3 := by ring
      linarith
    linarith
  have hinner : |distanceScale n * (μ : ℝ) - d * R * distanceScale n| ≤
      w / 2 + d * (distanceScale n * (R - a)) := by
    have hrew : distanceScale n * (μ : ℝ) - d * R * distanceScale n =
        (distanceScale n * (μ : ℝ) - d) + d * (1 - R * distanceScale n) := by ring
    rw [hrew]
    calc
      |(distanceScale n * (μ : ℝ) - d) + d * (1 - R * distanceScale n)|
          ≤ |distanceScale n * (μ : ℝ) - d| +
            |d * (1 - R * distanceScale n)| := abs_add_le _ _
      _ = |distanceScale n * (μ : ℝ) - d| + d * |1 - R * distanceScale n| := by
          rw [abs_mul, abs_of_pos hd]
      _ ≤ w / 2 + d * (distanceScale n * (R - a)) := by
          have hrepr : 1 - R * distanceScale n = distanceScale n * (a - R) := by
            have h := hσa
            nlinarith
          have habs : |1 - R * distanceScale n| = distanceScale n * (R - a) := by
            rw [hrepr, abs_mul, abs_of_nonneg hσpos.le]
            have hnonpos : a - R ≤ 0 := by linarith
            rw [abs_of_nonpos hnonpos]
            ring
          rw [habs]
          linarith [hclose]
  have hmul : (μ : ℝ) - d * R =
      a * (distanceScale n * (μ : ℝ) - d * R * distanceScale n) := by
    have h := hσa
    calc
      (μ : ℝ) - d * R = (distanceScale n * a) * ((μ : ℝ) - d * R) := by
        rw [h, one_mul]
      _ = a * (distanceScale n * (μ : ℝ) - d * R * distanceScale n) := by ring
  rw [hmul, abs_mul, abs_of_nonneg ha_nonneg]
  calc
    a * |distanceScale n * (μ : ℝ) - d * R * distanceScale n|
        ≤ a * (w / 2 + d * (distanceScale n * (R - a))) :=
          mul_le_mul_of_nonneg_left hinner ha_nonneg
    _ = a * (w / 2) + d * (R - a) := by
        rw [mul_add]
        congr 1
        calc
          a * (d * (distanceScale n * (R - a)))
              = d * (R - a) * (a * distanceScale n) := by ring
          _ = d * (R - a) := by rw [mul_comm a, hσa, mul_one]
    _ ≤ w * R / 2 + w * R / 2 := by
        have h1 : a * (w / 2) ≤ R * (w / 2) :=
          mul_le_mul_of_nonneg_right ha_le_R (by positivity)
        have h2 : R * (w / 2) = w * R / 2 := by ring
        linarith
    _ = w * R := by ring

private lemma floor_rpow_estimates {R : ℝ} (hR : 2 ≤ R) :
    let n : ℕ := ⌊(9 / 8 : ℝ) * R ^ 4⌋₊
    let a : ℝ := (8 * (n : ℝ) / 9) ^ (1 / 4 : ℝ)
    0 < n ∧ 0 < a ∧ a ≤ R ∧ R - a ≤ (8 / 9) / R ^ 3 ∧ R / 2 ≤ a := by
  intro n a
  have hRpos : 0 < R := by linarith
  have hR1 : (1 : ℝ) ≤ R := by linarith
  let X : ℝ := (9 / 8 : ℝ) * R ^ 4
  have hX_nonneg : 0 ≤ X := by dsimp [X]; positivity
  have hnleX : (n : ℝ) ≤ X := Nat.floor_le hX_nonneg
  have hXlt : X < (n : ℝ) + 1 := Nat.lt_floor_add_one X
  have hR4ge1 : (1 : ℝ) ≤ R ^ 4 := by
    have hR2ge : (1 : ℝ) ≤ R ^ 2 := by nlinarith
    nlinarith [sq_nonneg (R ^ 2 - 1)]
  have hXge : (1 : ℝ) ≤ X := by dsimp [X]; nlinarith
  have hnpos : 0 < n := by
    have h1 : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by simpa using hXge)
    exact lt_of_lt_of_le Nat.zero_lt_one h1
  have hnRpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
  let x : ℝ := 8 * (n : ℝ) / 9
  have hxpos : 0 < x := by dsimp [x]; positivity
  have ha_nonneg : 0 ≤ a := Real.rpow_nonneg hxpos.le _
  have hapos : 0 < a := Real.rpow_pos_of_pos hxpos _
  have ha4 : a ^ 4 = x := by
    have h := Real.rpow_mul hxpos.le (1 / 4 : ℝ) (4 : ℝ)
    rw [show (1 / 4 : ℝ) * 4 = 1 by norm_num, Real.rpow_one] at h
    have h4 : (4 : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
    rw [h4, Real.rpow_natCast] at h
    exact h.symm
  have hxle : x ≤ R ^ 4 := by
    dsimp [x, X] at *
    nlinarith [hnleX]
  have hpow := Real.rpow_le_rpow hxpos.le hxle (by norm_num : (0 : ℝ) ≤ (1 / 4 : ℝ))
  have hRpow : (R ^ 4) ^ (1 / 4 : ℝ) = R := by
    rw [← Real.rpow_natCast R 4, ← Real.rpow_mul hRpos.le]
    norm_num
  rw [hRpow] at hpow
  have ha_le_R : a ≤ R := hpow
  have hR4_lt : R ^ 4 < x + 8 / 9 := by
    dsimp [x, X] at *
    nlinarith [hXlt]
  have hRdiff_lt : R ^ 4 - a ^ 4 < 8 / 9 := by
    rw [ha4]
    linarith
  have hRdiff_nonneg : 0 ≤ R - a := sub_nonneg.mpr ha_le_R
  have hfactor : R ^ 4 - a ^ 4 =
      (R - a) * (R ^ 3 + R ^ 2 * a + R * a ^ 2 + a ^ 3) := by ring
  have hsum_ge : R ^ 3 ≤ R ^ 3 + R ^ 2 * a + R * a ^ 2 + a ^ 3 := by
    have h1 : 0 ≤ R ^ 2 * a := by positivity
    have h2 : 0 ≤ R * a ^ 2 := by positivity
    have h3 : 0 ≤ a ^ 3 := by positivity
    linarith
  have hprod_le : (R - a) * R ^ 3 ≤ 8 / 9 := by
    calc
      (R - a) * R ^ 3 ≤ (R - a) * (R ^ 3 + R ^ 2 * a + R * a ^ 2 + a ^ 3) :=
        mul_le_mul_of_nonneg_left hsum_ge hRdiff_nonneg
      _ = R ^ 4 - a ^ 4 := hfactor.symm
      _ ≤ 8 / 9 := hRdiff_lt.le
  have hR3pos : 0 < R ^ 3 := by positivity
  have hRa_le : R - a ≤ (8 / 9) / R ^ 3 := by
    rw [le_div_iff₀ hR3pos]
    linarith
  have hhalf : R / 2 ≤ a := by
    by_contra hnot
    have hlt : a < R / 2 := lt_of_not_ge hnot
    have hpowlt : a ^ 4 < (R / 2) ^ 4 := pow_lt_pow_left₀ hlt ha_nonneg (by norm_num : (4 : ℕ) ≠ 0)
    have hR4ge : (16 : ℝ) ≤ R ^ 4 := by nlinarith [sq_nonneg (R ^ 2 - 4)]
    have hbig : (15 : ℝ) ≤ R ^ 4 - (R / 2) ^ 4 := by nlinarith
    linarith
  exact ⟨hnpos, hapos, ha_le_R, hRa_le, hhalf⟩

private lemma tendsto_R_mul_distanceScale_floor :
    Tendsto (fun R : ℝ => R * distanceScale (⌊(9 / 8 : ℝ) * R ^ 4⌋₊)) atTop (𝓝 1) := by
  have hzero : Tendsto (fun R : ℝ => (16 / 9) / R ^ 4) atTop (𝓝 0) := by
    have hpow : Tendsto (fun R : ℝ => R ^ 4) atTop atTop := by
      exact (tendsto_pow_atTop (by norm_num : (4 : ℕ) ≠ 0))
    have hinv : Tendsto (fun R : ℝ => (R ^ 4)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hpow
    have := hinv.const_mul (16 / 9 : ℝ)
    simpa [div_eq_mul_inv, mul_zero] using this
  have hbound : ∀ᶠ R : ℝ in atTop,
      ‖R * distanceScale (⌊(9 / 8 : ℝ) * R ^ 4⌋₊) - 1‖ ≤ (16 / 9) / R ^ 4 := by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with R hR
    let n : ℕ := ⌊(9 / 8 : ℝ) * R ^ 4⌋₊
    let a : ℝ := (8 * (n : ℝ) / 9) ^ (1 / 4 : ℝ)
    obtain ⟨hnpos, hapos, ha_le_R, hRa_le, hhalf⟩ := floor_rpow_estimates hR
    have hRpos : 0 < R := by linarith
    have ha0 : 0 ≤ a := hapos.le
    have hnRpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
    have hσa : distanceScale n * a = 1 := by
      have hsigma : distanceScale n = (9 / (8 * (n : ℝ))) ^ (1 / 4 : ℝ) := rfl
      have hxinv : 9 / (8 * (n : ℝ)) = (8 * (n : ℝ) / 9)⁻¹ := by
        field_simp [hnRpos.ne']
      rw [hsigma, hxinv, Real.inv_rpow (by positivity : 0 ≤ 8 * (n : ℝ) / 9)]
      exact inv_mul_cancel₀ (Real.rpow_pos_of_pos (by positivity) _).ne'
    have hσa' : a * distanceScale n = 1 := by rwa [mul_comm]
    have hsigma_eq : distanceScale n = a⁻¹ := eq_inv_of_mul_eq_one_right hσa'
    have hval : R * distanceScale n - 1 = (R - a) / a := by
      rw [hsigma_eq]
      calc
        R * a⁻¹ - 1 = R * a⁻¹ - a * a⁻¹ := by rw [mul_inv_cancel₀ hapos.ne']
        _ = (R - a) / a := by rw [div_eq_mul_inv]; ring
    rw [Real.norm_eq_abs, hval, abs_of_nonneg (by positivity : 0 ≤ (R - a) / a)]
    have hahalf : R / 2 ≤ a := hhalf
    have hRpos2 : 0 < R / 2 := by linarith
    have hdiv : (R - a) / a ≤ (R - a) / (R / 2) := by
      exact div_le_div_of_nonneg_left (by linarith) hRpos2 hahalf
    have heq : (R - a) / (R / 2) = 2 * (R - a) / R := by field_simp
    calc
      (R - a) / a ≤ 2 * (R - a) / R := by rw [← heq]; exact hdiv
      _ ≤ 2 * ((8 / 9) / R ^ 3) / R := by
        gcongr
      _ = (16 / 9) / R ^ 4 := by field_simp; ring
  have hsqueeze : Tendsto (fun R => ‖R * distanceScale (⌊(9 / 8 : ℝ) * R ^ 4⌋₊) - 1‖)
      atTop (𝓝 0) := squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbound hzero
  have hzero' : Tendsto (fun R : ℝ => R * distanceScale (⌊(9 / 8 : ℝ) * R ^ 4⌋₊) - 1)
      atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr hsqueeze
  have h := hzero'.add_const (1 : ℝ)
  simpa using h

private def BadTree (U : Set (C(I, ℝ) × C(I, ℝ))) (τ : I) {lam q c₁ c₂ η δ c₃ : ℝ}
    (n : ℕ) (T : IncrementTreeWithEdges n) : Prop :=
  T.scaledCode ∈ U ∧
  ∃ R : ℝ, 1 ≤ R ∧ n = ⌊(9 / 8 : ℝ) * R ^ 4⌋₊ ∧
  ∃ α β μ : ℕ, T.IsLowSegment τ lam α β μ ∧
    ((¬ IsLeftConfluent (contourSegment (cornerVertex T.1.plane) α (β - α)) (β - α)
        (T.1.vertexLabel ∘ Subtype.val) μ ⌈q * R⌉₊ ⌈4 * q * R⌉₊
          ⌊c₁ * R⌋₊ ⌈c₂ * R⌉₊ ⌈δ * R⌉₊) ∨
      (¬ IsRightConfluent (contourSegment (cornerVertex T.1.plane) α (β - α)) (β - α)
        (T.1.vertexLabel ∘ Subtype.val) μ ⌈q * R⌉₊ ⌈4 * q * R⌉₊
          ⌊c₁ * R⌋₊ ⌈c₂ * R⌉₊ ⌈δ * R⌉₊) ∨
      (¬ IsGate (contourSegment (cornerVertex T.1.plane) α (β - α)) (β - α)
        (T.1.vertexLabel ∘ Subtype.val) μ ⌈η * R⌉₊ ⌊8 * q * R⌋₊ ⌈c₃ * R⌉₊))

private lemma tendsto_R_of_bad_floor {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {R : ℕ → ℝ} (hR1 : ∀ k, 1 ≤ R k)
    (hn : ∀ k, φ k = ⌊(9 / 8 : ℝ) * R k ^ 4⌋₊) : Tendsto R atTop atTop := by
  rw [tendsto_atTop]
  intro M
  by_cases hM : M ≤ 1
  · filter_upwards with k
    exact le_trans hM (hR1 k)
  · have hM1 : 1 ≤ M := le_of_not_ge hM
    have hM0 : 0 ≤ M := by linarith
    let N : ℕ := ⌊(9 / 8 : ℝ) * M ^ 4⌋₊ + 1
    filter_upwards [hφ.eventually_ge_atTop N] with k hk
    have hk' : N ≤ ⌊(9 / 8 : ℝ) * R k ^ 4⌋₊ := by
      rw [← hn k]
      exact hk
    have hle : (N : ℝ) ≤ (9 / 8 : ℝ) * R k ^ 4 := by
      calc
        (N : ℝ) ≤ (⌊(9 / 8 : ℝ) * R k ^ 4⌋₊ : ℝ) := by exact_mod_cast hk'
        _ ≤ (9 / 8 : ℝ) * R k ^ 4 := Nat.floor_le (by positivity)
    have hNlt : (9 / 8 : ℝ) * M ^ 4 < (N : ℝ) := by
      dsimp [N]
      have hfloor := Nat.lt_floor_add_one ((9 / 8 : ℝ) * M ^ 4)
      push_cast
      linarith
    have hpow : M ^ 4 < R k ^ 4 := by nlinarith
    have hRk : 1 ≤ R k := hR1 k
    have hMle : M ≤ R k := by
      by_contra hlt
      have hlt' : R k < M := lt_of_not_ge hlt
      have hp : R k ^ 4 < M ^ 4 := pow_lt_pow_left₀ hlt' (by linarith) (by norm_num : (4 : ℕ) ≠ 0)
      linarith
    exact hMle

private lemma exists_subseq_forall_or5 {P₁ P₂ P₃ P₄ P₅ : ℕ → Prop}
    (h : ∀ n, P₁ n ∨ P₂ n ∨ P₃ n ∨ P₄ n ∨ P₅ n) :
    ∃ χ : ℕ → ℕ, StrictMono χ ∧
      ((∀ k, P₁ (χ k)) ∨ (∀ k, P₂ (χ k)) ∨ (∀ k, P₃ (χ k)) ∨
        (∀ k, P₄ (χ k)) ∨ (∀ k, P₅ (χ k))) := by
  have h₁ : ∀ n, P₁ n ∨ (P₂ n ∨ P₃ n ∨ P₄ n ∨ P₅ n) := by
    intro n
    rcases h n with h1 | h2 | h3 | h4 | h5
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
  obtain ⟨χ₁, hχ₁, hb₁⟩ := exists_strictMono_forall_or h₁
  rcases hb₁ with hP₁ | hrest₁
  · exact ⟨χ₁, hχ₁, Or.inl hP₁⟩
  · have h₂ : ∀ n, P₂ (χ₁ n) ∨ (P₃ (χ₁ n) ∨ P₄ (χ₁ n) ∨ P₅ (χ₁ n)) := by
      intro n
      rcases hrest₁ n with h2 | h345
      · exact Or.inl h2
      · exact Or.inr h345
    obtain ⟨χ₂, hχ₂, hb₂⟩ := exists_strictMono_forall_or h₂
    rcases hb₂ with hP₂ | hrest₂
    · exact ⟨χ₁ ∘ χ₂, hχ₁.comp hχ₂, Or.inr (Or.inl hP₂)⟩
    · have h₃ : ∀ n, P₃ (χ₁ (χ₂ n)) ∨ (P₄ (χ₁ (χ₂ n)) ∨ P₅ (χ₁ (χ₂ n))) := by
        intro n
        rcases hrest₂ n with h3 | h45
        · exact Or.inl h3
        · exact Or.inr h45
      obtain ⟨χ₃, hχ₃, hb₃⟩ := exists_strictMono_forall_or h₃
      rcases hb₃ with hP₃ | hrest₃
      · exact ⟨χ₁ ∘ χ₂ ∘ χ₃, (hχ₁.comp hχ₂).comp hχ₃, Or.inr (Or.inr (Or.inl hP₃))⟩
      · have h₄ : ∀ n, P₄ (χ₁ (χ₂ (χ₃ n))) ∨ P₅ (χ₁ (χ₂ (χ₃ n))) := by
          intro n
          rcases hrest₃ n with h4 | h5
          · exact Or.inl h4
          · exact Or.inr h5
        obtain ⟨χ₄, hχ₄, hb₄⟩ := exists_strictMono_forall_or h₄
        rcases hb₄ with hP₄ | hP₅
        · exact ⟨χ₁ ∘ χ₂ ∘ χ₃ ∘ χ₄, ((hχ₁.comp hχ₂).comp hχ₃).comp hχ₄,
            Or.inr (Or.inr (Or.inr (Or.inl hP₄)))⟩
        · exact ⟨χ₁ ∘ χ₂ ∘ χ₃ ∘ χ₄, ((hχ₁.comp hχ₂).comp hχ₃).comp hχ₄,
            Or.inr (Or.inr (Or.inr (Or.inr hP₅)))⟩

private lemma ceil_le_add_one {x : ℝ} (hx : 0 ≤ x) : (⌈x⌉₊ : ℝ) ≤ x + 1 :=
  (Nat.ceil_lt_add_one hx).le

private lemma ceil_le_mul_of_one_le {a R : ℝ} (ha : 0 ≤ a) (hR : 1 ≤ R) :
    (⌈a * R⌉₊ : ℝ) ≤ a * R + 1 :=
  ceil_le_add_one (mul_nonneg ha (by linarith))

private lemma lt_floor_add_one {x : ℝ} : x < (⌊x⌋₊ : ℝ) + 1 :=
  Nat.lt_floor_add_one x

private lemma badTree_limit_measure_le
    {U : Set (C(I, ℝ) × C(I, ℝ))} {τ : I}
    {lam q c₁ c₂ η δ c₃ : ℝ} (hlam : 0 < lam) (hh : 8 * q < lam) (hq : 0 < q)
    (hδ : 0 < δ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    {p : ℝ≥0∞}
    (hboundConf : ∀ π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)),
      IsScaledTripleLimit π →
        (π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)))
          (lowBlockConfluenceFailures τ lam q (8 * q) c₁ ∪
            lowBlockLineFailures τ lam q (8 * q) c₁) ≤ p)
    (hboundGap₁ : ∀ π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)),
      IsScaledTripleLimit π →
        (π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)))
          (lowBlockGapFailures τ lam c₁ (8 * q) c₂) ≤ p)
    (hboundGap₂ : ∀ π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)),
      IsScaledTripleLimit π →
        (π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)))
          (lowBlockGapFailures τ lam η (8 * q) c₃) ≤ p) :
    ∀ π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)),
      IsScaledTripleLimit π →
        (π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)))
          {x | ∃ φ : ℕ → ℕ, StrictMono φ ∧
            ∃ T : ∀ k, IncrementTreeWithEdges (φ k),
              (∀ k, BadTree U τ (lam := lam) (q := q) (c₁ := c₁) (c₂ := c₂)
                (η := η) (δ := δ) (c₃ := c₃) (φ k) (T k)) ∧
              Tendsto (fun k => (T k).scaledTriple) atTop (𝓝 x)} ≤ 3 * p := by
  classical
  intro π hπ
  let X : Set (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)) :=
    {x | ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ T : ∀ k, IncrementTreeWithEdges (φ k),
        (∀ k, BadTree U τ (lam := lam) (q := q) (c₁ := c₁) (c₂ := c₂)
          (η := η) (δ := δ) (c₃ := c₃) (φ k) (T k)) ∧
        Tendsto (fun k => (T k).scaledTriple) atTop (𝓝 x)}
  let A := lowBlockConfluenceFailures τ lam q (8 * q) c₁ ∪
    lowBlockLineFailures τ lam q (8 * q) c₁
  let B := lowBlockGapFailures τ lam c₁ (8 * q) c₂
  let C := lowBlockGapFailures τ lam η (8 * q) c₃
  have hsub : X ⊆ A ∪ B ∪ C := by
    rintro x ⟨φ, hφ, T, hbad, hlim⟩
    have hwit : ∀ k, ∃ (R : ℝ) (α β μ : ℕ),
        1 ≤ R ∧ φ k = ⌊(9 / 8 : ℝ) * R ^ 4⌋₊ ∧
        (T k).IsLowSegment τ lam α β μ ∧
        ((¬ IsLeftConfluent (contourSegment (cornerVertex (T k).1.plane) α (β - α))
            (β - α) ((T k).1.vertexLabel ∘ Subtype.val) μ ⌈q * R⌉₊ ⌈4 * q * R⌉₊
              ⌊c₁ * R⌋₊ ⌈c₂ * R⌉₊ ⌈δ * R⌉₊) ∨
          (¬ IsRightConfluent (contourSegment (cornerVertex (T k).1.plane) α (β - α))
            (β - α) ((T k).1.vertexLabel ∘ Subtype.val) μ ⌈q * R⌉₊ ⌈4 * q * R⌉₊
              ⌊c₁ * R⌋₊ ⌈c₂ * R⌉₊ ⌈δ * R⌉₊) ∨
          (¬ IsGate (contourSegment (cornerVertex (T k).1.plane) α (β - α))
            (β - α) ((T k).1.vertexLabel ∘ Subtype.val) μ ⌈η * R⌉₊ ⌊8 * q * R⌋₊
              ⌈c₃ * R⌉₊)) := by
      intro k
      obtain ⟨_, R, hR, hfloor, α, β, μ, hseg, hfail⟩ := hbad k
      exact ⟨R, α, β, μ, hR, hfloor, hseg, hfail⟩
    choose R α β μ hR1 hfloor hseg hfail using hwit
    -- The five atomic failure predicates at level `k`.
    let P₁ : ℕ → Prop := fun k =>
      ∃ (y : {v : (T k).1.plane.Vertex //
        ∃ q ≤ β k - α k, cornerVertex (T k).1.plane (α k + q) = v} ⊕ ℕ) (i : ℕ),
        cutLabel (contourSegment (cornerVertex (T k).1.plane) (α k) (β k - α k))
            ((T k).1.vertexLabel ∘ Subtype.val) y ≤
          (T k).1.vertexLabel (cornerVertex (T k).1.plane (α k)) -
            (μ k : ℤ) + (⌊c₁ * R k⌋₊ : ℤ) ∧
        ⌈q * R k⌉₊ ≤ i ∧ i ≤ ⌈4 * q * R k⌉₊ ∧
        ((cutGraph (contourSegment (cornerVertex (T k).1.plane) (α k) (β k - α k))
            (β k - α k) ((T k).1.vertexLabel ∘ Subtype.val)).dist y
            (cutLeft (contourSegment (cornerVertex (T k).1.plane) (α k) (β k - α k))
              (β k - α k) ((T k).1.vertexLabel ∘ Subtype.val) (μ k - ⌈q * R k⌉₊)) +
            (i - ⌈q * R k⌉₊) >
          (cutGraph (contourSegment (cornerVertex (T k).1.plane) (α k) (β k - α k))
            (β k - α k) ((T k).1.vertexLabel ∘ Subtype.val)).dist y
            (cutLeft (contourSegment (cornerVertex (T k).1.plane) (α k) (β k - α k))
              (β k - α k) ((T k).1.vertexLabel ∘ Subtype.val) (μ k - i)) +
            ⌈δ * R k⌉₊)
    let P₂ : ℕ → Prop := fun k =>
      ∃ i' i : ℕ, ⌊c₁ * R k⌋₊ ≤ i' ∧ i' ≤ ⌈4 * q * R k⌉₊ ∧
        ⌈q * R k⌉₊ ≤ i ∧ i ≤ ⌈4 * q * R k⌉₊ ∧
        i + ⌈c₂ * R k⌉₊ >
          i' + (cutGraph (contourSegment (cornerVertex (T k).1.plane) (α k) (β k - α k))
            (β k - α k) ((T k).1.vertexLabel ∘ Subtype.val)).dist
            (cutRight (contourSegment (cornerVertex (T k).1.plane) (α k) (β k - α k))
              (β k - α k) (μ k - i'))
            (cutLeft (contourSegment (cornerVertex (T k).1.plane) (α k) (β k - α k))
              (β k - α k) ((T k).1.vertexLabel ∘ Subtype.val) (μ k - i))
    let P₃ : ℕ → Prop := fun k =>
      ∃ (y : {v : (T k).1.plane.Vertex //
        ∃ q ≤ β k - α k, cornerVertex (T k).1.plane (α k + q) = v} ⊕ ℕ) (i : ℕ),
        cutLabel (contourSegment (cornerVertex (T k).1.plane) (α k) (β k - α k))
            ((T k).1.vertexLabel ∘ Subtype.val) y ≤
          (T k).1.vertexLabel (cornerVertex (T k).1.plane (α k)) -
            (μ k : ℤ) + (⌊c₁ * R k⌋₊ : ℤ) ∧
        ⌈q * R k⌉₊ ≤ i ∧ i ≤ ⌈4 * q * R k⌉₊ ∧
        ((cutGraph (contourSegment (cornerVertex (T k).1.plane) (α k) (β k - α k))
            (β k - α k) ((T k).1.vertexLabel ∘ Subtype.val)).dist y
            (cutRight (contourSegment (cornerVertex (T k).1.plane) (α k) (β k - α k))
              (β k - α k) (μ k - ⌈q * R k⌉₊)) + (i - ⌈q * R k⌉₊) >
          (cutGraph (contourSegment (cornerVertex (T k).1.plane) (α k) (β k - α k))
            (β k - α k) ((T k).1.vertexLabel ∘ Subtype.val)).dist y
            (cutRight (contourSegment (cornerVertex (T k).1.plane) (α k) (β k - α k))
              (β k - α k) (μ k - i)) + ⌈δ * R k⌉₊)
    let P₄ : ℕ → Prop := fun k =>
      ∃ i' i : ℕ, ⌊c₁ * R k⌋₊ ≤ i' ∧ i' ≤ ⌈4 * q * R k⌉₊ ∧
        ⌈q * R k⌉₊ ≤ i ∧ i ≤ ⌈4 * q * R k⌉₊ ∧
        i + ⌈c₂ * R k⌉₊ >
          i' + (cutGraph (contourSegment (cornerVertex (T k).1.plane) (α k) (β k - α k))
            (β k - α k) ((T k).1.vertexLabel ∘ Subtype.val)).dist
            (cutLeft (contourSegment (cornerVertex (T k).1.plane) (α k) (β k - α k))
              (β k - α k) ((T k).1.vertexLabel ∘ Subtype.val) (μ k - i'))
            (cutRight (contourSegment (cornerVertex (T k).1.plane) (α k) (β k - α k))
              (β k - α k) (μ k - i))
    let P₅ : ℕ → Prop := fun k =>
      ∃ i' i : ℕ, ⌈η * R k⌉₊ ≤ i' ∧ i' ≤ ⌊8 * q * R k⌋₊ ∧
        ⌈η * R k⌉₊ ≤ i ∧ i ≤ ⌊8 * q * R k⌋₊ ∧
        (cutGraph (contourSegment (cornerVertex (T k).1.plane) (α k) (β k - α k))
          (β k - α k) ((T k).1.vertexLabel ∘ Subtype.val)).dist
          (cutRight (contourSegment (cornerVertex (T k).1.plane) (α k) (β k - α k))
            (β k - α k) (μ k - i'))
          (cutLeft (contourSegment (cornerVertex (T k).1.plane) (α k) (β k - α k))
            (β k - α k) ((T k).1.vertexLabel ∘ Subtype.val) (μ k - i)) < ⌈c₃ * R k⌉₊
    have hfive : ∀ k, P₁ k ∨ P₂ k ∨ P₃ k ∨ P₄ k ∨ P₅ k := by
      intro k
      rcases hfail k with hL | hR | hG
      · have hsplit : P₁ k ∨ P₂ k := by
          by_cases hlt : ∀ (y : {v : (T k).1.plane.Vertex //
              ∃ q ≤ β k - α k, cornerVertex (T k).1.plane (α k + q) = v} ⊕ ℕ) (i : ℕ),
              cutLabel (contourSegment (cornerVertex (T k).1.plane) (α k) (β k - α k))
                  ((T k).1.vertexLabel ∘ Subtype.val) y ≤
                (T k).1.vertexLabel (cornerVertex (T k).1.plane (α k)) -
                  (μ k : ℤ) + (⌊c₁ * R k⌋₊ : ℤ) →
              ⌈q * R k⌉₊ ≤ i → i ≤ ⌈4 * q * R k⌉₊ →
              ((cutGraph (contourSegment (cornerVertex (T k).1.plane) (α k) (β k - α k))
                  (β k - α k) ((T k).1.vertexLabel ∘ Subtype.val)).dist y
                  (cutLeft (contourSegment (cornerVertex (T k).1.plane) (α k) (β k - α k))
                    (β k - α k) ((T k).1.vertexLabel ∘ Subtype.val)
                      (μ k - ⌈q * R k⌉₊)) + (i - ⌈q * R k⌉₊) ≤
                (cutGraph (contourSegment (cornerVertex (T k).1.plane) (α k) (β k - α k))
                  (β k - α k) ((T k).1.vertexLabel ∘ Subtype.val)).dist y
                  (cutLeft (contourSegment (cornerVertex (T k).1.plane) (α k) (β k - α k))
                    (β k - α k) ((T k).1.vertexLabel ∘ Subtype.val) (μ k - i)) +
                  ⌈δ * R k⌉₊)
          · right
            have hB : ¬ (∀ i' i : ℕ, ⌊c₁ * R k⌋₊ ≤ i' → i' ≤ ⌈4 * q * R k⌉₊ →
                ⌈q * R k⌉₊ ≤ i → i ≤ ⌈4 * q * R k⌉₊ →
                i + ⌈c₂ * R k⌉₊ ≤
                  i' + (cutGraph (contourSegment (cornerVertex (T k).1.plane)
                    (α k) (β k - α k)) (β k - α k)
                    ((T k).1.vertexLabel ∘ Subtype.val)).dist
                    (cutRight (contourSegment (cornerVertex (T k).1.plane)
                      (α k) (β k - α k)) (β k - α k) (μ k - i'))
                    (cutLeft (contourSegment (cornerVertex (T k).1.plane)
                      (α k) (β k - α k)) (β k - α k)
                      ((T k).1.vertexLabel ∘ Subtype.val) (μ k - i))) :=
              fun hB => hL ⟨hlt, hB⟩
            push Not at hB
            rcases hB with ⟨i', i, h1, h2, h3, h4, hfail'⟩
            exact ⟨i', i, h1, h2, h3, h4, hfail'⟩
          · left
            push Not at hlt
            rcases hlt with ⟨y, i, h1, h2, h3, h4⟩
            exact ⟨y, i, h1, h2, h3, h4⟩
        rcases hsplit with hP1 | hP2
        · exact Or.inl hP1
        · exact Or.inr (Or.inl hP2)
      · have hsplit : P₃ k ∨ P₄ k := by
          by_cases hlt : ∀ (y : {v : (T k).1.plane.Vertex //
              ∃ q ≤ β k - α k, cornerVertex (T k).1.plane (α k + q) = v} ⊕ ℕ) (i : ℕ),
              cutLabel (contourSegment (cornerVertex (T k).1.plane) (α k) (β k - α k))
                  ((T k).1.vertexLabel ∘ Subtype.val) y ≤
                (T k).1.vertexLabel (cornerVertex (T k).1.plane (α k)) -
                  (μ k : ℤ) + (⌊c₁ * R k⌋₊ : ℤ) →
              ⌈q * R k⌉₊ ≤ i → i ≤ ⌈4 * q * R k⌉₊ →
              ((cutGraph (contourSegment (cornerVertex (T k).1.plane) (α k) (β k - α k))
                  (β k - α k) ((T k).1.vertexLabel ∘ Subtype.val)).dist y
                  (cutRight (contourSegment (cornerVertex (T k).1.plane) (α k) (β k - α k))
                    (β k - α k) (μ k - ⌈q * R k⌉₊)) + (i - ⌈q * R k⌉₊) ≤
                (cutGraph (contourSegment (cornerVertex (T k).1.plane) (α k) (β k - α k))
                  (β k - α k) ((T k).1.vertexLabel ∘ Subtype.val)).dist y
                  (cutRight (contourSegment (cornerVertex (T k).1.plane) (α k) (β k - α k))
                    (β k - α k) (μ k - i)) + ⌈δ * R k⌉₊)
          · right
            have hB : ¬ (∀ i' i : ℕ, ⌊c₁ * R k⌋₊ ≤ i' → i' ≤ ⌈4 * q * R k⌉₊ →
                ⌈q * R k⌉₊ ≤ i → i ≤ ⌈4 * q * R k⌉₊ →
                i + ⌈c₂ * R k⌉₊ ≤
                  i' + (cutGraph (contourSegment (cornerVertex (T k).1.plane)
                    (α k) (β k - α k)) (β k - α k)
                    ((T k).1.vertexLabel ∘ Subtype.val)).dist
                    (cutLeft (contourSegment (cornerVertex (T k).1.plane)
                      (α k) (β k - α k)) (β k - α k)
                      ((T k).1.vertexLabel ∘ Subtype.val) (μ k - i'))
                    (cutRight (contourSegment (cornerVertex (T k).1.plane)
                      (α k) (β k - α k)) (β k - α k) (μ k - i))) :=
              fun hB => hR ⟨hlt, hB⟩
            push Not at hB
            rcases hB with ⟨i', i, h1, h2, h3, h4, hfail'⟩
            exact ⟨i', i, h1, h2, h3, h4, hfail'⟩
          · left
            push Not at hlt
            rcases hlt with ⟨y, i, h1, h2, h3, h4⟩
            exact ⟨y, i, h1, h2, h3, h4⟩
        rcases hsplit with hP3 | hP4
        · exact Or.inr (Or.inr (Or.inl hP3))
        · exact Or.inr (Or.inr (Or.inr (Or.inl hP4)))
      · have hG : P₅ k := by
          by_contra hnot
          have hGgate : IsGate (contourSegment (cornerVertex (T k).1.plane)
              (α k) (β k - α k)) (β k - α k)
              ((T k).1.vertexLabel ∘ Subtype.val) (μ k) ⌈η * R k⌉₊
              ⌊8 * q * R k⌋₊ ⌈c₃ * R k⌉₊ := by
            intro i' i h1 h2 h3 h4
            by_contra hlt
            exact hnot ⟨i', i, h1, h2, h3, h4, not_le.mp hlt⟩
          exact hG hGgate
        exact Or.inr (Or.inr (Or.inr (Or.inr hG)))
    obtain ⟨χ, hχ, hb⟩ := exists_subseq_forall_or5 hfive
    let φ' : ℕ → ℕ := fun k => φ (χ k)
    let T' : ∀ k, IncrementTreeWithEdges (φ' k) := fun k => T (χ k)
    let R' : ℕ → ℝ := fun k => R (χ k)
    let α' : ℕ → ℕ := fun k => α (χ k)
    let β' : ℕ → ℕ := fun k => β (χ k)
    let μ' : ℕ → ℕ := fun k => μ (χ k)
    have hφ' : StrictMono φ' := hφ.comp hχ
    have hφ'top : Tendsto φ' atTop atTop := hφ'.tendsto_atTop
    have hfloor' : ∀ k, φ' k = ⌊(9 / 8 : ℝ) * R' k ^ 4⌋₊ := fun k => hfloor (χ k)
    have hR'1 : ∀ k, 1 ≤ R' k := fun k => hR1 (χ k)
    have hseg' : ∀ k, (T' k).IsLowSegment τ lam (α' k) (β' k) (μ' k) := fun k => hseg (χ k)
    have hx' : Tendsto (fun k => (T' k).scaledTriple) atTop (𝓝 x) :=
      hlim.comp hχ.tendsto_atTop
    have hRtop : Tendsto R' atTop atTop := tendsto_R_of_bad_floor hφ'top hR'1 hfloor'
    have hRb : Tendsto (fun k => R' k * distanceScale (φ' k)) atTop (𝓝 1) := by
      have hcomp := tendsto_R_mul_distanceScale_floor.comp hRtop
      refine hcomp.congr' (Eventually.of_forall fun k => ?_)
      change R' k * distanceScale (⌊(9 / 8 : ℝ) * R' k ^ 4⌋₊) =
        R' k * distanceScale (φ' k)
      rw [← hfloor' k]
    rcases hb with hbranch | hbranch | hbranch | hbranch | hbranch
    · -- Left boundary, first clause.
      let y := fun k => Classical.choose (hbranch k)
      let i := fun k => Classical.choose (Classical.choose_spec (hbranch k))
      have hyprops := fun k => Classical.choose_spec (Classical.choose_spec (hbranch k))
      have hqi : ∀ k, ⌈q * R' k⌉₊ ≤ i k := fun k => (hyprops k).2.1
      have hhi : ∀ k, (i k : ℝ) ≤ 8 * q * R' k + 1 := by
        intro k
        have h4 : (i k : ℝ) ≤ (⌈4 * q * R' k⌉₊ : ℝ) := by
          exact_mod_cast (hyprops k).2.2.1
        have hceil := ceil_le_mul_of_one_le (by positivity : 0 ≤ 4 * q) (hR'1 k)
        have hqR : 0 ≤ q * R' k := mul_nonneg hq.le (by linarith [hR'1 k])
        nlinarith
      have hycut : ∀ k, (cutLabel (contourSegment (cornerVertex (T' k).1.plane)
          (α' k) (β' k - α' k)) ((T' k).1.vertexLabel ∘ Subtype.val) (y k) : ℝ) ≤
          ((T' k).1.contourLabels 0).getD (α' k) 0 - (μ' k : ℤ) + c₁ * R' k + 1 := by
        intro k
        have hcl := (hyprops k).1
        have hfloorle : (⌊c₁ * R' k⌋₊ : ℝ) ≤ c₁ * R' k :=
          Nat.floor_le (mul_nonneg hc₁.le (by linarith [hR'1 k]))
        have hcl_int : cutLabel (contourSegment (cornerVertex (T' k).1.plane) (α' k)
            (β' k - α' k)) ((T' k).1.vertexLabel ∘ Subtype.val) (y k) ≤
            ((T' k).1.contourLabels 0).getD (α' k) 0 - (μ' k : ℤ) +
              (⌊c₁ * R' k⌋₊ : ℤ) := by
          calc
            cutLabel _ _ _ ≤ (T' k).1.vertexLabel (cornerVertex (T' k).1.plane (α' k)) -
                (μ' k : ℤ) + (⌊c₁ * R' k⌋₊ : ℤ) := hcl
            _ = ((T' k).1.contourLabels 0).getD (α' k) 0 - (μ' k : ℤ) +
                (⌊c₁ * R' k⌋₊ : ℤ) := by rw [IncrementTree.vertexLabel_cornerVertex]
        have hclR : (cutLabel (contourSegment (cornerVertex (T' k).1.plane) (α' k)
            (β' k - α' k)) ((T' k).1.vertexLabel ∘ Subtype.val) (y k) : ℝ) ≤
            (((T' k).1.contourLabels 0).getD (α' k) 0 : ℝ) - ((μ' k : ℤ) : ℝ) +
              (⌊c₁ * R' k⌋₊ : ℝ) := by
          have h := hcl_int
          push_cast at h ⊢
          exact_mod_cast h
        calc
          (cutLabel _ _ _ : ℝ) ≤ (((T' k).1.contourLabels 0).getD (α' k) 0 : ℝ) -
              ((μ' k : ℤ) : ℝ) + (⌊c₁ * R' k⌋₊ : ℝ) := hclR
          _ ≤ (((T' k).1.contourLabels 0).getD (α' k) 0 : ℝ) -
              ((μ' k : ℤ) : ℝ) + c₁ * R' k + 1 := by
            linarith [hfloorle]
      have hfailineq : ∀ k,
          ((cutGraph (contourSegment (cornerVertex (T' k).1.plane) (α' k) (β' k - α' k))
            (β' k - α' k) ((T' k).1.vertexLabel ∘ Subtype.val)).dist (y k)
            (cutLeft (contourSegment (cornerVertex (T' k).1.plane) (α' k) (β' k - α' k))
              (β' k - α' k) ((T' k).1.vertexLabel ∘ Subtype.val)
              (μ' k - i k)) : ℝ) + δ * R' k ≤
          ((cutGraph (contourSegment (cornerVertex (T' k).1.plane) (α' k) (β' k - α' k))
            (β' k - α' k) ((T' k).1.vertexLabel ∘ Subtype.val)).dist (y k)
            (cutLeft (contourSegment (cornerVertex (T' k).1.plane) (α' k) (β' k - α' k))
              (β' k - α' k) ((T' k).1.vertexLabel ∘ Subtype.val)
              (μ' k - ⌈q * R' k⌉₊)) : ℝ) + (i k - ⌈q * R' k⌉₊) := by
        intro k
        have hgt := (hyprops k).2.2.2
        have hδle : δ * R' k ≤ (⌈δ * R' k⌉₊ : ℝ) := Nat.le_ceil _
        let dQ := (cutGraph (contourSegment (cornerVertex (T' k).1.plane) (α' k)
            (β' k - α' k)) (β' k - α' k) ((T' k).1.vertexLabel ∘ Subtype.val)).dist (y k)
            (cutLeft (contourSegment (cornerVertex (T' k).1.plane) (α' k) (β' k - α' k))
              (β' k - α' k) ((T' k).1.vertexLabel ∘ Subtype.val) (μ' k - ⌈q * R' k⌉₊))
        let dI := (cutGraph (contourSegment (cornerVertex (T' k).1.plane) (α' k)
            (β' k - α' k)) (β' k - α' k) ((T' k).1.vertexLabel ∘ Subtype.val)).dist (y k)
            (cutLeft (contourSegment (cornerVertex (T' k).1.plane) (α' k) (β' k - α' k))
              (β' k - α' k) ((T' k).1.vertexLabel ∘ Subtype.val) (μ' k - i k))
        have hcastNat : ((dQ + (i k - ⌈q * R' k⌉₊) : ℕ) : ℝ) >
            ((dI + ⌈δ * R' k⌉₊ : ℕ) : ℝ) := by
          dsimp [dQ, dI]
          exact_mod_cast hgt
        push_cast at hcastNat
        rw [Nat.cast_sub (hqi k)] at hcastNat
        dsimp [dQ, dI] at hcastNat
        linarith
      exact Or.inl (Or.inl (mem_lowBlockFailures_of_tendsto_left (τ := τ) (lam := lam) hlam
        hφ'top hseg' hx' hRb hq hh hδ (i := i) hqi hhi
        y hycut hfailineq))
    · -- Left boundary, second clause: a gap.
      let i' := fun k => Classical.choose (hbranch k)
      let i := fun k => Classical.choose (Classical.choose_spec (hbranch k))
      have hprops := fun k => Classical.choose_spec (Classical.choose_spec (hbranch k))
      have hhi : ∀ k, (i k : ℝ) ≤ 8 * q * R' k + 1 := by
        intro k
        have h4 : (i k : ℝ) ≤ (⌈4 * q * R' k⌉₊ : ℝ) := by
          exact_mod_cast (hprops k).2.2.2.1
        have hceil := ceil_le_mul_of_one_le (by positivity : 0 ≤ 4 * q) (hR'1 k)
        have hqR : 0 ≤ q * R' k := mul_nonneg hq.le (by linarith [hR'1 k])
        nlinarith
      have hhi' : ∀ k, (i' k : ℝ) ≤ 8 * q * R' k + 1 := by
        intro k
        have h4 : (i' k : ℝ) ≤ (⌈4 * q * R' k⌉₊ : ℝ) := by
          exact_mod_cast (hprops k).2.1
        have hceil := ceil_le_mul_of_one_le (by positivity : 0 ≤ 4 * q) (hR'1 k)
        have hqR : 0 ≤ q * R' k := mul_nonneg hq.le (by linarith [hR'1 k])
        nlinarith
      have hgap : ∀ k,
          (c₁ * R' k ≤ i' k + 1 ∧ (i' k : ℝ) +
            (cutGraph (contourSegment (cornerVertex (T' k).1.plane) (α' k) (β' k - α' k))
              (β' k - α' k) ((T' k).1.vertexLabel ∘ Subtype.val)).dist
              (cutRight (contourSegment (cornerVertex (T' k).1.plane) (α' k) (β' k - α' k))
                (β' k - α' k) (μ' k - i' k))
              (cutLeft (contourSegment (cornerVertex (T' k).1.plane) (α' k) (β' k - α' k))
                (β' k - α' k) ((T' k).1.vertexLabel ∘ Subtype.val) (μ' k - i k)) ≤
            i k + c₂ * R' k + 1) ∨
          (c₁ * R' k ≤ i k + 1 ∧ (i k : ℝ) +
            (cutGraph (contourSegment (cornerVertex (T' k).1.plane) (α' k) (β' k - α' k))
              (β' k - α' k) ((T' k).1.vertexLabel ∘ Subtype.val)).dist
              (cutRight (contourSegment (cornerVertex (T' k).1.plane) (α' k) (β' k - α' k))
                (β' k - α' k) (μ' k - i' k))
              (cutLeft (contourSegment (cornerVertex (T' k).1.plane) (α' k) (β' k - α' k))
                (β' k - α' k) ((T' k).1.vertexLabel ∘ Subtype.val) (μ' k - i k)) ≤
            i' k + c₂ * R' k + 1) := by
        intro k
        have h1 := (hprops k).1
        have h2 := (hprops k).2.1
        have h3 := (hprops k).2.2.1
        have h4 := (hprops k).2.2.2.1
        have hfail'' := (hprops k).2.2.2.2
        left
        refine ⟨?_, ?_⟩
        · have hfl := lt_floor_add_one (x := c₁ * R' k)
          have : (⌊c₁ * R' k⌋₊ : ℝ) ≤ (i' k : ℝ) := by exact_mod_cast h1
          linarith
        · have hceil := ceil_le_mul_of_one_le hc₂.le (hR'1 k)
          have hfailR : ((i' k : ℝ) +
              (cutGraph (contourSegment (cornerVertex (T' k).1.plane) (α' k) (β' k - α' k))
                (β' k - α' k) ((T' k).1.vertexLabel ∘ Subtype.val)).dist
                (cutRight (contourSegment (cornerVertex (T' k).1.plane) (α' k) (β' k - α' k))
                  (β' k - α' k) (μ' k - i' k))
                (cutLeft (contourSegment (cornerVertex (T' k).1.plane) (α' k) (β' k - α' k))
                  (β' k - α' k) ((T' k).1.vertexLabel ∘ Subtype.val) (μ' k - i k)) : ℝ) <
              (i k : ℝ) + (⌈c₂ * R' k⌉₊ : ℝ) := by exact_mod_cast hfail''
          linarith
      exact Or.inl (Or.inr (mem_lowBlockGapFailures_of_tendsto (τ := τ) (lam := lam) hlam
        hφ'top hseg' hx' hRb hh hhi hhi' hgap))
    · -- Right boundary, first clause.
      let y := fun k => Classical.choose (hbranch k)
      let i := fun k => Classical.choose (Classical.choose_spec (hbranch k))
      have hyprops := fun k => Classical.choose_spec (Classical.choose_spec (hbranch k))
      have hqi : ∀ k, ⌈q * R' k⌉₊ ≤ i k := fun k => (hyprops k).2.1
      have hhi : ∀ k, (i k : ℝ) ≤ 8 * q * R' k + 1 := by
        intro k
        have h4 : (i k : ℝ) ≤ (⌈4 * q * R' k⌉₊ : ℝ) := by
          exact_mod_cast (hyprops k).2.2.1
        have hceil := ceil_le_mul_of_one_le (by positivity : 0 ≤ 4 * q) (hR'1 k)
        have hqR : 0 ≤ q * R' k := mul_nonneg hq.le (by linarith [hR'1 k])
        nlinarith
      have hycut : ∀ k, (cutLabel (contourSegment (cornerVertex (T' k).1.plane)
          (α' k) (β' k - α' k)) ((T' k).1.vertexLabel ∘ Subtype.val) (y k) : ℝ) ≤
          ((T' k).1.contourLabels 0).getD (α' k) 0 - (μ' k : ℤ) + c₁ * R' k + 1 := by
        intro k
        have hcl := (hyprops k).1
        have hfloorle : (⌊c₁ * R' k⌋₊ : ℝ) ≤ c₁ * R' k :=
          Nat.floor_le (mul_nonneg hc₁.le (by linarith [hR'1 k]))
        have hcl_int : cutLabel (contourSegment (cornerVertex (T' k).1.plane) (α' k)
            (β' k - α' k)) ((T' k).1.vertexLabel ∘ Subtype.val) (y k) ≤
            ((T' k).1.contourLabels 0).getD (α' k) 0 - (μ' k : ℤ) +
              (⌊c₁ * R' k⌋₊ : ℤ) := by
          calc
            cutLabel _ _ _ ≤ (T' k).1.vertexLabel (cornerVertex (T' k).1.plane (α' k)) -
                (μ' k : ℤ) + (⌊c₁ * R' k⌋₊ : ℤ) := hcl
            _ = ((T' k).1.contourLabels 0).getD (α' k) 0 - (μ' k : ℤ) +
                (⌊c₁ * R' k⌋₊ : ℤ) := by rw [IncrementTree.vertexLabel_cornerVertex]
        have hclR : (cutLabel (contourSegment (cornerVertex (T' k).1.plane) (α' k)
            (β' k - α' k)) ((T' k).1.vertexLabel ∘ Subtype.val) (y k) : ℝ) ≤
            (((T' k).1.contourLabels 0).getD (α' k) 0 : ℝ) - ((μ' k : ℤ) : ℝ) +
              (⌊c₁ * R' k⌋₊ : ℝ) := by
          have h := hcl_int
          push_cast at h ⊢
          exact_mod_cast h
        calc
          (cutLabel _ _ _ : ℝ) ≤ (((T' k).1.contourLabels 0).getD (α' k) 0 : ℝ) -
              ((μ' k : ℤ) : ℝ) + (⌊c₁ * R' k⌋₊ : ℝ) := hclR
          _ ≤ (((T' k).1.contourLabels 0).getD (α' k) 0 : ℝ) -
              ((μ' k : ℤ) : ℝ) + c₁ * R' k + 1 := by
            linarith [hfloorle]
      have hfailineq : ∀ k,
          ((cutGraph (contourSegment (cornerVertex (T' k).1.plane) (α' k) (β' k - α' k))
            (β' k - α' k) ((T' k).1.vertexLabel ∘ Subtype.val)).dist (y k)
            (cutRight (contourSegment (cornerVertex (T' k).1.plane) (α' k) (β' k - α' k))
              (β' k - α' k) (μ' k - i k)) : ℝ) + δ * R' k ≤
          ((cutGraph (contourSegment (cornerVertex (T' k).1.plane) (α' k) (β' k - α' k))
            (β' k - α' k) ((T' k).1.vertexLabel ∘ Subtype.val)).dist (y k)
            (cutRight (contourSegment (cornerVertex (T' k).1.plane) (α' k) (β' k - α' k))
              (β' k - α' k) (μ' k - ⌈q * R' k⌉₊)) : ℝ) + (i k - ⌈q * R' k⌉₊) := by
        intro k
        have hgt := (hyprops k).2.2.2
        have hδle : δ * R' k ≤ (⌈δ * R' k⌉₊ : ℝ) := Nat.le_ceil _
        let dQ := (cutGraph (contourSegment (cornerVertex (T' k).1.plane) (α' k)
            (β' k - α' k)) (β' k - α' k) ((T' k).1.vertexLabel ∘ Subtype.val)).dist (y k)
            (cutRight (contourSegment (cornerVertex (T' k).1.plane) (α' k) (β' k - α' k))
              (β' k - α' k) (μ' k - ⌈q * R' k⌉₊))
        let dI := (cutGraph (contourSegment (cornerVertex (T' k).1.plane) (α' k)
            (β' k - α' k)) (β' k - α' k) ((T' k).1.vertexLabel ∘ Subtype.val)).dist (y k)
            (cutRight (contourSegment (cornerVertex (T' k).1.plane) (α' k) (β' k - α' k))
              (β' k - α' k) (μ' k - i k))
        have hcastNat : ((dQ + (i k - ⌈q * R' k⌉₊) : ℕ) : ℝ) >
            ((dI + ⌈δ * R' k⌉₊ : ℕ) : ℝ) := by
          dsimp [dQ, dI]
          exact_mod_cast hgt
        push_cast at hcastNat
        rw [Nat.cast_sub (hqi k)] at hcastNat
        dsimp [dQ, dI] at hcastNat
        linarith
      exact Or.inl (Or.inl (mem_lowBlockFailures_of_tendsto_right (τ := τ) (lam := lam) hlam
        hφ'top hseg' hx' hRb hq hh hδ (i := i) hqi hhi
        y hycut hfailineq))
    · -- Right boundary, second clause: a gap.
      let i' := fun k => Classical.choose (hbranch k)
      let i := fun k => Classical.choose (Classical.choose_spec (hbranch k))
      have hprops := fun k => Classical.choose_spec (Classical.choose_spec (hbranch k))
      have hhi : ∀ k, (i k : ℝ) ≤ 8 * q * R' k + 1 := by
        intro k
        have h4 : (i k : ℝ) ≤ (⌈4 * q * R' k⌉₊ : ℝ) := by
          exact_mod_cast (hprops k).2.2.2.1
        have hceil := ceil_le_mul_of_one_le (by positivity : 0 ≤ 4 * q) (hR'1 k)
        have hqR : 0 ≤ q * R' k := mul_nonneg hq.le (by linarith [hR'1 k])
        nlinarith
      have hhi' : ∀ k, (i' k : ℝ) ≤ 8 * q * R' k + 1 := by
        intro k
        have h4 : (i' k : ℝ) ≤ (⌈4 * q * R' k⌉₊ : ℝ) := by
          exact_mod_cast (hprops k).2.1
        have hceil := ceil_le_mul_of_one_le (by positivity : 0 ≤ 4 * q) (hR'1 k)
        have hqR : 0 ≤ q * R' k := mul_nonneg hq.le (by linarith [hR'1 k])
        nlinarith
      -- Swap the roles of the two indices for the gap statement.
      let ig := fun k => i' k
      let ipg := fun k => i k
      have hhi_g : ∀ k, (ig k : ℝ) ≤ 8 * q * R' k + 1 := hhi'
      have hhi_pg : ∀ k, (ipg k : ℝ) ≤ 8 * q * R' k + 1 := hhi
      have hgap : ∀ k,
          (c₁ * R' k ≤ ipg k + 1 ∧ (ipg k : ℝ) +
            (cutGraph (contourSegment (cornerVertex (T' k).1.plane) (α' k) (β' k - α' k))
              (β' k - α' k) ((T' k).1.vertexLabel ∘ Subtype.val)).dist
              (cutRight (contourSegment (cornerVertex (T' k).1.plane) (α' k) (β' k - α' k))
                (β' k - α' k) (μ' k - ipg k))
              (cutLeft (contourSegment (cornerVertex (T' k).1.plane) (α' k) (β' k - α' k))
                (β' k - α' k) ((T' k).1.vertexLabel ∘ Subtype.val) (μ' k - ig k)) ≤
            ig k + c₂ * R' k + 1) ∨
          (c₁ * R' k ≤ ig k + 1 ∧ (ig k : ℝ) +
            (cutGraph (contourSegment (cornerVertex (T' k).1.plane) (α' k) (β' k - α' k))
              (β' k - α' k) ((T' k).1.vertexLabel ∘ Subtype.val)).dist
              (cutRight (contourSegment (cornerVertex (T' k).1.plane) (α' k) (β' k - α' k))
                (β' k - α' k) (μ' k - ipg k))
              (cutLeft (contourSegment (cornerVertex (T' k).1.plane) (α' k) (β' k - α' k))
                (β' k - α' k) ((T' k).1.vertexLabel ∘ Subtype.val) (μ' k - ig k)) ≤
            ipg k + c₂ * R' k + 1) := by
        intro k
        have h1 := (hprops k).1
        have h3 := (hprops k).2.2.1
        have hfail'' := (hprops k).2.2.2.2
        -- Under the swap, `ig = i'` and `ipg = i`; use the second alternative.
        right
        refine ⟨?_, ?_⟩
        · have hfl := lt_floor_add_one (x := c₁ * R' k)
          have : (⌊c₁ * R' k⌋₊ : ℝ) ≤ (i' k : ℝ) := by exact_mod_cast h1
          dsimp [ig]
          linarith
        · have hceil := ceil_le_mul_of_one_le hc₂.le (hR'1 k)
          have hfailR : ((i' k : ℝ) +
              (cutGraph (contourSegment (cornerVertex (T' k).1.plane) (α' k) (β' k - α' k))
                (β' k - α' k) ((T' k).1.vertexLabel ∘ Subtype.val)).dist
                (cutLeft (contourSegment (cornerVertex (T' k).1.plane) (α' k) (β' k - α' k))
                  (β' k - α' k) ((T' k).1.vertexLabel ∘ Subtype.val) (μ' k - i' k))
                (cutRight (contourSegment (cornerVertex (T' k).1.plane) (α' k) (β' k - α' k))
                  (β' k - α' k) (μ' k - i k)) : ℝ) <
              (i k : ℝ) + (⌈c₂ * R' k⌉₊ : ℝ) := by exact_mod_cast hfail''
          have hcomm : (cutGraph (contourSegment (cornerVertex (T' k).1.plane)
              (α' k) (β' k - α' k)) (β' k - α' k)
              ((T' k).1.vertexLabel ∘ Subtype.val)).dist
              (cutRight (contourSegment (cornerVertex (T' k).1.plane) (α' k) (β' k - α' k))
                (β' k - α' k) (μ' k - i k))
              (cutLeft (contourSegment (cornerVertex (T' k).1.plane) (α' k) (β' k - α' k))
                (β' k - α' k) ((T' k).1.vertexLabel ∘ Subtype.val) (μ' k - i' k)) =
              (cutGraph (contourSegment (cornerVertex (T' k).1.plane) (α' k) (β' k - α' k))
                (β' k - α' k) ((T' k).1.vertexLabel ∘ Subtype.val)).dist
                (cutLeft (contourSegment (cornerVertex (T' k).1.plane) (α' k) (β' k - α' k))
                  (β' k - α' k) ((T' k).1.vertexLabel ∘ Subtype.val) (μ' k - i' k))
                (cutRight (contourSegment (cornerVertex (T' k).1.plane) (α' k) (β' k - α' k))
                  (β' k - α' k) (μ' k - i k)) :=
            SimpleGraph.dist_comm (G := cutGraph _ _ _)
          dsimp [ig, ipg]
          rw [hcomm]
          linarith
      exact Or.inl (Or.inr (mem_lowBlockGapFailures_of_tendsto (τ := τ) (lam := lam) hlam
        hφ'top hseg' hx' hRb hh hhi_g hhi_pg hgap))
    · -- Gate failure.
      let i' := fun k => Classical.choose (hbranch k)
      let i := fun k => Classical.choose (Classical.choose_spec (hbranch k))
      have hprops := fun k => Classical.choose_spec (Classical.choose_spec (hbranch k))
      have hhi : ∀ k, (i k : ℝ) ≤ 8 * q * R' k + 1 := by
        intro k
        have h4 : (i k : ℝ) ≤ (⌊8 * q * R' k⌋₊ : ℝ) := by
          exact_mod_cast (hprops k).2.2.2.1
        have hfloor : (⌊8 * q * R' k⌋₊ : ℝ) ≤ 8 * q * R' k :=
          Nat.floor_le (mul_nonneg (by positivity : 0 ≤ 8 * q) (by linarith [hR'1 k]))
        linarith
      have hhi' : ∀ k, (i' k : ℝ) ≤ 8 * q * R' k + 1 := by
        intro k
        have h4 : (i' k : ℝ) ≤ (⌊8 * q * R' k⌋₊ : ℝ) := by
          exact_mod_cast (hprops k).2.1
        have hfloor : (⌊8 * q * R' k⌋₊ : ℝ) ≤ 8 * q * R' k :=
          Nat.floor_le (mul_nonneg (by positivity : 0 ≤ 8 * q) (by linarith [hR'1 k]))
        linarith
      have hgap : ∀ k,
          (η * R' k ≤ i' k + 1 ∧ (i' k : ℝ) +
            (cutGraph (contourSegment (cornerVertex (T' k).1.plane) (α' k) (β' k - α' k))
              (β' k - α' k) ((T' k).1.vertexLabel ∘ Subtype.val)).dist
              (cutRight (contourSegment (cornerVertex (T' k).1.plane) (α' k) (β' k - α' k))
                (β' k - α' k) (μ' k - i' k))
              (cutLeft (contourSegment (cornerVertex (T' k).1.plane) (α' k) (β' k - α' k))
                (β' k - α' k) ((T' k).1.vertexLabel ∘ Subtype.val) (μ' k - i k)) ≤
            i k + c₃ * R' k + 1) ∨
          (η * R' k ≤ i k + 1 ∧ (i k : ℝ) +
            (cutGraph (contourSegment (cornerVertex (T' k).1.plane) (α' k) (β' k - α' k))
              (β' k - α' k) ((T' k).1.vertexLabel ∘ Subtype.val)).dist
              (cutRight (contourSegment (cornerVertex (T' k).1.plane) (α' k) (β' k - α' k))
                (β' k - α' k) (μ' k - i' k))
              (cutLeft (contourSegment (cornerVertex (T' k).1.plane) (α' k) (β' k - α' k))
                (β' k - α' k) ((T' k).1.vertexLabel ∘ Subtype.val) (μ' k - i k)) ≤
            i' k + c₃ * R' k + 1) := by
        intro k
        have h1 := (hprops k).1
        have h2 := (hprops k).2.1
        have h3 := (hprops k).2.2.1
        have h4 := (hprops k).2.2.2.1
        have hlt := (hprops k).2.2.2.2
        have hceil_c₃ := ceil_le_mul_of_one_le hc₃.le (hR'1 k)
        rcases le_total (i' k) (i k) with hle | hle
        · left
          refine ⟨?_, ?_⟩
          · have hleceil : η * R' k ≤ (⌈η * R' k⌉₊ : ℝ) := Nat.le_ceil _
            have : (⌈η * R' k⌉₊ : ℝ) ≤ (i' k : ℝ) := by exact_mod_cast h1
            linarith
          · have hltR : ((cutGraph (contourSegment (cornerVertex (T' k).1.plane)
                (α' k) (β' k - α' k)) (β' k - α' k)
                ((T' k).1.vertexLabel ∘ Subtype.val)).dist
                (cutRight (contourSegment (cornerVertex (T' k).1.plane) (α' k) (β' k - α' k))
                  (β' k - α' k) (μ' k - i' k))
                (cutLeft (contourSegment (cornerVertex (T' k).1.plane) (α' k) (β' k - α' k))
                  (β' k - α' k) ((T' k).1.vertexLabel ∘ Subtype.val) (μ' k - i k)) : ℝ) <
                (⌈c₃ * R' k⌉₊ : ℝ) := by exact_mod_cast hlt
            have hi'le : (i' k : ℝ) ≤ (i k : ℝ) := by exact_mod_cast hle
            linarith
        · right
          refine ⟨?_, ?_⟩
          · have hleceil : η * R' k ≤ (⌈η * R' k⌉₊ : ℝ) := Nat.le_ceil _
            have : (⌈η * R' k⌉₊ : ℝ) ≤ (i k : ℝ) := by exact_mod_cast h3
            linarith
          · have hltR : ((cutGraph (contourSegment (cornerVertex (T' k).1.plane)
                (α' k) (β' k - α' k)) (β' k - α' k)
                ((T' k).1.vertexLabel ∘ Subtype.val)).dist
                (cutRight (contourSegment (cornerVertex (T' k).1.plane) (α' k) (β' k - α' k))
                  (β' k - α' k) (μ' k - i' k))
                (cutLeft (contourSegment (cornerVertex (T' k).1.plane) (α' k) (β' k - α' k))
                  (β' k - α' k) ((T' k).1.vertexLabel ∘ Subtype.val) (μ' k - i k)) : ℝ) <
                (⌈c₃ * R' k⌉₊ : ℝ) := by exact_mod_cast hlt
            have hile : (i k : ℝ) ≤ (i' k : ℝ) := by exact_mod_cast hle
            linarith
      exact Or.inr (mem_lowBlockGapFailures_of_tendsto (τ := τ) (lam := lam) hlam
        hφ'top hseg' hx' hRb hh hhi hhi' hgap)
  calc
    (π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))) X
        ≤ (π : Measure _) (A ∪ B ∪ C) := measure_mono hsub
    _ ≤ (π : Measure _) (A ∪ B) + (π : Measure _) C := measure_union_le _ _
    _ ≤ ((π : Measure _) A + (π : Measure _) B) + (π : Measure _) C := by
        gcongr
        exact measure_union_le _ _
    _ ≤ (p + p) + p := by
        have hA : (π : Measure _) A ≤ p := hboundConf π hπ
        have hB : (π : Measure _) B ≤ p := hboundGap₁ π hπ
        have hC : (π : Measure _) C ≤ p := hboundGap₂ π hπ
        gcongr
    _ = 3 * p := by ring

private lemma goodBlock_of_mem
    {U : Set (C(I, ℝ) × C(I, ℝ))} {τ : I}
    {lam h₁ h₂ κ d w q c₁ c₂ c₃ η δ R : ℝ} {n : ℕ} {c : I}
    (hκ : 0 < κ)
    (T : IncrementTreeWithEdges n) (hn : 0 < n)
    (hR1 : 1 ≤ R) (hnfloor : n = ⌊(9 / 8 : ℝ) * R ^ 4⌋₊)
    (hc1 : (c : ℝ) < 1) (he2 : h₂ < T.scaledContour c)
    (he3 : ∀ s, T.scaledContour s ≤ 3)
    (hUblock : ∀ a b : I, a ≤ c → c ≤ b →
      T.scaledContour a = T.scaledContour b → h₁ ≤ T.scaledContour a →
      T.scaledContour a ≤ h₂ → (∀ r ∈ Icc a b, T.scaledContour a ≤ T.scaledContour r) →
      κ ≤ (b : ℝ) - (a : ℝ) ∧ (b : ℝ) - (a : ℝ) ≤ 1 - κ ∧
        ∃ o m : I, IsLowBlock τ lam T.scaledContour T.scaledLabels a b o m ∧
          |T.scaledLabels a - T.scaledLabels o - d| ≤ w / 2)
    (hTcode : T.scaledCode ∈ U)
    (hnotBad : ¬ BadTree U τ (lam := lam) (q := q) (c₁ := c₁) (c₂ := c₂)
      (η := η) (δ := δ) (c₃ := c₃) n T)
    {k : ℕ}
    (hk1 : h₁ * √(((2 * n : ℕ) : ℝ)) ≤ (k : ℝ))
    (hk2 : (k : ℝ) ≤ h₂ * √(((2 * n : ℕ) : ℝ)))
    (hdepth_est : ∀ μ : ℕ, |distanceScale n * (μ : ℝ) - d| ≤ w / 2 →
      |(μ : ℝ) - d * R| ≤ w * R)
    (hnlo : R ^ 4 ≤ (n : ℝ)) (hnhi : (n : ℝ) ≤ 2 * R ^ 4)
    (hsqrt3 : 3 * √(2 * (n : ℝ)) ≤ 5 * R ^ 2) :
    ∃ (T₀ : IncrementTree) (α : ℕ) (J : IncrementTree),
      contourHeight T.1 α = k ∧ T.1 = IncrementTree.graft T₀ α J ∧
      α ≤ 2 * T₀.numNodes ∧ J.IsPlanted ∧
      (J.numNodes : ℝ) ≤ (1 - κ) * n ∧
      IsGoodBlock q c₁ c₂ c₃ η δ κ d w R J := by
  classical
  obtain ⟨i0, hi0N, hi0gt, hi0lo, hi0hi⟩ :=
    exists_grid_height_gt T hn hc1 he2
  rw [← sqrt_two_mul_nat] at hi0gt
  obtain ⟨α, β, T₀, J, μ, hαi0, hi0β, hβN, hTαk, hTeq, hαT0, hbeq, hJplant,
    hseg, hdepth_close, hsize_lo, hsize_hi⟩ :=
    exists_block_segment T hn hc1 hk1 hk2 hi0N hi0gt hi0lo hi0hi hUblock
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have htwoNpos : (0 : ℝ) < (((2 * n : ℕ) : ℝ)) := by
    have : (0 : ℝ) < (n : ℝ) := hnpos
    push_cast
    linarith
  have hJnum_eq : 2 * (J.numNodes : ℝ) = (β : ℝ) - (α : ℝ) := by
    have h := congrArg (fun t : ℕ => (t : ℝ)) hbeq
    push_cast at h
    linarith
  have hJle : (J.numNodes : ℝ) ≤ (1 - κ) * (n : ℝ) := by
    have h := hsize_hi
    have hmul := (div_le_iff₀ htwoNpos).mp (by simpa using h : ((β : ℝ) - (α : ℝ)) /
      ((2 * n : ℕ) : ℝ) ≤ 1 - κ)
    have hβ := hJnum_eq
    have hmul2 : ((β : ℝ) - (α : ℝ)) ≤ 2 * ((1 - κ) * (n : ℝ)) := by
      calc
        ((β : ℝ) - (α : ℝ)) ≤ (1 - κ) * (((2 * n : ℕ) : ℝ)) := hmul
        _ = 2 * ((1 - κ) * (n : ℝ)) := by push_cast; ring
    linarith
  have hκnum : κ * R ^ 4 ≤ (J.numNodes : ℝ) := by
    have hmul := (le_div_iff₀ htwoNpos).mp (by simpa using hsize_lo :
      κ ≤ ((β : ℝ) - (α : ℝ)) / ((2 * n : ℕ) : ℝ))
    have hβ := hJnum_eq
    have hmul2 : 2 * (κ * (n : ℝ)) ≤ ((β : ℝ) - (α : ℝ)) := by
      calc
        2 * (κ * (n : ℝ)) = κ * (((2 * n : ℕ) : ℝ)) := by push_cast; ring
        _ ≤ ((β : ℝ) - (α : ℝ)) := hmul
    have hκn : κ * (n : ℝ) ≤ (J.numNodes : ℝ) := by linarith
    have hκR : κ * R ^ 4 ≤ κ * (n : ℝ) :=
      mul_le_mul_of_nonneg_left hnlo hκ.le
    linarith
  have hnum : ((J.numNodes : ℕ) : ℝ) ≤ 2 * R ^ 4 := by
    have hβbound : (β : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by exact_mod_cast hβN
    have hJlen : 2 * (J.numNodes : ℝ) ≤ 2 * (n : ℝ) := by nlinarith [hJnum_eq, hβbound]
    have : (J.numNodes : ℝ) ≤ (n : ℝ) := by nlinarith
    linarith
  have hTval : ∀ i ≤ 2 * J.numNodes,
      contourHeight T.1 (α + i) = contourHeight T₀ α + contourHeight J i := by
    intro i hi
    have hqM : α + i ≤ 2 * (T₀.numNodes + J.numNodes) := by
      have hβn : β ≤ 2 * T.1.numNodes := by
        simpa [T.2] using hβN
      omega
    have hg := IncrementTree.getD_contourHeights_graft T₀ J hαT0 (i := α + i) hqM
    rw [ite_eq_right (by omega : ¬ α + i < α),
      ite_eq_left (by omega : α + i ≤ α + 2 * J.numNodes),
      Nat.add_sub_cancel_left] at hg
    rw [hTeq]
    exact hg
  have hT0αk : contourHeight T₀ α = k := by
    have h0 := hTval 0 (Nat.zero_le _)
    rw [add_zero, hTαk, contourHeight_zero J, add_zero] at h0
    exact h0.symm
  have hheight : ∀ i, (contourHeight J i : ℝ) ≤ 5 * R ^ 2 := by
    intro i
    by_cases hi : i ≤ 2 * J.numNodes
    · have hTi : α + i ≤ 2 * n := by omega
      have hTb := contourHeight_le_of_scaledContour_le T hn (B := 3) he3 hTi
      have hrel := hTval i hi
      have hle : contourHeight J i ≤ contourHeight T.1 (α + i) := by
        rw [hrel, hT0αk]
        omega
      have hleR : (contourHeight J i : ℝ) ≤ (contourHeight T.1 (α + i) : ℝ) := by
        exact_mod_cast hle
      have : 3 * √(2 * (n : ℝ)) ≤ 5 * R ^ 2 := hsqrt3
      simpa [push_cast] using le_trans hleR (le_trans hTb this)
    · have hz := contourHeight_eq_zero_of_gt J (lt_of_not_ge hi)
      rw [hz]
      have : 0 ≤ 5 * R ^ 2 := by positivity
      simpa using this
  have hμR : |(μ : ℝ) - d * R| ≤ w * R := hdepth_est μ hdepth_close
  have hLseg : IsLeftConfluent (contourSegment (cornerVertex T.1.plane) α (β - α))
      (β - α) (T.1.vertexLabel ∘ Subtype.val) μ
      ⌈q * R⌉₊ ⌈4 * q * R⌉₊ ⌊c₁ * R⌋₊ ⌈c₂ * R⌉₊ ⌈δ * R⌉₊ := by
    by_contra h
    exact hnotBad ⟨hTcode, R, hR1, hnfloor, α, β, μ, hseg, Or.inl h⟩
  have hRseg : IsRightConfluent (contourSegment (cornerVertex T.1.plane) α (β - α))
      (β - α) (T.1.vertexLabel ∘ Subtype.val) μ
      ⌈q * R⌉₊ ⌈4 * q * R⌉₊ ⌊c₁ * R⌋₊ ⌈c₂ * R⌉₊ ⌈δ * R⌉₊ := by
    by_contra h
    exact hnotBad ⟨hTcode, R, hR1, hnfloor, α, β, μ, hseg, Or.inr (Or.inl h)⟩
  have hGseg : IsGate (contourSegment (cornerVertex T.1.plane) α (β - α))
      (β - α) (T.1.vertexLabel ∘ Subtype.val) μ ⌈η * R⌉₊ ⌊8 * q * R⌋₊ ⌈c₃ * R⌉₊ := by
    by_contra h
    exact hnotBad ⟨hTcode, R, hR1, hnfloor, α, β, μ, hseg, Or.inr (Or.inr h)⟩
  have hgood : IsGoodBlock q c₁ c₂ c₃ η δ κ d w R J :=
    isGoodBlock_of_segment T hseg hTeq hαT0 hbeq hJplant hκnum hnum hheight hμR
      hLseg hRseg hGseg
  exact ⟨T₀, α, J, hTαk, hTeq, hαT0, hJplant, hJle, hgood⟩

private lemma eventually_count_bounds {h₁ h₂ : ℝ} (h12 : h₁ < h₂) :
    ∀ᶠ n : ℕ in atTop,
      (h₂ - h₁) / 16 * √(n : ℝ) + 1 ≤ ((h₂ - h₁) / 8) * √(2 * (n : ℝ)) ∧
      1 ≤ (7 / 8) * (h₂ - h₁) * √(2 * (n : ℝ)) ∧
      (h₂ - h₁) / 16 * √(n : ℝ) ≤ (⌊((h₂ - h₁) / 8) * √(2 * (n : ℝ))⌋₊ : ℝ) := by
  have hdpos : 0 < h₂ - h₁ := sub_pos.mpr h12
  have hsqrt_top : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hcpos : 0 < (h₂ - h₁) / 16 := by positivity
  have hev : ∀ᶠ n : ℕ in atTop, 1 ≤ (h₂ - h₁) / 16 * √(n : ℝ) := by
    have h : Tendsto (fun n : ℕ => (h₂ - h₁) / 16 * √(n : ℝ)) atTop atTop :=
      hsqrt_top.const_mul_atTop hcpos
    exact h.eventually_ge_atTop (1 : ℝ)
  filter_upwards [hev] with n hn
  have hsqrt2 : √(n : ℝ) ≤ √(2 * (n : ℝ)) :=
    Real.sqrt_le_sqrt (by
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith)
  have hdouble : 2 * ((h₂ - h₁) / 16 * √(n : ℝ)) ≤ (h₂ - h₁) / 8 * √(2 * (n : ℝ)) := by
    have h := mul_le_mul_of_nonneg_left hsqrt2 (by positivity : 0 ≤ (h₂ - h₁) / 8)
    calc
      2 * ((h₂ - h₁) / 16 * √(n : ℝ)) = (h₂ - h₁) / 8 * √(n : ℝ) := by ring
      _ ≤ (h₂ - h₁) / 8 * √(2 * (n : ℝ)) := h
  have hmul1 : (h₂ - h₁) / 16 * √(n : ℝ) ≤ (h₂ - h₁) / 8 * √(2 * (n : ℝ)) := by
    have h1 : (h₂ - h₁) / 16 * √(n : ℝ) ≤ (h₂ - h₁) / 16 * √(2 * (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hsqrt2 (by positivity)
    have h2 : (h₂ - h₁) / 16 * √(2 * (n : ℝ)) ≤ (h₂ - h₁) / 8 * √(2 * (n : ℝ)) := by
      have : 0 ≤ √(2 * (n : ℝ)) := Real.sqrt_nonneg _
      nlinarith
    linarith
  have hsecond : 1 ≤ (7 / 8) * (h₂ - h₁) * √(2 * (n : ℝ)) := by
    have h1 : (h₂ - h₁) / 16 * √(n : ℝ) ≤ (7 / 8) * (h₂ - h₁) * √(2 * (n : ℝ)) := by
      have hbase : (h₂ - h₁) / 16 ≤ (7 / 8) * (h₂ - h₁) := by nlinarith
      calc
        (h₂ - h₁) / 16 * √(n : ℝ) ≤ ((h₂ - h₁) / 16) * √(2 * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hsqrt2 (by positivity)
        _ ≤ ((7 / 8) * (h₂ - h₁)) * √(2 * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hbase (Real.sqrt_nonneg _)
        _ = (7 / 8) * (h₂ - h₁) * √(2 * (n : ℝ)) := by ring
    linarith
  have hthird : (h₂ - h₁) / 16 * √(n : ℝ) ≤
      (⌊((h₂ - h₁) / 8) * √(2 * (n : ℝ))⌋₊ : ℝ) := by
    have hfl := Nat.lt_floor_add_one (((h₂ - h₁) / 8) * √(2 * (n : ℝ)))
    linarith
  exact ⟨by linarith, hsecond, hthird⟩

private lemma encard_reps_ge_of_mem
    {U : Set (C(I, ℝ) × C(I, ℝ))} {τ : I}
    {lam h₁ h₂ κ d w q c₁ c₂ c₃ η δ R : ℝ} {n : ℕ} {c : I}
    (h₁pos : 0 < h₁) (h12 : h₁ < h₂) (hκ : 0 < κ)
    (T : IncrementTreeWithEdges n) (hn : 0 < n)
    (hR1 : 1 ≤ R) (hnfloor : n = ⌊(9 / 8 : ℝ) * R ^ 4⌋₊)
    (hc1 : (c : ℝ) < 1) (he2 : h₂ < T.scaledContour c)
    (he3 : ∀ s, T.scaledContour s ≤ 3)
    (hUblock : ∀ a b : I, a ≤ c → c ≤ b →
      T.scaledContour a = T.scaledContour b → h₁ ≤ T.scaledContour a →
      T.scaledContour a ≤ h₂ → (∀ r ∈ Icc a b, T.scaledContour a ≤ T.scaledContour r) →
      κ ≤ (b : ℝ) - (a : ℝ) ∧ (b : ℝ) - (a : ℝ) ≤ 1 - κ ∧
        ∃ o m : I, IsLowBlock τ lam T.scaledContour T.scaledLabels a b o m ∧
          |T.scaledLabels a - T.scaledLabels o - d| ≤ w / 2)
    (hTcode : T.scaledCode ∈ U)
    (hnotBad : ¬ BadTree U τ (lam := lam) (q := q) (c₁ := c₁) (c₂ := c₂)
      (η := η) (δ := δ) (c₃ := c₃) n T)
    (hdepth_est : ∀ μ : ℕ, |distanceScale n * (μ : ℝ) - d| ≤ w / 2 →
      |(μ : ℝ) - d * R| ≤ w * R)
    (hnlo : R ^ 4 ≤ (n : ℝ)) (hnhi : (n : ℝ) ≤ 2 * R ^ 4)
    (hsqrt3 : 3 * √(2 * (n : ℝ)) ≤ 5 * R ^ 2)
    (hcount : (h₂ - h₁) / 16 * √(n : ℝ) + 1 ≤ ((h₂ - h₁) / 8) * √(2 * (n : ℝ)) ∧
      1 ≤ (7 / 8) * (h₂ - h₁) * √(2 * (n : ℝ)) ∧
      (h₂ - h₁) / 16 * √(n : ℝ) ≤ (⌊((h₂ - h₁) / 8) * √(2 * (n : ℝ))⌋₊ : ℝ)) :
    let M : ℕ := ⌊((h₂ - h₁) / 8) * √(2 * (n : ℝ))⌋₊
    let K : Set IncrementTree :=
      {J | IsGoodBlock q c₁ c₂ c₃ η δ κ d w R J ∧ (J.numNodes : ℝ) ≤ (1 - κ) * n}
    (M : ℕ∞) ≤ ({x : IncrementTree × ℕ × IncrementTree |
      x.2.1 ≤ 2 * x.1.numNodes ∧ x.2.2 ∈ K ∧
        T.1 = IncrementTree.graft x.1 x.2.1 x.2.2}).encard := by
  classical
  intro M K
  let a0 : ℕ := ⌈h₁ * √(2 * (n : ℝ))⌉₊
  have hgood : ∀ j, j < M →
      ∃ (T₀ : IncrementTree) (α : ℕ) (J : IncrementTree),
        contourHeight T.1 α = a0 + j ∧ T.1 = IncrementTree.graft T₀ α J ∧
        α ≤ 2 * T₀.numNodes ∧ J.IsPlanted ∧
        (J.numNodes : ℝ) ≤ (1 - κ) * n ∧
        IsGoodBlock q c₁ c₂ c₃ η δ κ d w R J := by
    intro j hj
    have hk1 : h₁ * √(((2 * n : ℕ) : ℝ)) ≤ ((a0 + j : ℕ) : ℝ) := by
      have hle : h₁ * √(((2 * n : ℕ) : ℝ)) ≤ (a0 : ℝ) := by
        dsimp [a0]
        have h := Nat.le_ceil (h₁ * √(2 * (n : ℝ)))
        simpa [sqrt_two_mul_nat] using h
      have : (a0 : ℝ) ≤ ((a0 + j : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right a0 j
      linarith
    have hk2 : ((a0 + j : ℕ) : ℝ) ≤ h₂ * √(((2 * n : ℕ) : ℝ)) := by
      have ha0lt : (a0 : ℝ) < h₁ * √(2 * (n : ℝ)) + 1 := by
        dsimp [a0]
        have hnonneg : 0 ≤ h₁ * √(2 * (n : ℝ)) :=
          mul_nonneg h₁pos.le (Real.sqrt_nonneg _)
        have := Nat.ceil_lt_add_one hnonneg
        simpa using this
      have hjlt : (j : ℝ) < ((h₂ - h₁) / 8) * √(2 * (n : ℝ)) := by
        have hltM : j < ⌊((h₂ - h₁) / 8) * √(2 * (n : ℝ))⌋₊ := hj
        have hfl : (⌊((h₂ - h₁) / 8) * √(2 * (n : ℝ))⌋₊ : ℝ) ≤
            ((h₂ - h₁) / 8) * √(2 * (n : ℝ)) := by
          apply Nat.floor_le
          have hdpos : 0 < h₂ - h₁ := sub_pos.mpr h12
          positivity
        have hcast : (j : ℝ) < (⌊((h₂ - h₁) / 8) * √(2 * (n : ℝ))⌋₊ : ℝ) := by
          exact_mod_cast hltM
        linarith
      have hbig : 1 + ((h₂ - h₁) / 8) * √(2 * (n : ℝ)) ≤
          (h₂ - h₁) * √(2 * (n : ℝ)) := by
        linarith [hcount.2.1]
      have hsum : ((a0 + j : ℕ) : ℝ) = (a0 : ℝ) + (j : ℝ) := by push_cast; ring
      have hsqrt_eq : √(((2 * n : ℕ) : ℝ)) = √(2 * (n : ℝ)) := sqrt_two_mul_nat n
      rw [hsqrt_eq]
      have hdiff : h₂ * √(2 * (n : ℝ)) = h₁ * √(2 * (n : ℝ)) +
          (h₂ - h₁) * √(2 * (n : ℝ)) := by ring
      linarith
    exact goodBlock_of_mem (U := U) (τ := τ) (lam := lam) (h₁ := h₁) (h₂ := h₂)
      (κ := κ) (d := d) (w := w) (q := q) (c₁ := c₁) (c₂ := c₂) (c₃ := c₃)
      (η := η) (δ := δ) (R := R) (n := n) (c := c) (k := a0 + j)
      hκ T hn hR1 hnfloor hc1 he2 he3 hUblock hTcode hnotBad hk1 hk2
      hdepth_est hnlo hnhi hsqrt3
  let P : ℕ → IncrementTree × ℕ × IncrementTree → Prop := fun j x =>
    contourHeight T.1 x.2.1 = a0 + j ∧ T.1 = IncrementTree.graft x.1 x.2.1 x.2.2 ∧
    x.2.1 ≤ 2 * x.1.numNodes ∧ x.2.2.IsPlanted ∧
    (x.2.2.numNodes : ℝ) ≤ (1 - κ) * n ∧
    IsGoodBlock q c₁ c₂ c₃ η δ κ d w R x.2.2
  have hP : ∀ j, j < M → ∃ x, P j x := by
    intro j hj
    obtain ⟨T₀, α, J, h1, h2, h3, h4, h5, h6⟩ := hgood j hj
    exact ⟨(T₀, α, J), h1, h2, h3, h4, h5, h6⟩
  let f : ℕ → IncrementTree × ℕ × IncrementTree := fun j =>
    if hj : j < M then Classical.choose (hP j hj)
    else (.nil, 0, .nil)
  have hf_spec : ∀ j (hj : j < M), P j (f j) := by
    intro j hj
    have : f j = Classical.choose (hP j hj) := by dsimp [f]; rw [dite_eq_left hj]
    rw [this]
    exact Classical.choose_spec (hP j hj)
  let Reps : Set (IncrementTree × ℕ × IncrementTree) :=
    {x | x.2.1 ≤ 2 * x.1.numNodes ∧ x.2.2 ∈ K ∧
      T.1 = IncrementTree.graft x.1 x.2.1 x.2.2}
  have hmaps : Set.MapsTo f {j : ℕ | j < M} Reps := by
    intro j hj
    have hj' : j < M := hj
    have hspec := hf_spec j hj'
    rcases hspec with ⟨hH, hgr, hle, hplant, hnum, hgoodJ⟩
    refine ⟨hle, ?_, hgr⟩
    exact ⟨hgoodJ, hnum⟩
  have hinj : Set.InjOn f {j : ℕ | j < M} := by
    intro j₁ hj₁ j₂ hj₂ heq
    have hj₁' : j₁ < M := hj₁
    have hj₂' : j₂ < M := hj₂
    have h1 := hf_spec j₁ hj₁'
    have h2 := hf_spec j₂ hj₂'
    have hα : (f j₁).2.1 = (f j₂).2.1 := congrArg (fun x => x.2.1) heq
    have hheight : a0 + j₁ = a0 + j₂ := by
      rw [← h1.1, ← h2.1, hα]
    omega
  have henc := Set.encard_le_encard_of_injOn hmaps hinj
  have hdom : ({j : ℕ | j < M} : Set ℕ).encard = (M : ℕ∞) := Set.Nat.encard_range M
  rw [hdom] at henc
  exact henc

-- One long estimate, with many explicit constants.
set_option maxHeartbeats 400000 in
private theorem exists_le_tsum_isGoodBlock_aux
    (hconfluence : ∀ (τ : I) {lam q h : ℝ} (_hq : 0 < q) (_hlam : 0 < lam)
        (_hh : h < lam) {p : ℝ≥0∞} (_hp : 0 < p),
      ∃ r : ℝ, 0 < r ∧ ∀ π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)),
        IsScaledTripleLimit π →
          (π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)))
            (lowBlockConfluenceFailures τ lam q h r ∪
              lowBlockLineFailures τ lam q h r) ≤ p)
    (hgap : ∀ (τ : I) {lam η h : ℝ} (_hη : 0 < η) (_hlam : 0 < lam)
        (_hh : h < lam) {p : ℝ≥0∞} (_hp : 0 < p),
      ∃ r : ℝ, 0 < r ∧ ∀ π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)),
        IsScaledTripleLimit π →
          (π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)))
            (lowBlockGapFailures τ lam η h r) ≤ p)
    {q d w : ℝ} (hq : 0 < q) (hd : 10 * q < d) (hw : 0 < w) :
    ∃ κ c₁ c₂ : ℝ, 0 < κ ∧ 0 < c₁ ∧ 0 < c₂ ∧
      ∀ η : ℝ, 0 < η → ∃ c₃ g : ℝ, 0 < c₃ ∧ 0 < g ∧
        ∀ δ : ℝ, 0 < δ → ∀ᶠ R in atTop,
          ENNReal.ofReal (g / R ^ 2) ≤
            ∑' J : IncrementTree,
              {J | IsGoodBlock q c₁ c₂ c₃ η δ κ d w R J}.indicator
                IncrementTree.weight J := by
  classical
  obtain ⟨τ, c, h₁, h₂, κ, p₀, U, h₁pos, h12, hκpos, hp₀pos, hevent, hUprop⟩ :=
    exists_lowBlock_template (d := d) (w := w / 2) (lam := 10 * q)
      (by linarith) (by linarith) hd
  let p : ℝ≥0∞ := min p₀ 1
  have hp_pos : 0 < p := lt_min hp₀pos (by simp)
  have hp_le_p₀ : p ≤ p₀ := min_le_left _ _
  have hp_le_one : p ≤ 1 := min_le_right _ _
  have hp_top : p ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hp_le_one
  have hp8 : 0 < p / 8 := ENNReal.div_pos hp_pos.ne' (by norm_num)
  obtain ⟨c₁, hc₁pos, hconf⟩ :=
    hconfluence τ (lam := 10 * q) (q := q) (h := 8 * q) hq (by linarith) (by nlinarith)
      (p := p / 8) hp8
  obtain ⟨c₂, hc₂pos, hgap₁⟩ :=
    hgap τ (lam := 10 * q) (η := c₁) (h := 8 * q) hc₁pos (by linarith) (by nlinarith)
      (p := p / 8) hp8
  refine ⟨κ, c₁, c₂, hκpos, hc₁pos, hc₂pos, ?_⟩
  intro η hηpos
  obtain ⟨c₃, hc₃pos, hgap₂⟩ :=
    hgap τ (lam := 10 * q) (η := η) (h := 8 * q) hηpos (by linarith) (by nlinarith)
      (p := p / 8) hp8
  obtain ⟨C, hCpos, hCbound⟩ := exists_lintegral_encard_graft_le hκpos
  let pR : ℝ := p.toReal
  have hpRpos : 0 < pR := ENNReal.toReal_pos hp_pos.ne' hp_top
  let g : ℝ := (h₂ - h₁) * pR / (64 * C)
  have hdpos : 0 < h₂ - h₁ := sub_pos.mpr h12
  have hgpos : 0 < g := by
    dsimp [g]
    positivity
  refine ⟨c₃, g, hc₃pos, hgpos, ?_⟩
  intro δ hδpos
  let B : ∀ n, Set (IncrementTreeWithEdges n) := fun n =>
    {T | BadTree U τ (lam := 10 * q) (q := q) (c₁ := c₁) (c₂ := c₂)
      (η := η) (δ := δ) (c₃ := c₃) n T}
  have hbad_le : ∀ π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)),
      IsScaledTripleLimit π →
        (π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)))
          {x | ∃ φ : ℕ → ℕ, StrictMono φ ∧
            ∃ T : ∀ k, IncrementTreeWithEdges (φ k),
              (∀ k, B (φ k) (T k)) ∧
              Tendsto (fun k => (T k).scaledTriple) atTop (𝓝 x)} ≤ 3 * (p / 8) := by
    intro π hπ
    exact badTree_limit_measure_le (U := U) (τ := τ) (lam := 10 * q) (q := q)
      (c₁ := c₁) (c₂ := c₂) (η := η) (δ := δ) (c₃ := c₃) (p := p / 8)
      (by linarith) (by nlinarith) hq hδpos hc₁pos hc₂pos hc₃pos
      hconf hgap₁ hgap₂ π hπ
  have hlt_half : 3 * (p / 8) < p / 2 := by
    have hfin1 : 3 * (p / 8) ≠ ∞ :=
      ENNReal.mul_ne_top (by norm_num) (ENNReal.div_ne_top hp_top (by norm_num))
    have hfin2 : p / 2 ≠ ∞ := ENNReal.div_ne_top hp_top (by norm_num)
    rw [← ENNReal.toReal_lt_toReal hfin1 hfin2]
    rw [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_div]
    norm_num
    nlinarith [hpRpos]
  have heventB : ∀ᶠ n in atTop,
      (uniformLaw (IncrementTreeWithEdges n) : Measure (IncrementTreeWithEdges n)) (B n) ≤ p / 2 :=
    eventually_uniformLaw_le (B := B) (c := 3 * (p / 8)) (c' := p / 2) hlt_half hbad_le
  have heventU : ∀ᶠ n in atTop,
      p ≤ (uniformLaw (IncrementTreeWithEdges n) : Measure (IncrementTreeWithEdges n))
        {T | T.scaledCode ∈ U} :=
    hevent.mono fun n hn => hp_le_p₀.trans hn
  let nR : ℝ → ℕ := fun R => ⌊(9 / 8 : ℝ) * R ^ 4⌋₊
  have hnR_top : Tendsto nR atTop atTop := by
    rw [tendsto_atTop]
    intro N
    have hpow : Tendsto (fun R : ℝ => (9 / 8 : ℝ) * R ^ 4) atTop atTop := by
      have h := (tendsto_pow_atTop (by norm_num : (4 : ℕ) ≠ 0) :
        Tendsto (fun R : ℝ => R ^ 4) atTop atTop).const_mul_atTop
        (by norm_num : (0 : ℝ) < 9 / 8)
      simpa [mul_comm] using h
    filter_upwards [hpow.eventually_ge_atTop ((N : ℝ) + 1)] with R hR
    have hfloor : N + 1 ≤ nR R := by
      dsimp [nR]
      exact Nat.le_floor (by simpa using hR)
    omega
  have hevR : ∀ᶠ R in atTop,
      (p ≤ (uniformLaw (IncrementTreeWithEdges (nR R)) :
          Measure (IncrementTreeWithEdges (nR R))) {T | T.scaledCode ∈ U}) ∧
      ((uniformLaw (IncrementTreeWithEdges (nR R)) :
          Measure (IncrementTreeWithEdges (nR R))) (B (nR R)) ≤ p / 2) ∧
      ((h₂ - h₁) / 16 * √((nR R : ℕ) : ℝ) + 1 ≤
        ((h₂ - h₁) / 8) * √(2 * ((nR R : ℕ) : ℝ)) ∧
        1 ≤ (7 / 8) * (h₂ - h₁) * √(2 * ((nR R : ℕ) : ℝ)) ∧
        (h₂ - h₁) / 16 * √((nR R : ℕ) : ℝ) ≤
          (⌊((h₂ - h₁) / 8) * √(2 * ((nR R : ℕ) : ℝ))⌋₊ : ℝ)) := by
    filter_upwards [hnR_top.eventually (heventU.and heventB),
      hnR_top.eventually (eventually_count_bounds h12)] with R hRB hRcount
    exact ⟨hRB.1, hRB.2, hRcount⟩
  filter_upwards [hevR, eventually_depth_bound (by linarith : 0 < d) hw,
    eventually_ge_atTop (2 : ℝ)] with R hRcounts hRdepth hR2
  rcases hRcounts with ⟨hUmeas, hBmeas, hcount⟩
  let n : ℕ := nR R
  have hnfloor : n = ⌊(9 / 8 : ℝ) * R ^ 4⌋₊ := rfl
  have hnpos : 0 < n := by
    have hRpos : 0 < R := by linarith
    have hR2sq : (4 : ℝ) ≤ R ^ 2 := by nlinarith
    have hR4 : (16 : ℝ) ≤ R ^ 4 := by nlinarith [sq_nonneg (R ^ 2 - 4)]
    have hXge : (1 : ℝ) ≤ (9 / 8 : ℝ) * R ^ 4 := by nlinarith
    have h1 : 1 ≤ ⌊(9 / 8 : ℝ) * R ^ 4⌋₊ := Nat.le_floor (by simpa using hXge)
    exact lt_of_lt_of_le Nat.zero_lt_one (by simpa [hnfloor] using h1)
  have hnposR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
  have hRpos : 0 < R := by linarith
  have hRnonneg : 0 ≤ R := hRpos.le
  have hXlt : (9 / 8 : ℝ) * R ^ 4 < (n : ℝ) + 1 := by
    rw [hnfloor]
    exact Nat.lt_floor_add_one _
  have hnlo : R ^ 4 ≤ (n : ℝ) := by
    have hR2sq : (4 : ℝ) ≤ R ^ 2 := by nlinarith
    have hR4ge8 : (8 : ℝ) ≤ R ^ 4 := by nlinarith [sq_nonneg (R ^ 2 - 4)]
    nlinarith
  have hnhi : (n : ℝ) ≤ 2 * R ^ 4 := by
    have hfloor : (n : ℝ) ≤ (9 / 8 : ℝ) * R ^ 4 := by
      rw [hnfloor]
      exact Nat.floor_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 8) (by positivity))
    nlinarith [sq_nonneg R]
  have hsqrt3 : 3 * √(2 * (n : ℝ)) ≤ 5 * R ^ 2 := by
    have hn9 : (n : ℝ) ≤ (9 / 8 : ℝ) * R ^ 4 := by
      rw [hnfloor]
      exact Nat.floor_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 8) (by positivity))
    have h2n : 2 * (n : ℝ) ≤ (9 / 4 : ℝ) * R ^ 4 := by nlinarith
    have hsqrt_le : √(2 * (n : ℝ)) ≤ (3 / 2 : ℝ) * R ^ 2 := by
      have hsq : (2 * (n : ℝ)) ≤ ((3 / 2 : ℝ) * R ^ 2) ^ 2 := by
        have : ((3 / 2 : ℝ) * R ^ 2) ^ 2 = (9 / 4 : ℝ) * R ^ 4 := by ring
        linarith
      have := Real.sqrt_le_sqrt hsq
      have hsqrhs : √(((3 / 2 : ℝ) * R ^ 2) ^ 2) = (3 / 2 : ℝ) * R ^ 2 :=
        Real.sqrt_sq (by positivity)
      simpa [hsqrhs] using this
    nlinarith
  let Uset : Set (IncrementTreeWithEdges n) := {T | T.scaledCode ∈ U}
  let Bset : Set (IncrementTreeWithEdges n) := B n
  have hBsubU : Bset ⊆ Uset := by
    intro T hT
    exact hT.1
  have hBmeasSet : MeasurableSet Bset := MeasurableSet.of_discrete
  have hdiff : (uniformLaw (IncrementTreeWithEdges n) : Measure (IncrementTreeWithEdges n))
      (Uset \ Bset) =
      (uniformLaw (IncrementTreeWithEdges n) : Measure (IncrementTreeWithEdges n)) Uset -
        (uniformLaw (IncrementTreeWithEdges n) : Measure (IncrementTreeWithEdges n)) Bset :=
    measure_sdiff hBsubU hBmeasSet.nullMeasurableSet (measure_ne_top _ _)
  have hμE : p / 2 ≤
      (uniformLaw (IncrementTreeWithEdges n) :
        Measure (IncrementTreeWithEdges n)) (Uset \ Bset) := by
    rw [hdiff]
    refine ENNReal.le_sub_of_add_le_right (measure_ne_top _ _) ?_
    have hsum : p / 2 + (uniformLaw (IncrementTreeWithEdges n) :
        Measure (IncrementTreeWithEdges n)) Bset ≤
        (uniformLaw (IncrementTreeWithEdges n) : Measure (IncrementTreeWithEdges n)) Uset := by
      have hsumP : p / 2 + (uniformLaw (IncrementTreeWithEdges n) :
          Measure (IncrementTreeWithEdges n)) Bset ≤ p := by
        calc
          p / 2 + (uniformLaw (IncrementTreeWithEdges n) :
              Measure (IncrementTreeWithEdges n)) Bset ≤ p / 2 + p / 2 := by
            gcongr
          _ = p := ENNReal.add_halves p
      exact hsumP.trans hUmeas
    exact hsum
  let M : ℕ := ⌊((h₂ - h₁) / 8) * √(2 * (n : ℝ))⌋₊
  let K : Set IncrementTree :=
    {J | IsGoodBlock q c₁ c₂ c₃ η δ κ d w R J ∧ (J.numNodes : ℝ) ≤ (1 - κ) * n}
  let Reps : IncrementTreeWithEdges n → Set (IncrementTree × ℕ × IncrementTree) := fun T =>
    {x | x.2.1 ≤ 2 * x.1.numNodes ∧ x.2.2 ∈ K ∧
      T.1 = IncrementTree.graft x.1 x.2.1 x.2.2}
  let F : IncrementTreeWithEdges n → ℝ≥0∞ := fun T => (Reps T).encard
  have hFpoint : ∀ T ∈ Uset \ Bset, (M : ℝ≥0∞) ≤ F T := by
    intro T hT
    have hTU : T ∈ Uset := hT.1
    have hnotBad : T ∉ Bset := hT.2
    have hpropT := hUprop T.scaledContour T.scaledLabels hTU
    rcases hpropT with ⟨he0, he2, he1, he3, hUblock⟩
    have hc1T : (c : ℝ) < 1 := by
      refine lt_of_le_of_ne c.2.2 ?_
      intro hceq
      have hcI : c = (1 : I) := Subtype.ext hceq
      rw [hcI] at he2
      linarith
    have hdepth_est : ∀ μ : ℕ, |distanceScale n * (μ : ℝ) - d| ≤ w / 2 →
        |(μ : ℝ) - d * R| ≤ w * R := by
      intro μ hμ
      exact hRdepth n μ hnfloor hμ
    have hMle := encard_reps_ge_of_mem (U := U) (τ := τ) (lam := 10 * q) (h₁ := h₁)
      (h₂ := h₂) (κ := κ) (d := d) (w := w) (q := q) (c₁ := c₁) (c₂ := c₂)
      (c₃ := c₃) (η := η) (δ := δ) (R := R) (n := n) (c := c)
      h₁pos h12 hκpos T hnpos (by linarith : 1 ≤ R) hnfloor hc1T he2 he3 hUblock
      (by exact hTU) (by exact hnotBad) hdepth_est hnlo hnhi hsqrt3 hcount
    simpa [M, K, Reps, F] using hMle
  have hInd_le : (Uset \ Bset).indicator (fun _ : IncrementTreeWithEdges n => (M : ℝ≥0∞)) ≤ F := by
    intro T
    by_cases hT : T ∈ Uset \ Bset
    · rw [Set.indicator_of_mem hT]
      exact hFpoint T hT
    · rw [Set.indicator_of_notMem hT]
      exact bot_le
  have hInt_lower : (M : ℝ≥0∞) * (p / 2) ≤ ∫⁻ T, F T ∂
      (uniformLaw (IncrementTreeWithEdges n) : Measure (IncrementTreeWithEdges n)) := by
    have h := lintegral_mono (μ := (uniformLaw (IncrementTreeWithEdges n) :
      Measure (IncrementTreeWithEdges n))) hInd_le
    rw [lintegral_indicator_const (MeasurableSet.of_discrete) (M : ℝ≥0∞)] at h
    exact le_trans (by simpa [mul_comm] using mul_le_mul_left hμE (M : ℝ≥0∞)) h
  have hKbound : ∀ J ∈ K, (J.numNodes : ℝ) ≤ (1 - κ) * n := fun J hJ => hJ.2
  have hInt_upper : ∫⁻ T, F T ∂
      (uniformLaw (IncrementTreeWithEdges n) : Measure (IncrementTreeWithEdges n)) ≤
      ENNReal.ofReal (C * (n : ℝ)) *
        ∑' J : IncrementTree, K.indicator IncrementTree.weight J := by
    have h := hCbound n K (by omega) hKbound
    simpa [F, Reps, K] using h
  have hMlo : (h₂ - h₁) / 16 * √(n : ℝ) ≤ (M : ℝ) := by
    simpa [M] using hcount.2.2
  have hp_half : p / 2 = ENNReal.ofReal (pR / 2) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal (a := p) hp_top]
    dsimp [pR]
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) by norm_num]
    rw [← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hcR_nonneg : 0 ≤ (h₂ - h₁) / 16 * √(n : ℝ) := by positivity
  have hpR_half_nonneg : 0 ≤ pR / 2 := by positivity
  have hlow_ofReal : ENNReal.ofReal (((h₂ - h₁) / 16 * √(n : ℝ)) * (pR / 2)) ≤
      ∫⁻ T, F T ∂(uniformLaw (IncrementTreeWithEdges n) :
        Measure (IncrementTreeWithEdges n)) := by
    have hMcast : ENNReal.ofReal ((h₂ - h₁) / 16 * √(n : ℝ)) ≤ (M : ℝ≥0∞) := by
      have h := ENNReal.ofReal_le_ofReal hMlo
      simpa [ENNReal.ofReal_natCast] using h
    have hmul := mul_le_mul_left hMcast (p / 2)
    have hcomb : ENNReal.ofReal (((h₂ - h₁) / 16 * √(n : ℝ)) * (pR / 2)) =
        ENNReal.ofReal ((h₂ - h₁) / 16 * √(n : ℝ)) * (p / 2) := by
      rw [ENNReal.ofReal_mul hcR_nonneg, ← hp_half]
    rw [hcomb]
    exact le_trans hmul hInt_lower
  have hweight : ENNReal.ofReal (((h₂ - h₁) / 16 * √(n : ℝ)) * (pR / 2) /
      (C * (n : ℝ))) ≤
      ∑' J : IncrementTree, K.indicator IncrementTree.weight J := by
    let A : ℝ≥0∞ := ENNReal.ofReal (C * (n : ℝ))
    have hApos : 0 < A := by
      dsimp [A]
      exact ENNReal.ofReal_pos.mpr (by positivity)
    have hAtop : A ≠ ∞ := ENNReal.ofReal_ne_top
    have hle1 : ENNReal.ofReal (((h₂ - h₁) / 16 * √(n : ℝ)) * (pR / 2)) ≤
        A * ∑' J : IncrementTree, K.indicator IncrementTree.weight J :=
      le_trans hlow_ofReal hInt_upper
    have hdivEq : ENNReal.ofReal (((h₂ - h₁) / 16 * √(n : ℝ)) * (pR / 2) /
        (C * (n : ℝ))) =
        ENNReal.ofReal (((h₂ - h₁) / 16 * √(n : ℝ)) * (pR / 2)) / A := by
      dsimp [A]
      rw [ENNReal.ofReal_div_of_pos (by positivity : 0 < C * (n : ℝ))]
    rw [hdivEq, ENNReal.div_le_iff hApos.ne' hAtop]
    calc
      ENNReal.ofReal (((h₂ - h₁) / 16 * √(n : ℝ)) * (pR / 2)) ≤
          A * ∑' J : IncrementTree, K.indicator IncrementTree.weight J := hle1
      _ = (∑' J : IncrementTree, K.indicator IncrementTree.weight J) * A := by ring
  have hfrac : g / R ^ 2 ≤ ((h₂ - h₁) / 16 * √(n : ℝ)) * (pR / 2) /
      (C * (n : ℝ)) := by
    have hsq_le : (n : ℝ) ≤ (2 * R ^ 2) ^ 2 := by
      have : (2 * R ^ 2) ^ 2 = 4 * R ^ 4 := by ring
      nlinarith [hnhi, sq_nonneg R]
    have hsqrt_le : √(n : ℝ) ≤ 2 * R ^ 2 := by
      have h := Real.sqrt_le_sqrt hsq_le
      have hR2nonneg : 0 ≤ 2 * R ^ 2 := by positivity
      simpa [Real.sqrt_sq hR2nonneg] using h
    have hsqrtn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hnposR
    have hR2pos : 0 < R ^ 2 := by positivity
    have hn_le : (n : ℝ) ≤ 2 * R ^ 2 * √(n : ℝ) := by
      have h := mul_le_mul_of_nonneg_right hsqrt_le hsqrtn_pos.le
      rwa [Real.mul_self_sqrt hnposR.le] at h
    dsimp [g]
    field_simp [hR2pos.ne', hCpos.ne', hnposR.ne', hsqrtn_pos.ne']
    nlinarith [hn_le, hdpos, hpRpos, hCpos]
  have hfinalK : ENNReal.ofReal (g / R ^ 2) ≤
      ∑' J : IncrementTree, K.indicator IncrementTree.weight J :=
    (ENNReal.ofReal_le_ofReal hfrac).trans hweight
  have hKsub : K ⊆ {J : IncrementTree | IsGoodBlock q c₁ c₂ c₃ η δ κ d w R J} :=
    fun J hJ => hJ.1
  have htsum_mono :
      (∑' J : IncrementTree, K.indicator IncrementTree.weight J) ≤
        ∑' J : IncrementTree,
          {J : IncrementTree | IsGoodBlock q c₁ c₂ c₃ η δ κ d w R J}.indicator
            IncrementTree.weight J := by
    refine ENNReal.tsum_le_tsum fun J => ?_
    by_cases hJ : J ∈ K
    · rw [Set.indicator_of_mem hJ, Set.indicator_of_mem (hKsub hJ)]
    · rw [Set.indicator_of_notMem hJ]
      exact bot_le
  exact hfinalK.trans htsum_mono

/-- **The weight of the good blocks** at the scale `R` is at least of the order of `1 / R ^ 2`. For
`q, w > 0` and `10 q < d` there are `κ, c₁, c₂ > 0` such that for every `η > 0` there are
`c₃, g > 0` such that for every `δ > 0` and every `R` large enough (depending on `δ`), the trees `J`
with `IsGoodBlock q c₁ c₂ c₃ η δ κ d w R J` have a total weight at least `g / R ^ 2`. In particular,
no constant depends on the error `δ` in the confluence. -/
theorem exists_le_tsum_isGoodBlock
    {q d w : ℝ} (hq : 0 < q) (hd : 10 * q < d) (hw : 0 < w) :
    ∃ κ c₁ c₂ : ℝ, 0 < κ ∧ 0 < c₁ ∧ 0 < c₂ ∧
      ∀ η : ℝ, 0 < η → ∃ c₃ g : ℝ, 0 < c₃ ∧ 0 < g ∧
        ∀ δ : ℝ, 0 < δ → ∀ᶠ R in atTop,
          ENNReal.ofReal (g / R ^ 2) ≤
            ∑' J : IncrementTree,
              {J | IsGoodBlock q c₁ c₂ c₃ η δ κ d w R J}.indicator
                IncrementTree.weight J :=
  exists_le_tsum_isGoodBlock_aux exists_forall_measure_lowBlockConfluenceFailures_le
    exists_forall_measure_lowBlockGapFailures_le hq hd hw

end BrownianMap

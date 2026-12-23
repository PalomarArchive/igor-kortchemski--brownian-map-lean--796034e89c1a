/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BrownianMap.Quadrangulations.PlantedCount
public import BrownianMap.Quadrangulations.PlantedCount
public import BrownianMap.Snake.CodeLimit
public import BrownianMap.Snake.ScaledCode
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Basic.ENNReal.BigOperators
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Two blocks in one tree

We prove a lower bound for the weight of trees obtained by grafting two planted trees of prescribed
kind on a base tree whose labels are not too large.
-/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal Classical unitInterval

namespace BrownianMap

open IncrementTree

namespace IncrementTree

/-- Trees with `n` edges whose contour heights and labels obey the bounds of the base-tree
lemma. -/
private def BaseBounded (K : ℝ) (n : ℕ) (T : IncrementTree) : Prop :=
  (∀ i, ((T.contourHeights 0).getD i 0 : ℝ) ≤ K * Real.sqrt n) ∧
    (∀ i, |((T.contourLabels 0).getD i 0 : ℝ)| ≤ K * (n : ℝ) ^ (1 / 4 : ℝ))

/-- The grid point `i / N` of the unit interval. -/
private noncomputable def gridPoint (N i : ℕ) (hN : 0 < N) (hi : i ≤ N) : I :=
  ⟨(i : ℝ) / (N : ℝ), by
    rw [Set.mem_Icc]
    constructor
    · positivity
    · rw [div_le_one (by positivity)]
      exact_mod_cast hi⟩

private lemma gridPoint_mul (N i : ℕ) (hN : 0 < N) (hi : i ≤ N) :
    (N : ℝ) * (gridPoint N i hN hi : ℝ) = i := by
  simp only [gridPoint, Subtype.coe_mk]
  exact mul_div_cancel₀ _ (by positivity)

private lemma sqrt_two_mul_le_two_sqrt {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt (2 * (n : ℝ)) ≤ 2 * Real.sqrt (n : ℝ) := by
  have hn0 : 0 ≤ (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hle : 2 * (n : ℝ) ≤ (2 * Real.sqrt (n : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hn0]
    nlinarith
  have hsq := Real.sqrt_le_sqrt hle
  rwa [Real.sqrt_sq (by positivity)] at hsq

private lemma contourHeights_getD_le_of_scaledContour_bound {n : ℕ} (hn : 1 ≤ n)
    (T : IncrementTreeWithEdges n) {M : ℝ} (hM : ∀ s : I, |T.scaledContour s| ≤ M) :
    ∀ i, ((T.1.contourHeights 0).getD i 0 : ℝ) ≤ 2 * M * Real.sqrt n := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  intro i
  by_cases hi : i ≤ 2 * n
  · let s : I := gridPoint (2 * n) i (by omega) hi
    have hs : ((2 * n : ℕ) : ℝ) * (s : ℝ) = i := by
      simpa using gridPoint_mul (2 * n) i (by omega) hi
    have hsc := hM s
    rw [IncrementTreeWithEdges.scaledContour_apply_of_eq T hi hs] at hsc
    have hsqrt : 0 < Real.sqrt (2 * (n : ℝ)) := Real.sqrt_pos.2 (by positivity)
    have hH0 : 0 ≤ ((T.1.contourHeights 0).getD i 0 : ℝ) := by positivity
    have hleft : (Real.sqrt (2 * (n : ℝ)))⁻¹ *
        ((T.1.contourHeights 0).getD i 0 : ℝ) ≤ M := by
      rw [abs_of_nonneg (mul_nonneg (inv_nonneg.2 hsqrt.le) hH0)] at hsc
      exact hsc
    have hHle : ((T.1.contourHeights 0).getD i 0 : ℝ) ≤
        M * Real.sqrt (2 * (n : ℝ)) := by
      calc
        ((T.1.contourHeights 0).getD i 0 : ℝ)
            = Real.sqrt (2 * (n : ℝ)) *
                ((Real.sqrt (2 * (n : ℝ)))⁻¹ *
                  ((T.1.contourHeights 0).getD i 0 : ℝ)) := by
              rw [← mul_assoc, mul_inv_cancel₀ hsqrt.ne', one_mul]
        _ ≤ Real.sqrt (2 * (n : ℝ)) * M := mul_le_mul_of_nonneg_left hleft hsqrt.le
        _ = M * Real.sqrt (2 * (n : ℝ)) := by ring
    calc
      ((T.1.contourHeights 0).getD i 0 : ℝ)
          ≤ M * Real.sqrt (2 * (n : ℝ)) := hHle
      _ ≤ M * (2 * Real.sqrt (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (sqrt_two_mul_le_two_sqrt hn) hM0
      _ = 2 * M * Real.sqrt (n : ℝ) := by ring
  · have hlen : (T.1.contourHeights 0).length ≤ i := by
      rw [IncrementTree.length_contourHeights, T.2]
      omega
    have hz : (T.1.contourHeights 0).getD i 0 = 0 := List.getD_eq_default _ _ hlen
    rw [hz, Nat.cast_zero]
    positivity

private lemma abs_contourLabels_getD_le_of_scaledLabels_bound {n : ℕ} (hn : 1 ≤ n)
    (T : IncrementTreeWithEdges n) {M : ℝ} (hM : ∀ s : I, |T.scaledLabels s| ≤ M) :
    ∀ i, |((T.1.contourLabels 0).getD i 0 : ℝ)| ≤ 2 * M * (n : ℝ) ^ (1 / 4 : ℝ) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast hn
  intro i
  by_cases hi : i ≤ 2 * n
  · let s : I := gridPoint (2 * n) i (by omega) hi
    have hs : ((2 * n : ℕ) : ℝ) * (s : ℝ) = i := by
      simpa using gridPoint_mul (2 * n) i (by omega) hi
    have hsc := hM s
    rw [IncrementTreeWithEdges.scaledLabels_apply_of_eq T hi hs] at hsc
    have hcpos : 0 < (9 / (8 * (n : ℝ))) ^ (1 / 4 : ℝ) :=
      Real.rpow_pos_of_pos (by positivity) _
    have hmul : (9 / (8 * (n : ℝ))) ^ (1 / 4 : ℝ) *
        |((T.1.contourLabels 0).getD i 0 : ℝ)| ≤ M := by
      rw [abs_mul, abs_of_pos hcpos] at hsc
      exact hsc
    have hbase : (1 : ℝ) / (n : ℝ) ≤ 9 / (8 * (n : ℝ)) := by
      rw [div_le_div_iff₀ hnpos (by positivity)]
      nlinarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
    have hcge : (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ (9 / (8 * (n : ℝ))) ^ (1 / 4 : ℝ) := by
      have h := Real.rpow_le_rpow (by positivity) hbase (by norm_num : (0 : ℝ) ≤ 1 / 4)
      have h1 : (1 / (n : ℝ)) ^ (1 / 4 : ℝ) = (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
        rw [one_div, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity)]
      rwa [h1] at h
    have hlow : (n : ℝ) ^ (-(1 / 4 : ℝ)) *
        |((T.1.contourLabels 0).getD i 0 : ℝ)| ≤ M :=
      (mul_le_mul_of_nonneg_right hcge (abs_nonneg _)).trans hmul
    have hcancel : (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 4 : ℝ)) = 1 := by
      rw [← Real.rpow_add hnpos]
      norm_num
    have hLle : |((T.1.contourLabels 0).getD i 0 : ℝ)| ≤
        (n : ℝ) ^ (1 / 4 : ℝ) * M := by
      calc
        |((T.1.contourLabels 0).getD i 0 : ℝ)|
            = ((n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 4 : ℝ))) *
                |((T.1.contourLabels 0).getD i 0 : ℝ)| := by
              rw [hcancel, one_mul]
        _ = (n : ℝ) ^ (1 / 4 : ℝ) *
              ((n : ℝ) ^ (-(1 / 4 : ℝ)) *
                |((T.1.contourLabels 0).getD i 0 : ℝ)|) := by ring
        _ ≤ (n : ℝ) ^ (1 / 4 : ℝ) * M :=
            mul_le_mul_of_nonneg_left hlow (Real.rpow_nonneg hnpos.le _)
    calc
      |((T.1.contourLabels 0).getD i 0 : ℝ)|
          ≤ (n : ℝ) ^ (1 / 4 : ℝ) * M := hLle
      _ ≤ 2 * M * (n : ℝ) ^ (1 / 4 : ℝ) := by
          have hpow0 : 0 ≤ (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg hnpos.le _
          nlinarith
  · have hlen : (T.1.contourLabels 0).length ≤ i := by
      rw [IncrementTree.length_contourLabels, T.2]
      omega
    have hz : (T.1.contourLabels 0).getD i 0 = 0 := List.getD_eq_default _ _ hlen
    rw [hz]
    simp only [Int.cast_zero, abs_zero]
    have hpow0 : 0 ≤ (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg hnpos.le _
    positivity

/-- The weight of trees with `n` edges that satisfy the contour and label bounds is at least
`1 / (16 n ^ (3 / 2))`. -/
private theorem exists_base_bound :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ n : ℕ, 1 ≤ n →
      ENNReal.ofReal (1 / (16 * (n : ℝ) ^ (3 / 2 : ℝ))) ≤
        ∑' T : IncrementTree,
          if T.numNodes = n ∧ BaseBounded K n T then T.weight else 0 := by
  obtain ⟨Kc, hKc_comp, hKc_meas⟩ :=
    (MeasureTheory.isTightMeasureSet_iff_exists_isCompact_measure_compl_le).1
      isTightMeasureSet_range_scaledCodeLaw (1 / 2 : ℝ≥0∞) (by norm_num)
  obtain ⟨r, hr⟩ := hKc_comp.isBounded.subset_closedBall (0 : C(I, ℝ) × C(I, ℝ))
  let M : ℝ := max r 1
  let K : ℝ := 2 * M
  have hM1 : 1 ≤ M := le_max_right r 1
  have hM0 : 0 ≤ M := zero_le_one.trans hM1
  have hK1 : 1 ≤ K := by
    dsimp [K]
    nlinarith
  have hbound (p : C(I, ℝ) × C(I, ℝ)) (hp : p ∈ Kc) :
      (∀ s : I, |p.1 s| ≤ M) ∧ (∀ s : I, |p.2 s| ≤ M) := by
    have hd : dist p 0 ≤ M :=
      (Metric.mem_closedBall.mp (hr hp)).trans (le_max_left r 1)
    have h1 : dist p.1 0 ≤ M := by
      calc
        dist p.1 0 ≤ dist p 0 := by rw [Prod.dist_eq]; exact le_max_left _ _
        _ ≤ M := hd
    have h2 : dist p.2 0 ≤ M := by
      calc
        dist p.2 0 ≤ dist p 0 := by rw [Prod.dist_eq]; exact le_max_right _ _
        _ ≤ M := hd
    constructor
    · intro s
      have h := ContinuousMap.dist_apply_le_dist (f := p.1) (g := 0) s
      rw [ContinuousMap.zero_apply, Real.dist_eq, sub_zero] at h
      exact h.trans h1
    · intro s
      have h := ContinuousMap.dist_apply_le_dist (f := p.2) (g := 0) s
      rw [ContinuousMap.zero_apply, Real.dist_eq, sub_zero] at h
      exact h.trans h2
  refine ⟨K, hK1, ?_⟩
  intro n hn
  let F : IncrementTree → ℝ≥0∞ := fun T => if BaseBounded K n T then 1 else 0
  have hgood {T : IncrementTreeWithEdges n} (hc : T.scaledCode ∈ Kc) :
      BaseBounded K n T.1 := by
    have hb := hbound T.scaledCode hc
    constructor
    · intro i
      simpa [K] using contourHeights_getD_le_of_scaledContour_bound hn T hb.1 i
    · intro i
      simpa [K] using abs_contourLabels_getD_le_of_scaledLabels_bound hn T hb.2 i
  have hpoint : ∀ T : IncrementTreeWithEdges n,
      (if T.scaledCode ∈ Kc then (1 : ℝ≥0∞) else 0) ≤ F T.1 := by
    intro T
    by_cases hc : T.scaledCode ∈ Kc
    · have hb := hgood hc
      rw [ite_eq_left hc]
      simp [F, hb]
    · rw [ite_eq_right hc]
      exact bot_le
  have hpre_meas : MeasurableSet
      ((fun T : IncrementTreeWithEdges n => T.scaledCode) ⁻¹' Kc) :=
    MeasurableSet.of_discrete
  have hμK : (scaledCodeLaw n : Measure (C(I, ℝ) × C(I, ℝ))) Kc =
      ∫⁻ T : IncrementTreeWithEdges n,
        (if T.scaledCode ∈ Kc then (1 : ℝ≥0∞) else 0)
        ∂(uniformLaw (IncrementTreeWithEdges n) :
          Measure (IncrementTreeWithEdges n)) := by
    rw [scaledCodeLaw, ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_apply Measurable.of_discrete hKc_comp.isClosed.measurableSet]
    exact (MeasureTheory.lintegral_indicator_one hpre_meas).symm
  have hμK_le : (scaledCodeLaw n : Measure (C(I, ℝ) × C(I, ℝ))) Kcᶜ ≤ 1 / 2 :=
    hKc_meas _ ⟨n, rfl⟩
  have hμK_ge : (1 / 2 : ℝ≥0∞) ≤
      (scaledCodeLaw n : Measure (C(I, ℝ) × C(I, ℝ))) Kc := by
    have hsum : (scaledCodeLaw n : Measure (C(I, ℝ) × C(I, ℝ))) Kc +
        (scaledCodeLaw n : Measure (C(I, ℝ) × C(I, ℝ))) Kcᶜ = 1 := by
      rw [MeasureTheory.measure_add_measure_compl
        hKc_comp.isClosed.measurableSet]
      simp
    have hcompl : (scaledCodeLaw n : Measure (C(I, ℝ) × C(I, ℝ))) Kc =
        (1 : ℝ≥0∞) - (scaledCodeLaw n : Measure (C(I, ℝ) × C(I, ℝ))) Kcᶜ :=
      ENNReal.eq_sub_of_add_eq (measure_ne_top _ _) hsum
    rw [hcompl]
    have hsub : (1 : ℝ≥0∞) - (1 / 2 : ℝ≥0∞) ≤
        1 - (scaledCodeLaw n : Measure (C(I, ℝ) × C(I, ℝ))) Kcᶜ :=
      tsub_le_tsub_left hμK_le 1
    have hhalf : (1 : ℝ≥0∞) - (1 / 2 : ℝ≥0∞) = 1 / 2 := by norm_num
    rwa [hhalf] at hsub
  have hInt_lower : (1 / 2 : ℝ≥0∞) ≤
      ∫⁻ T : IncrementTreeWithEdges n, F T.1
        ∂(uniformLaw (IncrementTreeWithEdges n) :
          Measure (IncrementTreeWithEdges n)) := by
    calc
      (1 / 2 : ℝ≥0∞) ≤ (scaledCodeLaw n : Measure (C(I, ℝ) × C(I, ℝ))) Kc :=
        hμK_ge
      _ = ∫⁻ T : IncrementTreeWithEdges n,
            (if T.scaledCode ∈ Kc then (1 : ℝ≥0∞) else 0)
            ∂(uniformLaw (IncrementTreeWithEdges n) :
              Measure (IncrementTreeWithEdges n)) := hμK
      _ ≤ ∫⁻ T : IncrementTreeWithEdges n, F T.1
            ∂(uniformLaw (IncrementTreeWithEdges n) :
              Measure (IncrementTreeWithEdges n)) :=
        lintegral_mono fun T => hpoint T
  let W : ℝ≥0∞ := ∑' T : IncrementTree, if T.numNodes = n then T.weight else 0
  let G : ℝ≥0∞ := ∑' T : IncrementTree,
    if T.numNodes = n ∧ BaseBounded K n T then T.weight else 0
  have hnum : (∑' T : IncrementTree, if T.numNodes = n then T.weight * F T else 0) = G := by
    refine tsum_congr fun T => ?_
    by_cases hT : T.numNodes = n <;> by_cases hB : BaseBounded K n T <;>
      simp [F, hT, hB]
  rw [IncrementTreeWithEdges.lintegral_uniformLaw_eq n F, hnum] at hInt_lower
  have hWpos : W ≠ 0 := by
    have hlow := le_tsum_numNodes_eq n hn
    have hpos : 0 < ENNReal.ofReal (1 / (8 * (n : ℝ) ^ (3 / 2 : ℝ))) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    exact (ne_of_gt (lt_of_lt_of_le hpos hlow))
  have hWtop : W ≠ ⊤ := by
    have hup := tsum_numNodes_eq_le n hn
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hup
  have hG : W * (1 / 2 : ℝ≥0∞) ≤ G := by
    have h := (ENNReal.le_div_iff_mul_le (Or.inl hWpos) (Or.inl hWtop)).1 hInt_lower
    simpa [mul_comm] using h
  have hhalf_real : ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hfac : ENNReal.ofReal (1 / (16 * (n : ℝ) ^ (3 / 2 : ℝ))) =
      ENNReal.ofReal (1 / (8 * (n : ℝ) ^ (3 / 2 : ℝ))) * (1 / 2 : ℝ≥0∞) := by
    rw [show (1 / (16 * (n : ℝ) ^ (3 / 2 : ℝ))) =
        (1 / (8 * (n : ℝ) ^ (3 / 2 : ℝ))) * (1 / 2 : ℝ) by
      field_simp
      ring]
    rw [ENNReal.ofReal_mul (by positivity), hhalf_real]
  calc
    ENNReal.ofReal (1 / (16 * (n : ℝ) ^ (3 / 2 : ℝ)))
        = ENNReal.ofReal (1 / (8 * (n : ℝ) ^ (3 / 2 : ℝ))) * (1 / 2 : ℝ≥0∞) := hfac
    _ ≤ W * (1 / 2 : ℝ≥0∞) := mul_le_mul_left (le_tsum_numNodes_eq n hn) _
    _ ≤ G := hG

private lemma getD_contourHeights_node_le {ε : SignType} {T S : IncrementTree} {A : ℝ}
    (hA : 0 ≤ A) (hT : ∀ i, ((T.contourHeights 0).getD i 0 : ℝ) ≤ A)
    (hS : ∀ i, ((S.contourHeights 0).getD i 0 : ℝ) ≤ A) :
    ∀ i, ((IncrementTree.contourHeights (BinaryTree.node ε T S) 0).getD i 0 : ℝ) ≤
      A + 1 := by
  intro i
  by_cases hi0 : i = 0
  · subst hi0
    rw [getD_contourHeights_zero]
    norm_num
    linarith
  · have hi1 : 1 ≤ i := by omega
    by_cases hle : i ≤ 2 * T.numNodes + 1
    · rw [getD_contourHeights_node_t ε T S hi1 hle]
      have h := hT (i - 1)
      push_cast
      linarith
    · have hge : 2 * T.numNodes + 2 ≤ i := by omega
      by_cases hlen : i ≤ 2 * (T.numNodes + S.numNodes + 1)
      · have hlen' : i ≤ 2 * ((BinaryTree.node ε T S).numNodes) := by
          simpa only [BinaryTree.numNodes] using hlen
        rw [getD_contourHeights_node_s ε T S hge hlen']
        have h := hS (i - (2 * T.numNodes + 2))
        linarith
      · have hlen' : (IncrementTree.contourHeights (BinaryTree.node ε T S) 0).length ≤ i := by
          rw [IncrementTree.length_contourHeights]
          simp only [BinaryTree.numNodes]
          omega
        rw [List.getD_eq_default _ _ hlen']
        norm_num
        linarith

private lemma getD_contourHeights_graft_le {T J : IncrementTree} {p : ℕ} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hp : p ≤ 2 * T.numNodes)
    (hT : ∀ i, ((T.contourHeights 0).getD i 0 : ℝ) ≤ A)
    (hJ : ∀ i, ((J.contourHeights 0).getD i 0 : ℝ) ≤ B) :
    ∀ i, (((graft T p J).contourHeights 0).getD i 0 : ℝ) ≤ A + B := by
  intro i
  by_cases hlen : i ≤ 2 * (T.numNodes + J.numNodes)
  · rw [IncrementTree.getD_contourHeights_graft T J hp hlen]
    by_cases h1 : i < p
    · rw [ite_eq_left h1]
      have h := hT i
      linarith
    · rw [ite_eq_right h1]
      by_cases h2 : i ≤ p + 2 * J.numNodes
      · rw [ite_eq_left h2]
        have h1' := hT p
        have h2' := hJ (i - p)
        push_cast
        linarith
      · rw [ite_eq_right h2]
        have h := hT (i - 2 * J.numNodes)
        linarith
  · have hlen' : ((graft T p J).contourHeights 0).length ≤ i := by
      rw [IncrementTree.length_contourHeights, IncrementTree.numNodes_graft]
      omega
    rw [List.getD_eq_default _ _ hlen']
    norm_num
    linarith

private lemma sqrt_le_sq_of_le_fourth_pow {n : ℕ} {R : ℝ}
    (hn : (n : ℝ) ≤ R ^ 4) : Real.sqrt n ≤ R ^ 2 := by
  have hn0 : 0 ≤ (n : ℝ) := by positivity
  have hsq : (Real.sqrt (n : ℝ)) ^ 2 ≤ (R ^ 2) ^ 2 := by
    rw [Real.sq_sqrt hn0]
    nlinarith
  exact le_of_sq_le_sq hsq (sq_nonneg R)

private lemma rpow_fourth_mul {ε R : ℝ} (hε : 0 ≤ ε) (hR : 0 ≤ R) :
    (ε * R ^ 4) ^ (1 / 4 : ℝ) = ε ^ (1 / 4 : ℝ) * R := by
  rw [Real.mul_rpow hε (by positivity)]
  congr 1
  rw [← Real.rpow_natCast R 4, ← Real.rpow_mul hR]
  norm_num

private lemma tsum_fiberwise_numNodes (f : IncrementTree → ℝ≥0∞) :
    ∑' n : ℕ, ∑' T : IncrementTree, (if T.numNodes = n then f T else 0) =
      ∑' T : IncrementTree, f T := by
  rw [← ENNReal.tsum_comm]
  refine tsum_congr fun T => ?_
  rw [tsum_eq_single T.numNodes]
  · simp
  · intro n hn
    rw [ite_eq_right]
    intro h
    exact hn h.symm

private theorem exists_strip_bound (K θ : ℝ) (hK : 1 ≤ K) (hθ : 0 < θ)
    (hbase : ∀ n : ℕ, 1 ≤ n →
      ENNReal.ofReal (1 / (16 * (n : ℝ) ^ (3 / 2 : ℝ))) ≤
        ∑' T : IncrementTree,
          if T.numNodes = n ∧ BaseBounded K n T then T.weight else 0) :
    ∃ ε c : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 0 < c ∧ K * ε ^ (1 / 4 : ℝ) ≤ θ ∧
      ∀ᶠ R : ℝ in atTop,
        ENNReal.ofReal (c / R ^ 2) ≤
          ∑' T : IncrementTree,
            (if ε * R ^ 4 / 2 ≤ (T.numNodes : ℝ) ∧
                (T.numNodes : ℝ) ≤ ε * R ^ 4 ∧ BaseBounded K T.numNodes T
              then T.weight else 0) := by
  have hKpos : 0 < K := by linarith
  let ε : ℝ := min 1 ((θ / (2 * K)) ^ 4)
  have hεpos : 0 < ε := lt_min zero_lt_one (by positivity)
  have hεle1 : ε ≤ 1 := min_le_left _ _
  have hεbase : ε ≤ (θ / (2 * K)) ^ 4 := min_le_right _ _
  have hpowbase : ((θ / (2 * K)) ^ 4) ^ (1 / 4 : ℝ) = θ / (2 * K) := by
    have hbase0 : 0 ≤ θ / (2 * K) := by positivity
    rw [← Real.rpow_natCast (θ / (2 * K)) 4, ← Real.rpow_mul hbase0]
    norm_num
  have hεpow : ε ^ (1 / 4 : ℝ) ≤ θ / (2 * K) := by
    calc
      ε ^ (1 / 4 : ℝ) ≤ ((θ / (2 * K)) ^ 4) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow hεpos.le hεbase (by norm_num)
      _ = θ / (2 * K) := hpowbase
  have hKε : K * ε ^ (1 / 4 : ℝ) ≤ θ := by
    calc
      K * ε ^ (1 / 4 : ℝ) ≤ K * (θ / (2 * K)) :=
        mul_le_mul_of_nonneg_left hεpow hKpos.le
      _ = θ / 2 := by field_simp [hKpos.ne']
      _ ≤ θ := by linarith
  let c : ℝ := 1 / (64 * Real.sqrt ε)
  have hcpos : 0 < c := by
    dsimp [c]
    have := Real.sqrt_pos.2 hεpos
    positivity
  refine ⟨ε, c, hεpos, hεle1, hcpos, hKε, ?_⟩
  have hR1 : ∀ᶠ R : ℝ in atTop, 1 ≤ R := eventually_ge_atTop 1
  have hpowT : Tendsto (fun R : ℝ => R ^ 4) atTop atTop :=
    tendsto_pow_atTop (n := 4) (by norm_num)
  have hpolyT : Tendsto (fun R : ℝ => ε * R ^ 4) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hεpos).2 hpowT
  have hR4big : ∀ᶠ R : ℝ in atTop, 4 ≤ ε * R ^ 4 :=
    hpolyT.eventually (eventually_ge_atTop 4)
  filter_upwards [hR1, hR4big] with R hR1 hR4
  let X : ℝ := ε * R ^ 4
  have hRpos : 0 < R := by linarith
  have hXpos : 0 < X := by
    dsimp [X]
    positivity
  have hX4 : 4 ≤ X := hR4
  let lo : ℕ := Nat.ceil (X / 2)
  let hi : ℕ := Nat.floor X
  let s : Finset ℕ := Finset.Icc lo hi
  have hlo_le_hi : lo ≤ hi := by
    rw [Nat.le_floor_iff hXpos.le]
    have hceil := Nat.ceil_lt_add_one (show 0 ≤ X / 2 by positivity)
    change (lo : ℝ) ≤ X
    nlinarith
  let G : ℕ → ℝ≥0∞ := fun n =>
    ∑' T : IncrementTree,
      if T.numNodes = n ∧ BaseBounded K n T then T.weight else 0
  let f : IncrementTree → ℝ≥0∞ := fun T =>
    if X / 2 ≤ (T.numNodes : ℝ) ∧ (T.numNodes : ℝ) ≤ X ∧
        BaseBounded K T.numNodes T then T.weight else 0
  let F : ℕ → ℝ≥0∞ := fun n =>
    ∑' T : IncrementTree, if T.numNodes = n then f T else 0
  have hmem_lower {n : ℕ} (hn : n ∈ s) : X / 2 ≤ (n : ℝ) := by
    have h1 : lo ≤ n := (Finset.mem_Icc.mp hn).1
    have h2 : X / 2 ≤ (lo : ℝ) := Nat.le_ceil (X / 2)
    exact h2.trans (by exact_mod_cast h1)
  have hmem_upper {n : ℕ} (hn : n ∈ s) : (n : ℝ) ≤ X := by
    have h1 : n ≤ hi := (Finset.mem_Icc.mp hn).2
    exact (by exact_mod_cast h1 : (n : ℝ) ≤ (hi : ℝ)).trans (Nat.floor_le hXpos.le)
  have hmem_ge_one {n : ℕ} (hn : n ∈ s) : 1 ≤ n := by
    have hlow := hmem_lower hn
    have : (1 : ℝ) ≤ (n : ℝ) := by nlinarith
    exact_mod_cast this
  have hGF (n : ℕ) (hn : n ∈ s) : G n ≤ F n := by
    refine ENNReal.tsum_le_tsum fun T => ?_
    by_cases hT : T.numNodes = n
    · have hleft : (if T.numNodes = n ∧ BaseBounded K n T then T.weight else 0) =
          if BaseBounded K n T then T.weight else 0 := by
        rw [hT]
        simp
      have hright : (if T.numNodes = n then f T else 0) = f T := ite_eq_left hT
      rw [hleft, hright]
      dsimp [f]
      rw [hT]
      by_cases hB : BaseBounded K n T
      · have hyps : X / 2 ≤ (n : ℝ) ∧ (n : ℝ) ≤ X ∧ BaseBounded K n T :=
          ⟨hmem_lower hn, hmem_upper hn, hB⟩
        rw [ite_eq_left hB, ite_eq_left hyps]
      · rw [ite_eq_right hB, ite_eq_right (fun h => hB h.2.2)]
    · rw [ite_eq_right (fun h => hT h.1), ite_eq_right hT]
  have hSumG_le :
      ∑ n ∈ s, G n ≤
        ∑' T : IncrementTree,
          (if X / 2 ≤ (T.numNodes : ℝ) ∧ (T.numNodes : ℝ) ≤ X ∧
              BaseBounded K T.numNodes T then T.weight else 0) := by
    calc
      ∑ n ∈ s, G n ≤ ∑ n ∈ s, F n := Finset.sum_le_sum hGF
      _ ≤ ∑' n : ℕ, F n := ENNReal.sum_le_tsum s
      _ = ∑' T : IncrementTree, f T := tsum_fiberwise_numNodes f
  let term : ℝ := 1 / (16 * X ^ (3 / 2 : ℝ))
  have hG_ge_term (n : ℕ) (hn : n ∈ s) : ENNReal.ofReal term ≤ G n := by
    have hn1 : 1 ≤ n := hmem_ge_one hn
    have hn0 : 0 ≤ (n : ℝ) := by positivity
    have hnle : (n : ℝ) ≤ X := hmem_upper hn
    have hpowle : (n : ℝ) ^ (3 / 2 : ℝ) ≤ X ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow hn0 hnle (by norm_num)
    have hdenle : 16 * (n : ℝ) ^ (3 / 2 : ℝ) ≤ 16 * X ^ (3 / 2 : ℝ) := by
      nlinarith
    have hconstle : term ≤ 1 / (16 * (n : ℝ) ^ (3 / 2 : ℝ)) := by
      dsimp [term]
      exact one_div_le_one_div_of_le (by positivity) hdenle
    exact (ENNReal.ofReal_le_ofReal hconstle).trans (hbase n hn1)
  have hcard : (s.card : ℝ) ≥ X / 4 := by
    have hs_card : s.card = hi - lo + 1 := by
      dsimp [s]
      rw [Nat.card_Icc]
      omega
    have hhi : X - 1 < (hi : ℝ) := by
      have h := Nat.lt_floor_add_one X
      linarith
    have hlo : (lo : ℝ) < X / 2 + 1 :=
      Nat.ceil_lt_add_one (show 0 ≤ X / 2 by positivity)
    have hcast : (s.card : ℝ) = (hi : ℝ) - (lo : ℝ) + 1 := by
      calc
        (s.card : ℝ) = ((hi - lo + 1 : ℕ) : ℝ) := by rw [hs_card]
        _ = (hi : ℝ) - (lo : ℝ) + 1 := by
          rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hlo_le_hi]
    rw [hcast]
    nlinarith
  have hXhalf_eq : X ^ (1 / 2 : ℝ) = Real.sqrt ε * R ^ 2 := by
    have hR4 : ((R ^ 4 : ℝ) ^ (1 / 2 : ℝ)) = R ^ 2 := by
      rw [← Real.rpow_natCast R 4, ← Real.rpow_natCast R 2,
        ← Real.rpow_mul hRpos.le]
      norm_num
    calc
      X ^ (1 / 2 : ℝ) = (ε * R ^ 4) ^ (1 / 2 : ℝ) := rfl
      _ = ε ^ (1 / 2 : ℝ) * (R ^ 4) ^ (1 / 2 : ℝ) :=
        Real.mul_rpow hεpos.le (by positivity)
      _ = Real.sqrt ε * R ^ 2 := by rw [← Real.sqrt_eq_rpow ε, hR4]
  have hX32 : X ^ (3 / 2 : ℝ) = X * X ^ (1 / 2 : ℝ) := by
    have h := Real.rpow_add hXpos (1 : ℝ) (1 / 2 : ℝ)
    have hsum : (1 : ℝ) + (1 / 2 : ℝ) = 3 / 2 := by norm_num
    rw [hsum, Real.rpow_one] at h
    exact h
  have hXhalfpos : 0 < X ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hXpos _
  have hstep : X / 4 * term ≤ (s.card : ℝ) * term :=
    mul_le_mul_of_nonneg_right hcard (by dsimp [term]; positivity)
  have hsimp : X / 4 * term = 1 / (64 * X ^ (1 / 2 : ℝ)) := by
    dsimp [term]
    rw [hX32]
    field_simp [hXpos.ne', hXhalfpos.ne']
    ring
  have hprod : c / R ^ 2 ≤ (s.card : ℝ) * term := by
    have hsqrtpos : 0 < Real.sqrt ε := Real.sqrt_pos.2 hεpos
    calc
      c / R ^ 2 = 1 / (64 * Real.sqrt ε * R ^ 2) := by
        dsimp [c]
        field_simp [hsqrtpos.ne', hRpos.ne']
      _ = 1 / (64 * X ^ (1 / 2 : ℝ)) := by rw [hXhalf_eq]; ring
      _ = X / 4 * term := hsimp.symm
      _ ≤ (s.card : ℝ) * term := hstep
  have hSumConst :
      (∑ n ∈ s, ENNReal.ofReal term) = ENNReal.ofReal ((s.card : ℝ) * term) := by
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg s.card)]
  calc
    ENNReal.ofReal (c / R ^ 2)
        ≤ ENNReal.ofReal ((s.card : ℝ) * term) := ENNReal.ofReal_le_ofReal hprod
    _ = ∑ n ∈ s, ENNReal.ofReal term := hSumConst.symm
    _ ≤ ∑ n ∈ s, G n := Finset.sum_le_sum hG_ge_term
    _ ≤ ∑' T : IncrementTree, f T := by
        simpa [f, X] using hSumG_le

end IncrementTree

/-- A decomposition tree together with a corner and a planted tree. -/
private abbrev Decomp := IncrementTree × (ℕ × IncrementTree)

/-- A marked composite: a base tree, two corners, and two planted trees. -/
private abbrev Marked := Decomp × (ℕ × IncrementTree)

/-- The tree obtained by grafting the two planted trees on the base tree at the two corners. -/
private def markedComposite (x : Marked) : IncrementTree :=
  .node 0 (graft (graft x.1.1 x.1.2.1 x.1.2.2)
    (x.2.1 + 2 * x.1.2.2.numNodes) x.2.2) .nil

/-- The condition that a tree lies in the good size strip with the contour bounds. -/
private def StripCond (K ε R : ℝ) (T : IncrementTree) : Prop :=
  ε * R ^ 4 / 2 ≤ (T.numNodes : ℝ) ∧ (T.numNodes : ℝ) ≤ ε * R ^ 4 ∧
    BaseBounded K T.numNodes T

/-- The condition that two corners occur in increasing order. -/
private def PosCond (T : IncrementTree) (p₁ p₂ : ℕ) : Prop :=
  p₁ ≤ p₂ ∧ p₂ ≤ 2 * T.numNodes

/-- The marked data whose base tree lies in the good strip and whose grafted trees lie in
`A` and `B`. -/
private def MarkedSet (K ε R : ℝ) (A B : Set IncrementTree) : Set Marked :=
  {x | StripCond K ε R x.1.1 ∧ x.1.2.2 ∈ A ∧ x.2.2 ∈ B ∧
    PosCond x.1.1 x.1.2.1 x.2.1}

/-- The decompositions of `S` by a planted tree with at least `k` edges. -/
private def GraftDecomp (S : IncrementTree) (k : ℕ) : Set Decomp :=
  {y | y.2.1 ≤ 2 * y.1.numNodes ∧ y.2.2.IsPlanted ∧
    k ≤ y.2.2.numNodes ∧ S = graft y.1 y.2.1 y.2.2}

private lemma weight_markedComposite (x : Marked) :
    (markedComposite x).weight =
      3⁻¹ * (x.1.1.weight * x.1.2.2.weight * x.2.2.weight) := by
  rw [markedComposite, IncrementTree.weight_node, IncrementTree.weight_graft,
    IncrementTree.weight_graft, IncrementTree.weight_nil]
  have hc : (6⁻¹ : ℝ≥0∞) * (2 * (2 * 2⁻¹)) = 3⁻¹ := by
    have h6 : (6 : ℝ≥0∞)⁻¹ = 2⁻¹ * 3⁻¹ := by
      rw [show (6 : ℝ≥0∞) = 2 * 3 by norm_num,
        ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp))]
    have h2 : (2 : ℝ≥0∞) * 2⁻¹ = 1 := ENNReal.mul_inv_cancel (by simp) (by simp)
    have hinner : (2 : ℝ≥0∞) * (2 * 2⁻¹) = 2 := by rw [h2, mul_one]
    rw [h6, hinner]
    have hcomm : (2⁻¹ * 3⁻¹ * 2 : ℝ≥0∞) = (2⁻¹ * 2) * 3⁻¹ := by ac_rfl
    rw [hcomm, mul_comm 2⁻¹ 2, h2, one_mul]
  calc
    (6⁻¹ : ℝ≥0∞) * ((2 * ((2 * (x.1.1.weight * x.1.2.2.weight)) * x.2.2.weight)) * 2⁻¹)
        = (6⁻¹ * (2 * (2 * 2⁻¹))) *
            ((x.1.1.weight * x.1.2.2.weight) * x.2.2.weight) := by ac_rfl
    _ = 3⁻¹ * ((x.1.1.weight * x.1.2.2.weight) * x.2.2.weight) := by rw [hc]
    _ = 3⁻¹ * (x.1.1.weight * x.1.2.2.weight * x.2.2.weight) := by ac_rfl

private lemma numNodes_markedComposite (x : Marked) :
    (markedComposite x).numNodes =
      x.1.1.numNodes + x.1.2.2.numNodes + x.2.2.numNodes + 1 := by
  simp only [markedComposite, BinaryTree.numNodes, IncrementTree.numNodes_graft]

private lemma isPlanted_markedComposite (x : Marked) : (markedComposite x).IsPlanted :=
  ⟨0, _, rfl⟩

private lemma markedComposite_heights_le (x : Marked) {A B C : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hp12 : x.1.2.1 ≤ x.2.1) (hp2 : x.2.1 ≤ 2 * x.1.1.numNodes)
    (hT₀ : ∀ i, ((x.1.1.contourHeights 0).getD i 0 : ℝ) ≤ A)
    (hJ₁ : ∀ i, ((x.1.2.2.contourHeights 0).getD i 0 : ℝ) ≤ B)
    (hJ₂ : ∀ i, ((x.2.2.contourHeights 0).getD i 0 : ℝ) ≤ C) :
    ∀ i, (((markedComposite x).contourHeights 0).getD i 0 : ℝ) ≤ A + B + C + 1 := by
  have hp1 : x.1.2.1 ≤ 2 * x.1.1.numNodes := hp12.trans hp2
  have hS' : ∀ i, (((graft x.1.1 x.1.2.1 x.1.2.2).contourHeights 0).getD i 0 : ℝ) ≤ A + B :=
    getD_contourHeights_graft_le hA hB hp1 hT₀ hJ₁
  have hq : x.2.1 + 2 * x.1.2.2.numNodes ≤
      2 * (graft x.1.1 x.1.2.1 x.1.2.2).numNodes := by
    rw [IncrementTree.numNodes_graft]
    omega
  have hS : ∀ i, (((graft (graft x.1.1 x.1.2.1 x.1.2.2)
      (x.2.1 + 2 * x.1.2.2.numNodes) x.2.2).contourHeights 0).getD i 0 : ℝ) ≤
        A + B + C := by
    have h := getD_contourHeights_graft_le (add_nonneg hA hB) hC hq hS' hJ₂
    simpa only [add_assoc] using h
  have hnil : ∀ i,
      (((IncrementTree.contourHeights (BinaryTree.nil : IncrementTree) 0).getD i 0 : ℕ) : ℝ) ≤
        A + B + C := by
    intro i
    have hz : (IncrementTree.contourHeights (BinaryTree.nil : IncrementTree) 0).getD i 0 = 0 := by
      cases i <;> simp [IncrementTree.contourHeights]
    rw [hz, Nat.cast_zero]
    linarith
  have hnode := getD_contourHeights_node_le (ε := (0 : SignType))
    (T := graft (graft x.1.1 x.1.2.1 x.1.2.2)
      (x.2.1 + 2 * x.1.2.2.numNodes) x.2.2)
    (S := .nil) (A := A + B + C) (by linarith) hS hnil
  intro i
  simpa [markedComposite] using hnode i

private lemma encard_fiber_le_mul {α β : Type*} {s : Set α} {t : α → Set β}
    {N₁ N₂ : ℕ} (h1 : s.encard ≤ N₁) (h2 : ∀ a ∈ s, (t a).encard ≤ N₂) :
    {p : α × β | p.1 ∈ s ∧ p.2 ∈ t p.1}.encard ≤ N₁ * N₂ := by
  classical
  let S : Set (α × β) := {p | p.1 ∈ s ∧ p.2 ∈ t p.1}
  have hsfin : s.Finite := Set.finite_of_encard_le_coe h1
  let fintypeS : Fintype s := hsfin.fintype
  have hscard : Fintype.card s ≤ N₁ := by
    have h := h1
    rw [Set.encard_eq_coe_toFinset_card] at h
    have h' : s.toFinset.card ≤ N₁ := by exact_mod_cast h
    simpa [Set.toFinset_card] using h'
  let fintypeFiber : ∀ a : s, Fintype (t a.1) := fun a =>
    (Set.finite_of_encard_le_coe (h2 a.1 a.2)).fintype
  have htcard : ∀ a : s, Fintype.card (t a.1) ≤ N₂ := fun a => by
    have h := h2 a.1 a.2
    rw [Set.encard_eq_coe_toFinset_card] at h
    have h' : (t a.1).toFinset.card ≤ N₂ := by exact_mod_cast h
    simpa [Set.toFinset_card] using h'
  let T : Set (Sigma fun a : s => t a.1) := Set.univ
  let e : S ≃ T :=
    { toFun := fun p => ⟨⟨⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩⟩, trivial⟩
      invFun := fun q => ⟨(q.1.1.1, q.1.2.1), ⟨q.1.1.2, q.1.2.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcardS : S.encard = T.encard := Set.encard_congr e
  have hTcard : T.encard = (Fintype.card (Sigma fun a : s => t a.1) : ℕ∞) := by
    dsimp [T]
    rw [Set.encard_univ, ENat.card_eq_coe_fintype_card]
  have hSigma_card : Fintype.card (Sigma fun a : s => t a.1) ≤ N₁ * N₂ := by
    rw [Fintype.card_sigma]
    calc
      ∑ a : s, Fintype.card (t a.1) ≤ ∑ _a : s, N₂ :=
        Finset.sum_le_sum fun a _ => htcard a
      _ = Fintype.card s * N₂ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        norm_num
      _ ≤ N₁ * N₂ := Nat.mul_le_mul_right N₂ hscard
  rw [hcardS, hTcard]
  exact_mod_cast hSigma_card

private lemma tsum_indicator_eq_tsum_encard {α β : Type*} (s : Set α) (f : α → β)
    (w : β → ℝ≥0∞) :
    ∑' a : α, s.indicator (fun a => w (f a)) a =
      ∑' b : β, ((({a : α | a ∈ s ∧ f a = b}).encard : ℕ∞) : ℝ≥0∞) * w b := by
  classical
  have hmove (a : α) :
      (if a ∈ s then ∑' b : β, (if f a = b then w b else 0) else 0) =
        ∑' b : β, (if a ∈ s then (if f a = b then w b else 0) else 0) := by
    by_cases ha : a ∈ s
    · rw [ite_eq_left ha]
      symm
      exact tsum_congr fun b => by rw [ite_eq_left ha]
    · rw [ite_eq_right ha]
      symm
      rw [ENNReal.tsum_eq_zero]
      intro b
      rw [ite_eq_right ha]
  calc
    (∑' a : α, s.indicator (fun a => w (f a)) a)
        = ∑' a : α, if a ∈ s then ∑' b : β, (if f a = b then w b else 0) else 0 := by
          refine tsum_congr fun a => ?_
          by_cases ha : a ∈ s
          · rw [Set.indicator_of_mem ha, ite_eq_left ha]
            symm
            rw [tsum_eq_single (f a)]
            · simp
            · intro b hb
              rw [ite_eq_right]
              intro h
              exact hb h.symm
          · rw [Set.indicator_of_notMem ha, ite_eq_right ha]
    _ = ∑' a : α, ∑' b : β,
          (if a ∈ s then (if f a = b then w b else 0) else 0) :=
        tsum_congr hmove
    _ = ∑' b : β, ∑' a : α,
          (if a ∈ s then (if f a = b then w b else 0) else 0) := ENNReal.tsum_comm
    _ = ∑' b : β,
          ((∑' a : α, if a ∈ s ∧ f a = b then (1 : ℝ≥0∞) else 0) * w b) := by
        refine tsum_congr fun b => ?_
        rw [← ENNReal.tsum_mul_right]
        refine tsum_congr fun a => ?_
        by_cases h : a ∈ s ∧ f a = b
        · rw [ite_eq_left h.1, ite_eq_left h.2, ite_eq_left h, one_mul]
        · by_cases ha : a ∈ s
          · have hfb : f a ≠ b := fun hb => h ⟨ha, hb⟩
            rw [ite_eq_left ha, ite_eq_right hfb, ite_eq_right h, zero_mul]
          · rw [ite_eq_right ha, ite_eq_right h, zero_mul]
    _ = ∑' b : β, ((({a : α | a ∈ s ∧ f a = b}).encard : ℕ∞) : ℝ≥0∞) * w b := by
        refine tsum_congr fun b => ?_
        congr 1
        rw [encard_toENNReal_eq_tsum]
        refine tsum_congr fun a => ?_
        by_cases h : a ∈ s ∧ f a = b
        · have hm : a ∈ {a : α | a ∈ s ∧ f a = b} := h
          rw [ite_eq_left h, ite_eq_left hm]
        · have hm : a ∉ {a : α | a ∈ s ∧ f a = b} := h
          rw [ite_eq_right h, ite_eq_right hm]

private lemma n_sq_le_position_tsum (n : ℕ) :
    (n : ℝ≥0∞) ^ 2 ≤
      ∑' p₁ : ℕ, ∑' p₂ : ℕ,
        (if p₁ ≤ p₂ ∧ p₂ ≤ 2 * n then (1 : ℝ≥0∞) else 0) := by
  have hinner : ∀ p₁ ∈ Finset.range n,
      (n : ℝ≥0∞) ≤ ∑' p₂ : ℕ,
        (if p₁ ≤ p₂ ∧ p₂ ≤ 2 * n then (1 : ℝ≥0∞) else 0) := by
    intro p₁ hp₁
    have hp₁lt : p₁ < n := Finset.mem_range.mp hp₁
    let t : Finset ℕ := (Finset.range n).image (fun k => n + k)
    have hsum_t : ∑ p₂ ∈ t, (if p₁ ≤ p₂ ∧ p₂ ≤ 2 * n then (1 : ℝ≥0∞) else 0) =
        (n : ℝ≥0∞) := by
      dsimp [t]
      rw [Finset.sum_image (fun a _ b _ h => Nat.add_left_cancel h)]
      have hconst : ∀ k ∈ Finset.range n,
          (if p₁ ≤ n + k ∧ n + k ≤ 2 * n then (1 : ℝ≥0∞) else 0) = 1 := by
        intro k hk
        have hklt : k < n := Finset.mem_range.mp hk
        have hc : p₁ ≤ n + k ∧ n + k ≤ 2 * n := by omega
        rw [ite_eq_left hc]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one]
    rw [← hsum_t]
    exact ENNReal.sum_le_tsum t
  calc
    (n : ℝ≥0∞) ^ 2 = ∑ _p₁ ∈ Finset.range n, (n : ℝ≥0∞) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, pow_two]
    _ ≤ ∑ p₁ ∈ Finset.range n, ∑' p₂ : ℕ,
          (if p₁ ≤ p₂ ∧ p₂ ≤ 2 * n then (1 : ℝ≥0∞) else 0) :=
        Finset.sum_le_sum fun p₁ hp₁ => hinner p₁ hp₁
    _ ≤ ∑' p₁ : ℕ, ∑' p₂ : ℕ,
          (if p₁ ≤ p₂ ∧ p₂ ≤ 2 * n then (1 : ℝ≥0∞) else 0) :=
        ENNReal.sum_le_tsum (Finset.range n)

private lemma strip_labels_le {K ε θ R : ℝ} {T : IncrementTree}
    (hK0 : 0 ≤ K) (hε0 : 0 < ε) (hR0 : 0 ≤ R)
    (hKεθ : K * ε ^ (1 / 4 : ℝ) ≤ θ) (hs : StripCond K ε R T) :
    ∀ i, |((T.contourLabels 0).getD i 0 : ℝ)| ≤ θ * R := by
  have hup : (T.numNodes : ℝ) ≤ ε * R ^ 4 := hs.2.1
  have hpow : (T.numNodes : ℝ) ^ (1 / 4 : ℝ) ≤ ε ^ (1 / 4 : ℝ) * R := by
    have h := Real.rpow_le_rpow (Nat.cast_nonneg T.numNodes) hup
      (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rwa [IncrementTree.rpow_fourth_mul hε0.le hR0] at h
  intro i
  calc
    |((T.contourLabels 0).getD i 0 : ℝ)|
        ≤ K * (T.numNodes : ℝ) ^ (1 / 4 : ℝ) := (hs.2.2).2 i
    _ ≤ K * (ε ^ (1 / 4 : ℝ) * R) := mul_le_mul_of_nonneg_left hpow hK0
    _ = (K * ε ^ (1 / 4 : ℝ)) * R := by ring
    _ ≤ θ * R := mul_le_mul_of_nonneg_right hKεθ hR0

private lemma strip_heights_le {K ε R : ℝ} {T : IncrementTree}
    (hK1 : 1 ≤ K) (hε1 : ε ≤ 1) (hR1 : 1 ≤ R)
    (hs : StripCond K ε R T) :
    ∀ i, ((T.contourHeights 0).getD i 0 : ℝ) ≤ K * R ^ 2 := by
  have hR0 : 0 ≤ R := by linarith
  have hεR4 : ε * R ^ 4 ≤ R ^ 4 := by
    have hR4 : 0 ≤ R ^ 4 := by positivity
    nlinarith [hε1, hR4]
  have hnle : (T.numNodes : ℝ) ≤ R ^ 4 := hs.2.1.trans hεR4
  have hsqrt := IncrementTree.sqrt_le_sq_of_le_fourth_pow hnle
  have hK0 : 0 ≤ K := by linarith
  intro i
  exact ((hs.2.2).1 i).trans (mul_le_mul_of_nonneg_left hsqrt hK0)

private lemma marked_sum_eq (K ε R : ℝ) (A B : Set IncrementTree) :
    ∑' x : Marked, (MarkedSet K ε R A B).indicator
        (fun x => (markedComposite x).weight) x =
      (3⁻¹ : ℝ≥0∞) *
        (∑' T₀ : IncrementTree,
          (if StripCond K ε R T₀ then T₀.weight else 0) *
          (∑' p₁ : ℕ, ∑' p₂ : ℕ,
            if PosCond T₀ p₁ p₂ then (1 : ℝ≥0∞) else 0)) *
        (∑' J₁ : IncrementTree, if J₁ ∈ A then J₁.weight else 0) *
        (∑' J₂ : IncrementTree, if J₂ ∈ B then J₂.weight else 0) := by
  let SF : IncrementTree → ℝ≥0∞ := fun T =>
    if StripCond K ε R T then T.weight else 0
  let PF : IncrementTree → ℕ → ℕ → ℝ≥0∞ := fun T p₁ p₂ =>
    if PosCond T p₁ p₂ then 1 else 0
  let AF : IncrementTree → ℝ≥0∞ := fun J => if J ∈ A then J.weight else 0
  let BF : IncrementTree → ℝ≥0∞ := fun J => if J ∈ B then J.weight else 0
  have hpoint (x : Marked) :
      (MarkedSet K ε R A B).indicator (fun x => (markedComposite x).weight) x =
        (3⁻¹ : ℝ≥0∞) *
          (SF x.1.1 * PF x.1.1 x.1.2.1 x.2.1 * AF x.1.2.2 * BF x.2.2) := by
    by_cases hx : x ∈ MarkedSet K ε R A B
    · rw [Set.indicator_of_mem hx, weight_markedComposite]
      rcases hx with ⟨hs, hA, hB, hp⟩
      simp only [SF, PF, AF, BF, hs, hA, hB, hp, ite_true]
      ac_rfl
    · have hzero : SF x.1.1 * PF x.1.1 x.1.2.1 x.2.1 * AF x.1.2.2 * BF x.2.2 = 0 := by
        by_cases hs : StripCond K ε R x.1.1
        · by_cases hA : x.1.2.2 ∈ A
          · by_cases hB : x.2.2 ∈ B
            · by_cases hp : PosCond x.1.1 x.1.2.1 x.2.1
              · exfalso
                exact hx ⟨hs, hA, hB, hp⟩
              · simp [PF, hp]
            · simp [BF, hB]
          · simp [AF, hA]
        · simp [SF, hs]
      rw [Set.indicator_of_notMem hx, hzero, mul_zero]
  have hfactor :
      ∑' x : Marked,
          (SF x.1.1 * PF x.1.1 x.1.2.1 x.2.1 * AF x.1.2.2 * BF x.2.2) =
        ∑' (T₀ : IncrementTree), ∑' (p₁ : ℕ), ∑' (J₁ : IncrementTree),
          ∑' (p₂ : ℕ), ∑' (J₂ : IncrementTree),
            SF T₀ * PF T₀ p₁ p₂ * AF J₁ * BF J₂ := by
    simp_rw [ENNReal.tsum_prod']
  have hstep1 :
      (∑' (T₀ : IncrementTree), ∑' (p₁ : ℕ), ∑' (J₁ : IncrementTree),
          ∑' (p₂ : ℕ), ∑' (J₂ : IncrementTree),
            SF T₀ * PF T₀ p₁ p₂ * AF J₁ * BF J₂) =
        ∑' (T₀ : IncrementTree), ∑' (p₁ : ℕ), ∑' (J₁ : IncrementTree),
          ∑' (p₂ : ℕ),
            (SF T₀ * PF T₀ p₁ p₂ * AF J₁) * (∑' (J₂ : IncrementTree), BF J₂) := by
    refine tsum_congr fun T₀ => tsum_congr fun p₁ => tsum_congr fun J₁ =>
      tsum_congr fun p₂ => ENNReal.tsum_mul_left
  have hstep2 :
      (∑' (T₀ : IncrementTree), ∑' (p₁ : ℕ), ∑' (J₁ : IncrementTree),
          ∑' (p₂ : ℕ),
            (SF T₀ * PF T₀ p₁ p₂ * AF J₁) * (∑' (J₂ : IncrementTree), BF J₂)) =
        ∑' (T₀ : IncrementTree), ∑' (p₁ : ℕ), ∑' (J₁ : IncrementTree),
          (SF T₀ * AF J₁ * (∑' (J₂ : IncrementTree), BF J₂)) *
            (∑' p₂ : ℕ, PF T₀ p₁ p₂) := by
    refine tsum_congr fun T₀ => tsum_congr fun p₁ => tsum_congr fun J₁ => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun p₂ => ?_
    ac_rfl
  have hstep3 :
      (∑' (T₀ : IncrementTree), ∑' (p₁ : ℕ), ∑' (J₁ : IncrementTree),
          (SF T₀ * AF J₁ * (∑' (J₂ : IncrementTree), BF J₂)) *
            (∑' p₂ : ℕ, PF T₀ p₁ p₂)) =
        ∑' (T₀ : IncrementTree), ∑' (p₁ : ℕ),
          (SF T₀ * (∑' p₂ : ℕ, PF T₀ p₁ p₂) *
            (∑' (J₂ : IncrementTree), BF J₂)) *
            (∑' J₁ : IncrementTree, AF J₁) := by
    refine tsum_congr fun T₀ => tsum_congr fun p₁ => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun J₁ => ?_
    ac_rfl
  have hstep4 :
      (∑' (T₀ : IncrementTree), ∑' (p₁ : ℕ),
          (SF T₀ * (∑' p₂ : ℕ, PF T₀ p₁ p₂) *
            (∑' (J₂ : IncrementTree), BF J₂)) *
            (∑' J₁ : IncrementTree, AF J₁)) =
        ∑' (T₀ : IncrementTree),
          SF T₀ * (∑' p₁ : ℕ, ∑' p₂ : ℕ, PF T₀ p₁ p₂) *
            (∑' J₁ : IncrementTree, AF J₁) *
            (∑' J₂ : IncrementTree, BF J₂) := by
    refine tsum_congr fun T₀ => ?_
    have hsum : (∑' p₁ : ℕ,
        SF T₀ * (∑' p₂ : ℕ, PF T₀ p₁ p₂) *
          (∑' J₂ : IncrementTree, BF J₂)) =
        SF T₀ * (∑' J₂ : IncrementTree, BF J₂) *
          (∑' p₁ : ℕ, ∑' p₂ : ℕ, PF T₀ p₁ p₂) := by
      rw [show (∑' p₁ : ℕ,
          SF T₀ * (∑' p₂ : ℕ, PF T₀ p₁ p₂) *
            (∑' J₂ : IncrementTree, BF J₂)) =
          ∑' p₁ : ℕ, (SF T₀ * (∑' J₂ : IncrementTree, BF J₂)) *
            (∑' p₂ : ℕ, PF T₀ p₁ p₂) from tsum_congr fun p₁ => by ac_rfl]
      rw [ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_mul_right, hsum]
    ac_rfl
  calc
    (∑' x : Marked, (MarkedSet K ε R A B).indicator
        (fun x => (markedComposite x).weight) x)
        = ∑' x : Marked, (3⁻¹ : ℝ≥0∞) *
            (SF x.1.1 * PF x.1.1 x.1.2.1 x.2.1 * AF x.1.2.2 * BF x.2.2) :=
          tsum_congr hpoint
    _ = (3⁻¹ : ℝ≥0∞) * ∑' x : Marked,
          (SF x.1.1 * PF x.1.1 x.1.2.1 x.2.1 * AF x.1.2.2 * BF x.2.2) :=
        ENNReal.tsum_mul_left
    _ = (3⁻¹ : ℝ≥0∞) *
          (∑' T₀ : IncrementTree,
            SF T₀ * (∑' p₁ : ℕ, ∑' p₂ : ℕ, PF T₀ p₁ p₂) *
              (∑' J₁ : IncrementTree, AF J₁) *
              (∑' J₂ : IncrementTree, BF J₂)) := by
        rw [hfactor, hstep1, hstep2, hstep3, hstep4]
    _ = (3⁻¹ : ℝ≥0∞) *
          (∑' T₀ : IncrementTree,
            SF T₀ * (∑' p₁ : ℕ, ∑' p₂ : ℕ, PF T₀ p₁ p₂)) *
          (∑' J₁ : IncrementTree, AF J₁) *
          (∑' J₂ : IncrementTree, BF J₂) := by
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_right]
        ac_rfl

private lemma marked_sum_lower {K ε R c₁ g : ℝ} {A B : Set IncrementTree}
    (hRpos : 0 < R) (hεpos : 0 < ε) (hc₁ : 0 < c₁) (hg : 0 < g)
    (hS0 : ENNReal.ofReal (c₁ / R ^ 2) ≤
      ∑' T : IncrementTree, if StripCond K ε R T then T.weight else 0)
    (hA : ENNReal.ofReal (g / R ^ 2) ≤
      ∑' J : IncrementTree, A.indicator IncrementTree.weight J)
    (hB : ENNReal.ofReal (g / R ^ 2) ≤
      ∑' J : IncrementTree, B.indicator IncrementTree.weight J) :
    ENNReal.ofReal ((c₁ * ε ^ 2 * g ^ 2 / 12) * R ^ 2) ≤
      ∑' x : Marked, (MarkedSet K ε R A B).indicator
        (fun x => (markedComposite x).weight) x := by
  let SF : IncrementTree → ℝ≥0∞ := fun T =>
    if StripCond K ε R T then T.weight else 0
  let PosSum : IncrementTree → ℝ≥0∞ := fun T =>
    ∑' p₁ : ℕ, ∑' p₂ : ℕ, if PosCond T p₁ p₂ then (1 : ℝ≥0∞) else 0
  let MassA : ℝ≥0∞ := ∑' J : IncrementTree, if J ∈ A then J.weight else 0
  let MassB : ℝ≥0∞ := ∑' J : IncrementTree, if J ∈ B then J.weight else 0
  let Y : ℝ≥0∞ := ENNReal.ofReal ((ε * R ^ 4 / 2) ^ 2)
  have hS0' : ENNReal.ofReal (c₁ / R ^ 2) ≤ ∑' T : IncrementTree, SF T := by
    simpa [SF] using hS0
  have hA' : ENNReal.ofReal (g / R ^ 2) ≤ MassA := by
    simpa [MassA, Set.indicator] using hA
  have hB' : ENNReal.ofReal (g / R ^ 2) ≤ MassB := by
    simpa [MassB, Set.indicator] using hB
  have hYle (T : IncrementTree) : SF T * Y ≤ SF T * (T.numNodes : ℝ≥0∞) ^ 2 := by
    by_cases hs : StripCond K ε R T
    · have hY : Y ≤ (T.numNodes : ℝ≥0∞) ^ 2 := by
        dsimp [Y]
        have hlow : ε * R ^ 4 / 2 ≤ (T.numNodes : ℝ) := hs.1
        have hn0 : 0 ≤ (T.numNodes : ℝ) := by positivity
        have hx0 : 0 ≤ ε * R ^ 4 / 2 := by positivity
        have hsq : (ε * R ^ 4 / 2) ^ 2 ≤ (T.numNodes : ℝ) ^ 2 := by nlinarith
        calc
          ENNReal.ofReal ((ε * R ^ 4 / 2) ^ 2)
              ≤ ENNReal.ofReal ((T.numNodes : ℝ) ^ 2) := ENNReal.ofReal_le_ofReal hsq
          _ = (T.numNodes : ℝ≥0∞) ^ 2 := by
              rw [← ENNReal.ofReal_natCast (T.numNodes),
                ← ENNReal.ofReal_pow (Nat.cast_nonneg _)]
      dsimp only [SF]
      rw [ite_eq_left hs]
      exact mul_le_mul_right hY _
    · dsimp only [SF]
      rw [ite_eq_right hs]
      simp
  have hPosEq (T : IncrementTree) : PosSum T =
      ∑' p₁ : ℕ, ∑' p₂ : ℕ,
        (if p₁ ≤ p₂ ∧ p₂ ≤ 2 * T.numNodes then (1 : ℝ≥0∞) else 0) := by
    dsimp [PosSum]
    refine tsum_congr fun p₁ => tsum_congr fun p₂ => ?_
    by_cases hp : PosCond T p₁ p₂
    · have hp' : p₁ ≤ p₂ ∧ p₂ ≤ 2 * T.numNodes := hp
      rw [ite_eq_left hp, ite_eq_left hp']
    · have hp' : ¬ (p₁ ≤ p₂ ∧ p₂ ≤ 2 * T.numNodes) := hp
      rw [ite_eq_right hp, ite_eq_right hp']
  have hinner : (∑' T : IncrementTree, SF T) * Y ≤ ∑' T : IncrementTree, SF T * PosSum T := by
    calc
      (∑' T : IncrementTree, SF T) * Y =
          ∑' T : IncrementTree, SF T * Y := ENNReal.tsum_mul_right.symm
      _ ≤ ∑' T : IncrementTree, SF T * (T.numNodes : ℝ≥0∞) ^ 2 :=
          ENNReal.tsum_le_tsum hYle
      _ ≤ ∑' T : IncrementTree, SF T * PosSum T := by
          refine ENNReal.tsum_le_tsum fun T => ?_
          rw [hPosEq T]
          exact mul_le_mul_right (n_sq_le_position_tsum T.numNodes) (SF T)
  have hLowInner : ENNReal.ofReal (c₁ / R ^ 2) * Y ≤ ∑' T : IncrementTree, SF T * PosSum T :=
    (mul_le_mul_left hS0' Y).trans hinner
  rw [marked_sum_eq]
  change ENNReal.ofReal ((c₁ * ε ^ 2 * g ^ 2 / 12) * R ^ 2) ≤
    ((3⁻¹ : ℝ≥0∞) * (∑' T : IncrementTree, SF T * PosSum T)) * MassA * MassB
  let A0 : ℝ≥0∞ := ENNReal.ofReal (c₁ / R ^ 2)
  let ga : ℝ≥0∞ := ENNReal.ofReal (g / R ^ 2)
  have hLowInner' : A0 * Y ≤ ∑' T : IncrementTree, SF T * PosSum T := hLowInner
  have hm1 : A0 * Y * ga ≤ A0 * Y * MassA :=
    mul_le_mul_right hA' (A0 * Y)
  have hm2 : (A0 * Y * ga) * ga ≤ (A0 * Y * MassA) * ga :=
    mul_le_mul_left hm1 ga
  have hm3 : (A0 * Y * MassA) * ga ≤ (A0 * Y * MassA) * MassB :=
    mul_le_mul_right hB' (A0 * Y * MassA)
  have hm4 : (A0 * Y * MassA) * MassB ≤
      ((∑' T : IncrementTree, SF T * PosSum T) * MassA) * MassB :=
    mul_le_mul_left (mul_le_mul_left hLowInner' MassA) MassB
  have hchain : (A0 * Y * ga) * ga ≤
      ((∑' T : IncrementTree, SF T * PosSum T) * MassA) * MassB :=
    hm2.trans (hm3.trans hm4)
  have h13 : (3⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 3 : ℝ) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 3)]
    norm_num
  have hEqLow : (3⁻¹ : ℝ≥0∞) * ((A0 * Y * ga) * ga) =
      ENNReal.ofReal ((c₁ * ε ^ 2 * g ^ 2 / 12) * R ^ 2) := by
    have hReal : (1 / 3 : ℝ) * (c₁ / R ^ 2) * (ε * R ^ 4 / 2) ^ 2 *
        (g / R ^ 2) * (g / R ^ 2) = (c₁ * ε ^ 2 * g ^ 2 / 12) * R ^ 2 := by
      have hRne : R ≠ 0 := hRpos.ne'
      field_simp [hRne]
      ring
    calc
      (3⁻¹ : ℝ≥0∞) * ((A0 * Y * ga) * ga)
          = ENNReal.ofReal (1 / 3 : ℝ) *
              (ENNReal.ofReal (c₁ / R ^ 2) *
                ENNReal.ofReal ((ε * R ^ 4 / 2) ^ 2) *
                ENNReal.ofReal (g / R ^ 2) * ENNReal.ofReal (g / R ^ 2)) := by
            rw [h13]
      _ = ENNReal.ofReal ((1 / 3 : ℝ) * (c₁ / R ^ 2) * (ε * R ^ 4 / 2) ^ 2 *
            (g / R ^ 2) * (g / R ^ 2)) := by
            rw [show ENNReal.ofReal ((1 / 3 : ℝ) * (c₁ / R ^ 2) *
                (ε * R ^ 4 / 2) ^ 2 * (g / R ^ 2) * (g / R ^ 2)) =
              ENNReal.ofReal (1 / 3 : ℝ) *
                (ENNReal.ofReal (c₁ / R ^ 2) *
                  ENNReal.ofReal ((ε * R ^ 4 / 2) ^ 2) *
                  ENNReal.ofReal (g / R ^ 2) * ENNReal.ofReal (g / R ^ 2)) by
              repeat rw [← ENNReal.ofReal_mul (by positivity)]
              congr 1
              ring]
      _ = ENNReal.ofReal ((c₁ * ε ^ 2 * g ^ 2 / 12) * R ^ 2) := by rw [hReal]
  calc
    ENNReal.ofReal ((c₁ * ε ^ 2 * g ^ 2 / 12) * R ^ 2)
        = (3⁻¹ : ℝ≥0∞) * ((A0 * Y * ga) * ga) := hEqLow.symm
    _ ≤ (3⁻¹ : ℝ≥0∞) *
          (((∑' T : IncrementTree, SF T * PosSum T) * MassA) * MassB) :=
        mul_le_mul_right hchain (3⁻¹)
    _ = ((3⁻¹ : ℝ≥0∞) * (∑' T : IncrementTree, SF T * PosSum T)) * MassA * MassB := by
        ac_rfl

private lemma getD_contourHeights_node_left_le {ε : SignType} {T S : IncrementTree} {A : ℝ}
    (hA : 0 ≤ A)
    (h : ∀ i, ((IncrementTree.contourHeights (BinaryTree.node ε T S) 0).getD i 0 : ℝ) ≤ A) :
    ∀ i, ((T.contourHeights 0).getD i 0 : ℝ) ≤ A := by
  intro i
  by_cases hi : i ≤ 2 * T.numNodes
  · have h1 : 1 ≤ i + 1 := by omega
    have h2 : i + 1 ≤ 2 * T.numNodes + 1 := by omega
    have ht := getD_contourHeights_node_t ε T S h1 h2
    have hn := h (i + 1)
    rw [ht] at hn
    push_cast at hn
    linarith
  · have hlen : (T.contourHeights 0).length ≤ i := by
      rw [IncrementTree.length_contourHeights]
      omega
    rw [List.getD_eq_default _ _ hlen, Nat.cast_zero]
    exact hA

private lemma getD_contourHeights_graft_base_le {T J : IncrementTree} {p : ℕ} {A : ℝ}
    (hA : 0 ≤ A) (hp : p ≤ 2 * T.numNodes)
    (h : ∀ i, ((IncrementTree.contourHeights (graft T p J) 0).getD i 0 : ℝ) ≤ A) :
    ∀ i, ((T.contourHeights 0).getD i 0 : ℝ) ≤ A := by
  intro i
  by_cases hi : i ≤ 2 * T.numNodes
  · by_cases hip : i ≤ p
    · have hlen : i ≤ 2 * (T.numNodes + J.numNodes) := by omega
      have hh := h i
      rw [IncrementTree.getD_contourHeights_graft T J hp hlen] at hh
      by_cases hlt : i < p
      · rw [ite_eq_left hlt] at hh
        exact hh
      · have hieq : i = p := by omega
        rw [hieq] at hh
        rw [ite_eq_right (by omega : ¬ p < p),
          ite_eq_left (by omega : p ≤ p + 2 * J.numNodes)] at hh
        have hp0 : p - p = 0 := by omega
        rw [hp0, getD_contourHeights_zero, add_zero] at hh
        rw [hieq]
        exact hh
    · have hlen : i + 2 * J.numNodes ≤ 2 * (T.numNodes + J.numNodes) := by omega
      have hh := h (i + 2 * J.numNodes)
      rw [IncrementTree.getD_contourHeights_graft T J hp hlen] at hh
      rw [ite_eq_right (by omega : ¬ i + 2 * J.numNodes < p),
        ite_eq_right (by omega : ¬ i + 2 * J.numNodes ≤ p + 2 * J.numNodes)] at hh
      have hsub : i + 2 * J.numNodes - 2 * J.numNodes = i := by omega
      rw [hsub] at hh
      exact hh
  · have hlen : (T.contourHeights 0).length ≤ i := by
      rw [IncrementTree.length_contourHeights]
      omega
    rw [List.getD_eq_default _ _ hlen, Nat.cast_zero]
    exact hA

private lemma marked_fiber_encard_le {K ε κ C C' R : ℝ} {A B : Set IncrementTree}
    {T : IncrementTree} (hκ : 0 < κ) (hC' : 0 < C') (hR : 1 ≤ R)
    (hκR : 2 ≤ κ * R ^ 4)
    (hAprops : ∀ J ∈ A, J.IsPlanted ∧ κ * R ^ 4 ≤ J.numNodes ∧
      (J.numNodes : ℝ) ≤ C * R ^ 4 ∧
      ∀ i, ((J.contourHeights 0).getD i 0 : ℝ) ≤ C * R ^ 2)
    (hBprops : ∀ J ∈ B, J.IsPlanted ∧ κ * R ^ 4 ≤ J.numNodes ∧
      (J.numNodes : ℝ) ≤ C * R ^ 4 ∧
      ∀ i, ((J.contourHeights 0).getD i 0 : ℝ) ≤ C * R ^ 2)
    (hTnum : (T.numNodes : ℝ) ≤ C' * R ^ 4)
    (hTheight : ∀ i, ((T.contourHeights 0).getD i 0 : ℝ) ≤ C' * R ^ 2) :
    {x : Marked | x ∈ MarkedSet K ε R A B ∧ markedComposite x = T}.encard ≤
      ((Nat.ceil (2 * C' / κ) + 1) * (Nat.ceil (C' * R ^ 2) + 1)) ^ 2 := by
  classical
  let k : ℕ := Nat.ceil (κ * R ^ 4)
  let h : ℕ := Nat.ceil (C' * R ^ 2)
  let Nmax : ℕ := Nat.ceil (C' * R ^ 4)
  let Bnat : ℕ := Nat.ceil (2 * C' / κ) + 1
  let Nnat : ℕ := Bnat * (h + 1)
  let P : Set Marked := {x | x ∈ MarkedSet K ε R A B ∧ markedComposite x = T}
  change P.encard ≤ ((Nat.ceil (2 * C' / κ) + 1) * (Nat.ceil (C' * R ^ 2) + 1)) ^ 2
  have hk : 1 ≤ k := by
    dsimp [k]
    rw [Nat.one_le_ceil_iff]
    positivity
  have hC'R2nonneg : 0 ≤ C' * R ^ 2 := by positivity
  have hC'R4nonneg : 0 ≤ C' * R ^ 4 := by positivity
  have hquot : 2 * Nmax / k ≤ Bnat := by
    have hkpos : 0 < k := by omega
    have hkposR : 0 < (k : ℝ) := by exact_mod_cast hkpos
    have hκRpos : 0 < κ * R ^ 4 := by linarith
    have hkge : κ * R ^ 4 ≤ (k : ℝ) := Nat.le_ceil _
    have hNmaxle : (Nmax : ℝ) ≤ C' * R ^ 4 + 1 := by
      have := Nat.ceil_lt_add_one hC'R4nonneg
      dsimp [Nmax]
      linarith
    have hreal : ((2 * Nmax / k : ℕ) : ℝ) ≤ 2 * C' / κ + 1 := by
      have hcast : ((2 * Nmax / k : ℕ) : ℝ) ≤ (2 * (Nmax : ℝ)) / (k : ℝ) := by
        simpa using (Nat.cast_div_le (α := ℝ) (m := 2 * Nmax) (n := k))
      have hstep : (2 * (Nmax : ℝ)) / (k : ℝ) ≤
          (2 * (C' * R ^ 4 + 1)) / (κ * R ^ 4) :=
        div_le_div₀ (by positivity) (by nlinarith) hκRpos hkge
      have hfrac : (2 * (C' * R ^ 4 + 1)) / (κ * R ^ 4) =
          2 * C' / κ + 2 / (κ * R ^ 4) := by
        field_simp [hκ.ne', (mul_ne_zero hκ.ne' (pow_ne_zero 4 (by linarith [hR] : R ≠ 0)))]
      have hsmall : 2 / (κ * R ^ 4) ≤ 1 := by
        rw [div_le_one (by linarith)]
        linarith
      calc
        ((2 * Nmax / k : ℕ) : ℝ) ≤ (2 * (Nmax : ℝ)) / (k : ℝ) := hcast
        _ ≤ (2 * (C' * R ^ 4 + 1)) / (κ * R ^ 4) := hstep
        _ = 2 * C' / κ + 2 / (κ * R ^ 4) := hfrac
        _ ≤ 2 * C' / κ + 1 := by linarith
    have hceil := Nat.le_ceil (2 * C' / κ)
    have : ((2 * Nmax / k : ℕ) : ℝ) ≤ (Bnat : ℝ) := by
      dsimp [Bnat]
      push_cast
      linarith
    exact_mod_cast this
  by_cases hne : P.Nonempty
  · obtain ⟨x0, hx0⟩ := hne
    let S : IncrementTree := graft (graft x0.1.1 x0.1.2.1 x0.1.2.2)
      (x0.2.1 + 2 * x0.1.2.2.numNodes) x0.2.2
    have hTshape : T = .node 0 S .nil := by
      have h := hx0.2.symm
      dsimp [markedComposite] at h
      exact h
    have hSnum_le : (S.numNodes : ℝ) ≤ C' * R ^ 4 := by
      have hp := hTnum
      have hnum : T.numNodes = S.numNodes + 1 := by
        rw [hTshape]
        simp [BinaryTree.numNodes]
      rw [hnum] at hp
      push_cast at hp
      linarith
    have hSnum_Nmax : S.numNodes ≤ Nmax := by
      have hceil := Nat.le_ceil (C' * R ^ 4)
      have : (S.numNodes : ℝ) ≤ (Nmax : ℝ) := hSnum_le.trans hceil
      exact_mod_cast this
    have hSheight_real : ∀ i, ((S.contourHeights 0).getD i 0 : ℝ) ≤ C' * R ^ 2 := by
      have hchild := getD_contourHeights_node_left_le (ε := (0 : SignType))
        (T := S) (S := .nil) (A := C' * R ^ 2) hC'R2nonneg ?_
      · exact hchild
      · intro i
        rw [← hTshape]
        exact hTheight i
    have hSheight : ∀ i, (S.contourHeights 0).getD i 0 ≤ h := by
      intro i
      have hle := hSheight_real i
      have hceil := Nat.le_ceil (C' * R ^ 2)
      exact_mod_cast hle.trans hceil
    have hD1 : (GraftDecomp S k).encard ≤ (Nnat : ℕ∞) := by
      refine (encard_graft_isPlanted_le S hk hSheight).trans ?_
      have hdiv : 2 * S.numNodes / k ≤ Bnat :=
        (Nat.div_le_div_right (by omega : 2 * S.numNodes ≤ 2 * Nmax)).trans hquot
      have hle : 2 * S.numNodes / k * (h + 1) ≤ Nnat := by
        dsimp [Nnat]
        exact Nat.mul_le_mul_right (h + 1) hdiv
      exact_mod_cast hle
    have hD2 : ∀ y ∈ GraftDecomp S k, (GraftDecomp y.1 k).encard ≤ (Nnat : ℕ∞) := by
      rintro y ⟨hyq, -, hkJ, hSgraft⟩
      have hynum : y.1.numNodes ≤ S.numNodes := by
        have hnum : S.numNodes = y.1.numNodes + y.2.2.numNodes := by
          rw [hSgraft, IncrementTree.numNodes_graft]
        omega
      have hyheight_real : ∀ i, ((y.1.contourHeights 0).getD i 0 : ℝ) ≤ C' * R ^ 2 := by
        have hbase := getD_contourHeights_graft_base_le (T := y.1) (J := y.2.2)
          (p := y.2.1) (A := C' * R ^ 2) hC'R2nonneg hyq ?_
        · exact hbase
        · intro i
          rw [← hSgraft]
          exact hSheight_real i
      have hyheight : ∀ i, (y.1.contourHeights 0).getD i 0 ≤ h := by
        intro i
        have hle := hyheight_real i
        have hceil := Nat.le_ceil (C' * R ^ 2)
        exact_mod_cast hle.trans hceil
      refine (encard_graft_isPlanted_le y.1 hk hyheight).trans ?_
      have hyNmax : y.1.numNodes ≤ Nmax := hynum.trans hSnum_Nmax
      have hdiv : 2 * y.1.numNodes / k ≤ Bnat :=
        (Nat.div_le_div_right (by omega : 2 * y.1.numNodes ≤ 2 * Nmax)).trans hquot
      have hle : 2 * y.1.numNodes / k * (h + 1) ≤ Nnat := by
        dsimp [Nnat]
        exact Nat.mul_le_mul_right (h + 1) hdiv
      exact_mod_cast hle
    let f : Marked → Decomp × Decomp := fun x =>
      ((graft x.1.1 x.1.2.1 x.1.2.2, x.2.1 + 2 * x.1.2.2.numNodes, x.2.2),
        (x.1.1, x.1.2.1, x.1.2.2))
    have hmaps : Set.MapsTo f P
        {p : Decomp × Decomp | p.1 ∈ GraftDecomp S k ∧
          p.2 ∈ GraftDecomp p.1.1 k} := by
      rintro x ⟨hxM, hxT⟩
      rcases hxM with ⟨hstrip, hAin, hBin, hpos⟩
      rcases hstrip with ⟨-, -, hbase⟩
      rcases hpos with ⟨hp12, hp2⟩
      have hxS : graft (graft x.1.1 x.1.2.1 x.1.2.2)
          (x.2.1 + 2 * x.1.2.2.numNodes) x.2.2 = S := by
        have heq : markedComposite x = .node 0 S .nil := hxT.trans hTshape
        dsimp [markedComposite] at heq
        injection heq with _ hleft _
      have hAprop := hAprops x.1.2.2 hAin
      have hBprop := hBprops x.2.2 hBin
      have hkA : k ≤ x.1.2.2.numNodes := by
        dsimp [k]
        exact Nat.ceil_le.mpr (by exact_mod_cast hAprop.2.1)
      have hkB : k ≤ x.2.2.numNodes := by
        dsimp [k]
        exact Nat.ceil_le.mpr (by exact_mod_cast hBprop.2.1)
      have hqbound : x.2.1 + 2 * x.1.2.2.numNodes ≤
          2 * (graft x.1.1 x.1.2.1 x.1.2.2).numNodes := by
        rw [IncrementTree.numNodes_graft]
        omega
      constructor
      · exact ⟨hqbound, hBprop.1, hkB, hxS.symm⟩
      · exact ⟨(hp12.trans hp2), hAprop.1, hkA, rfl⟩
    have hinj : Set.InjOn f P := by
      rintro ⟨⟨T0, p1, J1⟩, p2, J2⟩ hx ⟨⟨T0', p1', J1'⟩, p2', J2'⟩ hx' hfeq
      have hsecond := congrArg Prod.snd hfeq
      have hfirst := congrArg Prod.fst hfeq
      dsimp [f] at hsecond hfirst
      simp only [Prod.mk.injEq] at hsecond hfirst
      rcases hsecond with ⟨hT0, hp1, hJ1⟩
      rcases hfirst with ⟨-, hq, hJ2⟩
      subst hT0
      subst hp1
      subst hJ1
      have hp2 : p2 = p2' := by omega
      subst hp2
      subst hJ2
      rfl
    have hpair := Set.encard_le_encard_of_injOn hmaps hinj
    have hgen := encard_fiber_le_mul hD1 hD2
    have hbound : P.encard ≤ (Nnat : ℕ∞) * (Nnat : ℕ∞) := hpair.trans hgen
    refine hbound.trans_eq ?_
    rw [← Nat.cast_mul]
    congr 1
    dsimp [Nnat, Bnat, h]
    ring
  · have hPempty : P = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro x hx
      exact hne ⟨x, hx⟩
    rw [hPempty, Set.encard_empty]
    exact bot_le

open IncrementTree in
/-- **Two blocks in one tree.** Let `A` and `B` be sets of planted trees whose numbers of edges are
of the order of `R ^ 4`, heights at most of the order of `R ^ 2` and weight at least of the order of
`1 / R ^ 2`. Then the planted trees obtained by grafting a tree of `A`, then a tree of `B`, on a
tree with labels at most `θ R` have a weight at least of the order of `1 / R ^ 2`. -/
theorem exists_le_tsum_graft_graft {κ C θ g : ℝ} (hκ : 0 < κ) (hC : 0 < C)
    (hθ : 0 < θ) (hg : 0 < g) :
    ∃ C' g' : ℝ, 0 < C' ∧ 0 < g' ∧ ∀ᶠ R : ℝ in atTop, ∀ A B : Set IncrementTree,
      (∀ J ∈ A ∪ B, J.IsPlanted ∧ κ * R ^ 4 ≤ J.numNodes ∧
          (J.numNodes : ℝ) ≤ C * R ^ 4 ∧
          ∀ i, ((J.contourHeights 0).getD i 0 : ℝ) ≤ C * R ^ 2) →
      ENNReal.ofReal (g / R ^ 2) ≤ ∑' J, A.indicator weight J →
      ENNReal.ofReal (g / R ^ 2) ≤ ∑' J, B.indicator weight J →
      ENNReal.ofReal (g' / R ^ 2) ≤
        ∑' T, {T | (∃ (T₀ : IncrementTree) (p₁ p₂ : ℕ), ∃ J₁ ∈ A, ∃ J₂ ∈ B,
              p₁ ≤ p₂ ∧ p₂ ≤ 2 * T₀.numNodes ∧
              (∀ i, |((T₀.contourLabels 0).getD i 0 : ℝ)| ≤ θ * R) ∧
              T = .node 0 (graft (graft T₀ p₁ J₁) (p₂ + 2 * J₁.numNodes) J₂) .nil) ∧
            κ * R ^ 4 ≤ T.numNodes ∧ (T.numNodes : ℝ) ≤ C' * R ^ 4 ∧
            ∀ i, ((T.contourHeights 0).getD i 0 : ℝ) ≤ C' * R ^ 2}.indicator
          weight T := by
  obtain ⟨K, hK1, hKbase⟩ := IncrementTree.exists_base_bound
  obtain ⟨ε, c₁, hεpos, hεle1, hc₁pos, hKεθ, hstripEv⟩ :=
    IncrementTree.exists_strip_bound K θ hK1 hθ hKbase
  let C' : ℝ := K + 2 * C + 2
  have hC'pos : 0 < C' := by dsimp [C']; linarith
  let Bnat : ℕ := Nat.ceil (2 * C' / κ) + 1
  let c4 : ℝ := ((Bnat : ℝ) * (2 * C')) ^ 2 + 1
  have hc4pos : 0 < c4 := by dsimp [c4]; positivity
  let c3 : ℝ := c₁ * ε ^ 2 * g ^ 2 / 12
  have hc3pos : 0 < c3 := by dsimp [c3]; positivity
  let g' : ℝ := c3 / c4
  have hg'pos : 0 < g' := by dsimp [g']; positivity
  refine ⟨C', g', hC'pos, hg'pos, ?_⟩
  have hR1ev : ∀ᶠ R : ℝ in atTop, 1 ≤ R := eventually_ge_atTop 1
  have hpowT : Tendsto (fun R : ℝ => R ^ 4) atTop atTop :=
    tendsto_pow_atTop (n := 4) (by norm_num)
  have hpolyT : Tendsto (fun R : ℝ => κ * R ^ 4) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hκ).2 hpowT
  have hκRev : ∀ᶠ R : ℝ in atTop, 2 ≤ κ * R ^ 4 :=
    hpolyT.eventually (eventually_ge_atTop 2)
  filter_upwards [hstripEv, hR1ev, hκRev] with R hstripR hR1 hκR
  intro A B hP hA hB
  let P : IncrementTree → Prop := fun J => IncrementTree.IsPlanted J ∧ κ * R ^ 4 ≤ J.numNodes ∧
    (J.numNodes : ℝ) ≤ C * R ^ 4 ∧
    ∀ i, ((J.contourHeights 0).getD i 0 : ℝ) ≤ C * R ^ 2
  have hAprops : ∀ J ∈ A, P J := fun J hJ => hP J (Or.inl hJ)
  have hBprops : ∀ J ∈ B, P J := fun J hJ => hP J (Or.inr hJ)
  let E : Set IncrementTree := {T | (∃ (T₀ : IncrementTree) (p₁ p₂ : ℕ), ∃ J₁ ∈ A,
      ∃ J₂ ∈ B, p₁ ≤ p₂ ∧ p₂ ≤ 2 * T₀.numNodes ∧
      (∀ i, |((T₀.contourLabels 0).getD i 0 : ℝ)| ≤ θ * R) ∧
      T = .node 0 (IncrementTree.graft (IncrementTree.graft T₀ p₁ J₁)
                (p₂ + 2 * J₁.numNodes) J₂) .nil) ∧
    κ * R ^ 4 ≤ T.numNodes ∧ (T.numNodes : ℝ) ≤ C' * R ^ 4 ∧
    ∀ i, ((T.contourHeights 0).getD i 0 : ℝ) ≤ C' * R ^ 2}
  change ENNReal.ofReal (g' / R ^ 2) ≤ ∑' T, E.indicator IncrementTree.weight T
  have hR0 : 0 ≤ R := by linarith
  have hR2ge1 : 1 ≤ R ^ 2 := one_le_pow₀ hR1
  have hR4ge1 : 1 ≤ R ^ 4 := one_le_pow₀ hR1
  have hR4nonneg : 0 ≤ R ^ 4 := by positivity
  have hK0 : 0 ≤ K := by linarith
  have hmapE : ∀ x : Marked, x ∈ MarkedSet K ε R A B → markedComposite x ∈ E := by
    rintro x ⟨hstrip, hAin, hBin, hpos⟩
    rcases hstrip with ⟨hlo, hup, hbase⟩
    rcases hpos with ⟨hp12, hp2⟩
    have hAprop := hAprops x.1.2.2 hAin
    have hBprop := hBprops x.2.2 hBin
    have hlabel := strip_labels_le hK0 hεpos hR0 hKεθ ⟨hlo, hup, hbase⟩
    have hT0height := strip_heights_le hK1 hεle1 hR1 ⟨hlo, hup, hbase⟩
    have hcompEq : markedComposite x = .node 0
        (graft (graft x.1.1 x.1.2.1 x.1.2.2)
          (x.2.1 + 2 * x.1.2.2.numNodes) x.2.2) .nil := rfl
    have hlowNum : κ * R ^ 4 ≤ (markedComposite x).numNodes := by
      have hJ := hAprop.2.1
      have hnat : x.1.2.2.numNodes ≤ (markedComposite x).numNodes := by
        rw [numNodes_markedComposite]
        omega
      exact hJ.trans (by exact_mod_cast hnat)
    have hupNum : ((markedComposite x).numNodes : ℝ) ≤ C' * R ^ 4 := by
      rw [numNodes_markedComposite]
      push_cast
      have hT0up : (x.1.1.numNodes : ℝ) ≤ ε * R ^ 4 := hup
      have hJ1up := hAprop.2.2.1
      have hJ2up := hBprop.2.2.1
      have hεR4 : ε * R ^ 4 ≤ R ^ 4 := by nlinarith [hεle1, hR4nonneg]
      dsimp [C']
      nlinarith [hK1, hC]
    have hheight : ∀ i, (((markedComposite x).contourHeights 0).getD i 0 : ℝ) ≤ C' * R ^ 2 := by
      have hm := markedComposite_heights_le x (A := K * R ^ 2) (B := C * R ^ 2)
        (C := C * R ^ 2) (by positivity) (by positivity) (by positivity) hp12 hp2
        hT0height hAprop.2.2.2 hBprop.2.2.2
      intro i
      have hh := hm i
      dsimp [C']
      nlinarith [hR2ge1]
    refine ⟨⟨x.1.1, x.1.2.1, x.2.1, x.1.2.2, hAin, x.2.2, hBin,
      hp12, hp2, hlabel, hcompEq⟩, hlowNum, hupNum, hheight⟩
  have hMarkedLower : ENNReal.ofReal (c3 * R ^ 2) ≤
      ∑' x : Marked, (MarkedSet K ε R A B).indicator
        (fun x => (markedComposite x).weight) x := by
    have hS0 : ENNReal.ofReal (c₁ / R ^ 2) ≤
        ∑' T : IncrementTree, if StripCond K ε R T then T.weight else 0 := by
      have hle : (∑' T : IncrementTree,
          (if ε * R ^ 4 / 2 ≤ (T.numNodes : ℝ) ∧ (T.numNodes : ℝ) ≤ ε * R ^ 4 ∧
              BaseBounded K T.numNodes T then T.weight else 0)) ≤
          ∑' T : IncrementTree, if StripCond K ε R T then T.weight else 0 := by
        refine ENNReal.tsum_le_tsum fun T => ?_
        by_cases h : ε * R ^ 4 / 2 ≤ (T.numNodes : ℝ) ∧ (T.numNodes : ℝ) ≤ ε * R ^ 4 ∧
            BaseBounded K T.numNodes T
        · have hs : StripCond K ε R T := h
          rw [ite_eq_left h, ite_eq_left hs]
        · rw [ite_eq_right h]
          exact bot_le
      exact hstripR.trans hle
    exact marked_sum_lower (K := K) (ε := ε) (R := R) (c₁ := c₁) (g := g)
      (A := A) (B := B) (by linarith) hεpos hc₁pos hg hS0 hA hB
  let M : ℕ := Bnat * (Nat.ceil (C' * R ^ 2) + 1)
  have hc4ENNpos : ENNReal.ofReal (c4 * R ^ 4) ≠ 0 := by
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))
  have hc4ENNtop : ENNReal.ofReal (c4 * R ^ 4) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hMarkedUpper :
      (∑' x : Marked, (MarkedSet K ε R A B).indicator
        (fun x => (markedComposite x).weight) x) ≤
        ENNReal.ofReal (c4 * R ^ 4) * ∑' T : IncrementTree,
          E.indicator IncrementTree.weight T := by
    rw [tsum_indicator_eq_tsum_encard (MarkedSet K ε R A B) markedComposite
      (fun T : IncrementTree => T.weight)]
    have hpoint (T : IncrementTree) :
        ((({x : Marked | x ∈ MarkedSet K ε R A B ∧ markedComposite x = T}).encard : ℕ∞) :
            ℝ≥0∞) * T.weight ≤
          (if T ∈ E then ENNReal.ofReal (c4 * R ^ 4) * T.weight else 0) := by
      by_cases hTE : T ∈ E
      · rw [ite_eq_left hTE]
        have hcardNat : ({x : Marked | x ∈ MarkedSet K ε R A B ∧
            markedComposite x = T}).encard ≤ M ^ 2 := by
          have hcard := marked_fiber_encard_le (K := K) (ε := ε) (κ := κ)
            (C := C) (C' := C') (R := R) (A := A) (B := B) (T := T)
            hκ hC'pos hR1 hκR hAprops hBprops hTE.2.2.1 hTE.2.2.2
          simpa [M, Bnat] using hcard
        have hMcast : ((({x : Marked | x ∈ MarkedSet K ε R A B ∧
            markedComposite x = T}).encard : ℕ∞) : ℝ≥0∞) ≤ (M ^ 2 : ℝ≥0∞) := by
          simpa using (ENat.toENNReal_le.mpr hcardNat)
        have hMreal : (M : ℝ) ^ 2 ≤ c4 * R ^ 4 := by
          have hC'gt2 : 2 < C' := by dsimp [C']; linarith [hK1, hC]
          have hC'R2ge2 : 2 ≤ C' * R ^ 2 := by nlinarith
          have hceil_succ : (Nat.ceil (C' * R ^ 2) : ℝ) + 1 ≤ 2 * C' * R ^ 2 := by
            have hc := Nat.ceil_lt_add_one (show 0 ≤ C' * R ^ 2 by positivity)
            linarith
          have hMle : (M : ℝ) ≤ (Bnat : ℝ) * (2 * C' * R ^ 2) := by
            dsimp [M]
            push_cast
            exact mul_le_mul_of_nonneg_left hceil_succ (Nat.cast_nonneg _)
          have hMle' : (M : ℝ) ≤ ((Bnat : ℝ) * (2 * C')) * R ^ 2 := by
            calc
              (M : ℝ) ≤ (Bnat : ℝ) * (2 * C' * R ^ 2) := hMle
              _ = ((Bnat : ℝ) * (2 * C')) * R ^ 2 := by ring
          have hsq := mul_self_le_mul_self (by positivity : 0 ≤ (M : ℝ)) hMle'
          have hcoef : ((Bnat : ℝ) * (2 * C')) ^ 2 ≤ c4 := by
            dsimp [c4]
            nlinarith
          calc
            (M : ℝ) ^ 2 = (M : ℝ) * (M : ℝ) := by ring
            _ ≤ (((Bnat : ℝ) * (2 * C')) * R ^ 2) *
                (((Bnat : ℝ) * (2 * C')) * R ^ 2) := hsq
            _ = ((Bnat : ℝ) * (2 * C')) ^ 2 * R ^ 4 := by ring
            _ ≤ c4 * R ^ 4 := mul_le_mul_of_nonneg_right hcoef hR4nonneg
        have hMEnn : (M ^ 2 : ℝ≥0∞) ≤ ENNReal.ofReal (c4 * R ^ 4) := by
          calc
            (M ^ 2 : ℝ≥0∞) = (ENNReal.ofReal (M : ℝ)) ^ 2 := by
              rw [ENNReal.ofReal_natCast]
            _ = ENNReal.ofReal ((M : ℝ) ^ 2) :=
              (ENNReal.ofReal_pow (Nat.cast_nonneg M) 2).symm
            _ ≤ ENNReal.ofReal (c4 * R ^ 4) := ENNReal.ofReal_le_ofReal hMreal
        exact mul_le_mul_left (hMcast.trans hMEnn) T.weight
      · rw [ite_eq_right hTE]
        have hPempty : {x : Marked | x ∈ MarkedSet K ε R A B ∧
            markedComposite x = T} = ∅ := by
          rw [Set.eq_empty_iff_forall_notMem]
          intro x hx
          have hxE := hmapE x hx.1
          rw [hx.2] at hxE
          exact hTE hxE
        rw [hPempty, Set.encard_empty]
        simp
    calc
      (∑' T : IncrementTree,
          ((({x : Marked | x ∈ MarkedSet K ε R A B ∧ markedComposite x = T}).encard : ℕ∞) :
            ℝ≥0∞) * T.weight)
          ≤ ∑' T : IncrementTree,
              (if T ∈ E then ENNReal.ofReal (c4 * R ^ 4) * T.weight else 0) :=
            ENNReal.tsum_le_tsum hpoint
      _ = ENNReal.ofReal (c4 * R ^ 4) *
            ∑' T : IncrementTree, E.indicator IncrementTree.weight T := by
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun T => ?_
          by_cases hTE : T ∈ E
          · rw [ite_eq_left hTE, Set.indicator_of_mem hTE]
          · rw [ite_eq_right hTE, Set.indicator_of_notMem hTE, mul_zero]
  have hc3LowerUpper : ENNReal.ofReal (c3 * R ^ 2) ≤
      ENNReal.ofReal (c4 * R ^ 4) * ∑' T : IncrementTree,
        E.indicator IncrementTree.weight T := hMarkedLower.trans hMarkedUpper
  have hEqFactor : ENNReal.ofReal (c3 * R ^ 2) =
      ENNReal.ofReal (c4 * R ^ 4) * ENNReal.ofReal (g' / R ^ 2) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hRne : R ≠ 0 := by linarith
    dsimp [g']
    field_simp [hRne, hc4pos.ne']
  rw [hEqFactor] at hc3LowerUpper
  exact (ENNReal.mul_le_mul_iff_right hc4ENNpos hc4ENNtop).1 hc3LowerUpper

end BrownianMap

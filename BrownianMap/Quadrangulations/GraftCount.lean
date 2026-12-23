/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Quadrangulations.GraftContour
public import BrownianMap.Quadrangulations.UniformIncrementTree
public import BrownianMap.Probability.Uniform

/-!
# Law of a uniform tree without a grafted part

We decompose a uniform increment tree with `n` edges and two independent uniform corners `k` and `v`
as a tree `T₀` with a tree grafted at a corner `p`, whose root is visited at a corner `b` between
`k` and `v`. On the event `|k - b| ≤ r`, the law of `(T₀, p)` is controlled by `√(r / n)` times
a mixture of the laws of a uniform tree with a uniform corner.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace BrownianMap

open IncrementTree

section

private noncomputable local instance instFintypeIncrementTreeWithEdges (n : ℕ) :
    Fintype (IncrementTreeWithEdges n) :=
  Fintype.ofFinite (IncrementTreeWithEdges n)

namespace IncrementTree

private theorem contourHeights_add (T : IncrementTree) (h c : ℕ) :
    contourHeights T (h + c) = (contourHeights T h).map (· + c) := by
  induction T generalizing h with
  | nil => simp [contourHeights]
  | node ε t s iht ihs =>
    change (h + c) :: (contourHeights t (h + c + 1) ++ contourHeights s (h + c)) =
      (h :: (contourHeights t (h + 1) ++ contourHeights s h)).map (· + c)
    simp only [List.map_cons, List.map_append]
    have h1 : h + c + 1 = (h + 1) + c := by omega
    rw [h1, iht, ihs]

private theorem exists_join_of_zero_height (J : IncrementTree) {b : ℕ}
    (hb : b ≤ 2 * J.numNodes)
    (h0 : (J.contourHeights 0).getD b 0 = 0) :
    ∃ J₁ J₂ : IncrementTree, J = join J₁ J₂ ∧
      J₁.numNodes + J₂.numNodes = J.numNodes ∧ b = 2 * J₁.numNodes := by
  induction J generalizing b with
  | nil =>
    have hb0 : b = 0 := by simp at hb; omega
    subst hb0
    exact ⟨.nil, .nil, rfl, by simp, rfl⟩
  | node ε t s iht ihs =>
    by_cases hb0 : b = 0
    · subst hb0
      exact ⟨.nil, .node ε t s, rfl, by simp, rfl⟩
    · have hbpos : 1 ≤ b := by omega
      have hch : contourHeights (BinaryTree.node ε t s) 0 =
          0 :: ((contourHeights t 0).map (· + 1) ++ contourHeights s 0) := by
        change 0 :: (contourHeights t (0 + 1) ++ contourHeights s 0) = _
        rw [zero_add, contourHeights_add t 0 1]
      rw [hch] at h0
      have hhead : (0 :: ((contourHeights t 0).map (· + 1) ++ contourHeights s 0)).getD b 0 =
          ((contourHeights t 0).map (· + 1) ++ contourHeights s 0).getD (b - 1) 0 := by
        cases b with
        | zero => omega
        | succ b' => simp
      rw [hhead] at h0
      have hlen_t : ((contourHeights t 0).map (· + 1)).length = 2 * t.numNodes + 1 := by
        simp [length_contourHeights]
      by_cases hlt : b - 1 < ((contourHeights t 0).map (· + 1)).length
      · rw [List.getD_append _ _ _ _ hlt] at h0
        rw [List.getD_eq_getElem _ _ hlt] at h0
        rw [List.getElem_map] at h0
        omega
      · have hge_t : ((contourHeights t 0).map (· + 1)).length ≤ b - 1 := by omega
        rw [List.getD_append_right _ _ _ _ hge_t] at h0
        have hidx : b - 1 - ((contourHeights t 0).map (· + 1)).length =
            b - (2 * t.numNodes + 2) := by rw [hlen_t]; omega
        rw [hidx] at h0
        have hbs : b - (2 * t.numNodes + 2) ≤ 2 * s.numNodes := by
          simp only [BinaryTree.numNodes] at hb
          omega
        obtain ⟨s₁, s₂, hs, hsum, hb_eq⟩ := ihs hbs h0
        refine ⟨BinaryTree.node ε t s₁, s₂, ?_, ?_, ?_⟩
        · simp only [join]
          rw [← hs]
        · simp only [BinaryTree.numNodes]
          omega
        · simp only [BinaryTree.numNodes]
          omega

private lemma centralBinom_upper_sq (m : ℕ) :
    (2 * m + 1) * Nat.centralBinom m ^ 2 ≤ 16 ^ m := by
  induction m with
  | zero => simp [Nat.centralBinom]
  | succ m ih =>
    have hrec := Nat.succ_mul_centralBinom_succ m
    have hsq : (m + 1) ^ 2 * Nat.centralBinom (m + 1) ^ 2 =
        4 * (2 * m + 1) ^ 2 * Nat.centralBinom m ^ 2 := by
      calc
        (m + 1) ^ 2 * Nat.centralBinom (m + 1) ^ 2 =
            ((m + 1) * Nat.centralBinom (m + 1)) ^ 2 := by ring
        _ = (2 * (2 * m + 1) * Nat.centralBinom m) ^ 2 := by rw [hrec]
        _ = 4 * (2 * m + 1) ^ 2 * Nat.centralBinom m ^ 2 := by ring
    have hcoef : 4 * (2 * m + 1) ^ 2 * ((2 * m + 1) + 2) * Nat.centralBinom m ^ 2 ≤
        16 * (m + 1) ^ 2 * (2 * m + 1) * Nat.centralBinom m ^ 2 := by
      apply Nat.mul_le_mul_right
      have hid : 16 * (m + 1) ^ 2 * (2 * m + 1) =
          4 * (2 * m + 1) ^ 2 * ((2 * m + 1) + 2) + 4 * (2 * m + 1) := by ring
      rw [hid]
      exact Nat.le_add_right _ _
    have hmul : (m + 1) ^ 2 * ((2 * (m + 1) + 1) * Nat.centralBinom (m + 1) ^ 2) ≤
        16 * (m + 1) ^ 2 * ((2 * m + 1) * Nat.centralBinom m ^ 2) := by
      calc
        (m + 1) ^ 2 * ((2 * (m + 1) + 1) * Nat.centralBinom (m + 1) ^ 2) =
            (2 * (m + 1) + 1) * ((m + 1) ^ 2 * Nat.centralBinom (m + 1) ^ 2) := by ring
        _ = (2 * m + 3) * (4 * (2 * m + 1) ^ 2 * Nat.centralBinom m ^ 2) := by
          rw [hsq]
          ring
        _ = 4 * (2 * m + 1) ^ 2 * ((2 * m + 1) + 2) * Nat.centralBinom m ^ 2 := by ring
        _ ≤ 16 * (m + 1) ^ 2 * (2 * m + 1) * Nat.centralBinom m ^ 2 := hcoef
        _ = 16 * (m + 1) ^ 2 * ((2 * m + 1) * Nat.centralBinom m ^ 2) := by ring
    calc
      (2 * (m + 1) + 1) * Nat.centralBinom (m + 1) ^ 2 ≤ 16 ^ (m + 1) := by
        have hmul2 : (m + 1) ^ 2 * ((2 * (m + 1) + 1) * Nat.centralBinom (m + 1) ^ 2) ≤
            (m + 1) ^ 2 * 16 ^ (m + 1) := by
          calc
            (m + 1) ^ 2 * ((2 * (m + 1) + 1) * Nat.centralBinom (m + 1) ^ 2)
                ≤ 16 * (m + 1) ^ 2 * ((2 * m + 1) * Nat.centralBinom m ^ 2) := hmul
            _ ≤ 16 * (m + 1) ^ 2 * 16 ^ m := Nat.mul_le_mul_left _ ih
            _ = (m + 1) ^ 2 * 16 ^ (m + 1) := by ring
        exact Nat.le_of_mul_le_mul_left hmul2 (by positivity)

private lemma centralBinom_lower_sq (m : ℕ) (hm : 1 ≤ m) :
    16 ^ m ≤ 4 * m * Nat.centralBinom m ^ 2 := by
  induction m, hm using Nat.le_induction with
  | base => simp [Nat.centralBinom]
  | succ m hm ih =>
    have hrec := Nat.succ_mul_centralBinom_succ m
    have hsq : (m + 1) ^ 2 * Nat.centralBinom (m + 1) ^ 2 =
        4 * (2 * m + 1) ^ 2 * Nat.centralBinom m ^ 2 := by
      calc
        (m + 1) ^ 2 * Nat.centralBinom (m + 1) ^ 2 =
            ((m + 1) * Nat.centralBinom (m + 1)) ^ 2 := by ring
        _ = (2 * (2 * m + 1) * Nat.centralBinom m) ^ 2 := by rw [hrec]
        _ = 4 * (2 * m + 1) ^ 2 * Nat.centralBinom m ^ 2 := by ring
    have hcoef : 64 * m * (m + 1) * Nat.centralBinom m ^ 2 ≤
        16 * (2 * m + 1) ^ 2 * Nat.centralBinom m ^ 2 := by
      apply Nat.mul_le_mul_right
      have hid : 64 * m * (m + 1) + 16 = 16 * (2 * m + 1) ^ 2 := by ring
      rw [← hid]
      exact Nat.le_add_right _ _
    have hmul : (m + 1) * (16 * (4 * m * Nat.centralBinom m ^ 2)) ≤
        (m + 1) * (4 * (m + 1) * Nat.centralBinom (m + 1) ^ 2) := by
      calc
        (m + 1) * (16 * (4 * m * Nat.centralBinom m ^ 2)) =
            64 * m * (m + 1) * Nat.centralBinom m ^ 2 := by ring
        _ ≤ 16 * (2 * m + 1) ^ 2 * Nat.centralBinom m ^ 2 := hcoef
        _ = 4 * (4 * (2 * m + 1) ^ 2 * Nat.centralBinom m ^ 2) := by ring
        _ = 4 * ((m + 1) ^ 2 * Nat.centralBinom (m + 1) ^ 2) := by rw [hsq]
        _ = 4 * (m + 1) ^ 2 * Nat.centralBinom (m + 1) ^ 2 := by ring
        _ = (m + 1) * (4 * (m + 1) * Nat.centralBinom (m + 1) ^ 2) := by ring
    have hstep : 16 * (4 * m * Nat.centralBinom m ^ 2) ≤
        4 * (m + 1) * Nat.centralBinom (m + 1) ^ 2 :=
      Nat.le_of_mul_le_mul_left hmul (by positivity)
    calc
      16 ^ (m + 1) = 16 * 16 ^ m := by ring
      _ ≤ 16 * (4 * m * Nat.centralBinom m ^ 2) := Nat.mul_le_mul_left _ ih
      _ ≤ 4 * (m + 1) * Nat.centralBinom (m + 1) ^ 2 := hstep

private lemma sq_four_pow (m : ℕ) : ((4 : ℝ) ^ m) ^ 2 = (16 : ℝ) ^ m := by
  calc
    ((4 : ℝ) ^ m) ^ 2 = (4 : ℝ) ^ (m * 2) := (pow_mul _ _ _).symm
    _ = (4 : ℝ) ^ (2 * m) := by rw [mul_comm]
    _ = ((4 : ℝ) ^ 2) ^ m := pow_mul _ _ _
    _ = (16 : ℝ) ^ m := by norm_num

private lemma centralBinom_div_four_pow_le (m : ℕ) :
    (Nat.centralBinom m : ℝ) / (4 : ℝ) ^ m ≤ 1 / Real.sqrt (2 * (m : ℝ) + 1) := by
  have hpow : (0 : ℝ) < (4 : ℝ) ^ m := by positivity
  have hsqrt : (0 : ℝ) < Real.sqrt (2 * (m : ℝ) + 1) := by positivity
  have hcast : (((2 * m + 1) * Nat.centralBinom m ^ 2 : ℕ) : ℝ) ≤
      (16 : ℝ) ^ m := by
    exact_mod_cast centralBinom_upper_sq m
  push_cast at hcast
  have hR : ((Nat.centralBinom m : ℝ) * Real.sqrt (2 * (m : ℝ) + 1)) ^ 2 ≤
      ((4 : ℝ) ^ m) ^ 2 := by
    calc
      ((Nat.centralBinom m : ℝ) * Real.sqrt (2 * (m : ℝ) + 1)) ^ 2 =
          (Nat.centralBinom m : ℝ) ^ 2 * (2 * (m : ℝ) + 1) := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
      _ = (2 * (m : ℝ) + 1) * (Nat.centralBinom m : ℝ) ^ 2 := by ring
      _ ≤ (16 : ℝ) ^ m := hcast
      _ = ((4 : ℝ) ^ m) ^ 2 := (sq_four_pow m).symm
  have hle : (Nat.centralBinom m : ℝ) * Real.sqrt (2 * (m : ℝ) + 1) ≤ (4 : ℝ) ^ m := by
    have habs : |(Nat.centralBinom m : ℝ) * Real.sqrt (2 * (m : ℝ) + 1)| ≤
        |(4 : ℝ) ^ m| := (sq_le_sq).mp hR
    rwa [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] at habs
  rw [div_le_div_iff₀ hpow hsqrt]
  simpa [one_mul] using hle

private lemma centralBinom_div_four_pow_ge (m : ℕ) (hm : 1 ≤ m) :
    1 / (2 * Real.sqrt (m : ℝ)) ≤ (Nat.centralBinom m : ℝ) / (4 : ℝ) ^ m := by
  have hpow : (0 : ℝ) < (4 : ℝ) ^ m := by positivity
  have hsqrt : (0 : ℝ) < Real.sqrt (m : ℝ) := by positivity
  have hcast : (16 : ℝ) ^ m ≤
      ((4 * m * Nat.centralBinom m ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast centralBinom_lower_sq m hm
  push_cast at hcast
  have hR : ((4 : ℝ) ^ m) ^ 2 ≤
      (2 * (Nat.centralBinom m : ℝ) * Real.sqrt (m : ℝ)) ^ 2 := by
    calc
      ((4 : ℝ) ^ m) ^ 2 = (16 : ℝ) ^ m := sq_four_pow m
      _ ≤ 4 * (m : ℝ) * (Nat.centralBinom m : ℝ) ^ 2 := hcast
      _ = (Nat.centralBinom m : ℝ) ^ 2 * (4 * (m : ℝ)) := by ring
      _ = (Nat.centralBinom m : ℝ) ^ 2 * (4 * Real.sqrt (m : ℝ) ^ 2) := by
        rw [Real.sq_sqrt (by positivity)]
      _ = (2 * (Nat.centralBinom m : ℝ) * Real.sqrt (m : ℝ)) ^ 2 := by ring
  have hle : (4 : ℝ) ^ m ≤ 2 * (Nat.centralBinom m : ℝ) * Real.sqrt (m : ℝ) := by
    have habs : |(4 : ℝ) ^ m| ≤ |2 * (Nat.centralBinom m : ℝ) * Real.sqrt (m : ℝ)| :=
      (sq_le_sq).mp hR
    rwa [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] at habs
  rw [div_le_div_iff₀ (by positivity) hpow]
  calc
    (1 : ℝ) * (4 : ℝ) ^ m = (4 : ℝ) ^ m := by ring
    _ ≤ 2 * (Nat.centralBinom m : ℝ) * Real.sqrt (m : ℝ) := hle
    _ = (Nat.centralBinom m : ℝ) * (2 * Real.sqrt (m : ℝ)) := by ring

private lemma centralBinom_le (m : ℕ) :
    (Nat.centralBinom m : ℝ) ≤ (4 : ℝ) ^ m / Real.sqrt ((m : ℝ) + 1) := by
  have h := centralBinom_div_four_pow_le m
  have hpow : (0 : ℝ) < (4 : ℝ) ^ m := by positivity
  have hs1 : (0 : ℝ) < Real.sqrt ((m : ℝ) + 1) := by positivity
  have hs2 : (0 : ℝ) < Real.sqrt (2 * (m : ℝ) + 1) := by positivity
  have hle_sqrt : Real.sqrt ((m : ℝ) + 1) ≤ Real.sqrt (2 * (m : ℝ) + 1) := by
    apply Real.sqrt_le_sqrt
    linarith
  have hinv : 1 / Real.sqrt (2 * (m : ℝ) + 1) ≤ 1 / Real.sqrt ((m : ℝ) + 1) := by
    rw [one_div, one_div]
    exact inv_anti₀ hs1 hle_sqrt
  calc
    (Nat.centralBinom m : ℝ) = ((Nat.centralBinom m : ℝ) / (4 : ℝ) ^ m) * (4 : ℝ) ^ m := by
      field_simp
    _ ≤ (1 / Real.sqrt (2 * (m : ℝ) + 1)) * (4 : ℝ) ^ m := by
      gcongr
    _ ≤ (1 / Real.sqrt ((m : ℝ) + 1)) * (4 : ℝ) ^ m := by
      gcongr
    _ = (4 : ℝ) ^ m / Real.sqrt ((m : ℝ) + 1) := by ring

private lemma centralBinom_ge (m : ℕ) :
    (1 / 2 : ℝ) * ((4 : ℝ) ^ m / Real.sqrt ((m : ℝ) + 1)) ≤ (Nat.centralBinom m : ℝ) := by
  by_cases hm : m = 0
  · subst hm
    norm_num [Nat.centralBinom]
  · have hm1 : 1 ≤ m := by omega
    have h := centralBinom_div_four_pow_ge m hm1
    have hpow : (0 : ℝ) < (4 : ℝ) ^ m := by positivity
    have hs1 : (0 : ℝ) < Real.sqrt ((m : ℝ) + 1) := by positivity
    have hs2 : (0 : ℝ) < Real.sqrt (m : ℝ) := by positivity
    have hle_sqrt : Real.sqrt (m : ℝ) ≤ Real.sqrt ((m : ℝ) + 1) := by
      apply Real.sqrt_le_sqrt
      linarith
    have hinv : 1 / Real.sqrt ((m : ℝ) + 1) ≤ 1 / Real.sqrt (m : ℝ) := by
      rw [one_div, one_div]
      exact inv_anti₀ hs2 hle_sqrt
    calc
      (1 / 2 : ℝ) * ((4 : ℝ) ^ m / Real.sqrt ((m : ℝ) + 1))
          = (1 / 2 * (4 : ℝ) ^ m) * (1 / Real.sqrt ((m : ℝ) + 1)) := by ring
      _ ≤ (1 / 2 * (4 : ℝ) ^ m) * (1 / Real.sqrt (m : ℝ)) := by gcongr
      _ = (1 / (2 * Real.sqrt (m : ℝ))) * (4 : ℝ) ^ m := by ring
      _ ≤ ((Nat.centralBinom m : ℝ) / (4 : ℝ) ^ m) * (4 : ℝ) ^ m := by gcongr
      _ = (Nat.centralBinom m : ℝ) := by field_simp

end IncrementTree

private lemma card_le (m : ℕ) :
    (Nat.card (IncrementTreeWithEdges m) : ℝ) ≤
      (12 : ℝ) ^ m / (((m : ℝ) + 1) * Real.sqrt ((m : ℝ) + 1)) := by
  rw [show IncrementTreeWithEdges m = {T : IncrementTree // T.numNodes = m} from rfl,
    IncrementTree.card_numNodes_eq]
  have hcat : (catalan m : ℝ) = (Nat.centralBinom m : ℝ) / ((m : ℝ) + 1) := by
    have h := succ_mul_catalan_eq_centralBinom m
    have h' : ((m : ℝ) + 1) * (catalan m : ℝ) = (Nat.centralBinom m : ℝ) := by
      exact_mod_cast h
    have hne : ((m : ℝ) + 1) ≠ 0 := by positivity
    rw [eq_div_iff hne]
    linarith
  have hc := IncrementTree.centralBinom_le m
  have hpow : (3 : ℝ) ^ m * (4 : ℝ) ^ m = (12 : ℝ) ^ m := by
    rw [← mul_pow]; norm_num
  have h3 : (0 : ℝ) ≤ (3 : ℝ) ^ m := by positivity
  calc
    ((3 ^ m * catalan m : ℕ) : ℝ) = (3 : ℝ) ^ m * (catalan m : ℝ) := by push_cast; ring
    _ = (3 : ℝ) ^ m * ((Nat.centralBinom m : ℝ) / ((m : ℝ) + 1)) := by rw [hcat]
    _ ≤ (3 : ℝ) ^ m * (((4 : ℝ) ^ m / Real.sqrt ((m : ℝ) + 1)) / ((m : ℝ) + 1)) := by
      gcongr
    _ = (12 : ℝ) ^ m / (((m : ℝ) + 1) * Real.sqrt ((m : ℝ) + 1)) := by
      rw [← hpow]
      field_simp

private lemma card_ge (m : ℕ) :
    (1 / 2 : ℝ) * ((12 : ℝ) ^ m / (((m : ℝ) + 1) * Real.sqrt ((m : ℝ) + 1))) ≤
      (Nat.card (IncrementTreeWithEdges m) : ℝ) := by
  rw [show IncrementTreeWithEdges m = {T : IncrementTree // T.numNodes = m} from rfl,
    IncrementTree.card_numNodes_eq]
  have hcat : (catalan m : ℝ) = (Nat.centralBinom m : ℝ) / ((m : ℝ) + 1) := by
    have h := succ_mul_catalan_eq_centralBinom m
    have h' : ((m : ℝ) + 1) * (catalan m : ℝ) = (Nat.centralBinom m : ℝ) := by
      exact_mod_cast h
    have hne : ((m : ℝ) + 1) ≠ 0 := by positivity
    rw [eq_div_iff hne]
    linarith
  have hc := IncrementTree.centralBinom_ge m
  have hpow : (3 : ℝ) ^ m * (4 : ℝ) ^ m = (12 : ℝ) ^ m := by
    rw [← mul_pow]; norm_num
  have h3 : (0 : ℝ) ≤ (3 : ℝ) ^ m := by positivity
  calc
    (1 / 2 : ℝ) * ((12 : ℝ) ^ m / (((m : ℝ) + 1) * Real.sqrt ((m : ℝ) + 1)))
        = (3 : ℝ) ^ m * ((1 / 2 : ℝ) *
            (((4 : ℝ) ^ m / Real.sqrt ((m : ℝ) + 1)) / ((m : ℝ) + 1))) := by
          rw [← hpow]
          field_simp
    _ ≤ (3 : ℝ) ^ m * ((Nat.centralBinom m : ℝ) / ((m : ℝ) + 1)) := by
      have hdiv : ((1 / 2 : ℝ) * ((4 : ℝ) ^ m / Real.sqrt ((m : ℝ) + 1))) /
          ((m : ℝ) + 1) ≤ (Nat.centralBinom m : ℝ) / ((m : ℝ) + 1) := by
        exact div_le_div_of_nonneg_right hc (by positivity)
      have hmul : (1 / 2 : ℝ) *
          (((4 : ℝ) ^ m / Real.sqrt ((m : ℝ) + 1)) / ((m : ℝ) + 1)) =
          ((1 / 2 : ℝ) * ((4 : ℝ) ^ m / Real.sqrt ((m : ℝ) + 1))) /
            ((m : ℝ) + 1) := by ring
      rw [hmul]
      exact mul_le_mul_of_nonneg_left hdiv (by positivity)
    _ = ((3 ^ m * catalan m : ℕ) : ℝ) := by
      push_cast
      rw [hcat]

private abbrev between (b k v : ℕ) : Prop := (k ≤ b ∧ b ≤ v) ∨ (v ≤ b ∧ b ≤ k)

/-- The pairs `(k,v)` in `[0,2j]^2` with `2j₁ ∈ uIcc k v` and `|k - 2j₁| ≤ r`. -/
private def fixedSet (j r j₁ : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (2 * j + 1)) ×ˢ (Finset.range (2 * j + 1))).filter
    (fun (kv : ℕ × ℕ) => between (2 * j₁) kv.1 kv.2 ∧
      |(kv.1 : ℤ) - ((2 * j₁ : ℕ) : ℤ)| ≤ (r : ℤ))

private lemma fixedSet_le (j r j₁ : ℕ) (hj : j₁ ≤ j) :
    (fixedSet j r j₁).card ≤
      min (2 * j₁ + 1) (r + 1) * (2 * (j - j₁) + 1) +
      (2 * j₁ + 1) * min (2 * (j - j₁) + 1) (r + 1) := by
  let b₀ := 2 * j₁
  let SA : Finset (ℕ × ℕ) :=
    (Finset.Icc (b₀ - r) b₀) ×ˢ (Finset.Icc b₀ (2 * j))
  let SB : Finset (ℕ × ℕ) :=
    (Finset.Icc b₀ (min (2 * j) (b₀ + r))) ×ˢ (Finset.Icc 0 b₀)
  have hsub : (fixedSet j r j₁).card ≤ (SA ∪ SB).card := by
    apply Finset.card_le_card
    intro kv hkv
    rw [fixedSet, Finset.mem_filter] at hkv
    obtain ⟨hkv, hmem, habs⟩ := hkv
    rw [Finset.mem_product] at hkv
    obtain ⟨hk_range, hv_range⟩ := hkv
    rw [Finset.mem_range] at hk_range hv_range
    have hk_le : kv.1 ≤ 2 * j := by omega
    have hv_le : kv.2 ≤ 2 * j := by omega
    have habs' : -((r : ℤ)) ≤ ((kv.1 : ℕ) : ℤ) - ((b₀ : ℕ) : ℤ) ∧
        ((kv.1 : ℕ) : ℤ) - ((b₀ : ℕ) : ℤ) ≤ (r : ℤ) := by
      rw [abs_le] at habs; exact habs
    rw [between] at hmem
    rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [Finset.mem_union]
      left
      rw [Finset.mem_product]
      constructor
      · rw [Finset.mem_Icc]
        constructor
        · have : (b₀ : ℤ) - (kv.1 : ℤ) ≤ r := by omega
          omega
        · exact h1
      · rw [Finset.mem_Icc]
        exact ⟨h2, hv_le⟩
    · rw [Finset.mem_union]
      right
      rw [Finset.mem_product]
      constructor
      · rw [Finset.mem_Icc]
        constructor
        · exact h2
        · rw [le_min_iff]
          constructor
          · exact hk_le
          · have : (kv.1 : ℤ) - (b₀ : ℤ) ≤ r := by omega
            omega
      · rw [Finset.mem_Icc]
        exact ⟨Nat.zero_le _, h1⟩
  calc (fixedSet j r j₁).card ≤ (SA ∪ SB).card := hsub
    _ ≤ SA.card + SB.card := Finset.card_union_le _ _
    _ = (min (2 * j₁ + 1) (r + 1) * (2 * (j - j₁) + 1) +
        (2 * j₁ + 1) * min (2 * (j - j₁) + 1) (r + 1)) := by
      congr 1
      · -- card SA
        dsimp only [SA]
        rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc]
        have hmin : min (2 * j₁ + 1) (r + 1) = b₀ - (b₀ - r) + 1 := by
          dsimp [b₀]
          by_cases hr : r ≤ 2 * j₁
          · rw [Nat.min_eq_right (by omega)]
            omega
          · rw [Nat.min_eq_left (by omega)]
            omega
        have h2 : 2 * j + 1 - b₀ = 2 * (j - j₁) + 1 := by
          dsimp [b₀]; omega
        rw [hmin, h2]
        congr 1
        omega
      · -- card SB
        dsimp only [SB]
        rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc]
        have hmin : min (2 * j) (b₀ + r) - b₀ + 1 =
            min (2 * (j - j₁) + 1) (r + 1) := by
          dsimp [b₀]
          by_cases hr : r ≤ 2 * (j - j₁)
          · have hr' : 2 * j₁ + r ≤ 2 * j := by omega
            rw [min_eq_right hr', min_eq_right (by omega)]
            omega
          · have hr' : 2 * j ≤ 2 * j₁ + r := by omega
            rw [min_eq_left hr', min_eq_left (by omega)]
            omega
        have hab : b₀ + 1 - 0 = 2 * j₁ + 1 := by simp [b₀]
        have hac : min (2 * j) (b₀ + r) + 1 - b₀ = min (2 * j) (b₀ + r) - b₀ + 1 := by
          omega
        rw [hac, hab, hmin, mul_comm]

/-- Decompositions of `J` as `join J₁ J₂` with `J₁` having `j₁` edges. -/
private noncomputable def decompSet (j j₁ : ℕ) (J : IncrementTree) :
    Finset (IncrementTreeWithEdges j₁ × IncrementTreeWithEdges (j - j₁)) :=
  (Finset.univ : Finset (IncrementTreeWithEdges j₁ × IncrementTreeWithEdges (j - j₁))).filter
    (fun q => join q.1.1 q.2.1 = J)

private lemma sum_decompSet (j j₁ : ℕ) (hj : j₁ ≤ j) :
    (∑ J : IncrementTreeWithEdges j, (decompSet j j₁ J.1).card) =
      Fintype.card (IncrementTreeWithEdges j₁) *
        Fintype.card (IncrementTreeWithEdges (j - j₁)) := by
  have hcard (J : IncrementTreeWithEdges j) :
      (decompSet j j₁ J.1).card =
        ∑ q : IncrementTreeWithEdges j₁ × IncrementTreeWithEdges (j - j₁),
          if join q.1.1 q.2.1 = J.1 then 1 else 0 := by
    rw [decompSet, Finset.card_filter]
  simp_rw [hcard]
  rw [Finset.sum_comm]
  have hinner : ∀ q : IncrementTreeWithEdges j₁ × IncrementTreeWithEdges (j - j₁),
      (∑ J : IncrementTreeWithEdges j, if join q.1.1 q.2.1 = J.1 then (1 : ℕ) else 0) = 1 := by
    intro q
    have hnum : (join q.1.1 q.2.1).numNodes = j := by
      rw [numNodes_join]
      have h1 : q.1.1.numNodes = j₁ := q.1.2
      have h2 : q.2.1.numNodes = j - j₁ := q.2.2
      omega
    let Jstar : IncrementTreeWithEdges j := ⟨join q.1.1 q.2.1, hnum⟩
    have heq : ∀ J : IncrementTreeWithEdges j,
        (if join q.1.1 q.2.1 = J.1 then (1 : ℕ) else 0) =
          if J = Jstar then 1 else 0 := by
      intro J
      by_cases h : join q.1.1 q.2.1 = J.1
      · have hJ : J = Jstar := Subtype.ext h.symm
        simp [h, hJ]
      · have hJ : J ≠ Jstar := fun hJ => h (congrArg Subtype.val hJ).symm
        simp [h, hJ]
    simp_rw [heq]
    rw [Fintype.sum_ite_eq']
  simp_rw [hinner]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [Fintype.card_prod]
  simp

/-- Pairs `(k,v)` in `[0,2j]^2` such that `2j₁` is a root visit and lies between `k` and `v`
with `|k - 2j₁| ≤ r`. -/
private def cornerSet (r : ℕ) (J : IncrementTree) :
    Finset (Σ _ : Fin (J.numNodes + 1), ℕ × ℕ) :=
  (Finset.univ : Finset (Fin (J.numNodes + 1))).sigma
    (fun j₁ => (fixedSet J.numNodes r j₁.1).filter
      (fun _ => (J.contourHeights 0).getD (2 * (j₁ : ℕ)) 0 = 0))

private def cornerCount (r : ℕ) (J : IncrementTree) : ℕ :=
  (cornerSet r J).card

private lemma cornerCount_le_decomp (r : ℕ) (J : IncrementTree) :
    cornerCount r J ≤
      ∑ j₁ : Fin (J.numNodes + 1),
        (decompSet J.numNodes j₁.1 J).card * (fixedSet J.numNodes r j₁.1).card := by
  rw [cornerCount, cornerSet, Finset.card_sigma]
  apply Finset.sum_le_sum
  intro j₁ _
  have hmul : ((fixedSet J.numNodes r j₁.1).filter
      (fun _ => (J.contourHeights 0).getD (2 * (j₁ : ℕ)) 0 = 0)).card ≤
      (decompSet J.numNodes j₁.1 J).card * (fixedSet J.numNodes r j₁.1).card := by
    by_cases h0 : (J.contourHeights 0).getD (2 * (j₁ : ℕ)) 0 = 0
    · have hj₁ : j₁.1 ≤ J.numNodes := Nat.le_of_lt_succ j₁.2
      have hb : 2 * j₁.1 ≤ 2 * J.numNodes := by omega
      obtain ⟨J₁, J₂, hJ, hsum, hb_eq⟩ := exists_join_of_zero_height J hb h0
      have h1 : J₁.numNodes = j₁.1 := by omega
      have h2 : J₂.numNodes = J.numNodes - j₁.1 := by omega
      let q : IncrementTreeWithEdges j₁.1 × IncrementTreeWithEdges (J.numNodes - j₁.1) :=
        (⟨J₁, h1⟩, ⟨J₂, h2⟩)
      have hq : q ∈ decompSet J.numNodes j₁.1 J := by
        rw [decompSet, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hJ.symm⟩
      have hpos : 0 < (decompSet J.numNodes j₁.1 J).card :=
        Finset.card_pos.mpr ⟨q, hq⟩
      calc ((fixedSet J.numNodes r j₁.1).filter
            (fun _ => (J.contourHeights 0).getD (2 * (j₁ : ℕ)) 0 = 0)).card
          ≤ (fixedSet J.numNodes r j₁.1).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
        _ ≤ (decompSet J.numNodes j₁.1 J).card * (fixedSet J.numNodes r j₁.1).card := by
            rw [mul_comm]
            exact Nat.le_mul_of_pos_right _ hpos
    · have hempty : (fixedSet J.numNodes r j₁.1).filter
          (fun _ => (J.contourHeights 0).getD (2 * (j₁ : ℕ)) 0 = 0) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro kv _ hkv
        exact h0 hkv
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le _
  exact hmul

private lemma sum_cornerCount_le (j r : ℕ) :
    (∑ J : IncrementTreeWithEdges j, cornerCount r J.1) ≤
      ∑ j₁ : Fin (j + 1),
        (Fintype.card (IncrementTreeWithEdges j₁.1) *
          Fintype.card (IncrementTreeWithEdges (j - j₁.1))) *
          (fixedSet j r j₁.1).card := by
  have hstep : (∑ J : IncrementTreeWithEdges j, cornerCount r J.1) ≤
      ∑ J : IncrementTreeWithEdges j, ∑ j₁ : Fin (j + 1),
        (decompSet j j₁.1 J.1).card * (fixedSet j r j₁.1).card := by
    apply Finset.sum_le_sum
    intro J _
    have hJnum : J.1.numNodes = j := J.2
    have h := cornerCount_le_decomp r J.1
    rwa [hJnum] at h
  refine hstep.trans ?_
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j₁ _
  rw [← Finset.sum_mul]
  rw [sum_decompSet j j₁.1 (Nat.le_of_lt_succ j₁.2)]

/-- Pairs `(k,v)` in `Fin (2n+1)^2` for which there is a corner `b` such that the tree
`graft T₀ p J` decomposes at `p` with root visit `b`, and `|k - b| ≤ r`. -/
private noncomputable def pairSet (n r m : ℕ) (T₀ : IncrementTreeWithEdges m)
    (J : IncrementTreeWithEdges (n - m)) (p : ℕ) :
    Finset (Fin (2 * n + 1) × Fin (2 * n + 1)) := by
  classical
  exact (Finset.univ : Finset (Fin (2 * n + 1) × Fin (2 * n + 1))).filter
    (fun kv => ∃ b : ℕ,
      IsGraftAt (graft T₀.1 p J.1) T₀.1 J.1 p b kv.1 kv.2 ∧
        |(kv.1 : ℤ) - b| ≤ r)

private lemma pairSet_card_le (n r m : ℕ)
    (T₀ : IncrementTreeWithEdges m) (J : IncrementTreeWithEdges (n - m)) (p : ℕ) :
    (pairSet n r m T₀ J p).card ≤ cornerCount r J.1 := by
  classical
  set j := J.1.numNodes
  let cornerSlice (j₁ : Fin (j + 1)) : Finset (ℕ × ℕ) :=
    (fixedSet j r j₁.1).filter
      (fun _ => (J.1.contourHeights 0).getD (2 * (j₁ : ℕ)) 0 = 0)
  have hcorner : cornerCount r J.1 = (cornerSet r J.1).card := rfl
  -- function from pairs to the sigma corner set
  let f : Fin (2 * n + 1) × Fin (2 * n + 1) → Σ _ : Fin (j + 1), ℕ × ℕ := fun kv =>
    if h : ∃ j₁ : Fin (j + 1), (kv.1 : ℕ) - p ∈ (Finset.range (2 * j + 1)) ∧
        (kv.2 : ℕ) - p ∈ (Finset.range (2 * j + 1)) ∧
        between (2 * (j₁ : ℕ)) ((kv.1 : ℕ) - p) ((kv.2 : ℕ) - p) ∧
        |(((kv.1 : ℕ) - p : ℕ) : ℤ) - ((2 * (j₁ : ℕ) : ℕ) : ℤ)| ≤ (r : ℤ) ∧
        (J.1.contourHeights 0).getD (2 * (j₁ : ℕ)) 0 = 0 then
      ⟨Classical.choose h, ((kv.1 : ℕ) - p, (kv.2 : ℕ) - p)⟩
    else ⟨⟨0, Nat.zero_lt_succ j⟩, (0, 0)⟩
  have hmem_f : ∀ kv ∈ pairSet n r m T₀ J p,
      ∃ j₁ : Fin (j + 1), (kv.1 : ℕ) - p ∈ (Finset.range (2 * j + 1)) ∧
        (kv.2 : ℕ) - p ∈ (Finset.range (2 * j + 1)) ∧
        between (2 * (j₁ : ℕ)) ((kv.1 : ℕ) - p) ((kv.2 : ℕ) - p) ∧
        |(((kv.1 : ℕ) - p : ℕ) : ℤ) - ((2 * (j₁ : ℕ) : ℕ) : ℤ)| ≤ (r : ℤ) ∧
        (J.1.contourHeights 0).getD (2 * (j₁ : ℕ)) 0 = 0 := by
    intro kv hkv
    rw [pairSet, Finset.mem_filter] at hkv
    obtain ⟨-, h⟩ := hkv
    let b := Classical.choose h
    have hbP := Classical.choose_spec h
    have hA := hbP.1
    have hle : p ≤ 2 * m := by
      have := hA.le
      have hTm : T₀.1.numNodes = m := T₀.2
      omega
    have hleft := hA.left_mem
    have hright := hA.right_mem
    rw [Set.mem_Icc] at hleft hright
    obtain ⟨hkp, hkup⟩ := hleft
    obtain ⟨hvp, hvup⟩ := hright
    have hu := hA.mem_uIcc
    have hb_int : b ∈ Set.Icc p (p + 2 * J.1.numNodes) :=
      Set.uIcc_subset_Icc (by rw [Set.mem_Icc]; exact ⟨hkp, hkup⟩)
        (by rw [Set.mem_Icc]; exact ⟨hvp, hvup⟩) hu
    rw [Set.mem_Icc] at hb_int
    obtain ⟨hbp, hbup⟩ := hb_int
    have hb : b - p ≤ 2 * J.1.numNodes := by omega
    obtain ⟨J₁, J₂, hJ, hsum, hb_eq⟩ :=
      exists_join_of_zero_height J.1 hb hA.height_eq_zero
    have hj₁ : J₁.numNodes ≤ j := by omega
    let jf : Fin (j + 1) := ⟨J₁.numNodes, Nat.lt_succ_of_le hj₁⟩
    refine ⟨jf, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Finset.mem_range]; omega
    · rw [Finset.mem_range]; omega
    · rw [Set.mem_uIcc] at hu
      show between (2 * (jf : ℕ)) ((kv.1 : ℕ) - p) ((kv.2 : ℕ) - p)
      dsimp [between]
      have hb' : 2 * (jf : ℕ) = b - p := by dsimp [jf]; omega
      rw [hb']
      rcases hu with ⟨k_le_b, b_le_v⟩ | ⟨v_le_b, b_le_k⟩
      · left; constructor <;> omega
      · right; constructor <;> omega
    · have h1 : (((kv.1 : ℕ) - p : ℕ) : ℤ) = (kv.1 : ℤ) - (p : ℤ) := by
        rw [Nat.cast_sub (by omega : p ≤ (kv.1 : ℕ))]
      have h2 : ((b - p : ℕ) : ℤ) = (b : ℤ) - (p : ℤ) := by
        rw [Nat.cast_sub (by omega : p ≤ b)]
      have hb' : (2 * (jf : ℕ)) = b - p := by
        dsimp [jf]; omega
      have hb'' : ((2 * (jf : ℕ) : ℕ) : ℤ) = ((b - p : ℕ) : ℤ) := by rw [hb']
      rw [hb'', h2, h1]
      have : ((kv.1 : ℤ) - (p : ℤ)) - ((b : ℤ) - (p : ℤ)) = (kv.1 : ℤ) - (b : ℤ) := by ring
      rw [this]
      exact hbP.2
    · have hb' : (2 * (jf : ℕ)) = b - p := by
        dsimp [jf]; omega
      rw [hb']
      exact hA.height_eq_zero
  have hmaps : Set.MapsTo f ↑(pairSet n r m T₀ J p) ↑(cornerSet r J.1) := by
    intro kv hkv
    rw [Finset.mem_coe] at hkv
    have h := hmem_f kv hkv
    rw [Finset.mem_coe]
    dsimp only [f]
    rw [dite_eq_left h]
    obtain ⟨hk, hv, hbet, habs, hh⟩ := Classical.choose_spec h
    rw [cornerSet, Finset.mem_sigma]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [Finset.mem_filter]
    refine ⟨?_, hh⟩
    rw [fixedSet, Finset.mem_filter]
    refine ⟨?_, hbet, habs⟩
    rw [Finset.mem_product]
    exact ⟨hk, hv⟩
  have hinj : Set.InjOn f ↑(pairSet n r m T₀ J p) := by
    intro kv1 hkv1 kv2 hkv2 hfeq
    rw [Finset.mem_coe] at hkv1 hkv2
    have hkv1' : kv1 ∈ pairSet n r m T₀ J p := hkv1
    have hkv2' : kv2 ∈ pairSet n r m T₀ J p := hkv2
    rw [pairSet, Finset.mem_filter] at hkv1 hkv2
    obtain ⟨-, h1⟩ := hkv1
    obtain ⟨-, h2⟩ := hkv2
    let b1 := Classical.choose h1
    have hb1 := Classical.choose_spec h1
    let b2 := Classical.choose h2
    have hb2 := Classical.choose_spec h2
    have hk1p : p ≤ (kv1.1 : ℕ) := (hb1.1.left_mem).1
    have hv1p : p ≤ (kv1.2 : ℕ) := (hb1.1.right_mem).1
    have hk2p : p ≤ (kv2.1 : ℕ) := (hb2.1.left_mem).1
    have hv2p : p ≤ (kv2.2 : ℕ) := (hb2.1.right_mem).1
    -- extract equality of the second components
    have hmem1 := hmem_f kv1 hkv1'
    have hmem2 := hmem_f kv2 hkv2'
    have hf1 : (f kv1).2 = ((kv1.1 : ℕ) - p, (kv1.2 : ℕ) - p) := by
      dsimp only [f]
      rw [dite_eq_left hmem1]
    have hf2 : (f kv2).2 = ((kv2.1 : ℕ) - p, (kv2.2 : ℕ) - p) := by
      dsimp only [f]
      rw [dite_eq_left hmem2]
    have hsecond : ((kv1.1 : ℕ) - p, (kv1.2 : ℕ) - p) = ((kv2.1 : ℕ) - p, (kv2.2 : ℕ) - p) := by
      rw [← hf1, ← hf2, congrArg Sigma.snd hfeq]
    have hk_eq : (kv1.1 : ℕ) = (kv2.1 : ℕ) := by
      have := congrArg Prod.fst hsecond
      dsimp at this
      omega
    have hv_eq : (kv1.2 : ℕ) = (kv2.2 : ℕ) := by
      have := congrArg Prod.snd hsecond
      dsimp at this
      omega
    exact Prod.ext (Fin.ext hk_eq) (Fin.ext hv_eq)
  have hle := Finset.card_le_card_of_injOn f hmaps hinj
  rw [cornerCount, cornerSet]
  exact hle

private lemma inv_sqrt_le_sub (i : ℕ) :
    1 / Real.sqrt ((i : ℝ) + 1) ≤
      2 * (Real.sqrt ((i : ℝ) + 1) - Real.sqrt (i : ℝ)) := by
  set a := Real.sqrt ((i : ℝ) + 1)
  set b := Real.sqrt (i : ℝ)
  have ha : 0 < a := by positivity
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hba : b ≤ a := Real.sqrt_le_sqrt (by norm_num)
  have hsum : 0 < a + b := by positivity
  have hmul : (a - b) * (a + b) = 1 := by
    have ha2 : a ^ 2 = (i : ℝ) + 1 := by rw [Real.sq_sqrt (by positivity)]
    have hb2 : b ^ 2 = (i : ℝ) := by rw [Real.sq_sqrt (by positivity)]
    nlinarith
  have hdiff : a - b = 1 / (a + b) := by
    rw [eq_div_iff hsum.ne']
    exact hmul
  rw [hdiff]
  have h2 : 2 * (1 / (a + b)) = 2 / (a + b) := by ring
  rw [h2, div_le_div_iff₀ ha hsum]
  nlinarith

private lemma sum_range_inv_sqrt_le (n : ℕ) :
    ∑ i ∈ Finset.range n, 1 / Real.sqrt ((i : ℝ) + 1) ≤ 2 * Real.sqrt (n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h := inv_sqrt_le_sub n
    have hn : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    rw [hn]
    linarith

private lemma inv_sqrt_cube_le_sub (i : ℕ) (hi : 1 ≤ i) :
    1 / (((i : ℝ) + 1) * Real.sqrt ((i : ℝ) + 1)) ≤
      2 * (1 / Real.sqrt (i : ℝ) - 1 / Real.sqrt ((i : ℝ) + 1)) := by
  set a := Real.sqrt ((i : ℝ) + 1)
  set b := Real.sqrt (i : ℝ)
  have hi0 : (0 : ℝ) < i := by exact_mod_cast hi
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  have hba : b ≤ a := Real.sqrt_le_sqrt (by norm_num)
  have hsum : 0 < a + b := by positivity
  have hmul : (a - b) * (a + b) = 1 := by
    have ha2 : a ^ 2 = (i : ℝ) + 1 := by rw [Real.sq_sqrt (by positivity)]
    have hb2 : b ^ 2 = (i : ℝ) := by rw [Real.sq_sqrt (by positivity)]
    nlinarith
  have hdiff : a - b = 1 / (a + b) := by
    rw [eq_div_iff hsum.ne']
    exact hmul
  have h1 : 1 / b - 1 / a = (a - b) / (a * b) := by field_simp
  rw [h1, hdiff]
  have ha2 : (i : ℝ) + 1 = a ^ 2 := by rw [Real.sq_sqrt (by positivity)]
  rw [ha2]
  have h2 : 2 * (1 / (a + b) / (a * b)) = 2 / (a * b * (a + b)) := by field_simp
  rw [h2]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

private lemma sum_Ico_inv_sqrt_cube_le (r n : ℕ) (hr : 1 ≤ r) :
    ∑ i ∈ Finset.Ico r n, 1 / (((i : ℝ) + 1) * Real.sqrt ((i : ℝ) + 1)) ≤
      2 / Real.sqrt (r : ℝ) := by
  by_cases hrn : r ≤ n
  · have hsum_le : ∑ j ∈ Finset.range (n - r),
          1 / ((((r + j : ℕ) : ℝ) + 1) * Real.sqrt (((r + j : ℕ) : ℝ) + 1)) ≤
        ∑ j ∈ Finset.range (n - r),
          (2 / Real.sqrt (((r + j : ℕ) : ℝ)) -
            2 / Real.sqrt (((r + (j + 1) : ℕ) : ℝ))) := by
      apply Finset.sum_le_sum
      intro j _
      have h := inv_sqrt_cube_le_sub (r + j) (by omega)
      have hcast : (((r + (j + 1) : ℕ) : ℝ)) = (((r + j : ℕ) : ℝ)) + 1 := by
        push_cast; ring
      rw [hcast]
      have hring : 2 * (1 / Real.sqrt (((r + j : ℕ) : ℝ)) -
          1 / Real.sqrt (((r + j : ℕ) : ℝ) + 1)) =
          2 / Real.sqrt (((r + j : ℕ) : ℝ)) -
            2 / Real.sqrt (((r + j : ℕ) : ℝ) + 1) := by ring
      linarith [h, hring]
    have htel := Finset.sum_range_sub
      (fun j : ℕ => 2 / Real.sqrt (((r + j : ℕ) : ℝ))) (n - r)
    have hneg : ∑ j ∈ Finset.range (n - r),
          (2 / Real.sqrt (((r + j : ℕ) : ℝ)) -
            2 / Real.sqrt (((r + (j + 1) : ℕ) : ℝ))) =
        -(2 / Real.sqrt (((r + (n - r) : ℕ) : ℝ)) -
          2 / Real.sqrt (((r + 0 : ℕ) : ℝ))) := by
      rw [← htel, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    have hmain : ∑ j ∈ Finset.range (n - r),
          1 / ((((r + j : ℕ) : ℝ) + 1) * Real.sqrt (((r + j : ℕ) : ℝ) + 1)) ≤
        2 / Real.sqrt (r : ℝ) := by
      refine hsum_le.trans ?_
      rw [hneg]
      have hrn' : r + (n - r) = n := by omega
      rw [hrn']
      simp only [add_zero, neg_sub]
      have hpos : 0 ≤ 2 / Real.sqrt (n : ℝ) := by positivity
      linarith
    have hrew : ∑ i ∈ Finset.Ico r n, 1 / (((i : ℝ) + 1) * Real.sqrt ((i : ℝ) + 1)) =
        ∑ j ∈ Finset.range (n - r),
          1 / ((((r + j : ℕ) : ℝ) + 1) * Real.sqrt (((r + j : ℕ) : ℝ) + 1)) := by
      rw [Finset.sum_Ico_eq_sum_range]
    rw [hrew]
    exact hmain
  · have hempty : Finset.Ico r n = ∅ := by
      ext x
      simp only [Finset.mem_Ico, Finset.notMem_empty, iff_false, not_and, not_lt]
      omega
    rw [hempty, Finset.sum_empty]
    positivity

private noncomputable def rootVisit (r i : ℕ) : ℝ :=
  (1 / (((i : ℝ) + 1) * Real.sqrt ((i : ℝ) + 1))) *
    min ((2 * (i : ℝ)) + 1) ((r : ℝ) + 1)

private noncomputable def boundTerm (j r i : ℕ) : ℝ :=
  (1 / (((i : ℝ) + 1) * Real.sqrt ((i : ℝ) + 1))) *
    min ((2 * (i : ℝ)) + 1) ((r : ℝ) + 1) *
    (1 / Real.sqrt (((j - i : ℕ) : ℝ) + 1))

private lemma min_le_two_sqrt (i r : ℕ) (hr : 1 ≤ r) :
    min ((2 * (i : ℝ)) + 1) ((r : ℝ) + 1) ≤
      2 * Real.sqrt (((i : ℝ) + 1) * (r : ℝ)) := by
  have hx : 0 ≤ (2 * (i : ℝ)) + 1 := by positivity
  have hy : 0 ≤ (r : ℝ) + 1 := by positivity
  have h1 : min ((2 * (i : ℝ)) + 1) ((r : ℝ) + 1) ≤
      Real.sqrt (((2 * (i : ℝ)) + 1) * ((r : ℝ) + 1)) := by
    rcases le_total ((2 * (i : ℝ)) + 1) ((r : ℝ) + 1) with hxy | hyx
    · rw [min_eq_left hxy]
      have hs : Real.sqrt ((2 * (i : ℝ) + 1) ^ 2) = (2 * (i : ℝ)) + 1 := Real.sqrt_sq hx
      rw [← hs]
      apply Real.sqrt_le_sqrt
      nlinarith
    · rw [min_eq_right hyx]
      have hs : Real.sqrt (((r : ℝ) + 1) ^ 2) = (r : ℝ) + 1 := Real.sqrt_sq hy
      rw [← hs]
      apply Real.sqrt_le_sqrt
      nlinarith
  have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hle : ((2 * (i : ℝ) + 1) * ((r : ℝ) + 1)) ≤
      4 * (((i : ℝ) + 1) * (r : ℝ)) := by nlinarith
  have h2 : Real.sqrt (((2 * (i : ℝ) + 1) * ((r : ℝ) + 1))) ≤
      2 * Real.sqrt (((i : ℝ) + 1) * (r : ℝ)) := by
    have h23 := Real.sqrt_le_sqrt hle
    have h4 : Real.sqrt (4 * (((i : ℝ) + 1) * (r : ℝ))) =
        2 * Real.sqrt (((i : ℝ) + 1) * (r : ℝ)) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
      have hsqrt4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      rw [hsqrt4]
    rwa [h4] at h23
  exact h1.trans h2

private lemma T_bound (j r : ℕ) (hr : 1 ≤ r) :
    ∑ i ∈ Finset.range (j + 1), boundTerm j r i ≤
      20 * Real.sqrt (r : ℝ) / Real.sqrt ((j : ℝ) + 1) := by
  let S1 := (Finset.range (j + 1)).filter (fun i => i ≤ j / 2)
  let S2 := (Finset.range (j + 1)).filter (fun i => ¬ i ≤ j / 2)
  have hsplit : (∑ i ∈ S1, boundTerm j r i) + (∑ i ∈ S2, boundTerm j r i) =
      ∑ i ∈ Finset.range (j + 1), boundTerm j r i :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  have hcase1 : ∑ i ∈ S1, boundTerm j r i ≤
      12 * Real.sqrt (r : ℝ) / Real.sqrt ((j : ℝ) + 1) := by
    have hsqrt2_le : 8 * Real.sqrt 2 ≤ 12 := by
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have h0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
      nlinarith
    have hfactor : (Real.sqrt 2 / Real.sqrt ((j : ℝ) + 1)) * (8 * Real.sqrt (r : ℝ)) ≤
        12 * Real.sqrt (r : ℝ) / Real.sqrt ((j : ℝ) + 1) := by
      rw [div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith [Real.sqrt_nonneg (r : ℝ)]
    have hterm1 : ∀ i ∈ S1, boundTerm j r i ≤
        (Real.sqrt 2 / Real.sqrt ((j : ℝ) + 1)) * rootVisit r i := by
      intro i hi
      rw [Finset.mem_filter] at hi
      obtain ⟨hin, hi_le⟩ := hi
      rw [Finset.mem_range] at hin
      have hsqrt : 1 / Real.sqrt (((j - i : ℕ) : ℝ) + 1) ≤
          Real.sqrt 2 / Real.sqrt ((j : ℝ) + 1) := by
        have hji : j + 1 ≤ 2 * ((j - i : ℕ) + 1) := by omega
        have hle_sqrt : Real.sqrt ((j : ℝ) + 1) ≤
            Real.sqrt (2 * (((j - i : ℕ) : ℝ) + 1)) := by
          apply Real.sqrt_le_sqrt
          exact_mod_cast hji
        have h2sqrt : Real.sqrt (2 * (((j - i : ℕ) : ℝ) + 1)) =
            Real.sqrt 2 * Real.sqrt (((j - i : ℕ) : ℝ) + 1) := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        rw [h2sqrt] at hle_sqrt
        have hpos1 : 0 < Real.sqrt (((j - i : ℕ) : ℝ) + 1) := by positivity
        have hpos2 : 0 < Real.sqrt ((j : ℝ) + 1) := by positivity
        rw [div_le_div_iff₀ hpos1 hpos2]
        simpa using hle_sqrt
      have hphi_nonneg : 0 ≤ rootVisit r i := by dsimp [rootVisit]; positivity
      calc boundTerm j r i
          = rootVisit r i * (1 / Real.sqrt (((j - i : ℕ) : ℝ) + 1)) := by
            dsimp [boundTerm, rootVisit]
        _ ≤ rootVisit r i * (Real.sqrt 2 / Real.sqrt ((j : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hsqrt hphi_nonneg
        _ = (Real.sqrt 2 / Real.sqrt ((j : ℝ) + 1)) * rootVisit r i := by ring
    have hsum1 : ∑ i ∈ S1, boundTerm j r i ≤
        (Real.sqrt 2 / Real.sqrt ((j : ℝ) + 1)) * ∑ i ∈ S1, rootVisit r i := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      exact hterm1 i hi
    have hphi : ∑ i ∈ S1, rootVisit r i ≤ 8 * Real.sqrt (r : ℝ) := by
      let A := S1.filter (fun i => i < r)
      let B := S1.filter (fun i => ¬ i < r)
      have hsplitAB : (∑ i ∈ A, rootVisit r i) + (∑ i ∈ B, rootVisit r i) =
          ∑ i ∈ S1, rootVisit r i := Finset.sum_filter_add_sum_filter_not _ _ _
      have hA : ∑ i ∈ A, rootVisit r i ≤ 4 * Real.sqrt (r : ℝ) := by
        have htermA : ∀ i ∈ A, rootVisit r i ≤ 2 / Real.sqrt ((i : ℝ) + 1) := by
          intro i hi
          rw [Finset.mem_filter] at hi
          obtain ⟨hiS1, hir⟩ := hi
          have hmin : min ((2 * (i : ℝ)) + 1) ((r : ℝ) + 1) ≤ 2 * ((i : ℝ) + 1) := by
            have h1 : min ((2 * (i : ℝ)) + 1) ((r : ℝ) + 1) ≤ (2 * (i : ℝ)) + 1 :=
              min_le_left _ _
            linarith
          have hpos : 0 ≤ 1 / (((i : ℝ) + 1) * Real.sqrt ((i : ℝ) + 1)) := by positivity
          dsimp [rootVisit]
          calc (1 / (((i : ℝ) + 1) * Real.sqrt ((i : ℝ) + 1))) *
                min ((2 * (i : ℝ)) + 1) ((r : ℝ) + 1)
              ≤ (1 / (((i : ℝ) + 1) * Real.sqrt ((i : ℝ) + 1))) * (2 * ((i : ℝ) + 1)) :=
                mul_le_mul_of_nonneg_left hmin hpos
            _ = 2 / Real.sqrt ((i : ℝ) + 1) := by
                have hpos2 : (0 : ℝ) < ((i : ℝ) + 1) := by positivity
                have hpos3 : (0 : ℝ) < Real.sqrt ((i : ℝ) + 1) := by positivity
                field_simp
        have hsumA_le : ∑ i ∈ A, rootVisit r i ≤
            ∑ i ∈ A, 2 / Real.sqrt ((i : ℝ) + 1) := by
          apply Finset.sum_le_sum
          intro i hi; exact htermA i hi
        have hsub : A ⊆ Finset.range r := by
          intro i hi
          rw [Finset.mem_filter] at hi
          rw [Finset.mem_range]
          exact hi.2
        have hrangeA : ∑ i ∈ A, 2 / Real.sqrt ((i : ℝ) + 1) ≤
            ∑ i ∈ Finset.range r, 2 / Real.sqrt ((i : ℝ) + 1) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro i _ _; positivity
        calc ∑ i ∈ A, rootVisit r i
            ≤ ∑ i ∈ Finset.range r, 2 / Real.sqrt ((i : ℝ) + 1) := hsumA_le.trans hrangeA
          _ = 2 * ∑ i ∈ Finset.range r, 1 / Real.sqrt ((i : ℝ) + 1) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro i _
              ring
          _ ≤ 2 * (2 * Real.sqrt (r : ℝ)) := by
              gcongr
              exact sum_range_inv_sqrt_le r
          _ = 4 * Real.sqrt (r : ℝ) := by ring
      have hB : ∑ i ∈ B, rootVisit r i ≤ 4 * Real.sqrt (r : ℝ) := by
        have htermB : ∀ i ∈ B, rootVisit r i =
            (((r : ℝ) + 1) / 1) * (1 / (((i : ℝ) + 1) * Real.sqrt ((i : ℝ) + 1))) := by
          intro i hi
          rw [Finset.mem_filter] at hi
          obtain ⟨hiS1, hnot⟩ := hi
          have hir : r ≤ i := by omega
          have hmin : min ((2 * (i : ℝ)) + 1) ((r : ℝ) + 1) = (r : ℝ) + 1 := by
            apply min_eq_right
            have : (r : ℝ) ≤ (i : ℝ) := by exact_mod_cast hir
            linarith
          dsimp [rootVisit]
          rw [hmin]
          ring
        have hsumB : ∑ i ∈ B, rootVisit r i =
            ((r : ℝ) + 1) * ∑ i ∈ B, 1 / (((i : ℝ) + 1) * Real.sqrt ((i : ℝ) + 1)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i hi
          rw [htermB i hi]
          ring
        have hsubB : B ⊆ Finset.Ico r (j + 1) := by
          intro i hi
          rw [Finset.mem_Ico]
          have hi' : (i ≤ j ∧ i ≤ j / 2) ∧ r ≤ i := by
            simpa [B, S1, Finset.mem_filter] using hi
          omega
        have hIco : ∑ i ∈ B, 1 / (((i : ℝ) + 1) * Real.sqrt ((i : ℝ) + 1)) ≤
            2 / Real.sqrt (r : ℝ) := by
          calc ∑ i ∈ B, 1 / (((i : ℝ) + 1) * Real.sqrt ((i : ℝ) + 1))
              ≤ ∑ i ∈ Finset.Ico r (j + 1),
                  1 / (((i : ℝ) + 1) * Real.sqrt ((i : ℝ) + 1)) := by
                apply Finset.sum_le_sum_of_subset_of_nonneg hsubB
                intro i _ _; positivity
            _ ≤ 2 / Real.sqrt (r : ℝ) := sum_Ico_inv_sqrt_cube_le r (j + 1) hr
        have hmul : ((r : ℝ) + 1) * (2 / Real.sqrt (r : ℝ)) ≤ 4 * Real.sqrt (r : ℝ) := by
          have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
          have hsq : Real.sqrt (r : ℝ) ^ 2 = (r : ℝ) := Real.sq_sqrt (by positivity)
          have hpos : 0 < Real.sqrt (r : ℝ) := by positivity
          have heq : ((r : ℝ) + 1) * (2 / Real.sqrt (r : ℝ)) =
              ((r : ℝ) + 1) * 2 / Real.sqrt (r : ℝ) := by ring
          rw [heq, div_le_iff₀ hpos]
          nlinarith
        calc ∑ i ∈ B, rootVisit r i
            = ((r : ℝ) + 1) * ∑ i ∈ B, 1 / (((i : ℝ) + 1) * Real.sqrt ((i : ℝ) + 1)) := hsumB
          _ ≤ ((r : ℝ) + 1) * (2 / Real.sqrt (r : ℝ)) := by gcongr
          _ ≤ 4 * Real.sqrt (r : ℝ) := hmul
      calc ∑ i ∈ S1, rootVisit r i = (∑ i ∈ A, rootVisit r i) + (∑ i ∈ B, rootVisit r i) := by
            rw [hsplitAB]
        _ ≤ 4 * Real.sqrt (r : ℝ) + 4 * Real.sqrt (r : ℝ) := add_le_add hA hB
        _ = 8 * Real.sqrt (r : ℝ) := by ring
    calc ∑ i ∈ S1, boundTerm j r i
        ≤ (Real.sqrt 2 / Real.sqrt ((j : ℝ) + 1)) * ∑ i ∈ S1, rootVisit r i := hsum1
      _ ≤ (Real.sqrt 2 / Real.sqrt ((j : ℝ) + 1)) * (8 * Real.sqrt (r : ℝ)) := by gcongr
      _ ≤ 12 * Real.sqrt (r : ℝ) / Real.sqrt ((j : ℝ) + 1) := hfactor
  have hcase2 : ∑ i ∈ S2, boundTerm j r i ≤
      8 * Real.sqrt (r : ℝ) / Real.sqrt ((j : ℝ) + 1) := by
    have hterm2 : ∀ i ∈ S2, boundTerm j r i ≤
        (4 * Real.sqrt (r : ℝ) / ((j : ℝ) + 1)) *
          (1 / Real.sqrt (((j - i : ℕ) : ℝ) + 1)) := by
      intro i hi
      rw [Finset.mem_filter] at hi
      obtain ⟨hin, hnot⟩ := hi
      rw [Finset.mem_range] at hin
      have hmin := min_le_two_sqrt i r hr
      have hpos1 : 0 ≤ 1 / (((i : ℝ) + 1) * Real.sqrt ((i : ℝ) + 1)) := by positivity
      have hpos2 : 0 ≤ 1 / Real.sqrt (((j - i : ℕ) : ℝ) + 1) := by positivity
      have hineq : 1 / ((i : ℝ) + 1) ≤ 2 / ((j : ℝ) + 1) := by
        have hjmod : j % 2 < 2 := Nat.mod_lt j (by norm_num)
        have hjdiv : 2 * (j / 2) + j % 2 = j := Nat.div_add_mod j 2
        have hdivlt : j / 2 < i := Nat.lt_of_not_le hnot
        have hji : j + 1 ≤ 2 * (i + 1) := by omega
        have hjiR : (j : ℝ) + 1 ≤ 2 * ((i : ℝ) + 1) := by exact_mod_cast hji
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have hsmall : 2 * Real.sqrt (r : ℝ) / ((i : ℝ) + 1) ≤
          4 * Real.sqrt (r : ℝ) / ((j : ℝ) + 1) := by
        have hpos : 0 ≤ Real.sqrt (r : ℝ) := Real.sqrt_nonneg _
        calc 2 * Real.sqrt (r : ℝ) / ((i : ℝ) + 1)
            = 2 * Real.sqrt (r : ℝ) * (1 / ((i : ℝ) + 1)) := by ring
          _ ≤ 2 * Real.sqrt (r : ℝ) * (2 / ((j : ℝ) + 1)) := by
              gcongr
          _ = 4 * Real.sqrt (r : ℝ) / ((j : ℝ) + 1) := by ring
      calc boundTerm j r i
          = (1 / (((i : ℝ) + 1) * Real.sqrt ((i : ℝ) + 1))) *
              min ((2 * (i : ℝ)) + 1) ((r : ℝ) + 1) *
              (1 / Real.sqrt (((j - i : ℕ) : ℝ) + 1)) := rfl
        _ ≤ (1 / (((i : ℝ) + 1) * Real.sqrt ((i : ℝ) + 1))) *
              (2 * Real.sqrt (((i : ℝ) + 1) * (r : ℝ))) *
              (1 / Real.sqrt (((j - i : ℕ) : ℝ) + 1)) := by
            gcongr
        _ = (2 * Real.sqrt (r : ℝ) / ((i : ℝ) + 1)) *
              (1 / Real.sqrt (((j - i : ℕ) : ℝ) + 1)) := by
            have hposi : (0 : ℝ) < ((i : ℝ) + 1) := by positivity
            have hsqri : (0 : ℝ) < Real.sqrt ((i : ℝ) + 1) := by positivity
            have hsqr : (0 : ℝ) ≤ Real.sqrt (r : ℝ) := Real.sqrt_nonneg _
            rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ ((i : ℝ) + 1))]
            field_simp
        _ ≤ (4 * Real.sqrt (r : ℝ) / ((j : ℝ) + 1)) *
              (1 / Real.sqrt (((j - i : ℕ) : ℝ) + 1)) := by gcongr
    have hsum2 : ∑ i ∈ S2, boundTerm j r i ≤
        (4 * Real.sqrt (r : ℝ) / ((j : ℝ) + 1)) *
          ∑ i ∈ S2, (1 / Real.sqrt (((j - i : ℕ) : ℝ) + 1)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi; exact hterm2 i hi
    have hsum_sqrt : ∑ i ∈ S2, 1 / Real.sqrt (((j - i : ℕ) : ℝ) + 1) ≤
        2 * Real.sqrt ((j : ℝ) + 1) := by
      have hsub : S2 ⊆ Finset.range (j + 1) := by
        intro i hi; rw [Finset.mem_filter] at hi; exact hi.1
      have hle1 : ∑ i ∈ S2, 1 / Real.sqrt (((j - i : ℕ) : ℝ) + 1) ≤
          ∑ i ∈ Finset.range (j + 1), 1 / Real.sqrt (((j - i : ℕ) : ℝ) + 1) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro i _ _; positivity
      have hreflect : ∑ i ∈ Finset.range (j + 1),
            1 / Real.sqrt (((j - i : ℕ) : ℝ) + 1) =
          ∑ i ∈ Finset.range (j + 1), 1 / Real.sqrt ((i : ℝ) + 1) := by
        rw [← Finset.sum_range_reflect (fun k : ℕ => 1 / Real.sqrt ((k : ℝ) + 1)) (j + 1)]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_range] at hi
        have : j - i = (j + 1) - 1 - i := by omega
        rw [this]
      calc ∑ i ∈ S2, 1 / Real.sqrt (((j - i : ℕ) : ℝ) + 1)
          ≤ ∑ i ∈ Finset.range (j + 1), 1 / Real.sqrt ((i : ℝ) + 1) := by
            rw [← hreflect]; exact hle1
        _ ≤ 2 * Real.sqrt ((j : ℝ) + 1) := by
            simpa [Nat.cast_add, Nat.cast_one] using sum_range_inv_sqrt_le (j + 1)
    have hfinal : (4 * Real.sqrt (r : ℝ) / ((j : ℝ) + 1)) * (2 * Real.sqrt ((j : ℝ) + 1)) =
        8 * Real.sqrt (r : ℝ) / Real.sqrt ((j : ℝ) + 1) := by
      have hpos : 0 < Real.sqrt ((j : ℝ) + 1) := by positivity
      have hsq : Real.sqrt ((j : ℝ) + 1) ^ 2 = (j : ℝ) + 1 := Real.sq_sqrt (by positivity)
      rw [div_mul_eq_mul_div]
      rw [div_eq_div_iff (by positivity) hpos.ne']
      have hsq' : Real.sqrt ((j : ℝ) + 1) ^ 2 = (j : ℝ) + 1 := hsq
      calc 4 * Real.sqrt (r : ℝ) * (2 * Real.sqrt ((j : ℝ) + 1)) *
            Real.sqrt ((j : ℝ) + 1)
          = 8 * Real.sqrt (r : ℝ) * Real.sqrt ((j : ℝ) + 1) ^ 2 := by ring
        _ = 8 * Real.sqrt (r : ℝ) * ((j : ℝ) + 1) := by rw [hsq']
    calc ∑ i ∈ S2, boundTerm j r i
        ≤ (4 * Real.sqrt (r : ℝ) / ((j : ℝ) + 1)) *
            ∑ i ∈ S2, (1 / Real.sqrt (((j - i : ℕ) : ℝ) + 1)) := hsum2
      _ ≤ (4 * Real.sqrt (r : ℝ) / ((j : ℝ) + 1)) * (2 * Real.sqrt ((j : ℝ) + 1)) := by gcongr
      _ = 8 * Real.sqrt (r : ℝ) / Real.sqrt ((j : ℝ) + 1) := hfinal
  calc ∑ i ∈ Finset.range (j + 1), boundTerm j r i
      = (∑ i ∈ S1, boundTerm j r i) + (∑ i ∈ S2, boundTerm j r i) := hsplit.symm
    _ ≤ 12 * Real.sqrt (r : ℝ) / Real.sqrt ((j : ℝ) + 1) +
        8 * Real.sqrt (r : ℝ) / Real.sqrt ((j : ℝ) + 1) := add_le_add hcase1 hcase2
    _ = 20 * Real.sqrt (r : ℝ) / Real.sqrt ((j : ℝ) + 1) := by ring

private lemma term_cast_le (j r j₁ : ℕ) (hj₁ : j₁ ≤ j) :
    (((Nat.card (IncrementTreeWithEdges j₁) *
        Nat.card (IncrementTreeWithEdges (j - j₁))) *
      (min (2 * j₁ + 1) (r + 1) * (2 * (j - j₁) + 1) +
        (2 * j₁ + 1) * min (2 * (j - j₁) + 1) (r + 1)) : ℕ) : ℝ) ≤
    2 * (12 : ℝ) ^ j * (boundTerm j r j₁ + boundTerm j r (j - j₁)) := by
  have hpow : (12 : ℝ) ^ j = (12 : ℝ) ^ j₁ * (12 : ℝ) ^ (j - j₁) := by
    rw [← pow_add, Nat.add_sub_of_le hj₁]
  have hstep : (((Nat.card (IncrementTreeWithEdges j₁) *
        Nat.card (IncrementTreeWithEdges (j - j₁))) *
      (min (2 * j₁ + 1) (r + 1) * (2 * (j - j₁) + 1) +
        (2 * j₁ + 1) * min (2 * (j - j₁) + 1) (r + 1)) : ℕ) : ℝ) =
      (Nat.card (IncrementTreeWithEdges j₁) : ℝ) *
        (Nat.card (IncrementTreeWithEdges (j - j₁)) : ℝ) *
        (min ((2 * (j₁ : ℝ)) + 1) ((r : ℝ) + 1) *
            (2 * ((j - j₁ : ℕ) : ℝ) + 1) +
          (2 * (j₁ : ℝ) + 1) *
            min ((2 * ((j - j₁ : ℕ) : ℝ)) + 1) ((r : ℝ) + 1)) := by
    push_cast
    rfl
  rw [hstep]
  let c1 := (Nat.card (IncrementTreeWithEdges j₁) : ℝ)
  let c2 := (Nat.card (IncrementTreeWithEdges (j - j₁)) : ℝ)
  let m1 := min ((2 * (j₁ : ℝ)) + 1) ((r : ℝ) + 1)
  let m2 := min ((2 * ((j - j₁ : ℕ) : ℝ)) + 1) ((r : ℝ) + 1)
  have hden1 : 0 < ((j₁ : ℝ) + 1) * Real.sqrt ((j₁ : ℝ) + 1) := by positivity
  have hden2 : 0 < (((j - j₁ : ℕ) : ℝ) + 1) *
      Real.sqrt (((j - j₁ : ℕ) : ℝ) + 1) := by positivity
  have hc1 := card_le j₁
  have hc2 := card_le (j - j₁)
  have hprod : c1 * c2 ≤
      ((12 : ℝ) ^ j₁ / (((j₁ : ℝ) + 1) * Real.sqrt ((j₁ : ℝ) + 1))) *
      ((12 : ℝ) ^ (j - j₁) /
        ((((j - j₁ : ℕ) : ℝ) + 1) * Real.sqrt (((j - j₁ : ℕ) : ℝ) + 1))) := by
    exact mul_le_mul hc1 hc2 (by positivity) (by positivity)
  have hA : c1 * c2 * (m1 * (2 * ((j - j₁ : ℕ) : ℝ) + 1)) ≤
      2 * (12 : ℝ) ^ j * boundTerm j r j₁ := by
    have hmul : c1 * c2 * (m1 * (2 * ((j - j₁ : ℕ) : ℝ) + 1)) ≤
        ((12 : ℝ) ^ j₁ / (((j₁ : ℝ) + 1) * Real.sqrt ((j₁ : ℝ) + 1))) *
        ((12 : ℝ) ^ (j - j₁) /
          ((((j - j₁ : ℕ) : ℝ) + 1) * Real.sqrt (((j - j₁ : ℕ) : ℝ) + 1))) *
        (m1 * (2 * ((j - j₁ : ℕ) : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_right hprod (by positivity)
    have hmul2 : ((12 : ℝ) ^ j₁ / (((j₁ : ℝ) + 1) * Real.sqrt ((j₁ : ℝ) + 1))) *
        ((12 : ℝ) ^ (j - j₁) /
          ((((j - j₁ : ℕ) : ℝ) + 1) * Real.sqrt (((j - j₁ : ℕ) : ℝ) + 1))) *
        (m1 * (2 * ((j - j₁ : ℕ) : ℝ) + 1)) ≤
        ((12 : ℝ) ^ j₁ / (((j₁ : ℝ) + 1) * Real.sqrt ((j₁ : ℝ) + 1))) *
        ((12 : ℝ) ^ (j - j₁) /
          ((((j - j₁ : ℕ) : ℝ) + 1) * Real.sqrt (((j - j₁ : ℕ) : ℝ) + 1))) *
        (m1 * (2 * (((j - j₁ : ℕ) : ℝ) + 1))) := by
      gcongr
      linarith
    have heq : ((12 : ℝ) ^ j₁ / (((j₁ : ℝ) + 1) * Real.sqrt ((j₁ : ℝ) + 1))) *
        ((12 : ℝ) ^ (j - j₁) /
          ((((j - j₁ : ℕ) : ℝ) + 1) * Real.sqrt (((j - j₁ : ℕ) : ℝ) + 1))) *
        (m1 * (2 * (((j - j₁ : ℕ) : ℝ) + 1))) =
        2 * (12 : ℝ) ^ j * boundTerm j r j₁ := by
      rw [hpow]
      dsimp only [boundTerm, rootVisit, m1]
      have h1 : (0 : ℝ) < (j₁ : ℝ) + 1 := by positivity
      have h2 : (0 : ℝ) < Real.sqrt ((j₁ : ℝ) + 1) := by positivity
      have h3 : (0 : ℝ) < ((j - j₁ : ℕ) : ℝ) + 1 := by positivity
      have h4 : (0 : ℝ) < Real.sqrt (((j - j₁ : ℕ) : ℝ) + 1) := by positivity
      field_simp
    exact hmul.trans (hmul2.trans (le_of_eq heq))
  have hB : c1 * c2 * ((2 * (j₁ : ℝ) + 1) * m2) ≤
      2 * (12 : ℝ) ^ j * boundTerm j r (j - j₁) := by
    have hmul : c1 * c2 * ((2 * (j₁ : ℝ) + 1) * m2) ≤
        ((12 : ℝ) ^ j₁ / (((j₁ : ℝ) + 1) * Real.sqrt ((j₁ : ℝ) + 1))) *
        ((12 : ℝ) ^ (j - j₁) /
          ((((j - j₁ : ℕ) : ℝ) + 1) * Real.sqrt (((j - j₁ : ℕ) : ℝ) + 1))) *
        ((2 * (j₁ : ℝ) + 1) * m2) :=
      mul_le_mul_of_nonneg_right hprod (by positivity)
    have hmul2 : ((12 : ℝ) ^ j₁ / (((j₁ : ℝ) + 1) * Real.sqrt ((j₁ : ℝ) + 1))) *
        ((12 : ℝ) ^ (j - j₁) /
          ((((j - j₁ : ℕ) : ℝ) + 1) * Real.sqrt (((j - j₁ : ℕ) : ℝ) + 1))) *
        ((2 * (j₁ : ℝ) + 1) * m2) ≤
        ((12 : ℝ) ^ j₁ / (((j₁ : ℝ) + 1) * Real.sqrt ((j₁ : ℝ) + 1))) *
        ((12 : ℝ) ^ (j - j₁) /
          ((((j - j₁ : ℕ) : ℝ) + 1) * Real.sqrt (((j - j₁ : ℕ) : ℝ) + 1))) *
        ((2 * ((j₁ : ℝ) + 1)) * m2) := by
      gcongr
      linarith
    have hsub : j - (j - j₁) = j₁ := by omega
    have heq : ((12 : ℝ) ^ j₁ / (((j₁ : ℝ) + 1) * Real.sqrt ((j₁ : ℝ) + 1))) *
        ((12 : ℝ) ^ (j - j₁) /
          ((((j - j₁ : ℕ) : ℝ) + 1) * Real.sqrt (((j - j₁ : ℕ) : ℝ) + 1))) *
        ((2 * ((j₁ : ℝ) + 1)) * m2) =
        2 * (12 : ℝ) ^ j * boundTerm j r (j - j₁) := by
      rw [hpow]
      dsimp only [boundTerm, rootVisit, m2]
      rw [hsub]
      have h1 : (0 : ℝ) < (j₁ : ℝ) + 1 := by positivity
      have h2 : (0 : ℝ) < Real.sqrt ((j₁ : ℝ) + 1) := by positivity
      have h3 : (0 : ℝ) < ((j - j₁ : ℕ) : ℝ) + 1 := by positivity
      have h4 : (0 : ℝ) < Real.sqrt (((j - j₁ : ℕ) : ℝ) + 1) := by positivity
      field_simp
    exact hmul.trans (hmul2.trans (le_of_eq heq))
  calc c1 * c2 * (m1 * (2 * ((j - j₁ : ℕ) : ℝ) + 1) +
        (2 * (j₁ : ℝ) + 1) * m2)
      = c1 * c2 * (m1 * (2 * ((j - j₁ : ℕ) : ℝ) + 1)) +
        c1 * c2 * ((2 * (j₁ : ℝ) + 1) * m2) := by ring
    _ ≤ 2 * (12 : ℝ) ^ j * boundTerm j r j₁ +
        2 * (12 : ℝ) ^ j * boundTerm j r (j - j₁) := add_le_add hA hB
    _ = 2 * (12 : ℝ) ^ j * (boundTerm j r j₁ + boundTerm j r (j - j₁)) := by ring

private lemma cornerCount_sum_le (j r : ℕ) (hr : 1 ≤ r) :
    ((∑ J : IncrementTreeWithEdges j, cornerCount r J.1 : ℕ) : ℝ) ≤
      80 * (12 : ℝ) ^ j * Real.sqrt (r : ℝ) / Real.sqrt ((j : ℝ) + 1) := by
  have hnat : (∑ J : IncrementTreeWithEdges j, cornerCount r J.1) ≤
      ∑ j₁ : Fin (j + 1),
        (Fintype.card (IncrementTreeWithEdges j₁.1) *
          Fintype.card (IncrementTreeWithEdges (j - j₁.1))) *
        (min (2 * j₁.1 + 1) (r + 1) * (2 * (j - j₁.1) + 1) +
          (2 * j₁.1 + 1) * min (2 * (j - j₁.1) + 1) (r + 1)) := by
    refine (sum_cornerCount_le j r).trans ?_
    apply Finset.sum_le_sum
    intro j₁ _
    exact Nat.mul_le_mul_left _ (fixedSet_le j r j₁.1 (Nat.le_of_lt_succ j₁.2))
  have hnatR : ((∑ J : IncrementTreeWithEdges j, cornerCount r J.1 : ℕ) : ℝ) ≤
      ∑ j₁ ∈ Finset.range (j + 1),
        (((Nat.card (IncrementTreeWithEdges j₁) *
          Nat.card (IncrementTreeWithEdges (j - j₁))) *
        (min (2 * j₁ + 1) (r + 1) * (2 * (j - j₁) + 1) +
          (2 * j₁ + 1) * min (2 * (j - j₁) + 1) (r + 1)) : ℕ) : ℝ) := by
    have hfin : ∑ j₁ : Fin (j + 1),
        (Fintype.card (IncrementTreeWithEdges j₁.1) *
          Fintype.card (IncrementTreeWithEdges (j - j₁.1))) *
        (min (2 * j₁.1 + 1) (r + 1) * (2 * (j - j₁.1) + 1) +
          (2 * j₁.1 + 1) * min (2 * (j - j₁.1) + 1) (r + 1)) =
        ∑ j₁ ∈ Finset.range (j + 1),
          (Fintype.card (IncrementTreeWithEdges j₁) *
            Fintype.card (IncrementTreeWithEdges (j - j₁))) *
          (min (2 * j₁ + 1) (r + 1) * (2 * (j - j₁) + 1) +
            (2 * j₁ + 1) * min (2 * (j - j₁) + 1) (r + 1)) :=
      Fin.sum_univ_eq_sum_range (fun i : ℕ =>
        (Fintype.card (IncrementTreeWithEdges i) *
          Fintype.card (IncrementTreeWithEdges (j - i))) *
        (min (2 * i + 1) (r + 1) * (2 * (j - i) + 1) +
          (2 * i + 1) * min (2 * (j - i) + 1) (r + 1))) (j + 1)
    rw [hfin] at hnat
    have h0 : ((∑ J : IncrementTreeWithEdges j, cornerCount r J.1 : ℕ) : ℝ) ≤
        ((∑ j₁ ∈ Finset.range (j + 1),
          ((Fintype.card (IncrementTreeWithEdges j₁) *
            Fintype.card (IncrementTreeWithEdges (j - j₁))) *
          (min (2 * j₁ + 1) (r + 1) * (2 * (j - j₁) + 1) +
            (2 * j₁ + 1) * min (2 * (j - j₁) + 1) (r + 1)) : ℕ)) : ℕ) := by
      exact_mod_cast hnat
    simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_add, Nat.cast_min,
      ← Nat.card_eq_fintype_card] at h0 ⊢
    exact h0
  refine hnatR.trans ?_
  calc ∑ j₁ ∈ Finset.range (j + 1),
        (((Nat.card (IncrementTreeWithEdges j₁) *
          Nat.card (IncrementTreeWithEdges (j - j₁))) *
        (min (2 * j₁ + 1) (r + 1) * (2 * (j - j₁) + 1) +
          (2 * j₁ + 1) * min (2 * (j - j₁) + 1) (r + 1)) : ℕ) : ℝ)
      ≤ ∑ j₁ ∈ Finset.range (j + 1),
          2 * (12 : ℝ) ^ j * (boundTerm j r j₁ + boundTerm j r (j - j₁)) := by
        apply Finset.sum_le_sum
        intro j₁ hj₁
        rw [Finset.mem_range] at hj₁
        exact term_cast_le j r j₁ (by omega)
    _ = 2 * (12 : ℝ) ^ j *
        (∑ j₁ ∈ Finset.range (j + 1), boundTerm j r j₁ +
          ∑ j₁ ∈ Finset.range (j + 1), boundTerm j r (j - j₁)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ = 4 * (12 : ℝ) ^ j *
        ∑ j₁ ∈ Finset.range (j + 1), boundTerm j r j₁ := by
        have hreflect : ∑ j₁ ∈ Finset.range (j + 1), boundTerm j r (j - j₁) =
            ∑ j₁ ∈ Finset.range (j + 1), boundTerm j r j₁ := by
          rw [← Finset.sum_range_reflect (fun i : ℕ => boundTerm j r i) (j + 1)]
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.mem_range] at hi
          have : j - i = (j + 1) - 1 - i := by omega
          rw [this]
        rw [hreflect]
        ring
    _ ≤ 4 * (12 : ℝ) ^ j *
        (20 * Real.sqrt (r : ℝ) / Real.sqrt ((j : ℝ) + 1)) := by
        gcongr
        exact T_bound j r hr
    _ = 80 * (12 : ℝ) ^ j * Real.sqrt (r : ℝ) / Real.sqrt ((j : ℝ) + 1) := by ring

private abbrev MarkedTree (n : ℕ) : Type :=
  IncrementTreeWithEdges n × Fin (2 * n + 1) × Fin (2 * n + 1)

private abbrev CornerTree (m : ℕ) : Type :=
  IncrementTreeWithEdges m × Fin (2 * m + 1)

private noncomputable def psiTerm (n r m : ℕ) (f : IncrementTree → ℕ → ℝ≥0∞)
    (T₀ : IncrementTreeWithEdges m) (J : IncrementTreeWithEdges (n - m)) (p : ℕ)
    (x : MarkedTree n) : ℝ≥0∞ := by
  classical
  exact if ∃ b : ℕ, IncrementTree.IsGraftAt x.1.1 T₀.1 J.1 p b x.2.1 x.2.2 ∧
      |(x.2.1 : ℤ) - b| ≤ r then f T₀.1 p else 0

private lemma sum_x_le (n r m : ℕ) (hmn : m ≤ n)
    (f : IncrementTree → ℕ → ℝ≥0∞)
    (T₀ : IncrementTreeWithEdges m) (J : IncrementTreeWithEdges (n - m)) (p : ℕ) :
    (∑ x : MarkedTree n, psiTerm n r m f T₀ J p x) ≤
      (cornerCount r J.1 : ℝ≥0∞) * f T₀.1 p := by
  classical
  have hnum : (graft T₀.1 p J.1).numNodes = n := by
    rw [IncrementTree.numNodes_graft T₀.1 p J.1]
    have h0 : T₀.1.numNodes = m := T₀.2
    have h1 : J.1.numNodes = n - m := J.2
    omega
  let Tstar : IncrementTreeWithEdges n := ⟨graft T₀.1 p J.1, hnum⟩
  dsimp only [psiTerm]
  -- sum over products
  dsimp only [MarkedTree]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  -- only the tree Tstar can appear in an IsGraftAt
  have hT : ∀ T ∈ (Finset.univ : Finset (IncrementTreeWithEdges n)), T ≠ Tstar →
      (∑ k : Fin (2 * n + 1), ∑ v : Fin (2 * n + 1),
        if ∃ b : ℕ, IncrementTree.IsGraftAt T.1 T₀.1 J.1 p b k v ∧
            |(k : ℤ) - b| ≤ r then f T₀.1 p else 0) = 0 := by
    intro T _ hne
    have hnot : ∀ k v : Fin (2 * n + 1),
        ¬ ∃ b : ℕ, IncrementTree.IsGraftAt T.1 T₀.1 J.1 p b k v ∧
            |(k : ℤ) - b| ≤ r := by
      intro k v hb
      rcases hb with ⟨b, hb⟩
      exact hne (Subtype.ext hb.1.eq_graft)
    simp [hnot]
  rw [Finset.sum_eq_single_of_mem Tstar (Finset.mem_univ _) hT]
  -- sum over k,v of if P then f else 0
  have hkv : (∑ k : Fin (2 * n + 1), ∑ v : Fin (2 * n + 1),
        if ∃ b : ℕ, IncrementTree.IsGraftAt (graft T₀.1 p J.1) T₀.1 J.1 p b k v ∧
            |(k : ℤ) - b| ≤ r then f T₀.1 p else 0) =
      ((pairSet n r m T₀ J p).card : ℝ≥0∞) * f T₀.1 p := by
    have hcard : ((pairSet n r m T₀ J p).card : ℝ≥0∞) =
        ∑ kv : Fin (2 * n + 1) × Fin (2 * n + 1),
          if ∃ b : ℕ, IncrementTree.IsGraftAt (graft T₀.1 p J.1) T₀.1 J.1 p b kv.1 kv.2 ∧
              |(kv.1 : ℤ) - b| ≤ r then (1 : ℝ≥0∞) else 0 := by
      rw [pairSet, Finset.card_filter]
      norm_cast
    have hprod : (∑ k : Fin (2 * n + 1), ∑ v : Fin (2 * n + 1),
        if ∃ b : ℕ, IncrementTree.IsGraftAt (graft T₀.1 p J.1) T₀.1 J.1 p b k v ∧
            |(k : ℤ) - b| ≤ r then f T₀.1 p else 0) =
        ∑ kv : Fin (2 * n + 1) × Fin (2 * n + 1),
          if ∃ b : ℕ, IncrementTree.IsGraftAt (graft T₀.1 p J.1) T₀.1 J.1 p b kv.1 kv.2 ∧
              |(kv.1 : ℤ) - b| ≤ r then f T₀.1 p else 0 :=
      (Fintype.sum_prod_type (fun kv : Fin (2 * n + 1) × Fin (2 * n + 1) =>
        if ∃ b : ℕ, IncrementTree.IsGraftAt (graft T₀.1 p J.1) T₀.1 J.1 p b kv.1 kv.2 ∧
            |(kv.1 : ℤ) - b| ≤ r then f T₀.1 p else 0)).symm
    rw [hprod, hcard, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro kv _
    by_cases h : ∃ b : ℕ, IncrementTree.IsGraftAt (graft T₀.1 p J.1) T₀.1 J.1 p b kv.1 kv.2 ∧
        |(kv.1 : ℤ) - b| ≤ r
    · simp [h]
    · simp [h]
  rw [hkv]
  have hle : ((pairSet n r m T₀ J p).card : ℝ≥0∞) ≤
      (cornerCount r J.1 : ℝ≥0∞) := by
    exact_mod_cast pairSet_card_le n r m T₀ J p
  exact mul_le_mul_left hle (f T₀.1 p)

private noncomputable def decompSum (n r : ℕ) (f : IncrementTree → ℕ → ℝ≥0∞)
    (x : MarkedTree n) : ℝ≥0∞ :=
  ∑ m ∈ Finset.range (n + 1),
    ∑ T₀ : IncrementTreeWithEdges m,
      ∑ J : IncrementTreeWithEdges (n - m),
        ∑ p ∈ Finset.range (2 * m + 1), psiTerm n r m f T₀ J p x

private noncomputable def meanAt (m : ℕ) (f : IncrementTree → ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ y : CornerTree m, f y.1.1 y.2 ∂(uniformLaw (CornerTree m))

private lemma sum_prod2 (m : ℕ) (f : IncrementTree → ℕ → ℝ≥0∞) :
    (∑ T₀ : IncrementTreeWithEdges m, ∑ p ∈ Finset.range (2 * m + 1), f T₀.1 p) =
      (Fintype.card (CornerTree m) : ℝ≥0∞) * meanAt m f := by
  have hI : meanAt m f =
      (∑ y : CornerTree m, f y.1.1 y.2) /
        (Fintype.card (CornerTree m) : ℝ≥0∞) := by
    dsimp only [meanAt]
    exact lintegral_uniformLaw (fun y : CornerTree m => f y.1.1 y.2)
  rw [hI]
  have hcard_ne0 : (Fintype.card (CornerTree m) : ℝ≥0∞) ≠ 0 := by simp
  have hcard_netop : (Fintype.card (CornerTree m) : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
  rw [ENNReal.mul_div_cancel hcard_ne0 hcard_netop]
  dsimp only [CornerTree]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro T₀ _
  exact (Fin.sum_univ_eq_sum_range (fun p : ℕ => f T₀.1 p) (2 * m + 1)).symm

private lemma sum_psi_le (n r : ℕ)
    (f : IncrementTree → ℕ → ℝ≥0∞) :
    (∑ x : MarkedTree n, decompSum n r f x) ≤
      ∑ m ∈ Finset.range (n + 1),
        (∑ J : IncrementTreeWithEdges (n - m), (cornerCount r J.1 : ℝ≥0∞)) *
          (Fintype.card (CornerTree m) : ℝ≥0∞) * meanAt m f := by
  have hswap : (∑ x : MarkedTree n, decompSum n r f x) =
      ∑ m ∈ Finset.range (n + 1),
        ∑ T₀ : IncrementTreeWithEdges m,
          ∑ J : IncrementTreeWithEdges (n - m),
            ∑ p ∈ Finset.range (2 * m + 1),
              ∑ x : MarkedTree n, psiTerm n r m f T₀ J p x := by
    dsimp only [decompSum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro m _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro T₀ _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro J _
    rw [Finset.sum_comm]
  rw [hswap]
  have hbound : (∑ m ∈ Finset.range (n + 1),
        ∑ T₀ : IncrementTreeWithEdges m,
          ∑ J : IncrementTreeWithEdges (n - m),
            ∑ p ∈ Finset.range (2 * m + 1),
              ∑ x : MarkedTree n, psiTerm n r m f T₀ J p x) ≤
      ∑ m ∈ Finset.range (n + 1),
        ∑ T₀ : IncrementTreeWithEdges m,
          ∑ J : IncrementTreeWithEdges (n - m),
            ∑ p ∈ Finset.range (2 * m + 1),
              (cornerCount r J.1 : ℝ≥0∞) * f T₀.1 p := by
    apply Finset.sum_le_sum
    intro m hm
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    apply Finset.sum_le_sum
    intro T₀ _
    apply Finset.sum_le_sum
    intro J _
    apply Finset.sum_le_sum
    intro p _
    exact sum_x_le n r m hmn f T₀ J p
  refine hbound.trans ?_
  apply Finset.sum_le_sum
  intro m _
  -- rearrange inner sums
  have hinner : (∑ T₀ : IncrementTreeWithEdges m,
        ∑ J : IncrementTreeWithEdges (n - m),
          ∑ p ∈ Finset.range (2 * m + 1),
            (cornerCount r J.1 : ℝ≥0∞) * f T₀.1 p) =
      (∑ J : IncrementTreeWithEdges (n - m), (cornerCount r J.1 : ℝ≥0∞)) *
        (∑ T₀ : IncrementTreeWithEdges m,
          ∑ p ∈ Finset.range (2 * m + 1), f T₀.1 p) := by
    have hstep1 : ∀ T₀ : IncrementTreeWithEdges m,
        (∑ J : IncrementTreeWithEdges (n - m),
          ∑ p ∈ Finset.range (2 * m + 1),
            (cornerCount r J.1 : ℝ≥0∞) * f T₀.1 p) =
        (∑ J : IncrementTreeWithEdges (n - m), (cornerCount r J.1 : ℝ≥0∞)) *
          (∑ p ∈ Finset.range (2 * m + 1), f T₀.1 p) := by
      intro T₀
      calc (∑ J : IncrementTreeWithEdges (n - m),
            ∑ p ∈ Finset.range (2 * m + 1),
              (cornerCount r J.1 : ℝ≥0∞) * f T₀.1 p)
          = ∑ J : IncrementTreeWithEdges (n - m),
              (cornerCount r J.1 : ℝ≥0∞) *
                (∑ p ∈ Finset.range (2 * m + 1), f T₀.1 p) := by
              apply Finset.sum_congr rfl; intro J _; rw [Finset.mul_sum]
        _ = (∑ J : IncrementTreeWithEdges (n - m), (cornerCount r J.1 : ℝ≥0∞)) *
              (∑ p ∈ Finset.range (2 * m + 1), f T₀.1 p) := by
              rw [Finset.sum_mul]
    calc (∑ T₀ : IncrementTreeWithEdges m,
            ∑ J : IncrementTreeWithEdges (n - m),
              ∑ p ∈ Finset.range (2 * m + 1),
                (cornerCount r J.1 : ℝ≥0∞) * f T₀.1 p)
        = ∑ T₀ : IncrementTreeWithEdges m,
            (∑ J : IncrementTreeWithEdges (n - m), (cornerCount r J.1 : ℝ≥0∞)) *
              (∑ p ∈ Finset.range (2 * m + 1), f T₀.1 p) := by
            apply Finset.sum_congr rfl; intro T₀ _; exact hstep1 T₀
      _ = (∑ J : IncrementTreeWithEdges (n - m), (cornerCount r J.1 : ℝ≥0∞)) *
            (∑ T₀ : IncrementTreeWithEdges m,
              ∑ p ∈ Finset.range (2 * m + 1), f T₀.1 p) := by
            rw [Finset.mul_sum]
  rw [hinner, sum_prod2 m f]
  have hcard_eq : (Fintype.card (CornerTree m) : ℝ≥0∞) =
      ((Fintype.card (IncrementTreeWithEdges m) * (2 * m + 1) : ℕ) : ℝ≥0∞) := by
    dsimp only [CornerTree]
    rw [Fintype.card_prod, Fintype.card_fin]
  rw [hcard_eq]
  exact le_of_eq (mul_assoc _ _ _).symm

private lemma card_mul_le (m : ℕ) :
    (Nat.card (IncrementTreeWithEdges m) : ℝ) * ((2 * m + 1 : ℕ) : ℝ) ≤
      2 * (12 : ℝ) ^ m / Real.sqrt ((m : ℝ) + 1) := by
  have h := card_le m
  have h2 : ((2 * m + 1 : ℕ) : ℝ) ≤ 2 * ((m : ℝ) + 1) := by push_cast; linarith
  have hmul : (Nat.card (IncrementTreeWithEdges m) : ℝ) * ((2 * m + 1 : ℕ) : ℝ) ≤
      (12 : ℝ) ^ m / (((m : ℝ) + 1) * Real.sqrt ((m : ℝ) + 1)) *
        (2 * ((m : ℝ) + 1)) := by
    calc (Nat.card (IncrementTreeWithEdges m) : ℝ) * ((2 * m + 1 : ℕ) : ℝ)
        ≤ (Nat.card (IncrementTreeWithEdges m) : ℝ) * (2 * ((m : ℝ) + 1)) := by gcongr
      _ ≤ ((12 : ℝ) ^ m / (((m : ℝ) + 1) * Real.sqrt ((m : ℝ) + 1))) *
            (2 * ((m : ℝ) + 1)) := by
          exact mul_le_mul_of_nonneg_right h (by positivity)
  refine hmul.trans (le_of_eq ?_)
  have hp : (0 : ℝ) < ((m : ℝ) + 1) := by positivity
  have hsq : (0 : ℝ) < Real.sqrt ((m : ℝ) + 1) := by positivity
  field_simp

private lemma card_sq_ge (n : ℕ) :
    2 * (12 : ℝ) ^ n * (n : ℝ) ^ 2 /
        (((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1)) ≤
      (Nat.card (IncrementTreeWithEdges n) : ℝ) * (((2 * n + 1 : ℕ) : ℝ) ^ 2) := by
  have h := card_ge n
  have h2 : ((2 * n + 1 : ℕ) : ℝ) ^ 2 ≥ 4 * (n : ℝ) ^ 2 := by
    have hge : ((2 * n + 1 : ℕ) : ℝ) ≥ 2 * (n : ℝ) := by push_cast; linarith
    nlinarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
  have hleft : 2 * (12 : ℝ) ^ n * (n : ℝ) ^ 2 /
        (((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1)) =
      ((1 / 2 : ℝ) * ((12 : ℝ) ^ n / (((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1)))) *
        (4 * (n : ℝ) ^ 2) := by
    have hp : (0 : ℝ) < ((n : ℝ) + 1) := by positivity
    have hsq : (0 : ℝ) < Real.sqrt ((n : ℝ) + 1) := by positivity
    field_simp
    ring
  rw [hleft]
  exact mul_le_mul h h2 (by positivity) (by positivity)

private lemma ratio (n : ℕ) (hn : 1 ≤ n) :
    ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) ≤
      3 * ((n : ℝ) * Real.sqrt (n : ℝ)) := by
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpos_n : 0 < (n : ℝ) := by positivity
  have hpos_n1 : 0 < (n : ℝ) + 1 := by positivity
  have hsq_n : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
  have hsq_n1 : Real.sqrt ((n : ℝ) + 1) ^ 2 = (n : ℝ) + 1 :=
    Real.sq_sqrt (by positivity)
  have hcube : ((n : ℝ) + 1) ^ 3 ≤ 9 * (n : ℝ) ^ 3 := by
    nlinarith [show (0 : ℝ) ≤ (n : ℝ) by positivity,
      show (0 : ℝ) ≤ (n : ℝ) ^ 2 by positivity]
  have hle_sq : (((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1)) ^ 2 ≤
      (3 * ((n : ℝ) * Real.sqrt (n : ℝ))) ^ 2 := by
    calc (((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1)) ^ 2
        = ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) := by rw [mul_pow, hsq_n1]
      _ = ((n : ℝ) + 1) ^ 3 := by ring
      _ ≤ 9 * (n : ℝ) ^ 3 := hcube
      _ = 9 * (n : ℝ) ^ 2 * (n : ℝ) := by ring
      _ = (3 * ((n : ℝ) * Real.sqrt (n : ℝ))) ^ 2 := by
          rw [mul_pow, mul_pow, hsq_n]; ring
  have hleft_nonneg : 0 ≤ ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) := by positivity
  have hright_nonneg : 0 ≤ 3 * ((n : ℝ) * Real.sqrt (n : ℝ)) := by positivity
  have habs := sq_le_sq.mp hle_sq
  rwa [abs_of_nonneg hleft_nonneg, abs_of_nonneg hright_nonneg] at habs

private lemma core_le (n r m : ℕ) (hn : 1 ≤ n) (hr : 1 ≤ r) (hmn : m ≤ n) :
    160 * (12 : ℝ) ^ n * Real.sqrt (r : ℝ) /
        (Real.sqrt (((n - m : ℕ) : ℝ) + 1) * Real.sqrt ((m : ℝ) + 1)) ≤
      (2 * (12 : ℝ) ^ n * (n : ℝ) ^ 2 /
          (((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1))) *
        (240 * Real.sqrt ((r : ℝ) / (n : ℝ))) *
        (1 / Real.sqrt (((m : ℝ) + 1) * ((n : ℝ) - (m : ℝ) + 1))) := by
  have hden_eq : Real.sqrt (((m : ℝ) + 1) * ((n : ℝ) - (m : ℝ) + 1)) =
      Real.sqrt (((n - m : ℕ) : ℝ) + 1) * Real.sqrt ((m : ℝ) + 1) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    have hcast : (n : ℝ) = ((n - m : ℕ) : ℝ) + (m : ℝ) := by
      rw [← Nat.cast_add, Nat.sub_add_cancel hmn]
    rw [hcast]
    ring
  rw [hden_eq, Real.sqrt_div (by positivity : (0 : ℝ) ≤ (r : ℝ))]
  have hA : (0 : ℝ) < Real.sqrt (((n - m : ℕ) : ℝ) + 1) := by positivity
  have hB : (0 : ℝ) < Real.sqrt ((m : ℝ) + 1) := by positivity
  have hN : (0 : ℝ) < Real.sqrt (n : ℝ) := by positivity
  have hN1 : (0 : ℝ) < ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) := by positivity
  have hN1s : (0 : ℝ) < Real.sqrt ((n : ℝ) + 1) := by positivity
  have h12 : (0 : ℝ) < (12 : ℝ) ^ n := by positivity
  have hposr : (0 : ℝ) ≤ Real.sqrt (r : ℝ) := Real.sqrt_nonneg _
  have hratio := ratio n hn
  have hsq_n : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
  field_simp
  nlinarith [hratio, hsq_n, mul_nonneg hposr (le_of_lt hA)]

private lemma real_final (n r m : ℕ) (hn : 1 ≤ n) (hr : 1 ≤ r) (hmn : m ≤ n) :
    ((∑ J : IncrementTreeWithEdges (n - m), cornerCount r J.1 : ℕ) : ℝ) *
      (Nat.card (IncrementTreeWithEdges m) : ℝ) *
      ((2 * m + 1 : ℕ) : ℝ) ≤
    (Nat.card (IncrementTreeWithEdges n) : ℝ) * (((2 * n + 1 : ℕ) : ℝ) ^ 2) *
      (240 * Real.sqrt ((r : ℝ) / (n : ℝ))) *
      (1 / Real.sqrt (((m : ℝ) + 1) * ((n : ℝ) - (m : ℝ) + 1))) := by
  have hS := cornerCount_sum_le (n - m) r hr
  have hcm := card_mul_le m
  have hcn := card_sq_ge n
  have hcore := core_le n r m hn hr hmn
  have hleft : ((∑ J : IncrementTreeWithEdges (n - m), cornerCount r J.1 : ℕ) : ℝ) *
      (Nat.card (IncrementTreeWithEdges m) : ℝ) *
      ((2 * m + 1 : ℕ) : ℝ) ≤
      160 * (12 : ℝ) ^ n * Real.sqrt (r : ℝ) /
        (Real.sqrt (((n - m : ℕ) : ℝ) + 1) * Real.sqrt ((m : ℝ) + 1)) := by
    have hpow : (12 : ℝ) ^ n = (12 : ℝ) ^ (n - m) * (12 : ℝ) ^ m := by
      rw [← pow_add, Nat.sub_add_cancel hmn]
    have hcomb : ((∑ J : IncrementTreeWithEdges (n - m), cornerCount r J.1 : ℕ) : ℝ) *
        (Nat.card (IncrementTreeWithEdges m) : ℝ) *
        ((2 * m + 1 : ℕ) : ℝ) =
        ((∑ J : IncrementTreeWithEdges (n - m), cornerCount r J.1 : ℕ) : ℝ) *
          ((Nat.card (IncrementTreeWithEdges m) : ℝ) * ((2 * m + 1 : ℕ) : ℝ)) := by ring
    rw [hcomb]
    calc _ ≤ (80 * (12 : ℝ) ^ (n - m) * Real.sqrt (r : ℝ) /
            Real.sqrt (((n - m : ℕ) : ℝ) + 1)) *
          (2 * (12 : ℝ) ^ m / Real.sqrt ((m : ℝ) + 1)) :=
          mul_le_mul hS hcm (by positivity) (by positivity)
      _ = 160 * (12 : ℝ) ^ n * Real.sqrt (r : ℝ) /
            (Real.sqrt (((n - m : ℕ) : ℝ) + 1) * Real.sqrt ((m : ℝ) + 1)) := by
          rw [hpow]
          have hpos1 : (0 : ℝ) < Real.sqrt (((n - m : ℕ) : ℝ) + 1) := by positivity
          have hpos2 : (0 : ℝ) < Real.sqrt ((m : ℝ) + 1) := by positivity
          field_simp
          ring
  have hstep2 : (2 * (12 : ℝ) ^ n * (n : ℝ) ^ 2 /
          (((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1))) *
        (240 * Real.sqrt ((r : ℝ) / (n : ℝ))) *
        (1 / Real.sqrt (((m : ℝ) + 1) * ((n : ℝ) - (m : ℝ) + 1))) ≤
      (Nat.card (IncrementTreeWithEdges n) : ℝ) * (((2 * n + 1 : ℕ) : ℝ) ^ 2) *
        (240 * Real.sqrt ((r : ℝ) / (n : ℝ))) *
        (1 / Real.sqrt (((m : ℝ) + 1) * ((n : ℝ) - (m : ℝ) + 1))) := by
    have hnonneg : 0 ≤ (240 * Real.sqrt ((r : ℝ) / (n : ℝ))) *
        (1 / Real.sqrt (((m : ℝ) + 1) * ((n : ℝ) - (m : ℝ) + 1))) := by positivity
    calc (2 * (12 : ℝ) ^ n * (n : ℝ) ^ 2 /
          (((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1))) *
        (240 * Real.sqrt ((r : ℝ) / (n : ℝ))) *
        (1 / Real.sqrt (((m : ℝ) + 1) * ((n : ℝ) - (m : ℝ) + 1)))
        = (2 * (12 : ℝ) ^ n * (n : ℝ) ^ 2 /
            (((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1))) *
            ((240 * Real.sqrt ((r : ℝ) / (n : ℝ))) *
              (1 / Real.sqrt (((m : ℝ) + 1) * ((n : ℝ) - (m : ℝ) + 1)))) := by ring
      _ ≤ ((Nat.card (IncrementTreeWithEdges n) : ℝ) * (((2 * n + 1 : ℕ) : ℝ) ^ 2)) *
            ((240 * Real.sqrt ((r : ℝ) / (n : ℝ))) *
              (1 / Real.sqrt (((m : ℝ) + 1) * ((n : ℝ) - (m : ℝ) + 1)))) := by
          apply mul_le_mul_of_nonneg_right hcn hnonneg
      _ = (Nat.card (IncrementTreeWithEdges n) : ℝ) * (((2 * n + 1 : ℕ) : ℝ) ^ 2) *
          (240 * Real.sqrt ((r : ℝ) / (n : ℝ))) *
          (1 / Real.sqrt (((m : ℝ) + 1) * ((n : ℝ) - (m : ℝ) + 1))) := by ring
  exact (hleft.trans hcore).trans hstep2

private lemma Phi_le_Psi (n r : ℕ) (f : IncrementTree → ℕ → ℝ≥0∞)
    (x : MarkedTree n) :
    (⨆ (T₀ : IncrementTree) (J : IncrementTree) (p : ℕ) (b : ℕ)
      (_ : IncrementTree.IsGraftAt x.1.1 T₀ J p b x.2.1 x.2.2 ∧
        |(x.2.1 : ℤ) - b| ≤ r), f T₀ p) ≤ decompSum n r f x := by
  dsimp only [decompSum]
  apply iSup_le
  intro T₀
  apply iSup_le
  intro J
  apply iSup_le
  intro p
  apply iSup_le
  intro b
  apply iSup_le
  intro h
  have hle : p ≤ 2 * T₀.numNodes := h.1.le
  have hgraft : x.1.1 = graft T₀ p J := h.1.eq_graft
  have hnum : x.1.1.numNodes = T₀.numNodes + J.numNodes := by
    rw [hgraft, IncrementTree.numNodes_graft T₀ p J]
  have hxnum : x.1.1.numNodes = n := x.1.2
  let m := T₀.numNodes
  have hmn : m ≤ n := by omega
  have hJnum : J.numNodes = n - m := by omega
  have hpm : p < 2 * m + 1 := by omega
  let T₀' : IncrementTreeWithEdges m := ⟨T₀, rfl⟩
  let J' : IncrementTreeWithEdges (n - m) := ⟨J, hJnum⟩
  have hmem_m : m ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  have hterm : psiTerm n r m f T₀' J' p x = f T₀ p := by
    dsimp only [psiTerm]
    exact ite_eq_left ⟨b, h⟩
  have hsingle : f T₀ p ≤
      ∑ T' : IncrementTreeWithEdges m,
        ∑ J'' : IncrementTreeWithEdges (n - m),
          ∑ p' ∈ Finset.range (2 * m + 1), psiTerm n r m f T' J'' p' x := by
    calc f T₀ p = psiTerm n r m f T₀' J' p x := hterm.symm
      _ ≤ ∑ p' ∈ Finset.range (2 * m + 1), psiTerm n r m f T₀' J' p' x :=
          Finset.single_le_sum (f := fun p' => psiTerm n r m f T₀' J' p' x)
            (fun _ _ => zero_le) (Finset.mem_range.mpr hpm)
      _ ≤ ∑ J'' : IncrementTreeWithEdges (n - m),
            ∑ p' ∈ Finset.range (2 * m + 1), psiTerm n r m f T₀' J'' p' x :=
          Finset.single_le_sum
            (f := fun J'' => ∑ p' ∈ Finset.range (2 * m + 1),
              psiTerm n r m f T₀' J'' p' x)
            (fun _ _ => zero_le) (Finset.mem_univ J')
      _ ≤ ∑ T' : IncrementTreeWithEdges m,
            ∑ J'' : IncrementTreeWithEdges (n - m),
              ∑ p' ∈ Finset.range (2 * m + 1), psiTerm n r m f T' J'' p' x :=
          Finset.single_le_sum (f := fun T' : IncrementTreeWithEdges m =>
            ∑ J'' : IncrementTreeWithEdges (n - m),
              ∑ p' ∈ Finset.range (2 * m + 1), psiTerm n r m f T' J'' p' x)
            (fun _ _ => zero_le) (Finset.mem_univ T₀')
  have houter : (∑ T' : IncrementTreeWithEdges m,
        ∑ J'' : IncrementTreeWithEdges (n - m),
          ∑ p' ∈ Finset.range (2 * m + 1), psiTerm n r m f T' J'' p' x) ≤
      ∑ m' ∈ Finset.range (n + 1),
        ∑ T' : IncrementTreeWithEdges m',
          ∑ J'' : IncrementTreeWithEdges (n - m'),
            ∑ p' ∈ Finset.range (2 * m' + 1), psiTerm n r m' f T' J'' p' x :=
    Finset.single_le_sum (f := fun m' : ℕ =>
      ∑ T' : IncrementTreeWithEdges m',
        ∑ J'' : IncrementTreeWithEdges (n - m'),
          ∑ p' ∈ Finset.range (2 * m' + 1), psiTerm n r m' f T' J'' p' x)
      (fun _ _ => zero_le) hmem_m
  exact hsingle.trans houter

private lemma card_prod2_eq (m : ℕ) :
    (Fintype.card (CornerTree m) : ℝ≥0∞) =
      ((Nat.card (IncrementTreeWithEdges m) * (2 * m + 1) : ℕ) : ℝ≥0∞) := by
  dsimp only [CornerTree]
  rw [Fintype.card_prod, Fintype.card_fin, ← Nat.card_eq_fintype_card]

private lemma card_prod_n (n : ℕ) :
    (Fintype.card (MarkedTree n) : ℝ≥0∞) =
      ((Nat.card (IncrementTreeWithEdges n) * (2 * n + 1) ^ 2 : ℕ) : ℝ≥0∞) := by
  dsimp only [MarkedTree]
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
    ← Nat.card_eq_fintype_card]
  congr 1
  ring

private lemma term_ennreal_le (n r m : ℕ) (hn : 1 ≤ n) (hr : 1 ≤ r) (hmn : m ≤ n)
    (f : IncrementTree → ℕ → ℝ≥0∞) :
    (∑ J : IncrementTreeWithEdges (n - m), (cornerCount r J.1 : ℝ≥0∞)) *
        ((Nat.card (IncrementTreeWithEdges m) * (2 * m + 1) : ℕ) : ℝ≥0∞) *
        meanAt m f ≤
      (ENNReal.ofReal (240 * Real.sqrt ((r : ℝ) / (n : ℝ))) *
        ENNReal.ofReal (1 / Real.sqrt (((m : ℝ) + 1) * ((n : ℝ) - (m : ℝ) + 1))) *
        ((Nat.card (IncrementTreeWithEdges n) * (2 * n + 1) ^ 2 : ℕ) : ℝ≥0∞)) *
        meanAt m f := by
  have hreal := real_final n r m hn hr hmn
  have hreal' : (((∑ J : IncrementTreeWithEdges (n - m), cornerCount r J.1 : ℕ) *
        Nat.card (IncrementTreeWithEdges m) * (2 * m + 1) : ℕ) : ℝ) ≤
      ((Nat.card (IncrementTreeWithEdges n) * (2 * n + 1) ^ 2 : ℕ) : ℝ) *
        (240 * Real.sqrt ((r : ℝ) / (n : ℝ))) *
        (1 / Real.sqrt (((m : ℝ) + 1) * ((n : ℝ) - (m : ℝ) + 1))) := by
    simpa only [Nat.cast_mul, Nat.cast_pow] using hreal
  have hle : (((∑ J : IncrementTreeWithEdges (n - m), cornerCount r J.1 : ℕ) *
        Nat.card (IncrementTreeWithEdges m) * (2 * m + 1) : ℕ) : ℝ≥0∞) ≤
      ENNReal.ofReal (((Nat.card (IncrementTreeWithEdges n) * (2 * n + 1) ^ 2 : ℕ) : ℝ) *
        (240 * Real.sqrt ((r : ℝ) / (n : ℝ))) *
        (1 / Real.sqrt (((m : ℝ) + 1) * ((n : ℝ) - (m : ℝ) + 1)))) := by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hreal'
  have hL : (((∑ J : IncrementTreeWithEdges (n - m), cornerCount r J.1 : ℕ) *
        Nat.card (IncrementTreeWithEdges m) * (2 * m + 1) : ℕ) : ℝ≥0∞) =
      (∑ J : IncrementTreeWithEdges (n - m), (cornerCount r J.1 : ℝ≥0∞)) *
        ((Nat.card (IncrementTreeWithEdges m) * (2 * m + 1) : ℕ) : ℝ≥0∞) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sum, Nat.cast_mul]
    ring
  have hR : ENNReal.ofReal (((Nat.card (IncrementTreeWithEdges n) * (2 * n + 1) ^ 2 : ℕ) : ℝ) *
        (240 * Real.sqrt ((r : ℝ) / (n : ℝ))) *
        (1 / Real.sqrt (((m : ℝ) + 1) * ((n : ℝ) - (m : ℝ) + 1)))) =
      ENNReal.ofReal (240 * Real.sqrt ((r : ℝ) / (n : ℝ))) *
        ENNReal.ofReal (1 / Real.sqrt (((m : ℝ) + 1) * ((n : ℝ) - (m : ℝ) + 1))) *
        ((Nat.card (IncrementTreeWithEdges n) * (2 * n + 1) ^ 2 : ℕ) : ℝ≥0∞) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_natCast]
    ring
  rw [hL, hR] at hle
  exact mul_le_mul_left hle (meanAt m f)

/-- **Law of the tree without a grafted part.** Take a uniform tree with `n` edges and two
independent uniform corners `k` and `v`, and decompose it as a tree `T₀` with a tree grafted at the
corner `p`, whose root is visited at a corner `b` between `k` and `v`. On the event that `b` is at
distance at most `r` from `k`, and whatever decomposition is chosen, the mean of `f T₀ p` is at most
a constant times `√(r / n)` times the sum over `m ≤ n` of the means of `f` for a uniform tree with
`m` edges and a uniform corner, with the weights `1 / √((m + 1) (n - m + 1))`. -/
theorem exists_lintegral_iSup_isGraftAt_le :
    ∃ C : ℝ, ∀ n r : ℕ, 1 ≤ n → 1 ≤ r → ∀ f : IncrementTree → ℕ → ℝ≥0∞,
      ∫⁻ x, (⨆ (T₀ : IncrementTree) (J : IncrementTree) (p : ℕ) (b : ℕ)
          (_ : IncrementTree.IsGraftAt x.1.1 T₀ J p b x.2.1 x.2.2 ∧
            |(x.2.1 : ℤ) - b| ≤ r), f T₀ p)
          ∂(uniformLaw
            (IncrementTreeWithEdges n × Fin (2 * n + 1) × Fin (2 * n + 1)) :
            Measure (IncrementTreeWithEdges n × Fin (2 * n + 1) × Fin (2 * n + 1))) ≤
        ENNReal.ofReal (C * √((r : ℝ) / n)) *
          ∑ m ∈ Finset.range (n + 1),
            ENNReal.ofReal (1 / √(((m : ℝ) + 1) * ((n : ℝ) - m + 1))) *
              ∫⁻ y, f y.1.1 y.2
                ∂(uniformLaw (IncrementTreeWithEdges m × Fin (2 * m + 1)) :
                  Measure (IncrementTreeWithEdges m × Fin (2 * m + 1))) := by
  refine ⟨240, ?_⟩
  intro n r hn hr f
  classical
  let Φ : MarkedTree n → ℝ≥0∞ := fun x =>
    ⨆ (T₀ : IncrementTree) (J : IncrementTree) (p : ℕ) (b : ℕ)
      (_ : IncrementTree.IsGraftAt x.1.1 T₀ J p b x.2.1 x.2.2 ∧
        |(x.2.1 : ℤ) - b| ≤ r),
      f T₀ p
  change (∫⁻ x, Φ x ∂(uniformLaw (MarkedTree n) : Measure (MarkedTree n))) ≤
    ENNReal.ofReal (240 * Real.sqrt ((r : ℝ) / (n : ℝ))) *
      ∑ m ∈ Finset.range (n + 1),
        ENNReal.ofReal (1 / Real.sqrt (((m : ℝ) + 1) * ((n : ℝ) - (m : ℝ) + 1))) *
          meanAt m f
  rw [lintegral_uniformLaw Φ]
  have hcard_ne0 : (Fintype.card (MarkedTree n) : ℝ≥0∞) ≠ 0 := by
    rw [card_prod_n]
    simp
  have hcard_netop : (Fintype.card (MarkedTree n) : ℝ≥0∞) ≠ ∞ := by
    rw [card_prod_n]
    exact ENNReal.coe_ne_top
  rw [ENNReal.div_le_iff hcard_ne0 hcard_netop]
  have hsum_phi : (∑ x : MarkedTree n, Φ x) ≤ ∑ x : MarkedTree n, decompSum n r f x :=
    Finset.sum_le_sum fun x _ => Phi_le_Psi n r f x
  have hsum_psi := sum_psi_le n r f
  rw [card_prod_n]
  have hsum_bound : (∑ m ∈ Finset.range (n + 1),
        (∑ J : IncrementTreeWithEdges (n - m), (cornerCount r J.1 : ℝ≥0∞)) *
          (Fintype.card (CornerTree m) : ℝ≥0∞) * meanAt m f) ≤
      (ENNReal.ofReal (240 * Real.sqrt ((r : ℝ) / (n : ℝ))) *
        ∑ m ∈ Finset.range (n + 1),
          ENNReal.ofReal (1 / Real.sqrt (((m : ℝ) + 1) * ((n : ℝ) - (m : ℝ) + 1))) *
            meanAt m f) *
        ((Nat.card (IncrementTreeWithEdges n) * (2 * n + 1) ^ 2 : ℕ) : ℝ≥0∞) := by
    calc ∑ m ∈ Finset.range (n + 1),
          (∑ J : IncrementTreeWithEdges (n - m), (cornerCount r J.1 : ℝ≥0∞)) *
            (Fintype.card (CornerTree m) : ℝ≥0∞) * meanAt m f
        ≤ ∑ m ∈ Finset.range (n + 1),
            (ENNReal.ofReal (240 * Real.sqrt ((r : ℝ) / (n : ℝ))) *
              ENNReal.ofReal (1 / Real.sqrt (((m : ℝ) + 1) * ((n : ℝ) - (m : ℝ) + 1))) *
              ((Nat.card (IncrementTreeWithEdges n) * (2 * n + 1) ^ 2 : ℕ) : ℝ≥0∞)) *
              meanAt m f := by
          apply Finset.sum_le_sum
          intro m hm
          rw [card_prod2_eq m]
          have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          exact term_ennreal_le n r m hn hr hmn f
      _ = (ENNReal.ofReal (240 * Real.sqrt ((r : ℝ) / (n : ℝ))) *
            ∑ m ∈ Finset.range (n + 1),
              ENNReal.ofReal (1 / Real.sqrt (((m : ℝ) + 1) * ((n : ℝ) - (m : ℝ) + 1))) *
                meanAt m f) *
            ((Nat.card (IncrementTreeWithEdges n) * (2 * n + 1) ^ 2 : ℕ) : ℝ≥0∞) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro m _
          ring
  exact hsum_phi.trans (hsum_psi.trans hsum_bound)

end

end BrownianMap

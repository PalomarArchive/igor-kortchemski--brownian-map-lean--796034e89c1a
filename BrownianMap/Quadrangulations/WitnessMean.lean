/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Quadrangulations.WitnessCount
public import BrownianMap.Quadrangulations.UniformIncrementTree
public import BrownianMap.Quadrangulations.ForestSize
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt

/-!
# The expected number of witnesses of a common increase time

The first moment of the number of witnesses of an increment tree, uniformly distributed among the
trees with `n` edges, is bounded by the safe-line estimate and the oscillation estimate. With a
mesh `ξ √n` and an oscillation scale `ξ ^ (5 / 12) * n ^ (1 / 4)`, where `ξ` is small, witnesses
are rare.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal Classical

namespace BrownianMap.IncrementTree

private lemma harmonic_nonneg (i : ℕ) : 0 ≤ SpineChain.harmonic i := by
  unfold SpineChain.harmonic
  positivity

private lemma harmonic_pos {i : ℕ} (hi : 1 ≤ i) : 0 < SpineChain.harmonic i := by
  unfold SpineChain.harmonic
  have hi' : (0 : ℝ) < (i : ℝ) := by exact_mod_cast hi
  positivity

private lemma posProb_nonneg (i : ℕ) : 0 ≤ SpineChain.posProb i := by
  unfold SpineChain.posProb
  positivity

private lemma harmonic_le (i : ℕ) (hi : 1 ≤ i) :
    SpineChain.harmonic i ≤ 20 * (i : ℝ) ^ 3 := by
  unfold SpineChain.harmonic
  have hiR : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
  have h3 : (i : ℝ) + 3 ≤ 4 * (i : ℝ) := by linarith
  have h23 : 2 * (i : ℝ) + 3 ≤ 5 * (i : ℝ) := by linarith
  calc
    (i : ℝ) * ((i : ℝ) + 3) * (2 * (i : ℝ) + 3)
        ≤ (i : ℝ) * (4 * (i : ℝ)) * (5 * (i : ℝ)) := by gcongr
    _ = 20 * (i : ℝ) ^ 3 := by ring

private lemma harmonic_ge (i : ℕ) :
    2 * (i : ℝ) ^ 3 ≤ SpineChain.harmonic i := by
  unfold SpineChain.harmonic
  have h3 : (i : ℝ) ≤ (i : ℝ) + 3 := by linarith
  have h23 : 2 * (i : ℝ) ≤ 2 * (i : ℝ) + 3 := by linarith
  calc
    2 * (i : ℝ) ^ 3 = (i : ℝ) * (i : ℝ) * (2 * (i : ℝ)) := by ring
    _ ≤ (i : ℝ) * ((i : ℝ) + 3) * (2 * (i : ℝ) + 3) := by
      have hpos : 0 ≤ (i : ℝ) := Nat.cast_nonneg i
      exact mul_le_mul (mul_le_mul_of_nonneg_left h3 hpos) h23
        (by positivity) (by positivity)

private lemma posProb_eq (i : ℕ) :
    SpineChain.posProb i =
      1 - 2 / (((i : ℝ) + 1) * ((i : ℝ) + 2)) := by
  unfold SpineChain.posProb
  have hden : (((i : ℝ) + 1) * ((i : ℝ) + 2)) ≠ 0 := by positivity
  field_simp
  ring

private lemma one_sub_le_exp_neg (x : ℝ) :
    1 - x ≤ Real.exp (-x) := by
  have h := Real.add_one_le_exp (-x)
  linarith

private lemma exp_neg_le_factorial (x : ℝ) (hx : 0 < x) :
    Real.exp (-x) ≤ (Nat.factorial 13 : ℝ) / x ^ 13 := by
  have h := Real.pow_div_factorial_le_exp x hx.le 13
  have hinv : (Real.exp x)⁻¹ ≤ (x ^ 13 / (Nat.factorial 13 : ℝ))⁻¹ :=
    (inv_le_inv₀ (Real.exp_pos x) (by positivity)).2 h
  rw [Real.exp_neg]
  calc
    (Real.exp x)⁻¹ ≤ (x ^ 13 / (Nat.factorial 13 : ℝ))⁻¹ := hinv
    _ = (Nat.factorial 13 : ℝ) / x ^ 13 := by rw [inv_div]

private lemma div_le_div_add_one (n q : ℕ) (hq : 0 < q) :
    (n : ℝ) / (q : ℝ) ≤ ((n / q : ℕ) : ℝ) + 1 := by
  have hmod : n % q < q := Nat.mod_lt n hq
  have hdecomp : q * (n / q) + n % q = n := Nat.div_add_mod n q
  have hdecompR : (q : ℝ) * ((n / q : ℕ) : ℝ) + ((n % q : ℕ) : ℝ) = (n : ℝ) := by
    exact_mod_cast hdecomp
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hmodR : ((n % q : ℕ) : ℝ) ≤ (q : ℝ) := by
    have := (Nat.cast_lt.mpr hmod : ((n % q : ℕ) : ℝ) < (q : ℝ))
    linarith
  calc
    (n : ℝ) / (q : ℝ) = ((n / q : ℕ) : ℝ) + ((n % q : ℕ) : ℝ) / (q : ℝ) := by
      rw [← hdecompR]
      field_simp [hqR.ne']
    _ ≤ ((n / q : ℕ) : ℝ) + 1 := by
      gcongr
      rw [div_le_one hqR]
      exact hmodR

private lemma denom_eq (n q : ℕ) :
    2 * n + 1 - (2 * n - n / q) = n / q + 1 := by
  have hm : n / q ≤ 2 * n :=
    (Nat.div_le_self n q).trans (by omega)
  have hb : 2 * n - n / q ≤ 2 * n := Nat.sub_le _ _
  omega

private lemma quarter_sq {n : ℝ} (hn : 0 ≤ n) :
    √n = (n ^ (1 / 4 : ℝ)) ^ 2 := by
  rw [Real.sqrt_eq_rpow]
  conv_lhs => rw [show (1 / 2 : ℝ) = (1 / 4) * 2 by norm_num]
  rw [Real.rpow_mul hn]
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

private lemma quarter_pow_four {n : ℝ} (hn : 0 ≤ n) :
    (n ^ (1 / 4 : ℝ)) ^ 4 = n := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hn]
  norm_num

private lemma rpow_three_halves {n : ℝ} (hn : 0 < n) :
    n ^ (3 / 2 : ℝ) = (n ^ (1 / 4 : ℝ)) ^ 6 := by
  have hsqrt : n ^ (1 / 2 : ℝ) = √n := (Real.sqrt_eq_rpow n).symm
  calc
    n ^ (3 / 2 : ℝ) = n ^ (1 : ℝ) * n ^ (1 / 2 : ℝ) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hn]
    _ = n * √n := by rw [Real.rpow_one, ← hsqrt]
    _ = (n ^ (1 / 4 : ℝ)) ^ 4 * (n ^ (1 / 4 : ℝ)) ^ 2 := by
      rw [quarter_pow_four hn.le, quarter_sq hn.le]
    _ = (n ^ (1 / 4 : ℝ)) ^ 6 := by ring

private lemma weight_eq (m : ℕ) (hm : 1 ≤ m) :
    ENNReal.ofReal (1 / (8 * (m : ℝ) ^ (3 / 2 : ℝ))) ≤
      ∑' T : IncrementTree, if T.numNodes = m then T.weight else 0 :=
  le_tsum_numNodes_eq m hm

private lemma tsum_witnessCount_eq (n N h k m c : ℕ) :
    (∑' T : IncrementTree, if T.numNodes = n then
        T.weight * T.witnessCount N h k m c else 0) =
      (∑' u : List SpineStep × IncrementTree,
        if (assemble u.1 u.2).numNodes = n ∧
            (exploredLabels u.1 0).length ≤ N ∧ u.1.length ≤ h ∧
            ((∃ j, j * k + m ≤ u.1.length ∧
                SafeLine ((u.1.drop (j * k)).take m) (2 * c + 1 : ℕ)) ∨
              Oscillates k c u.1)
          then (assemble u.1 u.2).weight else 0) := by
  simp only [witnessCount]
  calc
    (∑' T : IncrementTree, if T.numNodes = n then
        T.weight * ∑' u : List SpineStep × IncrementTree,
          if assemble u.1 u.2 = T ∧ (exploredLabels u.1 0).length ≤ N ∧
              u.1.length ≤ h ∧
              ((∃ j, j * k + m ≤ u.1.length ∧
                  SafeLine ((u.1.drop (j * k)).take m) (2 * c + 1 : ℕ)) ∨
                Oscillates k c u.1)
            then 1 else 0
        else 0) =
        ∑' T : IncrementTree, ∑' u : List SpineStep × IncrementTree,
          if T.numNodes = n then
            T.weight * (if assemble u.1 u.2 = T ∧ (exploredLabels u.1 0).length ≤ N ∧
                u.1.length ≤ h ∧
                ((∃ j, j * k + m ≤ u.1.length ∧
                    SafeLine ((u.1.drop (j * k)).take m) (2 * c + 1 : ℕ)) ∨
                  Oscillates k c u.1)
              then 1 else 0)
          else 0 := by
      refine tsum_congr fun T => ?_
      by_cases hT : T.numNodes = n
      · rw [ite_eq_left hT]
        simp_rw [ite_eq_left hT]
        rw [ENNReal.tsum_mul_left]
      · simp [hT]
    _ = ∑' u : List SpineStep × IncrementTree, ∑' T : IncrementTree,
          if T.numNodes = n then
            T.weight * (if assemble u.1 u.2 = T ∧ (exploredLabels u.1 0).length ≤ N ∧
                u.1.length ≤ h ∧
                ((∃ j, j * k + m ≤ u.1.length ∧
                    SafeLine ((u.1.drop (j * k)).take m) (2 * c + 1 : ℕ)) ∨
                  Oscillates k c u.1)
              then 1 else 0)
          else 0 := ENNReal.tsum_comm
    _ = _ := by
      refine tsum_congr fun u => ?_
      let A := assemble u.1 u.2
      rw [tsum_eq_single A]
      · by_cases hn : A.numNodes = n
        · rw [ite_eq_left hn]
          by_cases hp :
              (exploredLabels u.1 0).length ≤ N ∧ u.1.length ≤ h ∧
                ((∃ j, j * k + m ≤ u.1.length ∧
                    SafeLine ((u.1.drop (j * k)).take m) (2 * c + 1 : ℕ)) ∨
                  Oscillates k c u.1)
          · rw [ite_eq_left ⟨rfl, hp⟩, ite_eq_left ⟨hn, hp⟩, mul_one]
          · have hnotL : ¬ (assemble u.1 u.2 = A ∧
                (exploredLabels u.1 0).length ≤ N ∧ u.1.length ≤ h ∧
                ((∃ j, j * k + m ≤ u.1.length ∧
                    SafeLine ((u.1.drop (j * k)).take m) (2 * c + 1 : ℕ)) ∨
                  Oscillates k c u.1)) := by
              rintro ⟨_, hp'⟩
              exact hp hp'
            have hnotR : ¬ (A.numNodes = n ∧
                (exploredLabels u.1 0).length ≤ N ∧ u.1.length ≤ h ∧
                ((∃ j, j * k + m ≤ u.1.length ∧
                    SafeLine ((u.1.drop (j * k)).take m) (2 * c + 1 : ℕ)) ∨
                  Oscillates k c u.1)) := by
              rintro ⟨_, hp'⟩
              exact hp hp'
            rw [ite_eq_right hnotL, ite_eq_right hnotR, mul_zero]
        · rw [ite_eq_right hn]
          have hnotR : ¬ (A.numNodes = n ∧
              (exploredLabels u.1 0).length ≤ N ∧ u.1.length ≤ h ∧
              ((∃ j, j * k + m ≤ u.1.length ∧
                  SafeLine ((u.1.drop (j * k)).take m) (2 * c + 1 : ℕ)) ∨
                Oscillates k c u.1)) := by
            rintro ⟨hn', _⟩
            exact hn hn'
          rw [ite_eq_right hnotR]
      · intro T hT
        have hne : assemble u.1 u.2 ≠ T := fun h => hT h.symm
        simp [hne]

private lemma tsum_witnessCount_le_sum (n N h k m c : ℕ) :
    (∑' u : List SpineStep × IncrementTree,
      if (assemble u.1 u.2).numNodes = n ∧
          (exploredLabels u.1 0).length ≤ N ∧ u.1.length ≤ h ∧
          ((∃ j, j * k + m ≤ u.1.length ∧
              SafeLine ((u.1.drop (j * k)).take m) (2 * c + 1 : ℕ)) ∨
            Oscillates k c u.1)
        then (assemble u.1 u.2).weight else 0) ≤
      (∑' u : List SpineStep × IncrementTree,
        if (assemble u.1 u.2).numNodes = n ∧
            (exploredLabels u.1 0).length ≤ N ∧ u.1.length ≤ h ∧
            ∃ j, j * k + m ≤ u.1.length ∧
              SafeLine ((u.1.drop (j * k)).take m) (2 * c + 1 : ℕ)
          then (assemble u.1 u.2).weight else 0) +
      (∑' u : List SpineStep × IncrementTree,
        if (assemble u.1 u.2).numNodes = n ∧ u.1.length ≤ h ∧
            Oscillates k c u.1
          then (assemble u.1 u.2).weight else 0) := by
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun u => ?_
  by_cases h : (assemble u.1 u.2).numNodes = n ∧
      (exploredLabels u.1 0).length ≤ N ∧ u.1.length ≤ h ∧
      ((∃ j, j * k + m ≤ u.1.length ∧
          SafeLine ((u.1.drop (j * k)).take m) (2 * c + 1 : ℕ)) ∨
        Oscillates k c u.1)
  · rw [ite_eq_left h]
    rcases h with ⟨hA, hB, hC, hSO⟩
    rcases hSO with hS | hO
    · have hSafeCond : (assemble u.1 u.2).numNodes = n ∧
          (exploredLabels u.1 0).length ≤ N ∧ u.1.length ≤ h ∧
          ∃ j, j * k + m ≤ u.1.length ∧
            SafeLine ((u.1.drop (j * k)).take m) (2 * c + 1 : ℕ) :=
        ⟨hA, hB, hC, hS⟩
      calc
        (assemble u.1 u.2).weight =
            (if (assemble u.1 u.2).numNodes = n ∧
                (exploredLabels u.1 0).length ≤ N ∧ u.1.length ≤ h ∧
                ∃ j, j * k + m ≤ u.1.length ∧
                  SafeLine ((u.1.drop (j * k)).take m) (2 * c + 1 : ℕ)
              then (assemble u.1 u.2).weight else 0) := (ite_eq_left hSafeCond).symm
        _ ≤ _ := le_add_right le_rfl
    · have hOscCond : (assemble u.1 u.2).numNodes = n ∧ u.1.length ≤ h ∧
          Oscillates k c u.1 := ⟨hA, hC, hO⟩
      calc
        (assemble u.1 u.2).weight =
            (if (assemble u.1 u.2).numNodes = n ∧ u.1.length ≤ h ∧
                Oscillates k c u.1
              then (assemble u.1 u.2).weight else 0) := (ite_eq_left hOscCond).symm
        _ ≤ _ := le_add_left le_rfl
  · rw [ite_eq_right h]
    simp

/-- **First moment of the number of witnesses**, for a uniform tree with `n` edges. -/
theorem exists_lintegral_witnessCount_le (p : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ n N h k m c y : ℕ, 1 ≤ n → N ≤ 2 * n → 1 ≤ k → 1 ≤ c → 1 ≤ y →
      ∫⁻ T : IncrementTreeWithEdges n,
          T.1.witnessCount N h k m c
        ∂(uniformLaw (IncrementTreeWithEdges n) : Measure _) ≤
        ENNReal.ofReal (C * (h / k + 1) *
          ((n : ℝ) ^ (3 / 2 : ℝ) * (h + 1) / (2 * n + 1 - N) *
            (SpineChain.harmonic (2 * c + 1) / SpineChain.harmonic y +
              SpineChain.posProb y ^ m) +
          n * ((k : ℝ) / c ^ 2) ^ p)) := by
  obtain ⟨C₀, hC₀pos, hosc⟩ := exists_tsum_oscillates_le p
  refine ⟨max 16 (2 * C₀), by positivity, ?_⟩
  intro n N h k m c y hn hN hk hc hy
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hyR : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
  let pn : ℝ≥0∞ := ∑' T : IncrementTree, if T.numNodes = n then T.weight else 0
  let D : ℝ≥0∞ := ENNReal.ofReal (1 / (8 * (n : ℝ) ^ (3 / 2 : ℝ)))
  have hDpos : 0 < D := by
    dsimp [D]
    apply ENNReal.ofReal_pos.mpr
    positivity
  have hDle : D ≤ pn := weight_eq n hn
  let ratio : ℝ := SpineChain.harmonic (2 * c + 1) / SpineChain.harmonic y +
    SpineChain.posProb y ^ m
  have hratio : 0 ≤ ratio := by
    dsimp [ratio]
    have h1 := harmonic_nonneg (2 * c + 1)
    have h2 := harmonic_pos hy
    have h3 := posProb_nonneg y
    exact add_nonneg (div_nonneg h1 h2.le) (pow_nonneg h3 m)
  have hU := IncrementTreeWithEdges.lintegral_uniformLaw_eq n
    (fun T => T.witnessCount N h k m c)
  rw [hU]
  rw [tsum_witnessCount_eq]
  set Num := ∑' u : List SpineStep × IncrementTree,
    if (assemble u.1 u.2).numNodes = n ∧
        (exploredLabels u.1 0).length ≤ N ∧ u.1.length ≤ h ∧
        ((∃ j, j * k + m ≤ u.1.length ∧
            SafeLine ((u.1.drop (j * k)).take m) (2 * c + 1 : ℕ)) ∨
          Oscillates k c u.1)
      then (assemble u.1 u.2).weight else 0
  have hsplit := tsum_witnessCount_le_sum n N h k m c
  set Safe := ∑' u : List SpineStep × IncrementTree,
    if (assemble u.1 u.2).numNodes = n ∧
        (exploredLabels u.1 0).length ≤ N ∧ u.1.length ≤ h ∧
        ∃ j, j * k + m ≤ u.1.length ∧
          SafeLine ((u.1.drop (j * k)).take m) (2 * c + 1 : ℕ)
      then (assemble u.1 u.2).weight else 0
  set Osc := ∑' u : List SpineStep × IncrementTree,
    if (assemble u.1 u.2).numNodes = n ∧ u.1.length ≤ h ∧
        Oscillates k c u.1
      then (assemble u.1 u.2).weight else 0
  have hNum : Num ≤ Safe + Osc := hsplit
  have hSafe := tsum_numNodes_eq_safeLine_le n N h k m (2 * c + 1) y hN hk hy
  have hSafe' : Safe ≤ ENNReal.ofReal (2 / (2 * n + 1 - N) *
      ((h + 1) * (h / k + 1)) * ratio) := by
    dsimp [Safe, ratio]
    exact hSafe
  have hOsc := hosc n h k c hk hc
  have hOsc' : Osc ≤ ENNReal.ofReal (C₀ * (h / k + 1) * ((k : ℝ) / c ^ 2) ^ p) *
      ((n + 1) * pn) := by
    dsimp [Osc, pn]
    exact hOsc
  have hSafeDiv : Safe / pn ≤ ENNReal.ofReal (16 * (h / k + 1) *
      ((n : ℝ) ^ (3 / 2 : ℝ) * (h + 1) / (2 * n + 1 - N) * ratio)) := by
    let R : ℝ := 2 / (2 * n + 1 - N) * ((h + 1) * (h / k + 1)) * ratio
    let T : ℝ := 16 * (h / k + 1) *
      ((n : ℝ) ^ (3 / 2 : ℝ) * (h + 1) / (2 * n + 1 - N) * ratio)
    have hR : 0 ≤ R := by
      dsimp [R]
      have hden : (0 : ℝ) < 2 * n + 1 - N := by
        have hN' : (N : ℝ) ≤ 2 * n := by exact_mod_cast hN
        linarith
      have hhk : 0 ≤ (h : ℝ) / k + 1 := by positivity
      positivity
    have hT : 0 ≤ T := by
      dsimp [T]
      have hden : (0 : ℝ) < 2 * n + 1 - N := by
        have hN' : (N : ℝ) ≤ 2 * n := by exact_mod_cast hN
        linarith
      positivity
    have hDreal : 0 ≤ 1 / (8 * (n : ℝ) ^ (3 / 2 : ℝ)) := by positivity
    have hprod : ENNReal.ofReal R = ENNReal.ofReal T * D := by
      dsimp [T, D, R]
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hnpow : (n : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := by positivity
      field_simp [hnpow]
      ring
    have hle1 : ENNReal.ofReal R = ENNReal.ofReal T * D := hprod
    have hDle' : ENNReal.ofReal T * D ≤ ENNReal.ofReal T * pn :=
      mul_le_mul_right hDle (ENNReal.ofReal T)
    have hSafe_le : Safe ≤ ENNReal.ofReal T * pn :=
      (hSafe'.trans_eq hle1).trans hDle'
    exact ENNReal.div_le_of_le_mul hSafe_le
  have hOscDiv : Osc / pn ≤ ENNReal.ofReal (max 16 (2 * C₀) * (h / k + 1) *
      ((n : ℝ) * ((k : ℝ) / c ^ 2) ^ p)) := by
    let A0 : ℝ := C₀ * (h / k + 1) * ((k : ℝ) / c ^ 2) ^ p
    let A1 : ℝ := max 16 (2 * C₀) * (h / k + 1) *
      ((n : ℝ) * ((k : ℝ) / c ^ 2) ^ p)
    have hA0 : 0 ≤ A0 := by
      dsimp [A0]
      have hC0 : 0 ≤ C₀ := hC₀pos.le
      positivity
    have hA1 : 0 ≤ A1 := by
      dsimp [A1]
      have hC : 0 ≤ max 16 (2 * C₀) := by positivity
      positivity
    have hn1 : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
      push_cast
      linarith
    have hcoef : A0 * ((n + 1 : ℕ) : ℝ) ≤ A1 := by
      dsimp [A0, A1]
      have hmax : 2 * C₀ ≤ max 16 (2 * C₀) := le_max_right _ _
      have hq : (0 : ℝ) ≤ (h : ℝ) / k + 1 := by positivity
      have hkp : 0 ≤ ((k : ℝ) / c ^ 2) ^ p := by positivity
      have hC0 : 0 ≤ C₀ := hC₀pos.le
      have hcoefN : C₀ * ((n + 1 : ℕ) : ℝ) ≤ max 16 (2 * C₀) * (n : ℝ) := by
        have h1 : C₀ * ((n + 1 : ℕ) : ℝ) ≤ C₀ * (2 * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hn1 hC0
        have h2 : C₀ * (2 * (n : ℝ)) ≤ max 16 (2 * C₀) * (n : ℝ) := by
          rw [show C₀ * (2 * (n : ℝ)) = (2 * C₀) * (n : ℝ) by ring]
          exact mul_le_mul_of_nonneg_right hmax (Nat.cast_nonneg n)
        exact h1.trans h2
      calc
        C₀ * ((h : ℝ) / k + 1) * ((k : ℝ) / c ^ 2) ^ p * ((n + 1 : ℕ) : ℝ) =
            (C₀ * ((n + 1 : ℕ) : ℝ)) * (((h : ℝ) / k + 1) * ((k : ℝ) / c ^ 2) ^ p) := by
              ring
        _ ≤ (max 16 (2 * C₀) * (n : ℝ)) *
              (((h : ℝ) / k + 1) * ((k : ℝ) / c ^ 2) ^ p) :=
              mul_le_mul_of_nonneg_right hcoefN (mul_nonneg hq hkp)
        _ = max 16 (2 * C₀) * ((h : ℝ) / k + 1) *
              ((n : ℝ) * ((k : ℝ) / c ^ 2) ^ p) := by ring
    have hOsc_le : Osc ≤ ENNReal.ofReal A1 * pn := by
      have h1 := hOsc'
      have h2 : ENNReal.ofReal A0 * ((n + 1 : ℕ) : ℝ≥0∞) ≤ ENNReal.ofReal A1 := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hA0]
        exact ENNReal.ofReal_le_ofReal hcoef
      calc Osc ≤ ENNReal.ofReal A0 * ((n + 1) * pn) := h1
        _ = ENNReal.ofReal A0 * ((n + 1 : ℕ) : ℝ≥0∞) * pn := by
          rw [mul_assoc, ← Nat.cast_add_one]
        _ ≤ ENNReal.ofReal A1 * pn := mul_le_mul_left h2 pn
    exact ENNReal.div_le_of_le_mul hOsc_le
  have hDiv : Num / pn ≤ Safe / pn + Osc / pn := by
    rw [← ENNReal.add_div]
    exact ENNReal.div_le_div_right hNum pn
  have hcombine : Safe / pn + Osc / pn ≤
      ENNReal.ofReal (16 * (h / k + 1) *
        ((n : ℝ) ^ (3 / 2 : ℝ) * (h + 1) / (2 * n + 1 - N) * ratio)) +
      ENNReal.ofReal (max 16 (2 * C₀) * (h / k + 1) *
        ((n : ℝ) * ((k : ℝ) / c ^ 2) ^ p)) := add_le_add hSafeDiv hOscDiv
  have hden : (0 : ℝ) < 2 * n + 1 - N := by
    have hN' : (N : ℝ) ≤ 2 * n := by exact_mod_cast hN
    linarith
  have hterm1 : 0 ≤ 16 * ((h : ℝ) / k + 1) *
      ((n : ℝ) ^ (3 / 2 : ℝ) * (h + 1) / (2 * n + 1 - N) * ratio) := by
    positivity
  have hterm2 : 0 ≤ max 16 (2 * C₀) * ((h : ℝ) / k + 1) *
      ((n : ℝ) * ((k : ℝ) / c ^ 2) ^ p) := by
    positivity
  have hfinal : ENNReal.ofReal (16 * (h / k + 1) *
        ((n : ℝ) ^ (3 / 2 : ℝ) * (h + 1) / (2 * n + 1 - N) * ratio)) +
      ENNReal.ofReal (max 16 (2 * C₀) * (h / k + 1) *
        ((n : ℝ) * ((k : ℝ) / c ^ 2) ^ p)) ≤
      ENNReal.ofReal (max 16 (2 * C₀) * ((h : ℝ) / k + 1) *
        ((n : ℝ) ^ (3 / 2 : ℝ) * (h + 1) / (2 * n + 1 - N) * ratio +
          (n : ℝ) * ((k : ℝ) / c ^ 2) ^ p)) := by
    rw [← ENNReal.ofReal_add hterm1 hterm2]
    apply ENNReal.ofReal_le_ofReal
    have hhk : 0 ≤ (h : ℝ) / k + 1 := by positivity
    have hB1 : 0 ≤ (n : ℝ) ^ (3 / 2 : ℝ) * (h + 1) /
        (2 * n + 1 - N) * ratio := by positivity
    have hB2 : 0 ≤ (n : ℝ) * ((k : ℝ) / c ^ 2) ^ p := by positivity
    have hmax16 : (16 : ℝ) ≤ max 16 (2 * C₀) := le_max_left _ _
    calc
      16 * ((h : ℝ) / k + 1) *
            ((n : ℝ) ^ (3 / 2 : ℝ) * (h + 1) / (2 * n + 1 - N) * ratio) +
          max 16 (2 * C₀) * ((h : ℝ) / k + 1) *
            ((n : ℝ) * ((k : ℝ) / c ^ 2) ^ p) ≤
          max 16 (2 * C₀) * ((h : ℝ) / k + 1) *
            ((n : ℝ) ^ (3 / 2 : ℝ) * (h + 1) / (2 * n + 1 - N) * ratio) +
          max 16 (2 * C₀) * ((h : ℝ) / k + 1) *
            ((n : ℝ) * ((k : ℝ) / c ^ 2) ^ p) := by
            have hfirst : 16 * ((h : ℝ) / k + 1) *
                  ((n : ℝ) ^ (3 / 2 : ℝ) * (h + 1) / (2 * n + 1 - N) * ratio) ≤
                max 16 (2 * C₀) * ((h : ℝ) / k + 1) *
                  ((n : ℝ) ^ (3 / 2 : ℝ) * (h + 1) / (2 * n + 1 - N) * ratio) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmax16 hhk) hB1
            exact add_le_add hfirst le_rfl
      _ = max 16 (2 * C₀) * ((h : ℝ) / k + 1) *
            ((n : ℝ) ^ (3 / 2 : ℝ) * (h + 1) / (2 * n + 1 - N) * ratio +
              (n : ℝ) * ((k : ℝ) / c ^ 2) ^ p) := by ring
  exact hDiv.trans (hcombine.trans hfinal)

private lemma rpow_nat_mul (x : ℝ) (hx : 0 ≤ x) (a : ℝ) (n : ℕ) :
    (x ^ a) ^ n = x ^ (a * n) := by
  rw [← Real.rpow_natCast]
  exact (Real.rpow_mul hx a (n : ℝ)).symm

private lemma y_denom_le (ξ : ℝ) (y : ℕ) (hy1 : 1 ≤ y) (r : ℝ)
    (hξb2 : (ξ ^ (1 / 24 : ℝ)) ^ 2 = ξ ^ (1 / 12 : ℝ))
    (hy_le : (y : ℝ) ≤ 2 * (ξ ^ (1 / 24 : ℝ) * r)) :
    ((y : ℝ) + 1) * ((y : ℝ) + 2) ≤ 24 * ξ ^ (1 / 12 : ℝ) * r ^ 2 := by
  have hy_nonneg : 0 ≤ (y : ℝ) := Nat.cast_nonneg y
  have hy_ge1R : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy1
  have hy_plus1 : (y : ℝ) + 1 ≤ 2 * (y : ℝ) := by linarith only [hy_ge1R]
  have hy_plus2 : (y : ℝ) + 2 ≤ 3 * (y : ℝ) := by linarith only [hy_ge1R]
  calc
    ((y : ℝ) + 1) * ((y : ℝ) + 2) ≤ (2 * (y : ℝ)) * (3 * (y : ℝ)) :=
      mul_le_mul hy_plus1 hy_plus2 (by positivity) (by positivity)
    _ = 6 * (y : ℝ) ^ 2 := by ring
    _ ≤ 6 * (2 * (ξ ^ (1 / 24 : ℝ) * r)) ^ 2 := by
      have hsq : (y : ℝ) ^ 2 ≤ (2 * (ξ ^ (1 / 24 : ℝ) * r)) ^ 2 :=
        pow_le_pow_left₀ hy_nonneg hy_le 2
      exact mul_le_mul_of_nonneg_left hsq (by norm_num)
    _ = 24 * (ξ ^ (1 / 24 : ℝ)) ^ 2 * r ^ 2 := by ring
    _ = 24 * ξ ^ (1 / 12 : ℝ) * r ^ 2 := by rw [hξb2]

private lemma A_ge (ξ : ℝ) (r : ℝ) (y : ℕ) (hy1 : 1 ≤ y)
    (hξ12pos : 0 < ξ ^ (1 / 12 : ℝ)) (hrpos : 0 < r)
    (hden : ((y : ℝ) + 1) * ((y : ℝ) + 2) ≤ 24 * ξ ^ (1 / 12 : ℝ) * r ^ 2) :
    1 / (12 * ξ ^ (1 / 12 : ℝ) * r ^ 2) ≤
      2 / (((y : ℝ) + 1) * ((y : ℝ) + 2)) := by
  have hden_y_pos : 0 < ((y : ℝ) + 1) * ((y : ℝ) + 2) := by
    have hy_ge1R : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy1
    positivity
  have hden_ξpos : 0 < 12 * ξ ^ (1 / 12 : ℝ) * r ^ 2 := by positivity
  rw [div_le_div_iff₀ hden_ξpos hden_y_pos]
  have h1 : 1 * (((y : ℝ) + 1) * ((y : ℝ) + 2)) =
      ((y : ℝ) + 1) * ((y : ℝ) + 2) := one_mul _
  rw [h1]
  calc
    ((y : ℝ) + 1) * ((y : ℝ) + 2) ≤ 24 * ξ ^ (1 / 12 : ℝ) * r ^ 2 := hden
    _ = 2 * (12 * ξ ^ (1 / 12 : ℝ) * r ^ 2) := by ring

private lemma hmA_ge (q : ℕ) (hqpos : 0 < (q : ℝ)) (ξ : ℝ)
    (hξ12pos : 0 < ξ ^ (1 / 12 : ℝ)) (r : ℝ) (hrpos : 0 < r) (m y : ℕ)
    (hm_ge : r ^ 2 / (2 * (q : ℝ)) ≤ (m : ℝ))
    (hA_ge : 1 / (12 * ξ ^ (1 / 12 : ℝ) * r ^ 2) ≤
      2 / (((y : ℝ) + 1) * ((y : ℝ) + 2))) :
    1 / (24 * (q : ℝ) * ξ ^ (1 / 12 : ℝ)) ≤
      (m : ℝ) * (2 / (((y : ℝ) + 1) * ((y : ℝ) + 2))) := by
  have hr2pos : 0 < r ^ 2 := by positivity
  have hξ12ne : ξ ^ (1 / 12 : ℝ) ≠ 0 := hξ12pos.ne'
  calc
    1 / (24 * (q : ℝ) * ξ ^ (1 / 12 : ℝ))
        = ((r ^ 2) / (2 * (q : ℝ))) *
            (1 / (12 * ξ ^ (1 / 12 : ℝ) * r ^ 2)) := by
          field_simp [hqpos.ne', hξ12ne, hr2pos.ne']
          ring
    _ ≤ (m : ℝ) * (2 / (((y : ℝ) + 1) * ((y : ℝ) + 2))) := by
      exact mul_le_mul hm_ge hA_ge (by positivity) (Nat.cast_nonneg m)

private lemma posProb_pow_le (q : ℕ) (hqpos : 0 < (q : ℝ))
    (ξ : ℝ) (hξ0 : 0 < ξ) (y m : ℕ)
    (hξpow13 : (ξ ^ (1 / 12 : ℝ)) ^ 13 = ξ ^ (13 / 12 : ℝ))
    (hmA_ge : 1 / (24 * (q : ℝ) * ξ ^ (1 / 12 : ℝ)) ≤
      (m : ℝ) * (2 / (((y : ℝ) + 1) * ((y : ℝ) + 2)))) :
    SpineChain.posProb y ^ m ≤
      (Nat.factorial 13 : ℝ) * (24 * (q : ℝ)) ^ 13 * ξ ^ (13 / 12 : ℝ) := by
  have hpp_eq := posProb_eq y
  have hpp_le : SpineChain.posProb y ≤
      Real.exp (-(2 / (((y : ℝ) + 1) * ((y : ℝ) + 2)))) := by
    rw [hpp_eq]
    exact one_sub_le_exp_neg _
  have hpp_nonneg : 0 ≤ SpineChain.posProb y := posProb_nonneg y
  have hpow_le : SpineChain.posProb y ^ m ≤
      (Real.exp (-(2 / (((y : ℝ) + 1) * ((y : ℝ) + 2))))) ^ m :=
    pow_le_pow_left₀ hpp_nonneg hpp_le m
  have hexp_pow : (Real.exp (-(2 / (((y : ℝ) + 1) * ((y : ℝ) + 2))))) ^ m =
      Real.exp (-((m : ℝ) * (2 / (((y : ℝ) + 1) * ((y : ℝ) + 2))))) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  let D : ℝ := 24 * (q : ℝ) * ξ ^ (1 / 12 : ℝ)
  have hDpos : 0 < D := by dsimp [D]; positivity
  let K : ℝ := D⁻¹
  have hKpos : 0 < K := by dsimp [K]; positivity
  have hK : 1 / (24 * (q : ℝ) * ξ ^ (1 / 12 : ℝ)) = K := by
    dsimp [K, D]
    rw [one_div]
  have hK_le : K ≤ (m : ℝ) * (2 / (((y : ℝ) + 1) * ((y : ℝ) + 2))) := by
    rw [← hK]
    exact hmA_ge
  have hexp_le : Real.exp (-((m : ℝ) * (2 / (((y : ℝ) + 1) * ((y : ℝ) + 2))))) ≤
      Real.exp (-K) := by
    apply Real.exp_le_exp.mpr
    linarith only [hK_le]
  have hfac := exp_neg_le_factorial K hKpos
  have hKval : (Nat.factorial 13 : ℝ) / K ^ 13 =
      (Nat.factorial 13 : ℝ) * (24 * (q : ℝ)) ^ 13 * ξ ^ (13 / 12 : ℝ) := by
    dsimp [K, D]
    rw [inv_pow, div_eq_mul_inv, inv_inv]
    rw [mul_pow, hξpow13]
    ring
  calc
    SpineChain.posProb y ^ m
        ≤ (Real.exp (-(2 / (((y : ℝ) + 1) * ((y : ℝ) + 2))))) ^ m := hpow_le
    _ = Real.exp (-((m : ℝ) * (2 / (((y : ℝ) + 1) * ((y : ℝ) + 2))))) := hexp_pow
    _ ≤ Real.exp (-K) := hexp_le
    _ ≤ (Nat.factorial 13 : ℝ) / K ^ 13 := hfac
    _ = (Nat.factorial 13 : ℝ) * (24 * (q : ℝ)) ^ 13 * ξ ^ (13 / 12 : ℝ) := hKval

private lemma hc2_ge (ξ δ r : ℝ) (c : ℕ)
    (hδ2 : δ ^ 2 = ξ ^ (5 / 6 : ℝ)) (hr_nonneg : 0 ≤ δ * r)
    (hc_ge : δ * r ≤ (c : ℝ)) :
    ξ ^ (5 / 6 : ℝ) * r ^ 2 ≤ (c : ℝ) ^ 2 := by
  have h := pow_le_pow_left₀ hr_nonneg hc_ge 2
  calc
    ξ ^ (5 / 6 : ℝ) * r ^ 2 = δ ^ 2 * r ^ 2 := by rw [hδ2]
    _ = (δ * r) ^ 2 := by ring
    _ ≤ (c : ℝ) ^ 2 := h

private lemma kc_ratio_le (ξ : ℝ) (hξ0 : 0 < ξ) (k c : ℕ) (n : ℝ)
    (hξsum : ξ ^ (1 / 6 : ℝ) * ξ ^ (5 / 6 : ℝ) = ξ)
    (hk_le : (k : ℝ) ≤ 2 * (ξ * √n))
    (hc2_ge : ξ ^ (5 / 6 : ℝ) * √n ≤ (c : ℝ) ^ 2) (hc1 : 1 ≤ c) :
    (k : ℝ) / (c : ℝ) ^ 2 ≤ 2 * ξ ^ (1 / 6 : ℝ) := by
  have hc2pos : 0 < (c : ℝ) ^ 2 := by
    have hcpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
    exact sq_pos_of_pos hcpos
  apply (div_le_iff₀ hc2pos).mpr
  calc
    (k : ℝ) ≤ 2 * (ξ * √n) := hk_le
    _ = 2 * (ξ ^ (1 / 6 : ℝ) * (ξ ^ (5 / 6 : ℝ) * √n)) := by
      congr 1
      rw [← mul_assoc, hξsum]
    _ ≤ 2 * (ξ ^ (1 / 6 : ℝ) * (c : ℝ) ^ 2) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hc2_ge (Real.rpow_pos_of_pos hξ0 _).le) (by norm_num)
    _ = 2 * ξ ^ (1 / 6 : ℝ) * (c : ℝ) ^ 2 := by rw [mul_assoc]

private lemma osc_bound (ξ : ℝ) (n : ℝ) (k c : ℕ)
    (hn0 : 0 ≤ n) (hkc : (k : ℝ) / (c : ℝ) ^ 2 ≤ 2 * ξ ^ (1 / 6 : ℝ))
    (hξ6 : (ξ ^ (1 / 6 : ℝ)) ^ 7 = ξ ^ (7 / 6 : ℝ)) :
    n * ((k : ℝ) / (c : ℝ) ^ 2) ^ 7 ≤ 128 * n * ξ ^ (7 / 6 : ℝ) := by
  have hbase_nonneg : 0 ≤ (k : ℝ) / (c : ℝ) ^ 2 := by positivity
  have hpow : ((k : ℝ) / (c : ℝ) ^ 2) ^ 7 ≤ (2 * ξ ^ (1 / 6 : ℝ)) ^ 7 :=
    pow_le_pow_left₀ hbase_nonneg hkc 7
  have hpow2 : (2 * ξ ^ (1 / 6 : ℝ)) ^ 7 = 128 * ξ ^ (7 / 6 : ℝ) := by
    rw [mul_pow, hξ6]
    norm_num
  calc
    n * ((k : ℝ) / (c : ℝ) ^ 2) ^ 7
        ≤ n * (128 * ξ ^ (7 / 6 : ℝ)) :=
          mul_le_mul_of_nonneg_left (hpow.trans_eq hpow2) hn0
    _ = 128 * n * ξ ^ (7 / 6 : ℝ) := by ring

private lemma combine_bound (q n ξ E C₁ hk hsafeV harm pos osc : ℝ)
    (hq1 : 1 ≤ q) (hξ0 : 0 < ξ) (hξle1 : ξ ≤ 1) (hn0 : 0 ≤ n)
    (hE0 : 0 ≤ E) (hC10 : 0 ≤ C₁)
    (_hhk0 : 0 ≤ hk) (hhk : hk ≤ 4 * q / ξ)
    (hsafe0 : 0 ≤ hsafeV) (hsafe_le : hsafeV ≤ 4 * q ^ 2 * n)
    (harm0 : 0 ≤ harm) (pos0 : 0 ≤ pos)
    (hharm : harm ≤ 10000 * ξ ^ (9 / 8 : ℝ))
    (hpos : pos ≤ E * (24 * q) ^ 13 * ξ ^ (13 / 12 : ℝ))
    (hosc0 : 0 ≤ osc) (hosc : osc ≤ 128 * n * ξ ^ (7 / 6 : ℝ)) :
    C₁ * hk * (hsafeV * (harm + pos) + osc) ≤
      C₁ * (200000 + 16 * E * (24 : ℝ) ^ 13) * q ^ 16 * n * ξ ^ (1 / 12 : ℝ) := by
  have hξinv8 : (1 / ξ) * ξ ^ (9 / 8 : ℝ) = ξ ^ (1 / 8 : ℝ) := by
    have hξm1 : ξ ^ (-1 : ℝ) = 1 / ξ := by
      rw [Real.rpow_neg hξ0.le, Real.rpow_one, one_div]
    rw [← hξm1, ← Real.rpow_add hξ0]
    norm_num
  have hξinv12 : (1 / ξ) * ξ ^ (13 / 12 : ℝ) = ξ ^ (1 / 12 : ℝ) := by
    have hξm1 : ξ ^ (-1 : ℝ) = 1 / ξ := by
      rw [Real.rpow_neg hξ0.le, Real.rpow_one, one_div]
    rw [← hξm1, ← Real.rpow_add hξ0]
    norm_num
  have hξinv6 : (1 / ξ) * ξ ^ (7 / 6 : ℝ) = ξ ^ (1 / 6 : ℝ) := by
    have hξm1 : ξ ^ (-1 : ℝ) = 1 / ξ := by
      rw [Real.rpow_neg hξ0.le, Real.rpow_one, one_div]
    rw [← hξm1, ← Real.rpow_add hξ0]
    norm_num
  have hsum_le : harm + pos ≤
      10000 * ξ ^ (9 / 8 : ℝ) + E * (24 * q) ^ 13 * ξ ^ (13 / 12 : ℝ) :=
    add_le_add hharm hpos
  have hsafe_term : hsafeV * (harm + pos) ≤
      4 * q ^ 2 * n *
        (10000 * ξ ^ (9 / 8 : ℝ) + E * (24 * q) ^ 13 * ξ ^ (13 / 12 : ℝ)) := by
    exact mul_le_mul hsafe_le hsum_le (add_nonneg harm0 pos0) (by positivity)
  have hinside_le : hsafeV * (harm + pos) + osc ≤
      4 * q ^ 2 * n *
          (10000 * ξ ^ (9 / 8 : ℝ) + E * (24 * q) ^ 13 * ξ ^ (13 / 12 : ℝ)) +
        128 * n * ξ ^ (7 / 6 : ℝ) :=
    add_le_add hsafe_term hosc
  have hkk_ge0 : 0 ≤ 4 * q / ξ := by positivity
  have hinside_nonneg : 0 ≤ hsafeV * (harm + pos) + osc := by positivity
  have hkey : hk * (hsafeV * (harm + pos) + osc) ≤
      (4 * q / ξ) * (4 * q ^ 2 * n *
          (10000 * ξ ^ (9 / 8 : ℝ) + E * (24 * q) ^ 13 * ξ ^ (13 / 12 : ℝ)) +
        128 * n * ξ ^ (7 / 6 : ℝ)) := by
    calc
      hk * (hsafeV * (harm + pos) + osc)
          ≤ (4 * q / ξ) * (hsafeV * (harm + pos) + osc) :=
            mul_le_mul_of_nonneg_right hhk hinside_nonneg
      _ ≤ (4 * q / ξ) *
          (4 * q ^ 2 * n *
              (10000 * ξ ^ (9 / 8 : ℝ) + E * (24 * q) ^ 13 * ξ ^ (13 / 12 : ℝ)) +
            128 * n * ξ ^ (7 / 6 : ℝ)) :=
            mul_le_mul_of_nonneg_left hinside_le hkk_ge0
  have hξ8_le : ξ ^ (1 / 8 : ℝ) ≤ ξ ^ (1 / 12 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hξ0 hξle1 (by norm_num)
  have hξ6_le : ξ ^ (1 / 6 : ℝ) ≤ ξ ^ (1 / 12 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hξ0 hξle1 (by norm_num)
  have hξ12 : 0 ≤ ξ ^ (1 / 12 : ℝ) := by positivity
  have hbracket : 160000 * ξ ^ (1 / 8 : ℝ) +
        16 * E * (24 : ℝ) ^ 13 * ξ ^ (1 / 12 : ℝ) +
        512 * ξ ^ (1 / 6 : ℝ) ≤
      (160000 + 16 * E * (24 : ℝ) ^ 13 + 512) * ξ ^ (1 / 12 : ℝ) := by
    have hC : 0 ≤ E * (24 : ℝ) ^ 13 := by positivity
    have h1 : 160000 * ξ ^ (1 / 8 : ℝ) ≤ 160000 * ξ ^ (1 / 12 : ℝ) :=
      mul_le_mul_of_nonneg_left hξ8_le (by norm_num)
    have h3 : 512 * ξ ^ (1 / 6 : ℝ) ≤ 512 * ξ ^ (1 / 12 : ℝ) :=
      mul_le_mul_of_nonneg_left hξ6_le (by norm_num)
    have h2 : 16 * E * (24 : ℝ) ^ 13 * ξ ^ (1 / 12 : ℝ) ≤
        16 * E * (24 : ℝ) ^ 13 * ξ ^ (1 / 12 : ℝ) := le_rfl
    calc
      160000 * ξ ^ (1 / 8 : ℝ) + 16 * E * (24 : ℝ) ^ 13 * ξ ^ (1 / 12 : ℝ) +
            512 * ξ ^ (1 / 6 : ℝ)
          ≤ 160000 * ξ ^ (1 / 12 : ℝ) + 16 * E * (24 : ℝ) ^ 13 * ξ ^ (1 / 12 : ℝ) +
              512 * ξ ^ (1 / 12 : ℝ) := add_le_add (add_le_add h1 h2) h3
      _ = (160000 + 16 * E * (24 : ℝ) ^ 13 + 512) * ξ ^ (1 / 12 : ℝ) := by ring
  have hRHS : (4 * q / ξ) * (4 * q ^ 2 * n *
        (10000 * ξ ^ (9 / 8 : ℝ) + E * (24 * q) ^ 13 * ξ ^ (13 / 12 : ℝ)) +
        128 * n * ξ ^ (7 / 6 : ℝ)) =
      n * (160000 * q ^ 3 * ξ ^ (1 / 8 : ℝ) +
        16 * q ^ 3 * E * (24 * q) ^ 13 * ξ ^ (1 / 12 : ℝ) +
        512 * q * ξ ^ (1 / 6 : ℝ)) := by
    calc
      (4 * q / ξ) * (4 * q ^ 2 * n *
            (10000 * ξ ^ (9 / 8 : ℝ) + E * (24 * q) ^ 13 * ξ ^ (13 / 12 : ℝ)) +
            128 * n * ξ ^ (7 / 6 : ℝ))
          = n * (160000 * q ^ 3 * ((1 / ξ) * ξ ^ (9 / 8 : ℝ)) +
              16 * q ^ 3 * E * (24 * q) ^ 13 * ((1 / ξ) * ξ ^ (13 / 12 : ℝ)) +
              512 * q * ((1 / ξ) * ξ ^ (7 / 6 : ℝ))) := by
            field_simp [hξ0.ne']
            ring
      _ = n * (160000 * q ^ 3 * ξ ^ (1 / 8 : ℝ) +
            16 * q ^ 3 * E * (24 * q) ^ 13 * ξ ^ (1 / 12 : ℝ) +
            512 * q * ξ ^ (1 / 6 : ℝ)) := by
            rw [hξinv8, hξinv12, hξinv6]
  have hq3le : q ^ 3 ≤ q ^ 16 :=
    pow_le_pow_right₀ (m := 3) (n := 16) hq1 (by norm_num)
  have hqle : q ≤ q ^ 16 := by
    simpa using pow_le_pow_right₀ (m := 1) (n := 16) hq1 (by norm_num)
  have hmid : n * (160000 * q ^ 3 * ξ ^ (1 / 8 : ℝ) +
        16 * q ^ 3 * E * (24 * q) ^ 13 * ξ ^ (1 / 12 : ℝ) +
        512 * q * ξ ^ (1 / 6 : ℝ)) ≤
      n * q ^ 16 * ((160000 + 16 * E * (24 : ℝ) ^ 13 + 512) * ξ ^ (1 / 12 : ℝ)) := by
    have hT1 : 0 ≤ 160000 * ξ ^ (1 / 8 : ℝ) +
        16 * E * (24 * q) ^ 13 * ξ ^ (1 / 12 : ℝ) := by positivity
    have hT2 : 0 ≤ 512 * ξ ^ (1 / 6 : ℝ) := by positivity
    calc
      n * (160000 * q ^ 3 * ξ ^ (1 / 8 : ℝ) +
            16 * q ^ 3 * E * (24 * q) ^ 13 * ξ ^ (1 / 12 : ℝ) +
            512 * q * ξ ^ (1 / 6 : ℝ))
          = n * (q ^ 3 * (160000 * ξ ^ (1 / 8 : ℝ)) +
              q ^ 16 * (16 * E * (24 : ℝ) ^ 13 * ξ ^ (1 / 12 : ℝ)) +
              q * (512 * ξ ^ (1 / 6 : ℝ))) := by
            rw [mul_pow]
            ring
      _ ≤ n * (q ^ 16 * (160000 * ξ ^ (1 / 8 : ℝ)) +
              q ^ 16 * (16 * E * (24 : ℝ) ^ 13 * ξ ^ (1 / 12 : ℝ)) +
              q ^ 16 * (512 * ξ ^ (1 / 6 : ℝ))) := by
            have hA : q ^ 3 * (160000 * ξ ^ (1 / 8 : ℝ)) ≤
                q ^ 16 * (160000 * ξ ^ (1 / 8 : ℝ)) :=
              mul_le_mul_of_nonneg_right hq3le (by positivity)
            have hB : q * (512 * ξ ^ (1 / 6 : ℝ)) ≤
                q ^ 16 * (512 * ξ ^ (1 / 6 : ℝ)) :=
              mul_le_mul_of_nonneg_right hqle (by positivity)
            exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add hA le_rfl) hB) hn0
      _ = n * q ^ 16 * (160000 * ξ ^ (1 / 8 : ℝ) +
            16 * E * (24 : ℝ) ^ 13 * ξ ^ (1 / 12 : ℝ) +
            512 * ξ ^ (1 / 6 : ℝ)) := by ring
      _ ≤ n * q ^ 16 * ((160000 + 16 * E * (24 : ℝ) ^ 13 + 512) *
            ξ ^ (1 / 12 : ℝ)) := by
            exact mul_le_mul_of_nonneg_left hbracket (by positivity)
  calc
    C₁ * hk * (hsafeV * (harm + pos) + osc)
        = C₁ * (hk * (hsafeV * (harm + pos) + osc)) := by ring
    _ ≤ C₁ * ((4 * q / ξ) * (4 * q ^ 2 * n *
            (10000 * ξ ^ (9 / 8 : ℝ) + E * (24 * q) ^ 13 * ξ ^ (13 / 12 : ℝ)) +
          128 * n * ξ ^ (7 / 6 : ℝ))) :=
          mul_le_mul_of_nonneg_left hkey hC10
    _ = C₁ * (n * (160000 * q ^ 3 * ξ ^ (1 / 8 : ℝ) +
          16 * q ^ 3 * E * (24 * q) ^ 13 * ξ ^ (1 / 12 : ℝ) +
          512 * q * ξ ^ (1 / 6 : ℝ))) := by rw [hRHS]
    _ ≤ C₁ * (n * q ^ 16 *
          ((160000 + 16 * E * (24 : ℝ) ^ 13 + 512) * ξ ^ (1 / 12 : ℝ))) :=
          mul_le_mul_of_nonneg_left hmid hC10
    _ ≤ C₁ * (200000 + 16 * E * (24 : ℝ) ^ 13) * q ^ 16 * n * ξ ^ (1 / 12 : ℝ) := by
          have h200 : (160000 + 16 * E * (24 : ℝ) ^ 13 + 512) ≤
              200000 + 16 * E * (24 : ℝ) ^ 13 := by
            have hE0' : 0 ≤ E * (24 : ℝ) ^ 13 := by positivity
            linarith only [hE0']
          calc
            C₁ * (n * q ^ 16 * ((160000 + 16 * E * (24 : ℝ) ^ 13 + 512) *
                  ξ ^ (1 / 12 : ℝ)))
                = C₁ * ((160000 + 16 * E * (24 : ℝ) ^ 13 + 512) *
                    q ^ 16 * n * ξ ^ (1 / 12 : ℝ)) := by ring
            _ ≤ C₁ * ((200000 + 16 * E * (24 : ℝ) ^ 13) *
                    q ^ 16 * n * ξ ^ (1 / 12 : ℝ)) := by
                  exact mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_right h200 (by positivity)) (by positivity))
                      (by positivity)) hC10
            _ = C₁ * (200000 + 16 * E * (24 : ℝ) ^ 13) * q ^ 16 * n *
                    ξ ^ (1 / 12 : ℝ) := by ring

private lemma harmonic_ratio_le (ξ : ℝ) (hξ0 : 0 < ξ) (δ r : ℝ)
    (hr0 : 0 ≤ r) (c y : ℕ) (hδdef : δ = ξ ^ (5 / 12 : ℝ))
    (hcdef : c = ⌈δ * r⌉₊) (hydef : y = ⌈ξ ^ (1 / 24 : ℝ) * r⌉₊)
    (hy1 : 1 ≤ y) (hδr : 2 ≤ δ * r) (hbr : 2 ≤ ξ ^ (1 / 24 : ℝ) * r) :
    SpineChain.harmonic (2 * c + 1) / SpineChain.harmonic y ≤
      10000 * ξ ^ (9 / 8 : ℝ) := by
  have hδ3 : δ ^ 3 = ξ ^ (5 / 4 : ℝ) := by
    rw [hδdef, rpow_nat_mul ξ hξ0.le (5 / 12) 3]
    norm_num
  have hξsum : ξ ^ (9 / 8 : ℝ) * ξ ^ (1 / 8 : ℝ) = ξ ^ (5 / 4 : ℝ) := by
    rw [← Real.rpow_add hξ0]
    norm_num
  have hc_le : (c : ℝ) ≤ 2 * (δ * r) := by
    rw [hcdef]
    have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ δ * r by linarith only [hδr])
    have hge : 1 ≤ δ * r := by linarith only [hδr]
    linarith only [hlt, hge]
  have hx_le : ((2 * c + 1 : ℕ) : ℝ) ≤ 5 * (δ * r) := by
    have hcast : ((2 * c + 1 : ℕ) : ℝ) = 2 * (c : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    nlinarith only [hc_le, hδr]
  have hy_le : (y : ℝ) ≤ 2 * (ξ ^ (1 / 24 : ℝ) * r) := by
    rw [hydef]
    have hnonneg : (0 : ℝ) ≤ ξ ^ (1 / 24 : ℝ) * r := by
      have := Real.rpow_pos_of_pos hξ0 (1 / 24 : ℝ)
      positivity
    have hlt := Nat.ceil_lt_add_one hnonneg
    have hge : 1 ≤ ξ ^ (1 / 24 : ℝ) * r := by linarith only [hbr]
    linarith only [hlt, hge]
  have hy_ge : ξ ^ (1 / 24 : ℝ) * r ≤ (y : ℝ) := by
    rw [hydef]
    exact Nat.le_ceil _
  have hdenpos : 0 < SpineChain.harmonic y := harmonic_pos hy1
  apply (div_le_iff₀ hdenpos).mpr
  have hnum_le : SpineChain.harmonic (2 * c + 1) ≤ 2500 * (δ * r) ^ 3 := by
    calc
      SpineChain.harmonic (2 * c + 1) ≤
          20 * (((2 * c + 1 : ℕ) : ℝ) ^ 3) :=
            harmonic_le (2 * c + 1) (by omega)
      _ ≤ 20 * ((5 * (δ * r)) ^ 3) := by
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hx_le 3) (by norm_num)
      _ = 2500 * (δ * r) ^ 3 := by ring
  have hden_ge : 2 * ((ξ ^ (1 / 24 : ℝ) * r) ^ 3) ≤ SpineChain.harmonic y := by
    calc
      2 * ((ξ ^ (1 / 24 : ℝ) * r) ^ 3) ≤ 2 * (y : ℝ) ^ 3 := by
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hy_ge 3) (by norm_num)
      _ ≤ SpineChain.harmonic y := harmonic_ge y
  have hden_ge' : 2 * (ξ ^ (1 / 8 : ℝ) * r ^ 3) ≤ SpineChain.harmonic y := by
    have hpow : (ξ ^ (1 / 24 : ℝ) * r) ^ 3 = ξ ^ (1 / 8 : ℝ) * r ^ 3 := by
      rw [mul_pow]
      have hξb3 : (ξ ^ (1 / 24 : ℝ)) ^ 3 = ξ ^ (1 / 8 : ℝ) := by
        rw [rpow_nat_mul ξ hξ0.le (1 / 24) 3]
        norm_num
      rw [hξb3]
    rw [hpow] at hden_ge
    exact hden_ge
  calc
    SpineChain.harmonic (2 * c + 1) ≤ 2500 * (δ * r) ^ 3 := hnum_le
    _ = 2500 * (δ ^ 3 * r ^ 3) := by ring
    _ = 2500 * ξ ^ (5 / 4 : ℝ) * r ^ 3 := by rw [hδ3]; ring
    _ ≤ 10000 * ξ ^ (9 / 8 : ℝ) * (2 * (ξ ^ (1 / 8 : ℝ) * r ^ 3)) := by
      have hRHS_eq : 10000 * ξ ^ (9 / 8 : ℝ) * (2 * (ξ ^ (1 / 8 : ℝ) * r ^ 3)) =
          20000 * ξ ^ (5 / 4 : ℝ) * r ^ 3 := by
        calc
          10000 * ξ ^ (9 / 8 : ℝ) * (2 * (ξ ^ (1 / 8 : ℝ) * r ^ 3))
              = 10000 * (ξ ^ (9 / 8 : ℝ) * ξ ^ (1 / 8 : ℝ)) * (2 * r ^ 3) := by ring
          _ = 10000 * ξ ^ (5 / 4 : ℝ) * (2 * r ^ 3) := by rw [hξsum]
          _ = 20000 * ξ ^ (5 / 4 : ℝ) * r ^ 3 := by ring
      rw [hRHS_eq]
      have hξ54 : 0 ≤ ξ ^ (5 / 4 : ℝ) := (Real.rpow_pos_of_pos hξ0 _).le
      have hr3 : 0 ≤ r ^ 3 := pow_nonneg hr0 3
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num) hξ54) hr3
    _ ≤ 10000 * ξ ^ (9 / 8 : ℝ) * SpineChain.harmonic y := by
      exact mul_le_mul_of_nonneg_left hden_ge' (by positivity)

private lemma eventually_bound (q : ℕ) (hq : 1 ≤ q)
    {C₁ : ℝ} (hC₁ : 0 < C₁)
    (hfirst : ∀ n N h k m c y : ℕ, 1 ≤ n → N ≤ 2 * n → 1 ≤ k → 1 ≤ c → 1 ≤ y →
      ∫⁻ T : IncrementTreeWithEdges n, T.1.witnessCount N h k m c
        ∂(uniformLaw (IncrementTreeWithEdges n) : Measure _) ≤
        ENNReal.ofReal (C₁ * (h / k + 1) *
          ((n : ℝ) ^ (3 / 2 : ℝ) * (h + 1) / (2 * n + 1 - N) *
            (SpineChain.harmonic (2 * c + 1) / SpineChain.harmonic y +
              SpineChain.posProb y ^ m) +
          n * ((k : ℝ) / c ^ 2) ^ 7)))
    (ξ : ℝ) (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1 / q) :
    ∀ᶠ n : ℕ in atTop,
      ∫⁻ T : IncrementTreeWithEdges n,
        T.1.witnessCount (2 * n - n / q) ⌊(q : ℝ) * √n⌋₊
          ⌈ξ * √n⌉₊ ⌊√n / (q : ℝ)⌋₊
          ⌈ξ ^ (5 / 12 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)⌉₊
        ∂(uniformLaw (IncrementTreeWithEdges n) : Measure _) ≤
        ENNReal.ofReal (C₁ * (200000 + 16 * (Nat.factorial 13 : ℝ) * (24 : ℝ) ^ 13) *
          (q : ℝ) ^ 16 * (n : ℝ) * ξ ^ (1 / 12 : ℝ)) := by
  let δ : ℝ := ξ ^ (5 / 12 : ℝ)
  let E : ℝ := (Nat.factorial 13 : ℝ)
  let Kall : ℝ := C₁ * (200000 + 16 * E * (24 : ℝ) ^ 13)
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < (q : ℝ) := by linarith
  have hξbpos : 0 < ξ ^ (1 / 24 : ℝ) := Real.rpow_pos_of_pos hξ0 _
  have hξ12pos : 0 < ξ ^ (1 / 12 : ℝ) := Real.rpow_pos_of_pos hξ0 _
  have hδpos : 0 < δ := by dsimp [δ]; exact Real.rpow_pos_of_pos hξ0 _
  have hKallpos : 0 < Kall := by dsimp [Kall]; positivity
  let M : ℝ := 4 * (q : ℝ) + 4 / ξ + 4 / δ + 4 / ξ ^ (1 / 24 : ℝ)
  have hM_q : 4 * (q : ℝ) ≤ M := by
    dsimp [M]
    have h1 : 0 ≤ 4 / ξ := by positivity
    have h2 : 0 ≤ 4 / δ := by positivity
    have h3 : 0 ≤ 4 / ξ ^ (1 / 24 : ℝ) := by positivity
    linarith
  have hM_ξ : 4 / ξ ≤ M := by
    dsimp [M]
    have h1 : 0 ≤ 4 * (q : ℝ) := by positivity
    have h2 : 0 ≤ 4 / δ := by positivity
    have h3 : 0 ≤ 4 / ξ ^ (1 / 24 : ℝ) := by positivity
    linarith
  have hM_δ : 4 / δ ≤ M := by
    dsimp [M]
    have h1 : 0 ≤ 4 * (q : ℝ) := by positivity
    have h2 : 0 ≤ 4 / ξ := by positivity
    have h3 : 0 ≤ 4 / ξ ^ (1 / 24 : ℝ) := by positivity
    linarith
  have hM_b : 4 / ξ ^ (1 / 24 : ℝ) ≤ M := by
    dsimp [M]
    have h1 : 0 ≤ 4 * (q : ℝ) := by positivity
    have h2 : 0 ≤ 4 / ξ := by positivity
    have h3 : 0 ≤ 4 / δ := by positivity
    linarith
  have htend : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have hR : ∀ᶠ n : ℕ in atTop, M ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
    htend.eventually (eventually_ge_atTop M)
  filter_upwards [hR, eventually_ge_atTop 1] with n hMr hn1
  let r : ℝ := (n : ℝ) ^ (1 / 4 : ℝ)
  have hrM : M ≤ r := hMr
  have hr1 : 1 ≤ r := by
    have hM1 : (1 : ℝ) ≤ M := by
      dsimp [M]
      have h1 : 1 ≤ 4 * (q : ℝ) := by nlinarith
      have h2 : 0 ≤ 4 / ξ := by positivity
      have h3 : 0 ≤ 4 / δ := by positivity
      have h4 : 0 ≤ 4 / ξ ^ (1 / 24 : ℝ) := by positivity
      linarith
    linarith
  have hrpos : 0 < r := by linarith
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := hnpos.le
  have hsqrt : √n = r ^ 2 := by
    dsimp [r]
    exact quarter_sq hn0
  have hr4 : r ^ 4 = (n : ℝ) := by
    dsimp [r]
    exact quarter_pow_four hn0
  have hr_le_r2 : r ≤ r ^ 2 := by nlinarith
  have hr_q : 2 * (q : ℝ) ≤ r := by linarith [hM_q, hq]
  have hr_ξ : 2 / ξ ≤ r := by
    have h24 : 2 / ξ ≤ 4 / ξ := by
      rw [div_le_div_iff₀ hξ0 hξ0]
      nlinarith
    exact h24.trans (hM_ξ.trans hrM)
  have hr_δ : 2 / δ ≤ r := by
    have h24 : 2 / δ ≤ 4 / δ := by
      rw [div_le_div_iff₀ hδpos hδpos]
      nlinarith
    exact h24.trans (hM_δ.trans hrM)
  have hr_b : 2 / ξ ^ (1 / 24 : ℝ) ≤ r := by
    have h24 : 2 / ξ ^ (1 / 24 : ℝ) ≤ 4 / ξ ^ (1 / 24 : ℝ) := by
      rw [div_le_div_iff₀ hξbpos hξbpos]
      nlinarith
    exact h24.trans (hM_b.trans hrM)
  have hq_r : 2 * (q : ℝ) ≤ √n := by
    rw [hsqrt]
    linarith [hr_q, hr_le_r2]
  have hξ_r : 2 ≤ ξ * r := by
    have := (div_le_iff₀ hξ0).mp hr_ξ
    simpa [mul_comm] using this
  have hδ_r : 2 ≤ δ * r := by
    have := (div_le_iff₀ hδpos).mp hr_δ
    simpa [mul_comm] using this
  have hb_r : 2 ≤ ξ ^ (1 / 24 : ℝ) * r := by
    have := (div_le_iff₀ hξbpos).mp hr_b
    simpa [mul_comm] using this
  have hξsqrt : 2 ≤ ξ * √n := by
    rw [hsqrt]
    calc
      2 ≤ ξ * r := hξ_r
      _ ≤ ξ * r ^ 2 := mul_le_mul_of_nonneg_left hr_le_r2 hξ0.le
  have hδr : 2 ≤ δ * r := hδ_r
  have hbr : 2 ≤ ξ ^ (1 / 24 : ℝ) * r := hb_r
  set N : ℕ := 2 * n - n / q with hNdef
  set h : ℕ := ⌊(q : ℝ) * √n⌋₊ with hhdef
  set k : ℕ := ⌈ξ * √n⌉₊ with hkdef
  set m : ℕ := ⌊√n / (q : ℝ)⌋₊ with hmdef
  set c : ℕ := ⌈δ * r⌉₊ with hcdef
  set y : ℕ := ⌈ξ ^ (1 / 24 : ℝ) * r⌉₊ with hydef
  have hNdef' : 2 * n + 1 - N = n / q + 1 := by
    rw [hNdef]
    exact denom_eq n q
  have hk1 : 1 ≤ k := by
    rw [hkdef]
    exact Nat.one_le_ceil_iff.mpr (by positivity)
  have hc1 : 1 ≤ c := by
    rw [hcdef]
    exact Nat.one_le_ceil_iff.mpr (by positivity)
  have hy1 : 1 ≤ y := by
    rw [hydef]
    exact Nat.one_le_ceil_iff.mpr (by positivity)
  have hNle : N ≤ 2 * n := by
    rw [hNdef]
    exact Nat.sub_le _ _
  have hfirst' := hfirst n N h k m c y hn1 hNle hk1 hc1 hy1
  -- Bound on h / k + 1
  have h_floor : (h : ℝ) ≤ (q : ℝ) * √n := by
    rw [hhdef]
    exact Nat.floor_le (by positivity)
  have hk_ceil : ξ * √n ≤ (k : ℝ) := by
    rw [hkdef]
    exact Nat.le_ceil _
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hratio : (h : ℝ) / (k : ℝ) ≤ (q : ℝ) / ξ := by
    rw [div_le_div_iff₀ hkpos hξ0]
    calc
      (h : ℝ) * ξ ≤ ((q : ℝ) * √n) * ξ :=
        mul_le_mul_of_nonneg_right h_floor hξ0.le
      _ = (q : ℝ) * (ξ * √n) := by ring
      _ ≤ (q : ℝ) * (k : ℝ) :=
        mul_le_mul_of_nonneg_left hk_ceil (by positivity)
  have hξle1 : ξ ≤ 1 := by
    have hqinv : 1 / (q : ℝ) ≤ 1 := by
      rw [div_le_one hqpos]
      exact hqR
    exact hξ1.trans hqinv
  have hqξ_ge1 : (1 : ℝ) ≤ (q : ℝ) / ξ := by
    rw [le_div_iff₀ hξ0]
    nlinarith [hξle1, hqR]
  have hdiv : ((h : ℝ) / (k : ℝ) + 1) ≤ 4 * (q : ℝ) / ξ := by
    have hqξ_nonneg : 0 ≤ (q : ℝ) / ξ := by positivity
    calc
      (h : ℝ) / (k : ℝ) + 1 ≤ (q : ℝ) / ξ + 1 := by linarith
      _ ≤ 2 * ((q : ℝ) / ξ) := by linarith
      _ ≤ 4 * ((q : ℝ) / ξ) := by linarith
      _ = 4 * (q : ℝ) / ξ := by ring
  -- Bound on n^(3/2) * (h + 1) / (2 n + 1 - N)
  have hfloor_sqrt : (h : ℝ) + 1 ≤ 2 * ((q : ℝ) * √n) := by
    have hsqrt_ge2 : (2 : ℝ) ≤ √n := by linarith [hq_r, hqR]
    have hqsqrt_ge2 : (2 : ℝ) ≤ (q : ℝ) * √n := by
      have := mul_le_mul hqR hsqrt_ge2 (by norm_num) (by positivity)
      simpa using this
    have hqsqrt_ge1 : (1 : ℝ) ≤ (q : ℝ) * √n := by linarith
    have hle : (h : ℝ) ≤ (q : ℝ) * √n := h_floor
    linarith [hqsqrt_ge1]
  have hcastden : ((2 * n + 1 - N : ℕ) : ℝ) = 2 * (n : ℝ) + 1 - (N : ℝ) := by
    rw [Nat.cast_sub (by omega : N ≤ 2 * n + 1)]
    push_cast
    ring
  have hden_eq : (2 * (n : ℝ) + 1 - (N : ℝ)) = ((n / q : ℕ) : ℝ) + 1 := by
    rw [← hcastden, hNdef']
    push_cast
    ring
  have hden_pos : (0 : ℝ) < (2 * (n : ℝ) + 1 - (N : ℝ)) := by
    rw [hden_eq]
    positivity
  have hden_ge : (n : ℝ) / (q : ℝ) ≤ (2 * (n : ℝ) + 1 - (N : ℝ)) := by
    rw [hden_eq]
    exact div_le_div_add_one n q (by omega)
  have hpowprod : (n : ℝ) ^ (3 / 2 : ℝ) * √n = (n : ℝ) ^ 2 := by
    rw [rpow_three_halves hnpos, hsqrt]
    dsimp only [r] at hr4 ⊢
    calc
      ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 6 * ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 =
          (((n : ℝ) ^ (1 / 4 : ℝ)) ^ 4) ^ 2 := by ring
      _ = (n : ℝ) ^ 2 := by rw [hr4]
  have hsafeCoeff : (n : ℝ) ^ (3 / 2 : ℝ) * ((h : ℝ) + 1) /
        (2 * (n : ℝ) + 1 - (N : ℝ)) ≤ 4 * (q : ℝ) ^ 2 * (n : ℝ) := by
    apply (div_le_iff₀ hden_pos).mpr
    calc
      (n : ℝ) ^ (3 / 2 : ℝ) * ((h : ℝ) + 1)
          ≤ (n : ℝ) ^ (3 / 2 : ℝ) * (2 * ((q : ℝ) * √n)) :=
            mul_le_mul_of_nonneg_left hfloor_sqrt (by positivity)
      _ = 2 * (q : ℝ) * ((n : ℝ) ^ (3 / 2 : ℝ) * √n) := by ring
      _ = 2 * (q : ℝ) * (n : ℝ) ^ 2 := by rw [hpowprod]
      _ ≤ 4 * (q : ℝ) * (n : ℝ) ^ 2 := by
        have h2q : 2 * (q : ℝ) ≤ 4 * (q : ℝ) := by linarith
        exact mul_le_mul_of_nonneg_right h2q (sq_nonneg _)
      _ = 4 * (q : ℝ) ^ 2 * (n : ℝ) * ((n : ℝ) / (q : ℝ)) := by
        field_simp [hqpos.ne']
      _ ≤ 4 * (q : ℝ) ^ 2 * (n : ℝ) * (2 * (n : ℝ) + 1 - (N : ℝ)) := by
        exact mul_le_mul_of_nonneg_left hden_ge (by positivity)
  -- Harmonic ratio
  have hξb2 : (ξ ^ (1 / 24 : ℝ)) ^ 2 = ξ ^ (1 / 12 : ℝ) := by
    rw [rpow_nat_mul ξ hξ0.le (1 / 24) 2]
    norm_num
  have hharm : SpineChain.harmonic (2 * c + 1) / SpineChain.harmonic y ≤
      10000 * ξ ^ (9 / 8 : ℝ) :=
    harmonic_ratio_le ξ hξ0 δ r hrpos.le c y rfl hcdef hydef hy1 hδr hbr
  -- Bound on posProb y ^ m
  have hm_ge : (r ^ 2) / (2 * (q : ℝ)) ≤ (m : ℝ) := by
    let x : ℝ := √n / (q : ℝ)
    have hxeq : x = (r ^ 2) / (q : ℝ) := by dsimp [x]; rw [hsqrt]
    have hxge2 : 2 ≤ x := by
      rw [hxeq]
      have h2q : 2 * (q : ℝ) ≤ r ^ 2 := by linarith [hq_r, hsqrt]
      rw [le_div_iff₀ hqpos]
      exact h2q
    have hxnonneg : 0 ≤ x := le_trans (by norm_num) hxge2
    have hlt : x < (m : ℝ) + 1 := by
      simpa [hmdef] using Nat.lt_floor_add_one x
    have hxsub : x - 1 < (m : ℝ) := by
      have := sub_lt_sub_right hlt 1
      simpa using this
    have hxhalf : x / 2 ≤ (m : ℝ) := by
      have hx1 : x / 2 ≤ x - 1 := by linarith only [hxge2]
      exact hx1.trans hxsub.le
    have hxe : x / 2 = (r ^ 2) / (2 * (q : ℝ)) := by
      rw [hxeq]
      field_simp [hqpos.ne']
    rw [← hxe]
    exact hxhalf
  have hy_le : (y : ℝ) ≤ 2 * (ξ ^ (1 / 24 : ℝ) * r) := by
    rw [hydef]
    have hnonneg : (0 : ℝ) ≤ ξ ^ (1 / 24 : ℝ) * r := by positivity
    have hlt := Nat.ceil_lt_add_one hnonneg
    have hge : 1 ≤ ξ ^ (1 / 24 : ℝ) * r := by linarith only [hbr]
    linarith only [hlt, hge]
  have hA_ge : 1 / (12 * ξ ^ (1 / 12 : ℝ) * r ^ 2) ≤
      2 / (((y : ℝ) + 1) * ((y : ℝ) + 2)) :=
    A_ge ξ r y hy1 hξ12pos hrpos
      (y_denom_le ξ y hy1 r hξb2 hy_le)
  have hmA_ge : 1 / (24 * (q : ℝ) * ξ ^ (1 / 12 : ℝ)) ≤
      (m : ℝ) * (2 / (((y : ℝ) + 1) * ((y : ℝ) + 2))) :=
    hmA_ge q hqpos ξ hξ12pos r hrpos m y hm_ge hA_ge
  have hξpow13 : (ξ ^ (1 / 12 : ℝ)) ^ 13 = ξ ^ (13 / 12 : ℝ) := by
    rw [rpow_nat_mul ξ hξ0.le (1 / 12) 13]
    norm_num
  have hposProb_le : SpineChain.posProb y ^ m ≤
      E * (24 * (q : ℝ)) ^ 13 * ξ ^ (13 / 12 : ℝ) := by
    have h := posProb_pow_le q hqpos ξ hξ0 y m hξpow13 hmA_ge
    simpa [E] using h
  -- Oscillation term
  have hδ2 : δ ^ 2 = ξ ^ (5 / 6 : ℝ) := by
    dsimp [δ]
    rw [rpow_nat_mul ξ hξ0.le (5 / 12) 2]
    norm_num
  have hξ_add_sixth : ξ ^ (1 / 6 : ℝ) * ξ ^ (5 / 6 : ℝ) = ξ := by
    rw [← Real.rpow_add hξ0]
    norm_num
  have hk_le : (k : ℝ) ≤ 2 * (ξ * √n) := by
    rw [hkdef]
    have hnonneg : (0 : ℝ) ≤ ξ * √n :=
      mul_nonneg hξ0.le (Real.sqrt_nonneg _)
    have hlt := Nat.ceil_lt_add_one hnonneg
    have hge : 1 ≤ ξ * √n := by linarith only [hξsqrt]
    linarith only [hlt, hge]
  have hc_ge : δ * r ≤ (c : ℝ) := by
    rw [hcdef]
    exact Nat.le_ceil _
  have hδr_nonneg : 0 ≤ δ * r := mul_nonneg hδpos.le hrpos.le
  have hc2_ge_r : ξ ^ (5 / 6 : ℝ) * r ^ 2 ≤ (c : ℝ) ^ 2 :=
    hc2_ge ξ δ r c hδ2 hδr_nonneg hc_ge
  have hc2_ge : ξ ^ (5 / 6 : ℝ) * √n ≤ (c : ℝ) ^ 2 := by
    rw [hsqrt]
    exact hc2_ge_r
  have hkc_le : (k : ℝ) / (c : ℝ) ^ 2 ≤ 2 * ξ ^ (1 / 6 : ℝ) :=
    kc_ratio_le ξ hξ0 k c (n : ℝ) hξ_add_sixth hk_le hc2_ge hc1
  have hξ6pow : (ξ ^ (1 / 6 : ℝ)) ^ 7 = ξ ^ (7 / 6 : ℝ) := by
    rw [rpow_nat_mul ξ hξ0.le (1 / 6) 7]
    norm_num
  have hosc_le : (n : ℝ) * (((k : ℝ) / (c : ℝ) ^ 2) ^ 7) ≤
      128 * (n : ℝ) * ξ ^ (7 / 6 : ℝ) :=
    osc_bound ξ (n : ℝ) k c hn0 hkc_le hξ6pow
  have hharmonic_nonneg : 0 ≤ SpineChain.harmonic (2 * c + 1) :=
    harmonic_nonneg _
  have hharmratio_nonneg : 0 ≤ SpineChain.harmonic (2 * c + 1) / SpineChain.harmonic y :=
    div_nonneg hharmonic_nonneg (harmonic_pos hy1).le
  have hposProb_nonneg' : 0 ≤ SpineChain.posProb y ^ m :=
    pow_nonneg (posProb_nonneg y) m
  have hk_nonneg : 0 ≤ (h : ℝ) / (k : ℝ) + 1 :=
    add_nonneg (div_nonneg (Nat.cast_nonneg h) hkpos.le) zero_le_one
  have hsafeCoeff0 : 0 ≤ (n : ℝ) ^ (3 / 2 : ℝ) * ((h : ℝ) + 1) /
      (2 * (n : ℝ) + 1 - (N : ℝ)) := by
    have hnum : 0 ≤ (n : ℝ) ^ (3 / 2 : ℝ) * ((h : ℝ) + 1) :=
      mul_nonneg (Real.rpow_nonneg hn0 _) (by positivity)
    exact div_nonneg hnum hden_pos.le
  have hosc_nonneg : 0 ≤ (n : ℝ) * (((k : ℝ) / (c : ℝ) ^ 2) ^ 7) :=
    mul_nonneg hn0 (pow_nonneg (div_nonneg (Nat.cast_nonneg k) (sq_nonneg _)) 7)
  have hQ := combine_bound (q : ℝ) (n : ℝ) ξ E C₁
    ((h : ℝ) / (k : ℝ) + 1)
    ((n : ℝ) ^ (3 / 2 : ℝ) * ((h : ℝ) + 1) / (2 * (n : ℝ) + 1 - (N : ℝ)))
    (SpineChain.harmonic (2 * c + 1) / SpineChain.harmonic y)
    (SpineChain.posProb y ^ m)
    ((n : ℝ) * (((k : ℝ) / (c : ℝ) ^ 2) ^ 7))
    hqR hξ0 hξle1 hn0 (by dsimp [E]; positivity) hC₁.le
    hk_nonneg hdiv hsafeCoeff0 hsafeCoeff hharmratio_nonneg hposProb_nonneg'
    hharm hposProb_le hosc_nonneg hosc_le
  calc
    ∫⁻ T : IncrementTreeWithEdges n, T.1.witnessCount N h k m c
        ∂(uniformLaw (IncrementTreeWithEdges n) : Measure _)
        ≤ ENNReal.ofReal (C₁ * ((h : ℝ) / (k : ℝ) + 1) *
            ((n : ℝ) ^ (3 / 2 : ℝ) * ((h : ℝ) + 1) /
                (2 * (n : ℝ) + 1 - (N : ℝ)) *
                (SpineChain.harmonic (2 * c + 1) / SpineChain.harmonic y +
                  SpineChain.posProb y ^ m) +
              (n : ℝ) * (((k : ℝ) / (c : ℝ) ^ 2) ^ 7))) := hfirst'
    _ ≤ ENNReal.ofReal (C₁ * (200000 + 16 * (Nat.factorial 13 : ℝ) * (24 : ℝ) ^ 13) *
          (q : ℝ) ^ 16 * (n : ℝ) * ξ ^ (1 / 12 : ℝ)) := by
          apply ENNReal.ofReal_le_ofReal
          simpa [E] using hQ

/-- **Witnesses are rare.** For fixed bounds `q` on the height, on the time and on the length of the
segment, the expected number of witnesses is at most `ε n` for `n` large, for a mesh `ξ √n` and an
oscillation `δ n ^ (1 / 4)` that are well chosen. -/
theorem exists_eventually_lintegral_witnessCount_le (q : ℕ) (hq : 1 ≤ q) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ ξ δ : ℝ, 0 < ξ ∧ ξ ≤ 1 / q ∧ 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      ∫⁻ T : IncrementTreeWithEdges n,
        T.1.witnessCount (2 * n - n / q) ⌊q * √n⌋₊ ⌈ξ * √n⌉₊
          ⌊√n / q⌋₊ ⌈δ * (n : ℝ) ^ (1 / 4 : ℝ)⌉₊
        ∂(uniformLaw (IncrementTreeWithEdges n) : Measure _) ≤
        ENNReal.ofReal (ε * n) := by
  obtain ⟨C₁, hC₁pos, hfirst⟩ := exists_lintegral_witnessCount_le 7
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < (q : ℝ) := by linarith
  let E : ℝ := (Nat.factorial 13 : ℝ)
  let Kall : ℝ := C₁ * (200000 + 16 * E * (24 : ℝ) ^ 13)
  have hKallpos : 0 < Kall := by
    dsimp [Kall, E]
    have hfac : (0 : ℝ) < (Nat.factorial 13 : ℝ) := by positivity
    positivity
  let ρ : ℝ := min (1 / ((q : ℝ) + 1)) (ε / (2 * Kall * (q : ℝ) ^ 16))
  have hρpos : 0 < ρ := by
    dsimp [ρ]
    apply lt_min
    · positivity
    · have hq16pos : (0 : ℝ) < (q : ℝ) ^ 16 := pow_pos hqpos 16
      positivity
  let ξ : ℝ := ρ ^ 12
  let δ : ℝ := ξ ^ (5 / 12 : ℝ)
  have hξpos : 0 < ξ := by dsimp [ξ]; positivity
  have hδpos : 0 < δ := by dsimp [δ]; exact Real.rpow_pos_of_pos hξpos _
  have hρle1 : ρ ≤ 1 / ((q : ℝ) + 1) := min_le_left _ _
  have hρle2 : ρ ≤ ε / (2 * Kall * (q : ℝ) ^ 16) := min_le_right _ _
  have hξle : ξ ≤ 1 / (q : ℝ) := by
    have hpowle : ρ ^ 12 ≤ (1 / ((q : ℝ) + 1)) ^ 12 :=
      pow_le_pow_left₀ hρpos.le hρle1 12
    have hbase : (1 : ℝ) ≤ (q : ℝ) + 1 := by linarith
    have hqle : (q : ℝ) ≤ ((q : ℝ) + 1) ^ 12 := by
      have h1 : ((q : ℝ) + 1) ^ 1 ≤ ((q : ℝ) + 1) ^ 12 :=
        pow_le_pow_right₀ (m := 1) (n := 12) hbase (by norm_num)
      have h2 : (q : ℝ) + 1 ≤ ((q : ℝ) + 1) ^ 12 := by simpa using h1
      linarith only [h2]
    have hsmall : (1 / ((q : ℝ) + 1)) ^ 12 ≤ 1 / (q : ℝ) := by
      rw [div_pow, one_pow]
      exact one_div_le_one_div_of_le hqpos hqle
    calc
      ξ = ρ ^ 12 := rfl
      _ ≤ (1 / ((q : ℝ) + 1)) ^ 12 := hpowle
      _ ≤ 1 / (q : ℝ) := hsmall
  have hξρ : ξ ^ (1 / 12 : ℝ) = ρ := by
    dsimp [ξ]
    have hpowr : ρ ^ 12 = ρ ^ (12 : ℝ) := (Real.rpow_natCast ρ 12).symm
    rw [hpowr, ← Real.rpow_mul hρpos.le]
    rw [show (12 : ℝ) * (1 / 12) = 1 by norm_num, Real.rpow_one]
  have hcoef : Kall * (q : ℝ) ^ 16 * ρ ≤ ε := by
    have hq16pos : (0 : ℝ) < (q : ℝ) ^ 16 := pow_pos hqpos 16
    have hdenpos : (0 : ℝ) < 2 * Kall * (q : ℝ) ^ 16 := by positivity
    have hle : Kall * (q : ℝ) ^ 16 * ρ ≤
        Kall * (q : ℝ) ^ 16 * (ε / (2 * Kall * (q : ℝ) ^ 16)) :=
      mul_le_mul_of_nonneg_left hρle2 (by positivity)
    have heq : Kall * (q : ℝ) ^ 16 * (ε / (2 * Kall * (q : ℝ) ^ 16)) = ε / 2 := by
      field_simp [hKallpos.ne', hq16pos.ne']
    linarith only [hle, heq, hε]
  have hb := eventually_bound q hq hC₁pos hfirst ξ hξpos hξle
  refine ⟨ξ, δ, hξpos, hξle, hδpos, ?_⟩
  filter_upwards [hb] with n hn
  refine hn.trans ?_
  apply ENNReal.ofReal_le_ofReal
  calc
    C₁ * (200000 + 16 * (Nat.factorial 13 : ℝ) * (24 : ℝ) ^ 13) *
        (q : ℝ) ^ 16 * (n : ℝ) * ξ ^ (1 / 12 : ℝ)
        = Kall * (q : ℝ) ^ 16 * (n : ℝ) * ρ := by
          dsimp [Kall, E]
          rw [hξρ]
    _ = (n : ℝ) * (Kall * (q : ℝ) ^ 16 * ρ) := by ring
    _ ≤ (n : ℝ) * ε := by
          exact mul_le_mul_of_nonneg_left hcoef (Nat.cast_nonneg n)
    _ = ε * (n : ℝ) := by ring

end BrownianMap.IncrementTree

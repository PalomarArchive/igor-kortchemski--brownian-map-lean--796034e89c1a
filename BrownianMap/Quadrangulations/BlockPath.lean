/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Quadrangulations.SpineChain
public import BrownianMap.Probability.WalkProfile
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.List.ChainOfFn
public import Mathlib.Data.List.GetD
public import Mathlib.Analysis.Normed.Group.Uniform

/-!
# The path of a block

Eligible indices along a path of the spine chain, and a uniform lower bound for the probability that
a path has many of them.
-/

@[expose] public section

open scoped ENNReal NNReal

namespace BrownianMap
namespace SpineChain

/-- The parameters of a block: the thresholds of a good scale, in units of the scale. -/
structure BlockParam where
  /-- The level reached before an eligible index. -/
  K : ℝ
  /-- The level not reached before the low point. -/
  U : ℝ
  /-- The level at which the block ends. -/
  D : ℝ
  /-- The lower bound of the states at eligible indices. -/
  β₁ : ℝ
  /-- The upper bound of the states at eligible indices. -/
  β₂ : ℝ
  /-- The level of the low point after an eligible index. -/
  v : ℝ
  one_lt_K : 1 < K
  K_lt_U : K < U
  U_lt_D : U < D
  β₁_pos : 0 < β₁
  β₁_lt_β₂ : β₁ < β₂
  β₂_le_U : β₂ ≤ U
  v_pos : 0 < v

/-- The index `i` of the path that visits the states of `s` is eligible at scale `R`: its state is
in the prescribed window, a state above `K R` was visited before, and a state below `v R` is visited
after, before any state above `U R`. -/
def BlockParam.Eligible (θ : BlockParam) (R : ℝ) (s : List ℕ) (i : ℕ) : Prop :=
  i < s.length ∧ θ.β₁ * R < s.getD i 0 ∧ s.getD i 0 < θ.β₂ * R ∧
    (∃ j < i, θ.K * R < s.getD j 0) ∧
    ∃ k, i < k ∧ k < s.length ∧ s.getD k 0 < θ.v * R ∧
      ∀ j ≤ k, s.getD j 0 ≤ θ.U * R

namespace BlockPath

private def ramp (c t : ℝ) : ℝ := max 0 (min (t - c) 1)

private lemma lipschitz_ramp (c : ℝ) : LipschitzWith 1 (ramp c) := by
  simpa only [ramp, id_eq, add_zero] using!
    ((LipschitzWith.id.sub (LipschitzWith.const c)).min_const 1).const_max 0

private lemma lipschitz_mul_ramp (a c : ℝ) :
    LipschitzWith ⟨|a|, abs_nonneg a⟩ (fun t => a * ramp c t) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul]
  change |a| * |ramp c x - ramp c y| ≤ |a| * |x - y|
  simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using!
    mul_le_mul_of_nonneg_left ((lipschitz_ramp c).dist_le_mul x y) (abs_nonneg a)

private noncomputable def profile (θ : BlockParam) (t : ℝ) : ℝ :=
  let W := (θ.K + θ.U) / 2
  let B := (θ.β₁ + θ.β₂) / 2
  let w := min (θ.v / 2) (1 / 2)
  let E := (θ.U + θ.D) / 2
  (W - 1) * ramp 0 t + (B - W) * ramp 1 t +
    (w - B) * ramp 3 t + (E - w) * ramp 4 t

private lemma profile_zero (θ : BlockParam) : profile θ 0 = 0 := by
  norm_num [profile, ramp]

private lemma profile_one (θ : BlockParam) : profile θ 1 = (θ.K + θ.U) / 2 - 1 := by
  norm_num [profile, ramp]

private lemma profile_four (θ : BlockParam) :
    profile θ 4 = min (θ.v / 2) (1 / 2) - 1 := by
  norm_num [profile, ramp]

private lemma profile_five (θ : BlockParam) : profile θ 5 = (θ.U + θ.D) / 2 - 1 := by
  norm_num [profile, ramp]

private noncomputable def profileM (θ : BlockParam) : ℝ≥0 :=
  let W := (θ.K + θ.U) / 2
  let B := (θ.β₁ + θ.β₂) / 2
  let w := min (θ.v / 2) (1 / 2)
  let E := (θ.U + θ.D) / 2
  ⟨|W - 1|, abs_nonneg _⟩ + ⟨|B - W|, abs_nonneg _⟩ +
    ⟨|w - B|, abs_nonneg _⟩ + ⟨|E - w|, abs_nonneg _⟩

private lemma lipschitz_profile (θ : BlockParam) : LipschitzWith (profileM θ) (profile θ) := by
  exact (((lipschitz_mul_ramp ((θ.K + θ.U) / 2 - 1) 0).add
    (lipschitz_mul_ramp ((θ.β₁ + θ.β₂) / 2 - (θ.K + θ.U) / 2) 1)).add
    (lipschitz_mul_ramp (min (θ.v / 2) (1 / 2) - (θ.β₁ + θ.β₂) / 2) 3)).add
    (lipschitz_mul_ramp ((θ.U + θ.D) / 2 - min (θ.v / 2) (1 / 2)) 4)

private lemma ramp_of_le {c t : ℝ} (h : t ≤ c) : ramp c t = 0 := by
  simp [ramp, min_eq_left (by linarith : t - c ≤ 1), max_eq_left (by linarith : t - c ≤ 0)]

private lemma ramp_of_ge {c t : ℝ} (h : c + 1 ≤ t) : ramp c t = 1 := by
  simp [ramp, min_eq_right (by linarith : 1 ≤ t - c)]

private noncomputable def lowLevel (θ : BlockParam) : ℝ :=
  min (min (θ.v / 2) (1 / 2)) ((θ.β₁ + θ.β₂) / 2)

private lemma ramp_nonneg (c t : ℝ) : 0 ≤ ramp c t := max_le_iff.mp le_rfl |>.1

private lemma ramp_le_one (c t : ℝ) : ramp c t ≤ 1 := by
  exact max_le (by norm_num) (min_le_right _ _)

private lemma profile_middle (θ : BlockParam) {t : ℝ} (ht₀ : 2 ≤ t) (ht₁ : t ≤ 3) :
    profile θ t = (θ.β₁ + θ.β₂) / 2 - 1 := by
  simp only [profile]
  rw [ramp_of_ge (by linarith : (0 : ℝ) + 1 ≤ t),
    ramp_of_ge (by linarith : (1 : ℝ) + 1 ≤ t),
    ramp_of_le (by linarith : t ≤ 3), ramp_of_le (by linarith : t ≤ 4)]
  ring

private lemma lowLevel_pos (θ : BlockParam) : 0 < lowLevel θ := by
  exact lt_min (lt_min (div_pos θ.v_pos (by norm_num)) (by norm_num))
    (by linarith [θ.β₁_pos, θ.β₁_lt_β₂])

private lemma profile_bounds (θ : BlockParam) {t : ℝ} (_ht₀ : 0 ≤ t) (_ht₁ : t ≤ 5) :
    lowLevel θ - 1 ≤ profile θ t ∧ profile θ t ≤ (θ.U + θ.D) / 2 - 1 := by
  let W := (θ.K + θ.U) / 2
  let B := (θ.β₁ + θ.β₂) / 2
  let w := min (θ.v / 2) (1 / 2)
  let E := (θ.U + θ.D) / 2
  let q := lowLevel θ
  have hK : 1 < W := by dsimp [W]; linarith [θ.one_lt_K, θ.K_lt_U]
  have hB : 0 < B := by dsimp [B]; linarith [θ.β₁_pos, θ.β₁_lt_β₂]
  have hw : 0 < w := by dsimp [w]; exact lt_min (div_pos θ.v_pos (by norm_num)) (by norm_num)
  have hq1 : q ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hqW : q ≤ W := by
    dsimp [W] at hK ⊢
    linarith
  have hqB : q ≤ B := min_le_right _ _
  have hqw : q ≤ w := min_le_left _ _
  have hwE : w < E := by
    have hw' : w ≤ 1 / 2 := min_le_right _ _
    dsimp [E]
    linarith [θ.one_lt_K, θ.K_lt_U, θ.U_lt_D]
  have hWE : W < E := by dsimp [W, E]; linarith [θ.K_lt_U, θ.U_lt_D]
  have hBupper : B < θ.β₂ := by dsimp [B]; linarith [θ.β₁_lt_β₂]
  have hBE : B < E := by dsimp [E]; linarith [θ.β₂_le_U, θ.U_lt_D]
  change q - 1 ≤ profile θ t ∧ profile θ t ≤ E - 1
  rcases le_total t 1 with ht1 | ht1
  · rw [show profile θ t = (W - 1) * ramp 0 t by
      simp only [profile]
      rw [ramp_of_le (by linarith : t ≤ 1), ramp_of_le (by linarith : t ≤ 3),
        ramp_of_le (by linarith : t ≤ 4)]
      ring]
    have hr := ramp_nonneg 0 t
    have hr1 := ramp_le_one 0 t
    constructor <;>
      nlinarith [mul_nonneg (sub_nonneg.mpr hK.le) hr,
        mul_nonneg (sub_nonneg.mpr hK.le) (sub_nonneg.mpr hr1)]
  rcases le_total t 2 with ht2 | ht2
  · rw [show profile θ t = (W - 1) + (B - W) * ramp 1 t by
      simp only [profile]
      rw [ramp_of_ge (by linarith : (0 : ℝ) + 1 ≤ t),
        ramp_of_le (by linarith : t ≤ 3), ramp_of_le (by linarith : t ≤ 4)]
      ring]
    have hr := ramp_nonneg 1 t
    have hr1 := ramp_le_one 1 t
    constructor <;>
      nlinarith [mul_nonneg (sub_nonneg.mpr hr1) (sub_nonneg.mpr hqW),
        mul_nonneg hr (sub_nonneg.mpr hqB),
        mul_nonneg (sub_nonneg.mpr hr1) (sub_nonneg.mpr hWE.le),
        mul_nonneg hr (sub_nonneg.mpr hBE.le)]
  rcases le_total t 3 with ht3 | ht3
  · rw [show profile θ t = B - 1 by exact profile_middle θ ht2 ht3]
    constructor <;> linarith
  rcases le_total t 4 with ht4 | ht4
  · rw [show profile θ t = (B - 1) + (w - B) * ramp 3 t by
      simp only [profile]
      rw [ramp_of_ge (by linarith : (0 : ℝ) + 1 ≤ t),
        ramp_of_ge (by linarith : (1 : ℝ) + 1 ≤ t), ramp_of_le (by linarith : t ≤ 4)]
      ring]
    have hr := ramp_nonneg 3 t
    have hr1 := ramp_le_one 3 t
    constructor <;>
      nlinarith [mul_nonneg (sub_nonneg.mpr hr1) (sub_nonneg.mpr hqB),
        mul_nonneg hr (sub_nonneg.mpr hqw),
        mul_nonneg (sub_nonneg.mpr hr1) (sub_nonneg.mpr hBE.le),
        mul_nonneg hr (sub_nonneg.mpr hwE.le)]
  · rw [show profile θ t = (w - 1) + (E - w) * ramp 4 t by
      simp only [profile]
      rw [ramp_of_ge (by linarith : (0 : ℝ) + 1 ≤ t),
        ramp_of_ge (by linarith : (1 : ℝ) + 1 ≤ t),
        ramp_of_ge (by linarith : (3 : ℝ) + 1 ≤ t)]
      ring]
    have hr := ramp_nonneg 4 t
    have hr1 := ramp_le_one 4 t
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hwE.le) hr,
      mul_nonneg (sub_nonneg.mpr hwE.le) (sub_nonneg.mpr hr1)]

private noncomputable def preLevel (θ : BlockParam) : ℝ :=
  max 1 (max ((θ.K + θ.U) / 2)
    (max ((θ.β₁ + θ.β₂) / 2) (min (θ.v / 2) (1 / 2))))

private lemma preLevel_lt (θ : BlockParam) : preLevel θ < θ.U := by
  have h1U : 1 < θ.U := by linarith [θ.one_lt_K, θ.K_lt_U]
  have hWU : (θ.K + θ.U) / 2 < θ.U := by linarith [θ.K_lt_U]
  have hBU : (θ.β₁ + θ.β₂) / 2 < θ.U := by
    have hB : (θ.β₁ + θ.β₂) / 2 < θ.β₂ := by linarith [θ.β₁_lt_β₂]
    linarith [θ.β₂_le_U]
  have hwU : min (θ.v / 2) (1 / 2) < θ.U := by
    have hw : min (θ.v / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
    linarith
  exact max_lt h1U (max_lt hWU (max_lt hBU hwU))

private lemma profile_le_preLevel (θ : BlockParam) {t : ℝ}
    (_ht₀ : 0 ≤ t) (_ht₁ : t ≤ 4) :
    profile θ t ≤ preLevel θ - 1 := by
  let W := (θ.K + θ.U) / 2
  let B := (θ.β₁ + θ.β₂) / 2
  let w := min (θ.v / 2) (1 / 2)
  let P := preLevel θ
  have h1P : 1 ≤ P := le_max_left _ _
  have hWP : W ≤ P := (le_max_left _ _).trans (le_max_right _ _)
  have hBP : B ≤ P := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hwP : w ≤ P := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  change profile θ t ≤ P - 1
  rcases le_total t 1 with ht1 | ht1
  · rw [show profile θ t = (W - 1) * ramp 0 t by
      simp only [profile]
      rw [ramp_of_le (by linarith : t ≤ 1), ramp_of_le (by linarith : t ≤ 3),
        ramp_of_le (by linarith : t ≤ 4)]
      ring]
    have hr := ramp_nonneg 0 t
    have hr1 := ramp_le_one 0 t
    have hW0 : 0 ≤ W - 1 := by dsimp [W]; linarith [θ.one_lt_K, θ.K_lt_U]
    nlinarith [mul_nonneg hW0 (sub_nonneg.mpr hr1)]
  rcases le_total t 2 with ht2 | ht2
  · rw [show profile θ t = (W - 1) + (B - W) * ramp 1 t by
      simp only [profile]
      rw [ramp_of_ge (by linarith : (0 : ℝ) + 1 ≤ t),
        ramp_of_le (by linarith : t ≤ 3), ramp_of_le (by linarith : t ≤ 4)]
      ring]
    have hr := ramp_nonneg 1 t
    have hr1 := ramp_le_one 1 t
    nlinarith [mul_nonneg (sub_nonneg.mpr hr1) (sub_nonneg.mpr hWP),
      mul_nonneg hr (sub_nonneg.mpr hBP)]
  rcases le_total t 3 with ht3 | ht3
  · rw [show profile θ t = B - 1 by exact profile_middle θ ht2 ht3]
    linarith
  · rw [show profile θ t = (B - 1) + (w - B) * ramp 3 t by
      simp only [profile]
      rw [ramp_of_ge (by linarith : (0 : ℝ) + 1 ≤ t),
        ramp_of_ge (by linarith : (1 : ℝ) + 1 ≤ t), ramp_of_le (by linarith : t ≤ 4)]
      ring]
    have hr := ramp_nonneg 3 t
    have hr1 := ramp_le_one 3 t
    nlinarith [mul_nonneg (sub_nonneg.mpr hr1) (sub_nonneg.mpr hBP),
      mul_nonneg hr (sub_nonneg.mpr hwP)]

private lemma harmonic_mono {a b : ℕ} (h : a ≤ b) : harmonic a ≤ harmonic b := by
  unfold harmonic
  gcongr

private lemma signWalk_succ {N : ℕ} (ε : Fin N → SignType) (i : ℕ) :
    signWalk ε (i + 1) = signWalk ε i + if h : i < N then (ε ⟨i, h⟩ : ℤ) else 0 := by
  classical
  unfold signWalk
  calc
    (∑ j : Fin N, if j.1 < i + 1 then (ε j : ℤ) else 0) =
        ∑ j : Fin N, ((if j.1 < i then (ε j : ℤ) else 0) +
          if j.1 = i then (ε j : ℤ) else 0) := by
      apply Finset.sum_congr rfl
      intro j hj
      by_cases h₁ : j.1 < i <;> by_cases h₂ : j.1 = i <;> simp [h₁, h₂] <;> omega
    _ = (∑ j : Fin N, if j.1 < i then (ε j : ℤ) else 0) +
        ∑ j : Fin N, if j.1 = i then (ε j : ℤ) else 0 := Finset.sum_add_distrib
    _ = _ := by
      by_cases h : i < N
      · congr 1
        rw [Finset.sum_eq_single_of_mem ⟨i, h⟩ (Finset.mem_univ _)]
        · simp only [h, ite_true, dite_eq_left]
        · intro j hj hji
          simp only [ite_eq_right_iff]
          intro hval
          exact (hji (Fin.ext hval)).elim
      · simp only [h]
        congr 1
        apply Finset.sum_eq_zero
        intro j hj
        simp only [ite_eq_right_iff]
        intro hval
        exact (h (hval ▸ j.isLt)).elim

private def walkPath (a N : ℕ) (ε : Fin N → SignType) : List ℕ :=
  List.ofFn fun j : Fin N => ((a : ℤ) + signWalk ε (j.1 + 1)).toNat

private lemma length_walkPath (a N : ℕ) (ε : Fin N → SignType) :
    (walkPath a N ε).length = N := by
  simp [walkPath]

private lemma getD_walkPath (a N : ℕ) (ε : Fin N → SignType) (i : ℕ) (hi : i ≤ N) :
    (a :: walkPath a N ε).getD i 0 = ((a : ℤ) + signWalk ε i).toNat := by
  cases i with
  | zero => simp [signWalk]
  | succ i =>
      have hiN : i < N := by omega
      rw [List.getD_cons_succ]
      rw [List.getD_eq_getElem _ _ (by simp [walkPath, hiN])]
      simp [walkPath]

private lemma isChain_walkPath (a N : ℕ) (ε : Fin N → SignType) :
    (a :: walkPath a N ε).IsChain fun i j => i ≤ j + 1 ∧ j ≤ i + 1 := by
  rw [List.isChain_iff_getElem]
  intro i hi
  have hiN : i < N := by simpa [walkPath] using hi
  have heq (j : ℕ) (hj : j < (a :: walkPath a N ε).length) :
      (a :: walkPath a N ε)[j] = ((a : ℤ) + signWalk ε j).toNat := by
    rw [← List.getD_eq_getElem _ _ hj]
    exact getD_walkPath a N ε j (by simpa [walkPath] using Nat.le_of_lt_succ hj)
  rw [heq i (by omega), heq (i + 1) hi]
  have hs := signWalk_succ ε i
  simp only [hiN, dite_eq_left] at hs
  rw [hs]
  generalize ε ⟨i, hiN⟩ = s
  cases s <;> simp <;> omega

private lemma profile_dist_nat (θ : BlockParam) {R : ℝ} (hR : 1 ≤ R)
    (c : ℝ) (i : ℕ) (hi : |(i : ℝ) / R ^ 2 - c| ≤ 1 / R ^ 2) :
    R * |profile θ ((i : ℝ) / R ^ 2) - profile θ c| ≤ (profileM θ : ℝ) / R := by
  have hRpos : 0 < R := by linarith
  have hR2 : 0 < R ^ 2 := by positivity
  have hL := (lipschitz_profile θ).dist_le_mul ((i : ℝ) / R ^ 2) c
  rw [Real.dist_eq, Real.dist_eq] at hL
  calc
    R * |profile θ ((i : ℝ) / R ^ 2) - profile θ c| ≤
        R * ((profileM θ : ℝ) * |(i : ℝ) / R ^ 2 - c|) :=
      mul_le_mul_of_nonneg_left hL hRpos.le
    _ ≤ R * ((profileM θ : ℝ) * (1 / R ^ 2)) := by
      gcongr
    _ = (profileM θ : ℝ) / R := by
      field_simp

private lemma tube_close (θ : BlockParam) {δ R : ℝ} (_hδ : 0 < δ)
    (hq : 2 * δ ≤ lowLevel θ) (hR : 1 ≤ R) (hRq : 2 ≤ lowLevel θ * R)
    (hδR : 1 ≤ δ * R) {N : ℕ} (hN : (N : ℝ) ≤ 5 * R ^ 2)
    (ε : Fin N → SignType)
    (hnear : ∀ i ≤ N, |(signWalk ε i : ℝ) - R * profile θ (i / R ^ 2)| ≤ δ * R)
    {i : ℕ} (hi : i ≤ N) :
    |(((⌈R⌉₊ :: walkPath ⌈R⌉₊ N ε).getD i 0 : ℕ) : ℝ) -
      R * (1 + profile θ (i / R ^ 2))| ≤ 2 * δ * R := by
  have hRpos : 0 < R := by linarith
  have hR2 : 0 < R ^ 2 := by positivity
  have hiR : (i : ℝ) ≤ 5 * R ^ 2 := (Nat.cast_le.mpr hi).trans hN
  have ht0 : 0 ≤ (i : ℝ) / R ^ 2 := by positivity
  have ht5 : (i : ℝ) / R ^ 2 ≤ 5 := by
    apply (div_le_iff₀ hR2).2
    nlinarith
  have hp := (profile_bounds θ ht0 ht5).1
  have hceil := Nat.le_ceil R
  have hceil' := Nat.ceil_lt_add_one (by linarith : 0 ≤ R)
  have hn := neg_le_of_abs_le (hnear i hi)
  have hqR : 2 * δ * R ≤ lowLevel θ * R := by nlinarith
  have hnonnegR : 0 ≤ (⌈R⌉₊ : ℝ) + (signWalk ε i : ℝ) := by
    nlinarith
  have hnonneg : 0 ≤ (⌈R⌉₊ : ℤ) + signWalk ε i := by exact_mod_cast hnonnegR
  rw [getD_walkPath _ _ _ _ hi]
  rw [show (((((⌈R⌉₊ : ℤ) + signWalk ε i).toNat : ℕ) : ℝ)) =
      (⌈R⌉₊ : ℝ) + (signWalk ε i : ℝ) by
    exact_mod_cast Int.toNat_of_nonneg hnonneg]
  calc
    |(⌈R⌉₊ : ℝ) + (signWalk ε i : ℝ) - R * (1 + profile θ (i / R ^ 2))| =
        |((signWalk ε i : ℝ) - R * profile θ (i / R ^ 2)) + ((⌈R⌉₊ : ℝ) - R)| := by
      congr 1
      ring
    _ ≤ |(signWalk ε i : ℝ) - R * profile θ (i / R ^ 2)| + |(⌈R⌉₊ : ℝ) - R| :=
      abs_add_le _ _
    _ ≤ 2 * δ * R := by
      have hceilAbs : |(⌈R⌉₊ : ℝ) - R| ≤ 1 := by
        rw [abs_of_nonneg (by linarith : 0 ≤ (⌈R⌉₊ : ℝ) - R)]
        linarith
      nlinarith [hnear i hi]

private lemma tube_close_node (θ : BlockParam) {δ R : ℝ} (hδ : 0 < δ)
    (hq : 2 * δ ≤ lowLevel θ) (hR : 1 ≤ R) (hRq : 2 ≤ lowLevel θ * R)
    (hδR : 1 ≤ δ * R) (hM : (profileM θ : ℝ) ≤ δ * R ^ 2)
    {N : ℕ} (hN : (N : ℝ) ≤ 5 * R ^ 2) (ε : Fin N → SignType)
    (hnear : ∀ i ≤ N, |(signWalk ε i : ℝ) - R * profile θ (i / R ^ 2)| ≤ δ * R)
    (c : ℝ) {i : ℕ} (hi : i ≤ N) (hit : |(i : ℝ) / R ^ 2 - c| ≤ 1 / R ^ 2) :
    |(((⌈R⌉₊ :: walkPath ⌈R⌉₊ N ε).getD i 0 : ℕ) : ℝ) -
      R * (1 + profile θ c)| ≤ 3 * δ * R := by
  have hRpos : 0 < R := by linarith
  have hclose := tube_close θ hδ hq hR hRq hδR hN ε hnear hi
  have hdist := profile_dist_nat θ hR c i hit
  have hMR : (profileM θ : ℝ) / R ≤ δ * R := by
    apply (div_le_iff₀ hRpos).2
    nlinarith
  have hp : |R * (profile θ ((i : ℝ) / R ^ 2) - profile θ c)| ≤ (profileM θ : ℝ) / R := by
    rw [abs_mul, abs_of_nonneg hRpos.le]
    exact hdist
  calc
    |(((⌈R⌉₊ :: walkPath ⌈R⌉₊ N ε).getD i 0 : ℕ) : ℝ) - R * (1 + profile θ c)| =
        |((((⌈R⌉₊ :: walkPath ⌈R⌉₊ N ε).getD i 0 : ℕ) : ℝ) -
          R * (1 + profile θ ((i : ℝ) / R ^ 2))) +
          R * (profile θ ((i : ℝ) / R ^ 2) - profile θ c)| := by
      congr 1
      ring
    _ ≤ |(((⌈R⌉₊ :: walkPath ⌈R⌉₊ N ε).getD i 0 : ℕ) : ℝ) -
          R * (1 + profile θ ((i : ℝ) / R ^ 2))| +
          |R * (profile θ ((i : ℝ) / R ^ 2) - profile θ c)| := abs_add_le _ _
    _ ≤ 3 * δ * R := by nlinarith

private lemma tube_global_bounds (θ : BlockParam) {δ R : ℝ} (hδ : 0 < δ)
    (hq : 2 * δ ≤ lowLevel θ) (hR : 1 ≤ R) (hRq : 2 ≤ lowLevel θ * R)
    (hδR : 1 ≤ δ * R) {N : ℕ} (hN : (N : ℝ) ≤ 5 * R ^ 2)
    (ε : Fin N → SignType)
    (hnear : ∀ i ≤ N, |(signWalk ε i : ℝ) - R * profile θ (i / R ^ 2)| ≤ δ * R)
    {i : ℕ} (hi : i ≤ N) :
    (lowLevel θ - 2 * δ) * R ≤
        (((⌈R⌉₊ :: walkPath ⌈R⌉₊ N ε).getD i 0 : ℕ) : ℝ) ∧
      (((⌈R⌉₊ :: walkPath ⌈R⌉₊ N ε).getD i 0 : ℕ) : ℝ) ≤
        ((θ.U + θ.D) / 2 + 2 * δ) * R := by
  have hRpos : 0 < R := by linarith
  have hR2 : 0 < R ^ 2 := by positivity
  have hiR : (i : ℝ) ≤ 5 * R ^ 2 := (Nat.cast_le.mpr hi).trans hN
  have ht0 : 0 ≤ (i : ℝ) / R ^ 2 := by positivity
  have ht5 : (i : ℝ) / R ^ 2 ≤ 5 := by
    apply (div_le_iff₀ hR2).2
    nlinarith
  have hp := profile_bounds θ ht0 ht5
  have hc := abs_le.mp (tube_close θ hδ hq hR hRq hδR hN ε hnear hi)
  constructor <;> nlinarith

private lemma tube_window (θ : BlockParam) {δ R : ℝ} (hδ : 0 < δ)
    (hq : 2 * δ ≤ lowLevel θ) (hR : 1 ≤ R) (hRq : 2 ≤ lowLevel θ * R)
    (hδR : 1 ≤ δ * R)
    ( _hδ₁ : 2 * δ < (θ.β₁ + θ.β₂) / 2 - θ.β₁)
    (_hδ₂ : 2 * δ < θ.β₂ - (θ.β₁ + θ.β₂) / 2)
    {N : ℕ} (hN : (N : ℝ) ≤ 5 * R ^ 2) (ε : Fin N → SignType)
    (hnear : ∀ i ≤ N, |(signWalk ε i : ℝ) - R * profile θ (i / R ^ 2)| ≤ δ * R)
    {i : ℕ} (hi : i ≤ N) (hi₂ : 2 ≤ (i : ℝ) / R ^ 2) (hi₃ : (i : ℝ) / R ^ 2 ≤ 3) :
    θ.β₁ * R < (((⌈R⌉₊ :: walkPath ⌈R⌉₊ N ε).getD i 0 : ℕ) : ℝ) ∧
      (((⌈R⌉₊ :: walkPath ⌈R⌉₊ N ε).getD i 0 : ℕ) : ℝ) < θ.β₂ * R := by
  have hRpos : 0 < R := by linarith
  have hp := profile_middle θ hi₂ hi₃
  have hc := abs_le.mp (tube_close θ hδ hq hR hRq hδR hN ε hnear hi)
  rw [hp] at hc
  constructor <;> nlinarith

private lemma tube_before (θ : BlockParam) {δ R : ℝ} (hδ : 0 < δ)
    (hq : 2 * δ ≤ lowLevel θ) (hR : 1 ≤ R) (hRq : 2 ≤ lowLevel θ * R)
    (hδR : 1 ≤ δ * R) (hδU : 2 * δ ≤ θ.U - preLevel θ)
    {N : ℕ} (hN : (N : ℝ) ≤ 5 * R ^ 2) (ε : Fin N → SignType)
    (hnear : ∀ i ≤ N, |(signWalk ε i : ℝ) - R * profile θ (i / R ^ 2)| ≤ δ * R)
    {i : ℕ} (hi : i ≤ N) (hi₄ : (i : ℝ) / R ^ 2 ≤ 4) :
    (((⌈R⌉₊ :: walkPath ⌈R⌉₊ N ε).getD i 0 : ℕ) : ℝ) ≤ θ.U * R := by
  have hRpos : 0 < R := by linarith
  have hR2 : 0 < R ^ 2 := by positivity
  have ht0 : 0 ≤ (i : ℝ) / R ^ 2 := by positivity
  have hp := profile_le_preLevel θ ht0 hi₄
  have hc := abs_le.mp (tube_close θ hδ hq hR hRq hδR hN ε hnear hi)
  nlinarith

private lemma getLast_cons_getD (a : ℕ) (l : List ℕ) :
    (a :: l).getLast (by simp) = (a :: l).getD l.length 0 := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih =>
      simp only [List.getLast_cons_cons, List.length_cons, List.getD_cons_succ]
      exact ih b

private lemma getLast_cons_walkPath (a N : ℕ) (ε : Fin N → SignType) :
    (a :: walkPath a N ε).getLast (by simp) = (a :: walkPath a N ε).getD N 0 := by
  simpa only [length_walkPath] using getLast_cons_getD a (walkPath a N ε)

private lemma pathProb_nonneg_aux (a : ℕ) (l : List ℕ) : 0 ≤ pathProb a l := by
  induction l generalizing a with
  | nil => simp [pathProb]
  | cons j l ih => exact mul_nonneg (prob_nonneg _ _) (ih j)

private lemma tube_pathProb_lower (θ : BlockParam) {δ R : ℝ} (hδ : 0 < δ)
    (hq : 4 * δ ≤ lowLevel θ) (hR : 1 ≤ R) (hRq : 2 ≤ lowLevel θ * R)
    (hRm : 1 ≤ (lowLevel θ / 2 - 2 * δ) * R) (hδR : 1 ≤ δ * R)
    {N : ℕ} (hN : (N : ℝ) ≤ 5 * R ^ 2)
    (ε : Fin N → SignType)
    (hnear : ∀ i ≤ N, |(signWalk ε i : ℝ) - R * profile θ (i / R ^ 2)| ≤ δ * R)
    (hlast : ⌈R⌉₊ ≤ (⌈R⌉₊ :: walkPath ⌈R⌉₊ N ε).getD N 0) :
    ENNReal.ofReal (Real.exp (-(40 / lowLevel θ ^ 2)) * (1 / 3) ^ N) ≤
      ENNReal.ofReal (pathProb ⌈R⌉₊ (walkPath ⌈R⌉₊ N ε)) := by
  let q := lowLevel θ
  let m := ⌈q * R / 2⌉₊
  let a := ⌈R⌉₊
  let l := walkPath a N ε
  have hq0 : 0 < q := lowLevel_pos θ
  have hR0 : 0 < R := by linarith
  have hq2 : 2 * δ ≤ q := by dsimp [q]; linarith
  have hmReal : (m : ℝ) < q * R / 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hmLower : q * R / 2 ≤ (m : ℝ) := Nat.le_ceil _
  have hmNat : 0 < m := Nat.ceil_pos.mpr (by positivity)
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast hmNat
  have hm : 1 ≤ m := by omega
  have hle (i : ℕ) (hi : i < (a :: l).length) : m ≤ (a :: l).getD i 0 := by
    have hiN : i ≤ N := by simpa [l, length_walkPath] using Nat.le_of_lt_succ hi
    have hb := (tube_global_bounds θ hδ hq2 hR hRq hδR hN ε hnear hiN).1
    have hlow : q * R / 2 + 1 ≤ (((a :: l).getD i 0 : ℕ) : ℝ) := by
      dsimp [a, l, q] at hb hRm ⊢
      nlinarith
    have hm' : (m : ℝ) ≤ (((a :: l).getD i 0 : ℕ) : ℝ) := hmReal.le.trans hlow
    exact_mod_cast hm'
  have hchain : (a :: l).IsChain fun i j => i ≤ j + 1 ∧ j ≤ i + 1 := isChain_walkPath a N ε
  have hbase := le_pathProb a m hm l hchain (fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    rw [← List.getD_eq_getElem _ _ hi]
    exact hle i hi)
  have hlen : l.length = N := length_walkPath a N ε
  rw [hlen] at hbase
  have hlast' : a ≤ (a :: l).getLast (by simp) := by
    rw [getLast_cons_walkPath]
    exact hlast
  have ha : 1 ≤ a := by
    have hRa : (1 : ℝ) ≤ (a : ℝ) := hR.trans (Nat.le_ceil R)
    exact_mod_cast hRa
  have hharmonic_pos : 0 < harmonic a := by
    simp [harmonic]
    positivity
  have hratio : 1 ≤ harmonic ((a :: l).getLast (by simp)) / harmonic a := by
    apply (one_le_div hharmonic_pos).2
    exact harmonic_mono hlast'
  have hexpArg : 2 * (N : ℝ) / (m : ℝ) ^ 2 ≤ 40 / q ^ 2 := by
    have hmq : q ^ 2 * R ^ 2 ≤ 4 * (m : ℝ) ^ 2 := by
      nlinarith [sq_nonneg (q * R / 2), sq_nonneg ((m : ℝ) - q * R / 2)]
    have hNq : (N : ℝ) * q ^ 2 ≤ 5 * R ^ 2 * q ^ 2 := by nlinarith [sq_nonneg q]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith
  have hexp : Real.exp (-(40 / q ^ 2)) ≤ Real.exp (-(2 * (N : ℝ) / (m : ℝ) ^ 2)) :=
    Real.exp_le_exp.mpr (neg_le_neg hexpArg)
  have hreal : Real.exp (-(40 / q ^ 2)) * (1 / 3) ^ N ≤ pathProb a l := by
    calc
      Real.exp (-(40 / q ^ 2)) * (1 / 3) ^ N ≤
          Real.exp (-(2 * (N : ℝ) / (m : ℝ) ^ 2)) * (1 / 3) ^ N := by
        gcongr
      _ ≤ harmonic ((a :: l).getLast (by simp)) / harmonic a *
          Real.exp (-(2 * (N : ℝ) / (m : ℝ) ^ 2)) * (1 / 3) ^ N := by
        have hp : 0 ≤ Real.exp (-(2 * (N : ℝ) / (m : ℝ) ^ 2)) * (1 / 3) ^ N := by positivity
        nlinarith
      _ ≤ pathProb a l := hbase
  exact ENNReal.ofReal_le_ofReal hreal

private lemma nonneg_of_toNat_pos {x : ℤ} (hx : 1 ≤ x.toNat) : 0 ≤ x := by
  by_contra hn
  have hx0 : x ≤ 0 := by omega
  have := Int.toNat_eq_zero.mpr hx0
  omega

private lemma walkPath_injective (a N : ℕ) {ε η : Fin N → SignType}
    (hε : ∀ i ≤ N, 1 ≤ (a :: walkPath a N ε).getD i 0)
    (hη : ∀ i ≤ N, 1 ≤ (a :: walkPath a N η).getD i 0)
    (h : walkPath a N ε = walkPath a N η) : ε = η := by
  have hsw : ∀ i ≤ N, signWalk ε i = signWalk η i := by
    intro i hi
    induction i with
    | zero => simp [signWalk]
    | succ i ih =>
        have hiN : i < N := by omega
        have hp := congrArg (fun l : List ℕ => (a :: l).getD (i + 1) 0) h
        rw [getD_walkPath _ _ _ _ (by omega), getD_walkPath _ _ _ _ (by omega)] at hp
        have hp' := congrArg (fun n : ℕ => (n : ℤ)) hp
        have hepos := hε (i + 1) (by omega)
        have hhpos := hη (i + 1) (by omega)
        rw [getD_walkPath _ _ _ _ (by omega)] at hepos
        rw [getD_walkPath _ _ _ _ (by omega)] at hhpos
        rw [Int.toNat_of_nonneg (nonneg_of_toNat_pos hepos),
          Int.toNat_of_nonneg (nonneg_of_toNat_pos hhpos)] at hp'
        simpa [signWalk_succ, hiN, ih (by omega)] using hp'
  funext j
  have hs := hsw (j.1 + 1) (by omega)
  rw [signWalk_succ, signWalk_succ, hsw j.1 (by omega)] at hs
  simp only [j.isLt, dite_eq_left, Fin.eta] at hs
  have he : (ε j : ℤ) = (η j : ℤ) := add_left_cancel hs
  generalize ε j = x at he
  generalize η j = y at he
  cases x <;> cases y <;> simp_all

private lemma pathProb_append_aux (a : ℕ) (l l' : List ℕ) :
    pathProb a (l ++ l') = pathProb a l * pathProb ((a :: l).getLast (by simp)) l' := by
  induction l generalizing a with
  | nil => simp [pathProb]
  | cons j l ih =>
      simp only [List.cons_append, pathProb, List.getLast_cons_cons]
      rw [ih j, mul_assoc]

open scoped Classical in
private lemma ofReal_mul_card_le_tsum (a b N : ℕ) (S : Finset (Fin N → SignType))
    (c c' : ℝ) (_hc : 0 < c) (hc' : 0 < c') (hcard : c * 3 ^ N ≤ S.card)
    (Good : List ℕ → Prop)
    (hpos : ∀ ε ∈ S, ∀ i ≤ N, 1 ≤ (a :: walkPath a N ε).getD i 0)
    (hlast : ∀ ε ∈ S, (a :: walkPath a N ε).getLast (by simp) ≤ b)
    (hpath : ∀ ε ∈ S, ENNReal.ofReal (c' * (1 / 3) ^ N) ≤
      ENNReal.ofReal (pathProb a (walkPath a N ε)))
    (hgood : ∀ ε ∈ S, ∀ l' : List ℕ,
      IsFirstVisit b ((a :: walkPath a N ε).getLast (by simp)) l' →
      Good (walkPath a N ε ++ l')) :
    ENNReal.ofReal (c * c') ≤ ∑' p : List ℕ,
      if Good p then ENNReal.ofReal (pathProb a p) else 0 := by
  let e : ((ε : ↥S) × List ℕ) → List ℕ := fun x => walkPath a N x.1.1 ++ x.2
  let F : ((ε : ↥S) × List ℕ) → ℝ≥0∞ := fun x =>
    if IsFirstVisit b ((a :: walkPath a N x.1.1).getLast (by simp)) x.2 then
      ENNReal.ofReal (c' * (1 / 3) ^ N) *
        ENNReal.ofReal (pathProb ((a :: walkPath a N x.1.1).getLast (by simp)) x.2)
    else 0
  let G : List ℕ → ℝ≥0∞ := fun p => if Good p then ENNReal.ofReal (pathProb a p) else 0
  have he : Function.Injective e := by
    rintro ⟨x, l⟩ ⟨y, m⟩ hxy
    change walkPath a N x.1 ++ l = walkPath a N y.1 ++ m at hxy
    have hlen : (walkPath a N x.1).length = (walkPath a N y.1).length := by
      simp [length_walkPath]
    have hab := List.append_inj hxy hlen
    have hfirst : x = y := by
      apply Subtype.ext
      exact walkPath_injective a N (hpos x.1 x.2) (hpos y.1 y.2) hab.1
    cases hfirst
    cases hab.2
    rfl
  have hFG (x : (ε : ↥S) × List ℕ) : F x ≤ G (e x) := by
    by_cases hf : IsFirstVisit b ((a :: walkPath a N x.1.1).getLast (by simp)) x.2
    · simp only [F, hf, ↓reduceIte]
      simp only [G, e, hgood x.1.1 x.1.2 x.2 hf, ↓reduceIte]
      simp only [pathProb_append_aux]
      rw [ENNReal.ofReal_mul (pathProb_nonneg_aux _ _)]
      exact mul_le_mul_of_nonneg_right (hpath x.1.1 x.1.2) (by positivity)
    · simp [F, hf]
  have hsum : (∑' x, F x) ≤ ∑' p, G p :=
    ENNReal.summable.tsum_le_tsum_of_inj e he (fun _ _ => zero_le) hFG
      ENNReal.summable
  have hreal : c * c' ≤ (S.card : ℝ) * (c' * (1 / 3) ^ N) := by
    have hmul := mul_le_mul_of_nonneg_right hcard
      (by positivity : 0 ≤ c' * (1 / 3) ^ N)
    calc
      c * c' = (c * 3 ^ N) * (c' * (1 / 3) ^ N) := by
        have hpow : (3 : ℝ) ^ N * (1 / 3) ^ N = 1 := by rw [← mul_pow]; norm_num
        calc
          c * c' = c * c' * (3 ^ N * (1 / 3) ^ N) := by rw [hpow]; ring
          _ = (c * 3 ^ N) * (c' * (1 / 3) ^ N) := by ring
      _ ≤ (S.card : ℝ) * (c' * (1 / 3) ^ N) := hmul
  have hFsum : (∑' x, F x) = (S.card : ℝ≥0∞) * ENNReal.ofReal (c' * (1 / 3) ^ N) := by
    calc
      (∑' x, F x) = ∑' ε : ↥S, ∑' l' : List ℕ, F ⟨ε, l'⟩ :=
        ENNReal.tsum_sigma (fun (ε : ↥S) (l' : List ℕ) => F ⟨ε, l'⟩)
      _ = ∑' _ε : ↥S, ENNReal.ofReal (c' * (1 / 3) ^ N) := by
        apply tsum_congr
        intro ε
        calc
          (∑' l' : List ℕ, F ⟨ε, l'⟩) = ∑' l' : List ℕ,
              ENNReal.ofReal (c' * (1 / 3) ^ N) *
                (if IsFirstVisit b ((a :: walkPath a N ε.1).getLast (by simp)) l' then
                  ENNReal.ofReal (pathProb ((a :: walkPath a N ε.1).getLast (by simp)) l')
                else 0) := by
            apply tsum_congr
            intro l'
            by_cases hf : IsFirstVisit b ((a :: walkPath a N ε.1).getLast (by simp)) l' <;>
              simp [F, hf]
          _ = ENNReal.ofReal (c' * (1 / 3) ^ N) * ∑' l' : List ℕ,
                (if IsFirstVisit b ((a :: walkPath a N ε.1).getLast (by simp)) l' then
                  ENNReal.ofReal (pathProb ((a :: walkPath a N ε.1).getLast (by simp)) l')
                else 0) := ENNReal.tsum_mul_left
          _ = ENNReal.ofReal (c' * (1 / 3) ^ N) := by
            rw [tsum_isFirstVisit _ _ (hlast ε.1 ε.2), mul_one]
      _ = (S.card : ℝ≥0∞) * ENNReal.ofReal (c' * (1 / 3) ^ N) := by
        rw [tsum_fintype]
        simp [Finset.sum_const, nsmul_eq_mul]
  calc
    ENNReal.ofReal (c * c') ≤ ENNReal.ofReal ((S.card : ℝ) * (c' * (1 / 3) ^ N)) :=
      ENNReal.ofReal_le_ofReal hreal
    _ = (S.card : ℝ≥0∞) * ENNReal.ofReal (c' * (1 / 3) ^ N) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg S.card)]
      simp
    _ = ∑' x, F x := hFsum.symm
    _ ≤ ∑' p, G p := hsum
    _ = ∑' p : List ℕ, if Good p then ENNReal.ofReal (pathProb a p) else 0 := rfl

private lemma isFirstVisit_append_aux (a b : ℕ) (l : List ℕ)
    (h : ∀ x ∈ a :: l, x ≠ b) (l' : List ℕ)
    (hl' : IsFirstVisit b ((a :: l).getLast (by simp)) l') : IsFirstVisit b a (l ++ l') := by
  induction l generalizing a with
  | nil => exact hl'
  | cons j l ih =>
      have ha : a ≠ b := h a (by simp)
      have htail : ∀ x ∈ j :: l, x ≠ b := fun x hx => h x (by simp [hx])
      simp only [List.getLast_cons_cons] at hl'
      simp only [List.cons_append, IsFirstVisit]
      exact ⟨ha, ih j htail hl'⟩

private lemma eligible_append_left (θ : BlockParam) (R : ℝ) (a : ℕ)
    {l : List ℕ} {i : ℕ} (hi : i < l.length) (h : θ.Eligible R (a :: l) i)
    (l' : List ℕ) : θ.Eligible R (a :: (l ++ l')) i := by
  have hg (j : ℕ) (hj : j < (a :: l).length) :
      (a :: (l ++ l')).getD j 0 = (a :: l).getD j 0 := by
    rw [← List.cons_append, List.getD_append _ _ _ _ hj]
  rcases h with ⟨hil, hlo, hhi, ⟨j, hji, hjK⟩, k, hik, hkl, hkv, hkU⟩
  have hj : j < (a :: l).length := by simp only [List.length_cons] at hil ⊢; omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.length_cons, List.length_append] at hil ⊢
    omega
  · rwa [hg i hil]
  · rwa [hg i hil]
  · exact ⟨j, hji, by rwa [hg j hj]⟩
  · refine ⟨k, hik, ?_, ?_, ?_⟩
    · simp only [List.length_cons, List.length_append] at hkl ⊢
      omega
    · rwa [hg k hkl]
    · intro t ht
      have ht' : t < (a :: l).length := by
        simp only [List.length_cons] at hkl ⊢
        omega
      rw [hg t ht']
      exact hkU t ht

open scoped Classical in
private lemma eligible_card_append (θ : BlockParam) (R : ℝ) (a : ℕ) (l l' : List ℕ) :
    ((Finset.range l.length).filter fun i => θ.Eligible R (a :: l) i).card ≤
      ((Finset.range (l ++ l').length).filter fun i => θ.Eligible R (a :: (l ++ l')) i).card := by
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
  exact ⟨by simp only [List.length_append]; omega, eligible_append_left θ R a hi.1 hi.2 l'⟩

private noncomputable def tubeGap (θ : BlockParam) : ℝ :=
  min (lowLevel θ) (min ((θ.K + θ.U) / 2 - θ.K)
    (min (θ.v - min (θ.v / 2) (1 / 2))
      (min ((θ.β₁ + θ.β₂) / 2 - θ.β₁)
        (min (θ.β₂ - (θ.β₁ + θ.β₂) / 2)
          (min (θ.U - preLevel θ)
            (min (θ.D - (θ.U + θ.D) / 2) ((θ.U + θ.D) / 2 - 1)))))))

private lemma tubeGap_pos (θ : BlockParam) : 0 < tubeGap θ := by
  have hW : θ.K < (θ.K + θ.U) / 2 := by linarith [θ.K_lt_U]
  have hw : min (θ.v / 2) (1 / 2) < θ.v := by
    have h := min_le_left (θ.v / 2) (1 / 2)
    linarith [θ.v_pos]
  have hB₁ : θ.β₁ < (θ.β₁ + θ.β₂) / 2 := by linarith [θ.β₁_lt_β₂]
  have hB₂ : (θ.β₁ + θ.β₂) / 2 < θ.β₂ := by linarith [θ.β₁_lt_β₂]
  have hE : (θ.U + θ.D) / 2 < θ.D := by linarith [θ.U_lt_D]
  have hE1 : 1 < (θ.U + θ.D) / 2 := by linarith [θ.one_lt_K, θ.K_lt_U, θ.U_lt_D]
  exact lt_min (lowLevel_pos θ) (lt_min (sub_pos.mpr hW) (lt_min (sub_pos.mpr hw)
    (lt_min (sub_pos.mpr hB₁)
    (lt_min (sub_pos.mpr hB₂) (lt_min (sub_pos.mpr (preLevel_lt θ))
      (lt_min (sub_pos.mpr hE) (sub_pos.mpr hE1)))))))

private lemma tubeGap_le_q (θ : BlockParam) : tubeGap θ ≤ lowLevel θ := min_le_left _ _
private lemma tubeGap_le_high (θ : BlockParam) : tubeGap θ ≤ (θ.K + θ.U) / 2 - θ.K :=
  (min_le_right _ _).trans (min_le_left _ _)
private lemma tubeGap_le_low (θ : BlockParam) : tubeGap θ ≤ θ.v - min (θ.v / 2) (1 / 2) :=
  (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
private lemma tubeGap_le_beta₁ (θ : BlockParam) :
    tubeGap θ ≤ (θ.β₁ + θ.β₂) / 2 - θ.β₁ :=
  (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
private lemma tubeGap_le_beta₂ (θ : BlockParam) :
    tubeGap θ ≤ θ.β₂ - (θ.β₁ + θ.β₂) / 2 :=
  (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))))
private lemma tubeGap_le_U (θ : BlockParam) : tubeGap θ ≤ θ.U - preLevel θ :=
  (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
private lemma tubeGap_le_D (θ : BlockParam) : tubeGap θ ≤ θ.D - (θ.U + θ.D) / 2 :=
  (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _))))))
private lemma tubeGap_le_E (θ : BlockParam) : tubeGap θ ≤ (θ.U + θ.D) / 2 - 1 :=
  (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_right _ _))))))

private noncomputable def tubeDelta (θ : BlockParam) : ℝ := tubeGap θ / 16

private lemma tubeDelta_pos (θ : BlockParam) : 0 < tubeDelta θ :=
  div_pos (tubeGap_pos θ) (by norm_num)

open scoped Classical in
private lemma tube_eligible (θ : BlockParam) {δ R : ℝ} (hδ : 0 < δ)
    (hq : 2 * δ ≤ lowLevel θ) (hR : 1 ≤ R) (hRq : 2 ≤ lowLevel θ * R)
    (hδR : 1 ≤ δ * R) (hM : (profileM θ : ℝ) ≤ δ * R ^ 2)
    (hhigh : 3 * δ < (θ.K + θ.U) / 2 - θ.K)
    (hlow : 3 * δ < θ.v - min (θ.v / 2) (1 / 2))
    (hδ₁ : 2 * δ < (θ.β₁ + θ.β₂) / 2 - θ.β₁)
    (hδ₂ : 2 * δ < θ.β₂ - (θ.β₁ + θ.β₂) / 2)
    (hδU : 2 * δ ≤ θ.U - preLevel θ)
    {N : ℕ} (hN : (N : ℝ) ≤ 5 * R ^ 2) (ε : Fin N → SignType)
    (hnear : ∀ i ≤ N, |(signWalk ε i : ℝ) - R * profile θ (i / R ^ 2)| ≤ δ * R)
    {i : ℕ} (hiN : i ≤ N) (hi₂ : 2 ≤ (i : ℝ) / R ^ 2) (hi₃ : (i : ℝ) / R ^ 2 ≤ 3)
    (h₁i : ⌈R ^ 2⌉₊ < i) {k : ℕ} (hik : i < k) (hkN : k ≤ N)
    (hk : (k : ℝ) ≤ 4 * R ^ 2) (hk' : 4 * R ^ 2 - 1 < (k : ℝ)) :
    θ.Eligible R (⌈R⌉₊ :: walkPath ⌈R⌉₊ N ε) i := by
  have hR0 : 0 < R := by linarith
  have hR2 : 0 < R ^ 2 := by positivity
  have h₁N : ⌈R ^ 2⌉₊ ≤ N := by omega
  have h₁0 : (R ^ 2 : ℝ) ≤ (⌈R ^ 2⌉₊ : ℝ) := Nat.le_ceil _
  have h₁1 : (⌈R ^ 2⌉₊ : ℝ) < R ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have htime₁ : |(⌈R ^ 2⌉₊ : ℝ) / R ^ 2 - 1| ≤ 1 / R ^ 2 := by
    rw [abs_of_nonneg (by
      apply sub_nonneg.mpr
      apply (le_div_iff₀ hR2).2
      nlinarith)]
    rw [show (⌈R ^ 2⌉₊ : ℝ) / R ^ 2 - 1 = ((⌈R ^ 2⌉₊ : ℝ) - R ^ 2) / R ^ 2 by
      field_simp]
    apply (div_le_div_iff₀ hR2 hR2).2
    nlinarith
  have hhigh' := abs_le.mp (tube_close_node θ hδ hq hR hRq hδR hM hN ε hnear 1 h₁N htime₁)
  rw [profile_one] at hhigh'
  have htimek : |(k : ℝ) / R ^ 2 - 4| ≤ 1 / R ^ 2 := by
    rw [abs_of_nonpos (by
      apply sub_nonpos.mpr
      apply (div_le_iff₀ hR2).2
      nlinarith)]
    rw [show -((k : ℝ) / R ^ 2 - 4) = (4 * R ^ 2 - (k : ℝ)) / R ^ 2 by
      field_simp
      ring]
    apply (div_le_div_iff₀ hR2 hR2).2
    nlinarith
  have hlow' := abs_le.mp (tube_close_node θ hδ hq hR hRq hδR hM hN ε hnear 4 hkN htimek)
  rw [profile_four] at hlow'
  have hwin := tube_window θ hδ hq hR hRq hδR hδ₁ hδ₂ hN ε hnear hiN hi₂ hi₃
  have hKreal : θ.K * R <
      (((⌈R⌉₊ :: walkPath ⌈R⌉₊ N ε).getD ⌈R ^ 2⌉₊ 0 : ℕ) : ℝ) := by
    nlinarith [hhigh'.1]
  have hvreal : (((⌈R⌉₊ :: walkPath ⌈R⌉₊ N ε).getD k 0 : ℕ) : ℝ) < θ.v * R := by
    nlinarith [hlow'.2]
  refine ⟨by simp only [List.length_cons, length_walkPath]; omega, hwin.1, hwin.2,
    ⟨⌈R ^ 2⌉₊, h₁i, hKreal⟩, k, hik, ?_, hvreal, ?_⟩
  · simp only [List.length_cons, length_walkPath]
    omega
  · intro j hj
    have hjN : j ≤ N := by omega
    have hjk : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hj
    have hjt : (j : ℝ) / R ^ 2 ≤ 4 := by
      apply (div_le_iff₀ hR2).2
      nlinarith
    exact tube_before θ hδ hq hR hRq hδR hδU hN ε hnear hjN hjt

open scoped Classical in
private lemma tube_card (θ : BlockParam) {δ R : ℝ} (hδ : 0 < δ)
    (hq : 2 * δ ≤ lowLevel θ) (hR : 1 ≤ R) (hRq : 2 ≤ lowLevel θ * R)
    (hδR : 1 ≤ δ * R) (hM : (profileM θ : ℝ) ≤ δ * R ^ 2) (hR2 : 2 ≤ R ^ 2)
    (hhigh : 3 * δ < (θ.K + θ.U) / 2 - θ.K)
    (hlow : 3 * δ < θ.v - min (θ.v / 2) (1 / 2))
    (hδ₁ : 2 * δ < (θ.β₁ + θ.β₂) / 2 - θ.β₁)
    (hδ₂ : 2 * δ < θ.β₂ - (θ.β₁ + θ.β₂) / 2)
    (hδU : 2 * δ ≤ θ.U - preLevel θ)
    {N : ℕ} (hN : (N : ℝ) ≤ 5 * R ^ 2) (hN' : 5 * R ^ 2 - 1 < (N : ℝ))
    (ε : Fin N → SignType)
    (hnear : ∀ i ≤ N, |(signWalk ε i : ℝ) - R * profile θ (i / R ^ 2)| ≤ δ * R) :
    R ^ 2 / 2 ≤ ((Finset.range N).filter fun i =>
      θ.Eligible R (⌈R⌉₊ :: walkPath ⌈R⌉₊ N ε) i).card := by
  let n₁ := ⌈R ^ 2⌉₊
  let n₂ := ⌈2 * R ^ 2⌉₊
  let n₃ := ⌊3 * R ^ 2⌋₊
  let k := ⌊4 * R ^ 2⌋₊
  have hR0 : 0 < R := by linarith
  have hR20 : 0 < R ^ 2 := by positivity
  have hn₁ : (n₁ : ℝ) < R ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hn₂ : 2 * R ^ 2 ≤ (n₂ : ℝ) := Nat.le_ceil _
  have hn₂upper : (n₂ : ℝ) < 2 * R ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hn₃ : (n₃ : ℝ) ≤ 3 * R ^ 2 := Nat.floor_le (by positivity)
  have hn₃' : 3 * R ^ 2 - 1 < (n₃ : ℝ) := Nat.sub_one_lt_floor _
  have hk : (k : ℝ) ≤ 4 * R ^ 2 := Nat.floor_le (by positivity)
  have hk' : 4 * R ^ 2 - 1 < (k : ℝ) := Nat.sub_one_lt_floor _
  have hn₂₁ : n₁ < n₂ := by
    have hn₂' := hn₂upper
    have hn₁0 : R ^ 2 ≤ (n₁ : ℝ) := Nat.le_ceil _
    exact_mod_cast (show (n₁ : ℝ) < (n₂ : ℝ) by
      dsimp [n₁, n₂] at hn₁ hn₂ ⊢
      nlinarith)
  have hn₂₃ : n₂ ≤ n₃ := by
    exact_mod_cast (show (n₂ : ℝ) ≤ (n₃ : ℝ) by
      dsimp [n₂, n₃] at hn₂ hn₃' ⊢
      nlinarith)
  have hsub : Finset.Icc n₂ n₃ ⊆ (Finset.range N).filter fun i =>
      θ.Eligible R (⌈R⌉₊ :: walkPath ⌈R⌉₊ N ε) i := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    have hi₁cast : (n₂ : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi.1
    have hi₂cast : 2 * R ^ 2 ≤ (i : ℝ) := hn₂.trans hi₁cast
    have hi₃cast₀ : (i : ℝ) ≤ (n₃ : ℝ) := by exact_mod_cast hi.2
    have hi₃cast : (i : ℝ) ≤ 3 * R ^ 2 := hi₃cast₀.trans hn₃
    have hi₂ : 2 ≤ (i : ℝ) / R ^ 2 := by
      apply (le_div_iff₀ hR20).2
      nlinarith
    have hi₃ : (i : ℝ) / R ^ 2 ≤ 3 := by
      apply (div_le_iff₀ hR20).2
      nlinarith
    have h₁i : n₁ < i := hn₂₁.trans_le hi.1
    have hik : i < k := by
      have hiR : (i : ℝ) ≤ 3 * R ^ 2 := hi₃cast
      exact_mod_cast (show (i : ℝ) < (k : ℝ) by dsimp [k] at hk' ⊢; nlinarith)
    have hiN : i ≤ N := by
      exact_mod_cast (show (i : ℝ) ≤ (N : ℝ) by nlinarith)
    have hkN : k ≤ N := by
      exact_mod_cast (show (k : ℝ) ≤ (N : ℝ) by dsimp [k] at hk ⊢; nlinarith)
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, tube_eligible θ hδ hq hR hRq hδR hM hhigh hlow hδ₁ hδ₂ hδU hN ε
      hnear hiN hi₂ hi₃ h₁i hik hkN hk hk'⟩
  have hc := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hc
  have hreal : R ^ 2 / 2 ≤ ((n₃ + 1 - n₂ : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    dsimp [n₂, n₃] at hn₂ hn₃' ⊢
    nlinarith
  exact hreal.trans (by exact_mod_cast hc)

-- The estimate of the tube sum has many path conditions and arithmetic steps.
open scoped Classical in
set_option maxHeartbeats 400000 in
private lemma exists_tube_sum (θ : BlockParam) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R →
      ENNReal.ofReal c₀ ≤ ∑' p : List ℕ,
        if IsFirstVisit ⌈θ.D * R⌉₊ ⌈R⌉₊ p ∧
          R ^ 2 / 2 ≤ ((Finset.range p.length).filter fun i =>
            θ.Eligible R (⌈R⌉₊ :: p) i).card then
          ENNReal.ofReal (pathProb ⌈R⌉₊ p) else 0 := by
  let q := lowLevel θ
  let E := (θ.U + θ.D) / 2
  let δ := tubeDelta θ
  obtain ⟨c, hc, Rw, hRw, hwalk⟩ := exists_le_card_signWalk_near δ 5 (tubeDelta_pos θ)
    (by norm_num) (profileM θ)
  let c' := Real.exp (-(40 / q ^ 2))
  have hc' : 0 < c' := Real.exp_pos _
  have hq0 : 0 < q := lowLevel_pos θ
  have hδ : 0 < δ := tubeDelta_pos θ
  have hgp : 0 < tubeGap θ := tubeGap_pos θ
  have hq4 : 4 * δ < q := by
    have h := tubeGap_le_q θ
    dsimp [δ, tubeDelta]
    linarith
  have hq2 : 2 * δ ≤ q := by linarith
  have hhigh : 3 * δ < (θ.K + θ.U) / 2 - θ.K := by
    have h := tubeGap_le_high θ
    dsimp [δ, tubeDelta]
    linarith
  have hlow : 3 * δ < θ.v - min (θ.v / 2) (1 / 2) := by
    have h := tubeGap_le_low θ
    dsimp [δ, tubeDelta]
    linarith
  have hδ₁ : 2 * δ < (θ.β₁ + θ.β₂) / 2 - θ.β₁ := by
    have h := tubeGap_le_beta₁ θ
    dsimp [δ, tubeDelta]
    linarith
  have hδ₂ : 2 * δ < θ.β₂ - (θ.β₁ + θ.β₂) / 2 := by
    have h := tubeGap_le_beta₂ θ
    dsimp [δ, tubeDelta]
    linarith
  have hδU : 2 * δ ≤ θ.U - preLevel θ := by
    have h := tubeGap_le_U θ
    dsimp [δ, tubeDelta]
    linarith
  have hδD : 2 * δ < θ.D - E := by
    have h := tubeGap_le_D θ
    dsimp [δ, tubeDelta, E]
    linarith
  have hδE : 3 * δ < E - 1 := by
    have h := tubeGap_le_E θ
    dsimp [δ, tubeDelta, E]
    linarith
  let T := 2 + 2 / q + 1 / δ + (profileM θ : ℝ) / δ +
    1 / (q / 2 - 2 * δ) + 2 / (E - 1 - 3 * δ)
  refine ⟨c * c', mul_pos hc hc', max Rw T, ?_⟩
  intro R hRmax
  have hRwR : Rw ≤ R := (le_max_left _ _).trans hRmax
  have hRT : T ≤ R := (le_max_right _ _).trans hRmax
  have hdenm : 0 < q / 2 - 2 * δ := by linarith
  have hdenE : 0 < E - 1 - 3 * δ := by linarith
  have hnq : 0 ≤ 2 / q := by positivity
  have hnδ : 0 ≤ 1 / δ := by positivity
  have hnM : 0 ≤ (profileM θ : ℝ) / δ := by positivity
  have hnm : 0 ≤ 1 / (q / 2 - 2 * δ) := by positivity
  have hnE : 0 ≤ 2 / (E - 1 - 3 * δ) := by positivity
  have hT2 : 2 ≤ T := by dsimp [T]; linarith
  have hTq : 2 / q ≤ T := by dsimp [T]; linarith
  have hTδ : 1 / δ ≤ T := by dsimp [T]; linarith
  have hTM : (profileM θ : ℝ) / δ ≤ T := by dsimp [T]; linarith
  have hTm : 1 / (q / 2 - 2 * δ) ≤ T := by dsimp [T]; linarith
  have hTE : 2 / (E - 1 - 3 * δ) ≤ T := by dsimp [T]; linarith
  have hR : 1 ≤ R := by linarith
  have hR0 : 0 < R := by linarith
  have hR2 : 2 ≤ R ^ 2 := by nlinarith
  have hRq : 2 ≤ q * R := by
    have := (div_le_iff₀ hq0).1 (hTq.trans hRT)
    nlinarith
  have hδR : 1 ≤ δ * R := by
    have := (div_le_iff₀ hδ).1 (hTδ.trans hRT)
    nlinarith
  have hM : (profileM θ : ℝ) ≤ δ * R ^ 2 := by
    have h := (div_le_iff₀ hδ).1 (hTM.trans hRT)
    nlinarith [sq_nonneg (R - 1)]
  have hRm : 1 ≤ (q / 2 - 2 * δ) * R := by
    have hden : 0 < q / 2 - 2 * δ := by linarith
    have := (div_le_iff₀ hden).1 (hTm.trans hRT)
    nlinarith
  have hRE : 2 ≤ (E - 1 - 3 * δ) * R := by
    have hden : 0 < E - 1 - 3 * δ := by linarith
    have := (div_le_iff₀ hden).1 (hTE.trans hRT)
    nlinarith
  let N := ⌊5 * R ^ 2⌋₊
  let a := ⌈R⌉₊
  let b := ⌈θ.D * R⌉₊
  have hN : (N : ℝ) ≤ 5 * R ^ 2 := Nat.floor_le (by positivity)
  have hN' : 5 * R ^ 2 - 1 < (N : ℝ) := Nat.sub_one_lt_floor _
  let S := Finset.univ.filter fun ε : Fin N → SignType =>
    ∀ i ≤ N, |(signWalk ε i : ℝ) - R * profile θ (i / R ^ 2)| ≤ δ * R
  have hcard : c * 3 ^ N ≤ S.card :=
    hwalk R hRwR N hN (profile θ) (lipschitz_profile θ) (profile_zero θ)
  have hnear (ε : Fin N → SignType) (hε : ε ∈ S) :
      ∀ i ≤ N, |(signWalk ε i : ℝ) - R * profile θ (i / R ^ 2)| ≤ δ * R := by
    simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and] using hε
  have hpos : ∀ ε ∈ S, ∀ i ≤ N, 1 ≤ (a :: walkPath a N ε).getD i 0 := by
    intro ε hε i hi
    have hb := (tube_global_bounds θ hδ hq2 hR hRq hδR hN ε (hnear ε hε) hi).1
    have hp : 0 < (((a :: walkPath a N ε).getD i 0 : ℕ) : ℝ) := by
      dsimp [a, q] at hb ⊢
      nlinarith
    exact_mod_cast (show 0 < (a :: walkPath a N ε).getD i 0 by exact_mod_cast hp)
  have hav : ∀ ε ∈ S, ∀ i ≤ N, (a :: walkPath a N ε).getD i 0 < b := by
    intro ε hε i hi
    have hb := (tube_global_bounds θ hδ hq2 hR hRq hδR hN ε (hnear ε hε) hi).2
    have hDR : θ.D * R ≤ (b : ℝ) := Nat.le_ceil _
    have hreal : (((a :: walkPath a N ε).getD i 0 : ℕ) : ℝ) < (b : ℝ) := by
      dsimp [a, E] at hb hδD ⊢
      nlinarith
    exact_mod_cast hreal
  have hlast : ∀ ε ∈ S, (a :: walkPath a N ε).getLast (by simp) ≤ b := by
    intro ε hε
    rw [getLast_cons_walkPath]
    exact (hav ε hε N le_rfl).le
  have htimeN : |(N : ℝ) / R ^ 2 - 5| ≤ 1 / R ^ 2 := by
    have hR20 : 0 < R ^ 2 := by positivity
    rw [abs_of_nonpos (by
      apply sub_nonpos.mpr
      apply (div_le_iff₀ hR20).2
      nlinarith)]
    rw [show -((N : ℝ) / R ^ 2 - 5) = (5 * R ^ 2 - (N : ℝ)) / R ^ 2 by
      field_simp
      ring]
    gcongr
    linarith
  have hlasta : ∀ ε ∈ S, a ≤ (a :: walkPath a N ε).getD N 0 := by
    intro ε hε
    have hlast' := abs_le.mp (tube_close_node θ hδ hq2 hR hRq hδR hM hN ε (hnear ε hε)
      5 le_rfl htimeN)
    rw [profile_five] at hlast'
    have haR : (a : ℝ) < R + 1 := Nat.ceil_lt_add_one (by positivity)
    have hlowN : (E - 3 * δ) * R ≤ (((a :: walkPath a N ε).getD N 0 : ℕ) : ℝ) := by
      dsimp [E]
      nlinarith only [hlast'.1]
    have hreal : (a : ℝ) ≤ (((a :: walkPath a N ε).getD N 0 : ℕ) : ℝ) := by
      have hscale : R + 1 ≤ (E - 3 * δ) * R := by nlinarith only [hRE]
      exact haR.le.trans (hscale.trans hlowN)
    exact (Nat.cast_le (α := ℝ)).mp hreal
  have hpath : ∀ ε ∈ S, ENNReal.ofReal (c' * (1 / 3) ^ N) ≤
      ENNReal.ofReal (pathProb a (walkPath a N ε)) := by
    intro ε hε
    exact tube_pathProb_lower θ hδ hq4.le hR hRq hRm hδR hN ε (hnear ε hε) (hlasta ε hε)
  have hgood : ∀ ε ∈ S, ∀ l' : List ℕ,
      IsFirstVisit b ((a :: walkPath a N ε).getLast (by simp)) l' →
      IsFirstVisit b a (walkPath a N ε ++ l') ∧
        R ^ 2 / 2 ≤ ((Finset.range (walkPath a N ε ++ l').length).filter fun i =>
          θ.Eligible R (a :: (walkPath a N ε ++ l')) i).card := by
    intro ε hε l' hl'
    have havoid : ∀ x ∈ a :: walkPath a N ε, x ≠ b := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      rw [← List.getD_eq_getElem _ _ hi]
      have hiN : i ≤ N := by simpa [length_walkPath] using Nat.le_of_lt_succ hi
      exact (hav ε hε i hiN).ne
    refine ⟨isFirstVisit_append_aux a b _ havoid l' hl', ?_⟩
    have hc := tube_card θ hδ hq2 hR hRq hδR hM hR2 hhigh hlow hδ₁ hδ₂ hδU hN hN' ε
      (hnear ε hε)
    have hc' : R ^ 2 / 2 ≤ ((Finset.range (walkPath a N ε).length).filter fun i =>
        θ.Eligible R (a :: walkPath a N ε) i).card := by
      simpa only [length_walkPath] using hc
    have hca := eligible_card_append θ R a (walkPath a N ε) l'
    exact hc'.trans (by exact_mod_cast hca)
  have h := ofReal_mul_card_le_tsum a b N S c c' hc hc' hcard
    (fun p => IsFirstVisit b a p ∧ R ^ 2 / 2 ≤ ((Finset.range p.length).filter fun i =>
      θ.Eligible R (a :: p) i).card) hpos hlast hpath hgood
  apply h.trans_eq
  apply tsum_congr
  intro p
  by_cases hp : IsFirstVisit b a p ∧ R ^ 2 / 2 ≤ ((Finset.range p.length).filter fun i =>
    θ.Eligible R (a :: p) i).card <;> dsimp [a, b] at hp ⊢ <;> simp [hp]

private lemma mem_le_of_isFirstVisit (z a : ℕ) (hza : z ≤ a) (p : List ℕ)
    (hf : IsFirstVisit a z p) (hp : pathProb z p ≠ 0) : ∀ x ∈ z :: p, x ≤ a := by
  induction p generalizing z with
  | nil =>
      simp only [IsFirstVisit] at hf
      subst a
      simp
  | cons j p ih =>
      have hp' : prob z j ≠ 0 ∧ pathProb j p ≠ 0 := by
        simp only [pathProb] at hp
        exact mul_ne_zero_iff.mp hp
      have hstep : z ≤ j + 1 ∧ j ≤ z + 1 := by
        by_cases hz0 : z = 0
        · subst z
          have hj : j = 1 := by
            by_contra hj
            exact hp'.1 (by simp [prob, hj])
          omega
        · by_contra hn
          exact hp'.1 (by simp [prob, hz0, hn])
      have hza' : z < a := by
        simp only [IsFirstVisit] at hf
        omega
      have hja : j ≤ a := by omega
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hza
      · exact ih j hja hf.2 hp'.2 x (by simp [hx])

private lemma getD_shift (z a : ℕ) (p₁ p₂ : List ℕ) {i : ℕ} (hi : 0 < i) :
    (z :: (p₁ ++ p₂)).getD (p₁.length + i) 0 = (a :: p₂).getD i 0 := by
  rw [show z :: (p₁ ++ p₂) = (z :: p₁) ++ p₂ by rfl]
  rw [List.getD_append_right _ _ _ _ (by simp only [List.length_cons]; omega)]
  rw [show p₁.length + i - (z :: p₁).length = i - 1 by simp only [List.length_cons]; omega]
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  simp

private lemma eligible_shift (θ : BlockParam) {R : ℝ} (z a : ℕ) (hza : z ≤ a)
    (haU : (a : ℝ) ≤ θ.U * R) (haK : (a : ℝ) ≤ θ.K * R)
    {p₁ : List ℕ} (hf : IsFirstVisit a z p₁) (hp : pathProb z p₁ ≠ 0)
    {p₂ : List ℕ} {i : ℕ} (hi : i < p₂.length) (h : θ.Eligible R (a :: p₂) i) :
    θ.Eligible R (z :: (p₁ ++ p₂)) (p₁.length + i) := by
  have hpre := mem_le_of_isFirstVisit z a hza p₁ hf hp
  have hlen : p₁.length + i < (p₁ ++ p₂).length := by simp only [List.length_append]; omega
  rcases h with ⟨hiN, hlo, hhi, ⟨j, hji, hjK⟩, k, hik, hkN, hkv, hkU⟩
  simp only [List.length_cons] at hiN hkN
  have hi0 : 0 < i := by omega
  have hj0 : 0 < j := by
    by_contra hj
    have hjz : j = 0 := by omega
    subst j
    simp only [List.getD_cons_zero] at hjK
    linarith
  have hgeti := getD_shift z a p₁ p₂ (i := i) hi0
  have hgetj := getD_shift z a p₁ p₂ (i := j) hj0
  have hgetk := getD_shift z a p₁ p₂ (i := k) (by omega)
  refine ⟨by simp only [List.length_cons]; omega, ?_, ?_, ?_, ?_⟩
  · rw [hgeti]
    exact hlo
  · rw [hgeti]
    exact hhi
  · exact ⟨p₁.length + j, by omega, by rw [hgetj]; exact hjK⟩
  · refine ⟨p₁.length + k, by omega,
      by simp only [List.length_cons, List.length_append]; omega, ?_, ?_⟩
    · rw [hgetk]
      exact hkv
    · intro t ht
      by_cases htp : t ≤ p₁.length
      · have htl : t < (z :: p₁).length := by simp only [List.length_cons]; omega
        have htpre : t < p₁.length + i := by omega
        have hget : (z :: (p₁ ++ p₂)).getD t 0 = (z :: p₁).getD t 0 := by
          rw [show z :: (p₁ ++ p₂) = (z :: p₁) ++ p₂ by rfl]
          rw [List.getD_append _ _ _ _ htl]
        rw [hget, List.getD_eq_getElem _ _ htl]
        have hnat := hpre _ (List.getElem_mem htl)
        have hreal : (((z :: p₁)[t] : ℕ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast hnat
        exact hreal.trans haU
      · let u := t - p₁.length
        have hu : 0 < u := by dsimp [u]; omega
        have hut : t = p₁.length + u := by dsimp [u]; omega
        have huk : u ≤ k := by dsimp [u]; omega
        rw [hut, getD_shift z a p₁ p₂ hu]
        exact hkU u huk

open scoped Classical in
private lemma eligible_card_shift (θ : BlockParam) {R : ℝ} (z a : ℕ) (hza : z ≤ a)
    (haU : (a : ℝ) ≤ θ.U * R) (haK : (a : ℝ) ≤ θ.K * R)
    {p₁ : List ℕ} (hf : IsFirstVisit a z p₁) (hp : pathProb z p₁ ≠ 0)
    (p₂ : List ℕ) :
    ((Finset.range p₂.length).filter fun i => θ.Eligible R (a :: p₂) i).card ≤
      ((Finset.range (p₁ ++ p₂).length).filter fun i =>
        θ.Eligible R (z :: (p₁ ++ p₂)) i).card := by
  let S := (Finset.range p₂.length).filter fun i => θ.Eligible R (a :: p₂) i
  let T := (Finset.range (p₁ ++ p₂).length).filter fun i =>
    θ.Eligible R (z :: (p₁ ++ p₂)) i
  have hsub : S.image (p₁.length + ·) ⊆ T := by
    intro t ht
    simp only [Finset.mem_image] at ht
    obtain ⟨i, hi, rfl⟩ := ht
    have hi' := Finset.mem_filter.mp hi
    have hiN : i < p₂.length := Finset.mem_range.mp hi'.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by simp only [List.length_append]; omega),
      eligible_shift θ z a hza haU haK hf hp hiN hi'.2⟩
  have hinj : Function.Injective (p₁.length + ·) := by
    intro x y h
    dsimp at h
    omega
  rw [← Finset.card_image_of_injective S hinj]
  exact Finset.card_le_card hsub

open scoped Classical in
private lemma exists_cut_sum (θ : BlockParam) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R →
      ∀ z : ℕ, (z : ℝ) ≤ R / 2 →
      ENNReal.ofReal c₀ ≤ ∑' p : List ℕ,
        if IsFirstVisit ⌈θ.D * R⌉₊ z p ∧
          R ^ 2 / 2 ≤ ((Finset.range p.length).filter fun i => θ.Eligible R (z :: p) i).card then
          ENNReal.ofReal (pathProb z p) else 0 := by
  obtain ⟨c₀, hc₀, Rt, htube⟩ := exists_tube_sum θ
  let T := 2 + 1 / (θ.U - 1) + 1 / (θ.K - 1)
  refine ⟨c₀, hc₀, max Rt T, ?_⟩
  intro R hR z hz
  have hRt : Rt ≤ R := (le_max_left _ _).trans hR
  have hT : T ≤ R := (le_max_right _ _).trans hR
  have hR1 : 1 ≤ R := by
    have h2 : 2 ≤ T := by
      dsimp [T]
      have hU0 : 0 < θ.U - 1 := by linarith [θ.one_lt_K, θ.K_lt_U]
      have hK0 : 0 < θ.K - 1 := sub_pos.mpr θ.one_lt_K
      nlinarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 1) hU0.le,
        div_nonneg (by norm_num : (0 : ℝ) ≤ 1) hK0.le]
    linarith
  have hR0 : 0 < R := by linarith
  have hU : 1 ≤ (θ.U - 1) * R := by
    have h : 1 / (θ.U - 1) ≤ T := by
      dsimp [T]
      have hK0 : 0 < θ.K - 1 := sub_pos.mpr θ.one_lt_K
      nlinarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 1) hK0.le]
    have hU0 : 0 < θ.U - 1 := by linarith [θ.one_lt_K, θ.K_lt_U]
    have := (div_le_iff₀ hU0).1 (h.trans hT)
    nlinarith
  have hK : 1 ≤ (θ.K - 1) * R := by
    have h : 1 / (θ.K - 1) ≤ T := by
      dsimp [T]
      have hU0 : 0 < θ.U - 1 := by linarith [θ.one_lt_K, θ.K_lt_U]
      nlinarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 1) hU0.le]
    have hK0 : 0 < θ.K - 1 := sub_pos.mpr θ.one_lt_K
    have := (div_le_iff₀ hK0).1 (h.trans hT)
    nlinarith
  let a := ⌈R⌉₊
  let b := ⌈θ.D * R⌉₊
  have haR : (a : ℝ) < R + 1 := Nat.ceil_lt_add_one (by positivity)
  have hza : z ≤ a := by
    have hreal : (z : ℝ) ≤ (a : ℝ) := by
      have ha := Nat.le_ceil R
      linarith
    exact_mod_cast hreal
  have hab : a ≤ b := by
    apply Nat.ceil_le_ceil
    have hD : 1 < θ.D := by linarith [θ.one_lt_K, θ.K_lt_U, θ.U_lt_D]
    nlinarith
  have haU : (a : ℝ) ≤ θ.U * R := by nlinarith
  have haK : (a : ℝ) ≤ θ.K * R := by nlinarith
  have hcut := tsum_isFirstVisit_append z a b hza hab (fun p =>
    if R ^ 2 / 2 ≤ ((Finset.range p.length).filter fun i =>
      θ.Eligible R (z :: p) i).card then 1 else 0)
  have hpoint (p₁ : List ℕ) :
      (if IsFirstVisit a z p₁ then
        ENNReal.ofReal (pathProb z p₁) * ENNReal.ofReal c₀ else 0) ≤
        ∑' p₂ : List ℕ, if IsFirstVisit a z p₁ ∧ IsFirstVisit b a p₂ then
          ENNReal.ofReal (pathProb z p₁) * ENNReal.ofReal (pathProb a p₂) *
            (if R ^ 2 / 2 ≤ ((Finset.range (p₁ ++ p₂).length).filter fun i =>
              θ.Eligible R (z :: (p₁ ++ p₂)) i).card then 1 else 0) else 0 := by
    by_cases hf : IsFirstVisit a z p₁
    · by_cases hp : pathProb z p₁ = 0
      · simp [hp]
      · have hinner :
            (∑' p₂ : List ℕ, if IsFirstVisit b a p₂ ∧
              R ^ 2 / 2 ≤ ((Finset.range p₂.length).filter fun i =>
                θ.Eligible R (a :: p₂) i).card then ENNReal.ofReal (pathProb a p₂) else 0) ≤
              ∑' p₂ : List ℕ, if IsFirstVisit b a p₂ ∧
                R ^ 2 / 2 ≤ ((Finset.range (p₁ ++ p₂).length).filter fun i =>
                  θ.Eligible R (z :: (p₁ ++ p₂)) i).card then
                ENNReal.ofReal (pathProb a p₂) else 0 := by
          apply ENNReal.tsum_le_tsum
          intro p₂
          by_cases hf₂ : IsFirstVisit b a p₂
          · by_cases hc : R ^ 2 / 2 ≤ ((Finset.range p₂.length).filter fun i =>
              θ.Eligible R (a :: p₂) i).card
            · have hc' : R ^ 2 / 2 ≤ ((Finset.range (p₁ ++ p₂).length).filter fun i =>
                  θ.Eligible R (z :: (p₁ ++ p₂)) i).card := by
                apply hc.trans
                exact_mod_cast eligible_card_shift θ z a hza haU haK hf hp p₂
              simp only [List.length_append] at hc'
              simp [hf₂, hc, hc']
            · simp [hf₂, hc]
          · simp [hf₂]
        simp only [hf, ↓reduceIte]
        calc
          ENNReal.ofReal (pathProb z p₁) * ENNReal.ofReal c₀ ≤
              ENNReal.ofReal (pathProb z p₁) * ∑' p₂ : List ℕ,
                if IsFirstVisit b a p₂ ∧
                  R ^ 2 / 2 ≤ ((Finset.range (p₁ ++ p₂).length).filter fun i =>
                    θ.Eligible R (z :: (p₁ ++ p₂)) i).card then
                  ENNReal.ofReal (pathProb a p₂) else 0 :=
            mul_le_mul_of_nonneg_left ((htube R hRt).trans hinner) (by positivity)
          _ = _ := by
            rw [← ENNReal.tsum_mul_left]
            apply tsum_congr
            intro p₂
            by_cases hf₂ : IsFirstVisit b a p₂ <;> simp [hf₂]
    · simp [hf]
  calc
    ENNReal.ofReal c₀ = (∑' p₁ : List ℕ,
        if IsFirstVisit a z p₁ then ENNReal.ofReal (pathProb z p₁) else 0) *
          ENNReal.ofReal c₀ := by
      rw [tsum_isFirstVisit _ _ hza, one_mul]
    _ = ∑' p₁ : List ℕ, if IsFirstVisit a z p₁ then
        ENNReal.ofReal (pathProb z p₁) * ENNReal.ofReal c₀ else 0 := by
      rw [← ENNReal.tsum_mul_right]
      apply tsum_congr
      intro p₁
      by_cases hf : IsFirstVisit a z p₁ <;> simp [hf]
    _ ≤ ∑' p₁ : List ℕ, ∑' p₂ : List ℕ,
        if IsFirstVisit a z p₁ ∧ IsFirstVisit b a p₂ then
          ENNReal.ofReal (pathProb z p₁) * ENNReal.ofReal (pathProb a p₂) *
            (if R ^ 2 / 2 ≤ ((Finset.range (p₁ ++ p₂).length).filter fun i =>
              θ.Eligible R (z :: (p₁ ++ p₂)) i).card then 1 else 0) else 0 :=
      ENNReal.tsum_le_tsum hpoint
    _ = _ := by
      rw [← hcut]
      apply tsum_congr
      intro p
      by_cases hf : IsFirstVisit b z p
      · by_cases hc : R ^ 2 / 2 ≤ ((Finset.range p.length).filter fun i =>
          θ.Eligible R (z :: p) i).card <;> dsimp [b] at hf hc ⊢ <;> simp [hf, hc]
      · dsimp [b] at hf ⊢; simp [hf]

open scoped Classical in
private lemma long_path_le (z b : ℕ) (hzb : z ≤ b) {L : ℝ} (hL : 0 < L) :
    (∑' p : List ℕ, if IsFirstVisit b z p ∧ L < (p.length : ℝ) then
      ENNReal.ofReal (pathProb z p) else 0) ≤
      ENNReal.ofReal (3 / 2 * ((b : ℝ) ^ 2 - (z : ℝ) ^ 2)) / ENNReal.ofReal L := by
  apply (ENNReal.le_div_iff_mul_le
    (Or.inl (ENNReal.ofReal_pos.mpr hL).ne') (Or.inl ENNReal.ofReal_ne_top)).2
  calc
    (∑' p : List ℕ, if IsFirstVisit b z p ∧ L < (p.length : ℝ) then
        ENNReal.ofReal (pathProb z p) else 0) * ENNReal.ofReal L =
        ∑' p : List ℕ, ENNReal.ofReal L *
          (if IsFirstVisit b z p ∧ L < (p.length : ℝ) then
            ENNReal.ofReal (pathProb z p) else 0) := by
      rw [ENNReal.tsum_mul_left, mul_comm]
    _ ≤ ∑' p : List ℕ, if IsFirstVisit b z p then
        ENNReal.ofReal (pathProb z p) * (p.length : ℝ≥0∞) else 0 := by
      apply ENNReal.tsum_le_tsum
      intro p
      by_cases hf : IsFirstVisit b z p
      · by_cases hlen : L < (p.length : ℝ)
        · simp only [hf, hlen, ↓reduceIte]
          have hreal : L * pathProb z p ≤ pathProb z p * p.length := by
            nlinarith [pathProb_nonneg_aux z p]
          calc
            ENNReal.ofReal L * ENNReal.ofReal (pathProb z p) =
                ENNReal.ofReal (L * pathProb z p) := (ENNReal.ofReal_mul hL.le).symm
            _ ≤ ENNReal.ofReal (pathProb z p * p.length) := ENNReal.ofReal_le_ofReal hreal
            _ = ENNReal.ofReal (pathProb z p) * (p.length : ℝ≥0∞) := by
              rw [ENNReal.ofReal_mul (pathProb_nonneg_aux z p), ENNReal.ofReal_natCast]
        · simp [hf, hlen]
      · simp [hf]
    _ ≤ ENNReal.ofReal (3 / 2 * ((b : ℝ) ^ 2 - (z : ℝ) ^ 2)) :=
      tsum_isFirstVisit_length_le z b hzb

end BlockPath

open scoped Classical in
/-- **Path of a block.** From any state at most `R / 2` to `D R`, the chain has, with a probability
bounded below, a length of order at most `R ^ 2` and at least `R ^ 2 / 2` eligible indices. -/
theorem BlockParam.exists_le_tsum_path (θ : BlockParam) :
    ∃ p₀ : ℝ, 0 < p₀ ∧ ∃ H R₀ : ℝ,
    ∀ R : ℝ, R₀ ≤ R → ∀ z : ℕ, (z : ℝ) ≤ R / 2 →
      ENNReal.ofReal p₀ ≤ ∑' p : List ℕ,
        if IsFirstVisit ⌈θ.D * R⌉₊ z p ∧ (p.length : ℝ) ≤ H * R ^ 2 ∧
          R ^ 2 / 2 ≤ ((Finset.range p.length).filter fun i =>
            θ.Eligible R (z :: p) i).card then ENNReal.ofReal (pathProb z p) else 0 := by
  obtain ⟨c₀, hc₀, Rc, hcut⟩ := BlockPath.exists_cut_sum θ
  let H := 3 * (θ.D + 1) ^ 2 / c₀ + 1
  have hH : 0 < H := by dsimp [H]; positivity
  refine ⟨c₀ / 2, by positivity, H, max Rc 1, ?_⟩
  intro R hR z hz
  have hRc : Rc ≤ R := (le_max_left _ _).trans hR
  have hR1 : 1 ≤ R := (le_max_right _ _).trans hR
  have hR0 : 0 < R := by linarith
  let b := ⌈θ.D * R⌉₊
  have hD : 1 < θ.D := by linarith [θ.one_lt_K, θ.K_lt_U, θ.U_lt_D]
  have hzb : z ≤ b := by
    have hbR : θ.D * R ≤ (b : ℝ) := Nat.le_ceil _
    have hreal : (z : ℝ) ≤ (b : ℝ) := by nlinarith
    exact_mod_cast hreal
  have hLR : 0 < H * R ^ 2 := by positivity
  have hbR : (b : ℝ) < θ.D * R + 1 := Nat.ceil_lt_add_one (by positivity)
  have hb : (b : ℝ) ≤ (θ.D + 1) * R := by nlinarith
  have hb2 : (b : ℝ) ^ 2 ≤ (θ.D + 1) ^ 2 * R ^ 2 := by nlinarith [sq_nonneg (b : ℝ)]
  have hnum : 3 / 2 * ((b : ℝ) ^ 2 - (z : ℝ) ^ 2) ≤
      (3 / 2 * (θ.D + 1) ^ 2) * R ^ 2 := by nlinarith [sq_nonneg (z : ℝ)]
  have hHc : (H - 1) * c₀ = 3 * (θ.D + 1) ^ 2 := by
    dsimp [H]
    field_simp
    ring
  have hHbig : 3 * (θ.D + 1) ^ 2 < H * c₀ := by nlinarith
  have hHbigR : 3 * (θ.D + 1) ^ 2 * R ^ 2 < H * c₀ * R ^ 2 := by
    have := mul_lt_mul_of_pos_right hHbig (by positivity : 0 < R ^ 2)
    nlinarith
  have htail : 3 / 2 * ((b : ℝ) ^ 2 - (z : ℝ) ^ 2) / (H * R ^ 2) ≤ c₀ / 2 := by
    apply (div_le_iff₀ hLR).2
    nlinarith
  have hlong := BlockPath.long_path_le z b hzb hLR
  rw [← ENNReal.ofReal_div_of_pos hLR] at hlong
  have hlong' : (∑' p : List ℕ, if IsFirstVisit b z p ∧ H * R ^ 2 < (p.length : ℝ) then
      ENNReal.ofReal (pathProb z p) else 0) ≤ ENNReal.ofReal (c₀ / 2) :=
    hlong.trans (ENNReal.ofReal_le_ofReal htail)
  let S := ∑' p : List ℕ, if IsFirstVisit b z p ∧ (p.length : ℝ) ≤ H * R ^ 2 ∧
    R ^ 2 / 2 ≤ ((Finset.range p.length).filter fun i => θ.Eligible R (z :: p) i).card then
      ENNReal.ofReal (pathProb z p) else 0
  let B := ∑' p : List ℕ, if IsFirstVisit b z p ∧ H * R ^ 2 < (p.length : ℝ) ∧
    R ^ 2 / 2 ≤ ((Finset.range p.length).filter fun i => θ.Eligible R (z :: p) i).card then
      ENNReal.ofReal (pathProb z p) else 0
  let T := ∑' p : List ℕ, if IsFirstVisit b z p ∧
    R ^ 2 / 2 ≤ ((Finset.range p.length).filter fun i => θ.Eligible R (z :: p) i).card then
      ENNReal.ofReal (pathProb z p) else 0
  have hB : B ≤ ENNReal.ofReal (c₀ / 2) := by
    apply le_trans _ hlong'
    apply ENNReal.tsum_le_tsum
    intro p
    by_cases hf : IsFirstVisit b z p ∧ H * R ^ 2 < (p.length : ℝ) ∧
      R ^ 2 / 2 ≤ ((Finset.range p.length).filter fun i => θ.Eligible R (z :: p) i).card
    · simp [hf]
    · simp [hf]
  have hdecomp : T = S + B := by
    rw [← ENNReal.tsum_add]
    apply tsum_congr
    intro p
    by_cases hf : IsFirstVisit b z p ∧
      R ^ 2 / 2 ≤ ((Finset.range p.length).filter fun i => θ.Eligible R (z :: p) i).card
    · by_cases hlen : (p.length : ℝ) ≤ H * R ^ 2
      · have hnlong : ¬H * R ^ 2 < (p.length : ℝ) := not_lt_of_ge hlen
        simp [ hf, hlen, hnlong]
      · have hlong : H * R ^ 2 < (p.length : ℝ) := lt_of_not_ge hlen
        simp [ hf, hlen, hlong]
    · have hfS : ¬(IsFirstVisit b z p ∧ (p.length : ℝ) ≤ H * R ^ 2 ∧
          R ^ 2 / 2 ≤ ((Finset.range p.length).filter fun i =>
            θ.Eligible R (z :: p) i).card) := by
        intro h
        exact hf ⟨h.1, h.2.2⟩
      have hfB : ¬(IsFirstVisit b z p ∧ H * R ^ 2 < (p.length : ℝ) ∧
          R ^ 2 / 2 ≤ ((Finset.range p.length).filter fun i =>
            θ.Eligible R (z :: p) i).card) := by
        intro h
        exact hf ⟨h.1, h.2.2⟩
      simp [ hf, hfS, hfB]
  have htotal : ENNReal.ofReal c₀ ≤ S + B := by
    rw [← hdecomp]
    exact hcut R hRc z hz
  have hc₀q : ENNReal.ofReal c₀ = ENNReal.ofReal (c₀ / 2) + ENNReal.ofReal (c₀ / 2) := by
    calc
      ENNReal.ofReal c₀ = ENNReal.ofReal (c₀ / 2 + c₀ / 2) := by ring_nf
      _ = ENNReal.ofReal (c₀ / 2) + ENNReal.ofReal (c₀ / 2) :=
        ENNReal.ofReal_add (by positivity) (by positivity)
  have hcancel : ENNReal.ofReal (c₀ / 2) + B ≤ S + B := by
    calc
      ENNReal.ofReal (c₀ / 2) + B ≤ ENNReal.ofReal (c₀ / 2) + ENNReal.ofReal (c₀ / 2) :=
        add_le_add_right hB _
      _ = ENNReal.ofReal c₀ := hc₀q.symm
      _ ≤ S + B := htotal
  have hBtop : B ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hB
  exact (ENNReal.add_le_add_iff_right hBtop).mp hcancel

end SpineChain
end BrownianMap

/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Identification.TwoMetrics
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.Hom.ContinuousEval
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Tail of the volume of balls of a random pseudodistance

Bounds on the volume of balls of a random pseudodistance on the unit interval,
using moment estimates and Markov's inequality.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped unitInterval ENNReal

namespace BrownianMap

/-- The integrated `p`-th moment of the volume of a ball is measurable in the
pseudodistance. -/
private lemma measurable_ballVolume (a : ℝ) (p : ℕ) :
    Measurable fun D : C(I × I, ℝ) => ∫⁻ s : I, volume {t : I | D (s, t) ≤ a} ^ p ∂volume := by
  have hc : Continuous fun x : (C(I × I, ℝ) × I) × I => x.1.1 (x.1.2, x.2) := by
    fun_prop
  have hS : MeasurableSet {x : (C(I × I, ℝ) × I) × I | x.1.1 (x.1.2, x.2) ≤ a} :=
    (isClosed_Iic.preimage hc).measurableSet
  have hm : Measurable fun x : C(I × I, ℝ) × I => volume {t : I | x.1 (x.2, t) ≤ a} :=
    measurable_measure_prodMk_left hS
  have hm2 : Measurable fun x : C(I × I, ℝ) × I =>
      volume {t : I | x.1 (x.2, t) ≤ a} ^ p :=
    hm.pow_const p
  have hfin : Measurable (Function.uncurry fun (D : C(I × I, ℝ)) (s : I) =>
      volume {t : I | D (s, t) ≤ a} ^ p) := hm2
  exact hfin.lintegral_prod_right

/-- Deterministic lower bound for the moment of the ball of radius `2 a_k` when the
ball of radius `r > a_k / 2` is large. -/
private lemma ball_volume_deterministic {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    {D : C(I × I, ℝ)} (hD : IsPseudoDist fun s t => D (s, t))
    (A : ℝ) (hA : 1 ≤ A) {s : I} {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (h : A * r ^ (4 - δ) < volume.real {t : I | D (s, t) ≤ r})
    (p : ℕ) :
    ∃ k : ℕ, ENNReal.ofReal ((A * ((1 / 2 : ℝ) ^ k) ^ (4 - δ) / 16) ^ (p + 1)) ≤
      ∫⁻ y : I, volume {t : I | D (y, t) ≤ 2 * ((1 / 2 : ℝ) ^ k)} ^ p ∂volume := by
  obtain ⟨k, hk_lt, hk_le⟩ := exists_nat_pow_near_of_lt_one hr0 hr1
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 : ℝ) / 2 < 1)
  refine ⟨k, ?_⟩
  set a : ℝ := (1 / 2 : ℝ) ^ k with ha_def
  have ha_pos : 0 < a := by positivity
  have hk_lt' : a / 2 < r := by
    have hk_eq : a / 2 = (1 / 2 : ℝ) ^ (k + 1) := by
      rw [ha_def, pow_succ]
      ring
    linarith
  have hr_le : r ≤ a := hk_le
  have hApos : 0 < A := lt_of_lt_of_le zero_lt_one hA
  have hdpos : 0 < 4 - δ := by linarith
  have hB_meas : MeasurableSet {t : I | D (s, t) ≤ a} := by
    have hc : Continuous fun t : I => D (s, t) :=
      D.continuous.comp (continuous_const.prodMk continuous_id)
    exact (isClosed_Iic.preimage hc).measurableSet
  have hsub_r : {t : I | D (s, t) ≤ r} ⊆ {t : I | D (s, t) ≤ a} := by
    intro t ht
    exact le_trans ht hr_le
  have hmono : volume.real {t : I | D (s, t) ≤ r} ≤ volume.real {t : I | D (s, t) ≤ a} :=
    measureReal_mono hsub_r
  have hlow0 : A * r ^ (4 - δ) < volume.real {t : I | D (s, t) ≤ a} :=
    lt_of_lt_of_le h hmono
  have hrpow : (a / 2) ^ (4 - δ) < r ^ (4 - δ) :=
    Real.rpow_lt_rpow (by positivity) hk_lt' hdpos
  have hlow1 : A * (a / 2) ^ (4 - δ) < volume.real {t : I | D (s, t) ≤ a} := by
    calc A * (a / 2) ^ (4 - δ) < A * r ^ (4 - δ) :=
          mul_lt_mul_of_pos_left hrpow hApos
      _ < volume.real {t : I | D (s, t) ≤ a} := hlow0
  have h2le : (2 : ℝ) ^ (4 - δ) ≤ 16 := by
    calc (2 : ℝ) ^ (4 - δ) ≤ (2 : ℝ) ^ (4 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 16 := by norm_num [Real.rpow_natCast]
  have hapow_pos : 0 < a ^ (4 - δ) := Real.rpow_pos_of_pos ha_pos _
  have hinv : (1 : ℝ) / 16 ≤ 1 / (2 : ℝ) ^ (4 - δ) :=
    one_div_le_one_div_of_le (by positivity) h2le
  have hlow2 : A * a ^ (4 - δ) / 16 ≤ A * (a / 2) ^ (4 - δ) := by
    calc A * a ^ (4 - δ) / 16 = A * (a ^ (4 - δ) * (1 / 16)) := by ring
      _ ≤ A * (a ^ (4 - δ) * (1 / (2 : ℝ) ^ (4 - δ))) := by
          gcongr
      _ = A * (a / 2) ^ (4 - δ) := by
          rw [Real.div_rpow ha_pos.le (by norm_num) (4 - δ)]
          ring
  have hlow : A * a ^ (4 - δ) / 16 < volume.real {t : I | D (s, t) ≤ a} :=
    lt_of_le_of_lt hlow2 hlow1
  have hof : ENNReal.ofReal (A * a ^ (4 - δ) / 16) ≤ volume {t : I | D (s, t) ≤ a} := by
    calc ENNReal.ofReal (A * a ^ (4 - δ) / 16)
        ≤ ENNReal.ofReal (volume.real {t : I | D (s, t) ≤ a}) :=
          ENNReal.ofReal_le_ofReal hlow.le
      _ = volume {t : I | D (s, t) ≤ a} := ofReal_measureReal (by finiteness)
  have hsub_y : ∀ y ∈ {t : I | D (s, t) ≤ a},
      {t : I | D (s, t) ≤ a} ⊆ {t : I | D (y, t) ≤ 2 * a} := by
    intro y hy t ht
    have h1 : D (y, t) ≤ D (y, s) + D (s, t) := hD.triangle y s t
    have h2 : D (y, s) = D (s, y) := hD.symm y s
    have hy' : D (s, y) ≤ a := hy
    have ht' : D (s, t) ≤ a := ht
    change D (y, t) ≤ 2 * a
    linarith
  have hlin : (volume {t : I | D (s, t) ≤ a}) ^ (p + 1) ≤
      ∫⁻ y : I, volume {t : I | D (y, t) ≤ 2 * a} ^ p ∂volume := by
    calc (volume {t : I | D (s, t) ≤ a}) ^ (p + 1)
        = ∫⁻ y in {t : I | D (s, t) ≤ a}, (volume {t : I | D (s, t) ≤ a}) ^ p ∂volume := by
          rw [setLIntegral_const, ← pow_succ]
      _ ≤ ∫⁻ y in {t : I | D (s, t) ≤ a},
            volume {t : I | D (y, t) ≤ 2 * a} ^ p ∂volume := by
          apply setLIntegral_mono' hB_meas
          intro y hy
          exact pow_le_pow_left' (measure_mono (hsub_y y hy)) p
      _ ≤ ∫⁻ y : I, volume {t : I | D (y, t) ≤ 2 * a} ^ p ∂volume :=
          setLIntegral_le_lintegral _ _
  have hpow : ENNReal.ofReal ((A * a ^ (4 - δ) / 16) ^ (p + 1)) ≤
      (volume {t : I | D (s, t) ≤ a}) ^ (p + 1) := by
    rw [ENNReal.ofReal_pow (show 0 ≤ A * a ^ (4 - δ) / 16 by positivity)]
    exact pow_le_pow_left' hof (p + 1)
  exact le_trans hpow hlin

/-- Real-variable algebra in the Markov estimate. -/
private lemma alg_bound {C0 A δ a : ℝ} {p : ℕ} (hC0 : 0 ≤ C0) (hA : 1 ≤ A)
    (ha0 : 0 < a) (ha1 : a ≤ 1) (hp : 1 ≤ p)
    (hm : 1 ≤ ((p + 1 : ℕ) : ℝ) * δ - 6) :
    (((A * a ^ (4 - δ) / 16) ^ (p + 1))⁻¹) * (C0 * (2 * a) ^ (4 * p - 2)) ≤
      C0 * 2 ^ (4 * p - 2) * (16 / A) ^ (p + 1) * a := by
  set B : ℝ := A * a ^ (4 - δ) / 16 with hB_def
  have hBpos : 0 < B := by
    rw [hB_def]
    positivity
  have hapow_pos : 0 < a ^ (4 - δ) := Real.rpow_pos_of_pos ha0 _
  have hApos : 0 < A := lt_of_lt_of_le zero_lt_one hA
  have hBinv : B⁻¹ = (16 / A) * (a ^ (4 - δ))⁻¹ := by
    rw [hB_def]
    field_simp [hApos.ne', hapow_pos.ne']
  have hpowB : (B ^ (p + 1))⁻¹ = (16 / A) ^ (p + 1) * (((a ^ (4 - δ)) ^ (p + 1))⁻¹) := by
    rw [← inv_pow, hBinv, mul_pow, inv_pow]
  have h2pow : (2 * a) ^ (4 * p - 2) = 2 ^ (4 * p - 2) * a ^ (4 * p - 2) := by
    rw [mul_pow]
  have hcast : ((4 * p - 2 : ℕ) : ℝ) = 4 * (p : ℝ) - 2 := by
    have h2 : 2 ≤ 4 * p := by omega
    rw [Nat.cast_sub h2]
    push_cast
    ring
  have hexp : ((4 * p - 2 : ℕ) : ℝ) - (4 - δ) * ((p + 1 : ℕ) : ℝ) =
      ((p + 1 : ℕ) : ℝ) * δ - 6 := by
    rw [hcast]
    push_cast
    ring
  have hbase : (a ^ (4 - δ)) ^ (p + 1) = a ^ ((4 - δ) * ((p + 1 : ℕ) : ℝ)) := by
    rw [← Real.rpow_natCast (a ^ (4 - δ)) (p + 1)]
    exact (Real.rpow_mul ha0.le (4 - δ) _).symm
  have hcombine : ((a ^ (4 - δ)) ^ (p + 1))⁻¹ * a ^ (4 * p - 2) =
      a ^ (((p + 1 : ℕ) : ℝ) * δ - 6) := by
    rw [hbase, ← Real.rpow_natCast a (4 * p - 2), ← Real.rpow_neg ha0.le,
      ← Real.rpow_add ha0]
    congr 1
    rw [show -((4 - δ) * ((p + 1 : ℕ) : ℝ)) + ((4 * p - 2 : ℕ) : ℝ) =
      ((4 * p - 2 : ℕ) : ℝ) - (4 - δ) * ((p + 1 : ℕ) : ℝ) by ring]
    exact hexp
  have hmain : ((a ^ (4 - δ)) ^ (p + 1))⁻¹ * a ^ (4 * p - 2) ≤ a := by
    rw [hcombine]
    have hle : a ^ (((p + 1 : ℕ) : ℝ) * δ - 6) ≤ a ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge ha0 ha1 hm
    simpa [Real.rpow_one] using hle
  calc (((A * a ^ (4 - δ) / 16) ^ (p + 1))⁻¹) * (C0 * (2 * a) ^ (4 * p - 2))
      = C0 * 2 ^ (4 * p - 2) *
          ((16 / A) ^ (p + 1) * (((a ^ (4 - δ)) ^ (p + 1))⁻¹ * a ^ (4 * p - 2))) := by
        rw [← hB_def, hpowB, h2pow]
        ring
    _ ≤ C0 * 2 ^ (4 * p - 2) * ((16 / A) ^ (p + 1) * a) := by
        gcongr
    _ = C0 * 2 ^ (4 * p - 2) * (16 / A) ^ (p + 1) * a := by ring

variable {π : Measure C(I × I, ℝ)}

/-- **Tail of the volume of the balls.** Let `D` be a random pseudodistance on the times
such that the volume of the ball of radius `a` around a uniform time has a moment of order
`p` at most a constant times `a ^ (4 p - 2)`, for all `p`. Then the greatest ratio of the
volume of a ball of radius `r ≤ 1` to `r ^ (4 - δ)` has a tail that decreases faster than
all powers. -/
theorem exists_measure_volume_ball_le (hD : ∀ᵐ D ∂π, IsPseudoDist fun s t => D (s, t))
    (hvol : ∀ p : ℕ, 1 ≤ p → ∃ C : ℝ, ∀ a : ℝ, 0 < a →
      ∫⁻ D, ∫⁻ s, volume {t : I | D (s, t) ≤ a} ^ p ∂volume ∂π ≤
        ENNReal.ofReal (C * a ^ (4 * p - 2)))
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) (q : ℕ) :
    ∃ C : ℝ, ∀ A : ℝ, 1 ≤ A →
      π {D | ∃ s : I, ∃ r ∈ Ioc (0 : ℝ) 1, A * r ^ (4 - δ) <
        volume.real {t : I | D (s, t) ≤ r}} ≤ ENNReal.ofReal (C / A ^ q) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (7 / δ)
  have hNpos : 0 < N := by
    exact_mod_cast lt_trans (div_pos (by norm_num) hδ) hN
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hNpos.ne'
  let p : ℕ := max 1 (max q (N - 1))
  have hp : 1 ≤ p := le_max_left _ _
  have hqp : q ≤ p + 1 := by
    have hq : q ≤ p := le_trans (le_max_left q (N - 1)) (le_max_right 1 _)
    omega
  have hNp : N ≤ p + 1 := by
    have hNle : N - 1 ≤ p := le_trans (le_max_right q (N - 1)) (le_max_right 1 _)
    omega
  have hm : 1 ≤ ((p + 1 : ℕ) : ℝ) * δ - 6 := by
    have hNδ : 7 < (N : ℝ) * δ := by
      have := mul_lt_mul_of_pos_right hN hδ
      have hδne : δ ≠ 0 := hδ.ne'
      rwa [div_mul_cancel₀ _ hδne] at this
    have hNp' : (N : ℝ) ≤ ((p + 1 : ℕ) : ℝ) := by exact_mod_cast hNp
    have h7 : 7 ≤ ((p + 1 : ℕ) : ℝ) * δ :=
      le_trans hNδ.le (mul_le_mul_of_nonneg_right hNp' hδ.le)
    linarith
  obtain ⟨Craw, hCraw⟩ := hvol p hp
  let C0 : ℝ := max Craw 0
  have hC0 : 0 ≤ C0 := le_max_right _ _
  have hvolp : ∀ a : ℝ, 0 < a →
      ∫⁻ D, ∫⁻ s, volume {t : I | D (s, t) ≤ a} ^ p ∂volume ∂π ≤
        ENNReal.ofReal (C0 * a ^ (4 * p - 2)) := by
    intro a ha
    have hpowpos : 0 < a ^ (4 * p - 2) := pow_pos ha _
    have hle : Craw * a ^ (4 * p - 2) ≤ C0 * a ^ (4 * p - 2) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hpowpos.le
    exact le_trans (hCraw a ha) (ENNReal.ofReal_le_ofReal hle)
  let a : ℕ → ℝ := fun k => (1 / 2 : ℝ) ^ k
  let Cbig : ℝ := C0 * 2 ^ (4 * p - 2) * 16 ^ (p + 1) * 2
  refine ⟨Cbig, fun A hA => ?_⟩
  let ε : ℕ → ℝ≥0∞ := fun k =>
    ENNReal.ofReal ((A * a k ^ (4 - δ) / 16) ^ (p + 1))
  let V : ℕ → C(I × I, ℝ) → ℝ≥0∞ := fun k D =>
    ∫⁻ s : I, volume {t : I | D (s, t) ≤ 2 * a k} ^ p ∂volume
  let B : ℕ → Set C(I × I, ℝ) := fun k => {D | ε k ≤ V k D}
  have hsubset : {D | ∃ s : I, ∃ r ∈ Ioc (0 : ℝ) 1,
      A * r ^ (4 - δ) < volume.real {t : I | D (s, t) ≤ r}}
      ⊆ {D | ¬ IsPseudoDist fun s t => D (s, t)} ∪ ⋃ k, B k := by
    intro D hDmem
    by_cases hPD : IsPseudoDist fun s t => D (s, t)
    · right
      obtain ⟨s, r, hr, hlt⟩ := hDmem
      obtain ⟨k, hk⟩ := ball_volume_deterministic hδ hδ' hPD A hA hr.1 hr.2 hlt p
      exact Set.mem_iUnion.mpr ⟨k, hk⟩
    · exact Or.inl hPD
  have hBk : ∀ k : ℕ, π (B k) ≤
      ENNReal.ofReal (C0 * 2 ^ (4 * p - 2) * (16 / A) ^ (p + 1) * a k) := by
    intro k
    have ha0 : 0 < a k := by positivity
    have ha1 : a k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hVmeas : Measurable (V k) := measurable_ballVolume (2 * a k) p
    have hmarkov : ε k * π (B k) ≤ ∫⁻ D, V k D ∂π :=
      mul_meas_ge_le_lintegral₀ hVmeas.aemeasurable (ε k)
    have hint : ∫⁻ D, V k D ∂π ≤ ENNReal.ofReal (C0 * (2 * a k) ^ (4 * p - 2)) :=
      hvolp (2 * a k) (by positivity)
    have hεpos : 0 < A * a k ^ (4 - δ) / 16 := by
      have hApos : 0 < A := lt_of_lt_of_le zero_lt_one hA
      exact div_pos (mul_pos hApos (Real.rpow_pos_of_pos ha0 _)) (by norm_num)
    have hε0 : ε k ≠ 0 := by
      dsimp [ε]
      rw [ENNReal.ofReal_eq_zero]
      exact not_le.mpr (pow_pos hεpos _)
    have hεtop : ε k ≠ ⊤ := ENNReal.ofReal_ne_top
    have h1 : π (B k) = (ε k)⁻¹ * (ε k * π (B k)) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel hε0 hεtop, one_mul]
    have h2 : π (B k) ≤ (ε k)⁻¹ * ENNReal.ofReal (C0 * (2 * a k) ^ (4 * p - 2)) := by
      rw [h1]
      exact mul_le_mul_right (le_trans hmarkov hint) (ε k)⁻¹
    have hε_inv : (ε k)⁻¹ =
        ENNReal.ofReal (((A * a k ^ (4 - δ) / 16) ^ (p + 1))⁻¹) := by
      dsimp [ε]
      exact (ENNReal.ofReal_inv_of_pos (pow_pos hεpos _)).symm
    have hreal : (((A * a k ^ (4 - δ) / 16) ^ (p + 1))⁻¹) *
        (C0 * (2 * a k) ^ (4 * p - 2)) ≤
        C0 * 2 ^ (4 * p - 2) * (16 / A) ^ (p + 1) * a k :=
      alg_bound hC0 hA ha0 ha1 hp hm
    have hnonneg : 0 ≤ ((A * a k ^ (4 - δ) / 16) ^ (p + 1))⁻¹ := by positivity
    calc π (B k) ≤ (ε k)⁻¹ * ENNReal.ofReal (C0 * (2 * a k) ^ (4 * p - 2)) := h2
      _ = ENNReal.ofReal ((((A * a k ^ (4 - δ) / 16) ^ (p + 1))⁻¹) *
            (C0 * (2 * a k) ^ (4 * p - 2))) := by
          rw [hε_inv, ← ENNReal.ofReal_mul hnonneg]
      _ ≤ ENNReal.ofReal (C0 * 2 ^ (4 * p - 2) * (16 / A) ^ (p + 1) * a k) :=
          ENNReal.ofReal_le_ofReal hreal
  have hN0 : π {D | ¬ IsPseudoDist fun s t => D (s, t)} = 0 := ae_iff.mp hD
  let K : ℝ := C0 * 2 ^ (4 * p - 2) * (16 / A) ^ (p + 1)
  have hK : 0 ≤ K := by positivity
  have hsum_bd : ∑' k, π (B k) ≤ ∑' k, ENNReal.ofReal (K * a k) :=
    ENNReal.tsum_le_tsum (by simpa [K] using hBk)
  have hsum_eq : ∑' k, ENNReal.ofReal (K * a k) = ENNReal.ofReal K * 2 := by
    have ha_ofReal : ∀ k : ℕ, ENNReal.ofReal (a k) = (2⁻¹ : ℝ≥0∞) ^ k := by
      intro k
      dsimp [a]
      rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ (1 / 2 : ℝ))]
      congr 1
      rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
      rw [ENNReal.ofReal_inv_of_pos zero_lt_two]
      norm_num
    calc ∑' k, ENNReal.ofReal (K * a k)
        = ∑' k, ENNReal.ofReal K * (2⁻¹ : ℝ≥0∞) ^ k := by
          apply tsum_congr
          intro k
          rw [ENNReal.ofReal_mul hK, ha_ofReal k]
      _ = ENNReal.ofReal K * ∑' k, (2⁻¹ : ℝ≥0∞) ^ k := ENNReal.tsum_mul_left
      _ = ENNReal.ofReal K * 2 := by rw [ENNReal.tsum_geometric_two]
  have hKA : K * 2 = Cbig / A ^ (p + 1) := by
    dsimp [K, Cbig]
    rw [div_pow]
    field_simp [show A ≠ 0 by linarith]
  have hAq : Cbig / A ^ (p + 1) ≤ Cbig / A ^ q := by
    have hApos : 0 < A := lt_of_lt_of_le zero_lt_one hA
    have hCbig0 : 0 ≤ Cbig := by positivity
    have hAq_le : A ^ q ≤ A ^ (p + 1) := pow_le_pow_right₀ hA hqp
    exact div_le_div_of_nonneg_left hCbig0 (pow_pos hApos q) hAq_le
  calc π {D | ∃ s : I, ∃ r ∈ Ioc (0 : ℝ) 1,
        A * r ^ (4 - δ) < volume.real {t : I | D (s, t) ≤ r}}
      ≤ π ({D | ¬ IsPseudoDist fun s t => D (s, t)} ∪ ⋃ k, B k) := measure_mono hsubset
    _ ≤ π {D | ¬ IsPseudoDist fun s t => D (s, t)} + π (⋃ k, B k) := measure_union_le _ _
    _ = π (⋃ k, B k) := by rw [hN0, zero_add]
    _ ≤ ∑' k, π (B k) := measure_iUnion_le _
    _ ≤ ∑' k, ENNReal.ofReal (K * a k) := hsum_bd
    _ = ENNReal.ofReal K * 2 := hsum_eq
    _ = ENNReal.ofReal (K * 2) := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul hK]
    _ = ENNReal.ofReal (Cbig / A ^ (p + 1)) := by rw [hKA]
    _ ≤ ENNReal.ofReal (Cbig / A ^ q) := ENNReal.ofReal_le_ofReal hAq

/-- **Volume of the balls.** Under the same hypothesis, almost surely the volume of all
balls of radius `r` is at most a constant times `r ^ (4 - δ)`. -/
theorem ae_exists_forall_volume_ball_le (hD : ∀ᵐ D ∂π, IsPseudoDist fun s t => D (s, t))
    (hvol : ∀ p : ℕ, 1 ≤ p → ∃ C : ℝ, ∀ a : ℝ, 0 < a →
      ∫⁻ D, ∫⁻ s, volume {t : I | D (s, t) ≤ a} ^ p ∂volume ∂π ≤
        ENNReal.ofReal (C * a ^ (4 * p - 2)))
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    ∀ᵐ D ∂π, ∃ C : ℝ, ∀ (s : I) (r : ℝ), 0 < r →
      volume.real {t : I | D (s, t) ≤ r} ≤ C * r ^ (4 - δ) := by
  obtain ⟨C, hC⟩ := exists_measure_volume_ball_le hD hvol hδ hδ' 1
  let E : ℕ → Set C(I × I, ℝ) := fun m => {D | ∃ s : I, ∃ r ∈ Ioc (0 : ℝ) 1,
    ((m : ℕ) : ℝ) * r ^ (4 - δ) < volume.real {t : I | D (s, t) ≤ r}}
  let Bad : Set C(I × I, ℝ) := {D | ¬ ∃ C' : ℝ, ∀ (s : I) (r : ℝ), 0 < r →
    volume.real {t : I | D (s, t) ≤ r} ≤ C' * r ^ (4 - δ)}
  have hBad_sub : Bad ⊆ ⋂ m : ℕ, E (m + 1) := by
    intro D hDmem
    rw [Set.mem_iInter]
    intro m
    by_contra hnot
    have hbound : ∀ (s : I), ∀ r ∈ Ioc (0 : ℝ) 1,
        volume.real {t : I | D (s, t) ≤ r} ≤ ((m + 1 : ℕ) : ℝ) * r ^ (4 - δ) := by
      intro s r hr
      by_contra hgt
      exact hnot ⟨s, r, hr, lt_of_not_ge hgt⟩
    apply hDmem
    refine ⟨((m + 1 : ℕ) : ℝ), ?_⟩
    intro s r hr0
    by_cases hr1 : r ≤ 1
    · exact hbound s r ⟨hr0, hr1⟩
    · rw [not_le] at hr1
      have hvol_le : volume.real {t : I | D (s, t) ≤ r} ≤ 1 := by
        calc volume.real {t : I | D (s, t) ≤ r}
            ≤ volume.real (Set.univ : Set I) := measureReal_mono (subset_univ _)
          _ = 1 := by simp [Measure.real]
      have hrpow : 1 ≤ r ^ (4 - δ) := by
        have hpos : 0 ≤ 4 - δ := by linarith
        calc (1 : ℝ) = (1 : ℝ) ^ (4 - δ) := (Real.one_rpow _).symm
          _ ≤ r ^ (4 - δ) := Real.rpow_le_rpow (by norm_num) hr1.le hpos
      have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_pos m
      calc volume.real {t : I | D (s, t) ≤ r} ≤ 1 := hvol_le
        _ ≤ ((m + 1 : ℕ) : ℝ) * r ^ (4 - δ) := by
            calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
              _ ≤ ((m + 1 : ℕ) : ℝ) * r ^ (4 - δ) :=
                mul_le_mul hm1 hrpow zero_le_one (by positivity)
  have hlim : Tendsto (fun m : ℕ => ENNReal.ofReal (C / ((m + 1 : ℕ) : ℝ)))
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun m : ℕ => C / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
      exact h1.const_div_atTop C
    simpa using ENNReal.tendsto_ofReal h0
  have hBad_zero : π Bad = 0 := by
    have hle : π Bad ≤ 0 := by
      apply ge_of_tendsto hlim
      filter_upwards with m
      calc π Bad ≤ π (E (m + 1)) := measure_mono (hBad_sub.trans (Set.iInter_subset _ m))
        _ ≤ ENNReal.ofReal (C / ((m + 1 : ℕ) : ℝ)) := by
            have hCm := hC ((m + 1 : ℕ) : ℝ)
              (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m))
            simp only [pow_one] at hCm
            exact hCm
    exact le_antisymm hle zero_le
  exact ae_iff.mpr hBad_zero

end BrownianMap

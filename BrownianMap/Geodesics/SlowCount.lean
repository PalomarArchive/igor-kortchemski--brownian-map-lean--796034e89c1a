/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Geodesics.FarTimes
public import BrownianMap.Geodesics.SlowLimit
public import BrownianMap.Geodesics.SlowTime
public import BrownianMap.Identification.LimitCode
public import BrownianMap.Limits.LimitCode
public import BrownianMap.Limits.TripleLaw
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Slow variation of the distance to the geodesic to the least label

We prove that, almost surely in a limit of the rescaled contour, labels and distances of uniform
trees, and for almost all times, the number of dyadic levels of the geodesic to the least label,
away from its starting point, without a full speed step of the distance to the given time is small.
-/

@[expose] public section

open Filter MeasureTheory Set Topology BGW.ContinuumTrees.Coding
open scoped unitInterval ENNReal

namespace BrownianMap

private abbrev TripleCode := C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)

/-! ### Elementary estimates -/

/-- The mesh size `2 ^ (-k)`, written as `(1 / 2) ^ k`. -/
private noncomputable def gridScale (k : ℕ) : ℝ := ((1 / 2 : ℝ) ^ k)

private lemma gridScale_pos (k : ℕ) : 0 < gridScale k := by
  unfold gridScale
  positivity

private lemma gridScale_le_one (k : ℕ) : gridScale k ≤ 1 := by
  unfold gridScale
  exact pow_le_one₀ (by norm_num) (by norm_num)

private lemma gridScale_eq_one_div (k : ℕ) : gridScale k = 1 / (2 : ℝ) ^ k := by
  unfold gridScale
  rw [one_div_pow]

private lemma gridScale_tendsto_zero : Tendsto gridScale atTop (𝓝 0) := by
  unfold gridScale
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

private lemma gridScale_rpow_tendsto_zero :
    Tendsto (fun k : ℕ => (gridScale k) ^ (1 / 4 : ℝ)) atTop (𝓝 0) := by
  have h := gridScale_tendsto_zero.rpow_const (p := (1 / 4 : ℝ)) (by norm_num)
  simpa using h

private lemma real_rpow_gridScale (k : ℕ) (β : ℝ) :
    (gridScale k) ^ β = (2 : ℝ) ^ (-(k : ℝ) * β) := by
  have h2 : (2 : ℝ) ^ k = (2 : ℝ) ^ (k : ℝ) := (Real.rpow_natCast 2 k).symm
  have hinv : ((2 : ℝ) ^ k)⁻¹ = (2 : ℝ) ^ (-(k : ℝ)) := by
    rw [h2, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  rw [gridScale_eq_one_div, one_div, hinv, Real.rpow_mul (by norm_num)]

private lemma gridScale_pow_scale_eq (k : ℕ) (β₁ β : ℝ) :
    (2 : ℝ) ^ k * (gridScale k) ^ β₁ * (2 : ℝ) ^ (-(1 - β) * (k : ℝ)) =
      (2 : ℝ) ^ (-(β₁ - β) * (k : ℝ)) := by
  have h2k : (2 : ℝ) ^ k = (2 : ℝ) ^ (k : ℝ) := (Real.rpow_natCast 2 k).symm
  rw [h2k, real_rpow_gridScale]
  have hpos : (0 : ℝ) < 2 := by norm_num
  rw [← Real.rpow_add hpos, ← Real.rpow_add hpos]
  congr 1
  ring

private lemma isFarTime_mono {e z : C(I, ℝ)} {x y : ℝ} (hxy : y ≤ x) {t s : I}
    (h : IsFarTime e z x t s) : IsFarTime e z y t s := by
  rcases h with ⟨q, hq, hmin, hxq⟩
  exact ⟨q, hq, hmin, lt_of_le_of_lt hxy hxq⟩

/-- For a continuous function on the interval, a nonempty level set attains a last point, after
which all values are strictly larger provided the level is negative. -/
private lemma exists_isLastTime_eq_of_lt_zero {z : C(I, ℝ)} {c : ℝ} (hc : c < 0)
    (h0 : z 1 = 0) (hne : ∃ s : I, z s = c) :
    ∃ s' : I, IsLastTime z s' ∧ z s' = c := by
  let S : Set I := {s : I | z s = c}
  have hSclosed : IsClosed S := isClosed_singleton.preimage z.continuous
  have hScompact : IsCompact S := hSclosed.isCompact
  have hSne : S.Nonempty := hne
  obtain ⟨s', hs'S, hs'max⟩ :=
    hScompact.exists_isMaxOn hSne (f := id) continuous_id.continuousOn
  rw [isMaxOn_iff] at hs'max
  refine ⟨s', ?_, hs'S⟩
  intro p hp
  have hnotmem : p ∉ S := by
    intro hpS
    have hle : p ≤ s' := hs'max p hpS
    exact (not_le_of_gt hp) hle
  have hne' : z p ≠ c := hnotmem
  have hge : c ≤ z p := by
    by_contra hlt
    push Not at hlt
    have hmem : c ∈ Icc (z p) (z 1) := ⟨hlt.le, by rw [h0]; exact hc.le⟩
    have hcont : ContinuousOn (fun x : I => z x) (Icc p (1 : I)) :=
      z.continuous.continuousOn
    rcases intermediate_value_Icc (show p ≤ (1 : I) from p.property.2) hcont hmem with
      ⟨q, hq, hzq⟩
    have hqS : q ∈ S := hzq
    have hqle : q ≤ s' := hs'max q hqS
    have hpq : p ≤ q := hq.1
    have hps' : p ≤ s' := le_trans hpq hqle
    exact (not_le_of_gt hp) hps'
  rw [hs'S]
  exact lt_of_le_of_ne hge hne'.symm

/-- A bound on the number of natural indices in `Ioo L U` above a real threshold. -/
private lemma card_filter_Ioo_le {L U : ℕ} {T : ℝ} (hTU : T ≤ (U : ℝ)) :
    ((((Finset.Ioo L U).filter fun i : ℕ => T ≤ (i : ℝ)).card : ℕ) : ℝ) ≤ (U : ℝ) - T := by
  let C := ⌈T⌉₊
  have hsub : (Finset.Ioo L U).filter (fun i : ℕ => T ≤ (i : ℝ)) ⊆ Finset.Ico C U := by
    intro i hi
    rw [Finset.mem_filter, Finset.mem_Ioo] at hi
    rw [Finset.mem_Ico]
    refine ⟨Nat.ceil_le.mpr hi.2, hi.1.2⟩
  have hle : ((Finset.Ioo L U).filter (fun i : ℕ => T ≤ (i : ℝ))).card ≤ (Finset.Ico C U).card :=
    Finset.card_le_card hsub
  have hCU : C ≤ U := Nat.ceil_le.mpr hTU
  have hc : ((Finset.Ico C U).card : ℝ) = (U : ℝ) - (C : ℝ) := by
    rw [Nat.card_Ico, Nat.cast_sub hCU]
  have hcast_le : ((((Finset.Ioo L U).filter fun i : ℕ => T ≤ (i : ℝ)).card : ℕ) : ℝ) ≤
      ((Finset.Ico C U).card : ℝ) := by exact_mod_cast hle
  have hCge : T ≤ (C : ℝ) := Nat.le_ceil T
  calc
    ((((Finset.Ioo L U).filter fun i : ℕ => T ≤ (i : ℝ)).card : ℕ) : ℝ)
        ≤ ((Finset.Ico C U).card : ℝ) := hcast_le
    _ = (U : ℝ) - (C : ℝ) := hc
    _ ≤ (U : ℝ) - T := by linarith

/-! ### The measurable cover of the slow triples at a dyadic level -/

/-- The slow triples at the label `-i / 2 ^ k`, with the fixed cutoff `1 / (m + 1)` and margin
`1 / (m + 2)`. -/
private def slowTripleSet (m k i : ℕ) : Set TripleCode :=
  slowTriples (1 / ((m : ℝ) + 2)) (2 * (gridScale k) ^ (1 / 4 : ℝ))
    ((i : ℝ) / (2 : ℝ) ^ k) (gridScale k)

/-- The indices `i` at scale `k` that are in the range `[1 / (m + 1), ∞)` and above the mesh
size `2 ^ (-k)`. -/
private def goodIndex (m k i : ℕ) : Prop :=
  (1 / ((m : ℝ) + 1)) * (2 : ℝ) ^ k ≤ (i : ℝ) ∧
    gridScale k < (i : ℝ) / (2 : ℝ) ^ k

/-- A measurable hull of `slowTripleSet m k i`. -/
private noncomputable def hullSet (μ : Measure TripleCode) (m k i : ℕ) : Set TripleCode :=
  toMeasurable μ (slowTripleSet m k i)

/-- The indicator term of the index `i` in the measurable cover. -/
private noncomputable def slowTerm (μ : Measure TripleCode) (m k i : ℕ) :
    TripleCode → ℝ≥0∞ := by
  classical
  exact if goodIndex m k i then (hullSet μ m k i).indicator (1 : TripleCode → ℝ≥0∞) else 0

/-- The number of slow indices between `0` and `a 2 ^ k`, with each slow set replaced by a
measurable hull. -/
private noncomputable def slowCountHull (μ : Measure TripleCode) (m a k : ℕ) :
    TripleCode → ℝ≥0∞ := by
  classical
  exact fun y => ∑ i ∈ Finset.range (⌊(a : ℝ) * (2 : ℝ) ^ k⌋₊ + 1), slowTerm μ m k i y

private lemma measurable_slowTerm (μ : Measure TripleCode) (m k i : ℕ) :
    Measurable (slowTerm μ m k i) := by
  classical
  unfold slowTerm
  split_ifs
  · exact measurable_const.indicator (measurableSet_toMeasurable μ _)
  · exact measurable_const

private lemma measurable_slowCountHull (μ : Measure TripleCode) (m a k : ℕ) :
    Measurable (slowCountHull μ m a k) := by
  classical
  unfold slowCountHull
  exact Finset.measurable_sum _ fun i _ => measurable_slowTerm μ m k i

private lemma lintegral_slowTerm_le {μ : Measure TripleCode} {m k i : ℕ} {C β₁ : ℝ}
    (hbound : ∀ r x : ℝ, 1 / ((m : ℝ) + 1) ≤ r → 0 < x → x ≤ 1 → x < r →
      μ (slowTriples (1 / ((m : ℝ) + 2)) (2 * x ^ (1 / 4 : ℝ)) r x) ≤
        ENNReal.ofReal (C * x ^ β₁)) :
    ∫⁻ y, slowTerm μ m k i y ∂μ ≤ ENNReal.ofReal (C * (gridScale k) ^ β₁) := by
  classical
  unfold slowTerm
  by_cases hg : goodIndex m k i
  · simp only [hg, ↓reduceIte]
    change (∫⁻ y, (toMeasurable μ (slowTripleSet m k i)).indicator (1 : TripleCode → ℝ≥0∞) y ∂μ) ≤
      ENNReal.ofReal (C * (gridScale k) ^ β₁)
    rw [lintegral_indicator_one (measurableSet_toMeasurable μ _), measure_toMeasurable]
    exact hbound ((i : ℝ) / (2 : ℝ) ^ k) (gridScale k)
      (by
        have hp := gridScale_pos k
        have h2 : 0 < (2 : ℝ) ^ k := by positivity
        have hle := hg.1
        rw [le_div_iff₀ h2]
        simpa [mul_comm] using hle)
      (gridScale_pos k) (gridScale_le_one k) hg.2
  · simp only [hg, ↓reduceIte]
    change (∫⁻ _ : TripleCode, (0 : ℝ≥0∞) ∂μ) ≤ ENNReal.ofReal (C * (gridScale k) ^ β₁)
    rw [lintegral_zero]
    exact zero_le

private lemma lintegral_slowCountHull_le {μ : Measure TripleCode} {m a k : ℕ} {C β₁ : ℝ}
    (hCpos : 0 < C)
    (hbound : ∀ r x : ℝ, 1 / ((m : ℝ) + 1) ≤ r → 0 < x → x ≤ 1 → x < r →
      μ (slowTriples (1 / ((m : ℝ) + 2)) (2 * x ^ (1 / 4 : ℝ)) r x) ≤
        ENNReal.ofReal (C * x ^ β₁)) :
    ∫⁻ y, slowCountHull μ m a k y ∂μ ≤
      ENNReal.ofReal (((a : ℝ) + 1) * C * (2 : ℝ) ^ k * (gridScale k) ^ β₁) := by
  classical
  unfold slowCountHull
  rw [lintegral_finsetSum _ (fun i _ => measurable_slowTerm μ m k i)]
  have hterm : ∀ i ∈ Finset.range (⌊(a : ℝ) * (2 : ℝ) ^ k⌋₊ + 1),
      (∫⁻ y, slowTerm μ m k i y ∂μ) ≤ ENNReal.ofReal (C * (gridScale k) ^ β₁) := by
    intro i _
    exact lintegral_slowTerm_le (m := m) (k := k) (i := i) (β₁ := β₁) hbound
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range] at hsum
  have hcast1 : ((⌊(a : ℝ) * (2 : ℝ) ^ k⌋₊ + 1 : ℕ) : ℝ≥0∞) =
      ((⌊(a : ℝ) * (2 : ℝ) ^ k⌋₊ : ℕ) : ℝ≥0∞) + 1 := by
    push_cast
    ring
  have hcast2 : ENNReal.ofReal ((⌊(a : ℝ) * (2 : ℝ) ^ k⌋₊ + 1 : ℕ) : ℝ) =
      ((⌊(a : ℝ) * (2 : ℝ) ^ k⌋₊ : ℕ) : ℝ≥0∞) + 1 := by
    rw [show ((⌊(a : ℝ) * (2 : ℝ) ^ k⌋₊ + 1 : ℕ) : ℝ) =
        ((⌊(a : ℝ) * (2 : ℝ) ^ k⌋₊ : ℕ) : ℝ) + 1 by push_cast; ring]
    rw [ENNReal.ofReal_add (by positivity) (by norm_num), ENNReal.ofReal_natCast,
      ENNReal.ofReal_one]
  have hcard : ((⌊(a : ℝ) * (2 : ℝ) ^ k⌋₊ + 1 : ℕ) : ℝ≥0∞) =
      ENNReal.ofReal ((⌊(a : ℝ) * (2 : ℝ) ^ k⌋₊ + 1 : ℕ) : ℝ) := by
    rw [hcast1, hcast2]
  rw [hcard] at hsum
  refine hsum.trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hnonneg : 0 ≤ (a : ℝ) * (2 : ℝ) ^ k := by positivity
  have hfloor : ((⌊(a : ℝ) * (2 : ℝ) ^ k⌋₊ : ℕ) : ℝ) ≤ (a : ℝ) * (2 : ℝ) ^ k :=
    Nat.floor_le hnonneg
  have hcardle : (((⌊(a : ℝ) * (2 : ℝ) ^ k⌋₊ + 1 : ℕ) : ℝ)) ≤
      ((a : ℝ) + 1) * (2 : ℝ) ^ k := by
    have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    calc
      (((⌊(a : ℝ) * (2 : ℝ) ^ k⌋₊ + 1 : ℕ) : ℝ))
          = ((⌊(a : ℝ) * (2 : ℝ) ^ k⌋₊ : ℕ) : ℝ) + 1 := by push_cast; ring
      _ ≤ (a : ℝ) * (2 : ℝ) ^ k + 1 := by linarith
      _ ≤ (a : ℝ) * (2 : ℝ) ^ k + (2 : ℝ) ^ k := by linarith
      _ = ((a : ℝ) + 1) * (2 : ℝ) ^ k := by ring
  have hCnonneg : 0 ≤ C * (gridScale k) ^ β₁ := by
    have hx : 0 ≤ (gridScale k) ^ β₁ := (Real.rpow_pos_of_pos (gridScale_pos k) β₁).le
    positivity
  have hmul := mul_le_mul_of_nonneg_right hcardle hCnonneg
  calc
    (((⌊(a : ℝ) * (2 : ℝ) ^ k⌋₊ + 1 : ℕ) : ℝ)) * (C * (gridScale k) ^ β₁)
        ≤ (((a : ℝ) + 1) * (2 : ℝ) ^ k) * (C * (gridScale k) ^ β₁) := hmul
    _ = ((a : ℝ) + 1) * C * (2 : ℝ) ^ k * (gridScale k) ^ β₁ := by ring

private lemma slowTerm_le_one (μ : Measure TripleCode) (m k i : ℕ) (y : TripleCode) :
    slowTerm μ m k i y ≤ 1 := by
  classical
  unfold slowTerm
  split_ifs with hg
  · by_cases hy : y ∈ hullSet μ m k i
    · simp [hy]
    · simp [hy]
  · exact zero_le

private lemma slowCountHull_ne_top (μ : Measure TripleCode) (m a k : ℕ) (y : TripleCode) :
    slowCountHull μ m a k y ≠ ∞ := by
  classical
  unfold slowCountHull
  have hle : (∑ i ∈ Finset.range (⌊(a : ℝ) * (2 : ℝ) ^ k⌋₊ + 1), slowTerm μ m k i y) ≤
      (Finset.range (⌊(a : ℝ) * (2 : ℝ) ^ k⌋₊ + 1)).card := by
    calc
      (∑ i ∈ Finset.range (⌊(a : ℝ) * (2 : ℝ) ^ k⌋₊ + 1), slowTerm μ m k i y)
          ≤ ∑ _i ∈ Finset.range (⌊(a : ℝ) * (2 : ℝ) ^ k⌋₊ + 1), (1 : ℝ≥0∞) :=
            Finset.sum_le_sum fun i _ => slowTerm_le_one μ m k i y
      _ = (Finset.range (⌊(a : ℝ) * (2 : ℝ) ^ k⌋₊ + 1)).card := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  refine ne_top_of_le_ne_top ?_ hle
  exact ENNReal.natCast_ne_top _

private lemma measurable_scaled_slowCountHull (μ : Measure TripleCode) (m a k : ℕ) (s : ℝ) :
    Measurable (fun y => slowCountHull μ m a k y * ENNReal.ofReal s) :=
  (measurable_slowCountHull μ m a k).mul_const _

private lemma ae_eventually_scaled_slowCountHull_lt
    {π : ProbabilityMeasure TripleCode}
    {β β₁ : ℝ} (hβlt : β < β₁)
    {m a : ℕ} {C : ℝ} (hC : 0 < C)
    (hbound : ∀ r x : ℝ, 1 / ((m : ℝ) + 1) ≤ r → 0 < x → x ≤ 1 → x < r →
      (π : Measure TripleCode) (slowTriples (1 / ((m : ℝ) + 2)) (2 * x ^ (1 / 4 : ℝ)) r x) ≤
        ENNReal.ofReal (C * x ^ β₁))
    (j : ℕ) :
    ∀ᵐ y ∂(π : Measure TripleCode), ∀ᶠ k in atTop,
      (slowCountHull (π : Measure TripleCode) m a k y).toReal *
        (2 : ℝ) ^ (-(1 - β) * (k : ℝ)) < 1 / ((j : ℝ) + 1) := by
  classical
  let μ : Measure TripleCode := (π : Measure TripleCode)
  let ε : ℝ := 1 / ((j : ℝ) + 1)
  have hε : 0 < ε := by positivity
  let K : ℝ := ((a : ℝ) + 1) * C
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let ρ : ℝ := (2 : ℝ) ^ (-(β₁ - β))
  have hδ : 0 < β₁ - β := by linarith
  have hρ0 : 0 ≤ ρ := by
    dsimp [ρ]
    exact (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).le
  have hρ1 : ρ < 1 := by
    dsimp [ρ]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by linarith)
  have hρpow : ∀ k : ℕ, (2 : ℝ) ^ (-(β₁ - β) * (k : ℝ)) = ρ ^ k := by
    intro k
    dsimp [ρ]
    rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  let B : ℕ → Set TripleCode := fun k =>
    {y | ENNReal.ofReal ε ≤
      slowCountHull μ m a k y * ENNReal.ofReal ((2 : ℝ) ^ (-(1 - β) * (k : ℝ)))}
  have hBbound : ∀ k : ℕ, μ (B k) ≤ ENNReal.ofReal ((K / ε) * ρ ^ k) := by
    intro k
    let scl : ℝ := (2 : ℝ) ^ (-(1 - β) * (k : ℝ))
    have hscl0 : 0 ≤ scl := (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).le
    have hmeas : Measurable
        (fun y => slowCountHull μ m a k y * ENNReal.ofReal scl) :=
      measurable_scaled_slowCountHull μ m a k scl
    have hint0 := lintegral_slowCountHull_le (μ := μ) (m := m) (a := a) (k := k)
      (C := C) (β₁ := β₁) hC hbound
    have hint : (∫⁻ y, slowCountHull μ m a k y * ENNReal.ofReal scl ∂μ) ≤
        ENNReal.ofReal (K * ρ ^ k) := by
      rw [lintegral_mul_const _ (measurable_slowCountHull μ m a k)]
      calc
        (∫⁻ y, slowCountHull μ m a k y ∂μ) * ENNReal.ofReal scl
            ≤ ENNReal.ofReal ((((a : ℝ) + 1) * C * (2 : ℝ) ^ k *
                (gridScale k) ^ β₁)) * ENNReal.ofReal scl :=
              mul_le_mul_left hint0 (ENNReal.ofReal scl)
        _ = ENNReal.ofReal (K * ρ ^ k) := by
              have hfirst0 : 0 ≤ ((a : ℝ) + 1) * C * (2 : ℝ) ^ k *
                  (gridScale k) ^ β₁ := by
                have hx := (Real.rpow_pos_of_pos (gridScale_pos k) β₁).le
                positivity
              rw [← ENNReal.ofReal_mul hfirst0]
              apply congrArg ENNReal.ofReal
              have hinside :
                  ((((a : ℝ) + 1) * C * (2 : ℝ) ^ k * (gridScale k) ^ β₁) * scl) =
                    K * ρ ^ k := by
                dsimp [K, scl]
                calc
                  (((a : ℝ) + 1) * C * (2 : ℝ) ^ k * (gridScale k) ^ β₁) *
                      (2 : ℝ) ^ (-(1 - β) * (k : ℝ))
                      = ((a : ℝ) + 1) * C *
                          ((2 : ℝ) ^ k * (gridScale k) ^ β₁ *
                            (2 : ℝ) ^ (-(1 - β) * (k : ℝ))) := by ring
                  _ = ((a : ℝ) + 1) * C * (2 : ℝ) ^ (-(β₁ - β) * (k : ℝ)) := by
                        rw [gridScale_pow_scale_eq]
                  _ = K * ρ ^ k := by rw [hρpow]
              exact hinside
    have hmarkov := meas_ge_le_lintegral_div (μ := μ) hmeas.aemeasurable
      (ε := ENNReal.ofReal ε) (by
        rw [ne_eq, ENNReal.ofReal_eq_zero]
        push Not
        exact hε) ENNReal.ofReal_ne_top
    change μ (B k) ≤ _
    refine hmarkov.trans ?_
    refine (ENNReal.div_le_div_right hint (ENNReal.ofReal ε)).trans ?_
    rw [← ENNReal.ofReal_div_of_pos hε]
    apply ENNReal.ofReal_le_ofReal
    have hdiv : (K * ρ ^ k) / ε = (K / ε) * ρ ^ k := by
      field_simp [hε.ne']
    rw [hdiv]
  have htsum_bound : (∑' k : ℕ, μ (B k)) ≤
      ∑' k : ℕ, ENNReal.ofReal ((K / ε) * ρ ^ k) :=
    ENNReal.tsum_le_tsum hBbound
  have hsum_real : Summable (fun k : ℕ => (K / ε) * ρ ^ k) :=
    (summable_geometric_of_lt_one hρ0 hρ1).mul_left (K / ε)
  have hfinite : (∑' k : ℕ, μ (B k)) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ htsum_bound
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum_real]
    exact ENNReal.ofReal_ne_top
  have hae := MeasureTheory.ae_eventually_notMem hfinite
  filter_upwards [hae] with y hy
  filter_upwards [hy] with k hk
  have hlt : slowCountHull μ m a k y * ENNReal.ofReal ((2 : ℝ) ^ (-(1 - β) * (k : ℝ))) <
      ENNReal.ofReal ε := by
    by_contra hge
    push Not at hge
    exact hk hge
  have hhull := slowCountHull_ne_top μ m a k y
  have hmulne : slowCountHull μ m a k y *
      ENNReal.ofReal ((2 : ℝ) ^ (-(1 - β) * (k : ℝ))) ≠ ∞ :=
    ENNReal.mul_ne_top hhull ENNReal.ofReal_ne_top
  have heq : ENNReal.ofReal ((slowCountHull μ m a k y).toReal *
      (2 : ℝ) ^ (-(1 - β) * (k : ℝ))) =
      slowCountHull μ m a k y * ENNReal.ofReal ((2 : ℝ) ^ (-(1 - β) * (k : ℝ))) := by
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hhull]
  rw [← heq] at hlt
  exact (ENNReal.ofReal_lt_ofReal_iff hε).mp hlt

private lemma label_one_of_isLimitCode {e z : C(I, ℝ)} {D : C(I × I, ℝ)}
    (h : IsLimitCode e z D) : z 1 = 0 := by
  have hnonneg : ∀ t : I, 0 ≤ e t := by
    intro t
    by_cases h0 : t = 0
    · rw [h0, h.contour_zero]
    · by_cases h1 : t = 1
      · rw [h1, h.contour_one]
      · exact (h.contour_pos t ⟨lt_of_le_of_ne t.2.1 (Ne.symm h0),
          lt_of_le_of_ne t.2.2 h1⟩).le
  have hmin : intervalMin e 0 1 = 0 := by
    apply le_antisymm
    · simpa [h.contour_zero] using intervalMin_le_left e 0 1
    · apply le_intervalMin
      intro t _
      exact hnonneg t
  have hcd : codingDist e 0 1 = 0 := by
    dsimp only [codingDist]
    rw [h.contour_zero, h.contour_one, hmin]
    ring
  have hD : D (0, 1) = 0 := h.eq_zero_of_codingDist 0 1 hcd
  have habs := h.abs_sub_le 0 1
  rw [hD, h.label_zero] at habs
  have := abs_le.mp habs
  linarith

private lemma real_sub_one_div_eq (k i : ℕ) :
    (((i : ℝ) - 1) / (2 : ℝ) ^ k) =
      (i : ℝ) / (2 : ℝ) ^ k - gridScale k := by
  rw [gridScale_eq_one_div]
  have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
  field_simp [h2]

private lemma real_add_one_div_eq (k i : ℕ) :
    (((i : ℝ) + 1) / (2 : ℝ) ^ k) =
      (i : ℝ) / (2 : ℝ) ^ k + gridScale k := by
  rw [gridScale_eq_one_div]
  have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
  field_simp [h2]

private lemma half_lt_of_lt {u r : ℝ} (hu : 0 < u) (h : u < r) : u / 2 < r := by
  linarith

private lemma mem_slowTriples_of_counted {e z : C(I, ℝ)} {D : C(I × I, ℝ)}
    {t : I} (hL : IsLimitCode e z D)
    {τ : ℝ → I} {Δ : ℝ} (hleast : IsLeast (range z) (-Δ))
    (hτ : ∀ r ∈ Icc 0 Δ, IsFirstTime z (τ r) ∧ z (τ r) = -r)
    {o : I} (hzo : z o = -Δ)
    {u : ℝ} (hu : 0 < u) {m : ℕ}
    (hκo : 1 / ((m : ℝ) + 2) < (o : ℝ))
    (hoκ : (o : ℝ) < 1 - 1 / ((m : ℝ) + 2))
    {μ₀ : ℝ} (hfar : ∀ s : I, z s ≤ -u / 2 →
      (IsFirstTime z s ∨ IsLastTime z s) → IsFarTime e z (z s + μ₀) t s)
    {k i : ℕ} (hkx : gridScale k ≤ u / 2)
    (hkμ : 2 * (gridScale k) ^ (1 / 4 : ℝ) ≤ μ₀)
    (hi_lo : ⌊(2 : ℝ) ^ k * u⌋₊ < i)
    (hi_hi : i < ⌊(2 : ℝ) ^ k * Δ⌋₊)
    (hnotnear : (i : ℝ) / (2 : ℝ) ^ k < Δ - 2 * (gridScale k) ^ (1 / 4 : ℝ))
    (hD1 : D (t, τ ((i : ℝ) / (2 : ℝ) ^ k)) <
      D (t, τ (((i : ℝ) - 1) / (2 : ℝ) ^ k)) + 1 / (2 : ℝ) ^ k)
    (hD2 : D (t, τ ((i : ℝ) / (2 : ℝ) ^ k)) <
      D (t, τ (((i : ℝ) + 1) / (2 : ℝ) ^ k)) + 1 / (2 : ℝ) ^ k)
    : (e, z, D) ∈ slowTriples (1 / ((m : ℝ) + 2))
        (2 * (gridScale k) ^ (1 / 4 : ℝ)) ((i : ℝ) / (2 : ℝ) ^ k) (gridScale k) := by
  classical
  let x : ℝ := gridScale k
  let r : ℝ := (i : ℝ) / (2 : ℝ) ^ k
  have h2pos : 0 < (2 : ℝ) ^ k := by positivity
  have hΔnonneg : 0 ≤ Δ := by
    have hmem : -Δ ≤ z 0 := hleast.2 ⟨0, rfl⟩
    rw [hL.label_zero] at hmem
    linarith
  have hxpos : 0 < x := gridScale_pos k
  have hxle : x ≤ 1 := gridScale_le_one k
  have hi_pos : 0 < i := lt_of_le_of_lt (Nat.zero_le _) hi_lo
  have hi_one : 1 ≤ i := hi_pos
  have hul : (2 : ℝ) ^ k * u < (i : ℝ) := by
    have hfloor_lt : (2 : ℝ) ^ k * u < ((⌊(2 : ℝ) ^ k * u⌋₊ : ℕ) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hsucc : ((⌊(2 : ℝ) ^ k * u⌋₊ : ℕ) : ℝ) + 1 ≤ (i : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hi_lo
    linarith
  have hu_lt_r : u < r := by
    rw [show r = (i : ℝ) / (2 : ℝ) ^ k from rfl]
    exact (lt_div_iff₀ h2pos).mpr (by rwa [mul_comm] at hul)
  have hrpos : 0 < r := lt_trans hu hu_lt_r
  have hxlt_r : x < r := lt_of_le_of_lt hkx (half_lt_of_lt hu hu_lt_r)
  have hΔpos : 0 < Δ := by
    have hfloorΔ : ((⌊(2 : ℝ) ^ k * Δ⌋₊ : ℕ) : ℝ) ≤ (2 : ℝ) ^ k * Δ :=
      Nat.floor_le (mul_nonneg (by positivity) hΔnonneg)
    have hi_lt_floor : (i : ℝ) < ((⌊(2 : ℝ) ^ k * Δ⌋₊ : ℕ) : ℝ) := by exact_mod_cast hi_hi
    have hi_lt : (i : ℝ) < (2 : ℝ) ^ k * Δ := by linarith
    have hrlt : r < Δ := by
      rw [show r = (i : ℝ) / (2 : ℝ) ^ k from rfl]
      exact (div_lt_iff₀ h2pos).mpr (by rwa [mul_comm] at hi_lt)
    exact lt_trans hrpos hrlt
  have hrlt_Δ : r < Δ := by
    have hfloorΔ : ((⌊(2 : ℝ) ^ k * Δ⌋₊ : ℕ) : ℝ) ≤ (2 : ℝ) ^ k * Δ :=
      Nat.floor_le (by positivity)
    have hi_lt_floor : (i : ℝ) < ((⌊(2 : ℝ) ^ k * Δ⌋₊ : ℕ) : ℝ) := by exact_mod_cast hi_hi
    have hi_lt : (i : ℝ) < (2 : ℝ) ^ k * Δ := by linarith
    rw [show r = (i : ℝ) / (2 : ℝ) ^ k from rfl]
    exact (div_lt_iff₀ h2pos).mpr (by rwa [mul_comm] at hi_lt)
  have hradd_le : r + x ≤ Δ := by
    have hsucc_le : i + 1 ≤ ⌊(2 : ℝ) ^ k * Δ⌋₊ := Nat.succ_le_of_lt hi_hi
    have hfloorΔ : ((⌊(2 : ℝ) ^ k * Δ⌋₊ : ℕ) : ℝ) ≤ (2 : ℝ) ^ k * Δ :=
      Nat.floor_le (mul_nonneg (by positivity) hΔnonneg)
    have hsucc_real : (i : ℝ) + 1 ≤ (2 : ℝ) ^ k * Δ := by
      have hcast_nat : ((i + 1 : ℕ) : ℝ) ≤ ((⌊(2 : ℝ) ^ k * Δ⌋₊ : ℕ) : ℝ) := by
        exact_mod_cast hsucc_le
      have hcast : (i : ℝ) + 1 ≤ ((⌊(2 : ℝ) ^ k * Δ⌋₊ : ℕ) : ℝ) := by
        simpa [Nat.cast_add, Nat.cast_one] using hcast_nat
      linarith
    have h2 : ((i : ℝ) + 1) / (2 : ℝ) ^ k ≤ Δ :=
      (div_le_iff₀ h2pos).mpr (by rwa [mul_comm] at hsucc_real)
    calc
      r + x = ((i : ℝ) + 1) / (2 : ℝ) ^ k := by
        dsimp [r, x]
        exact (real_add_one_div_eq k i).symm
      _ ≤ Δ := h2
  have hrsub_pos : 0 < r - x := sub_pos.mpr hxlt_r
  have hrsub_lt : r - x < Δ := by linarith
  have hr_mem : r ∈ Icc 0 Δ := ⟨hrpos.le, hrlt_Δ.le⟩
  have hrx_mem : r - x ∈ Icc 0 Δ := ⟨hrsub_pos.le, hrsub_lt.le⟩
  have hrplus_mem : r + x ∈ Icc 0 Δ := ⟨by positivity, hradd_le⟩
  obtain ⟨hfirst_r, hlabel_r⟩ := hτ r hr_mem
  obtain ⟨hfirst_sub, hlabel_sub⟩ := hτ (r - x) hrx_mem
  obtain ⟨hfirst_add, hlabel_add⟩ := hτ (r + x) hrplus_mem
  have hlabel_sub' : z (τ (r - x)) = -r + x := by
    rw [hlabel_sub]
    ring
  have hlabel_add' : z (τ (r + x)) = -r - x := by
    rw [hlabel_add]
    ring
  have hz1 := label_one_of_isLimitCode hL
  have hcneg : -r < 0 := neg_lt_zero.mpr hrpos
  obtain ⟨s', hs'last, hs'label⟩ :=
    exists_isLastTime_eq_of_lt_zero hcneg hz1 ⟨τ r, hlabel_r⟩
  have hs_le_o : τ r ≤ o := by
    by_contra hnot
    have hos : o < τ r := lt_of_not_ge hnot
    have hlt : z (τ r) < z o := hfirst_r o hos
    rw [hlabel_r, hzo] at hlt
    linarith
  have hs_ne_o : τ r ≠ o := by
    intro heq
    rw [heq] at hlabel_r
    rw [hzo] at hlabel_r
    linarith
  have hs_lt_o : τ r < o := lt_of_le_of_ne hs_le_o hs_ne_o
  have hs_lt : (τ r : ℝ) < 1 - 1 / ((m : ℝ) + 2) := by
    have hcoerce : (τ r : ℝ) < (o : ℝ) := hs_lt_o
    linarith
  have ho_le_s' : o ≤ s' := by
    by_contra hnot
    have hs'o : s' < o := lt_of_not_ge hnot
    have hlt : z s' < z o := hs'last o hs'o
    rw [hs'label, hzo] at hlt
    linarith
  have ho_ne_s' : o ≠ s' := by
    intro heq
    rw [← heq] at hs'label
    rw [hzo] at hs'label
    linarith
  have ho_lt_s' : o < s' := lt_of_le_of_ne ho_le_s' ho_ne_s'
  have hκ_lt_s' : 1 / ((m : ℝ) + 2) < (s' : ℝ) := by
    have hcoerce : (o : ℝ) < (s' : ℝ) := ho_lt_s'
    linarith
  let μs : ℝ := 2 * x ^ (1 / 4 : ℝ)
  have hs_low : z (τ r) ≤ -u / 2 := by
    rw [hlabel_r]
    linarith [hu_lt_r, hu]
  have hfar_sμ0 := hfar (τ r) hs_low (Or.inl hfirst_r)
  have hfar_sμ0' : IsFarTime e z (-r + μ₀) t (τ r) := by
    rw [← hlabel_r]
    exact hfar_sμ0
  have hfar_s : IsFarTime e z (-r + μs) t (τ r) := by
    apply isFarTime_mono (x := -r + μ₀) (y := -r + μs)
    · linarith [hkμ]
    · exact hfar_sμ0'
  have hs'_low : z s' ≤ -u / 2 := by
    rw [hs'label]
    linarith [hu_lt_r, hu]
  have hfar_s'μ0 := hfar s' hs'_low (Or.inr hs'last)
  have hfar_s'μ0' : IsFarTime e z (-r + μ₀) t s' := by
    rw [← hs'label]
    exact hfar_s'μ0
  have hfar_s' : IsFarTime e z (-r + μs) t s' := by
    apply isFarTime_mono (x := -r + μ₀) (y := -r + μs)
    · linarith [hkμ]
    · exact hfar_s'μ0'
  have hleast_p : z o < -r - μs := by
    rw [hzo]
    dsimp [μs, x]
    linarith
  have hD1' : D (t, τ r) < D (t, τ (r - x)) + x := by
    have h := hD1
    change D (t, τ r) < D (t, τ (((i : ℝ) - 1) / (2 : ℝ) ^ k)) + 1 / (2 : ℝ) ^ k at h
    rw [real_sub_one_div_eq, ← gridScale_eq_one_div] at h
    exact h
  have hD2' : D (t, τ r) < D (t, τ (r + x)) + x := by
    have h := hD2
    change D (t, τ r) < D (t, τ (((i : ℝ) + 1) / (2 : ℝ) ^ k)) + 1 / (2 : ℝ) ^ k at h
    rw [real_add_one_div_eq, ← gridScale_eq_one_div] at h
    exact h
  refine ⟨τ r, τ (r - x), τ (r + x), s', t, ?_⟩
  refine ⟨hfirst_r, hlabel_r, hfirst_sub, hlabel_sub', hfirst_add, hlabel_add',
    hs'last, hs'label, hs_lt, hκ_lt_s', ?_, hfar_s, hfar_s', ?_, ?_⟩
  · exact ⟨o, hleast_p⟩
  · exact hD1'
  · exact hD2'

open scoped Classical in
private lemma slowCountHull_eq_card (μ : Measure TripleCode) (m a k : ℕ) (y : TripleCode) :
    slowCountHull μ m a k y =
      (((Finset.range (⌊(a : ℝ) * (2 : ℝ) ^ k⌋₊ + 1)).filter
        fun i : ℕ => goodIndex m k i ∧ y ∈ hullSet μ m k i).card : ℝ≥0∞) := by
  classical
  unfold slowCountHull
  have hterm : ∀ i : ℕ, slowTerm μ m k i y =
      if goodIndex m k i ∧ y ∈ hullSet μ m k i then (1 : ℝ≥0∞) else 0 := by
    intro i
    unfold slowTerm
    by_cases hg : goodIndex m k i
    · by_cases hy : y ∈ hullSet μ m k i
      · simp [hg, hy, Set.indicator_of_mem]
      · simp [hg, hy, Set.indicator]
    · simp [hg]
  simp_rw [hterm]
  exact Finset.sum_boole _ _

private lemma one_le_pow_mul_gridScale_rpow (k : ℕ) :
    1 ≤ (2 : ℝ) ^ k * (gridScale k) ^ (1 / 4 : ℝ) := by
  have hx0 : 0 < gridScale k := gridScale_pos k
  have hx1 : gridScale k ≤ 1 := gridScale_le_one k
  have hxmul : (2 : ℝ) ^ k * gridScale k = 1 := by
    rw [gridScale_eq_one_div]
    have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
    field_simp [h2]
  have hx4_le : (gridScale k) ^ (4 : ℝ) ≤ gridScale k := by
    have h4 : (4 : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
    rw [h4, Real.rpow_natCast]
    calc
      (gridScale k) ^ 4 = (gridScale k) ^ 3 * gridScale k := by ring
      _ ≤ 1 * gridScale k := by
        refine mul_le_mul_of_nonneg_right ?_ hx0.le
        exact pow_le_one₀ hx0.le hx1
      _ = gridScale k := one_mul _
  have hxpow : gridScale k ≤ (gridScale k) ^ (1 / 4 : ℝ) := by
    have hx40 : 0 ≤ (gridScale k) ^ (4 : ℝ) := Real.rpow_nonneg hx0.le 4
    have h := Real.rpow_le_rpow hx40 hx4_le (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have hx4eq : ((gridScale k) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) = gridScale k := by
      rw [← Real.rpow_mul hx0.le]
      norm_num
    rwa [hx4eq] at h
  calc
    (1 : ℝ) = (2 : ℝ) ^ k * gridScale k := hxmul.symm
    _ ≤ (2 : ℝ) ^ k * (gridScale k) ^ (1 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_left hxpow (by positivity)

private lemma error_scale_eq (k : ℕ) (β : ℝ) :
    (2 * (2 : ℝ) ^ k * (gridScale k) ^ (1 / 4 : ℝ)) *
      (2 : ℝ) ^ (-(1 - β) * (k : ℝ)) =
        2 * (2 : ℝ) ^ (-(1 / 4 - β) * (k : ℝ)) := by
  have h2k : (2 : ℝ) ^ k = (2 : ℝ) ^ (k : ℝ) := (Real.rpow_natCast 2 k).symm
  have hpos : (0 : ℝ) < 2 := by norm_num
  rw [h2k, real_rpow_gridScale]
  have hcomb : ((2 : ℝ) ^ (k : ℝ) * (2 : ℝ) ^ (-(k : ℝ) * (1 / 4 : ℝ))) *
      (2 : ℝ) ^ (-(1 - β) * (k : ℝ)) =
        (2 : ℝ) ^ ((k : ℝ) + (-(k : ℝ) * (1 / 4 : ℝ)) + (-(1 - β) * (k : ℝ))) := by
    rw [← Real.rpow_add hpos, ← Real.rpow_add hpos]
  calc
    2 * (2 : ℝ) ^ (k : ℝ) * (2 : ℝ) ^ (-(k : ℝ) * (1 / 4 : ℝ)) *
        (2 : ℝ) ^ (-(1 - β) * (k : ℝ))
        = 2 * (((2 : ℝ) ^ (k : ℝ) * (2 : ℝ) ^ (-(k : ℝ) * (1 / 4 : ℝ))) *
            (2 : ℝ) ^ (-(1 - β) * (k : ℝ))) := by ring
    _ = 2 * (2 : ℝ) ^ ((k : ℝ) + (-(k : ℝ) * (1 / 4 : ℝ)) +
          (-(1 - β) * (k : ℝ))) := by rw [hcomb]
    _ = 2 * (2 : ℝ) ^ (-(1 / 4 - β) * (k : ℝ)) := by
          congr 2
          ring

private lemma error_scaled_tendsto_zero (β : ℝ) (hβ : β < 1 / 4) :
    Tendsto (fun k : ℕ => (2 * (2 : ℝ) ^ k * (gridScale k) ^ (1 / 4 : ℝ)) *
      (2 : ℝ) ^ (-(1 - β) * (k : ℝ))) atTop (𝓝 0) := by
  let ρ : ℝ := (2 : ℝ) ^ (-(1 / 4 - β))
  have hδ : 0 < 1 / 4 - β := by linarith
  have hρ0 : 0 ≤ ρ := (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).le
  have hρ1 : ρ < 1 := by
    dsimp [ρ]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by linarith)
  have hbase : Tendsto (fun k : ℕ => ρ ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1
  have hmul : Tendsto (fun k : ℕ => 2 * ρ ^ k) atTop (𝓝 0) := by
    simpa using (hbase.const_mul (2 : ℝ))
  refine hmul.congr' ?_
  filter_upwards with k
  rw [error_scale_eq]
  congr 1
  dsimp [ρ]
  rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]

private lemma tendsto_zero_of_forall_eventually_lt_inv {f : ℕ → ℝ}
    (h0 : ∀ k : ℕ, 0 ≤ f k)
    (h : ∀ j : ℕ, ∀ᶠ k in atTop, f k < 1 / ((j : ℝ) + 1)) :
    Tendsto f atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  have hNpos : 0 < N := by
    have h1 : (0 : ℝ) < (N : ℝ) := lt_trans (by positivity : (0 : ℝ) < 1 / ε) hN
    exact_mod_cast h1
  have hεN : 1 < (N : ℝ) * ε := by
    have h1 : (1 : ℝ) / ε < (N : ℝ) := hN
    rw [div_lt_iff₀ hε] at h1
    linarith
  have hinv_lt : 1 / ((N : ℝ) + 1) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hev := h N
  rw [eventually_atTop] at hev
  obtain ⟨K, hK⟩ := hev
  refine ⟨K, ?_⟩
  intro k hk
  have hlt := hK k hk
  have hle := h0 k
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hle]
  linarith

open scoped Classical in
private theorem exists_forall_ae_tendsto_card_slow_aux
    (hslow : ∃ β : ℝ, 0 < β ∧ β < 1 ∧ ∀ u κ : ℝ, 0 < u → 0 < κ → κ < 1 → ∃ C : ℝ, 0 < C ∧
      ∀ π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)), IsScaledTripleLimit π →
      ∀ r x : ℝ, u ≤ r → 0 < x → x ≤ 1 → x < r →
        (π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)))
          (slowTriples κ (2 * x ^ (1 / 4 : ℝ)) r x) ≤ ENNReal.ofReal (C * x ^ β))
    : ∃ β : ℝ, 0 < β ∧ β < 1 ∧
      ∀ π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)), IsScaledTripleLimit π →
      ∀ᵐ x ∂(π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))),
        ∀ᵐ t ∂(volume : Measure I), ∀ (τ : ℝ → I) (Δ : ℝ), IsLeast (range x.2.1) (-Δ) →
        (∀ r ∈ Icc 0 Δ, IsFirstTime x.2.1 (τ r) ∧ x.2.1 (τ r) = -r) → ∀ u : ℝ, 0 < u →
          Tendsto (fun k : ℕ => (((Finset.Ioo ⌊2 ^ k * u⌋₊ ⌊2 ^ k * Δ⌋₊).filter
            fun i : ℕ => x.2.2 (t, τ (i / 2 ^ k)) <
                x.2.2 (t, τ ((i - 1) / 2 ^ k)) + 1 / 2 ^ k ∧
              x.2.2 (t, τ (i / 2 ^ k)) <
                x.2.2 (t, τ ((i + 1) / 2 ^ k)) + 1 / 2 ^ k).card : ℝ) *
            (2 : ℝ) ^ (-(1 - β) * k)) atTop (𝓝 0) := by
  classical
  rcases hslow with ⟨β₁, hβ₁pos, hβ₁lt, hslowBound⟩
  let β' : ℝ := min β₁ (1 / 4 : ℝ)
  let β : ℝ := β' / 2
  have hβ'pos : 0 < β' := lt_min hβ₁pos (by norm_num)
  have hβ'leβ₁ : β' ≤ β₁ := min_le_left _ _
  have hβ'le4 : β' ≤ 1 / 4 := min_le_right _ _
  have hβpos : 0 < β := by dsimp [β]; linarith
  have hβltβ' : β < β' := by dsimp [β]; linarith
  have hβltβ₁ : β < β₁ := lt_of_lt_of_le hβltβ' hβ'leβ₁
  have hβlt4 : β < 1 / 4 := by linarith
  have hβlt1 : β < 1 := by linarith
  refine ⟨β, hβpos, hβlt1, ?_⟩
  intro π hπ
  let μ : Measure TripleCode := (π : Measure TripleCode)
  have hCex : ∀ m : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ r x : ℝ, 1 / ((m : ℝ) + 1) ≤ r → 0 < x → x ≤ 1 → x < r →
        μ (slowTriples (1 / ((m : ℝ) + 2)) (2 * x ^ (1 / 4 : ℝ)) r x) ≤
          ENNReal.ofReal (C * x ^ β₁) := by
    intro m
    have hu : 0 < 1 / ((m : ℝ) + 1) := by positivity
    have hκ0 : 0 < 1 / ((m : ℝ) + 2) := by positivity
    have hκ1 : 1 / ((m : ℝ) + 2) < 1 := by
      have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      rw [div_lt_one (by positivity : (0 : ℝ) < (m : ℝ) + 2)]
      linarith
    obtain ⟨C, hCpos, hCbound⟩ := hslowBound (1 / ((m : ℝ) + 1))
      (1 / ((m : ℝ) + 2)) hu hκ0 hκ1
    refine ⟨C, hCpos, ?_⟩
    intro r x hr
    exact hCbound π hπ r x hr
  let C : ℕ → ℝ := fun m => Classical.choose (hCex m)
  have hCpos : ∀ m : ℕ, 0 < C m := fun m => (Classical.choose_spec (hCex m)).1
  have hCbound : ∀ m : ℕ, ∀ r x : ℝ, 1 / ((m : ℝ) + 1) ≤ r →
      0 < x → x ≤ 1 → x < r →
        μ (slowTriples (1 / ((m : ℝ) + 2)) (2 * x ^ (1 / 4 : ℝ)) r x) ≤
          ENNReal.ofReal (C m * x ^ β₁) := by
    intro m r x hr
    exact (Classical.choose_spec (hCex m)).2 r x hr
  have hStep1 : ∀ᵐ y ∂(π : Measure TripleCode), ∀ m a : ℕ, ∀ j : ℕ, ∀ᶠ k in atTop,
      (slowCountHull μ m a k y).toReal * (2 : ℝ) ^ (-(1 - β) * (k : ℝ)) <
        1 / ((j : ℝ) + 1) := by
    rw [ae_all_iff]
    intro m
    rw [ae_all_iff]
    intro a
    rw [ae_all_iff]
    intro j
    exact ae_eventually_scaled_slowCountHull_lt (π := π) (β := β) (β₁ := β₁)
      hβltβ₁ (m := m) (a := a) (C := C m) (hCpos m) (hCbound m) j
  filter_upwards [hπ.ae_isLimitCode, hπ.ae_ae_not_isIncreaseTime, hStep1]
    with y hL hIncAe hS
  rcases y with ⟨e, z, D⟩
  filter_upwards [hIncAe] with t ht
  intro τ Δ hleast hτ u hu
  by_cases hΔu : Δ ≤ u
  · have hzero : ∀ k : ℕ,
        (((Finset.Ioo ⌊(2 : ℝ) ^ k * u⌋₊ ⌊(2 : ℝ) ^ k * Δ⌋₊).filter
          fun i : ℕ => D (t, τ (i / 2 ^ k)) <
              D (t, τ ((i - 1) / 2 ^ k)) + 1 / 2 ^ k ∧
            D (t, τ (i / 2 ^ k)) <
              D (t, τ ((i + 1) / 2 ^ k)) + 1 / 2 ^ k).card : ℝ) *
          (2 : ℝ) ^ (-(1 - β) * k) = 0 := by
      intro k
      have hle : (2 : ℝ) ^ k * Δ ≤ (2 : ℝ) ^ k * u :=
        mul_le_mul_of_nonneg_left hΔu (by positivity)
      have hfloor : ⌊(2 : ℝ) ^ k * Δ⌋₊ ≤ ⌊(2 : ℝ) ^ k * u⌋₊ := Nat.floor_mono hle
      have hempty : Finset.Ioo ⌊(2 : ℝ) ^ k * u⌋₊ ⌊(2 : ℝ) ^ k * Δ⌋₊ = ∅ :=
        Finset.Ioo_eq_empty_of_le hfloor
      simp [hempty]
    exact (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)).congr'
      (Filter.Eventually.of_forall fun k => (hzero k).symm)
  · have huΔ : u < Δ := lt_of_not_ge hΔu
    have hΔpos : 0 < Δ := lt_trans hu huΔ
    obtain ⟨o, hoI, hmin, _hleaf⟩ := hL.exists_forall_lt
    have hzo : z o = -Δ := by
      obtain ⟨p, hp⟩ := hleast.1
      by_cases hpo : p = o
      · rw [hpo] at hp
        exact hp
      · have hlt : z o < z p := hmin p hpo
        rw [hp] at hlt
        have hle : -Δ ≤ z o := hleast.2 ⟨o, rfl⟩
        linarith
    have h0 : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h02 : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 2)) atTop (𝓝 0) := by
      have hcomp := h0.comp (tendsto_add_atTop_nat 1)
      have hrewrite : (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 2)) =
          (fun m : ℕ => (1 : ℝ) / (((m + 1 : ℕ) : ℝ) + 1)) := by
        ext m
        push_cast
        ring_nf
      rw [hrewrite]
      simpa [Function.comp_def] using hcomp
    have hev1 : ∀ᶠ m : ℕ in atTop, (1 : ℝ) / ((m : ℝ) + 1) ≤ u / 2 :=
      (h0.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < u / 2))).mono
        fun _ hm => hm.le
    have hev2 : ∀ᶠ m : ℕ in atTop, (1 : ℝ) / ((m : ℝ) + 2) < (o : ℝ) :=
      h02.eventually (Iio_mem_nhds (by exact_mod_cast hoI.1))
    have ho1 : (o : ℝ) < 1 := hoI.2
    have hev3 : ∀ᶠ m : ℕ in atTop, (1 : ℝ) / ((m : ℝ) + 2) < 1 - (o : ℝ) :=
      h02.eventually (Iio_mem_nhds (by linarith))
    obtain ⟨m, hm1, hm2, hm3⟩ := (hev1.and (hev2.and hev3)).exists
    obtain ⟨a, ha⟩ := exists_nat_ge Δ
    have hκo : 1 / ((m : ℝ) + 2) < (o : ℝ) := hm2
    have hoκ : (o : ℝ) < 1 - 1 / ((m : ℝ) + 2) := by linarith
    obtain ⟨μ₀, hμ₀pos, hfar⟩ := hL.exists_forall_isFarTime ht (u := u / 2) (by positivity)
    have hfar' : ∀ s : I, z s ≤ -u / 2 → (IsFirstTime z s ∨ IsLastTime z s) →
        IsFarTime e z (z s + μ₀) t s := by simpa [neg_div] using hfar
    have hkx_ev : ∀ᶠ k in atTop, gridScale k ≤ u / 2 :=
      (gridScale_tendsto_zero.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < u / 2))).mono
        fun _ hk => hk.le
    have hkμ_ev : ∀ᶠ k in atTop, 2 * (gridScale k) ^ (1 / 4 : ℝ) ≤ μ₀ :=
      (gridScale_rpow_tendsto_zero.eventually
        (Iio_mem_nhds (by linarith [hμ₀pos] : (0 : ℝ) < μ₀ / 2))).mono
        fun _ hk => by linarith
    have hk_ev : ∀ᶠ k in atTop,
        gridScale k ≤ u / 2 ∧ 2 * (gridScale k) ^ (1 / 4 : ℝ) ≤ μ₀ := hkx_ev.and hkμ_ev
    let scale : ℕ → ℝ := fun k => (2 : ℝ) ^ (-(1 - β) * (k : ℝ))
    let G : ℕ → Finset ℕ := fun k =>
      (Finset.Ioo ⌊2 ^ k * u⌋₊ ⌊2 ^ k * Δ⌋₊).filter fun i : ℕ =>
        D (t, τ (i / 2 ^ k)) < D (t, τ ((i - 1) / 2 ^ k)) + 1 / 2 ^ k ∧
          D (t, τ (i / 2 ^ k)) < D (t, τ ((i + 1) / 2 ^ k)) + 1 / 2 ^ k
    let Nseq : ℕ → ℝ := fun k => (slowCountHull μ m a k (e, z, D)).toReal * scale k
    let Eseq : ℕ → ℝ := fun k =>
      (2 * (2 : ℝ) ^ k * (gridScale k) ^ (1 / 4 : ℝ)) * scale k
    have hN_tendsto : Tendsto Nseq atTop (𝓝 0) := by
      apply tendsto_zero_of_forall_eventually_lt_inv
      · intro k
        dsimp [Nseq, scale]
        exact mul_nonneg ENNReal.toReal_nonneg
          (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
      · intro j
        simpa [Nseq, scale] using hS m a j
    have hE_tendsto : Tendsto Eseq atTop (𝓝 0) := by
      simpa [Eseq, scale] using error_scaled_tendsto_zero β hβlt4
    have hGE_tendsto : Tendsto (fun k => Nseq k + Eseq k) atTop (𝓝 0) := by
      simpa using hN_tendsto.add hE_tendsto
    have hle_ev : ∀ᶠ k in atTop, ((G k).card : ℝ) * scale k ≤ Nseq k + Eseq k := by
      filter_upwards [hk_ev] with k hk
      have hkx : gridScale k ≤ u / 2 := hk.1
      have hkμ : 2 * (gridScale k) ^ (1 / 4 : ℝ) ≤ μ₀ := hk.2
      let x : ℝ := gridScale k
      let L : ℕ := ⌊(2 : ℝ) ^ k * u⌋₊
      let U : ℕ := ⌊(2 : ℝ) ^ k * Δ⌋₊
      let T : ℝ := (2 : ℝ) ^ k * (Δ - 2 * x ^ (1 / 4 : ℝ))
      let Lp : ℝ := 2 * (2 : ℝ) ^ k * x ^ (1 / 4 : ℝ)
      have h2pos : 0 < (2 : ℝ) ^ k := by positivity
      have hLp2 : 2 ≤ Lp := by
        have h1 := one_le_pow_mul_gridScale_rpow k
        dsimp [Lp, x]
        nlinarith
      have hTexpr : T = (2 : ℝ) ^ k * Δ - Lp := by
        dsimp [T, Lp, x]
        ring
      have hfloor_lt : (2 : ℝ) ^ k * Δ < ((U : ℕ) : ℝ) + 1 := by
        dsimp [U]
        exact Nat.lt_floor_add_one _
      have hTU : T ≤ (U : ℝ) := by linarith
      let P : ℕ → Prop := fun i => Δ - 2 * x ^ (1 / 4 : ℝ) ≤ (i : ℝ) / (2 : ℝ) ^ k
      have hsplit : (G k).card = ((G k).filter P).card + ((G k).filter (fun i => ¬ P i)).card :=
        (Finset.card_filter_add_card_filter_not (s := G k) (p := P)).symm
      have hsub_near : (G k).filter P ⊆
          (Finset.Ioo L U).filter (fun i : ℕ => T ≤ (i : ℝ)) := by
        intro i hi
        rw [Finset.mem_filter] at hi
        obtain ⟨hiG, hiP⟩ := hi
        rw [Finset.mem_filter] at hiG
        refine Finset.mem_filter.mpr ⟨by
          simpa [G, L, U] using hiG.1, ?_⟩
        have hmul := mul_le_mul_of_nonneg_left hiP h2pos.le
        have hdiv : (2 : ℝ) ^ k * ((i : ℝ) / (2 : ℝ) ^ k) = (i : ℝ) := by
          field_simp [ne_of_gt h2pos]
        rw [hdiv] at hmul
        simpa [T, mul_comm] using hmul
      have hnear_nat : ((G k).filter P).card ≤
          ((Finset.Ioo L U).filter (fun i : ℕ => T ≤ (i : ℝ))).card :=
        Finset.card_le_card hsub_near
      have hnear_r : (((G k).filter P).card : ℝ) ≤ (U : ℝ) - T := by
        have hcast : ((((G k).filter P).card : ℕ) : ℝ) ≤
            ((((Finset.Ioo L U).filter (fun i : ℕ => T ≤ (i : ℝ))).card : ℕ) : ℝ) := by
          exact_mod_cast hnear_nat
        exact hcast.trans (card_filter_Ioo_le (L := L) (U := U) (T := T) hTU)
      have hUT_le : (U : ℝ) - T ≤ Lp := by
        have hUle : (U : ℝ) ≤ (2 : ℝ) ^ k * Δ := by
          dsimp [U]
          exact Nat.floor_le (mul_nonneg (by positivity) hΔpos.le)
        linarith
      have hnear_le : (((G k).filter P).card : ℝ) ≤ Lp := hnear_r.trans hUT_le
      have hsub_far : (G k).filter (fun i => ¬ P i) ⊆
          (Finset.range (⌊(a : ℝ) * (2 : ℝ) ^ k⌋₊ + 1)).filter
            fun i : ℕ => goodIndex m k i ∧ (e, z, D) ∈ hullSet μ m k i := by
        intro i hi
        rw [Finset.mem_filter] at hi
        obtain ⟨hiG, hniP⟩ := hi
        rw [Finset.mem_filter] at hiG
        obtain ⟨hiIoo, hDcond⟩ := hiG
        rw [Finset.mem_Ioo] at hiIoo
        obtain ⟨hiL, hiU⟩ := hiIoo
        obtain ⟨hD1, hD2⟩ := hDcond
        have hnotnear : (i : ℝ) / (2 : ℝ) ^ k < Δ - 2 * x ^ (1 / 4 : ℝ) := by
          dsimp [P] at hniP
          exact lt_of_not_ge hniP
        have hi_range : i ∈ Finset.range (⌊(a : ℝ) * (2 : ℝ) ^ k⌋₊ + 1) := by
          rw [Finset.mem_range]
          have hle1 : (2 : ℝ) ^ k * Δ ≤ (2 : ℝ) ^ k * (a : ℝ) :=
            mul_le_mul_of_nonneg_left ha (by positivity)
          have hfloor_mono : U ≤ ⌊(a : ℝ) * (2 : ℝ) ^ k⌋₊ := by
            have hca : (2 : ℝ) ^ k * (a : ℝ) = (a : ℝ) * (2 : ℝ) ^ k := by ring
            dsimp [U]
            rw [hca] at hle1
            exact Nat.floor_mono hle1
          omega
        have hul : (2 : ℝ) ^ k * u < (i : ℝ) := by
          have hfloor_lt : (2 : ℝ) ^ k * u < ((L : ℕ) : ℝ) + 1 := by
            dsimp [L]
            exact Nat.lt_floor_add_one _
          have hsucc_nat : L + 1 ≤ i := Nat.succ_le_of_lt hiL
          have hsucc : ((L : ℕ) : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hsucc_nat
          linarith
        have hur : u < (i : ℝ) / (2 : ℝ) ^ k :=
          (lt_div_iff₀ h2pos).mpr (by rwa [mul_comm] at hul)
        have hvlt : 1 / ((m : ℝ) + 1) < (i : ℝ) / (2 : ℝ) ^ k := by
          linarith [hm1, hu]
        have hgood : goodIndex m k i := by
          constructor
          · have hmul := (lt_div_iff₀ h2pos).mp hvlt
            simpa [mul_comm] using hmul.le
          · have hxlt : x < (i : ℝ) / (2 : ℝ) ^ k := by
              linarith [hkx, hu, hur]
            simpa [x] using hxlt
        have hslowmem : (e, z, D) ∈ slowTriples (1 / ((m : ℝ) + 2))
            (2 * (gridScale k) ^ (1 / 4 : ℝ)) ((i : ℝ) / (2 : ℝ) ^ k) (gridScale k) := by
          refine mem_slowTriples_of_counted hL hleast hτ hzo hu hκo hoκ hfar' hkx hkμ
            hiL hiU (by simpa [x] using hnotnear) ?_ ?_
          · exact hD1
          · exact hD2
        exact Finset.mem_filter.mpr ⟨hi_range, hgood,
          subset_toMeasurable μ (slowTripleSet m k i) hslowmem⟩
      have hfar_nat : ((G k).filter (fun i => ¬ P i)).card ≤
          ((Finset.range (⌊(a : ℝ) * (2 : ℝ) ^ k⌋₊ + 1)).filter
            fun i : ℕ => goodIndex m k i ∧
              (e, z, D) ∈ hullSet μ m k i).card :=
        Finset.card_le_card hsub_far
      have hfar_real : (((G k).filter (fun i => ¬ P i)).card : ℝ) ≤
          (slowCountHull μ m a k (e, z, D)).toReal := by
        rw [slowCountHull_eq_card, ENNReal.toReal_natCast]
        exact_mod_cast hfar_nat
      have hcard_le : ((G k).card : ℝ) ≤
          (slowCountHull μ m a k (e, z, D)).toReal + Lp := by
        have hsplit_r : ((G k).card : ℝ) =
            (((G k).filter P).card : ℝ) + (((G k).filter (fun i => ¬ P i)).card : ℝ) := by
          rw [hsplit]
          push_cast
          ring
        linarith
      have hscl_nonneg : 0 ≤ scale k := by
        dsimp [scale]
        exact Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _
      have hmul := mul_le_mul_of_nonneg_right hcard_le hscl_nonneg
      calc
        ((G k).card : ℝ) * scale k
            ≤ ((slowCountHull μ m a k (e, z, D)).toReal + Lp) * scale k := hmul
        _ = Nseq k + Eseq k := by
              dsimp [Nseq, Eseq, Lp, x]
              ring
    have hf_nonneg : ∀ᶠ k in atTop, 0 ≤ ((G k).card : ℝ) * scale k := by
      filter_upwards with k
      exact mul_nonneg (Nat.cast_nonneg _)
        (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
    have hmain : Tendsto (fun k : ℕ => ((G k).card : ℝ) * scale k) atTop (𝓝 0) :=
      squeeze_zero' hf_nonneg hle_ev hGE_tendsto
    simpa [G, scale] using hmain

open scoped Classical in
/-- **The distance to the geodesic to the least label varies at full speed at most points.** There
is an exponent `β ∈ (0, 1)`, the same for all limit laws, such that almost surely, for almost all
times `t`, the following holds for every `u > 0`. Let `-Δ` be the least label and, for `0 ≤ r ≤ Δ`,
let `d r` be the distance from `t` to the first time of label `-r`. Write `h = 2 ^ (-k)`, and count
the indices `i` with `⌊u / h⌋ < i < ⌊Δ / h⌋` such that `d (i h) < d ((i - 1) h) + h` and `d (i h) <
d ((i + 1) h) + h`, that is, the distance neither increases at full speed just before `i h` nor
decreases at full speed just after. This number is `o (2 ^ ((1 - β) k))` as `k → ∞`. -/
theorem exists_forall_ae_tendsto_card_slow :
    ∃ β : ℝ, 0 < β ∧ β < 1 ∧
      ∀ π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)), IsScaledTripleLimit π →
      ∀ᵐ x ∂(π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))),
        ∀ᵐ t ∂(volume : Measure I), ∀ (τ : ℝ → I) (Δ : ℝ), IsLeast (range x.2.1) (-Δ) →
        (∀ r ∈ Icc 0 Δ, IsFirstTime x.2.1 (τ r) ∧ x.2.1 (τ r) = -r) → ∀ u : ℝ, 0 < u →
          Tendsto (fun k : ℕ => (((Finset.Ioo ⌊2 ^ k * u⌋₊ ⌊2 ^ k * Δ⌋₊).filter
            fun i : ℕ => x.2.2 (t, τ (i / 2 ^ k)) <
                x.2.2 (t, τ ((i - 1) / 2 ^ k)) + 1 / 2 ^ k ∧
              x.2.2 (t, τ (i / 2 ^ k)) <
                x.2.2 (t, τ ((i + 1) / 2 ^ k)) + 1 / 2 ^ k).card : ℝ) *
            (2 : ℝ) ^ (-(1 - β) * k)) atTop (𝓝 0) :=
  exists_forall_ae_tendsto_card_slow_aux exists_forall_measure_slowTriples_le

end BrownianMap

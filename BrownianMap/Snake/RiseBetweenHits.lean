/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Quadrangulations.HitRise
public import BrownianMap.Quadrangulations.UniformIncrementTree
public import BrownianMap.Quadrangulations.ForestSize
public import BrownianMap.Snake.MinimumLaw
public import BrownianMap.Snake.CodeLimit
public import BrownianMap.Snake.LimitTransfer
public import BrownianMap.Snake.ScaledCode
public import BrownianMap.Snake.ExcursionRegularity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.List.GetD

/-!
# Oscillation of the labels between two hitting times

A limit of rescaled uniform tree codes has a power-law upper bound, uniform in the level, on the
probability that the labels reach `-r + c √ε` after the first visit of `-(r - ε)` and before the
first visit of `-r`, this one by a fixed time `t₀ < 1`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped unitInterval ENNReal

namespace BrownianMap

private noncomputable def midTime (t₀ : I) : I :=
  ⟨(1 + (t₀ : ℝ)) / 2, by
    constructor
    · nlinarith [unitInterval.nonneg t₀]
    · nlinarith [unitInterval.le_one t₀]⟩

private lemma lt_midTime (t₀ : I) (ht₀ : t₀ < 1) : t₀ < midTime t₀ := by
  change (t₀ : ℝ) < (1 + (t₀ : ℝ)) / 2
  have h : (t₀ : ℝ) < 1 := ht₀
  linarith

private lemma midTime_lt_one (t₀ : I) (ht₀ : t₀ < 1) : midTime t₀ < 1 := by
  change (1 + (t₀ : ℝ)) / 2 < 1
  have h : (t₀ : ℝ) < 1 := ht₀
  linarith

private lemma measurableSet_goodHit (r : ℝ) (t₀ t₁ : I) :
    MeasurableSet {p : C(I, ℝ) × C(I, ℝ) |
      (∃ t ≤ t₀, p.2 t ≤ -r) → ∃ s < t₁, p.2 s < -r} := by
  let Hit : Set (C(I, ℝ) × C(I, ℝ)) := {p | ∃ t ≤ t₀, p.2 t ≤ -r}
  have hHit_closed : IsClosed Hit := by
    let S : Set ((C(I, ℝ) × C(I, ℝ)) × I) :=
      {q | q.2 ≤ t₀ ∧ q.1.2 q.2 ≤ -r}
    have hS_closed : IsClosed S := by
      have h1 : IsClosed {q : (C(I, ℝ) × C(I, ℝ)) × I | q.2 ≤ t₀} :=
        isClosed_le continuous_snd continuous_const
      have hcont : Continuous (fun q : (C(I, ℝ) × C(I, ℝ)) × I => q.1.2 q.2) :=
        continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
      have h2 : IsClosed {q : (C(I, ℝ) × C(I, ℝ)) × I | q.1.2 q.2 ≤ -r} :=
        isClosed_le hcont continuous_const
      exact h1.inter h2
    have himg : Hit = Prod.fst '' S := by
      ext p
      constructor
      · rintro ⟨t, ht, hpt⟩
        exact ⟨(p, t), ⟨ht, hpt⟩, rfl⟩
      · rintro ⟨q, hq, rfl⟩
        exact ⟨q.2, hq.1, hq.2⟩
    rw [himg]
    exact (isClosedMap_fst_of_compactSpace (X := C(I, ℝ) × C(I, ℝ)) (Y := I)) S hS_closed
  have hNo_closed : IsClosed {p : C(I, ℝ) × C(I, ℝ) |
      ∀ s : I, s < t₁ → -r ≤ p.2 s} := by
    have heq : {p : C(I, ℝ) × C(I, ℝ) | ∀ s : I, s < t₁ → -r ≤ p.2 s} =
        ⋂ s : {s : I // s < t₁}, {p : C(I, ℝ) × C(I, ℝ) | -r ≤ p.2 (s : I)} := by
      ext p
      simp [Set.mem_iInter]
    rw [heq]
    exact isClosed_iInter fun s =>
      isClosed_le continuous_const ((continuous_eval_const (s : I)).comp continuous_snd)
  have hQ : {p : C(I, ℝ) × C(I, ℝ) |
      ((∃ t ≤ t₀, p.2 t ≤ -r) → ∃ s < t₁, p.2 s < -r)} =
      (Hit ∩ {p : C(I, ℝ) × C(I, ℝ) | ∀ s : I, s < t₁ → -r ≤ p.2 s})ᶜ := by
    ext p
    constructor
    · intro hq hmem
      obtain ⟨s, hs, hlt⟩ := hq hmem.1
      linarith [hmem.2 s hs]
    · intro hnot hhit
      by_contra hno
      apply hnot
      refine ⟨hhit, ?_⟩
      intro s hs
      exact le_of_not_gt fun hlt => hno ⟨s, hs, hlt⟩
  rw [hQ]
  exact (hHit_closed.inter hNo_closed).measurableSet.compl

private lemma ae_goodHit {μ : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))}
    (hμ : IsScaledCodeLimit μ) {r : ℝ} (hr : 0 < r) (t₀ : I) (ht₀ : t₀ < 1) :
    ∀ᵐ p ∂(μ : Measure (C(I, ℝ) × C(I, ℝ))),
      (∃ t ≤ t₀, p.2 t ≤ -r) → ∃ s < midTime t₀, p.2 s < -r := by
  let t₁ := midTime t₀
  have ht0t1 : t₀ < t₁ := lt_midTime t₀ ht₀
  refine IsScaledCodeLimit.ae_of_ae_gaussian
    (P := fun _ z => (∃ t ≤ t₀, z t ≤ -r) → ∃ s < t₁, z s < -r) hμ
    (measurableSet_goodHit r t₀ t₁) ?_
  filter_upwards [ae_excursion_pos] with e he ν hg hm hc
  have hpos : ∀ t ∈ Ioo (0 : I) 1, 0 < e t := he.2.2
  have hzero : e 0 = 0 := he.1
  have hae := ae_forall_exists_lt_of_eq hg hm hc hzero hpos (y := -r) (by linarith)
  filter_upwards [hae] with z hz
  intro hit
  obtain ⟨t, ht, hzt⟩ := hit
  exact hz t t₁ hzt (lt_of_le_of_lt ht ht0t1)

private noncomputable def labelScale (n : ℕ) : ℝ :=
  (9 / (8 * (n : ℝ)) : ℝ) ^ (1 / 4 : ℝ)

private lemma labelScale_pos {n : ℕ} (hn : 0 < n) : 0 < labelScale n := by
  unfold labelScale
  positivity

private lemma labelScale_pow_two {n : ℕ} (hn : 0 < n) :
    labelScale n ^ 2 = 3 / Real.sqrt (8 * (n : ℝ)) := by
  unfold labelScale
  have hbase : (0 : ℝ) ≤ 9 / (8 * (n : ℝ)) := by positivity
  have hsq : ((9 / (8 * (n : ℝ)) : ℝ) ^ (1 / 4 : ℝ)) ^ 2 =
      ((9 / (8 * (n : ℝ)) : ℝ) ^ (1 / 4 : ℝ)) ^ (2 : ℝ) := by
    norm_num [Real.rpow_natCast]
  rw [hsq, ← Real.rpow_mul hbase]
  have hexp : (1 / 4 : ℝ) * 2 = 1 / 2 := by norm_num
  rw [hexp, ← Real.sqrt_eq_rpow]
  rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 9)]
  rw [show Real.sqrt (9 : ℝ) = 3 by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]

private lemma labelScale_pow_four {n : ℕ} (hn : 0 < n) :
    labelScale n ^ 4 = 9 / (8 * (n : ℝ)) := by
  unfold labelScale
  have hbase : (0 : ℝ) ≤ 9 / (8 * (n : ℝ)) := by positivity
  have hpow : ((9 / (8 * (n : ℝ)) : ℝ) ^ (1 / 4 : ℝ)) ^ 4 =
      ((9 / (8 * (n : ℝ)) : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℝ) := by
    norm_num [Real.rpow_natCast]
  rw [hpow, ← Real.rpow_mul hbase]
  norm_num

private lemma eventually_labelScale_lt {q : ℝ} (hq : 0 < q) :
    ∀ᶠ n : ℕ in atTop, labelScale n < q := by
  obtain ⟨M, hM⟩ := exists_nat_gt (9 / (8 * q ^ 4) + 1)
  refine Filter.eventually_atTop.2 ⟨max M 1, ?_⟩
  intro n hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnM : M ≤ n := le_trans (le_max_left _ _) hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hnM' : 9 / (8 * q ^ 4) + 1 < (n : ℝ) := lt_of_lt_of_le hM (by exact_mod_cast hnM)
  have hq4pos : 0 < q ^ 4 := by positivity
  have hbase_lt : 9 / (8 * (n : ℝ)) < q ^ 4 := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 8 * (n : ℝ))]
    have hgt : 9 / (8 * q ^ 4) < (n : ℝ) := by linarith
    have h1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 8 * q ^ 4)).mp hgt
    nlinarith
  have hbase_nonneg : (0 : ℝ) ≤ 9 / (8 * (n : ℝ)) := by positivity
  have hq4_nonneg : (0 : ℝ) ≤ q ^ 4 := hq4pos.le
  unfold labelScale
  calc
    (9 / (8 * (n : ℝ)) : ℝ) ^ (1 / 4 : ℝ) < (q ^ 4) ^ (1 / 4 : ℝ) :=
      Real.rpow_lt_rpow hbase_nonneg hbase_lt (by norm_num)
    _ = q := by
      rw [show q ^ 4 = q ^ (4 : ℝ) by norm_num [Real.rpow_natCast]]
      rw [← Real.rpow_mul hq.le]
      norm_num

private noncomputable def gridTime (n k : ℕ) (hn : 0 < n) (hk : k ≤ 2 * n) : I :=
  ⟨(k : ℝ) / (2 * (n : ℝ)), by
    constructor
    · exact div_nonneg (Nat.cast_nonneg k) (by positivity)
    · have hnR : (0 : ℝ) < 2 * (n : ℝ) := by
        have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        positivity
      rw [div_le_one hnR]
      exact_mod_cast hk⟩

private lemma mul_gridTime {n k : ℕ} (hn : 0 < n) (hk : k ≤ 2 * n) :
    ((2 * n : ℕ) : ℝ) * (gridTime n k hn hk : ℝ) = (k : ℝ) := by
  change ((2 * n : ℕ) : ℝ) * ((k : ℝ) / (2 * (n : ℝ))) = (k : ℝ)
  have hnR : (n : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

private lemma floor_mul_le_two_mul (n : ℕ) (t : I) :
    ⌊((2 * n : ℕ) : ℝ) * (t : ℝ)⌋₊ ≤ 2 * n := by
  apply Nat.floor_le_of_le
  simpa using mul_le_mul_of_nonneg_left (unitInterval.le_one t)
    (Nat.cast_nonneg (2 * n))

private lemma gridTime_floor_le {n : ℕ} (hn : 0 < n) (t : I) :
    gridTime n ⌊((2 * n : ℕ) : ℝ) * (t : ℝ)⌋₊ hn (floor_mul_le_two_mul n t) ≤ t := by
  change ((⌊((2 * n : ℕ) : ℝ) * (t : ℝ)⌋₊ : ℝ) / (2 * (n : ℝ))) ≤ (t : ℝ)
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ))]
  have h := Nat.floor_le (mul_nonneg (Nat.cast_nonneg (2 * n)) (unitInterval.nonneg t))
  simpa [mul_comm] using h

private lemma self_lt_gridTime_floor_add {n : ℕ} (hn : 0 < n) (t : I) :
    (t : ℝ) < (gridTime n ⌊((2 * n : ℕ) : ℝ) * (t : ℝ)⌋₊ hn (floor_mul_le_two_mul n t) : ℝ)
      + (2 * (n : ℝ))⁻¹ := by
  let k := ⌊((2 * n : ℕ) : ℝ) * (t : ℝ)⌋₊
  have hk : k ≤ 2 * n := floor_mul_le_two_mul n t
  have hgrid : (gridTime n k hn hk : ℝ) = (k : ℝ) / (2 * (n : ℝ)) := rfl
  have hnpos : (0 : ℝ) < 2 * (n : ℝ) := by
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    positivity
  have hlt : (t : ℝ) < ((k : ℝ) + 1) / (2 * (n : ℝ)) := by
    rw [lt_div_iff₀ hnpos]
    have h := Nat.lt_floor_add_one (((2 * n : ℕ) : ℝ) * (t : ℝ))
    have hmul : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by push_cast; ring
    rw [hmul] at h
    simpa [k, mul_comm, mul_left_comm, mul_assoc] using h
  rw [hgrid]
  calc
    (t : ℝ) < ((k : ℝ) + 1) / (2 * (n : ℝ)) := hlt
    _ = (k : ℝ) / (2 * (n : ℝ)) + (2 * (n : ℝ))⁻¹ := by
      field_simp [hnpos.ne']

private lemma dist_floor_gridTime_lt {n : ℕ} (hn : 0 < n) (t : I) :
    dist (gridTime n ⌊((2 * n : ℕ) : ℝ) * (t : ℝ)⌋₊ hn (floor_mul_le_two_mul n t)) t <
      (2 * (n : ℝ))⁻¹ := by
  rw [Subtype.dist_eq, Real.dist_eq]
  have hle := gridTime_floor_le hn t
  have hlt := self_lt_gridTime_floor_add hn t
  have hleR : (gridTime n ⌊((2 * n : ℕ) : ℝ) * (t : ℝ)⌋₊ hn (floor_mul_le_two_mul n t) : ℝ) ≤
      (t : ℝ) := hle
  have hnonneg : 0 ≤ (t : ℝ) - (gridTime n ⌊((2 * n : ℕ) : ℝ) * (t : ℝ)⌋₊ hn
      (floor_mul_le_two_mul n t) : ℝ) := by linarith
  rw [show (gridTime n ⌊((2 * n : ℕ) : ℝ) * (t : ℝ)⌋₊ hn (floor_mul_le_two_mul n t) : ℝ) -
      (t : ℝ) = -((t : ℝ) - (gridTime n ⌊((2 * n : ℕ) : ℝ) * (t : ℝ)⌋₊ hn
        (floor_mul_le_two_mul n t) : ℝ)) by ring]
  rw [abs_neg, abs_of_nonneg hnonneg]
  linarith

private noncomputable def riseX (r ε : ℝ) (n : ℕ) : ℕ :=
  ⌊(r - 2 * ε) / labelScale n⌋₊

private noncomputable def riseD (r : ℝ) (n : ℕ) : ℕ :=
  ⌊r / labelScale n⌋₊

private noncomputable def riseDnum (r ε : ℝ) (n : ℕ) : ℕ :=
  riseD r n - riseX r ε n + 1

private noncomputable def riseH (c ε : ℝ) (n : ℕ) : ℕ :=
  ⌈(c / 2 * Real.sqrt ε) / labelScale n⌉₊

private noncomputable def riseN (t₁ : I) (n : ℕ) : ℕ :=
  ⌊((2 * n : ℕ) : ℝ) * (t₁ : ℝ)⌋₊

private def risePred (r ε c : ℝ) (t₁ : I) (n : ℕ) (T : IncrementTree) : Prop :=
  IncrementTree.RiseAfterHit (riseH c ε n) (riseDnum r ε n) (T.contourLabels (riseX r ε n)) ∧
    ∃ y ∈ (T.contourLabels (riseX r ε n)).take (riseN t₁ n + 1),
      y ≤ -(riseDnum r ε n : ℤ)

private noncomputable def riseEventSet (r ε c : ℝ) (t₁ : I) (n : ℕ) :
    Set (IncrementTreeWithEdges n) :=
  {T | risePred r ε c t₁ n T.1}

open scoped Classical in
private lemma uniformLaw_riseEventSet_eq (r ε c : ℝ) (t₁ : I) (n : ℕ) :
    (uniformLaw (IncrementTreeWithEdges n) : Measure (IncrementTreeWithEdges n))
        (riseEventSet r ε c t₁ n) =
      (∑' T : IncrementTree,
          if T.numNodes = n ∧ risePred r ε c t₁ n T then T.weight else 0) /
        (∑' T : IncrementTree, if T.numNodes = n then T.weight else 0) := by
  classical
  have hmeas : MeasurableSet (riseEventSet r ε c t₁ n) := MeasurableSet.of_discrete
  have hIntegrand : (fun T : IncrementTreeWithEdges n =>
      (riseEventSet r ε c t₁ n).indicator (fun _ => (1 : ℝ≥0∞)) T) =
      (fun T : IncrementTreeWithEdges n =>
        if risePred r ε c t₁ n T.1 then (1 : ℝ≥0∞) else 0) := by
    funext T
    by_cases h : risePred r ε c t₁ n T.1 <;> simp [riseEventSet, h]
  rw [← lintegral_indicator_one hmeas]
  calc
    ∫⁻ T : IncrementTreeWithEdges n,
        (riseEventSet r ε c t₁ n).indicator (fun _ => (1 : ℝ≥0∞)) T ∂_ =
      ∫⁻ T : IncrementTreeWithEdges n,
        (fun T => if risePred r ε c t₁ n T.1 then (1 : ℝ≥0∞) else 0) T ∂_ :=
        lintegral_congr fun T => by simpa using congrFun hIntegrand T
    _ = (∑' T : IncrementTree,
          if T.numNodes = n then
            T.weight * (if risePred r ε c t₁ n T then (1 : ℝ≥0∞) else 0) else 0) /
        (∑' T : IncrementTree, if T.numNodes = n then T.weight else 0) := by
        rw [IncrementTreeWithEdges.lintegral_uniformLaw_eq n
          (fun T => if risePred r ε c t₁ n T then (1 : ℝ≥0∞) else 0)]
  congr 1
  apply tsum_congr
  intro T
  by_cases hT : T.numNodes = n
  · by_cases hR : risePred r ε c t₁ n T <;> simp [hT, hR]
  · simp [hT]

-- The estimate of the rise event has long real arithmetic and simplification steps.
open scoped Classical in
set_option maxHeartbeats 400000 in
private lemma eventually_uniformLaw_riseEventSet_le
    {β₀ C₀ : ℝ} (hβ₀ : 0 < β₀) (hC₀ : 0 < C₀)
    (hfinite : ∀ n N x H d : ℕ, N ≤ 2 * n → 1 ≤ d → d ≤ H → H ≤ x →
      (∑' T : IncrementTree,
          if T.numNodes = n ∧ IncrementTree.RiseAfterHit H d (T.contourLabels x) ∧
            ∃ y ∈ (T.contourLabels x).take (N + 1), y ≤ -(d : ℤ) then
            T.weight else 0) ≤
        ENNReal.ofReal (C₀ / ((2 * n + 1 - N) * x ^ 2) * ((d : ℝ) / H) ^ β₀))
    {c a r ε : ℝ} (t₀ : I) (hc : 0 < c) (ha : 0 < a) (ht₀ : t₀ < 1)
    (hr : a ≤ r) (hε : 0 < ε) (h12 : 12 * Real.sqrt ε ≤ c)
    (hcε : c * Real.sqrt ε ≤ a / 8) (hεa : ε ≤ a / 8) :
    ∀ᶠ n : ℕ in atTop,
      (uniformLaw (IncrementTreeWithEdges n) : Measure (IncrementTreeWithEdges n))
          (riseEventSet r ε c (midTime t₀) n) ≤
        ENNReal.ofReal
          ((32 * C₀ / (a ^ 2 * (1 - (midTime t₀ : ℝ))) * (8 / c) ^ β₀) *
            ε ^ (β₀ / 2)) := by
  let t₁ := midTime t₀
  have ht₁ : t₁ < 1 := midTime_lt_one t₀ ht₀
  have h1mt : 0 < 1 - (t₁ : ℝ) := by
    have : (t₁ : ℝ) < 1 := ht₁
    linarith
  have hcoef : 0 < 32 * C₀ / (a ^ 2 * (1 - (t₁ : ℝ))) * (8 / c) ^ β₀ := by
    positivity
  have hεr : ε ≤ r / 8 := le_trans hεa (by nlinarith)
  have hrpos : 0 < r := lt_of_lt_of_le ha hr
  have hr2e : 0 < r - 2 * ε := by nlinarith
  filter_upwards [eventually_ge_atTop 1,
    eventually_labelScale_lt (show 0 < ε from hε),
    eventually_labelScale_lt (show 0 < r / 4 by positivity)] with n hn1 hcn_eps hcn_r4
  classical
  let cn : ℝ := labelScale n
  let x : ℕ := riseX r ε n
  let D : ℕ := riseD r n
  let d : ℕ := riseDnum r ε n
  let H : ℕ := riseH c ε n
  let N : ℕ := riseN t₁ n
  have hnpos : 0 < n := by omega
  have hnRpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
  have hcnpos : 0 < cn := labelScale_pos hnpos
  have hcn_eps' : cn < ε := hcn_eps
  have hcn_r4' : cn < r / 4 := hcn_r4
  have hcn2 : cn ^ 2 = 3 / Real.sqrt (8 * (n : ℝ)) := labelScale_pow_two hnpos
  have hxarg_nonneg : 0 ≤ (r - 2 * ε) / cn := div_nonneg hr2e.le hcnpos.le
  have hx_le : (x : ℝ) ≤ (r - 2 * ε) / cn := Nat.floor_le hxarg_nonneg
  have hx_gt : (r - 2 * ε) / cn - 1 < (x : ℝ) := by
    have := Nat.sub_one_lt_floor ((r - 2 * ε) / cn)
    simpa [x, riseX, cn] using this
  have hD_le : (D : ℝ) ≤ r / cn :=
    Nat.floor_le (div_nonneg hrpos.le hcnpos.le)
  have hD_gt : r / cn - 1 < (D : ℝ) := by
    have := Nat.sub_one_lt_floor (r / cn)
    simpa [D, riseD, cn] using this
  have hxD : x ≤ D := by
    apply Nat.floor_mono
    exact div_le_div_of_nonneg_right (by linarith : r - 2 * ε ≤ r) hcnpos.le
  have hx_ge_r2 : r / (2 * cn) ≤ (x : ℝ) := by
    have h3r : 3 * r / 4 ≤ r - 2 * ε := by nlinarith
    have hdiv : (3 * r / 4) / cn ≤ (r - 2 * ε) / cn :=
      div_le_div_of_nonneg_right h3r hcnpos.le
    have hgap : 1 ≤ r / (4 * cn) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * cn)]
      nlinarith
    have halg : (3 * r / 4) / cn - 1 = r / (2 * cn) + (r / (4 * cn) - 1) := by
      field_simp [hcnpos.ne']
      ring
    linarith
  have hx_ge_a : a / (2 * cn) ≤ (x : ℝ) := by
    have hdiv : a ≤ r := hr
    exact (div_le_div_of_nonneg_right hdiv (by positivity : (0 : ℝ) ≤ 2 * cn)).trans hx_ge_r2
  have hxposR : 0 < (x : ℝ) := lt_of_lt_of_le (by positivity) hx_ge_a
  let q : ℝ := (c / 2 * Real.sqrt ε) / cn
  have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hqpos : 0 < q := by dsimp [q]; positivity
  have hH_ge_q : q ≤ (H : ℝ) := by
    dsimp [H, riseH, q]
    exact Nat.le_ceil _
  have hH_le_x : H ≤ x := by
    apply Nat.ceil_le.mpr
    change q ≤ (x : ℝ)
    have hc2 : c / 2 * Real.sqrt ε ≤ r / 2 := by nlinarith [hcε, hr]
    have hqle : q ≤ r / (2 * cn) := by
      have h1 : q ≤ (r / 2) / cn := by
        dsimp [q]
        exact div_le_div_of_nonneg_right hc2 hcnpos.le
      have h2 : (r / 2) / cn = r / (2 * cn) := by
        field_simp [hcnpos.ne']
      exact h1.trans_eq h2
    exact hqle.trans hx_ge_r2
  have hHpos : 0 < H := by
    have hHpos' : 0 < (H : ℝ) := lt_of_lt_of_le hqpos hH_ge_q
    exact_mod_cast hHpos'
  have hdpos : 1 ≤ d := by
    dsimp [d, riseDnum]
    omega
  have hd_le_H : d ≤ H := by
    have hd_cast : (d : ℝ) = (D : ℝ) - (x : ℝ) + 1 := by
      dsimp [d, riseDnum]
      rw [Nat.cast_add, Nat.cast_sub hxD]
      norm_num
    have hd_lt : (d : ℝ) < 4 * ε / cn := by
      have h1 : (d : ℝ) ≤ r / cn - ((r - 2 * ε) / cn - 1) + 1 := by
        rw [hd_cast]
        linarith
      have h2 : r / cn - ((r - 2 * ε) / cn - 1) + 1 = 2 * ε / cn + 2 := by
        field_simp [hcnpos.ne']
        ring
      have h3 : 2 < 2 * ε / cn := by
        rw [lt_div_iff₀ hcnpos]
        nlinarith
      have h4 : 4 * ε / cn = 2 * ε / cn + 2 * ε / cn := by ring
      linarith
    have hnum : 4 * ε < (c / 2) * Real.sqrt ε := by
      have hs := Real.mul_self_sqrt hε.le
      have hm := mul_le_mul_of_nonneg_right h12 hsqrt_pos.le
      nlinarith [hm, hs, hc]
    have hltq : 4 * ε / cn < q := by
      dsimp [q]
      exact (div_lt_div_iff_of_pos_right hcnpos).mpr hnum
    have hd_ltH : (d : ℝ) < (H : ℝ) := lt_of_lt_of_le (lt_trans hd_lt hltq) hH_ge_q
    exact_mod_cast le_of_lt hd_ltH
  have hxpos : 1 ≤ x := le_trans hdpos (le_trans hd_le_H hH_le_x)
  have hH_le_x' := hH_le_x
  have hd_le_H' := hd_le_H
  have hN_le_raw : (N : ℝ) ≤ ((2 * n : ℕ) : ℝ) * (t₁ : ℝ) := by
    dsimp [N, riseN]
    exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg (2 * n)) (unitInterval.nonneg t₁))
  have hNle : N ≤ 2 * n := by
    dsimp [N, riseN]
    exact floor_mul_le_two_mul n t₁
  let B : ℝ := 2 * (n : ℝ) + 1 - (N : ℝ)
  have hB_real : 2 * (n : ℝ) * (1 - (t₁ : ℝ)) ≤ B := by
    have hN_le_raw' : (N : ℝ) ≤ 2 * (n : ℝ) * (t₁ : ℝ) := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using hN_le_raw
    have ht₁R : (t₁ : ℝ) ≤ 1 := unitInterval.le_one t₁
    dsimp [B]
    nlinarith
  have hBpos : 0 < B := lt_of_lt_of_le (by positivity) hB_real
  have hx_sq_ge : a ^ 2 * Real.sqrt (n : ℝ) / 6 ≤ (x : ℝ) ^ 2 := by
    have hsqrtn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnRpos
    have hsqrt8_ge2 : (2 : ℝ) ≤ Real.sqrt 8 := by
      have h := Real.sqrt_le_sqrt (show (4 : ℝ) ≤ 8 by norm_num)
      have h4 : Real.sqrt (4 : ℝ) = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rwa [h4] at h
    have hsqrt8pos : 0 < Real.sqrt 8 := lt_of_lt_of_le (by norm_num) hsqrt8_ge2
    have hcn_sq_le : cn ^ 2 ≤ (3 / 2) / Real.sqrt (n : ℝ) := by
      rw [hcn2]
      have hmul : Real.sqrt (8 * (n : ℝ)) = Real.sqrt 8 * Real.sqrt (n : ℝ) :=
        Real.sqrt_mul (by norm_num) _
      rw [hmul, le_div_iff₀ hsqrtn_pos]
      have hleft : 3 / (Real.sqrt 8 * Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) =
          3 / Real.sqrt 8 := by
        field_simp [hsqrtn_pos.ne']
      rw [hleft, div_le_iff₀ hsqrt8pos]
      linarith
    have h4cn2_le : 4 * cn ^ 2 ≤ 6 / Real.sqrt (n : ℝ) := by
      have : 4 * cn ^ 2 ≤ 4 * ((3 / 2) / Real.sqrt (n : ℝ)) := by linarith
      have h4 : 4 * ((3 / 2) / Real.sqrt (n : ℝ)) = 6 / Real.sqrt (n : ℝ) := by ring
      exact this.trans_eq h4
    have h4cn2_pos : 0 < 4 * cn ^ 2 := by
      exact mul_pos (by norm_num) (pow_pos hcnpos 2)
    have hinv_ge : Real.sqrt (n : ℝ) / 6 ≤ 1 / (4 * cn ^ 2) := by
      rw [le_div_iff₀ h4cn2_pos]
      have hmul := mul_le_mul_of_nonneg_left h4cn2_le (by positivity : 0 ≤ Real.sqrt (n : ℝ))
      have hmul2 : Real.sqrt (n : ℝ) * (6 / Real.sqrt (n : ℝ)) = 6 := by
        field_simp [hsqrtn_pos.ne']
      rw [hmul2] at hmul
      have heq : (Real.sqrt (n : ℝ) / 6) * (4 * cn ^ 2) =
          (Real.sqrt (n : ℝ) * (4 * cn ^ 2)) / 6 := by ring
      rw [heq]
      linarith only [hmul]
    have hsquare : (a / (2 * cn)) ^ 2 ≤ (x : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hx_ge_a 2
    have hsquare_eq : (a / (2 * cn)) ^ 2 = a ^ 2 * (1 / (4 * cn ^ 2)) := by
      rw [div_pow, mul_pow]
      have h2sq : ((2 : ℝ) ^ 2) = 4 := by norm_num
      rw [h2sq, div_eq_mul_inv, one_div]
    calc
      a ^ 2 * Real.sqrt (n : ℝ) / 6 = a ^ 2 * (Real.sqrt (n : ℝ) / 6) := by ring
      _ ≤ a ^ 2 * (1 / (4 * cn ^ 2)) :=
          mul_le_mul_of_nonneg_left hinv_ge (by positivity)
      _ = (a / (2 * cn)) ^ 2 := hsquare_eq.symm
      _ ≤ (x : ℝ) ^ 2 := hsquare
  have hdH_nonneg : 0 ≤ (d : ℝ) / H := by positivity
  have hd_lt : (d : ℝ) < 4 * ε / cn := by
    have hd_cast : (d : ℝ) = (D : ℝ) - (x : ℝ) + 1 := by
      dsimp [d, riseDnum]
      rw [Nat.cast_add, Nat.cast_sub hxD]
      norm_num
    have h1 : (d : ℝ) ≤ r / cn - ((r - 2 * ε) / cn - 1) + 1 := by
      rw [hd_cast]
      linarith
    have h2 : r / cn - ((r - 2 * ε) / cn - 1) + 1 = 2 * ε / cn + 2 := by
      field_simp [hcnpos.ne']
      ring
    have h3 : 2 < 2 * ε / cn := by
      rw [lt_div_iff₀ hcnpos]
      linarith [hcn_eps']
    have h4 : 4 * ε / cn = 2 * ε / cn + 2 * ε / cn := by ring
    linarith
  have hdH_le : (d : ℝ) / H ≤ 8 * Real.sqrt ε / c := by
    have hHposR : 0 < (H : ℝ) := by exact_mod_cast hHpos
    have h1 : (d : ℝ) / (H : ℝ) ≤ (4 * ε / cn) / (H : ℝ) :=
      div_le_div_of_nonneg_right hd_lt.le hHposR.le
    have h2 : (4 * ε / cn) / (H : ℝ) ≤ (4 * ε / cn) / q :=
      div_le_div_of_nonneg_left (by positivity) hqpos hH_ge_q
    have h3 : (4 * ε / cn) / q = 8 * Real.sqrt ε / c := by
      have hs : ε = Real.sqrt ε * Real.sqrt ε := (Real.mul_self_sqrt hε.le).symm
      dsimp [q]
      field_simp [hcnpos.ne', hc.ne', hsqrt_pos.ne']
      nlinarith [hs]
    exact h1.trans (h2.trans_eq h3)
  have hratio_le : ((d : ℝ) / H) ^ β₀ ≤ (8 / c) ^ β₀ * ε ^ (β₀ / 2) := by
    have hpow := Real.rpow_le_rpow hdH_nonneg hdH_le hβ₀.le
    have hsplit : (8 * Real.sqrt ε / c) ^ β₀ = (8 / c) ^ β₀ * (Real.sqrt ε) ^ β₀ := by
      have heq : 8 * Real.sqrt ε / c = (8 / c) * Real.sqrt ε := by ring
      rw [heq, Real.mul_rpow (by positivity) (Real.sqrt_nonneg ε)]
    have hsqrtpow : (Real.sqrt ε) ^ β₀ = ε ^ (β₀ / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hε.le]
      congr 1
      ring
    rwa [hsplit, hsqrtpow] at hpow
  set K : ℝ := 32 * C₀ / (a ^ 2 * (1 - (t₁ : ℝ))) * (8 / c) ^ β₀ with hKdef
  have hKpos : 0 < K := by rw [hKdef]; exact hcoef
  let P : ℝ := (n : ℝ) ^ (3 / 2 : ℝ)
  let X : ℝ := (x : ℝ) ^ 2
  let ratio : ℝ := ((d : ℝ) / H) ^ β₀
  have hP_eq : P = (n : ℝ) * Real.sqrt (n : ℝ) := by
    dsimp [P]
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hnRpos,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hPpos : 0 < P := by
    dsimp [P]
    exact Real.rpow_pos_of_pos hnRpos _
  have hXpos : 0 < X := by dsimp [X]; positivity
  have hX_ge : a ^ 2 * Real.sqrt (n : ℝ) / 6 ≤ X := by simpa [X] using hx_sq_ge
  have hneqP : ((n : ℝ) ^ (3 / 2 : ℝ)) / X ≤ 6 * (n : ℝ) / a ^ 2 := by
    have ha_den_pos : 0 < a ^ 2 * Real.sqrt (n : ℝ) / 6 := by positivity
    have hrecip : 1 / X ≤ 1 / (a ^ 2 * Real.sqrt (n : ℝ) / 6) :=
      one_div_le_one_div_of_le ha_den_pos hX_ge
    calc
      ((n : ℝ) ^ (3 / 2 : ℝ)) / X = P * (1 / X) := by
        change P / X = P * (1 / X)
        rw [div_eq_mul_one_div]
      _ ≤ P * (1 / (a ^ 2 * Real.sqrt (n : ℝ) / 6)) :=
          mul_le_mul_of_nonneg_left hrecip hPpos.le
      _ = 6 * (n : ℝ) / a ^ 2 := by
          rw [hP_eq]
          have hsqrtn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnRpos
          field_simp [ha.ne', hnRpos.ne', hsqrtn_pos.ne']
  have hcore : ((n : ℝ) ^ (3 / 2 : ℝ)) / (B * X) ≤
      3 / (a ^ 2 * (1 - (t₁ : ℝ))) := by
    have h1 : ((n : ℝ) ^ (3 / 2 : ℝ)) / (B * X) ≤
        (6 * (n : ℝ) / a ^ 2) / B := by
      have heq : ((n : ℝ) ^ (3 / 2 : ℝ)) / (B * X) =
          (((n : ℝ) ^ (3 / 2 : ℝ)) / X) / B := by
        field_simp [hBpos.ne', hXpos.ne']
      rw [heq]
      exact div_le_div_of_nonneg_right hneqP hBpos.le
    have h2 : (6 * (n : ℝ) / a ^ 2) / B ≤
        (6 * (n : ℝ) / a ^ 2) / (2 * (n : ℝ) * (1 - (t₁ : ℝ))) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hB_real
    have h3 : (6 * (n : ℝ) / a ^ 2) / (2 * (n : ℝ) * (1 - (t₁ : ℝ))) =
        3 / (a ^ 2 * (1 - (t₁ : ℝ))) := by
      field_simp [ha.ne', hnRpos.ne', h1mt.ne']
      norm_num
    exact (h1.trans h2).trans_eq h3
  have hKbound : 8 * C₀ * (((n : ℝ) ^ (3 / 2 : ℝ)) / (B * X)) *
      ratio ≤ K * ε ^ (β₀ / 2) := by
    have h1 := mul_le_mul_of_nonneg_left hcore (by positivity : 0 ≤ 8 * C₀)
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ ratio)
    have h3 := mul_le_mul_of_nonneg_left hratio_le
      (by positivity : 0 ≤ 8 * C₀ * (3 / (a ^ 2 * (1 - (t₁ : ℝ)))))
    have h4 : 8 * C₀ * (3 / (a ^ 2 * (1 - (t₁ : ℝ)))) *
        ((8 / c) ^ β₀ * ε ^ (β₀ / 2)) =
        24 * (C₀ / (a ^ 2 * (1 - (t₁ : ℝ)))) * ((8 / c) ^ β₀ * ε ^ (β₀ / 2)) := by
      field_simp [ha.ne', h1mt.ne']
      ring
    have h5 : K * ε ^ (β₀ / 2) =
        32 * (C₀ / (a ^ 2 * (1 - (t₁ : ℝ)))) * ((8 / c) ^ β₀ * ε ^ (β₀ / 2)) := by
      rw [hKdef]
      ring
    have h6 : 24 * (C₀ / (a ^ 2 * (1 - (t₁ : ℝ)))) * ((8 / c) ^ β₀ * ε ^ (β₀ / 2)) ≤
        32 * (C₀ / (a ^ 2 * (1 - (t₁ : ℝ)))) * ((8 / c) ^ β₀ * ε ^ (β₀ / 2)) := by
      gcongr
      norm_num
    exact (h2.trans h3).trans (h4.le.trans (h6.trans_eq h5.symm))
  have hA_le : C₀ / (B * X) * ratio ≤
      (K * ε ^ (β₀ / 2)) * (1 / (8 * P)) := by
    have heq : C₀ / (B * X) * ratio =
        (8 * C₀ * (((n : ℝ) ^ (3 / 2 : ℝ)) / (B * X)) * ratio) /
          (8 * P) := by
      change C₀ / (B * X) * ratio =
        (8 * C₀ * (P / (B * X)) * ratio) / (8 * P)
      field_simp [hBpos.ne', hXpos.ne', hPpos.ne']
    rw [heq]
    have hdiv := div_le_div_of_nonneg_right hKbound (by positivity : 0 ≤ 8 * P)
    have hright : (K * ε ^ (β₀ / 2)) / (8 * P) =
        (K * ε ^ (β₀ / 2)) * (1 / (8 * P)) := by
      rw [div_eq_mul_one_div]
    exact hdiv.trans_eq hright
  have hfinite_n := hfinite n N x H d hNle hdpos hd_le_H hH_le_x
  have hNsum_le : (∑' T : IncrementTree,
      if T.numNodes = n ∧ risePred r ε c t₁ n T then T.weight else 0) ≤
      ENNReal.ofReal (C₀ / (B * X) * ratio) := by
    have hEq : (∑' T : IncrementTree,
        if T.numNodes = n ∧ risePred r ε c t₁ n T then T.weight else 0) =
        (∑' T : IncrementTree,
          if T.numNodes = n ∧ IncrementTree.RiseAfterHit H d (T.contourLabels x) ∧
            ∃ y ∈ (T.contourLabels x).take (N + 1), y ≤ -(d : ℤ) then
            T.weight else 0) := by
      apply tsum_congr
      intro T
      by_cases h : T.numNodes = n ∧ IncrementTree.RiseAfterHit H d (T.contourLabels x) ∧
          ∃ y ∈ (T.contourLabels x).take (N + 1), y ≤ -(d : ℤ)
      · have h' : T.numNodes = n ∧ risePred r ε c t₁ n T := by
          simpa [risePred, riseX, riseD, riseDnum, riseH, riseN, x, d, H, N] using h
        rw [ite_eq_left h, ite_eq_left h']
      · have h' : ¬(T.numNodes = n ∧ risePred r ε c t₁ n T) := by
          intro hh
          apply h
          simpa [risePred, riseX, riseD, riseDnum, riseH, riseN, x, d, H, N] using hh
        rw [ite_eq_right h, ite_eq_right h']
    rw [hEq]
    have hrhs : ENNReal.ofReal (C₀ / (B * X) * ratio) =
        ENNReal.ofReal (C₀ / ((2 * (n : ℝ) + 1 - (N : ℝ)) * (x : ℝ) ^ 2) *
          ((d : ℝ) / H) ^ β₀) := by
      dsimp [B, X, ratio]
    rw [hrhs]
    exact hfinite_n
  have hA_enn : ENNReal.ofReal (C₀ / (B * X) * ratio) ≤
      ENNReal.ofReal (K * ε ^ (β₀ / 2)) * ENNReal.ofReal (1 / (8 * P)) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hA_le
  have hDle : ENNReal.ofReal (1 / (8 * P)) ≤
      (∑' T : IncrementTree, if T.numNodes = n then T.weight else 0) := by
    have hmass := IncrementTree.le_tsum_numNodes_eq n hn1
    simpa [P] using hmass
  have hsum_le : (∑' T : IncrementTree,
      if T.numNodes = n ∧ risePred r ε c t₁ n T then T.weight else 0) ≤
      ENNReal.ofReal (K * ε ^ (β₀ / 2)) *
        (∑' T : IncrementTree, if T.numNodes = n then T.weight else 0) := by
    calc
      (∑' T : IncrementTree,
          if T.numNodes = n ∧ risePred r ε c t₁ n T then T.weight else 0)
          ≤ ENNReal.ofReal (C₀ / (B * X) * ratio) := hNsum_le
      _ ≤ ENNReal.ofReal (K * ε ^ (β₀ / 2)) * ENNReal.ofReal (1 / (8 * P)) := hA_enn
      _ ≤ ENNReal.ofReal (K * ε ^ (β₀ / 2)) *
          (∑' T : IncrementTree, if T.numNodes = n then T.weight else 0) :=
          mul_le_mul_right hDle _
  rw [uniformLaw_riseEventSet_eq r ε c (midTime t₀) n]
  exact ENNReal.div_le_of_le_mul hsum_le

private theorem contourLabels_add' (T : IncrementTree) (x a : ℤ) :
    T.contourLabels (x + a) = (T.contourLabels x).map (· + a) := by
  induction T generalizing x with
  | nil => simp [IncrementTree.contourLabels]
  | node ε t s iht ihs =>
    change (x + a) :: (IncrementTree.contourLabels t (x + a + (ε : ℤ)) ++
        IncrementTree.contourLabels s (x + a)) =
      (x :: (IncrementTree.contourLabels t (x + (ε : ℤ)) ++
        IncrementTree.contourLabels s x)).map (· + a)
    simp only [List.map_cons, List.map_append]
    have h1 : x + a + (ε : ℤ) = (x + (ε : ℤ)) + a := by ring
    rw [h1, iht, ihs]

private theorem getD_contourLabels_add' (T : IncrementTree) (a : ℤ) {k : ℕ}
    (hk : k ≤ 2 * T.numNodes) :
    (T.contourLabels a).getD k 0 = (T.contourLabels 0).getD k 0 + a := by
  have h0 : a = 0 + a := by ring
  rw [h0, contourLabels_add']
  have hlt : k < (T.contourLabels 0).length := by
    rw [IncrementTree.length_contourLabels]
    omega
  have hlt' : k < ((T.contourLabels 0).map (· + a)).length := by
    rw [List.length_map]
    exact hlt
  rw [List.getD_eq_getElem (l := (T.contourLabels 0).map (· + a)) (d := 0) (n := k) hlt']
  rw [List.getD_eq_getElem (l := T.contourLabels 0) (d := 0) (n := k) hlt]
  simp

private lemma scaledLabels_gridTime {n : ℕ} (hn : 0 < n) (T : IncrementTreeWithEdges n)
    {k : ℕ} (hk : k ≤ 2 * n) :
    T.scaledLabels (gridTime n k hn hk) =
      labelScale n * ((T.1.contourLabels 0).getD k 0 : ℝ) := by
  have h := IncrementTreeWithEdges.scaledLabels_apply_of_eq (T := T) (i := k) hk
    (s := gridTime n k hn hk) (mul_gridTime hn hk)
  simpa [labelScale] using h

private lemma gridTime_mono {n : ℕ} (hn : 0 < n) {k l : ℕ}
    (hk : k ≤ 2 * n) (hl : l ≤ 2 * n) (hkl : k ≤ l) :
    gridTime n k hn hk ≤ gridTime n l hn hl := by
  change (k : ℝ) / (2 * (n : ℝ)) ≤ (l : ℝ) / (2 * (n : ℝ))
  exact div_le_div_of_nonneg_right (by exact_mod_cast hkl) (by positivity)

private lemma mem_riseEventSet_of_close
    {c a r ε : ℝ} (hc : 0 < c) (ha : 0 < a) (hr : a ≤ r) (hε : 0 < ε)
    (h12 : 12 * Real.sqrt ε ≤ c) (hεa : ε ≤ a / 8)
    {t₁ : I}
    {z : C(I, ℝ)} {s u s1 : I} (hsu : s ≤ u) (hzs : z s ≤ -(r - ε))
    (hzu : -r + c * Real.sqrt ε ≤ z u)
    (hs1 : s1 < t₁)
    {ρ : ℝ} (hρpos : 0 < ρ) (hρeps : ρ ≤ ε / 4)
    (hρlow : ∀ v : I, v ≤ u → -r + 2 * ρ ≤ z v)
    (hρs1 : z s1 ≤ -r - 2 * ρ)
    {δ : ℝ}
    (hδ : ∀ x y : I, dist x y < δ → dist (z x) (z y) < ρ / 2)
    {n : ℕ} (hn1 : 1 ≤ n) (hnδ : (2 * (n : ℝ))⁻¹ < δ)
    (hcn_small : labelScale n < c * Real.sqrt ε / 16)
    (T : IncrementTreeWithEdges n) (hclose : dist T.scaledLabels z < ρ / 2) :
    T ∈ riseEventSet r ε c t₁ n := by
  classical
  change IncrementTree.RiseAfterHit (riseH c ε n) (riseDnum r ε n)
      (T.1.contourLabels (riseX r ε n)) ∧
    ∃ y ∈ (T.1.contourLabels (riseX r ε n)).take (riseN t₁ n + 1),
      y ≤ -(riseDnum r ε n : ℤ)
  set cn : ℝ := labelScale n with hcndef
  set x : ℕ := riseX r ε n with hxdef
  set D : ℕ := riseD r n with hDdef
  set d : ℕ := riseDnum r ε n with hddef
  set H : ℕ := riseH c ε n with hHdef
  set N : ℕ := riseN t₁ n with hNdef
  have hnpos : 0 < n := by omega
  have hnRpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
  have hcnpos : 0 < cn := by rw [hcndef]; exact labelScale_pos hnpos
  have hcn_small' : cn < c * Real.sqrt ε / 16 := by rw [hcndef]; exact hcn_small
  have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hεr : ε ≤ r / 8 := le_trans hεa (by nlinarith)
  have hrpos : 0 < r := lt_of_lt_of_le ha hr
  have h_r2e_pos : 0 < r - 2 * ε := by nlinarith
  have hxD : x ≤ D := by
    rw [hxdef, hDdef]
    apply Nat.floor_mono
    exact div_le_div_of_nonneg_right (by linarith : r - 2 * ε ≤ r) hcnpos.le
  have hx_le : (x : ℝ) ≤ (r - 2 * ε) / cn := by
    rw [hxdef]
    exact Nat.floor_le (div_nonneg h_r2e_pos.le hcnpos.le)
  have hx_gt : (r - 2 * ε) / cn - 1 < (x : ℝ) := by
    rw [hxdef]
    exact Nat.sub_one_lt_floor ((r - 2 * ε) / cn)
  have hD_le : (D : ℝ) ≤ r / cn := by
    rw [hDdef]
    exact Nat.floor_le (div_nonneg hrpos.le hcnpos.le)
  have hD_lt : r / cn < (D : ℝ) + 1 := by
    rw [hDdef]
    exact Nat.lt_floor_add_one (r / cn)
  let label : ℕ → ℤ := fun k => (T.1.contourLabels 0).getD k 0
  have hget : ∀ k ≤ 2 * n,
      (T.1.contourLabels (x : ℤ)).getD k 0 = label k + (x : ℤ) := by
    intro k hk
    have h := getD_contourLabels_add' T.1 (x : ℤ) (k := k) (by rw [T.2]; exact hk)
    simpa [label] using h
  let i : ℕ := ⌊((2 * n : ℕ) : ℝ) * (s : ℝ)⌋₊
  let j : ℕ := ⌊((2 * n : ℕ) : ℝ) * (u : ℝ)⌋₊
  let k1 : ℕ := ⌊((2 * n : ℕ) : ℝ) * (s1 : ℝ)⌋₊
  have hi_le : i ≤ 2 * n := by simpa [i] using floor_mul_le_two_mul n s
  have hj_le : j ≤ 2 * n := by simpa [j] using floor_mul_le_two_mul n u
  have hk1_le : k1 ≤ 2 * n := by simpa [k1] using floor_mul_le_two_mul n s1
  have hk1_le_N : k1 ≤ N := by
    dsimp [k1, N, riseN]
    apply Nat.floor_mono
    exact mul_le_mul_of_nonneg_left (le_of_lt hs1) (Nat.cast_nonneg (2 * n))
  have hN_le : N ≤ 2 * n := by
    rw [hNdef]
    exact floor_mul_le_two_mul n t₁
  have hij : i ≤ j := by
    dsimp [i, j]
    exact Nat.floor_mono (mul_le_mul_of_nonneg_left hsu (Nat.cast_nonneg (2 * n)))
  have hgrid_close : ∀ t : I,
      dist (z (gridTime n ⌊((2 * n : ℕ) : ℝ) * (t : ℝ)⌋₊ hnpos
        (floor_mul_le_two_mul n t))) (z t) < ρ / 2 := by
    intro t
    apply hδ
    exact lt_of_lt_of_le (dist_floor_gridTime_lt hnpos t) hnδ.le
  have hlabel_dist : ∀ (k : ℕ) (hk : k ≤ 2 * n),
      dist (T.scaledLabels (gridTime n k hnpos hk)) (z (gridTime n k hnpos hk)) < ρ / 2 := by
    intro k hk
    have h := ContinuousMap.dist_apply_le_dist (f := T.scaledLabels) (g := z)
      (gridTime n k hnpos hk)
    exact lt_of_le_of_lt h hclose
  have hdist_i : dist (T.scaledLabels (gridTime n i hnpos hi_le)) (z s) < ρ := by
    have htri := dist_triangle (T.scaledLabels (gridTime n i hnpos hi_le))
      (z (gridTime n i hnpos hi_le)) (z s)
    have h1 := hlabel_dist i hi_le
    have h2 : dist (z (gridTime n i hnpos hi_le)) (z s) < ρ / 2 := by
      simpa [i] using hgrid_close s
    linarith
  have hdist_j : dist (T.scaledLabels (gridTime n j hnpos hj_le)) (z u) < ρ := by
    have htri := dist_triangle (T.scaledLabels (gridTime n j hnpos hj_le))
      (z (gridTime n j hnpos hj_le)) (z u)
    have h1 := hlabel_dist j hj_le
    have h2 : dist (z (gridTime n j hnpos hj_le)) (z u) < ρ / 2 := by
      simpa [j] using hgrid_close u
    linarith
  have hdist_k1 : dist (T.scaledLabels (gridTime n k1 hnpos hk1_le)) (z s1) < ρ := by
    have htri := dist_triangle (T.scaledLabels (gridTime n k1 hnpos hk1_le))
      (z (gridTime n k1 hnpos hk1_le)) (z s1)
    have h1 := hlabel_dist k1 hk1_le
    have h2 : dist (z (gridTime n k1 hnpos hk1_le)) (z s1) < ρ / 2 := by
      simpa [k1] using hgrid_close s1
    linarith
  have hval_i : T.scaledLabels (gridTime n i hnpos hi_le) ≤ -(r - 2 * ε) := by
    have hlt : T.scaledLabels (gridTime n i hnpos hi_le) < z s + ρ := by
      have hab := abs_lt.mp (by rwa [Real.dist_eq] at hdist_i)
      linarith
    linarith
  have hval_j : -r + c * Real.sqrt ε - ρ <
      T.scaledLabels (gridTime n j hnpos hj_le) := by
    have hab := abs_lt.mp (by rwa [Real.dist_eq] at hdist_j)
    linarith
  have hval_k1 : T.scaledLabels (gridTime n k1 hnpos hk1_le) < -r := by
    have hab := abs_lt.mp (by rwa [Real.dist_eq] at hdist_k1)
    linarith
  have hi_scaled : cn * (label i : ℝ) ≤ -(r - 2 * ε) := by
    have hEq : T.scaledLabels (gridTime n i hnpos hi_le) = cn * (label i : ℝ) := by
      simpa [hcndef, label] using scaledLabels_gridTime hnpos T hi_le
    rw [← hEq]
    exact hval_i
  have hx_scaled : cn * (x : ℝ) ≤ r - 2 * ε := by
    have := mul_le_mul_of_nonneg_left hx_le hcnpos.le
    have hcancel : cn * ((r - 2 * ε) / cn) = r - 2 * ε := by
      field_simp [hcnpos.ne']
    linarith
  have hi_nonpos : label i + (x : ℤ) ≤ 0 := by
    have hmul : cn * ((label i : ℝ) + (x : ℝ)) ≤ 0 := by nlinarith
    have hreal : (label i : ℝ) + (x : ℝ) ≤ 0 := by
      by_contra h
      have hpos : 0 < (label i : ℝ) + (x : ℝ) := lt_of_not_ge h
      have := mul_pos hcnpos hpos
      linarith
    have hcast : ((label i + (x : ℤ) : ℤ) : ℝ) = (label i : ℝ) + (x : ℝ) := by push_cast; ring
    rw [← hcast] at hreal
    exact_mod_cast hreal
  have hHpos : 0 < H := by
    rw [hHdef, riseH]
    apply Nat.ceil_pos.mpr
    have hq : 0 < (c / 2 * Real.sqrt ε) / cn := by positivity
    simpa [hcndef] using hq
  have hscaled_j : cn * (label j : ℝ) > -r + c * Real.sqrt ε - ρ := by
    have hEq : T.scaledLabels (gridTime n j hnpos hj_le) = cn * (label j : ℝ) := by
      simpa [hcndef, label] using scaledLabels_gridTime hnpos T hj_le
    rw [← hEq]
    exact hval_j
  have hx_gt_scaled : cn * (x : ℝ) > r - 2 * ε - cn := by
    have h := mul_lt_mul_of_pos_left hx_gt hcnpos
    have hcancel : cn * ((r - 2 * ε) / cn - 1) = r - 2 * ε - cn := by
      field_simp [hcnpos.ne']
    linarith
  have hprod : cn * ((label j : ℝ) + (x : ℝ)) > c * Real.sqrt ε - ρ - 2 * ε - cn := by
    have hsum : (-r + c * Real.sqrt ε - ρ) + (r - 2 * ε - cn) <
        cn * (label j : ℝ) + cn * (x : ℝ) := add_lt_add hscaled_j hx_gt_scaled
    rw [← mul_add] at hsum
    linarith
  have hsqrt_sq : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε.le
  have h12mul : 12 * ε ≤ c * Real.sqrt ε := by
    have hm := mul_le_mul_of_nonneg_right h12 hsqrt_pos.le
    rw [show (12 : ℝ) * Real.sqrt ε * Real.sqrt ε = 12 * (Real.sqrt ε * Real.sqrt ε) by ring]
      at hm
    rw [hsqrt_sq] at hm
    linarith
  have hε_le : ε ≤ c * Real.sqrt ε / 12 := by linarith
  have hρ_le : ρ ≤ c * Real.sqrt ε / 48 := by linarith [hρeps, hε_le]
  have hposprod : 0 < c * Real.sqrt ε := mul_pos hc hsqrt_pos
  have hbound : ρ + 2 * ε + cn < c * Real.sqrt ε / 2 := by
    have h1 : ρ + 2 * ε ≤ c * Real.sqrt ε / 48 + 2 * (c * Real.sqrt ε / 12) := by
      linarith [hρ_le, hε_le]
    have h2 : cn < c * Real.sqrt ε / 16 := hcn_small'
    linarith
  have hprod_gt : cn * ((label j : ℝ) + (x : ℝ)) > c * Real.sqrt ε / 2 := by
    linarith
  have hq_lt_j : (c / 2 * Real.sqrt ε) / cn < (label j : ℝ) + (x : ℝ) := by
    have hpc : cn * ((label j : ℝ) + (x : ℝ)) = ((label j : ℝ) + (x : ℝ)) * cn :=
      mul_comm _ _
    have hpc2 : c * Real.sqrt ε / 2 < ((label j : ℝ) + (x : ℝ)) * cn := by
      rw [← hpc]
      exact hprod_gt
    have hdiv := (div_lt_iff₀ hcnpos).mpr hpc2
    have hcoef : c / 2 * Real.sqrt ε = c * Real.sqrt ε / 2 := by ring
    rw [hcoef]
    exact hdiv
  have hqpos : 0 < (c / 2 * Real.sqrt ε) / cn := by positivity
  have hnonneg_j : 0 ≤ label j + (x : ℤ) := by
    have hreal : (0 : ℝ) < ((label j + (x : ℤ) : ℤ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast le_of_lt hreal
  have hH_le_j : (H : ℤ) ≤ label j + (x : ℤ) := by
    rw [hHdef, riseH]
    have hHle_m : ⌈(c / 2 * Real.sqrt ε) / labelScale n⌉₊ ≤
        (label j + (x : ℤ)).toNat := by
      apply Nat.ceil_le.mpr
      have hcast : (((label j + (x : ℤ)).toNat : ℕ) : ℝ) = (label j : ℝ) + (x : ℝ) := by
        have hz := Int.toNat_of_nonneg hnonneg_j
        exact_mod_cast hz
      rw [hcast]
      simpa [hcndef] using le_of_lt hq_lt_j
    have hNat : (⌈(c / 2 * Real.sqrt ε) / labelScale n⌉₊ : ℤ) ≤
        ((label j + (x : ℤ)).toNat : ℤ) := by exact_mod_cast hHle_m
    rwa [Int.toNat_of_nonneg hnonneg_j] at hNat
  have hk_gt : ∀ k ≤ j, -(d : ℤ) < label k + (x : ℤ) := by
    intro k hkj
    have hk_le2n : k ≤ 2 * n := le_trans hkj hj_le
    have hgrid_k_le_u : gridTime n k hnpos hk_le2n ≤ u := by
      have hm := gridTime_mono hnpos hk_le2n hj_le hkj
      exact le_trans hm (by simpa [j] using gridTime_floor_le hnpos u)
    have hz_low : -r + 2 * ρ ≤ z (gridTime n k hnpos hk_le2n) :=
      hρlow _ hgrid_k_le_u
    have hscaled_gt : -r + ρ < T.scaledLabels (gridTime n k hnpos hk_le2n) := by
      have hd := hlabel_dist k hk_le2n
      rw [Real.dist_eq] at hd
      have hab := abs_lt.mp hd
      linarith
    have hEq : T.scaledLabels (gridTime n k hnpos hk_le2n) = cn * (label k : ℝ) := by
      simpa [hcndef, label] using scaledLabels_gridTime hnpos T hk_le2n
    rw [hEq] at hscaled_gt
    have hrel_gt : -(r / cn) < (label k : ℝ) := by
      have hmul : cn * (-(r / cn)) < cn * (label k : ℝ) := by
        have hcancel : cn * (-(r / cn)) = -r := by field_simp [hcnpos.ne']
        linarith
      exact (mul_lt_mul_iff_of_pos_left hcnpos).mp hmul
    have hreal_gt : -(D : ℝ) - 1 < (label k : ℝ) := by
      have hneg : -(D : ℝ) - 1 < -(r / cn) := by
        have h := neg_lt_neg hD_lt
        have h' : -((D : ℝ) + 1) < -(r / cn) := by simpa using h
        linarith
      linarith
    have hInt : -(D : ℤ) - 1 < label k := by exact_mod_cast hreal_gt
    have hd_eq : d = D - x + 1 := by rw [hddef, hDdef, hxdef]; rfl
    have hd_int : (d : ℤ) = (D : ℤ) - (x : ℤ) + 1 := by
      rw [hd_eq]
      omega
    rw [hd_int]
    omega
  have hk1_scaled_lt : cn * (label k1 : ℝ) < -r := by
    have hEq : T.scaledLabels (gridTime n k1 hnpos hk1_le) = cn * (label k1 : ℝ) := by
      simpa [hcndef, label] using scaledLabels_gridTime hnpos T hk1_le
    rw [← hEq]
    exact hval_k1
  have hk1_le_negd : label k1 + (x : ℤ) ≤ -(d : ℤ) := by
    have hrel_lt : (label k1 : ℝ) < -(r / cn) := by
      have hmul : cn * (label k1 : ℝ) < cn * (-(r / cn)) := by
        have hcancel : cn * (-(r / cn)) = -r := by field_simp [hcnpos.ne']
        linarith
      exact (mul_lt_mul_iff_of_pos_left hcnpos).mp hmul
    have hreal_lt : (label k1 : ℝ) < -(D : ℝ) := by
      have h := neg_le_neg hD_le
      have hneg : -(r / cn) ≤ -(D : ℝ) := by linarith
      exact lt_of_lt_of_le hrel_lt hneg
    have hInt : label k1 < -(D : ℤ) := by exact_mod_cast hreal_lt
    have hd_eq : d = D - x + 1 := by rw [hddef, hDdef, hxdef]; rfl
    have hd_int : (d : ℤ) = (D : ℤ) - (x : ℤ) + 1 := by
      rw [hd_eq]
      omega
    rw [hd_int]
    omega
  have hk1_mem_take : (T.1.contourLabels (x : ℤ)).getD k1 0 ∈
      (T.1.contourLabels (x : ℤ)).take (N + 1) := by
    have hlen : k1 < (T.1.contourLabels (x : ℤ)).length := by
      rw [IncrementTree.length_contourLabels, T.2]
      omega
    rw [List.getD_eq_getElem (l := T.1.contourLabels (x : ℤ)) (d := 0) (n := k1) hlen]
    have hk1lt : k1 < ((T.1.contourLabels (x : ℤ)).take (N + 1)).length := by
      rw [List.length_take]
      omega
    rw [List.mem_iff_getElem]
    refine ⟨k1, hk1lt, ?_⟩
    exact List.getElem_take
  refine ⟨?_, ?_⟩
  · refine ⟨i, j, ?_, ?_, ?_, ?_, ?_⟩
    · have hH1 : (1 : ℤ) ≤ H := by exact_mod_cast hHpos
      have hine : i ≠ j := by
        intro hijeq
        have h2 := hH_le_j
        rw [← hijeq] at h2
        omega
      exact lt_of_le_of_ne hij hine
    · rw [IncrementTree.length_contourLabels, T.2]
      omega
    · rw [hget i hi_le]
      exact hi_nonpos
    · rw [hget j hj_le]
      exact hH_le_j
    · intro k hkj
      rw [hget k (le_trans hkj hj_le)]
      exact hk_gt k hkj
  · refine ⟨(T.1.contourLabels (x : ℤ)).getD k1 0, hk1_mem_take, ?_⟩
    rw [hget k1 (le_trans hk1_le_N hN_le)]
    exact hk1_le_negd

private lemma exists_rho_of_path {z : C(I, ℝ)} {r ε : ℝ} {u s1 : I}
    (hε : 0 < ε) (hneg : ∀ v : I, v ≤ u → -r < z v) (hzs1 : z s1 < -r) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ε / 4 ∧
      (∀ v : I, v ≤ u → -r + 2 * ρ ≤ z v) ∧ z s1 ≤ -r - 2 * ρ := by
  have hne : (Icc (0 : I) u).Nonempty := ⟨0, le_rfl, unitInterval.nonneg u⟩
  obtain ⟨v0, hv0, hmin⟩ := isCompact_Icc.exists_isMinOn hne z.continuous.continuousOn
  have hm_gt : -r < z v0 := hneg v0 hv0.2
  let ρ : ℝ := min (min ((z v0 + r) / 2) ((-r - z s1) / 2)) (ε / 4)
  have hρpos : 0 < ρ := by
    dsimp [ρ]
    apply lt_min
    · apply lt_min <;> linarith
    · linarith
  have hρeps : ρ ≤ ε / 4 := min_le_right _ _
  have hρ1 : ρ ≤ (z v0 + r) / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hρ2 : ρ ≤ (-r - z s1) / 2 := (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨ρ, hρpos, hρeps, ?_, ?_⟩
  · intro v hv
    have hvI : v ∈ Icc (0 : I) u := ⟨unitInterval.nonneg v, hv⟩
    have hle : z v0 ≤ z v := by simpa using hmin hvI
    linarith
  · linarith

private lemma eventually_inv_two_mul_lt {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, (2 * (n : ℝ))⁻¹ < δ := by
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / (2 * δ))
  refine Filter.eventually_atTop.2 ⟨max M 1, ?_⟩
  intro n hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnM : M ≤ n := le_trans (le_max_left _ _) hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hgt : 1 / (2 * δ) < (n : ℝ) := lt_of_lt_of_le hM (by exact_mod_cast hnM)
  have hmul : 1 < 2 * δ * (n : ℝ) := by
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * δ)).mp hgt
    nlinarith
  rw [inv_lt_iff_one_lt_mul₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ))]
  have h2n : δ * (2 * (n : ℝ)) = 2 * δ * (n : ℝ) := by ring
  linarith

/-- The path reaches `-r` at a time at most `t₀`, and before that it rises to `-r + η` after having
reached `-(r - ε)`. -/
def RisesBetweenHits (z : C(I, ℝ)) (r ε η : ℝ) (t₀ : I) : Prop :=
  (∃ t ≤ t₀, z t ≤ -r) ∧
    ∃ s u : I, s ≤ u ∧ z s ≤ -(r - ε) ∧ -r + η ≤ z u ∧ ∀ v ≤ u, -r < z v

/-- **Oscillation of the labels between two hitting times**. In a limit of rescaled codes, the
probability that the labels reach `-r + c √ε` after the first visit of `-(r - ε)` and before the
first visit of `-r`, this one by time `t₀ < 1`, is at most a power of `ε`, uniformly for `r ≥ a`. -/
theorem IsScaledCodeLimit.exists_measure_risesBetweenHits_le :
    ∃ β : ℝ, 0 < β ∧ ∀ (c a : ℝ) (t₀ : I), 0 < c → 0 < a → t₀ < 1 → ∃ C : ℝ, 0 < C ∧
    ∀ μ : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ)), IsScaledCodeLimit μ →
      ∀ r ε : ℝ, a ≤ r → 0 < ε →
        (μ : Measure (C(I, ℝ) × C(I, ℝ))) {p | RisesBetweenHits p.2 r ε (c * √ε) t₀} ≤
          ENNReal.ofReal (C * ε ^ β) := by
  obtain ⟨β₀, hβ₀, C₀, hC₀, hfinite⟩ :=
    IncrementTree.exists_tsum_riseAfterHit_numNodes_le
  refine ⟨β₀ / 2, by positivity, ?_⟩
  intro c a t₀ hc ha ht₀
  let s : ℝ := min (c / 12) (a / (8 * c))
  have hs_pos : 0 < s := lt_min (by positivity) (by positivity)
  let ε₀ : ℝ := s ^ 2
  have hε₀_pos : 0 < ε₀ := by positivity
  have hsqrtε₀ : Real.sqrt ε₀ = s := by
    dsimp [ε₀]
    exact Real.sqrt_sq hs_pos.le
  have hs_le_c : s ≤ c / 12 := min_le_left _ _
  have hs_le_a : s ≤ a / (8 * c) := min_le_right _ _
  have h12₀ : 12 * Real.sqrt ε₀ ≤ c := by rw [hsqrtε₀]; linarith
  have hc₀ : c * Real.sqrt ε₀ ≤ a / 8 := by
    rw [hsqrtε₀]
    have h := mul_le_mul_of_nonneg_left hs_le_a hc.le
    have hcancel : c * (a / (8 * c)) = a / 8 := by field_simp [hc.ne']
    linarith
  have hε₀a : ε₀ ≤ a / 8 := by
    have hprod : s * s ≤ (c / 12) * (a / (8 * c)) :=
      mul_le_mul hs_le_c hs_le_a hs_pos.le (by positivity)
    have heq : (c / 12) * (a / (8 * c)) = a / 96 := by field_simp [hc.ne']; ring
    dsimp [ε₀]
    nlinarith
  let t₁ := midTime t₀
  let K : ℝ := 32 * C₀ / (a ^ 2 * (1 - (t₁ : ℝ))) * (8 / c) ^ β₀
  let C : ℝ := max (ε₀ ^ (-(β₀ / 2))) K
  have hCpos : 0 < C :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hε₀_pos _) (le_max_left _ _)
  refine ⟨C, hCpos, ?_⟩
  intro μ hμ r ε hr hε
  by_cases hεle : ε ≤ ε₀
  · have hsqrt_le : Real.sqrt ε ≤ Real.sqrt ε₀ := Real.sqrt_le_sqrt hεle
    have h12 : 12 * Real.sqrt ε ≤ c := by linarith
    have hcε : c * Real.sqrt ε ≤ a / 8 := by
      have h := mul_le_mul_of_nonneg_left hsqrt_le hc.le
      linarith
    have hεa : ε ≤ a / 8 := le_trans hεle hε₀a
    have hbnd := eventually_uniformLaw_riseEventSet_le hβ₀ hC₀ hfinite t₀ hc ha ht₀ hr hε
      h12 hcε hεa
    have hKC : K ≤ C := le_max_right _ _
    have hpow_nonneg : 0 ≤ ε ^ (β₀ / 2) := Real.rpow_nonneg hε.le _
    have hC_le : ∀ᶠ n : ℕ in atTop,
        (uniformLaw (IncrementTreeWithEdges n) : Measure (IncrementTreeWithEdges n))
            (riseEventSet r ε c t₁ n) ≤ ENNReal.ofReal (C * ε ^ (β₀ / 2)) := by
      filter_upwards [hbnd] with n hn
      refine hn.trans (ENNReal.ofReal_le_ofReal ?_)
      exact mul_le_mul_of_nonneg_right hKC hpow_nonneg
    have hrpos : 0 < r := lt_of_lt_of_le ha hr
    have hgood := ae_goodHit hμ hrpos t₀ ht₀
    let Q : (C(I, ℝ) × C(I, ℝ)) → Prop := fun p =>
      (∃ t ≤ t₀, p.2 t ≤ -r) → ∃ s < t₁, p.2 s < -r
    have hgoodQ : ∀ᵐ p ∂(μ : Measure (C(I, ℝ) × C(I, ℝ))), Q p := hgood
    have hQnull : (μ : Measure (C(I, ℝ) × C(I, ℝ))) {p | ¬ Q p} = 0 := ae_iff.mp hgoodQ
    let A : Set (C(I, ℝ) × C(I, ℝ)) :=
      {p | RisesBetweenHits p.2 r ε (c * Real.sqrt ε) t₀}
    let A' : Set (C(I, ℝ) × C(I, ℝ)) := {p | p ∈ A ∧ Q p}
    have hA_le : (μ : Measure (C(I, ℝ) × C(I, ℝ))) A ≤
        (μ : Measure (C(I, ℝ) × C(I, ℝ))) A' := by
      have hsub : A ⊆ A' ∪ {p | ¬ Q p} := by
        intro p hp
        by_cases hq : Q p
        · exact Or.inl ⟨hp, hq⟩
        · exact Or.inr hq
      calc
        (μ : Measure (C(I, ℝ) × C(I, ℝ))) A
            ≤ (μ : Measure (C(I, ℝ) × C(I, ℝ))) (A' ∪ {p | ¬ Q p}) :=
              measure_mono hsub
        _ ≤ (μ : Measure (C(I, ℝ) × C(I, ℝ))) A' +
              (μ : Measure (C(I, ℝ) × C(I, ℝ))) {p | ¬ Q p} := measure_union_le _ _
        _ = (μ : Measure (C(I, ℝ) × C(I, ℝ))) A' := by rw [hQnull, add_zero]
    have hA'_bound : (μ : Measure (C(I, ℝ) × C(I, ℝ))) A' ≤
        ENNReal.ofReal (C * ε ^ (β₀ / 2)) := by
      refine IsScaledCodeLimit.measure_le hμ (B := fun n => riseEventSet r ε c t₁ n) hC_le ?_
      intro p hp
      rcases hp with ⟨hpA, hpQ⟩
      rcases hpA with ⟨⟨t, ht, hzt⟩, s, u, hsu, hzs, hzu, hneg⟩
      obtain ⟨s1, hs1, hzs1⟩ := hpQ ⟨t, ht, hzt⟩
      obtain ⟨ρ, hρpos, hρeps, hρlow, hρs1⟩ := exists_rho_of_path hε hneg hzs1
      have hunif : UniformContinuous p.2 :=
        CompactSpace.uniformContinuous_of_continuous p.2.continuous
      obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuous_iff.mp hunif (ρ / 2) (by positivity)
      let U : Set (C(I, ℝ) × C(I, ℝ)) := {q | dist q.2 p.2 < ρ / 2}
      have hUopen : IsOpen U := by
        have h : IsOpen {q : C(I, ℝ) × C(I, ℝ) | q.2 ∈ Metric.ball p.2 (ρ / 2)} :=
          Metric.isOpen_ball.preimage continuous_snd
        simpa [U, Metric.mem_ball] using h
      have hpU : p ∈ U := by simp [U, hρpos]
      refine ⟨U, hUopen.mem_nhds hpU, ?_⟩
      have hsmall : ∀ᶠ n : ℕ in atTop, labelScale n < c * Real.sqrt ε / 16 :=
        eventually_labelScale_lt (by positivity)
      filter_upwards [Filter.eventually_ge_atTop 1, eventually_inv_two_mul_lt hδpos,
        hsmall] with n hn1 hnδ hcn_small
      intro T hTU
      have hclose : dist T.scaledLabels p.2 < ρ / 2 := by
        simpa [U, IncrementTreeWithEdges.scaledCode] using hTU
      exact mem_riseEventSet_of_close hc ha hr hε h12 hεa hsu hzs hzu hs1 hρpos hρeps
        hρlow hρs1 hδ hn1 hnδ hcn_small T hclose
    exact hA_le.trans hA'_bound
  · have hε0lt : ε₀ < ε := lt_of_not_ge hεle
    have hpow_lt : ε₀ ^ (β₀ / 2) < ε ^ (β₀ / 2) :=
      Real.rpow_lt_rpow hε₀_pos.le hε0lt (by positivity)
    have hε₀pow_pos : 0 < ε₀ ^ (β₀ / 2) := Real.rpow_pos_of_pos hε₀_pos _
    have hdiv : 1 < ε ^ (β₀ / 2) / ε₀ ^ (β₀ / 2) := by
      rw [one_lt_div hε₀pow_pos]
      exact hpow_lt
    have hprod_ge : 1 ≤ ε₀ ^ (-(β₀ / 2)) * ε ^ (β₀ / 2) := by
      have heq : ε₀ ^ (-(β₀ / 2)) * ε ^ (β₀ / 2) =
          ε ^ (β₀ / 2) / ε₀ ^ (β₀ / 2) := by
        rw [Real.rpow_neg hε₀_pos.le]
        ring
      rw [heq]
      exact le_of_lt hdiv
    have hC_ge : ε₀ ^ (-(β₀ / 2)) ≤ C := le_trans (le_max_left _ _) le_rfl
    have hεpow_pos : 0 < ε ^ (β₀ / 2) := Real.rpow_pos_of_pos hε _
    have hCprod : 1 ≤ C * ε ^ (β₀ / 2) := by
      have h := mul_le_mul_of_nonneg_right hC_ge hεpow_pos.le
      linarith
    have hle1 : (μ : Measure (C(I, ℝ) × C(I, ℝ)))
        {p | RisesBetweenHits p.2 r ε (c * Real.sqrt ε) t₀} ≤ 1 := by
      calc
        (μ : Measure (C(I, ℝ) × C(I, ℝ)))
            {p | RisesBetweenHits p.2 r ε (c * Real.sqrt ε) t₀}
            ≤ (μ : Measure (C(I, ℝ) × C(I, ℝ))) univ := measure_mono (subset_univ _)
        _ = 1 := measure_univ
    refine hle1.trans ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hCprod

end BrownianMap

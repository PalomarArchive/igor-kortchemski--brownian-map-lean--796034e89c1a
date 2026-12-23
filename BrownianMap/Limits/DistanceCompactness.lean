/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Quadrangulations.DistanceTable
public import BrownianMap.Quadrangulations.RootedLaw
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Compactness of rescaled distances controlled by labels

For a compact set `K` of rescaled label functions on `[0, 1]`, the rescaled corner distances
`distanceScale n • interpolate₂ (2 * n) d` of labelled tree distance tables whose rescaled labels
lie in `K` are contained in a compact set of continuous functions on `[0, 1]²`. The proof bounds
corner distances using the minimum label on an interval, derives a uniform modulus for large `n`,
and treats the finitely many small `n` by Lipschitz estimates before applying Arzelà–Ascoli.
-/

@[expose] public section

open Filter Finset Metric Topology
open scoped unitInterval BoundedContinuousFunction

namespace BrownianMap

private lemma tent_nonneg (x : ℝ) : 0 ≤ tent x := le_max_left _ _

private lemma tent_le_one (x : ℝ) : tent x ≤ 1 := by
  unfold tent
  exact max_le zero_le_one (by linarith [abs_nonneg x])

private lemma tent_eq_zero_of_one_le_abs {x : ℝ} (hx : 1 ≤ |x|) : tent x = 0 := by
  unfold tent
  exact max_eq_left (by linarith)

private lemma tent_eq_one_sub_of_mem {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    tent x = 1 - x := by
  unfold tent
  rw [abs_of_nonneg hx0]
  exact max_eq_right (by linarith)

private lemma tent_eq_one_add_of_mem {x : ℝ} (hx0 : -1 ≤ x) (hx1 : x ≤ 0) :
    tent x = 1 + x := by
  unfold tent
  rw [abs_of_nonpos hx1]
  have hx : 0 ≤ 1 + x := by linarith
  simpa [sub_neg_eq_add] using max_eq_right hx

private lemma abs_tent_sub_tent_le (x y : ℝ) : |tent x - tent y| ≤ |x - y| := by
  unfold tent
  calc |max 0 (1 - |x|) - max 0 (1 - |y|)|
      ≤ max |0 - 0| |(1 - |x|) - (1 - |y|)| := abs_max_sub_max_le_max _ _ _ _
    _ = max 0 |(|y| - |x|)| := by
        rw [show (1 - |x|) - (1 - |y|) = |y| - |x| by ring]
        norm_num
    _ = abs (|x| - |y|) := by
        rw [abs_sub_comm]
        exact max_eq_right (abs_nonneg _)
    _ ≤ |x - y| := abs_abs_sub_abs_le_abs_sub x y

private lemma lt_one_of_tent_ne_zero {x : ℝ} (h : tent x ≠ 0) : |x| < 1 := by
  by_contra hle
  exact h (tent_eq_zero_of_one_le_abs (le_of_not_gt hle))

private lemma sum_tent_grid (N : ℕ) (s : I) :
    ∑ i ∈ Finset.range (N + 1), tent ((N : ℝ) * (s : ℝ) - i) = 1 := by
  let x : ℝ := (N : ℝ) * (s : ℝ)
  have hx0 : 0 ≤ x := mul_nonneg (Nat.cast_nonneg N) (unitInterval.nonneg s)
  have hxN : x ≤ (N : ℝ) := by
    calc x ≤ (N : ℝ) * 1 := mul_le_mul_of_nonneg_left (unitInterval.le_one s)
          (Nat.cast_nonneg N)
      _ = N := mul_one _
  let i : ℕ := ⌊x⌋₊
  have hfl_le : (i : ℝ) ≤ x := Nat.floor_le hx0
  have hfl_lt : x < (i : ℝ) + 1 := Nat.lt_floor_add_one x
  have hiN : i ≤ N := by
    have : (i : ℝ) ≤ (N : ℝ) := hfl_le.trans hxN
    exact_mod_cast this
  change ∑ k ∈ Finset.range (N + 1), tent (x - k) = 1
  by_cases hi_eq : i = N
  · have hx_eq : x = (N : ℝ) :=
      le_antisymm hxN (by simpa [hi_eq] using hfl_le)
    rw [Finset.sum_eq_single N]
    · rw [hx_eq]
      unfold tent
      norm_num
    · intro k hk hkN
      have hk_le : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hk_lt : k < N := lt_of_le_of_ne hk_le hkN
      have hkNr : (k : ℝ) + 1 ≤ (N : ℝ) := by
        exact_mod_cast (Nat.succ_le_of_lt hk_lt)
      have hge : (1 : ℝ) ≤ (N : ℝ) - (k : ℝ) := by linarith
      rw [hx_eq]
      exact tent_eq_zero_of_one_le_abs (by rwa [abs_of_nonneg (by linarith)])
    · intro hnot
      exfalso
      exact hnot (Finset.mem_range.mpr (Nat.lt_succ_self N))
  · have hi_lt_N : i < N := lt_of_le_of_ne hiN hi_eq
    have hterm : ∀ k ∈ Finset.range (N + 1),
        tent (x - k) = if k = i then 1 - (x - (i : ℝ)) else
          if k = i + 1 then x - (i : ℝ) else 0 := by
      intro k hk
      by_cases hki : k = i
      · subst hki
        simp only [↓reduceIte]
        exact tent_eq_one_sub_of_mem (by linarith) (by linarith)
      · simp only [hki, ↓reduceIte]
        by_cases hki1 : k = i + 1
        · subst hki1
          simp only [↓reduceIte]
          have h' : x - ((i + 1 : ℕ) : ℝ) = (x - (i : ℝ)) - 1 := by push_cast; ring
          rw [h']
          have := tent_eq_one_add_of_mem (x := (x - (i : ℝ)) - 1)
            (by linarith) (by linarith)
          linarith
        · simp only [hki1, ↓reduceIte]
          by_cases hlt : k < i
          · have hki_ge : (k : ℝ) + 1 ≤ i := by
              exact_mod_cast (Nat.succ_le_of_lt hlt)
            exact tent_eq_zero_of_one_le_abs (by
              rw [show x - k = x - (i : ℝ) + ((i : ℝ) - (k : ℝ)) by ring,
                abs_of_nonneg (by linarith)]
              linarith)
          · have hgt : i + 1 < k := by
              have : i ≤ k := le_of_not_gt hlt
              omega
            have hik : (i : ℝ) + 2 ≤ k := by
              exact_mod_cast (Nat.succ_le_of_lt hgt)
            exact tent_eq_zero_of_one_le_abs (by
              rw [show x - k = (x - (i : ℝ)) - ((k : ℝ) - (i : ℝ)) by ring]
              have hle : x - (i : ℝ) - ((k : ℝ) - (i : ℝ)) ≤ -1 := by linarith
              rw [abs_of_nonpos (by linarith)]
              linarith)
    calc
      ∑ k ∈ Finset.range (N + 1), tent (x - k)
          = ∑ k ∈ ({i, i + 1} : Finset ℕ), tent (x - k) := by
            symm
            refine Finset.sum_subset ?_ ?_
            · intro k hk
              simp only [Finset.mem_insert, Finset.mem_singleton] at hk ⊢
              rcases hk with rfl | rfl
              · exact Finset.mem_range.mpr (by omega)
              · exact Finset.mem_range.mpr (by omega)
            · intro k hk hknot
              simp only [Finset.mem_insert, Finset.mem_singleton] at hknot
              have h1 : k ≠ i := by intro h; exact hknot (by simp [h])
              have h2 : k ≠ i + 1 := by intro h; exact hknot (by simp [h])
              rw [hterm k hk]
              simp [h1, h2]
      _ = 1 := by
            rw [Finset.sum_pair (by omega)]
            rw [hterm i (Finset.mem_range.mpr (by omega)),
              hterm (i + 1) (Finset.mem_range.mpr (by omega))]
            simp

private noncomputable def gridPoint (N : ℕ) (hN : 0 < N) (i : ℕ) (hi : i ≤ N) : I :=
  ⟨(i : ℝ) / (N : ℝ), by
    constructor
    · exact div_nonneg (Nat.cast_nonneg i) (Nat.cast_nonneg N)
    · rw [div_le_one (by exact_mod_cast hN)]
      exact_mod_cast hi⟩

private lemma gridPoint_coe (N : ℕ) (hN : 0 < N) (i : ℕ) (hi : i ≤ N) :
    (gridPoint N hN i hi : ℝ) = (i : ℝ) / (N : ℝ) := rfl

private lemma mul_gridPoint (N : ℕ) (hN : 0 < N) (i : ℕ) (hi : i ≤ N) :
    (N : ℝ) * (gridPoint N hN i hi : ℝ) = i := by
  rw [gridPoint_coe]
  have hNreal : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp [hNreal]

private lemma gridPoint_dist_eq (N : ℕ) (hN : 0 < N) (i j : ℕ) (hi : i ≤ N) (hj : j ≤ N) :
    dist (gridPoint N hN i hi) (gridPoint N hN j hj) =
      |(i : ℝ) - (j : ℝ)| / (N : ℝ) := by
  rw [Subtype.dist_eq, Real.dist_eq, gridPoint_coe, gridPoint_coe]
  have hNreal : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [show (i : ℝ) / (N : ℝ) - (j : ℝ) / (N : ℝ) = ((i : ℝ) - (j : ℝ)) / (N : ℝ) by
    field_simp [hNreal]]
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  rw [abs_div, show |(N : ℝ)| = (N : ℝ) by rw [abs_of_pos hNpos]]

private lemma dist_gridPoint_lt_of_tent_ne_zero {N : ℕ} (hN : 0 < N) {s : I} {i : ℕ}
    (hi : i ≤ N) (h : tent ((N : ℝ) * (s : ℝ) - i) ≠ 0) :
    dist (gridPoint N hN i hi) s < 1 / (N : ℝ) := by
  have hlt := lt_one_of_tent_ne_zero h
  rw [Subtype.dist_eq, Real.dist_eq, gridPoint_coe]
  have hNreal : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have heq : (i : ℝ) / (N : ℝ) - (s : ℝ) = -(((N : ℝ) * (s : ℝ) - (i : ℝ)) / (N : ℝ)) := by
    field_simp [hNreal]
    ring
  rw [heq, abs_neg, abs_div, show |(N : ℝ)| = (N : ℝ) by rw [abs_of_pos hNpos]]
  exact div_lt_div_of_pos_right hlt hNpos

private lemma smul_interpolate₂ (c : ℝ) (N : ℕ) (a : ℕ → ℕ → ℝ) :
    c • interpolate₂ N a = interpolate₂ N (fun i j => c * a i j) := by
  ext p
  change c * (∑ i ∈ Finset.range (N + 1),
      ∑ j ∈ Finset.range (N + 1),
        a i j * (tent ((N : ℝ) * (p.1 : ℝ) - i) *
          tent ((N : ℝ) * (p.2 : ℝ) - j))) =
    ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
      c * a i j * (tent ((N : ℝ) * (p.1 : ℝ) - i) *
        tent ((N : ℝ) * (p.2 : ℝ) - j))
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma interpolate₂_mem_Icc {N : ℕ} {a : ℕ → ℕ → ℝ} {L U : ℝ}
    (ha : ∀ i ≤ N, ∀ j ≤ N, L ≤ a i j ∧ a i j ≤ U) (p : I × I) :
    L ≤ interpolate₂ N a p ∧ interpolate₂ N a p ≤ U := by
  let S := Finset.range (N + 1)
  let w : ℕ → ℕ → ℝ := fun i j =>
    tent ((N : ℝ) * (p.1 : ℝ) - i) * tent ((N : ℝ) * (p.2 : ℝ) - j)
  have hw0 : ∀ i j, 0 ≤ w i j := fun i j =>
    mul_nonneg (tent_nonneg _) (tent_nonneg _)
  have hWs : ∑ i ∈ S, tent ((N : ℝ) * (p.1 : ℝ) - i) = 1 := sum_tent_grid N p.1
  have hWt : ∑ j ∈ S, tent ((N : ℝ) * (p.2 : ℝ) - j) = 1 := sum_tent_grid N p.2
  have hsumW : ∑ i ∈ S, ∑ j ∈ S, w i j = 1 := by
    dsimp [w]
    rw [← Finset.sum_mul_sum, hWs, hWt, mul_one]
  change L ≤ ∑ i ∈ S, ∑ j ∈ S, a i j * w i j ∧
    ∑ i ∈ S, ∑ j ∈ S, a i j * w i j ≤ U
  constructor
  · calc L = L * (∑ i ∈ S, ∑ j ∈ S, w i j) := by rw [hsumW, mul_one]
      _ = ∑ i ∈ S, ∑ j ∈ S, L * w i j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
      _ ≤ ∑ i ∈ S, ∑ j ∈ S, a i j * w i j := by
          refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
          have hiN : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          exact mul_le_mul_of_nonneg_right (ha i hiN j hjN).1 (hw0 i j)
  · calc ∑ i ∈ S, ∑ j ∈ S, a i j * w i j
        ≤ ∑ i ∈ S, ∑ j ∈ S, U * w i j := by
          refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
          have hiN : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          exact mul_le_mul_of_nonneg_right (ha i hiN j hjN).2 (hw0 i j)
      _ = U * (∑ i ∈ S, ∑ j ∈ S, w i j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
      _ = U := by rw [hsumW, mul_one]

private lemma abs_weighted_sum_sub_le {ι : Type*} (s : Finset ι) (w v x : ι → ℝ) {L : ℝ}
    (hw0 : ∀ i ∈ s, 0 ≤ w i) (hv0 : ∀ i ∈ s, 0 ≤ v i)
    (hw : ∑ i ∈ s, w i = 1) (hv : ∑ i ∈ s, v i = 1)
    (h : ∀ i ∈ s, ∀ j ∈ s, w i ≠ 0 → v j ≠ 0 → |x i - x j| ≤ L) :
    |∑ i ∈ s, w i * x i - ∑ i ∈ s, v i * x i| ≤ L := by
  have hA : ∑ i ∈ s, ∑ j ∈ s, w i * v j * x i =
      (∑ i ∈ s, w i * x i) * (∑ j ∈ s, v j) := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hB : ∑ i ∈ s, ∑ j ∈ s, w i * v j * x j =
      (∑ i ∈ s, w i) * (∑ j ∈ s, v j * x j) := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hdiff : (∑ i ∈ s, w i * x i) - (∑ i ∈ s, v i * x i) =
      ∑ i ∈ s, ∑ j ∈ s, w i * v j * (x i - x j) := by
    calc (∑ i ∈ s, w i * x i) - (∑ i ∈ s, v i * x i)
        = (∑ i ∈ s, w i * x i) * (∑ j ∈ s, v j) -
            (∑ i ∈ s, w i) * (∑ j ∈ s, v j * x j) := by rw [hw, hv]; ring
      _ = ∑ i ∈ s, ∑ j ∈ s, w i * v j * (x i - x j) := by
          rw [← hA, ← hB]
          simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [hdiff]
  calc |∑ i ∈ s, ∑ j ∈ s, w i * v j * (x i - x j)|
      ≤ ∑ i ∈ s, ∑ j ∈ s, |w i * v j * (x i - x j)| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        exact Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, w i * v j * L := by
        refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
        by_cases hwi : w i = 0
        · simp [hwi]
        · by_cases hvj : v j = 0
          · simp [hvj]
          · rw [abs_mul, abs_of_nonneg (mul_nonneg (hw0 i hi) (hv0 j hj))]
            exact mul_le_mul_of_nonneg_left (h i hi j hj hwi hvj)
              (mul_nonneg (hw0 i hi) (hv0 j hj))
    _ = L := by
        have hprod : ∑ i ∈ s, ∑ j ∈ s, w i * v j * L =
            (∑ i ∈ s, ∑ j ∈ s, w i * v j) * L := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
        rw [hprod]
        have hsum : ∑ i ∈ s, ∑ j ∈ s, w i * v j = (∑ i ∈ s, w i) * (∑ j ∈ s, v j) := by
          rw [Finset.sum_mul_sum]
        rw [hsum, hw, hv, mul_one, one_mul]

private lemma distanceScale_nonneg (n : ℕ) : 0 ≤ distanceScale n := by
  unfold distanceScale
  exact Real.rpow_nonneg (div_nonneg (by norm_num) (by positivity)) _

private lemma distanceScale_zero : distanceScale 0 = 0 := by
  unfold distanceScale
  norm_num

private lemma distanceScale_anti (n : ℕ) (hn : 1 ≤ n) :
    distanceScale n ≤ distanceScale 1 := by
  unfold distanceScale
  have hbase_nonneg : 0 ≤ 9 / (8 * (n : ℝ)) := by positivity
  have hbase_le : 9 / (8 * (n : ℝ)) ≤ 9 / (8 * ((1 : ℕ) : ℝ)) := by
    gcongr
  exact Real.rpow_le_rpow hbase_nonneg hbase_le (by norm_num)

private lemma tendsto_distanceScale : Tendsto distanceScale atTop (𝓝 0) := by
  have hbase : Tendsto (fun n : ℕ => (9 / 8 : ℝ) * (1 / (n : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (9 / 8 : ℝ)
  have hbase' : Tendsto (fun n : ℕ => 9 / (8 * (n : ℝ))) atTop (𝓝 0) := by
    refine hbase.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
    field_simp [hn0]
  have hpow := hbase'.rpow_const_nhds_zero (p := (1 / 4 : ℝ)) (by norm_num)
  change Tendsto (fun n : ℕ => (9 / (8 * (n : ℝ))) ^ (1 / 4 : ℝ)) atTop (𝓝 0)
  simpa only [one_div] using hpow

private lemma abs_dist_sub_le {N : ℕ} {H : ℕ → ℕ} {ℓ : ℕ → ℤ} {d : ℕ → ℕ → ℕ}
    (h : IsDistanceTable N H ℓ d) {i j i' j' : ℕ} :
    |(d i j : ℝ) - (d i' j' : ℝ)| ≤ (d i i' : ℝ) + (d j j' : ℝ) := by
  have ht1 : d i j ≤ d i i' + d i' j := h.dist_triangle i i' j
  have ht2 : d i' j ≤ d i' j' + d j' j := h.dist_triangle i' j' j
  have ht3 : d i j' ≤ d i j + d j j' := h.dist_triangle i j j'
  have ht4 : d i' j' ≤ d i' i + d i j' := h.dist_triangle i' i j'
  have h1 : d i j ≤ d i i' + d i' j' + d j j' := by
    have hs : d j' j = d j j' := h.dist_comm j' j
    omega
  have h2 : d i' j' ≤ d i i' + d i j + d j j' := by
    have hs : d i' i = d i i' := h.dist_comm i' i
    omega
  have h1r : (d i j : ℝ) ≤ (d i i' : ℝ) + (d i' j' : ℝ) + (d j j' : ℝ) := by
    exact_mod_cast h1
  have h2r : (d i' j' : ℝ) ≤ (d i i' : ℝ) + (d i j : ℝ) + (d j j' : ℝ) := by
    exact_mod_cast h2
  rw [abs_le]
  constructor <;> linarith

private lemma scaled_dist_le_ordered
    {n : ℕ} (hN : 0 < 2 * n)
    {H : ℕ → ℕ} {ℓ : ℕ → ℤ} {d : ℕ → ℕ → ℕ}
    (h : IsDistanceTable (2 * n) H ℓ d) {f : C(I, ℝ)}
    (hf : f = distanceScale n • interpolate (2 * n) (fun i => (ℓ i : ℝ)))
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ 2 * n) :
    ∃ k : ℕ, i ≤ k ∧ ∃ hkj : k ≤ j,
      distanceScale n * (d i j : ℝ) ≤
        (f (gridPoint (2 * n) hN i (le_trans hij hj)) -
          f (gridPoint (2 * n) hN k (le_trans hkj hj))) +
        (f (gridPoint (2 * n) hN j hj) -
          f (gridPoint (2 * n) hN k (le_trans hkj hj))) +
          2 * distanceScale n := by
  obtain ⟨k, hk_mem, hk_min⟩ :=
    Finset.exists_min_image (Finset.Icc i j) ℓ (Finset.nonempty_Icc.mpr hij)
  have hik : i ≤ k := (Finset.mem_Icc.mp hk_mem).1
  have hkj : k ≤ j := (Finset.mem_Icc.mp hk_mem).2
  have hdist_int : (d i j : ℤ) ≤ ℓ i + ℓ j - 2 * ℓ k + 2 :=
    h.dist_le i j (ℓ k) hij hj (Or.inl fun x hix hxj =>
      hk_min x (Finset.mem_Icc.mpr ⟨hix, hxj⟩))
  have hdist_real : (d i j : ℝ) ≤ (ℓ i : ℝ) + (ℓ j : ℝ) - 2 * (ℓ k : ℝ) + 2 := by
    exact_mod_cast hdist_int
  have hmul := mul_le_mul_of_nonneg_left hdist_real (distanceScale_nonneg n)
  have hfi : f (gridPoint (2 * n) hN i (le_trans hij hj)) =
      distanceScale n * (ℓ i : ℝ) := by
    rw [hf]
    change distanceScale n * interpolate (2 * n) (fun i => (ℓ i : ℝ))
      (gridPoint (2 * n) hN i (le_trans hij hj)) = _
    rw [interpolate_apply_of_eq (fun i => (ℓ i : ℝ)) (le_trans hij hj)
      (mul_gridPoint (2 * n) hN i (le_trans hij hj))]
  have hfj : f (gridPoint (2 * n) hN j hj) = distanceScale n * (ℓ j : ℝ) := by
    rw [hf]
    change distanceScale n * interpolate (2 * n) (fun i => (ℓ i : ℝ))
      (gridPoint (2 * n) hN j hj) = _
    rw [interpolate_apply_of_eq (fun i => (ℓ i : ℝ)) hj
      (mul_gridPoint (2 * n) hN j hj)]
  have hfk : f (gridPoint (2 * n) hN k (le_trans hkj hj)) =
      distanceScale n * (ℓ k : ℝ) := by
    rw [hf]
    change distanceScale n * interpolate (2 * n) (fun i => (ℓ i : ℝ))
      (gridPoint (2 * n) hN k (le_trans hkj hj)) = _
    rw [interpolate_apply_of_eq (fun i => (ℓ i : ℝ)) (le_trans hkj hj)
      (mul_gridPoint (2 * n) hN k (le_trans hkj hj))]
  refine ⟨k, hik, hkj, ?_⟩
  calc distanceScale n * (d i j : ℝ)
      ≤ distanceScale n * ((ℓ i : ℝ) + (ℓ j : ℝ) - 2 * (ℓ k : ℝ) + 2) := hmul
    _ = (f (gridPoint (2 * n) hN i (le_trans hij hj)) -
          f (gridPoint (2 * n) hN k (le_trans hkj hj))) +
        (f (gridPoint (2 * n) hN j hj) -
          f (gridPoint (2 * n) hN k (le_trans hkj hj))) +
          2 * distanceScale n := by
        rw [hfi, hfj, hfk]
        ring

private lemma scaled_dist_le_ordered_of_bound
    {n : ℕ} (hN : 0 < 2 * n)
    {H : ℕ → ℕ} {ℓ : ℕ → ℤ} {d : ℕ → ℕ → ℕ}
    (h : IsDistanceTable (2 * n) H ℓ d) {f : C(I, ℝ)}
    (hf : f = distanceScale n • interpolate (2 * n) (fun i => (ℓ i : ℝ)))
    {B : ℝ} (hfB : ∀ s : I, |f s| ≤ B)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ 2 * n) :
    distanceScale n * (d i j : ℝ) ≤ 4 * B + 2 * distanceScale n := by
  obtain ⟨k, hik, hkj, hle⟩ := scaled_dist_le_ordered hN h hf hij hj
  have h1 : f (gridPoint (2 * n) hN i (le_trans hij hj)) -
      f (gridPoint (2 * n) hN k (le_trans hkj hj)) ≤ 2 * B := by
    have hiB := abs_le.mp (hfB (gridPoint (2 * n) hN i (le_trans hij hj)))
    have hkB := abs_le.mp (hfB (gridPoint (2 * n) hN k (le_trans hkj hj)))
    linarith
  have h2 : f (gridPoint (2 * n) hN j hj) -
      f (gridPoint (2 * n) hN k (le_trans hkj hj)) ≤ 2 * B := by
    have hjB := abs_le.mp (hfB (gridPoint (2 * n) hN j hj))
    have hkB := abs_le.mp (hfB (gridPoint (2 * n) hN k (le_trans hkj hj)))
    linarith
  linarith

private lemma scaled_dist_le_of_bound
    {n : ℕ} (hN : 0 < 2 * n)
    {H : ℕ → ℕ} {ℓ : ℕ → ℤ} {d : ℕ → ℕ → ℕ}
    (h : IsDistanceTable (2 * n) H ℓ d) {f : C(I, ℝ)}
    (hf : f = distanceScale n • interpolate (2 * n) (fun i => (ℓ i : ℝ)))
    {B : ℝ} (hfB : ∀ s : I, |f s| ≤ B)
    {i j : ℕ} (hi : i ≤ 2 * n) (hj : j ≤ 2 * n) :
    distanceScale n * (d i j : ℝ) ≤ 4 * B + 2 * distanceScale n := by
  rcases le_total i j with hij | hji
  · exact scaled_dist_le_ordered_of_bound hN h hf hfB hij hj
  · rw [h.dist_comm i j]
    exact scaled_dist_le_ordered_of_bound hN h hf hfB hji hi

private lemma dist_gridPoint_le_of_between {N : ℕ} (hN : 0 < N)
    {a b k : ℕ} (ha : a ≤ N) (hb : b ≤ N) (hk : k ≤ N)
    (hmin : min a b ≤ k) (hmax : k ≤ max a b) :
    dist (gridPoint N hN a ha) (gridPoint N hN k hk) ≤
      dist (gridPoint N hN a ha) (gridPoint N hN b hb) := by
  rw [gridPoint_dist_eq N hN a k ha hk, gridPoint_dist_eq N hN a b ha hb]
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  refine div_le_div_of_nonneg_right ?_ hNpos.le
  rcases le_total a b with hab | hba
  · have hak : a ≤ k := by simpa [min_eq_left hab] using hmin
    have hkb : k ≤ b := by simpa [max_eq_right hab] using hmax
    have hakr : (a : ℝ) ≤ (k : ℝ) := by exact_mod_cast hak
    have hkbr : (k : ℝ) ≤ (b : ℝ) := by exact_mod_cast hkb
    have habr : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    rw [abs_of_nonpos (sub_nonpos.mpr hakr), abs_of_nonpos (sub_nonpos.mpr habr)]
    linarith
  · have hbk : b ≤ k := by simpa [min_eq_right hba] using hmin
    have hka : k ≤ a := by simpa [max_eq_left hba] using hmax
    have hbkr : (b : ℝ) ≤ (k : ℝ) := by exact_mod_cast hbk
    have hkar : (k : ℝ) ≤ (a : ℝ) := by exact_mod_cast hka
    have hbar : (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast hba
    rw [abs_of_nonneg (sub_nonneg.mpr hkar), abs_of_nonneg (sub_nonneg.mpr hbar)]
    linarith

private lemma gridPoint_dist_lt_of_tent_pair {N : ℕ} (hN : 0 < N) {s t : I} {i k : ℕ}
    (hi : i ≤ N) (hk : k ≤ N)
    (hs : tent ((N : ℝ) * (s : ℝ) - i) ≠ 0)
    (ht : tent ((N : ℝ) * (t : ℝ) - k) ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) (hst : dist s t < δ / 2)
    (hNbig : 2 / (N : ℝ) ≤ δ / 4) :
    dist (gridPoint N hN i hi) (gridPoint N hN k hk) < δ := by
  have h1 := dist_gridPoint_lt_of_tent_ne_zero hN hi hs
  have h2 := dist_gridPoint_lt_of_tent_ne_zero hN hk ht
  rw [dist_comm] at h2
  have htri : dist (gridPoint N hN i hi) (gridPoint N hN k hk) ≤
      dist (gridPoint N hN i hi) s + dist s t + dist t (gridPoint N hN k hk) := by
    calc dist (gridPoint N hN i hi) (gridPoint N hN k hk)
        ≤ dist (gridPoint N hN i hi) s + dist s (gridPoint N hN k hk) :=
          dist_triangle _ _ _
      _ ≤ dist (gridPoint N hN i hi) s +
          (dist s t + dist t (gridPoint N hN k hk)) := by
        gcongr
        exact dist_triangle _ _ _
      _ = dist (gridPoint N hN i hi) s + dist s t +
          dist t (gridPoint N hN k hk) := by ring
  have hNbig' : (1 : ℝ) / (N : ℝ) + 1 / (N : ℝ) ≤ δ / 4 := by
    have hsum : (1 : ℝ) / (N : ℝ) + 1 / (N : ℝ) = 2 / (N : ℝ) := by ring
    rwa [hsum]
  linarith

private lemma scaled_dist_lt_ordered_of_close
    {n : ℕ} (hN : 0 < 2 * n)
    {H : ℕ → ℕ} {ℓ : ℕ → ℤ} {d : ℕ → ℕ → ℕ}
    (h : IsDistanceTable (2 * n) H ℓ d) {f : C(I, ℝ)}
    (hf : f = distanceScale n • interpolate (2 * n) (fun i => (ℓ i : ℝ)))
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ 2 * n) {η : ℝ}
    (hclose : ∀ (k : ℕ) (_hik : i ≤ k) (hkj : k ≤ j),
      |f (gridPoint (2 * n) hN i (le_trans hij hj)) -
          f (gridPoint (2 * n) hN k (le_trans hkj hj))| < η ∧
      |f (gridPoint (2 * n) hN j hj) -
          f (gridPoint (2 * n) hN k (le_trans hkj hj))| < η) :
    distanceScale n * (d i j : ℝ) < 2 * η + 2 * distanceScale n := by
  obtain ⟨k, hik, hkj, hle⟩ := scaled_dist_le_ordered hN h hf hij hj
  obtain ⟨h1, h2⟩ := hclose k hik hkj
  clear hik
  have h1' : f (gridPoint (2 * n) hN i (le_trans hij hj)) -
      f (gridPoint (2 * n) hN k (le_trans hkj hj)) < η :=
    lt_of_le_of_lt (le_abs_self _) h1
  have h2' : f (gridPoint (2 * n) hN j hj) -
      f (gridPoint (2 * n) hN k (le_trans hkj hj)) < η :=
    lt_of_le_of_lt (le_abs_self _) h2
  linarith

private lemma scaled_dist_lt_of_close
    {n : ℕ} (hN : 0 < 2 * n)
    {H : ℕ → ℕ} {ℓ : ℕ → ℤ} {d : ℕ → ℕ → ℕ}
    (h : IsDistanceTable (2 * n) H ℓ d) {f : C(I, ℝ)}
    (hf : f = distanceScale n • interpolate (2 * n) (fun i => (ℓ i : ℝ)))
    {i j : ℕ} (hi : i ≤ 2 * n) (hj : j ≤ 2 * n) {η δ : ℝ}
    (hdist : dist (gridPoint (2 * n) hN i hi) (gridPoint (2 * n) hN j hj) < δ)
    (hclose : ∀ x y : I, dist x y < δ → |f x - f y| < η) :
    distanceScale n * (d i j : ℝ) < 2 * η + 2 * distanceScale n := by
  rcases le_total i j with hij | hji
  · apply scaled_dist_lt_ordered_of_close hN h hf hij hj
    intro k hik hkj
    have hk_le : k ≤ 2 * n := le_trans hkj hj
    have h1 : dist (gridPoint (2 * n) hN i hi) (gridPoint (2 * n) hN k hk_le) < δ := by
      refine lt_of_le_of_lt ?_ hdist
      exact dist_gridPoint_le_of_between hN hi hj hk_le
        (by simpa [min_eq_left hij] using hik) (by simpa [max_eq_right hij] using hkj)
    have hdist' : dist (gridPoint (2 * n) hN j hj) (gridPoint (2 * n) hN i hi) < δ := by
      rwa [dist_comm]
    have h2 : dist (gridPoint (2 * n) hN j hj) (gridPoint (2 * n) hN k hk_le) < δ := by
      exact lt_of_le_of_lt
        (dist_gridPoint_le_of_between hN hj hi hk_le
          (by simpa [min_eq_right hij] using hik) (by simpa [max_eq_left hij] using hkj))
        hdist'
    exact ⟨hclose _ _ h1, hclose _ _ h2⟩
  · rw [h.dist_comm i j]
    apply scaled_dist_lt_ordered_of_close hN h hf hji hi
    intro k hik hkj
    have hk_le : k ≤ 2 * n := le_trans hkj hi
    have hdist' : dist (gridPoint (2 * n) hN j hj) (gridPoint (2 * n) hN i hi) < δ := by
      rwa [dist_comm]
    have h1 : dist (gridPoint (2 * n) hN j hj) (gridPoint (2 * n) hN k hk_le) < δ := by
      exact lt_of_le_of_lt
        (dist_gridPoint_le_of_between hN hj hi hk_le
          (by simpa [min_eq_left hji] using hik) (by simpa [max_eq_right hji] using hkj))
        hdist'
    have h2 : dist (gridPoint (2 * n) hN i hi) (gridPoint (2 * n) hN k hk_le) < δ := by
      exact lt_of_le_of_lt
        (dist_gridPoint_le_of_between hN hi hj hk_le
          (by simpa [min_eq_right hji] using hik) (by simpa [max_eq_left hji] using hkj))
        hdist
    exact ⟨hclose _ _ h1, hclose _ _ h2⟩

private lemma interpolate₂_eq_weighted_sum (N : ℕ) (a : ℕ → ℕ → ℝ) (p : I × I) :
    interpolate₂ N a p =
      ∑ idx ∈ (Finset.range (N + 1)) ×ˢ (Finset.range (N + 1)),
        (tent ((N : ℝ) * (p.1 : ℝ) - idx.1) *
          tent ((N : ℝ) * (p.2 : ℝ) - idx.2)) * a idx.1 idx.2 := by
  change ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
      a i j * (tent ((N : ℝ) * (p.1 : ℝ) - i) *
        tent ((N : ℝ) * (p.2 : ℝ) - j)) = _
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma sum_interpolate₂_weights (N : ℕ) (p : I × I) :
    ∑ idx ∈ (Finset.range (N + 1)) ×ˢ (Finset.range (N + 1)),
      tent ((N : ℝ) * (p.1 : ℝ) - idx.1) *
        tent ((N : ℝ) * (p.2 : ℝ) - idx.2) = 1 := by
  rw [Finset.sum_product]
  dsimp only
  rw [← Finset.sum_mul_sum, sum_tent_grid N p.1, sum_tent_grid N p.2, mul_one]

private lemma interpolate₂_lipschitz {N : ℕ} (hN : 0 < N) {a : ℕ → ℕ → ℝ} {M : ℝ}
    (ha0 : ∀ i ≤ N, ∀ j ≤ N, 0 ≤ a i j)
    (haM : ∀ i ≤ N, ∀ j ≤ N, a i j ≤ M) (p q : I × I) :
    |interpolate₂ N a p - interpolate₂ N a q| ≤
      (2 * (N : ℝ) * (((N + 1 : ℕ) : ℝ) ^ 2) * M) * dist p q := by
  let S := Finset.range (N + 1)
  let W : I × I → ℕ × ℕ → ℝ := fun r idx =>
    tent ((N : ℝ) * (r.1 : ℝ) - idx.1) * tent ((N : ℝ) * (r.2 : ℝ) - idx.2)
  have hdiff : interpolate₂ N a p - interpolate₂ N a q =
      ∑ idx ∈ S ×ˢ S, a idx.1 idx.2 * (W p idx - W q idx) := by
    rw [interpolate₂_eq_weighted_sum, interpolate₂_eq_weighted_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun idx _ => by ring
  have hM0 : 0 ≤ M :=
    (ha0 0 (Nat.zero_le N) 0 (Nat.zero_le N)).trans (haM 0 (Nat.zero_le N) 0 (Nat.zero_le N))
  have hW : ∀ idx, |W p idx - W q idx| ≤ 2 * (N : ℝ) * dist p q := by
    intro idx
    let A := tent ((N : ℝ) * (p.1 : ℝ) - idx.1)
    let A' := tent ((N : ℝ) * (q.1 : ℝ) - idx.1)
    let B := tent ((N : ℝ) * (p.2 : ℝ) - idx.2)
    let B' := tent ((N : ℝ) * (q.2 : ℝ) - idx.2)
    have hAs : |A - A'| ≤ (N : ℝ) * dist p q := by
      calc |A - A'| ≤ |((N : ℝ) * (p.1 : ℝ) - idx.1) -
            ((N : ℝ) * (q.1 : ℝ) - idx.1)| := abs_tent_sub_tent_le _ _
        _ = (N : ℝ) * |(p.1 : ℝ) - (q.1 : ℝ)| := by
            rw [show ((N : ℝ) * (p.1 : ℝ) - idx.1) -
                ((N : ℝ) * (q.1 : ℝ) - idx.1) = (N : ℝ) * ((p.1 : ℝ) - (q.1 : ℝ)) by ring,
              abs_mul, abs_of_nonneg (Nat.cast_nonneg N)]
        _ = (N : ℝ) * dist p.1 q.1 := by rw [Subtype.dist_eq, Real.dist_eq]
        _ ≤ (N : ℝ) * dist p q := by
            gcongr
            rw [Prod.dist_eq]
            exact le_max_left _ _
    have hBs : |B - B'| ≤ (N : ℝ) * dist p q := by
      calc |B - B'| ≤ |((N : ℝ) * (p.2 : ℝ) - idx.2) -
            ((N : ℝ) * (q.2 : ℝ) - idx.2)| := abs_tent_sub_tent_le _ _
        _ = (N : ℝ) * |(p.2 : ℝ) - (q.2 : ℝ)| := by
            rw [show ((N : ℝ) * (p.2 : ℝ) - idx.2) -
                ((N : ℝ) * (q.2 : ℝ) - idx.2) = (N : ℝ) * ((p.2 : ℝ) - (q.2 : ℝ)) by ring,
              abs_mul, abs_of_nonneg (Nat.cast_nonneg N)]
        _ = (N : ℝ) * dist p.2 q.2 := by rw [Subtype.dist_eq, Real.dist_eq]
        _ ≤ (N : ℝ) * dist p q := by
            gcongr
            rw [Prod.dist_eq]
            exact le_max_right _ _
    have hBabs : |B| ≤ 1 := by
      rw [abs_of_nonneg (tent_nonneg _)]
      exact tent_le_one _
    have hA'abs : |A'| ≤ 1 := by
      rw [abs_of_nonneg (tent_nonneg _)]
      exact tent_le_one _
    have hsplit : A * B - A' * B' = (A - A') * B + A' * (B - B') := by ring
    have h1 : |(A - A') * B| ≤ (N : ℝ) * dist p q := by
      rw [abs_mul]
      calc |A - A'| * |B| ≤ |A - A'| * 1 := mul_le_mul_of_nonneg_left hBabs (abs_nonneg _)
        _ = |A - A'| := mul_one _
        _ ≤ (N : ℝ) * dist p q := hAs
    have h2 : |A' * (B - B')| ≤ (N : ℝ) * dist p q := by
      rw [abs_mul]
      calc |A'| * |B - B'| ≤ 1 * |B - B'| :=
            mul_le_mul_of_nonneg_right hA'abs (abs_nonneg _)
        _ = |B - B'| := one_mul _
        _ ≤ (N : ℝ) * dist p q := hBs
    calc |W p idx - W q idx| = |A * B - A' * B'| := rfl
      _ = |(A - A') * B + A' * (B - B')| := by rw [hsplit]
      _ ≤ |(A - A') * B| + |A' * (B - B')| := abs_add_le _ _
      _ ≤ (N : ℝ) * dist p q + (N : ℝ) * dist p q := add_le_add h1 h2
      _ = 2 * (N : ℝ) * dist p q := by ring
  have hterm : ∀ idx ∈ S ×ˢ S, |a idx.1 idx.2 * (W p idx - W q idx)| ≤
      2 * (N : ℝ) * M * dist p q := by
    intro idx hidx
    rw [Finset.mem_product] at hidx
    have hiN : idx.1 ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hidx.1)
    have hjN : idx.2 ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hidx.2)
    have ha0' : 0 ≤ a idx.1 idx.2 := ha0 _ hiN _ hjN
    have haM' : a idx.1 idx.2 ≤ M := haM _ hiN _ hjN
    have habs : |a idx.1 idx.2| ≤ M := by
      rw [abs_of_nonneg ha0']
      exact haM'
    rw [abs_mul]
    calc |a idx.1 idx.2| * |W p idx - W q idx|
        ≤ M * (2 * (N : ℝ) * dist p q) :=
          mul_le_mul habs (hW idx) (abs_nonneg _) hM0
      _ = 2 * (N : ℝ) * M * dist p q := by ring
  rw [hdiff]
  calc |∑ idx ∈ S ×ˢ S, a idx.1 idx.2 * (W p idx - W q idx)|
      ≤ ∑ idx ∈ S ×ˢ S, |a idx.1 idx.2 * (W p idx - W q idx)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ idx ∈ S ×ˢ S, 2 * (N : ℝ) * M * dist p q :=
        Finset.sum_le_sum hterm
    _ = (2 * (N : ℝ) * (((N + 1 : ℕ) : ℝ) ^ 2) * M) * dist p q := by
        rw [Finset.sum_const, Finset.card_product, Finset.card_range]
        simp only [nsmul_eq_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        ring

private lemma exists_bound_of_isCompact {K : Set C(I, ℝ)} (hK : IsCompact K) :
    ∃ B > 0, ∀ f ∈ K, ∀ s : I, |f s| ≤ B := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let ev : K × I → ℝ := fun p => (p.1 : C(I, ℝ)) p.2
  have hev : Continuous ev := by
    have hcont : Continuous (fun p : K × I => ((p.1 : C(I, ℝ)), p.2)) :=
      continuous_subtype_val.prodMap continuous_id
    exact ContinuousEval.continuous_eval.comp hcont
  have hcomp : IsCompact (Set.range ev) := isCompact_range hev
  obtain ⟨B, hB⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hcomp.isBounded
  refine ⟨max B 1, by positivity, fun f hf s => ?_⟩
  let p : K × I := (⟨f, hf⟩, s)
  have hp : ev p ∈ Set.range ev := ⟨p, rfl⟩
  have hdist := hB hp
  rw [Metric.mem_closedBall, Real.dist_eq] at hdist
  have hdist' : |ev p| ≤ B := by simpa using hdist
  exact hdist'.trans (le_max_left _ _)

private lemma exists_modulus_of_isCompact {K : Set C(I, ℝ)} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ f ∈ K, ∀ x y : I, dist x y < δ → dist (f x) (f y) < ε := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let ev : K × I → ℝ := fun p => (p.1 : C(I, ℝ)) p.2
  have hev : Continuous ev := by
    have hcont : Continuous (fun p : K × I => ((p.1 : C(I, ℝ)), p.2)) :=
      continuous_subtype_val.prodMap continuous_id
    exact ContinuousEval.continuous_eval.comp hcont
  have hunif : UniformContinuous ev := CompactSpace.uniformContinuous_of_continuous hev
  obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuous_iff.mp hunif ε hε
  refine ⟨δ, hδpos, fun f hf x y hxy => ?_⟩
  let p : K × I := (⟨f, hf⟩, x)
  let q : K × I := (⟨f, hf⟩, y)
  have hpq : dist p q < δ := by simpa [p, q] using hxy
  have h := hδ hpq
  simpa [p, q, ev, Real.dist_eq] using h

private def tableDistanceSet (K : Set C(I, ℝ)) : Set C(I × I, ℝ) :=
  {g | ∃ (n : ℕ) (H : ℕ → ℕ) (ℓ : ℕ → ℤ) (d : ℕ → ℕ → ℕ),
    IsDistanceTable (2 * n) H ℓ d ∧
      distanceScale n • interpolate (2 * n) (fun i => (ℓ i : ℝ)) ∈ K ∧
        g = distanceScale n • interpolate₂ (2 * n) (fun i j => (d i j : ℝ))}

private lemma tableDistanceSet_bound {K : Set C(I, ℝ)} (hK : IsCompact K) :
    ∃ M : ℝ, 0 < M ∧ ∀ g ∈ tableDistanceSet K, ∀ p : I × I, |g p| ≤ M := by
  obtain ⟨B, hBpos, hB⟩ := exists_bound_of_isCompact hK
  let M : ℝ := 4 * B + 2 * distanceScale 1
  have hMpos : 0 < M := by
    have hc1 := distanceScale_nonneg 1
    dsimp [M]
    linarith
  refine ⟨M, hMpos, fun g hg p => ?_⟩
  rcases hg with ⟨n, H, ℓ, d, htab, hfK, rfl⟩
  by_cases hn0 : n = 0
  · subst hn0
    have hc0 : distanceScale 0 = 0 := distanceScale_zero
    have hzero : (distanceScale 0 • interpolate₂ (2 * 0) (fun i j => (d i j : ℝ))) p = 0 := by
      simp [hc0]
    rw [hzero, abs_zero]
    exact hMpos.le
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    have hN : 0 < 2 * n := by omega
    let a : ℕ → ℕ → ℝ := fun i j => distanceScale n * (d i j : ℝ)
    have hg_eq : distanceScale n • interpolate₂ (2 * n) (fun i j => (d i j : ℝ)) =
        interpolate₂ (2 * n) a := by
      exact smul_interpolate₂ (distanceScale n) (2 * n) (fun i j => (d i j : ℝ))
    rw [hg_eq]
    have hfB : ∀ s : I,
        |(distanceScale n • interpolate (2 * n) (fun i => (ℓ i : ℝ))) s| ≤ B :=
      hB _ hfK
    have ha : ∀ i ≤ 2 * n, ∀ j ≤ 2 * n, 0 ≤ a i j ∧ a i j ≤ M := by
      intro i hi j hj
      constructor
      · exact mul_nonneg (distanceScale_nonneg n) (Nat.cast_nonneg _)
      · have hbound := scaled_dist_le_of_bound hN htab
          (f := distanceScale n • interpolate (2 * n) (fun i => (ℓ i : ℝ))) rfl hfB hi hj
        have hscalele : distanceScale n ≤ distanceScale 1 := distanceScale_anti n hn1
        dsimp [a, M]
        linarith
    have hp := interpolate₂_mem_Icc ha p
    rw [abs_of_nonneg hp.1]
    exact hp.2

private lemma two_div_two_mul_le {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ)
    (h : 4 / δ ≤ (n : ℝ)) :
    2 / ((2 * n : ℕ) : ℝ) ≤ δ / 4 := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hn)
  have hNcast : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by push_cast; ring
  rw [hNcast, show (2 : ℝ) / (2 * (n : ℝ)) = 1 / (n : ℝ) by field_simp]
  rw [div_le_iff₀ hnpos]
  have h4' := (div_le_iff₀ hδ).mp h
  have h4 : (4 : ℝ) ≤ δ * (n : ℝ) := by linarith [mul_comm (n : ℝ) δ]
  have hmul : (δ / 4) * (n : ℝ) = (δ * (n : ℝ)) / 4 := by ring
  rw [hmul]
  linarith

private lemma tableDistanceSet_uniformModulus {K : Set C(I, ℝ)} (hK : IsCompact K) :
    ∀ ε > 0, ∃ δ > 0, ∀ g ∈ tableDistanceSet K, ∀ p q : I × I,
      dist p q < δ → dist (g p) (g q) < ε := by
  intro ε hε
  obtain ⟨M, hMpos, hM⟩ := tableDistanceSet_bound hK
  let η : ℝ := ε / 16
  have hηpos : 0 < η := by dsimp [η]; positivity
  obtain ⟨δK, hδKpos, hδK⟩ := exists_modulus_of_isCompact hK hηpos
  obtain ⟨Nscale, hNscale⟩ := Filter.eventually_atTop.mp
    (tendsto_distanceScale.eventually (Iio_mem_nhds hηpos))
  obtain ⟨Narch, hNarch⟩ := exists_nat_ge (4 / δK)
  let n₀ : ℕ := max (max 1 Nscale) Narch
  have h1_le_n₀ : 1 ≤ n₀ := by
    dsimp [n₀]
    exact le_trans (le_max_left 1 Nscale) (le_max_left _ _)
  have hNscale_le : Nscale ≤ n₀ := by
    dsimp [n₀]
    exact le_trans (le_max_right 1 Nscale) (le_max_left _ _)
  have hNarch_le : Narch ≤ n₀ := by
    dsimp [n₀]
    exact le_max_right _ _
  let lip : ℕ → ℝ := fun n => if n = 0 then 0 else
    2 * (2 * n : ℝ) * (((2 * n + 1 : ℕ) : ℝ) ^ 2) * M
  have hMle : 0 ≤ M := hMpos.le
  have hlip_nonneg : ∀ n, 0 ≤ lip n := by
    intro n
    dsimp [lip]
    split_ifs with hn
    · exact le_rfl
    · have h1 : 0 ≤ 2 * (2 * n : ℝ) := by positivity
      have h2 : 0 ≤ (((2 * n + 1 : ℕ) : ℝ) ^ 2) := by positivity
      exact mul_nonneg (mul_nonneg h1 h2) hMle
  let L : ℝ := 1 + ∑ k ∈ Finset.range n₀, lip k
  have hLpos : 0 < L := by
    have hsum : 0 ≤ ∑ k ∈ Finset.range n₀, lip k :=
      Finset.sum_nonneg fun k _ => hlip_nonneg k
    dsimp [L]
    linarith
  let δ : ℝ := min (δK / 2) (ε / (L + 1))
  have hδpos : 0 < δ := by
    dsimp [δ]
    exact lt_min (by positivity) (by positivity)
  refine ⟨δ, hδpos, fun g hg p q hpq => ?_⟩
  rcases hg with ⟨n, H, ℓ, d, htab, hfK, rfl⟩
  by_cases hnlt : n < n₀
  · by_cases hn0 : n = 0
    · subst hn0
      have hc0 : distanceScale 0 = 0 := distanceScale_zero
      have hzero : distanceScale 0 • interpolate₂ (2 * 0) (fun i j => (d i j : ℝ)) = 0 := by
        simp [hc0]
      rw [hzero, Real.dist_eq]
      simp [hε]
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
      have hN : 0 < 2 * n := by omega
      let N : ℕ := 2 * n
      let a : ℕ → ℕ → ℝ := fun i j => distanceScale n * (d i j : ℝ)
      have hg_eq : distanceScale n • interpolate₂ N (fun i j => (d i j : ℝ)) =
          interpolate₂ N a := by
        exact smul_interpolate₂ (distanceScale n) N (fun i j => (d i j : ℝ))
      have ha0 : ∀ i ≤ N, ∀ j ≤ N, 0 ≤ a i j := by
        intro i _ j _
        exact mul_nonneg (distanceScale_nonneg n) (Nat.cast_nonneg _)
      have haM : ∀ i ≤ N, ∀ j ≤ N, a i j ≤ M := by
        intro i hi j hj
        have hgval : interpolate₂ N a
            (gridPoint N hN i hi, gridPoint N hN j hj) = a i j := by
          simpa only using interpolate₂_apply_of_eq a hi hj
            (s := gridPoint N hN i hi) (t := gridPoint N hN j hj)
            (mul_gridPoint N hN i hi) (mul_gridPoint N hN j hj)
        have hbound := (abs_le.mp (hM _ (by exact ⟨n, H, ℓ, d, htab, hfK, rfl⟩)
          (gridPoint N hN i hi, gridPoint N hN j hj))).2
        rw [hg_eq] at hbound
        rw [hgval] at hbound
        exact hbound
      have hlip := interpolate₂_lipschitz hN ha0 haM p q
      have hlip_le : lip n ≤ L := by
        have hmem : n ∈ Finset.range n₀ := Finset.mem_range.mpr hnlt
        have hsingle : lip n ≤ ∑ k ∈ Finset.range n₀, lip k :=
          Finset.single_le_sum (fun k _ => hlip_nonneg k) hmem
        dsimp [L]
        linarith
      have hpq_fin : dist p q < ε / (L + 1) :=
        lt_of_lt_of_le hpq (min_le_right _ _)
      rw [Real.dist_eq, hg_eq]
      calc |interpolate₂ N a p - interpolate₂ N a q|
          ≤ lip n * dist p q := by simpa [lip, hn0, N] using hlip
        _ ≤ L * dist p q := mul_le_mul_of_nonneg_right hlip_le dist_nonneg
        _ < L * (ε / (L + 1)) := mul_lt_mul_of_pos_left hpq_fin hLpos
        _ < ε := by
            have hL1 : 0 < L + 1 := by linarith
            have hfrac : L / (L + 1) < 1 := by
              rw [div_lt_one hL1]
              linarith
            calc L * (ε / (L + 1)) = (L / (L + 1)) * ε := by field_simp
              _ < 1 * ε := mul_lt_mul_of_pos_right hfrac hε
              _ = ε := one_mul ε
  · have hn₀_le : n₀ ≤ n := le_of_not_gt hnlt
    have hn1 : 1 ≤ n := le_trans h1_le_n₀ hn₀_le
    have hscale_lt : distanceScale n < η :=
      hNscale n (le_trans hNscale_le hn₀_le)
    have hn_arch : 4 / δK ≤ (n : ℝ) := by
      have hNarchr : (Narch : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (le_trans hNarch_le hn₀_le)
      exact hNarch.trans hNarchr
    have hN : 0 < 2 * n := by omega
    let N : ℕ := 2 * n
    let a : ℕ → ℕ → ℝ := fun i j => distanceScale n * (d i j : ℝ)
    have hg_eq : distanceScale n • interpolate₂ N (fun i j => (d i j : ℝ)) =
        interpolate₂ N a := by
      exact smul_interpolate₂ (distanceScale n) N (fun i j => (d i j : ℝ))
    have hNbig : 2 / (N : ℝ) ≤ δK / 4 := by
      simpa [N] using two_div_two_mul_le hn1 hδKpos hn_arch
    have hfclose : ∀ x y : I, dist x y < δK →
        |(distanceScale n • interpolate N (fun i => (ℓ i : ℝ))) x -
          (distanceScale n • interpolate N (fun i => (ℓ i : ℝ))) y| < η := by
      intro x y hxy
      have h := hδK _ hfK x y hxy
      simpa [Real.dist_eq] using h
    have hpq_half : dist p q < δK / 2 := lt_of_lt_of_le hpq (min_le_left _ _)
    have hxcoord : dist p.1 q.1 < δK / 2 := by
      have hle : dist p.1 q.1 ≤ dist p q := by
        rw [Prod.dist_eq]
        exact le_max_left _ _
      exact lt_of_le_of_lt hle hpq_half
    have hycoord : dist p.2 q.2 < δK / 2 := by
      have hle : dist p.2 q.2 ≤ dist p q := by
        rw [Prod.dist_eq]
        exact le_max_right _ _
      exact lt_of_le_of_lt hle hpq_half
    let G : Finset (ℕ × ℕ) := Finset.range (N + 1) ×ˢ Finset.range (N + 1)
    let W : I × I → ℕ × ℕ → ℝ := fun r idx =>
      tent ((N : ℝ) * (r.1 : ℝ) - idx.1) * tent ((N : ℝ) * (r.2 : ℝ) - idx.2)
    let xval : ℕ × ℕ → ℝ := fun idx => a idx.1 idx.2
    have hW0 : ∀ (r : I × I) (idx : ℕ × ℕ), idx ∈ G → 0 ≤ W r idx := by
      intro r idx _
      dsimp [W]
      exact mul_nonneg (tent_nonneg _) (tent_nonneg _)
    have hWsum : ∀ r : I × I, ∑ idx ∈ G, W r idx = 1 := by
      intro r
      simpa [G, W] using sum_interpolate₂_weights N r
    have hcorner : ∀ idx ∈ G, ∀ idx' ∈ G, W p idx ≠ 0 → W q idx' ≠ 0 →
        |xval idx - xval idx'| ≤ 4 * η + 4 * distanceScale n := by
      intro idx hidx idx' hidx' hWp hWq
      rw [Finset.mem_product] at hidx hidx'
      have hiN : idx.1 ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hidx.1)
      have hjN : idx.2 ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hidx.2)
      have hkN : idx'.1 ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hidx'.1)
      have hlN : idx'.2 ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hidx'.2)
      have hWp_parts := mul_ne_zero_iff.mp hWp
      have hWq_parts := mul_ne_zero_iff.mp hWq
      have hxgrid : dist (gridPoint N hN idx.1 hiN) (gridPoint N hN idx'.1 hkN) < δK :=
        gridPoint_dist_lt_of_tent_pair hN hiN hkN hWp_parts.1 hWq_parts.1 hδKpos hxcoord hNbig
      have hygrid : dist (gridPoint N hN idx.2 hjN) (gridPoint N hN idx'.2 hlN) < δK :=
        gridPoint_dist_lt_of_tent_pair hN hjN hlN hWp_parts.2 hWq_parts.2 hδKpos hycoord hNbig
      have hik := scaled_dist_lt_of_close hN htab
        (f := distanceScale n • interpolate N (fun i => (ℓ i : ℝ))) rfl hiN hkN hxgrid hfclose
      have hjl := scaled_dist_lt_of_close hN htab
        (f := distanceScale n • interpolate N (fun i => (ℓ i : ℝ))) rfl hjN hlN hygrid hfclose
      have hcnonneg : 0 ≤ distanceScale n := distanceScale_nonneg n
      have h1 : |xval idx - xval idx'| =
          distanceScale n * |(d idx.1 idx.2 : ℝ) - (d idx'.1 idx'.2 : ℝ)| := by
        dsimp [xval, a]
        rw [← mul_sub, abs_mul, abs_of_nonneg hcnonneg]
      have h2 : distanceScale n * |(d idx.1 idx.2 : ℝ) - (d idx'.1 idx'.2 : ℝ)| ≤
          distanceScale n * ((d idx.1 idx'.1 : ℝ) + (d idx.2 idx'.2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (abs_dist_sub_le htab) hcnonneg
      have h3 : distanceScale n * ((d idx.1 idx'.1 : ℝ) + (d idx.2 idx'.2 : ℝ)) =
          distanceScale n * (d idx.1 idx'.1 : ℝ) + distanceScale n * (d idx.2 idx'.2 : ℝ) := by
        ring
      linarith
    have hweighted := abs_weighted_sum_sub_le G (W p) (W q) xval
      (fun idx hidx => hW0 p idx hidx) (fun idx hidx => hW0 q idx hidx)
      (hWsum p) (hWsum q) hcorner
    have hrep_p : interpolate₂ N a p = ∑ idx ∈ G, W p idx * xval idx := by
      simpa [G, W, xval] using interpolate₂_eq_weighted_sum N a p
    have hrep_q : interpolate₂ N a q = ∑ idx ∈ G, W q idx * xval idx := by
      simpa [G, W, xval] using interpolate₂_eq_weighted_sum N a q
    rw [Real.dist_eq, hg_eq, hrep_p, hrep_q]
    have hLtight : 4 * η + 4 * distanceScale n < ε := by
      have hs := hscale_lt
      dsimp [η] at hs ⊢
      linarith
    exact lt_of_le_of_lt hweighted hLtight

/-- **The labels control the distances.** For every compact set `K` of label functions, the
rescaled distances of the corners of the trees whose rescaled labels are in `K` stay in a compact
set of functions. -/
theorem exists_isCompact_interpolate₂_mem {K : Set C(I, ℝ)} (hK : IsCompact K) :
    ∃ K' : Set C(I × I, ℝ), IsCompact K' ∧
      ∀ (n : ℕ) (H : ℕ → ℕ) (ℓ : ℕ → ℤ) (d : ℕ → ℕ → ℕ),
        IsDistanceTable (2 * n) H ℓ d →
        distanceScale n • interpolate (2 * n) (fun i => (ℓ i : ℝ)) ∈ K →
        distanceScale n • interpolate₂ (2 * n) (fun i j => (d i j : ℝ)) ∈ K' := by
  obtain ⟨M, hMpos, hM⟩ := tableDistanceSet_bound hK
  let e := ContinuousMap.isometryEquivBoundedOfCompact (I × I) ℝ
  let S := tableDistanceSet K
  let A : Set (I × I →ᵇ ℝ) := e '' S
  have hA_in : ∀ (f : I × I →ᵇ ℝ) (x : I × I), f ∈ A → f x ∈ Set.Icc (-M) M := by
    rintro f x ⟨g, hgS, rfl⟩
    have hgx : (e g) x = g x := by
      simp [e]
    rw [hgx]
    have hb := abs_le.mp (hM g hgS x)
    exact ⟨by linarith, hb.2⟩
  have hA_eqcont : Equicontinuous ((↑) : A → I × I → ℝ) := by
    refine UniformEquicontinuous.equicontinuous ?_
    rw [Metric.uniformEquicontinuous_iff]
    intro ε hε
    obtain ⟨δ, hδpos, hδ⟩ := tableDistanceSet_uniformModulus hK ε hε
    refine ⟨δ, hδpos, fun p q hpq f => ?_⟩
    rcases f with ⟨fval, hfval⟩
    rcases hfval with ⟨g, hgS, rfl⟩
    have h := hδ g hgS p q hpq
    simpa [e] using h
  have hAcompact : IsCompact (closure A) :=
    BoundedContinuousFunction.arzela_ascoli (Set.Icc (-M) M) isCompact_Icc A hA_in hA_eqcont
  refine ⟨e.symm '' closure A, hAcompact.image e.symm.continuous, ?_⟩
  intro n H ℓ d htab hfK
  have hmemS : distanceScale n • interpolate₂ (2 * n) (fun i j => (d i j : ℝ)) ∈ S :=
    ⟨n, H, ℓ, d, htab, hfK, rfl⟩
  refine ⟨e (distanceScale n • interpolate₂ (2 * n) (fun i j => (d i j : ℝ))), ?_, ?_⟩
  · exact subset_closure ⟨distanceScale n • interpolate₂ (2 * n) (fun i j => (d i j : ℝ)),
      hmemS, rfl⟩
  · exact e.symm_apply_apply _

end BrownianMap

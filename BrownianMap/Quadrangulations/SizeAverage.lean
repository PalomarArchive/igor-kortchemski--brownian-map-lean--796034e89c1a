/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Quadrangulations.ForestSize
public import BrownianMap.Quadrangulations.FreeTreeEstimates

/-!
# Uniform trees, on average over their size

`sum_mean_numNodes_le` bounds the sum over `j` in `[k, 2 k]` of the means of a function under the
uniform laws on the trees with `j` edges by `k ^ (3 / 2)` times its sum over the free trees. The
sum over `j` has `k + 1` terms, so that the average of these means costs a factor `√k` only.
`exists_sum_mean_countNearMin_pow_le` applies this to the number of vertices whose label is within
`r` of the least one.
-/

@[expose] public section

open scoped ENNReal

namespace BrownianMap.IncrementTree

/-- **Averages over the sizes in `[k, 2 k]`.** The sum over these sizes of the means of `F` for
uniform trees is at most `8 (2 k) ^ (3 / 2)` times the sum of `F` over the free trees. -/
theorem sum_mean_numNodes_le (k : ℕ) (hk : 1 ≤ k) (F : IncrementTree → ℝ≥0∞) :
    ∑ j ∈ Finset.Icc k (2 * k),
        (∑' T : IncrementTree, if T.numNodes = j then T.weight * F T else 0) /
          (∑' T : IncrementTree, if T.numNodes = j then T.weight else 0) ≤
      ENNReal.ofReal (8 * (2 * k : ℝ) ^ (3 / 2 : ℝ)) * ∑' T : IncrementTree, T.weight * F T := by
  have hterm : ∀ j ∈ Finset.Icc k (2 * k),
      (∑' T : IncrementTree, if T.numNodes = j then T.weight * F T else 0) /
        (∑' T : IncrementTree, if T.numNodes = j then T.weight else 0) ≤
      ENNReal.ofReal (8 * (2 * k : ℝ) ^ (3 / 2 : ℝ)) *
        ∑' T : IncrementTree, if T.numNodes = j then T.weight * F T else 0 := by
    intro j hj
    obtain ⟨hkj, hj2⟩ := Finset.mem_Icc.mp hj
    have hj1 : 1 ≤ j := hk.trans hkj
    have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
    have hpow : (j : ℝ) ^ (3 / 2 : ℝ) ≤ (2 * k : ℝ) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow hj0.le (by exact_mod_cast hj2) (by norm_num)
    have hpos : 0 < (j : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hj0 _
    rw [ENNReal.div_eq_inv_mul]
    refine mul_le_mul_left ?_ _
    rw [← inv_inv (ENNReal.ofReal _)]
    refine ENNReal.inv_le_inv.mpr (le_trans ?_ (le_tsum_numNodes_eq j hj1))
    rw [← ENNReal.ofReal_inv_of_pos (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [one_div]
    exact inv_anti₀ (by positivity) (by linarith)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_right ?_ _
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine ENNReal.tsum_le_tsum fun T => ?_
  rw [Finset.sum_ite_eq]
  split_ifs <;> simp

/-- **Volume near the least label, on average over the size.** The sum over the sizes in `[k, 2 k]`
of the moments of order `p`, under the uniform laws, of the number of vertices whose label is within
`r` of the least one is at most a constant times `k ^ (3 / 2) * r ^ (4 * p - 2)`. -/
theorem exists_sum_mean_countNearMin_pow_le (p : ℕ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ k r : ℕ, 1 ≤ k → 1 ≤ r →
      ∑ j ∈ Finset.Icc k (2 * k),
          (∑' T : IncrementTree,
              if T.numNodes = j then T.weight * (T.countNearMin r : ℝ≥0∞) ^ p else 0) /
            (∑' T : IncrementTree, if T.numNodes = j then T.weight else 0) ≤
        ENNReal.ofReal (C * (k : ℝ) ^ (3 / 2 : ℝ) * (r : ℝ) ^ (4 * p - 2)) := by
  obtain ⟨C, hC, h⟩ := exists_tsum_weight_mul_countNearMin_pow_le p hp
  refine ⟨8 * (2 : ℝ) ^ (3 / 2 : ℝ) * C, by positivity, fun k r hk hr => ?_⟩
  refine (sum_mean_numNodes_le k hk fun T => (T.countNearMin r : ℝ≥0∞) ^ p).trans ?_
  refine (mul_le_mul_right (h r hr) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity), Real.mul_rpow (by norm_num) (by positivity)]
  congr 1
  ring

end BrownianMap.IncrementTree

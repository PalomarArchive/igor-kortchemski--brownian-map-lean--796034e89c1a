/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.UnitInterval
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Analysis.Normed.Group.Real

/-!
# Piecewise linear interpolation on a regular grid

`interpolate N a` is the continuous function on `[0,1]` that takes the value `a i` at `i / N` and is
affine between consecutive grid times. `interpolate₂ N a` takes the value `a i j` at
`(i / N, j / N)` and is affine in each variable on each cell of the grid.
-/

@[expose] public section

open Finset
open scoped unitInterval

namespace BrownianMap

/-- The tent function, equal to `1` at `0`, vanishing outside `(-1, 1)` and affine on each side. -/
def tent (x : ℝ) : ℝ := max 0 (1 - |x|)

/-- The tent function is continuous. -/
@[fun_prop] theorem continuous_tent : Continuous tent := by unfold tent; fun_prop

/-- On integers, the tent function is the indicator of the diagonal. -/
theorem tent_natCast_sub (i j : ℕ) : tent ((i : ℝ) - j) = if i = j then 1 else 0 := by
  unfold tent
  split_ifs with h
  · simp [h]
  · refine max_eq_left (sub_nonpos.2 ?_)
    have h' : (i : ℤ) - j ≠ 0 := by omega
    exact_mod_cast Int.one_le_abs h'

/-- The function on `[0,1]` with value `a i` at `i / N`, affine between consecutive grid times. -/
def interpolate (N : ℕ) (a : ℕ → ℝ) : C(I, ℝ) where
  toFun s := ∑ i ∈ range (N + 1), a i * tent (N * s - i)

/-- The function on `[0,1]²` with value `a i j` at `(i / N, j / N)`, affine in each variable on each
cell of the grid. -/
def interpolate₂ (N : ℕ) (a : ℕ → ℕ → ℝ) : C(I × I, ℝ) where
  toFun p := ∑ i ∈ range (N + 1), ∑ j ∈ range (N + 1),
    a i j * (tent (N * p.1 - i) * tent (N * p.2 - j))

/-- The value of `interpolate` at a grid time. -/
theorem interpolate_apply_of_eq {N i : ℕ} (a : ℕ → ℝ) (hi : i ≤ N) {s : I} (hs : (N : ℝ) * s = i) :
    interpolate N a s = a i := by
  change ∑ k ∈ range (N + 1), a k * tent (N * s - k) = a i
  simp only [hs, tent_natCast_sub, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.2 (by omega))]

/-- The value of `interpolate₂` at a grid point. -/
theorem interpolate₂_apply_of_eq {N i j : ℕ} (a : ℕ → ℕ → ℝ) (hi : i ≤ N) (hj : j ≤ N) {s t : I}
    (hs : (N : ℝ) * s = i) (ht : (N : ℝ) * t = j) : interpolate₂ N a (s, t) = a i j := by
  change ∑ k ∈ range (N + 1), ∑ l ∈ range (N + 1), a k l * (tent (N * s - k) * tent (N * t - l)) = _
  simp only [hs, ht, tent_natCast_sub]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.2 (by omega)) fun k _ hk => by
      simp [Ne.symm hk],
    Finset.sum_eq_single_of_mem j (Finset.mem_range.2 (by omega)) fun k _ hk => by
      simp [Ne.symm hk]]
  simp

end BrownianMap

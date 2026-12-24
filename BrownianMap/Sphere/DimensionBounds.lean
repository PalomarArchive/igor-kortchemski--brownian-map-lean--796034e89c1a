/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Geometry.PseudometricCode
public import Mathlib.Topology.MetricSpace.HausdorffDimension
import BGW.Geometry.Dimension.HausdorffBounds
import BGW.Geometry.Dimension.LocalMassDistribution

/-!
# Hausdorff dimension of a coded space

Bounds on the Hausdorff dimension of the space coded by a pseudometric on the unit interval, from a
modulus of continuity of the pseudometric and from the volume of balls.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped unitInterval ENNReal NNReal

namespace BrownianMap

namespace PseudometricCode

/-- If a pseudometric on the unit interval is at most a constant times `|s - t| ^ α`, the space that
it codes has Hausdorff dimension at most `1 / α`. -/
theorem dimH_quotient_le (c : PseudometricCode) {α K : ℝ} (hα : 0 < α)
    (h : ∀ s t : I, c.1 (s, t) ≤ K * |(s : ℝ) - t| ^ α) :
    dimH (univ : Set c.Quotient) ≤ ENNReal.ofReal α⁻¹ := by
  have hHolder : HolderWith K.toNNReal α.toNNReal c.proj := by
    intro s t
    change edist (c.proj s) (c.proj t) ≤ ENNReal.ofReal K * edist s t ^ (α.toNNReal : ℝ)
    rw [edist_dist, c.dist_proj, edist_dist, Subtype.dist_eq, Real.dist_eq,
      Real.coe_toNNReal α hα.le, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hα.le,
      ← ENNReal.ofReal_mul' (by positivity)]
    exact ENNReal.ofReal_le_ofReal (h s t)
  refine (BGW.Geometry.Dimension.dimH_univ_le_inv_of_unitInterval_holder_surjective hHolder
    (Real.toNNReal_pos.2 hα) c.proj_surjective).trans_eq ?_
  rw [one_div, ENNReal.ofReal_inv_of_pos hα]
  rfl

/-- If the closed balls of radius `r` of a coded space have mass at most a constant times `r ^ b`,
the space has Hausdorff dimension at least `a`, for every `a < b`. -/
theorem le_dimH_quotient (c : PseudometricCode) {a b C : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (h : ∀ (x : c.Quotient) (r : ℝ), 0 < r →
      (c.mass : Measure c.Quotient).real (Metric.closedBall x r) ≤ C * r ^ b) :
    ENNReal.ofReal a ≤ dimH (univ : Set c.Quotient) := by
  have hlim : Tendsto (fun r : ℝ => C * r ^ (b - a)) (𝓝[>] 0) (𝓝 0) := by
    have h₀ : Tendsto (fun r : ℝ => r ^ (b - a)) (𝓝 0) (𝓝 0) := by
      have := (Real.continuousAt_rpow_const 0 (b - a) (Or.inr (sub_pos.2 hab).le)).tendsto
      rwa [Real.zero_rpow (sub_pos.2 hab).ne'] at this
    simpa using (h₀.mono_left nhdsWithin_le_nhds).const_mul C
  obtain ⟨ε, hε, hsmall⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
    (hlim.eventually (ge_mem_nhds one_pos))
  refine BGW.Geometry.Dimension.le_dimH_of_ae_small_closedBall_mass_bound (d := a.toNNReal)
    (μ := (c.mass : Measure c.Quotient)) (ae_of_all _ fun x => ⟨ε, hε, fun r hr hrε => ?_⟩) ?_
  · rw [Real.coe_toNNReal a ha, ENNReal.ofReal_rpow_of_pos hr, ← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ((h x r hr).trans ?_)
    have hle : C * r ^ (b - a) ≤ 1 := hsmall ⟨hr, hrε⟩
    calc C * r ^ b = C * r ^ (b - a) * r ^ a := by
          rw [mul_assoc, ← Real.rpow_add hr, sub_add_cancel]
      _ ≤ 1 * r ^ a := by gcongr
      _ = r ^ a := one_mul _
  · rw [measure_univ]
    exact one_pos

/-- A coded space has Hausdorff dimension `4` if its pseudometric has a modulus of continuity of
every exponent `1 / (4 + 1 / (n + 1))` and its balls of radius `r` have mass at most a constant
times `r ^ (4 - δ)`, for each `δ` in `(0, 1)`. -/
theorem dimH_quotient_eq_four (c : PseudometricCode)
    (hdist : ∀ n : ℕ, ∃ K : ℝ, ∀ s t : I,
      c.1 (s, t) ≤ K * |(s : ℝ) - t| ^ (4 + 1 / ((n : ℝ) + 1))⁻¹)
    (hmass : ∀ δ ∈ Ioo (0 : ℝ) 1, ∃ C : ℝ, ∀ (x : c.Quotient) (r : ℝ), 0 < r →
      (c.mass : Measure c.Quotient).real (Metric.closedBall x r) ≤ C * r ^ (4 - δ)) :
    dimH (univ : Set c.Quotient) = 4 := by
  have h₄ : ENNReal.ofReal 4 = 4 := by norm_num
  have hn : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine le_antisymm ?_ ?_
  · have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (4 + 1 / ((n : ℝ) + 1))) atTop (𝓝 4) := by
      simpa only [add_zero, h₄] using ENNReal.tendsto_ofReal (hn.const_add 4)
    refine ge_of_tendsto' hlim fun n => ?_
    obtain ⟨K, hK⟩ := hdist n
    simpa only [inv_inv] using c.dimH_quotient_le (inv_pos.2 (by positivity)) hK
  · have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (4 - 1 / ((n : ℝ) + 1))) atTop (𝓝 4) := by
      simpa only [sub_zero, h₄] using ENNReal.tendsto_ofReal (hn.const_sub 4)
    refine le_of_tendsto' hlim fun n => ?_
    have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have hle : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [n.cast_nonneg (α := ℝ)]
    obtain ⟨C, hC⟩ := hmass (1 / ((n : ℝ) + 1) / 2) ⟨by linarith, by linarith⟩
    exact c.le_dimH_quotient (by linarith) (by linarith) hC

end PseudometricCode

end BrownianMap

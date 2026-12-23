/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Snake.RerootMap
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Measure.DiracProba

/-!
# Rerooting a limit of rescaled codes at a fixed time

We deduce from the exact action of the rerooting map on finite trees and its continuity that
rerooting at a fixed time preserves the limits of rescaled codes of uniform trees.
-/

@[expose] public section

open MeasureTheory Filter Topology BGW BGW.ContinuumTrees.Coding
open scoped unitInterval

namespace BrownianMap

private noncomputable def uGridIndex (n : ℕ) (u : I) : ℕ :=
  ⌊((2 * n : ℕ) : ℝ) * (u : ℝ)⌋₊

private lemma uGridIndex_le (n : ℕ) (u : I) : uGridIndex n u ≤ 2 * n := by
  have hMpos : 0 ≤ ((2 * n : ℕ) : ℝ) := by positivity
  have hle : (uGridIndex n u : ℝ) ≤ ((2 * n : ℕ) : ℝ) * (u : ℝ) :=
    Nat.floor_le (mul_nonneg hMpos (unitInterval.nonneg u))
  have hu1 : (u : ℝ) ≤ 1 := unitInterval.le_one u
  have hMs : ((2 * n : ℕ) : ℝ) * (u : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by
    simpa using mul_le_mul_of_nonneg_left hu1 hMpos
  have : (uGridIndex n u : ℝ) ≤ ((2 * n : ℕ) : ℝ) := hle.trans hMs
  exact_mod_cast this

private noncomputable def uApprox (u : I) (n : ℕ) : I :=
  if hn : 1 ≤ n then
    ⟨(uGridIndex n u : ℝ) / ((2 * n : ℕ) : ℝ), by
      have hM : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by positivity
      constructor
      · exact div_nonneg (Nat.cast_nonneg _) hM.le
      · rw [div_le_one hM]
        exact_mod_cast uGridIndex_le n u⟩
  else u

private lemma uApprox_val {u : I} {n : ℕ} (hn : 1 ≤ n) :
    (uApprox u n : ℝ) = (uGridIndex n u : ℝ) / ((2 * n : ℕ) : ℝ) := by
  simp [uApprox, hn]

private lemma mul_uApprox {u : I} {n : ℕ} (hn : 1 ≤ n) :
    ((2 * n : ℕ) : ℝ) * (uApprox u n : ℝ) = uGridIndex n u := by
  rw [uApprox_val hn]
  exact mul_div_cancel₀ _ (by positivity)

private lemma dist_uApprox_le (u : I) {n : ℕ} (hn : 1 ≤ n) :
    dist (uApprox u n) u ≤ ((2 * n : ℕ) : ℝ)⁻¹ := by
  have hval := uApprox_val (u := u) hn
  have hMpos : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by positivity
  have hfloor_le : (uGridIndex n u : ℝ) ≤ ((2 * n : ℕ) : ℝ) * (u : ℝ) :=
    Nat.floor_le (mul_nonneg hMpos.le (unitInterval.nonneg u))
  have hfloor_gt : ((2 * n : ℕ) : ℝ) * (u : ℝ) < (uGridIndex n u : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hdiff : |(u : ℝ) - (uApprox u n : ℝ)| ≤ ((2 * n : ℕ) : ℝ)⁻¹ := by
    rw [hval]
    have h1 : 0 ≤ ((2 * n : ℕ) : ℝ) * (u : ℝ) - (uGridIndex n u : ℝ) := by linarith
    have h2 : ((2 * n : ℕ) : ℝ) * (u : ℝ) - (uGridIndex n u : ℝ) < 1 := by linarith
    have habs : |(u : ℝ) - (uGridIndex n u : ℝ) / ((2 * n : ℕ) : ℝ)| =
        (((2 * n : ℕ) : ℝ) * (u : ℝ) - (uGridIndex n u : ℝ)) / ((2 * n : ℕ) : ℝ) := by
      rw [show (u : ℝ) - (uGridIndex n u : ℝ) / ((2 * n : ℕ) : ℝ) =
          (((2 * n : ℕ) : ℝ) * (u : ℝ) - (uGridIndex n u : ℝ)) / ((2 * n : ℕ) : ℝ) by
        field_simp [hMpos.ne']]
      exact abs_of_nonneg (div_nonneg h1 hMpos.le)
    rw [habs, div_le_iff₀ hMpos, inv_mul_cancel₀ hMpos.ne']
    exact le_of_lt h2
  rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm]
  exact hdiff

private lemma tendsto_uApprox (u : I) : Tendsto (fun n => uApprox u n) atTop (𝓝 u) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hinv : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ => ((2 * n : ℕ) : ℝ)⁻¹) atTop (𝓝 0) := by
    have hfun : (fun n : ℕ => ((2 * n : ℕ) : ℝ)⁻¹) =
        fun n : ℕ => (1 / 2 : ℝ) * ((n : ℝ))⁻¹ := by
      funext n
      push_cast
      field_simp
    rw [hfun]
    simpa using hinv.const_mul (1 / 2 : ℝ)
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards with n
    exact dist_nonneg
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact dist_uApprox_le u hn

private lemma map_rerootCode_dirac_prod (u : I)
    (ν : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))) :
    ((diracProba u).prod ν).map
        (fun x : I × (C(I, ℝ) × C(I, ℝ)) => rerootCode x.1 x.2) =
      ν.map (rerootCode u) := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod]
  change Measure.map (fun x : I × (C(I, ℝ) × C(I, ℝ)) => rerootCode x.1 x.2)
      ((Measure.dirac u).prod (ν : Measure (C(I, ℝ) × C(I, ℝ)))) =
    Measure.map (rerootCode u) (ν : Measure (C(I, ℝ) × C(I, ℝ)))
  rw [Measure.dirac_prod, Measure.map_map]
  · rfl
  · exact continuous_rerootCode.measurable
  · exact (continuous_const.prodMk continuous_id).measurable

private lemma uniformLaw_map_shift_scaledCode (n k : ℕ) :
    (uniformLaw (IncrementTreeWithEdges n)).map
        (fun T : IncrementTreeWithEdges n => (IncrementTreeWithEdges.shift^[k] T).scaledCode) =
      scaledCodeLaw n := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map, scaledCodeLaw]
  change Measure.map ((IncrementTreeWithEdges.scaledCode (n := n)) ∘
      (IncrementTreeWithEdges.shift^[k])) ((uniformLaw (IncrementTreeWithEdges n)) : Measure _) =
    Measure.map (IncrementTreeWithEdges.scaledCode (n := n))
      ((uniformLaw (IncrementTreeWithEdges n)) : Measure _)
  rw [← Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  have hm : Measure.map (IncrementTreeWithEdges.shift^[k])
        ((uniformLaw (IncrementTreeWithEdges n)) : Measure (IncrementTreeWithEdges n)) =
      ((uniformLaw (IncrementTreeWithEdges n)) : Measure (IncrementTreeWithEdges n)) := by
    simpa only [ProbabilityMeasure.toMeasure_map] using
      congrArg ProbabilityMeasure.toMeasure (uniformLaw_map_iterate_shift n k)
  rw [hm]

private lemma scaledCodeLaw_map_reroot_grid (n : ℕ) (hn : 1 ≤ n) (u : I) :
    (scaledCodeLaw n).map (rerootCode (uApprox u n)) = scaledCodeLaw n := by
  have hcont : Continuous (rerootCode (uApprox u n)) :=
    continuous_rerootCode.comp (continuous_const.prodMk continuous_id)
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map, scaledCodeLaw]
  rw [Measure.map_map hcont.measurable Measurable.of_discrete]
  have hfun : rerootCode (uApprox u n) ∘ IncrementTreeWithEdges.scaledCode =
      fun T : IncrementTreeWithEdges n =>
        (IncrementTreeWithEdges.shift^[uGridIndex n u] T).scaledCode := by
    funext T
    exact IncrementTreeWithEdges.rerootCode_scaledCode T (uGridIndex_le n u) (mul_uApprox hn)
  rw [hfun]
  have h := congrArg ProbabilityMeasure.toMeasure
    (uniformLaw_map_shift_scaledCode n (uGridIndex n u))
  simpa only [ProbabilityMeasure.toMeasure_map, scaledCodeLaw] using h

/-- **Rerooting at a fixed time** preserves the limits of rescaled codes. -/
theorem IsScaledCodeLimit.map_rerootCode {μ : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))}
    (hμ : IsScaledCodeLimit μ) (u : I) : μ.map (rerootCode u) = μ := by
  obtain ⟨φ, hφ, hlim⟩ := hμ
  have huApprox : Tendsto (fun k => uApprox u (φ k)) atTop (𝓝 u) :=
    (tendsto_uApprox u).comp hφ.tendsto_atTop
  have hdirac : Tendsto (fun k => diracProba (uApprox u (φ k))) atTop (𝓝 (diracProba u)) :=
    (continuous_diracProba.tendsto u).comp huApprox
  have hpair : Tendsto (fun k => (diracProba (uApprox u (φ k)), scaledCodeLaw (φ k)))
      atTop (𝓝 (diracProba u, μ)) := by
    simpa only [nhds_prod_eq] using hdirac.prodMk hlim
  have hprod : Tendsto (fun k => (diracProba (uApprox u (φ k))).prod (scaledCodeLaw (φ k)))
      atTop (𝓝 ((diracProba u).prod μ)) :=
    (ProbabilityMeasure.continuous_prod.tendsto (diracProba u, μ)).comp hpair
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    hprod continuous_rerootCode
  rw [map_rerootCode_dirac_prod u μ] at hmap
  have hmap' : Tendsto (fun k => (scaledCodeLaw (φ k)).map (rerootCode (uApprox u (φ k))))
      atTop (𝓝 (μ.map (rerootCode u))) := by
    refine hmap.congr' ?_
    filter_upwards with k
    exact map_rerootCode_dirac_prod (uApprox u (φ k)) (scaledCodeLaw (φ k))
  have hev : ∀ᶠ k in atTop, (scaledCodeLaw (φ k)).map (rerootCode (uApprox u (φ k))) =
      scaledCodeLaw (φ k) := by
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop 1)] with k hk
    exact scaledCodeLaw_map_reroot_grid (φ k) hk u
  have hlim' : Tendsto (fun k => (scaledCodeLaw (φ k)).map (rerootCode (uApprox u (φ k))))
      atTop (𝓝 μ) := hlim.congr' (hev.mono fun k hk => hk.symm)
  exact tendsto_nhds_unique hmap' hlim'

/-- **Rerooting at a fixed time** preserves the limits of rescaled codes: the distances in the tree
to the point visited at the time `u` and the labels relative to this point, read along the contour
from the time `u`, have the same law as the contour and the labels. -/
theorem IsScaledCodeLimit.exists_map_reroot_eq
    {μ : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))} (hμ : IsScaledCodeLimit μ) (u : I) :
    ∃ ψ : C(I, ℝ) × C(I, ℝ) → C(I, ℝ) × C(I, ℝ), Measurable ψ ∧ μ.map ψ = μ ∧
      ∀ᵐ p ∂(μ : Measure (C(I, ℝ) × C(I, ℝ))), ∀ s,
        (ψ p).1 s = codingDist p.1 u (circularShift u s) ∧
        (ψ p).2 s = p.2 (circularShift u s) - p.2 u := by
  refine ⟨rerootCode u, ?_, hμ.map_rerootCode u, ?_⟩
  · exact (continuous_rerootCode.comp (continuous_const.prodMk continuous_id)).measurable
  · filter_upwards [hμ.ae_mem_codeBase] with p hp s
    exact ⟨rerootCode_fst_apply hp u s, rerootCode_snd_apply hp u s⟩

end BrownianMap

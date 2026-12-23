/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Geometry.PseudometricCode
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Comparison of ordered random laws

Almost sure ordering and equality of suitable pushforward laws imply almost sure equality.
-/

@[expose] public section

open MeasureTheory
open scoped unitInterval

namespace BrownianMap

/-- Two real random variables, almost surely ordered and with the same law, are almost surely
equal. -/
theorem ae_eq_of_ae_le_of_map_eq_real {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hle : ∀ᵐ ω ∂P, X ω ≤ Y ω) (h : P.map X = P.map Y) :
    ∀ᵐ ω ∂P, X ω = Y ω := by
  have hIic (q : ℚ) : ∀ᵐ ω ∂P, X ω ≤ (q : ℝ) → Y ω ≤ (q : ℝ) := by
    have hsub : Y ⁻¹' Set.Iic (q : ℝ) ≤ᵐ[P] X ⁻¹' Set.Iic (q : ℝ) := by
      filter_upwards [hle] with ω hω
      intro hYq
      exact hω.trans hYq
    have hmeasure : P (X ⁻¹' Set.Iic (q : ℝ)) = P (Y ⁻¹' Set.Iic (q : ℝ)) := by
      rw [← Measure.map_apply hX measurableSet_Iic,
        ← Measure.map_apply hY measurableSet_Iic, h]
    have hsets := ae_eq_of_ae_subset_of_measure_ge hsub hmeasure.le
      (hY measurableSet_Iic).nullMeasurableSet (measure_ne_top P _)
    exact hsets.symm.le
  have hq : ∀ᵐ ω ∂P, ∀ q : ℚ, X ω ≤ (q : ℝ) → Y ω ≤ (q : ℝ) :=
    ae_all_iff.2 hIic
  filter_upwards [hle, hq] with ω hleω hqω
  apply le_antisymm hleω
  by_contra! hlt
  obtain ⟨q, hXq, hqY⟩ := exists_rat_btwn hlt
  exact (not_le_of_gt hqY) (hqω q hXq.le)

/-- Two random continuous functions, almost surely ordered and with the same law at an independent
random point whose law charges all open sets, are almost surely equal. -/
theorem ae_eq_of_ae_le_of_map_eval_eq {E : Type*} [TopologicalSpace E] [CompactSpace E]
    [SecondCountableTopology E] [T2Space E] [MeasurableSpace E] [BorelSpace E]
    {ν : Measure E} [IsProbabilityMeasure ν] [ν.IsOpenPosMeasure]
    {μ : Measure (C(E, ℝ) × C(E, ℝ))} [IsProbabilityMeasure μ]
    (hle : ∀ᵐ p ∂μ, ∀ q, p.1 q ≤ p.2 q)
    (h : (μ.prod ν).map (fun x => x.1.1 x.2) = (μ.prod ν).map (fun x => x.1.2 x.2)) :
    ∀ᵐ p ∂μ, p.1 = p.2 := by
  have hX : Measurable (fun x : (C(E, ℝ) × C(E, ℝ)) × E => x.1.1 x.2) :=
    (continuous_fst.fst.eval continuous_snd).measurable
  have hY : Measurable (fun x : (C(E, ℝ) × C(E, ℝ)) × E => x.1.2 x.2) :=
    (continuous_fst.snd.eval continuous_snd).measurable
  have hle' : ∀ᵐ x ∂μ.prod ν, x.1.1 x.2 ≤ x.1.2 x.2 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hle] with x hx
    exact hx x.2
  have hae := ae_eq_of_ae_le_of_map_eq_real hX hY hle' h
  filter_upwards [Measure.ae_ae_of_ae_prod hae] with p hp
  apply ContinuousMap.ext
  intro q
  exact congrFun ((p.1.continuous.ae_eq_iff_eq ν p.2.continuous).mp hp) q

end BrownianMap

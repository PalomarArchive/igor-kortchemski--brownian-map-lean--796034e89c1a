/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import BrownianMap.Identification.ComparisonLaws

/-!
# Equality of ordered random functions

Two random continuous functions on the unit square, one at most the other, are almost surely equal
if their values at an independent uniform point have the same law.
-/

@[expose] public section

open MeasureTheory Set
open scoped unitInterval

namespace BrownianMap

/-- A random variable and an independent point form an almost everywhere measurable random variable
on the product space. -/
theorem aemeasurable_prodMk_fst_snd {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] {P : Measure Ω} {ν : Measure Y} {G : Ω → X}
    (hG : AEMeasurable G P) : AEMeasurable (fun x : Ω × Y => (G x.1, x.2)) (P.prod ν) :=
  hG.comp_fst.prodMk measurable_snd.aemeasurable

/-- The joint law of a random variable and of an independent point is the product of their laws. -/
theorem map_prodMk_fst_snd {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] {P : Measure Ω} [SFinite P] {ν : Measure Y} [SFinite ν] {G : Ω → X}
    (hG : AEMeasurable G P) :
    (P.prod ν).map (fun x : Ω × Y => (G x.1, x.2)) = (P.map G).prod ν := by
  have h : (fun x : Ω × Y => (G x.1, x.2)) =ᵐ[P.prod ν] Prod.map (hG.mk G) id := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hG.ae_eq_mk] with x hx
    rw [hx]
    rfl
  have : SFinite (P.map (hG.mk G)) := inferInstance
  rw [Measure.map_congr h, Measure.map_congr hG.ae_eq_mk,
    ← Measure.map_prod_map _ _ hG.measurable_mk measurable_id, Measure.map_id]

/-- Let `D ≤ D'` be random continuous functions on the unit square. If their values at an
independent uniform point have the same law, then `D = D'` almost surely. -/
theorem ae_eq_of_ae_le_of_map_prod_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {D D' : Ω → C(I × I, ℝ)} (hD : AEMeasurable D P)
    (hD' : AEMeasurable D' P) (hle : ∀ᵐ ω ∂P, ∀ x, D ω x ≤ D' ω x)
    (h : (P.prod (volume : Measure (I × I))).map (fun x => D x.1 x.2) =
      (P.prod (volume : Measure (I × I))).map (fun x => D' x.1 x.2)) :
    ∀ᵐ ω ∂P, D ω = D' ω := by
  have hG : AEMeasurable (fun ω => (D ω, D' ω)) P := hD.prodMk hD'
  have hev (i : C(I × I, ℝ) × C(I × I, ℝ) → C(I × I, ℝ)) (hi : Measurable i) :
      (P.prod (volume : Measure (I × I))).map (fun x => i (D x.1, D' x.1) x.2) =
        ((P.map fun ω => (D ω, D' ω)).prod (volume : Measure (I × I))).map
          fun x => i x.1 x.2 := by
    rw [← map_prodMk_fst_snd hG, AEMeasurable.map_map_of_aemeasurable _
      (aemeasurable_prodMk_fst_snd hG)]
    · rfl
    · exact ((continuous_eval (F := C(I × I, ℝ))).measurable.comp
        ((hi.comp measurable_fst).prodMk measurable_snd)).aemeasurable
  have := isOpenPosMeasure_volume_unitInterval
  refine ae_of_ae_map hG (p := fun p => p.1 = p.2)
    (ae_eq_of_ae_le_of_map_eval_eq (ν := (volume : Measure (I × I))) ?_ ?_)
  · rw [ae_map_iff hG]
    · exact hle
    · simp only [ofPred_forall]
      exact (isClosed_iInter fun q => isClosed_le
        ((continuous_eval_const q).comp continuous_fst)
        ((continuous_eval_const q).comp continuous_snd)).measurableSet
  · rw [← hev Prod.fst measurable_fst, ← hev Prod.snd measurable_snd]
    exact h

end BrownianMap

/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Uniform

/-!
# The uniform law on a finite nonempty type
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace BrownianMap

/-- The uniform probability measure on a finite nonempty type. -/
noncomputable def uniformLaw (α : Type*) [Finite α] [Nonempty α] [MeasurableSpace α] :
    ProbabilityMeasure α :=
  letI := Fintype.ofFinite α
  ⟨Measure.uniformOfFinset (Finset.univ : Finset α), ⟨by
    rw [Measure.uniformOfFinset, Measure.finsetSum_apply]
    simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one, Finset.sum_const,
      nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by simp) (ENNReal.natCast_ne_top _)⟩⟩

/-- The integral for the uniform law is the mean of the values. -/
theorem lintegral_uniformLaw {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (F : α → ℝ≥0∞) :
    ∫⁻ a, F a ∂(uniformLaw α : Measure α) = (∑ a, F a) / Fintype.card α := by
  have h (a : α) : (uniformLaw α : Measure α) {a} = (Fintype.card α : ℝ≥0∞)⁻¹ := by
    have hF : Fintype.ofFinite α = ‹Fintype α› := Subsingleton.elim _ _
    change @Measure.uniformOfFinset α _ (@Finset.univ α (Fintype.ofFinite α)) {a} = _
    rw [hF, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ a), Finset.card_univ]
  rw [lintegral_fintype, ENNReal.div_eq_inv_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [h, mul_comm]

/-- An equivalence transports the uniform law. -/
theorem uniformLaw_map_equiv {α β : Type*} [Finite α] [Nonempty α] [MeasurableSpace α] [Finite β]
    [Nonempty β] [MeasurableSpace β] (e : α ≃ β) (he : Measurable e) :
    (uniformLaw α).map e = uniformLaw β := by
  let _ := Fintype.ofFinite α
  let _ := Fintype.ofFinite β
  apply Subtype.ext
  change (Measure.uniformOfFinset (Finset.univ : Finset α)).map e =
    Measure.uniformOfFinset (Finset.univ : Finset β)
  rw [Measure.uniformOfFinset, Measure.map_finset_sum he.aemeasurable, Measure.uniformOfFinset]
  refine Fintype.sum_equiv e _ _ fun a => ?_
  rw [Measure.map_smul _ he.aemeasurable, Measure.map_dirac' he, Finset.card_univ, Finset.card_univ,
    Fintype.card_congr e]

end BrownianMap

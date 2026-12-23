/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Geometry.ChainDistance
public import BrownianMap.Geometry.PseudometricCode
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Measurability of the chain pseudometric in its two codes

The cost of the best chain with a fixed number of links is a lower semicontinuous function of the
two codes and of the end times: a link cost is, since free links form a closed condition, and the
infimum over an intermediate time in a compact interval preserves lower semicontinuity. The chain
pseudometric is a countable infimum of these costs, so it is a Borel function of the two codes.
-/

@[expose] public section

open Set Function Filter Topology MeasureTheory BGW.ContinuumTrees.Coding
open scoped unitInterval

namespace BrownianMap

private theorem intervalMin_le_add (g g' : C(I, ℝ)) (s t : I) :
    intervalMin g s t ≤ intervalMin g' s t + dist g g' := by
  obtain ⟨r, hr, h⟩ := exists_intervalMin g' s t
  have h₁ := intervalMin_le g s t hr
  have h₂ := ContinuousMap.dist_apply_le_dist (f := g) (g := g') r
  rw [Real.dist_eq] at h₂
  have h₃ := (abs_le.1 h₂).2
  rw [h]
  linarith

theorem abs_codingDist_sub_le (g g' : C(I, ℝ)) (s t : I) :
    |codingDist g s t - codingDist g' s t| ≤ 4 * dist g g' := by
  have h₁ := intervalMin_le_add g g' s t
  have h₂ := dist_comm g g' ▸ intervalMin_le_add g' g s t
  have h₃ := abs_le.1 (Real.dist_eq _ _ ▸ ContinuousMap.dist_apply_le_dist (f := g) (g := g') s)
  have h₄ := abs_le.1 (Real.dist_eq _ _ ▸ ContinuousMap.dist_apply_le_dist (f := g) (g := g') t)
  simp only [codingDist, abs_le]
  constructor <;> linarith

private theorem continuous_of_four_lipschitz {f : C(I, ℝ) → I → I → ℝ}
    (hc : ∀ g, Continuous fun p : I × I => f g p.1 p.2)
    (hl : ∀ g g' s t, |f g s t - f g' s t| ≤ 4 * dist g g') :
    Continuous fun p : C(I, ℝ) × I × I => f p.1 p.2.1 p.2.2 :=
  continuous_prod_of_continuous_lipschitzWith (fun p : C(I, ℝ) × I × I => f p.1 p.2.1 p.2.2) 4
    (fun g => hc g) fun p => LipschitzWith.of_dist_le_mul fun g g' => by
      simpa [Real.dist_eq] using hl g g' p.1 p.2

/-- The tree pseudodistance is jointly continuous in the code and the two times. -/
theorem continuous_codingDist_joint :
    Continuous fun p : C(I, ℝ) × I × I => codingDist p.1 p.2.1 p.2.2 :=
  continuous_of_four_lipschitz continuous_codingDist abs_codingDist_sub_le

/-- The cyclic label cost is jointly continuous in the labels and the two times. -/
theorem continuous_cyclicCost_joint :
    Continuous fun p : C(I, ℝ) × I × I => cyclicCost p.1 p.2.1 p.2.2 :=
  continuous_of_four_lipschitz continuous_cyclicCost abs_cyclicCost_sub_le

private abbrev Codes := (C(I, ℝ) × C(I, ℝ)) × I × I

private theorem lowerSemicontinuous_chainLink :
    LowerSemicontinuous fun p : Codes => chainLink p.1.1 p.1.2 p.2.1 p.2.2 := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro a
  have h₁ : IsClosed {p : Codes | codingDist p.1.1 p.2.1 p.2.2 = 0} :=
    isClosed_eq (continuous_codingDist_joint.comp
      (f := fun p : Codes => (p.1.1, p.2.1, p.2.2)) (by fun_prop)) continuous_const
  have h₂ : IsClosed {p : Codes | cyclicCost p.1.2 p.2.1 p.2.2 ≤ a} :=
    isClosed_le (continuous_cyclicCost_joint.comp
      (f := fun p : Codes => (p.1.2, p.2.1, p.2.2)) (by fun_prop)) continuous_const
  rcases lt_or_ge a 0 with ha | ha
  · convert isClosed_empty
    refine eq_empty_of_forall_notMem fun p hp => ?_
    exact absurd ((chainLink_nonneg _ _ _ _).trans hp) (not_le.2 ha)
  · convert h₁.union h₂ using 1
    ext p
    simp only [mem_preimage, mem_Iic, mem_union, chainLink]
    constructor
    · intro h
      by_cases h₀ : codingDist p.1.1 p.2.1 p.2.2 = 0
      · exact .inl h₀
      · exact .inr (by simpa [h₀] using h)
    · rintro (h | h)
      · simpa [show codingDist p.1.1 p.2.1 p.2.2 = 0 from h] using ha
      · split_ifs
        exacts [ha, h]

private theorem lowerSemicontinuous_iInf_compact {X K : Type*} [TopologicalSpace X]
    [TopologicalSpace K] [CompactSpace K] [Nonempty K] {f : X × K → ℝ}
    (hf : LowerSemicontinuous f) :
    LowerSemicontinuous fun x => ⨅ k, f (x, k) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro a
  have hx : ∀ x, LowerSemicontinuous fun k => f (x, k) := fun x =>
    hf.comp (Continuous.prodMk_right x)
  convert isClosedMap_fst_of_compactSpace _ (hf.isClosed_preimage a) using 1
  ext x
  simp only [mem_preimage, mem_Iic, mem_image, Prod.exists, exists_and_right, exists_eq_right]
  obtain ⟨k, -, hk⟩ :=
    ((hx x).lowerSemicontinuousOn univ).exists_isMinOn univ_nonempty isCompact_univ
  have hk' : ∀ k', f (x, k) ≤ f (x, k') := fun k' => hk (mem_univ k')
  constructor
  · exact fun h => ⟨k, (le_ciInf hk').trans h⟩
  · rintro ⟨k', h⟩
    exact (ciInf_le ⟨f (x, k), by rintro _ ⟨k', rfl⟩; exact hk' k'⟩ k').trans h

/-- The least cost of a chain with `n + 1` links. -/
private noncomputable def stepCost : ℕ → Codes → ℝ
  | 0, p => chainLink p.1.1 p.1.2 p.2.1 p.2.2
  | n + 1, p => ⨅ r : I, (chainLink p.1.1 p.1.2 p.2.1 r + stepCost n (p.1, r, p.2.2))

private theorem stepCost_nonneg (n : ℕ) (p : Codes) : 0 ≤ stepCost n p := by
  induction n generalizing p with
  | zero => exact chainLink_nonneg _ _ _ _
  | succ n ih => exact le_ciInf fun r => add_nonneg (chainLink_nonneg _ _ _ _) (ih _)

private theorem lowerSemicontinuous_stepCost (n : ℕ) : LowerSemicontinuous (stepCost n) := by
  induction n with
  | zero => exact lowerSemicontinuous_chainLink
  | succ n ih =>
    refine lowerSemicontinuous_iInf_compact (X := Codes) (K := I)
      (f := fun q => chainLink q.1.1.1 q.1.1.2 q.1.2.1 q.2 + stepCost n (q.1.1, q.2, q.1.2.2)) ?_
    exact (lowerSemicontinuous_chainLink.comp
      (g := fun q : Codes × I => ((q.1.1, q.1.2.1, q.2) : Codes)) (by fun_prop)).add
      (ih.comp (g := fun q : Codes × I => ((q.1.1, q.2, q.1.2.2) : Codes)) (by fun_prop))

private theorem dStar_eq_iInf_stepCost (e z : C(I, ℝ)) (s t : I) :
    dStar e z s t = ⨅ n, stepCost n ((e, z), s, t) := by
  have hb : ∀ s t, BddBelow (range fun n => stepCost n ((e, z), s, t)) := fun s t =>
    ⟨0, by rintro _ ⟨n, rfl⟩; exact stepCost_nonneg n _⟩
  refine le_antisymm (le_ciInf fun n => ?_)
    (le_ciInf fun l => (ciInf_le (hb s t) l.length).trans ?_)
  · induction n generalizing s with
    | zero => exact dStar_le_chainLink e z s t
    | succ n ih =>
      exact le_ciInf fun r => (dStar_triangle e z s r t).trans
        (add_le_add (dStar_le_chainLink e z s r) (ih r))
  · induction l generalizing s with
    | nil => simp [stepCost]
    | cons r l ih =>
      simp only [List.cons_append, List.zipWith_cons_cons, List.sum_cons, List.length_cons]
      refine (ciInf_le ⟨0, ?_⟩ r).trans (add_le_add_right (ih r) _)
      rintro _ ⟨r, rfl⟩
      exact add_nonneg (chainLink_nonneg _ _ _ _) (stepCost_nonneg _ _)

/-- The chain pseudometric is a Borel function of the two codes and of the two times. -/
theorem measurable_dStar_joint :
    Measurable fun p : (C(I, ℝ) × C(I, ℝ)) × I × I => dStar p.1.1 p.1.2 p.2.1 p.2.2 := by
  simp only [dStar_eq_iInf_stepCost]
  exact .iInf fun n => (lowerSemicontinuous_stepCost n).measurable

/-- The chain pseudometric, as a continuous pseudometric on the unit interval. -/
noncomputable def dStarCode (e z : C(I, ℝ)) : PseudometricCode :=
  ⟨⟨fun p => dStar e z p.1 p.2, continuous_dStar e z⟩, dStar_self e z, dStar_comm e z,
    dStar_triangle e z⟩

@[simp] theorem dStarCode_apply (e z : C(I, ℝ)) (s t : I) :
    (dStarCode e z).1 (s, t) = dStar e z s t :=
  rfl

theorem measurable_dStarCode : Measurable fun p : C(I, ℝ) × C(I, ℝ) => dStarCode p.1 p.2 :=
  Measurable.subtype_mk <| ContinuousMap.measurable_iff_eval.2 fun _ =>
    measurable_dStar_joint.comp (measurable_id.prodMk measurable_const)

end BrownianMap

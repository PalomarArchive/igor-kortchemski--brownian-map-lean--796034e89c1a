/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Quadrangulations.LabelledTree
public import BrownianMap.Snake.Law
public import BrownianMap.Limits.TripleLaw
public import BrownianMap.Identification.ChainLimit
public import BrownianMap.Identification.SphereLimit
public import BrownianMap.Limits.LargestDistance
import BrownianMap.Quadrangulations.TreeCoding
import BrownianMap.Snake.LabelledExcursion

/-!
# The limits of uniform labelled trees, proofs

Uniform labelled trees and uniform trees with increments have the same law of the rescaled contour,
labels and distances. We transfer to the first the limits of the second. In each limit the distance
is the chain pseudometric `dStar` of the contour and the labels.
-/

@[expose] public section

open MeasureTheory Filter Topology BGW.ContinuumTrees.Coding
open scoped unitInterval

namespace BrownianMap

/-- The rescaled contour, labels and distances of uniform labelled trees converge in law along a
subsequence of any sequence of sizes that tends to infinity. -/
theorem exists_tendsto_codingTripleLaw_comp {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)),
      Tendsto (fun k => codingTripleLaw (φ (ψ k))) atTop (𝓝 π) := by
  obtain ⟨ψ, hψ, π, -, h⟩ := exists_isScaledTripleLimit hφ
  exact ⟨ψ, hψ, π, by simpa only [codingTripleLaw_eq_scaledTripleLaw] using h⟩

/-- A limit in law of the rescaled contour, labels and distances of uniform labelled trees is a
limit of those of uniform trees with increments. -/
theorem isScaledTripleLimit_of_tendsto_codingTripleLaw {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))}
    (h : Tendsto (fun k => codingTripleLaw (φ k)) atTop (𝓝 π)) : IsScaledTripleLimit π := by
  obtain ⟨χ, hχ, hφχ⟩ := strictMono_subseq_of_tendsto_atTop hφ
  exact ⟨φ ∘ χ, hφχ, by
    simpa only [codingTripleLaw_eq_scaledTripleLaw, Function.comp_def] using
      h.comp hχ.tendsto_atTop⟩

/-- The rescaled contour and labels of uniform labelled trees converge in law to the labelled
Brownian excursion. -/
theorem IsLabelledExcursionLaw.tendsto_codingTripleLaw_map
    {L : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))} (hL : IsLabelledExcursionLaw L) :
    Tendsto (fun n => (codingTripleLaw n).map fun x => (x.1, x.2.1)) atTop (𝓝 L) := by
  have hm : Measurable fun x : C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ) => (x.1, x.2.1) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have h (n : ℕ) : (codingTripleLaw n).map (fun x => (x.1, x.2.1)) = scaledCodeLaw n := by
    rw [codingTripleLaw_eq_scaledTripleLaw, scaledTripleLaw, scaledCodeLaw]
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map hm .of_discrete]
    rfl
  simpa only [h] using hL.tendsto_scaledCodeLaw

/-- **The limit distance is `D*`.** Almost surely, in a limit `(e, z, D)` of the rescaled contour,
labels and distances of uniform trees, `D` is the chain pseudometric of `e` and `z`. -/
theorem IsScaledTripleLimit.ae_forall_eq_dStar
    {π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))} (h : IsScaledTripleLimit π) :
    ∀ᵐ x ∂(π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))),
      ∀ s t : I, x.2.2 (s, t) = dStar x.1 x.2.1 s t := by
  filter_upwards [h.ae_forall_eq_of_isPseudoDist, h.ae_isLimitCode] with x hx hcode s t
  exact (hx (dStar x.1 x.2.1) (isPseudoDist_dStar _ _) hcode.le_dStar
    (fun _ _ hst => dStar_eq_zero_of_codingDist hst _)
    (fun _ _ _ hst ha => dStar_le_add_sub _ _ hst ha) s t).symm

/-- The two-point law of the chain pseudometric, for random variables on any probability space. -/
theorem IsLabelledExcursionLaw.map_dStar_eq_of_map_eq
    {L : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))} (hL : IsLabelledExcursionLaw L)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {e z : Ω → C(I, ℝ)} {u v : Ω → I}
    (hm : AEMeasurable (fun ω => ((e ω, z ω), u ω, v ω)) P)
    (h : P.map (fun ω => ((e ω, z ω), u ω, v ω)) =
      (L : Measure (C(I, ℝ) × C(I, ℝ))).prod (volume : Measure (I × I))) :
    P.map (fun ω => dStar (e ω) (z ω) (u ω) (v ω)) = P.map (fun ω => z ω (u ω) - ⨅ r, z ω r) := by
  have h₁ : Measurable fun x : (C(I, ℝ) × C(I, ℝ)) × I × I => dStar x.1.1 x.1.2 x.2.1 x.2.2 :=
    measurable_dStar_joint
  have h₂ : Measurable fun x : (C(I, ℝ) × C(I, ℝ)) × I × I => x.1.2 x.2.1 - ⨅ r, x.1.2 r :=
    ((continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk
      (continuous_fst.comp continuous_snd))).sub
        (continuous_iInf_eval_code.comp (continuous_snd.comp continuous_fst))).measurable
  have key := hL.map_dStar_eq fun _ hπ => hπ.ae_forall_eq_dStar
  rw [← h, AEMeasurable.map_map_of_aemeasurable h₁.aemeasurable hm,
    AEMeasurable.map_map_of_aemeasurable h₂.aemeasurable hm] at key
  exact key

/-- The rescaled contour, labels and distances of uniform labelled trees converge in law, with limit
distance the chain pseudometric. -/
theorem IsLabelledExcursionLaw.tendsto_codingTripleLaw_dStarCode
    {L : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))} (hL : IsLabelledExcursionLaw L) :
    Tendsto codingTripleLaw atTop (𝓝 (L.map fun p => (p.1, p.2, (dStarCode p.1 p.2).1))) := by
  rw [funext codingTripleLaw_eq_scaledTripleLaw]
  exact hL.tendsto_scaledTripleLaw fun _ h => h.ae_forall_eq_dStar

end BrownianMap

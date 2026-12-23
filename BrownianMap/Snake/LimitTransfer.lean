/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Snake.ScaledCode

/-!
# From uniform trees to the limits of their rescaled codes

A set of codes has measure at most `c` for a limit of rescaled codes as soon as each of its elements
has a neighbourhood in which, for `n` large, only trees with `n` edges of an event of probability at
most `c` have their code.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped unitInterval ENNReal

namespace BrownianMap

/-- **Transfer to the limits of rescaled codes.** Let `B n` be an event of probability at most `c`
for a uniform tree with `n` edges, for `n` large. If each element of `A` has a neighbourhood such
that, for `n` large, all trees with `n` edges whose rescaled code belongs to it are in `B n`, then
`A` has measure at most `c` for each limit of rescaled codes. -/
theorem IsScaledCodeLimit.measure_le {μ : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))}
    (hμ : IsScaledCodeLimit μ) {A : Set (C(I, ℝ) × C(I, ℝ))}
    {B : ∀ n, Set (IncrementTreeWithEdges n)} {c : ℝ≥0∞}
    (hB : ∀ᶠ n in atTop, (uniformLaw (IncrementTreeWithEdges n) : Measure _) (B n) ≤ c)
    (hA : ∀ p ∈ A, ∃ U ∈ 𝓝 p, ∀ᶠ n in atTop, ∀ T : IncrementTreeWithEdges n,
      T.scaledCode ∈ U → T ∈ B n) :
    (μ : Measure (C(I, ℝ) × C(I, ℝ))) A ≤ c := by
  obtain ⟨φ, hφ, hlim⟩ := hμ
  let V (N : ℕ) : Set (C(I, ℝ) × C(I, ℝ)) :=
    ⋃₀ {U | IsOpen U ∧ ∀ n, N ≤ n → ∀ T : IncrementTreeWithEdges n, T.scaledCode ∈ U → T ∈ B n}
  have hopen (N : ℕ) : IsOpen (V N) := isOpen_sUnion fun U hU => hU.1
  have hmono : Monotone V := fun N N' h =>
    sUnion_subset_sUnion fun U hU => ⟨hU.1, fun n hn => hU.2 n (h.trans hn)⟩
  have hsub : A ⊆ ⋃ N, V N := by
    intro p hp
    obtain ⟨U, hU, h⟩ := hA p hp
    obtain ⟨N, hN⟩ := eventually_atTop.1 h
    exact mem_iUnion.2 ⟨N, interior U,
      ⟨isOpen_interior, fun n hn T hT => hN n hn T (interior_subset hT)⟩,
      mem_interior_iff_mem_nhds.2 hU⟩
  have hV (N : ℕ) : (μ : Measure (C(I, ℝ) × C(I, ℝ))) (V N) ≤ c := by
    refine (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim (hopen N)).trans ?_
    rw [← liminf_const (f := (atTop : Filter ℕ)) c]
    refine liminf_le_liminf ?_
    filter_upwards [hφ.tendsto_atTop.eventually hB, hφ.tendsto_atTop.eventually_ge_atTop N]
      with k hk hN
    rw [scaledCodeLaw, ProbabilityMeasure.toMeasure_map,
      Measure.map_apply .of_discrete (hopen N).measurableSet]
    refine (measure_mono fun T hT => ?_).trans hk
    obtain ⟨U, hU, hTU⟩ := hT
    exact hU.2 _ hN T hTU
  calc (μ : Measure (C(I, ℝ) × C(I, ℝ))) A
      ≤ (μ : Measure (C(I, ℝ) × C(I, ℝ))) (⋃ N, V N) := measure_mono hsub
    _ = ⨆ N, (μ : Measure (C(I, ℝ) × C(I, ℝ))) (V N) := hmono.measure_iUnion
    _ ≤ c := iSup_le hV

end BrownianMap

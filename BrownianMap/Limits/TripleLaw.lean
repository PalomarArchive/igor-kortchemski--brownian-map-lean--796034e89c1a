/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Quadrangulations.CornerTable
public import BrownianMap.Limits.DistanceCompactness
public import BrownianMap.Snake.LabelConvergence
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Topology.Sequences
public import Mathlib.Order.Filter.AtTopBot.Finite
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Order.LiminfLimsup

/-!
# The joint law of the contour, the labels and the distances of a uniform tree

The rescaled contour, labels and distances of a uniform tree with `n` edges form a triple of
continuous functions. We show that their laws are tight, hence have subsequential limits; that a
limit almost surely comes from trees whose sizes tend to infinity and is a limit of distance
tables; and that events of bounded probability transfer to the limits.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped unitInterval ENNReal

namespace BrownianMap

/-- The rescaled contour, labels and distances of a tree. -/
noncomputable def IncrementTreeWithEdges.scaledTriple {n : ℕ} (T : IncrementTreeWithEdges n) :
    C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ) :=
  (T.scaledContour, T.scaledLabels, T.scaledDist)

/-- The law of the rescaled contour, labels and distances of a uniform tree with `n` edges and
increments. -/
noncomputable def scaledTripleLaw (n : ℕ) :
    ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)) :=
  (uniformLaw (IncrementTreeWithEdges n)).map IncrementTreeWithEdges.scaledTriple

/-- The measure `π` is the limit of the laws of the rescaled contour, labels and distances of
uniform trees, along a sequence of sizes. -/
def IsScaledTripleLimit
    (π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))) : Prop :=
  ∃ φ : ℕ → ℕ, StrictMono φ ∧
    Tendsto (fun k => scaledTripleLaw (φ k)) atTop (𝓝 π)

private lemma isTightMeasureSet_range_scaledTripleLaw :
    IsTightMeasureSet (Set.range fun n =>
      (scaledTripleLaw n : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)))) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨K₁, hK₁, hK₁le⟩ :=
    (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
      isTightMeasureSet_range_scaledCodeLaw) ε hε
  let L : Set C(I, ℝ) := Prod.snd '' K₁
  have hL : IsCompact L := hK₁.image continuous_snd
  obtain ⟨K', hK', hK'prop⟩ := exists_isCompact_interpolate₂_mem hL
  let ι : (C(I, ℝ) × C(I, ℝ)) × C(I × I, ℝ) →
      C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ) :=
    fun p => (p.1.1, p.1.2, p.2)
  have hι : Continuous ι :=
    (continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  let K : Set (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)) := ι '' (K₁ ×ˢ K')
  have hK : IsCompact K := (hK₁.prod hK').image hι
  refine ⟨K, hK, fun μ hμ => ?_⟩
  obtain ⟨n, rfl⟩ := hμ
  have hmap_le : (scaledTripleLaw n : Measure _) Kᶜ ≤
      (scaledCodeLaw n : Measure _) K₁ᶜ := by
    have hmeasTriple : Measurable (fun T : IncrementTreeWithEdges n => T.scaledTriple) :=
      .of_discrete
    have hmeasCode : Measurable (fun T : IncrementTreeWithEdges n => T.scaledCode) :=
      .of_discrete
    rw [scaledTripleLaw, scaledCodeLaw, ProbabilityMeasure.toMeasure_map,
      ProbabilityMeasure.toMeasure_map,
      Measure.map_apply hmeasTriple hK.isClosed.measurableSet.compl,
      Measure.map_apply hmeasCode hK₁.isClosed.measurableSet.compl]
    refine measure_mono fun T hT => ?_
    intro hcode
    apply hT
    let H : ℕ → ℕ := fun i => (T.1.contourHeights 0).getD i 0
    let ℓ : ℕ → ℤ := fun i => (T.1.contourLabels 0).getD i 0
    let d : ℕ → ℕ → ℕ := fun i j => T.1.mapDist i j
    have htab : IsDistanceTable (2 * n) H ℓ d := by
      simpa [H, ℓ, d, T.2] using T.1.isDistanceTable
    have hlab : distanceScale n • interpolate (2 * n) (fun i => (ℓ i : ℝ)) ∈ L := by
      refine ⟨T.scaledCode, hcode, ?_⟩
      simp [IncrementTreeWithEdges.scaledCode, IncrementTreeWithEdges.scaledLabels,
        distanceScale, ℓ]
    have hdist : distanceScale n • interpolate₂ (2 * n) (fun i j => (d i j : ℝ)) ∈ K' :=
      hK'prop n H ℓ d htab hlab
    have hd : T.scaledDist ∈ K' := by
      simpa [IncrementTreeWithEdges.scaledDist, distanceScale, d] using hdist
    refine ⟨(T.scaledCode, T.scaledDist), ⟨hcode, hd⟩, ?_⟩
    rfl
  exact hmap_le.trans (hK₁le (scaledCodeLaw n) ⟨n, rfl⟩)

private lemma exists_strictMono_forall_of_frequently_atTop
    {P : ℕ → ℕ → Prop} (hP : ∀ m, ∃ᶠ k in atTop, P m k) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ m, P m (k m) := by
  have hge : ∀ m N, ∃ k, N ≤ k ∧ P m k := fun m N =>
    (Filter.frequently_atTop.1 (hP m)) N
  let k : ℕ → ℕ := fun m => Nat.rec (motive := fun _ => ℕ)
    (Classical.choose (hge 0 0))
    (fun m prev => Classical.choose (hge (m + 1) (prev + 1))) m
  have hk_succ (m : ℕ) :
      k (m + 1) = Classical.choose (hge (m + 1) (k m + 1)) := rfl
  have hk_lt (m : ℕ) : k m < k (m + 1) := by
    rw [hk_succ]
    exact Nat.lt_of_succ_le (Classical.choose_spec (hge (m + 1) (k m + 1))).1
  have hk_spec (m : ℕ) : P m (k m) := by
    cases m with
    | zero => exact (Classical.choose_spec (hge 0 0)).2
    | succ m => rw [hk_succ]; exact (Classical.choose_spec (hge (m + 1) (k m + 1))).2
  exact ⟨k, strictMono_nat_of_lt_succ hk_lt, hk_spec⟩

private lemma scaledTripleLaw_map_code (n : ℕ) :
    (scaledTripleLaw n).map
      (fun x : C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ) => (x.1, x.2.1)) = scaledCodeLaw n := by
  have hmeas : Measurable
      (fun x : C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ) => (x.1, x.2.1)) := by
    exact measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hdiscrete : Measurable (fun T : IncrementTreeWithEdges n => T.scaledTriple) :=
    .of_discrete
  rw [scaledTripleLaw, scaledCodeLaw]
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map hmeas hdiscrete]
  rfl

/-- **Subsequential limits.** Along every sequence of sizes that tends to infinity, the laws of the
rescaled contour, labels and distances have a limit along a subsequence. -/
theorem exists_isScaledTripleLimit {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ π, IsScaledTripleLimit π ∧
      Tendsto (fun k => scaledTripleLaw (φ (ψ k))) atTop (𝓝 π) := by
  obtain ⟨χ, hχ, hφχ⟩ := Filter.strictMono_subseq_of_tendsto_atTop hφ
  let S : Set (ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))) :=
    Set.range fun k => scaledTripleLaw (φ (χ k))
  have htight : IsTightMeasureSet
      {((ν : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))) :
          Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))) | ν ∈ S} := by
    refine isTightMeasureSet_range_scaledTripleLaw.subset ?_
    rintro μ ⟨ν, hνS, rfl⟩
    obtain ⟨k, rfl⟩ := hνS
    exact ⟨φ (χ k), rfl⟩
  have hcomp : IsCompact (closure S) := isCompact_closure_of_isTightMeasureSet htight
  obtain ⟨π, _, ψ, hψ, hlim⟩ := hcomp.tendsto_subseq
    (fun k => subset_closure (Set.mem_range.mpr ⟨k, rfl⟩))
  refine ⟨χ ∘ ψ, hχ.comp hψ, π, ⟨φ ∘ (χ ∘ ψ), hφχ.comp hψ, ?_⟩, ?_⟩
  · simpa [Function.comp_def] using hlim
  · simpa [Function.comp_def] using hlim

namespace IsScaledTripleLimit

variable {π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))}

/-- The contour and the labels of a limit form a limit of rescaled codes. -/
theorem isScaledCodeLimit (h : IsScaledTripleLimit π) :
    IsScaledCodeLimit (π.map
      fun x : C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ) => (x.1, x.2.1)) := by
  obtain ⟨φ, hφ, hlim⟩ := h
  refine ⟨φ, hφ, ?_⟩
  have hcont : Continuous
      (fun x : C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ) => (x.1, x.2.1)) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim hcont
  simpa only [scaledTripleLaw_map_code] using hmap

/-- **Realization by trees.** Almost every element of a limit is the limit of the rescaled
contours, labels and distances of a sequence of trees whose sizes increase. -/
theorem ae_exists_tendsto (h : IsScaledTripleLimit π) :
    ∀ᵐ x ∂(π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))),
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ T : ∀ k, IncrementTreeWithEdges (φ k),
        Tendsto (fun k => (T k).scaledTriple) atTop (𝓝 x) := by
  obtain ⟨χ, hχ, hlim⟩ := h
  let μ : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)) := π
  have hsupp : ∀ᵐ x ∂μ, x ∈ μ.support := Measure.support_mem_ae
  refine hsupp.mono fun x hx => ?_
  let ball (m : ℕ) : Set (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)) :=
    Metric.ball x (1 / ((m : ℝ) + 1))
  have hball_pos (m : ℕ) : 0 < (π : Measure _) (ball m) :=
    (Measure.mem_support_iff_forall (μ := μ) x).1 hx _
      (Metric.ball_mem_nhds x (by positivity))
  let P : ℕ → ℕ → Prop := fun m k =>
    ∃ T : IncrementTreeWithEdges (χ k), T.scaledTriple ∈ ball m
  have hP (m : ℕ) : ∃ᶠ k in atTop, P m k := by
    have hUopen : IsOpen (ball m) := Metric.isOpen_ball
    have hport := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim hUopen
    have hlimpos : 0 < atTop.liminf fun k => (scaledTripleLaw (χ k) : Measure _) (ball m) :=
      lt_of_lt_of_le (hball_pos m) hport
    let f : ℕ → ℝ≥0∞ := fun k => (scaledTripleLaw (χ k) : Measure _) (ball m)
    have hcob : atTop.IsCoboundedUnder (· ≥ ·) f := ⟨⊤, fun _ _ => le_top⟩
    have hbdd : atTop.IsBoundedUnder (· ≥ ·) f :=
      ⟨0, Filter.Eventually.of_forall fun _ => zero_le⟩
    have hev_pos : ∀ᶠ k in atTop, 0 < f k :=
      (Filter.le_liminf_iff (x := atTop.liminf f) hcob hbdd).1 le_rfl 0 hlimpos
    refine hev_pos.frequently.mono fun k hk => ?_
    change 0 < (scaledTripleLaw (χ k) : Measure _) (ball m) at hk
    have hmeas : Measurable (fun T : IncrementTreeWithEdges (χ k) => T.scaledTriple) :=
      .of_discrete
    have hk_unif : 0 < (uniformLaw (IncrementTreeWithEdges (χ k)) : Measure _)
        ((fun T : IncrementTreeWithEdges (χ k) => T.scaledTriple) ⁻¹' ball m) := by
      rwa [scaledTripleLaw, ProbabilityMeasure.toMeasure_map,
        Measure.map_apply hmeas hUopen.measurableSet] at hk
    exact nonempty_of_measure_ne_zero hk_unif.ne'
  obtain ⟨k, hkmono, hPk⟩ :=
    exists_strictMono_forall_of_frequently_atTop (P := P) hP
  let ψ : ℕ → ℕ := χ ∘ k
  have hψ : StrictMono ψ := hχ.comp hkmono
  let T : ∀ m, IncrementTreeWithEdges (ψ m) := fun m => Classical.choose (hPk m)
  have hTball (m : ℕ) : (T m).scaledTriple ∈ ball m :=
    Classical.choose_spec (hPk m)
  refine ⟨ψ, hψ, T, ?_⟩
  have hbound : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hdist : Tendsto (fun m : ℕ => dist ((T m).scaledTriple) x) atTop (𝓝 0) :=
    squeeze_zero (fun m => dist_nonneg)
      (fun m => (Metric.mem_ball.mp (hTball m)).le) hbound
  exact tendsto_iff_dist_tendsto_zero.mpr hdist

/-- Almost every element of a limit is a uniform limit of distance tables. -/
theorem ae_isDistanceTableLimit (h : IsScaledTripleLimit π) :
    ∀ᵐ x ∂(π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))),
      IsDistanceTableLimit x.1 x.2.1 x.2.2 := by
  filter_upwards [h.ae_exists_tendsto] with x hx
  obtain ⟨φ, hφ, T, hT⟩ := hx
  rw [Prod.tendsto_iff] at hT
  obtain ⟨h1, hT2⟩ := hT
  rw [Prod.tendsto_iff] at hT2
  obtain ⟨h2, hD⟩ := hT2
  refine IncrementTreeWithEdges.isDistanceTableLimit hφ.tendsto_atTop T ?_ ?_
  · rw [Prod.tendsto_iff]
    exact ⟨by
      simpa [IncrementTreeWithEdges.scaledTriple, IncrementTreeWithEdges.scaledCode] using h1,
      by simpa [IncrementTreeWithEdges.scaledTriple, IncrementTreeWithEdges.scaledCode] using h2⟩
  · simpa [IncrementTreeWithEdges.scaledTriple] using hD

/-- **Transfer to the limits.** Let `B n` be an event of probability at most `c` for a uniform
tree with `n` edges, for `n` large. If each element of `A` has a neighbourhood such that, for `n`
large, all trees with `n` edges whose rescaled contour, labels and distances belong to it are in
`B n`, then `A` has measure at most `c` for each limit. -/
theorem measure_le (h : IsScaledTripleLimit π)
    {A : Set (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))}
    {B : ∀ n, Set (IncrementTreeWithEdges n)} {c : ℝ≥0∞}
    (hB : ∀ᶠ n in atTop, (uniformLaw (IncrementTreeWithEdges n) : Measure _) (B n) ≤ c)
    (hA : ∀ x ∈ A, ∃ U ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ T : IncrementTreeWithEdges n,
      T.scaledTriple ∈ U → T ∈ B n) :
    (π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))) A ≤ c := by
  obtain ⟨φ, hφ, hlim⟩ := h
  let V (N : ℕ) : Set (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)) :=
    ⋃₀ {U | IsOpen U ∧ ∀ n, N ≤ n → ∀ T : IncrementTreeWithEdges n,
      T.scaledTriple ∈ U → T ∈ B n}
  have hopen (N : ℕ) : IsOpen (V N) := isOpen_sUnion fun U hU => hU.1
  have hmono : Monotone V := fun N N' h =>
    sUnion_subset_sUnion fun U hU => ⟨hU.1, fun n hn => hU.2 n (h.trans hn)⟩
  have hsub : A ⊆ ⋃ N, V N := by
    intro x hx
    obtain ⟨U, hU, h⟩ := hA x hx
    obtain ⟨N, hN⟩ := eventually_atTop.1 h
    exact mem_iUnion.2 ⟨N, interior U,
      ⟨isOpen_interior, fun n hn T hT => hN n hn T (interior_subset hT)⟩,
      mem_interior_iff_mem_nhds.2 hU⟩
  have hV (N : ℕ) : (π : Measure _) (V N) ≤ c := by
    refine (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim (hopen N)).trans ?_
    rw [← liminf_const (f := (atTop : Filter ℕ)) c]
    refine liminf_le_liminf ?_
    filter_upwards [hφ.tendsto_atTop.eventually hB, hφ.tendsto_atTop.eventually_ge_atTop N]
      with k hk hN
    rw [scaledTripleLaw, ProbabilityMeasure.toMeasure_map,
      Measure.map_apply .of_discrete (hopen N).measurableSet]
    refine (measure_mono fun T hT => ?_).trans hk
    obtain ⟨U, hU, hTU⟩ := hT
    exact hU.2 _ hN T hTU
  calc (π : Measure _) A
      ≤ (π : Measure _) (⋃ N, V N) := measure_mono hsub
    _ = ⨆ N, (π : Measure _) (V N) := hmono.measure_iUnion
    _ ≤ c := iSup_le hV

end IsScaledTripleLimit

end BrownianMap

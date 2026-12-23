/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Topology.ClusterPt

/-!
# Limits of mixtures of a tight sequence of laws

This file proves the bound on the integral against a finite measure dominated by limits of
mixtures of a tight sequence of probability measures.
-/

@[expose] public section

open Filter MeasureTheory Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace BrownianMap

/-- A continuous finite nonnegative integral can be represented by a bounded continuous
nonnegative function. -/
private lemma exists_boundedContinuous_lintegral {X K : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [TopologicalSpace K] [MeasurableSpace K] (f : X →ᵇ ℝ≥0)
    (μ : K → Measure X) [∀ q, IsProbabilityMeasure (μ q)]
    (hcont : Continuous fun q : K => ∫⁻ x, f x ∂μ q) :
    ∃ F : K →ᵇ ℝ≥0, ∀ q, (F q : ℝ≥0∞) = ∫⁻ x, f x ∂μ q := by
  let h : K → ℝ≥0∞ := fun q => ∫⁻ x, f x ∂μ q
  let M : ℝ≥0 := nndist (0 : X →ᵇ ℝ≥0) f
  have h_le (q : K) : h q ≤ (M : ℝ≥0∞) := by
    calc h q ≤ ∫⁻ x, (M : ℝ≥0∞) ∂μ q := by
          apply lintegral_mono
          intro x
          exact ENNReal.coe_le_coe.mpr (BoundedContinuousFunction.apply_le_nndist_zero f x)
      _ = (M : ℝ≥0∞) := by simp
  have h_ne (q : K) : h q ≠ ∞ := ne_top_of_le_ne_top ENNReal.coe_ne_top (h_le q)
  have hcontNN : Continuous fun q : K => (h q).toNNReal :=
    ENNReal.continuousOn_toNNReal.comp_continuous hcont h_ne
  have hNN_le (q : K) : (h q).toNNReal ≤ M :=
    (ENNReal.toNNReal_le_toNNReal (h_ne q) (by simp)).mpr (h_le q)
  let g : K → ℝ≥0 := fun q => (h q).toNNReal
  have hg_le (q : K) : (g q : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast hNN_le q
  have hg0 (q : K) : (0 : ℝ) ≤ (g q : ℝ) := NNReal.coe_nonneg _
  let F : K →ᵇ ℝ≥0 :=
    BoundedContinuousFunction.mkOfBound ⟨g, hcontNN⟩ (M : ℝ) (by
      intro q q'
      rw [NNReal.dist_eq]
      simp only [ContinuousMap.coe_mk]
      exact abs_sub_le_iff.mpr
        ⟨by linarith [hg_le q, hg0 q'], by linarith [hg_le q', hg0 q]⟩)
  refine ⟨F, fun q => ?_⟩
  change (((g q : ℝ≥0)) : ℝ≥0∞) = h q
  exact ENNReal.coe_toNNReal (h_ne q)

/-- The nonzero-weight case of the mixture bound. -/
private theorem main_nonzero {X : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X]
    [BorelSpace X] {p : ℕ → ProbabilityMeasure X}
    (hp : IsTightMeasureSet (Set.range fun m => (p m : Measure X)))
    {w : ℕ → ℕ → ℝ≥0∞} (hw : ∀ m, Tendsto (fun k => w k m) atTop (𝓝 0))
    {W : ℝ≥0∞} (hW : W ≠ ∞) (hwW : ∀ k, ∑' m, w k m ≤ W) {Q : Measure X}
    [IsFiniteMeasure Q]
    (hQ : ∀ f : X →ᵇ ℝ≥0, ∫⁻ x, f x ∂Q ≤
      liminf (fun k => ∑' m, w k m * ∫⁻ x, f x ∂(p m : Measure X)) atTop)
    {g : X → ℝ≥0∞} (hg : Measurable g) {B : ℝ≥0∞}
    (hB : ∀ q : ProbabilityMeasure X, MapClusterPt q atTop p →
      ∫⁻ x, g x ∂(q : Measure X) ≤ B)
    (hW0 : W ≠ 0) : ∫⁻ x, g x ∂Q ≤ W * B := by
  have hp' : IsTightMeasureSet {((μ : ProbabilityMeasure X) : Measure X) |
      μ ∈ Set.range p} := by
    simpa [Set.range] using hp
  let S : Set (ProbabilityMeasure X) := Set.range p
  have hScomp : IsCompact (closure S) := isCompact_closure_of_isTightMeasureSet hp'
  let K := ↥(closure S)
  let nodeMeasurableSpaceK : MeasurableSpace K := borel K
  have nodeBorelSpaceK : BorelSpace K := ⟨rfl⟩
  have nodeCompactSpace : CompactSpace K := isCompact_iff_compactSpace.mp hScomp
  have nodeSeparableSpace : TopologicalSpace.SeparableSpace K :=
    hScomp.isSeparable.separableSpace
  let p' : ℕ → K := fun m => ⟨p m, subset_closure (Set.mem_range_self m)⟩
  let mix : ℕ → Measure K := fun k =>
    Measure.sum (fun m => w k m • Measure.dirac (p' m)) +
      (W - ∑' m, w k m) • Measure.dirac (p' k)
  have hmass : ∀ k, mix k Set.univ = W := by
    intro k
    have hsum : Measure.sum (fun m => w k m • Measure.dirac (p' m)) Set.univ =
        ∑' m, w k m := by
      rw [Measure.sum_apply _ MeasurableSet.univ]
      simp [Measure.smul_apply]
    dsimp only [mix]
    rw [Measure.add_apply, hsum, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
    exact add_tsub_cancel_of_le (hwW k)
  let mixProb : ℕ → ProbabilityMeasure K := fun k =>
    ⟨W⁻¹ • mix k, ⟨by
      rw [Measure.smul_apply, hmass k, smul_eq_mul]
      exact ENNReal.inv_mul_cancel hW0 hW⟩⟩
  have hmixInt (h : K → ℝ≥0∞) (hh : Measurable h) (k : ℕ) :
      ∫⁻ q, h q ∂(mixProb k : Measure K) =
        W⁻¹ * (∑' m, w k m * h (p' m) +
          (W - ∑' m, w k m) * h (p' k)) := by
    change ∫⁻ q, h q ∂(W⁻¹ • mix k) = _
    rw [lintegral_smul_measure]
    change W⁻¹ * ∫⁻ q, h q ∂mix k = _
    dsimp only [mix]
    rw [lintegral_add_measure, lintegral_sum_measure]
    simp only [lintegral_smul_measure, lintegral_dirac' _ hh, smul_eq_mul]
  have hcontF (f : X →ᵇ ℝ≥0) :
      Continuous fun q : K => ∫⁻ x, f x ∂(q.1 : Measure X) :=
    (ProbabilityMeasure.continuous_lintegral_boundedContinuousFunction f).comp
      continuous_subtype_val
  have hconvF (kseq : ℕ → ℕ) (ν : ProbabilityMeasure K)
      (hνlim : Tendsto (mixProb ∘ kseq) atTop (𝓝 ν)) (f : X →ᵇ ℝ≥0) :
      Tendsto (fun j => ∫⁻ q, ∫⁻ x, f x ∂(q.1 : Measure X) ∂(mixProb (kseq j) : Measure K))
        atTop (𝓝 (∫⁻ q, ∫⁻ x, f x ∂(q.1 : Measure X) ∂(ν : Measure K))) := by
    obtain ⟨Fbc, hFbc⟩ := exists_boundedContinuous_lintegral f
      (fun q : K => (q.1 : Measure X)) (hcontF f)
    have h := (ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp hνlim) Fbc
    simpa only [Function.comp_apply, hFbc] using h
  have hmeasF (F : Set X) (hF : IsClosed F) :
      Measurable fun q : K => (q.1 : Measure X) F := by
    apply ENNReal.measurable_of_tendsto (f := fun n q =>
      ∫⁻ x, hF.apprSeq n x ∂(q.1 : Measure X))
    · intro n
      exact ((ProbabilityMeasure.continuous_lintegral_boundedContinuousFunction
        (hF.apprSeq n)).comp continuous_subtype_val).measurable
    · exact tendsto_pi_nhds.mpr fun q =>
        HasOuterApproxClosed.tendsto_lintegral_apprSeq hF (q.1 : Measure X)
  have hval_meas : Measurable fun q : K => (q.1 : Measure X) := by
    apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      (S := {s : Set X | IsClosed s})
    · exact (BorelSpace.measurable_eq (α := X)).trans borel_eq_generateFrom_isClosed
    · exact isPiSystem_isClosed
    · intro F hF
      exact hmeasF F hF
  obtain ⟨ν, kseq, hkstrict, hνlim⟩ := CompactSpace.tendsto_subseq mixProb
  have hk_atTop : Tendsto kseq atTop atTop := hkstrict.tendsto_atTop
  have hIntX (f : X →ᵇ ℝ≥0) :
      ∫⁻ x, f x ∂Q ≤ W * ∫⁻ q, ∫⁻ x, f x ∂(q.1 : Measure X) ∂(ν : Measure K) := by
    let Ffun : K → ℝ≥0∞ := fun q => ∫⁻ x, f x ∂(q.1 : Measure X)
    have hsum_le_mix (k : ℕ) :
        ∑' m, w k m * ∫⁻ x, f x ∂(p m : Measure X) ≤
          W * ∫⁻ q, Ffun q ∂(mixProb k : Measure K) := by
      have h := hmixInt Ffun (hcontF f).measurable k
      rw [h]
      have hFp : ∀ m, Ffun (p' m) = ∫⁻ x, f x ∂(p m : Measure X) := fun _ => rfl
      simp_rw [hFp]
      rw [← mul_assoc, ENNReal.mul_inv_cancel hW0 hW, one_mul]
      exact le_add_right le_rfl
    have hliminf_le : liminf (fun k =>
          W * ∫⁻ q, Ffun q ∂(mixProb k : Measure K)) atTop ≤
        W * ∫⁻ q, Ffun q ∂(ν : Measure K) := by
      calc liminf (fun k => W * ∫⁻ q, Ffun q ∂(mixProb k : Measure K)) atTop
          ≤ liminf ((fun k => W * ∫⁻ q, Ffun q ∂(mixProb k : Measure K)) ∘ kseq) atTop := by
            exact Filter.Tendsto.liminf_le_liminf_comp hk_atTop
        _ = W * ∫⁻ q, Ffun q ∂(ν : Measure K) := by
            apply Filter.Tendsto.liminf_eq
            have hcontMul : Continuous fun x : ℝ≥0∞ => W * x :=
              ENNReal.continuous_const_mul hW
            exact (hcontMul.tendsto _).comp (hconvF kseq ν hνlim f)
    calc ∫⁻ x, f x ∂Q
        ≤ liminf (fun k => ∑' m, w k m * ∫⁻ x, f x ∂(p m : Measure X)) atTop := hQ f
      _ ≤ liminf (fun k => W * ∫⁻ q, Ffun q ∂(mixProb k : Measure K)) atTop := by
            refine Filter.liminf_le_liminf (Eventually.of_forall hsum_le_mix) ?_ ?_
            · exact ⟨0, Eventually.of_forall fun _ => by simp⟩
            · exact ⟨∞, fun a _ => le_top⟩
      _ ≤ W * ∫⁻ q, Ffun q ∂(ν : Measure K) := hliminf_le
  let gval : K → Measure X := fun q => (q.1 : Measure X)
  let Mmeasure : Measure X := (ν : Measure K).bind gval
  have nodeMProb : IsProbabilityMeasure Mmeasure :=
    isProbabilityMeasure_bind hval_meas.aemeasurable
      (Eventually.of_forall fun _ => inferInstance)
  have hIntM (f : X →ᵇ ℝ≥0) :
      ∫⁻ x, f x ∂Mmeasure = ∫⁻ q, ∫⁻ x, f x ∂(q.1 : Measure X) ∂(ν : Measure K) := by
    dsimp only [Mmeasure, gval]
    exact Measure.lintegral_bind (m := (ν : Measure K))
      (μ := fun q : K => (q.1 : Measure X)) (f := fun x : X => (f x : ℝ≥0∞))
      hval_meas.aemeasurable
      (ENNReal.continuous_coe.comp f.continuous).measurable.aemeasurable
  have hInt_bound (f : X →ᵇ ℝ≥0) :
      ∫⁻ x, f x ∂Q ≤ W * ∫⁻ x, f x ∂Mmeasure := by
    rw [hIntM]
    exact hIntX f
  have hclosed_bound (F : Set X) (hF : IsClosed F) :
      Q F ≤ W * Mmeasure F := by
    have hQlim := HasOuterApproxClosed.tendsto_lintegral_apprSeq hF Q
    have hMlim := HasOuterApproxClosed.tendsto_lintegral_apprSeq hF Mmeasure
    have hWlim : Tendsto (fun n => W * ∫⁻ x, hF.apprSeq n x ∂Mmeasure) atTop
        (𝓝 (W * Mmeasure F)) := by
      exact (ENNReal.continuous_const_mul hW).tendsto _ |>.comp hMlim
    exact le_of_tendsto_of_tendsto hQlim hWlim
      (Eventually.of_forall fun n => hInt_bound (hF.apprSeq n))
  have hmeas_bound (A : Set X) (hA : MeasurableSet A) : Q A ≤ W * Mmeasure A := by
    have hQeq := hA.measure_eq_iSup_isClosed_of_ne_top (μ := Q) (measure_ne_top Q A)
    rw [hQeq]
    refine iSup_le fun K => iSup_le fun hKA => iSup_le fun hKc => ?_
    calc Q K ≤ W * Mmeasure K := hclosed_bound K hKc
      _ ≤ W * Mmeasure A := by gcongr
  have hQ_le_WM : Q ≤ W • Mmeasure := by
    rw [Measure.le_iff]
    intro A hA
    simpa [Measure.smul_apply, smul_eq_mul] using hmeas_bound A hA
  have hQ_g_le : ∫⁻ x, g x ∂Q ≤ W * ∫⁻ x, g x ∂Mmeasure := by
    calc ∫⁻ x, g x ∂Q ≤ ∫⁻ x, g x ∂(W • Mmeasure) :=
          lintegral_mono' hQ_le_WM le_rfl
      _ = W * ∫⁻ x, g x ∂Mmeasure := by
          rw [lintegral_smul_measure, smul_eq_mul]
  let Fj : ℕ → Set K := fun j => closure {q : K | ∃ m, j ≤ m ∧ q = p' m}
  have hcluster_all {q : K} (hq : ∀ j, q ∈ Fj j) :
      MapClusterPt (q.1 : ProbabilityMeasure X) atTop p := by
    rw [mapClusterPt_iff_frequently]
    intro U hU
    rw [frequently_atTop]
    intro a
    have hV : {y : K | (y.1 : ProbabilityMeasure X) ∈ U} ∈ 𝓝 q :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds hU
    obtain ⟨y, hyV, hyS⟩ := mem_closure_iff_nhds.mp (hq a) _ hV
    rcases hyS with ⟨m, hma, rfl⟩
    exact ⟨m, hma, hyV⟩
  have hae_cluster : ∀ᵐ q ∂(ν : Measure K),
      MapClusterPt (q.1 : ProbabilityMeasure X) atTop p := by
    have hνFj : ∀ j, (ν : Measure K) (Fj j) = 1 := by
      intro j
      let U : Set K := (Fj j)ᶜ
      have hUopen : IsOpen U := isClosed_closure.isOpen_compl
      have hUmeas : MeasurableSet U := hUopen.measurableSet
      let hU : K → ℝ≥0∞ := U.indicator (fun _ => 1)
      have hU_meas : Measurable hU := measurable_const.indicator hUmeas
      have hUint : ∀ k, ∫⁻ q, hU q ∂(mixProb k : Measure K) =
          (mixProb k : Measure K) U := by
        intro k
        simp [hU, lintegral_indicator, hUmeas]
      have hcomp_bound (k : ℕ) (hk : j ≤ k) :
          (mixProb k : Measure K) U ≤
            W⁻¹ * ∑ m ∈ Finset.range j, w k m := by
        rw [← hUint k, hmixInt hU hU_meas k]
        have hzero_tail : hU (p' k) = 0 := by
          have hmem : p' k ∈ Fj j := subset_closure ⟨k, hk, rfl⟩
          simp [hU, U, hmem]
        have htsum_eq : (∑' m, w k m * hU (p' m)) =
            ∑ m ∈ Finset.range j, w k m * hU (p' m) := by
          apply tsum_eq_sum
          intro m hm
          rw [Finset.mem_range, not_lt] at hm
          have hmem : p' m ∈ Fj j := subset_closure ⟨m, hm, rfl⟩
          simp [hU, U, hmem]
        rw [htsum_eq, hzero_tail, mul_zero, add_zero]
        exact mul_le_mul_right (Finset.sum_le_sum fun m _ => by
          have hle : hU (p' m) ≤ 1 := by
            by_cases h : p' m ∈ U <;> simp [hU, h]
          calc w k m * hU (p' m) ≤ w k m * 1 := by gcongr
            _ = w k m := mul_one _) W⁻¹
      have hbound_tendsto : Tendsto (fun l =>
            W⁻¹ * ∑ m ∈ Finset.range j, w (kseq l) m) atTop (𝓝 0) := by
        have hsumtendsto : Tendsto (fun l => ∑ m ∈ Finset.range j, w (kseq l) m)
            atTop (𝓝 0) := by
          have h := tendsto_finsetSum (Finset.range j)
            (fun m _ => (hw m).comp hk_atTop)
          simpa using h
        have hcontMul : Continuous fun x : ℝ≥0∞ => W⁻¹ * x :=
          ENNReal.continuous_const_mul (ENNReal.inv_ne_top.mpr hW0)
        simpa only [Function.comp_def, mul_zero] using
          (hcontMul.tendsto 0).comp hsumtendsto
      have hcomp_tendsto : Tendsto (fun l =>
            (mixProb (kseq l) : Measure K) U) atTop (𝓝 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
          hbound_tendsto (Eventually.of_forall fun _ => by simp) ?_
        rw [Filter.eventually_atTop]
        refine ⟨j, fun l hl => ?_⟩
        exact hcomp_bound (kseq l) (hl.trans (hkstrict.id_le l))
      have hUle : (ν : Measure K) U ≤
          liminf (fun l => (mixProb (kseq l) : Measure K) U) atTop :=
        ProbabilityMeasure.le_liminf_measure_open_of_tendsto hνlim hUopen
      have hνU0 : (ν : Measure K) U = 0 := by
        have hlim0 : liminf (fun l => (mixProb (kseq l) : Measure K) U) atTop = 0 :=
          hcomp_tendsto.liminf_eq
        exact le_antisymm (by simpa [hlim0] using hUle) (by simp)
      have hsum := measure_add_measure_compl (μ := (ν : Measure K))
        (isClosed_closure.measurableSet : MeasurableSet (Fj j))
      rw [show (Fj j)ᶜ = U from rfl, hνU0, measure_univ, add_zero] at hsum
      exact hsum
    have hae_all : ∀ᵐ q ∂(ν : Measure K), ∀ j, q ∈ Fj j := by
      rw [ae_all_iff]
      intro j
      exact (mem_ae_iff_prob_eq_one (isClosed_closure.measurableSet :
        MeasurableSet (Fj j))).mpr (hνFj j)
    filter_upwards [hae_all] with q hq
    exact hcluster_all hq
  have hae_g_le : ∀ᵐ q ∂(ν : Measure K),
      ∫⁻ x, g x ∂(q.1 : Measure X) ≤ B := by
    filter_upwards [hae_cluster] with q hq
    exact hB q.1 hq
  have hν_g_le : ∫⁻ q, ∫⁻ x, g x ∂(q.1 : Measure X) ∂(ν : Measure K) ≤ B := by
    calc ∫⁻ q, ∫⁻ x, g x ∂(q.1 : Measure X) ∂(ν : Measure K)
        ≤ ∫⁻ q, B ∂(ν : Measure K) := lintegral_mono_ae hae_g_le
      _ = B := by simp
  have hM_g : ∫⁻ x, g x ∂Mmeasure =
      ∫⁻ q, ∫⁻ x, g x ∂(q.1 : Measure X) ∂(ν : Measure K) := by
    dsimp only [Mmeasure, gval]
    exact Measure.lintegral_bind (m := (ν : Measure K))
      (μ := fun q : K => (q.1 : Measure X)) (f := g) hval_meas.aemeasurable hg.aemeasurable
  calc ∫⁻ x, g x ∂Q
      ≤ W * ∫⁻ x, g x ∂Mmeasure := hQ_g_le
    _ = W * ∫⁻ q, ∫⁻ x, g x ∂(q.1 : Measure X) ∂(ν : Measure K) := by rw [hM_g]
    _ ≤ W * B := by gcongr

/-- **Limits of mixtures.** Let `p` be a tight sequence of probability measures, and let `Q` be a
finite measure that is at most, on the bounded continuous nonnegative functions, the lower limit of
mixtures of the `p m` whose weights have a total of at most `W` and escape to infinity. If a
measurable nonnegative function has an integral at most `B` for all cluster points of the sequence
`p`, then its integral for `Q` is at most `W * B`. -/
theorem lintegral_le_of_forall_mapClusterPt {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {p : ℕ → ProbabilityMeasure X}
    (hp : IsTightMeasureSet (Set.range fun m => (p m : Measure X)))
    {w : ℕ → ℕ → ℝ≥0∞} (hw : ∀ m, Tendsto (fun k => w k m) atTop (𝓝 0))
    {W : ℝ≥0∞} (hW : W ≠ ∞) (hwW : ∀ k, ∑' m, w k m ≤ W) {Q : Measure X}
    [IsFiniteMeasure Q]
    (hQ : ∀ f : X →ᵇ ℝ≥0, ∫⁻ x, f x ∂Q ≤
      liminf (fun k => ∑' m, w k m * ∫⁻ x, f x ∂(p m : Measure X)) atTop)
    {g : X → ℝ≥0∞} (hg : Measurable g) {B : ℝ≥0∞}
    (hB : ∀ q : ProbabilityMeasure X, MapClusterPt q atTop p →
      ∫⁻ x, g x ∂(q : Measure X) ≤ B) : ∫⁻ x, g x ∂Q ≤ W * B := by
  by_cases hW0 : W = 0
  · subst W
    have hsum0 (k : ℕ) : ∑' m, w k m = 0 :=
      le_antisymm (by simpa using hwW k) (by simp)
    have hlim0 : liminf (fun k => ∑' m, w k m *
        ∫⁻ x, (1 : X →ᵇ ℝ≥0) x ∂(p m : Measure X)) atTop = 0 := by
      have hconst : (fun k => ∑' m, w k m *
          ∫⁻ x, (1 : X →ᵇ ℝ≥0) x ∂(p m : Measure X)) = fun _ => 0 := by
        funext k
        simp [hsum0 k]
      rw [hconst]
      exact liminf_const 0
    have hQuniv : Q Set.univ = 0 := by
      have h := hQ (1 : X →ᵇ ℝ≥0)
      rw [hlim0] at h
      have hle : Q Set.univ ≤ 0 := by simpa using h
      exact le_antisymm hle (by simp)
    have hQzero : Q = 0 := Measure.measure_univ_eq_zero.mp hQuniv
    rw [hQzero]
    simp
  · exact main_nonzero hp hw hW hwW hQ hg hB hW0

end BrownianMap

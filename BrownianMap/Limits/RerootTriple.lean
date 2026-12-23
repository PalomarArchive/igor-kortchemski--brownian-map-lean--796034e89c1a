/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Limits.TripleLaw
public import BrownianMap.Snake.RerootLimit
public import BrownianMap.Quadrangulations.RerootDistance
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Rerooting the joint limit of contour, labels and distances

We define the rerooting map on triples consisting of a contour, labels and a distance function,
prove its continuity, its exact action on the rescaled triple of a finite tree, and deduce that
rerooting at a fixed time preserves the limits of the rescaled triples of uniform trees.
-/

@[expose] public section

open MeasureTheory Filter Topology BGW.ContinuumTrees.Coding
open scoped unitInterval

namespace BrownianMap

/-- The contour, the labels and the distances read from the time `u`. Functions that do not have the
boundary values of a code or of a distance are first modified by `retractCode` and `retractDist`. -/
noncomputable def rerootTriple (u : I)
    (x : C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)) :
    C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ) :=
  ((rerootCode u (x.1, x.2.1)).1, (rerootCode u (x.1, x.2.1)).2,
    rerootDist u x.2.2)

/-- Rerooting depends continuously on the time and on the functions. -/
theorem continuous_rerootTriple :
    Continuous fun y : I × C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ) =>
      rerootTriple y.1 y.2 := by
  have hcode : Continuous fun y : I × C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ) =>
      rerootCode y.1 (y.2.1, y.2.2.1) := by
    let g : I × C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ) →
        I × (C(I, ℝ) × C(I, ℝ)) :=
      fun y => (y.1, (y.2.1, y.2.2.1))
    have hg : Continuous g :=
      continuous_fst.prodMk
        ((continuous_fst.comp continuous_snd).prodMk
          (continuous_fst.comp (continuous_snd.comp continuous_snd)))
    exact continuous_rerootCode.comp hg
  have hdist : Continuous fun y : I × C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ) =>
      rerootDist y.1 y.2.2.2 := by
    let g : I × C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ) → I × C(I × I, ℝ) :=
      fun y => (y.1, y.2.2.2)
    have hg : Continuous g :=
      continuous_fst.prodMk
        (continuous_snd.comp (continuous_snd.comp continuous_snd))
    exact continuous_rerootDist.comp hg
  exact hcode.fst.prodMk (hcode.snd.prodMk hdist)

/-- Rerooting a finite tree at the corner `k` of its contour reroots its rescaled contour, labels
and distances at the time `k / (2 n)`. -/
theorem IncrementTreeWithEdges.rerootTriple_scaledTriple {n : ℕ}
    (T : IncrementTreeWithEdges n) {k : ℕ} (hk : k ≤ 2 * n) {u : I}
    (hu : ((2 * n : ℕ) : ℝ) * u = k) :
    rerootTriple u T.scaledTriple =
      (IncrementTreeWithEdges.shift^[k] T).scaledTriple := by
  have hc := IncrementTreeWithEdges.rerootCode_scaledCode T hk hu
  have hd := IncrementTreeWithEdges.rerootDist_scaledDist T hk hu
  rw [rerootTriple]
  change ((rerootCode u T.scaledCode).1, (rerootCode u T.scaledCode).2,
      rerootDist u T.scaledDist) =
    ((IncrementTreeWithEdges.shift^[k] T).scaledContour,
      (IncrementTreeWithEdges.shift^[k] T).scaledLabels,
      (IncrementTreeWithEdges.shift^[k] T).scaledDist)
  rw [hc, hd]
  rfl

/-- **Rerooting along a sequence of trees.** If the rescaled contours, labels and distances of
trees converge and the trees are rerooted at corners whose rescaled times tend to `u`, then those
of the rerooted trees converge to the functions read from the time `u`. -/
theorem tendsto_scaledTriple_iterate_shift {φ : ℕ → ℕ}
    {T : ∀ k, IncrementTreeWithEdges (φ k)}
    {x : C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)}
    (hT : Tendsto (fun k => (T k).scaledTriple) atTop (𝓝 x))
    {i : ℕ → ℕ} (hi : ∀ k, i k ≤ 2 * φ k) {u : I}
    (hu : Tendsto (fun k => (i k : ℝ) / (2 * φ k : ℕ)) atTop (𝓝 u)) :
    Tendsto (fun k => (IncrementTreeWithEdges.shift^[i k] (T k)).scaledTriple)
      atTop (𝓝 (rerootTriple u x)) := by
  let uSeq : ℕ → I := fun k =>
    ⟨(i k : ℝ) / ((2 * φ k : ℕ) : ℝ), by
      refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
      by_cases h : 2 * φ k = 0
      · simp [h]
      · have hpos : (0 : ℝ) < ((2 * φ k : ℕ) : ℝ) := by
          exact_mod_cast Nat.pos_of_ne_zero h
        rw [div_le_one hpos]
        exact_mod_cast hi k⟩
  have hmul : ∀ k, ((2 * φ k : ℕ) : ℝ) * (uSeq k : ℝ) = i k := by
    intro k
    change ((2 * φ k : ℕ) : ℝ) *
        ((i k : ℝ) / ((2 * φ k : ℕ) : ℝ)) = (i k : ℝ)
    by_cases h : 2 * φ k = 0
    · have hi0 : i k = 0 :=
        Nat.eq_zero_of_le_zero (by simpa [h] using hi k)
      simp [h, hi0]
    · exact mul_div_cancel₀ (i k : ℝ) (by exact_mod_cast h)
  have huSeq : Tendsto uSeq atTop (𝓝 u) := by
    apply tendsto_subtype_rng.mpr
    simpa only [uSeq] using hu
  have hpairs : Tendsto (fun k => (uSeq k, (T k).scaledTriple)) atTop (𝓝 (u, x)) := by
    simpa only [nhds_prod_eq] using huSeq.prodMk hT
  have hlim := (continuous_rerootTriple.tendsto (u, x)).comp hpairs
  refine hlim.congr' (Eventually.of_forall fun k => ?_)
  exact IncrementTreeWithEdges.rerootTriple_scaledTriple (T k) (hi k) (hmul k)

private noncomputable def tripleGridIndex (n : ℕ) (u : I) : ℕ :=
  ⌊((2 * n : ℕ) : ℝ) * (u : ℝ)⌋₊

private lemma tripleGridIndex_le (n : ℕ) (u : I) : tripleGridIndex n u ≤ 2 * n := by
  have hMpos : 0 ≤ ((2 * n : ℕ) : ℝ) := by positivity
  have hle : (tripleGridIndex n u : ℝ) ≤ ((2 * n : ℕ) : ℝ) * (u : ℝ) :=
    Nat.floor_le (mul_nonneg hMpos (unitInterval.nonneg u))
  have hu1 : (u : ℝ) ≤ 1 := unitInterval.le_one u
  have hMs : ((2 * n : ℕ) : ℝ) * (u : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by
    simpa using mul_le_mul_of_nonneg_left hu1 hMpos
  have : (tripleGridIndex n u : ℝ) ≤ ((2 * n : ℕ) : ℝ) := hle.trans hMs
  exact_mod_cast this

private noncomputable def tripleUApprox (u : I) (n : ℕ) : I :=
  if hn : 1 ≤ n then
    ⟨(tripleGridIndex n u : ℝ) / ((2 * n : ℕ) : ℝ), by
      have hM : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by positivity
      constructor
      · exact div_nonneg (Nat.cast_nonneg _) hM.le
      · rw [div_le_one hM]
        exact_mod_cast tripleGridIndex_le n u⟩
  else u

private lemma tripleUApprox_val {u : I} {n : ℕ} (hn : 1 ≤ n) :
    (tripleUApprox u n : ℝ) = (tripleGridIndex n u : ℝ) / ((2 * n : ℕ) : ℝ) := by
  simp [tripleUApprox, hn]

private lemma mul_tripleUApprox {u : I} {n : ℕ} (hn : 1 ≤ n) :
    ((2 * n : ℕ) : ℝ) * (tripleUApprox u n : ℝ) = tripleGridIndex n u := by
  rw [tripleUApprox_val hn]
  exact mul_div_cancel₀ _ (by positivity)

private lemma dist_tripleUApprox_le (u : I) {n : ℕ} (hn : 1 ≤ n) :
    dist (tripleUApprox u n) u ≤ ((2 * n : ℕ) : ℝ)⁻¹ := by
  have hval := tripleUApprox_val (u := u) hn
  have hMpos : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by positivity
  have hfloor_le : (tripleGridIndex n u : ℝ) ≤ ((2 * n : ℕ) : ℝ) * (u : ℝ) :=
    Nat.floor_le (mul_nonneg hMpos.le (unitInterval.nonneg u))
  have hfloor_gt : ((2 * n : ℕ) : ℝ) * (u : ℝ) < (tripleGridIndex n u : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hdiff : |(u : ℝ) - (tripleUApprox u n : ℝ)| ≤ ((2 * n : ℕ) : ℝ)⁻¹ := by
    rw [hval]
    have h1 : 0 ≤ ((2 * n : ℕ) : ℝ) * (u : ℝ) - (tripleGridIndex n u : ℝ) := by linarith
    have h2 : ((2 * n : ℕ) : ℝ) * (u : ℝ) - (tripleGridIndex n u : ℝ) < 1 := by linarith
    have habs : |(u : ℝ) - (tripleGridIndex n u : ℝ) / ((2 * n : ℕ) : ℝ)| =
        (((2 * n : ℕ) : ℝ) * (u : ℝ) - (tripleGridIndex n u : ℝ)) /
          ((2 * n : ℕ) : ℝ) := by
      rw [show (u : ℝ) - (tripleGridIndex n u : ℝ) / ((2 * n : ℕ) : ℝ) =
          (((2 * n : ℕ) : ℝ) * (u : ℝ) - (tripleGridIndex n u : ℝ)) /
            ((2 * n : ℕ) : ℝ) by
        field_simp [hMpos.ne']]
      exact abs_of_nonneg (div_nonneg h1 hMpos.le)
    rw [habs, div_le_iff₀ hMpos, inv_mul_cancel₀ hMpos.ne']
    exact le_of_lt h2
  rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm]
  exact hdiff

private lemma tendsto_tripleUApprox (u : I) :
    Tendsto (fun n => tripleUApprox u n) atTop (𝓝 u) := by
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
    exact dist_tripleUApprox_le u hn

private lemma map_rerootTriple_dirac_prod (u : I)
    (ν : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))) :
    ((diracProba u).prod ν).map
        (fun x : I × (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)) =>
          rerootTriple x.1 x.2) =
      ν.map (rerootTriple u) := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod]
  change Measure.map
      (fun x : I × (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)) => rerootTriple x.1 x.2)
      ((Measure.dirac u).prod (ν : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)))) =
    Measure.map (rerootTriple u)
      (ν : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)))
  rw [Measure.dirac_prod, Measure.map_map]
  · rfl
  · exact continuous_rerootTriple.measurable
  · exact (continuous_const.prodMk continuous_id).measurable

private lemma uniformLaw_map_shift_scaledTriple (n k : ℕ) :
    (uniformLaw (IncrementTreeWithEdges n)).map
        (fun T : IncrementTreeWithEdges n =>
          (IncrementTreeWithEdges.shift^[k] T).scaledTriple) =
      scaledTripleLaw n := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map, scaledTripleLaw]
  change Measure.map ((IncrementTreeWithEdges.scaledTriple (n := n)) ∘
      (IncrementTreeWithEdges.shift^[k])) ((uniformLaw (IncrementTreeWithEdges n)) : Measure _) =
    Measure.map (IncrementTreeWithEdges.scaledTriple (n := n))
      ((uniformLaw (IncrementTreeWithEdges n)) : Measure _)
  rw [← Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  have hm : Measure.map (IncrementTreeWithEdges.shift^[k])
        ((uniformLaw (IncrementTreeWithEdges n)) : Measure (IncrementTreeWithEdges n)) =
      ((uniformLaw (IncrementTreeWithEdges n)) : Measure (IncrementTreeWithEdges n)) := by
    simpa only [ProbabilityMeasure.toMeasure_map] using
      congrArg ProbabilityMeasure.toMeasure (uniformLaw_map_iterate_shift n k)
  rw [hm]

private lemma scaledTripleLaw_map_reroot_grid (n : ℕ) (hn : 1 ≤ n) (u : I) :
    (scaledTripleLaw n).map (rerootTriple (tripleUApprox u n)) = scaledTripleLaw n := by
  have hcont : Continuous (rerootTriple (tripleUApprox u n)) :=
    continuous_rerootTriple.comp (continuous_const.prodMk continuous_id)
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map, scaledTripleLaw]
  rw [Measure.map_map hcont.measurable Measurable.of_discrete]
  have hfun : rerootTriple (tripleUApprox u n) ∘ IncrementTreeWithEdges.scaledTriple =
      fun T : IncrementTreeWithEdges n =>
        (IncrementTreeWithEdges.shift^[tripleGridIndex n u] T).scaledTriple := by
    funext T
    exact IncrementTreeWithEdges.rerootTriple_scaledTriple T (tripleGridIndex_le n u)
      (mul_tripleUApprox hn)
  rw [hfun]
  have h := congrArg ProbabilityMeasure.toMeasure
    (uniformLaw_map_shift_scaledTriple n (tripleGridIndex n u))
  simpa only [ProbabilityMeasure.toMeasure_map, scaledTripleLaw] using h

namespace IsScaledTripleLimit

variable {π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))}

/-- **Rerooting at a fixed time** preserves the limits of the rescaled contour, labels and
distances of uniform trees. -/
theorem map_rerootTriple (h : IsScaledTripleLimit π) (u : I) :
    π.map (rerootTriple u) = π := by
  obtain ⟨φ, hφ, hlim⟩ := h
  have huApprox : Tendsto (fun k => tripleUApprox u (φ k)) atTop (𝓝 u) :=
    (tendsto_tripleUApprox u).comp hφ.tendsto_atTop
  have hdirac : Tendsto (fun k => diracProba (tripleUApprox u (φ k))) atTop
      (𝓝 (diracProba u)) :=
    (continuous_diracProba.tendsto u).comp huApprox
  have hpair : Tendsto (fun k => (diracProba (tripleUApprox u (φ k)), scaledTripleLaw (φ k)))
      atTop (𝓝 (diracProba u, π)) := by
    simpa only [nhds_prod_eq] using hdirac.prodMk hlim
  have hprod : Tendsto (fun k =>
      (diracProba (tripleUApprox u (φ k))).prod (scaledTripleLaw (φ k)))
      atTop (𝓝 ((diracProba u).prod π)) :=
    (ProbabilityMeasure.continuous_prod.tendsto (diracProba u, π)).comp hpair
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    hprod continuous_rerootTriple
  rw [map_rerootTriple_dirac_prod u π] at hmap
  have hmap' : Tendsto (fun k =>
      (scaledTripleLaw (φ k)).map (rerootTriple (tripleUApprox u (φ k))))
      atTop (𝓝 (π.map (rerootTriple u))) := by
    refine hmap.congr' ?_
    filter_upwards with k
    exact map_rerootTriple_dirac_prod (tripleUApprox u (φ k)) (scaledTripleLaw (φ k))
  have hev : ∀ᶠ k in atTop,
      (scaledTripleLaw (φ k)).map (rerootTriple (tripleUApprox u (φ k))) =
        scaledTripleLaw (φ k) := by
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop 1)] with k hk
    exact scaledTripleLaw_map_reroot_grid (φ k) hk u
  have hlim' : Tendsto (fun k =>
      (scaledTripleLaw (φ k)).map (rerootTriple (tripleUApprox u (φ k))))
      atTop (𝓝 π) := hlim.congr' (hev.mono fun k hk => hk.symm)
  exact tendsto_nhds_unique hmap' hlim'

/-- For almost every element of a limit, rerooting reads the functions from the time `u`: the
distances in the tree to the point visited at the time `u`, the labels relative to this point, and
the distances. -/
theorem ae_rerootTriple_apply (h : IsScaledTripleLimit π) :
    ∀ᵐ x ∂(π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))),
      ∀ u s t : I,
        (rerootTriple u x).1 s = codingDist x.1 u (circularShift u s) ∧
          (rerootTriple u x).2.1 s =
            x.2.1 (circularShift u s) - x.2.1 u ∧
          (rerootTriple u x).2.2 (s, t) =
            x.2.2 (circularShift u s, circularShift u t) := by
  let μ : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)) := π
  have hmeasProj : Measurable
      (fun x : C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ) => (x.1, x.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hcode : ∀ᵐ x ∂μ, (x.1, x.2.1) ∈ codeBase := by
    have hmap := h.isScaledCodeLimit.ae_mem_codeBase
    rw [ProbabilityMeasure.toMeasure_map] at hmap
    exact ae_of_ae_map hmeasProj.aemeasurable hmap
  let S : Set (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)) := {x | x.2.2 ∈ distBase}
  have hSclosed : IsClosed S :=
    isClosed_distBase.preimage (continuous_snd.comp continuous_snd)
  have hSmeasure (n : ℕ) : (scaledTripleLaw n : Measure _) S = 1 := by
    rw [scaledTripleLaw, ProbabilityMeasure.toMeasure_map,
      Measure.map_apply Measurable.of_discrete hSclosed.measurableSet]
    have hpre : (fun T : IncrementTreeWithEdges n => T.scaledTriple) ⁻¹' S = Set.univ := by
      ext T
      simp only [Set.mem_preimage, Set.mem_univ, iff_true]
      exact IncrementTreeWithEdges.scaledDist_mem_distBase T
    rw [hpre, measure_univ]
  have hdistMeasure : μ S = 1 := by
    obtain ⟨φ, _, hlim⟩ := h
    have hport := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim hSclosed
    have hseq : (fun k => (scaledTripleLaw (φ k) : Measure _) S) = fun _ => 1 := by
      funext k
      exact hSmeasure (φ k)
    rw [hseq, limsup_const] at hport
    refine le_antisymm ?_ hport
    have huniv : μ Set.univ = 1 := by simp
    calc μ S ≤ μ Set.univ := measure_mono (Set.subset_univ S)
      _ = 1 := huniv
  have hdist : ∀ᵐ x ∂μ, x.2.2 ∈ distBase := by
    rw [ae_iff]
    change μ Sᶜ = 0
    have hmeasS : MeasurableSet S := hSclosed.measurableSet
    have hfin : μ S ≠ ⊤ := measure_ne_top _ _
    have hcompl := measure_compl hmeasS hfin
    have huniv : μ Set.univ = 1 := by simp
    rw [huniv, hdistMeasure, tsub_self] at hcompl
    exact hcompl
  filter_upwards [hcode, hdist] with x hxcode hxdist u s t
  refine ⟨?_, ?_, ?_⟩
  · exact rerootCode_fst_apply hxcode u s
  · exact rerootCode_snd_apply hxcode u s
  · exact rerootDist_apply hxdist u s t

end IsScaledTripleLimit

end BrownianMap

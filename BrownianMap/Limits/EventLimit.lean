/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Limits.TripleLaw
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.Filter.AtTopBot.Finite

/-!
# Events for finite trees and their limits

We transfer an upper bound on the probability of the limits of events to the events for large
uniform trees. We also show that a bound, for every limit law, on the intersection of a decreasing
sequence of closed sets gives a bound, for every limit law, on one of these sets.
-/

@[expose] public section

open Filter MeasureTheory Topology
open scoped unitInterval ENNReal

namespace BrownianMap

private abbrev TripleSpace := C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)

/-- A closed set containing the image of an event under `scaledTriple` has probability at least
that of the event. -/
private lemma uniformLaw_le_scaledTripleLaw_of_subset_closed {n : ℕ}
    {B : Set (IncrementTreeWithEdges n)} {F : Set TripleSpace} (hF : IsClosed F)
    (hB : ∀ T ∈ B, T.scaledTriple ∈ F) :
    (uniformLaw (IncrementTreeWithEdges n) : Measure (IncrementTreeWithEdges n)) B ≤
      (scaledTripleLaw n : Measure TripleSpace) F := by
  have hmeas : Measurable (fun T : IncrementTreeWithEdges n => T.scaledTriple) :=
    .of_discrete
  rw [scaledTripleLaw, ProbabilityMeasure.toMeasure_map,
    Measure.map_apply hmeas hF.measurableSet]
  exact measure_mono fun T hT => hB T hT

/-- A point in every closure of the tail images of an event gives a strictly increasing
sequence of sizes and trees in the event whose scaled triples converge to the point. -/
private lemma mem_eventual_limit_of_mem_iInter_closure {B : ∀ n, Set (IncrementTreeWithEdges n)}
    {m : ℕ → ℕ} (hm : StrictMono m) {A : ℕ → Set TripleSpace}
    (hA : ∀ k, A k = {y | ∃ j ≥ k, ∃ T : IncrementTreeWithEdges (m j),
      T ∈ B (m j) ∧ T.scaledTriple = y})
    {x : TripleSpace} (hx : x ∈ ⋂ k, closure (A k)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ T : ∀ k, IncrementTreeWithEdges (φ k),
      (∀ k, T k ∈ B (φ k)) ∧
        Tendsto (fun k => (T k).scaledTriple) atTop (𝓝 x) := by
  have hstep : ∀ i prev : ℕ, ∃ j : ℕ, prev < j ∧
      ∃ T : IncrementTreeWithEdges (m j), T ∈ B (m j) ∧
        dist x T.scaledTriple < (1 : ℝ) / ((i : ℝ) + 1) := by
    intro i prev
    have hxclose : x ∈ closure (A (prev + 1)) := Set.mem_iInter.mp hx (prev + 1)
    obtain ⟨y, hyA, hyx⟩ := Metric.mem_closure_iff.mp hxclose
      ((1 : ℝ) / ((i : ℝ) + 1)) (by positivity)
    rw [hA (prev + 1)] at hyA
    obtain ⟨j, hj, T, hT, rfl⟩ := hyA
    exact ⟨j, Nat.lt_of_succ_le hj, T, hT, hyx⟩
  let next : ℕ → ℕ → ℕ := fun i prev => Classical.choose (hstep i prev)
  have hnext : ∀ i prev : ℕ, prev < next i prev ∧
      ∃ T : IncrementTreeWithEdges (m (next i prev)),
        T ∈ B (m (next i prev)) ∧
          dist x T.scaledTriple < (1 : ℝ) / ((i : ℝ) + 1) :=
    fun i prev => Classical.choose_spec (hstep i prev)
  let j : ℕ → ℕ := Nat.rec (next 0 0) (fun i prev => next (i + 1) prev)
  have hj_lt (i : ℕ) : j i < j (i + 1) := (hnext (i + 1) (j i)).1
  have hj_mono : StrictMono j := strictMono_nat_of_lt_succ hj_lt
  have hj_spec (i : ℕ) : ∃ T : IncrementTreeWithEdges (m (j i)),
      T ∈ B (m (j i)) ∧ dist x T.scaledTriple < (1 : ℝ) / ((i : ℝ) + 1) := by
    cases i with
    | zero => exact (hnext 0 0).2
    | succ i => exact (hnext (i + 1) (j i)).2
  let φ : ℕ → ℕ := fun i => m (j i)
  have hφ : StrictMono φ := hm.comp hj_mono
  let T : ∀ i, IncrementTreeWithEdges (φ i) := fun i => Classical.choose (hj_spec i)
  have hTmem (i : ℕ) : T i ∈ B (φ i) := (Classical.choose_spec (hj_spec i)).1
  have hTdist (i : ℕ) :
      dist x (T i).scaledTriple < (1 : ℝ) / ((i : ℝ) + 1) :=
    (Classical.choose_spec (hj_spec i)).2
  refine ⟨φ, hφ, T, hTmem, ?_⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun i => dist_nonneg) (fun i => ?_)
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [dist_comm]
  exact (hTdist i).le

/-- **Events and their limits.** Let `B n` be a set of trees with `n` edges. If, for every
limit law of the rescaled contour, labels and distances of uniform trees, the limits of trees that
belong to the sets `B n` have probability at most `c`, then, for `c < c'` and `n` large, a uniform
tree with `n` edges is in `B n` with probability at most `c'`. -/
theorem eventually_uniformLaw_le {B : ∀ n, Set (IncrementTreeWithEdges n)}
    {c c' : ℝ≥0∞} (hc : c < c')
    (h : ∀ π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)),
      IsScaledTripleLimit π →
        (π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)))
          {x | ∃ φ : ℕ → ℕ, StrictMono φ ∧
            ∃ T : ∀ k, IncrementTreeWithEdges (φ k), (∀ k, T k ∈ B (φ k)) ∧
              Tendsto (fun k => (T k).scaledTriple) atTop (𝓝 x)} ≤ c) :
    ∀ᶠ n in atTop,
      (uniformLaw (IncrementTreeWithEdges n) : Measure (IncrementTreeWithEdges n)) (B n) ≤ c' := by
  by_contra hnot
  rw [not_eventually] at hnot
  have hfreq : ∃ᶠ n in atTop,
      c' < (uniformLaw (IncrementTreeWithEdges n) :
        Measure (IncrementTreeWithEdges n)) (B n) :=
    hnot.mono fun n hn => lt_of_not_ge hn
  obtain ⟨φ₀, hφ₀, hφ₀P⟩ := extraction_of_frequently_atTop hfreq
  obtain ⟨ψ, hψ, π, hπ, hlim⟩ := exists_isScaledTripleLimit hφ₀.tendsto_atTop
  let m : ℕ → ℕ := fun k => φ₀ (ψ k)
  have hm : StrictMono m := hφ₀.comp hψ
  let A : ℕ → Set TripleSpace := fun k =>
    {y | ∃ j ≥ k, ∃ T : IncrementTreeWithEdges (m j),
      T ∈ B (m j) ∧ T.scaledTriple = y}
  let F : ℕ → Set TripleSpace := fun k => closure (A k)
  have hFclosed : ∀ k, IsClosed (F k) := fun _ => isClosed_closure
  have hanti : Antitone F := by
    intro k l hkl
    exact closure_mono fun y hy => by
      obtain ⟨j, hj, T, hT, rfl⟩ := hy
      exact ⟨j, hkl.trans hj, T, hT, rfl⟩
  have hFk (k : ℕ) : c' ≤ (π : Measure TripleSpace) (F k) := by
    have hport := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim (hFclosed k)
    refine le_trans ?_ hport
    have hfreqF : ∃ᶠ j in atTop,
        c' ≤ (scaledTripleLaw (m j) : Measure TripleSpace) (F k) := by
      have hev : ∀ᶠ j in atTop,
          c' ≤ (scaledTripleLaw (m j) : Measure TripleSpace) (F k) := by
        filter_upwards [eventually_ge_atTop k] with j hj
        have hle := uniformLaw_le_scaledTripleLaw_of_subset_closed (hFclosed k)
          (fun T hT => subset_closure ⟨j, hj, T, hT, rfl⟩)
        exact (hφ₀P (ψ j)).le.trans hle
      exact hev.frequently
    refine le_limsup_of_frequently_le hfreqF ?_
    refine ⟨1, ?_⟩
    rw [Filter.eventually_map]
    filter_upwards with j
    have hle1 : (scaledTripleLaw (m j) : Measure TripleSpace) (F k) ≤
        (scaledTripleLaw (m j) : Measure TripleSpace) Set.univ :=
      measure_mono (Set.subset_univ (F k))
    simpa using hle1
  have hInter : c' ≤ (π : Measure TripleSpace) (⋂ k, F k) := by
    rw [hanti.measure_iInter (μ := (π : Measure TripleSpace))
      (fun k => (hFclosed k).measurableSet.nullMeasurableSet)
      ⟨0, (measure_lt_top (π : Measure TripleSpace) (F 0)).ne⟩]
    exact le_iInf hFk
  have hA_eq : ∀ k, A k = {y | ∃ j ≥ k, ∃ T : IncrementTreeWithEdges (m j),
      T ∈ B (m j) ∧ T.scaledTriple = y} := fun _ => rfl
  have hsub : (⋂ k, F k) ⊆
      {x | ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∃ T : ∀ k, IncrementTreeWithEdges (φ k), (∀ k, T k ∈ B (φ k)) ∧
          Tendsto (fun k => (T k).scaledTriple) atTop (𝓝 x)} := by
    intro x hx
    exact mem_eventual_limit_of_mem_iInter_closure hm hA_eq hx
  have hle : c' ≤ c := hInter.trans ((measure_mono hsub).trans (h π hπ))
  exact (not_le_of_gt hc) hle

/-- **Closed sets, uniformly in the limit law.** Let `F k` be closed sets that decrease with `k`.
If their intersection has probability at most `c` for every limit law of the rescaled contour,
labels and distances of uniform trees, then, for `c < c'`, one of them has probability at most
`c'` for all these limit laws. -/
theorem exists_forall_measure_le {F : ℕ → Set (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))}
    (hF : ∀ k, IsClosed (F k)) (hanti : Antitone F) {c c' : ℝ≥0∞} (hc : c < c')
    (h : ∀ π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)),
      IsScaledTripleLimit π →
        (π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))) (⋂ k, F k) ≤ c) :
    ∃ k, ∀ π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)),
      IsScaledTripleLimit π →
        (π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))) (F k) ≤ c' := by
  by_contra hnot
  have hforall : ∀ k, ∃ π : ProbabilityMeasure TripleSpace,
      IsScaledTripleLimit π ∧ c' < (π : Measure TripleSpace) (F k) := by
    intro k
    have hk : ¬ (∀ π : ProbabilityMeasure TripleSpace,
        IsScaledTripleLimit π → (π : Measure TripleSpace) (F k) ≤ c') :=
      fun hk => hnot ⟨k, hk⟩
    rw [not_forall] at hk
    obtain ⟨π, hπ⟩ := hk
    rw [not_imp] at hπ
    exact ⟨π, hπ.1, not_le.mp hπ.2⟩
  let ν : ℕ → ProbabilityMeasure TripleSpace := fun k => Classical.choose (hforall k)
  have hνlim (k : ℕ) : IsScaledTripleLimit (ν k) := (Classical.choose_spec (hforall k)).1
  have hνgt (k : ℕ) : c' < (ν k : Measure TripleSpace) (F k) :=
    (Classical.choose_spec (hforall k)).2
  have hνlim_exists (k : ℕ) : ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun j => scaledTripleLaw (φ j)) atTop (𝓝 (ν k)) := by
    simpa only [IsScaledTripleLimit] using hνlim k
  let e := LevyProkhorov.probabilityMeasureHomeomorph (Ω := TripleSpace)
  have hexists : ∀ k M : ℕ, ∃ n ≥ M,
      dist (e (ν k)) (e (scaledTripleLaw n)) < (1 : ℝ) / ((k : ℝ) + 1) := by
    intro k M
    obtain ⟨φk, hφk, hlimk⟩ := hνlim_exists k
    have hlimY : Tendsto (fun j => e (scaledTripleLaw (φk j))) atTop (𝓝 (e (ν k))) :=
      (e.continuous.tendsto (ν k)).comp hlimk
    have hε : (0 : ℝ) < (1 : ℝ) / ((k : ℝ) + 1) := by
      exact div_pos one_pos (by positivity)
    have hmem : ∀ᶠ j in atTop, e (scaledTripleLaw (φk j)) ∈
        Metric.ball (e (ν k)) ((1 : ℝ) / ((k : ℝ) + 1)) :=
      hlimY.eventually (Metric.ball_mem_nhds (e (ν k)) hε)
    have hball : ∀ᶠ j in atTop,
        dist (e (ν k)) (e (scaledTripleLaw (φk j))) < (1 : ℝ) / ((k : ℝ) + 1) := by
      filter_upwards [hmem] with j hj
      have hdist := Metric.mem_ball.mp hj
      rwa [dist_comm] at hdist
    have hge : ∀ᶠ j in atTop, M ≤ φk j := hφk.tendsto_atTop.eventually_ge_atTop M
    obtain ⟨j, hjball, hjge⟩ := (hball.and hge).exists
    exact ⟨φk j, hjge, hjball⟩
  let nextN : ℕ → ℕ → ℕ := fun k M => Classical.choose (hexists k M)
  have hnextN (k M : ℕ) : M ≤ nextN k M ∧
      dist (e (ν k)) (e (scaledTripleLaw (nextN k M))) <
        (1 : ℝ) / ((k : ℝ) + 1) :=
    Classical.choose_spec (hexists k M)
  let n : ℕ → ℕ := Nat.rec (nextN 0 0) (fun k prev => nextN (k + 1) (prev + 1))
  have hn_lt (k : ℕ) : n k < n (k + 1) := by
    exact Nat.lt_of_succ_le (hnextN (k + 1) (n k + 1)).1
  have hn_strict : StrictMono n := strictMono_nat_of_lt_succ hn_lt
  have hndist (k : ℕ) :
      dist (e (ν k)) (e (scaledTripleLaw (n k))) < (1 : ℝ) / ((k : ℝ) + 1) := by
    cases k with
    | zero => exact (hnextN 0 0).2
    | succ k => exact (hnextN (k + 1) (n k + 1)).2
  obtain ⟨ψ, hψ, π, hπ, hPlim⟩ := exists_isScaledTripleLimit hn_strict.tendsto_atTop
  have hPY : Tendsto (fun k => e (scaledTripleLaw (n (ψ k)))) atTop (𝓝 (e π)) :=
    (e.continuous.tendsto π).comp hPlim
  have hbound : Tendsto (fun k : ℕ => (1 : ℝ) / ((ψ k : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hψ.tendsto_atTop
  have hdist1 : Tendsto (fun k => dist (e (ν (ψ k)))
      (e (scaledTripleLaw (n (ψ k))))) atTop (𝓝 0) := by
    refine squeeze_zero (fun k => dist_nonneg) (fun k => ?_) hbound
    exact (hndist (ψ k)).le
  have hdist2 : Tendsto (fun k => dist (e (scaledTripleLaw (n (ψ k)))) (e π))
      atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hPY
  have hsum : Tendsto (fun k => dist (e (ν (ψ k))) (e (scaledTripleLaw (n (ψ k)))) +
      dist (e (scaledTripleLaw (n (ψ k)))) (e π)) atTop (𝓝 (0 + 0)) :=
    hdist1.add hdist2
  have hsum0 : Tendsto (fun k => dist (e (ν (ψ k))) (e (scaledTripleLaw (n (ψ k)))) +
      dist (e (scaledTripleLaw (n (ψ k)))) (e π)) atTop (𝓝 0) := by
    simpa using hsum
  have hdist_tendsto : Tendsto (fun k => dist (e (ν (ψ k))) (e π)) atTop (𝓝 0) := by
    refine squeeze_zero (g := fun k => dist (e (ν (ψ k)))
      (e (scaledTripleLaw (n (ψ k)))) + dist (e (scaledTripleLaw (n (ψ k)))) (e π))
      (fun k => dist_nonneg) (fun k => dist_triangle _ _ _) hsum0
  have hνψY : Tendsto (fun k => e (ν (ψ k))) atTop (𝓝 (e π)) :=
    tendsto_iff_dist_tendsto_zero.mpr hdist_tendsto
  have hνψ : Tendsto (fun k => ν (ψ k)) atTop (𝓝 π) := by
    have hX := (e.symm.continuous.tendsto (e π)).comp hνψY
    simpa only [Function.comp_def, Homeomorph.symm_apply_apply] using hX
  have hπFj (j : ℕ) : c' ≤ (π : Measure TripleSpace) (F j) := by
    have hfreq : ∃ᶠ k in atTop, c' ≤ (ν (ψ k) : Measure TripleSpace) (F j) := by
      have hev : ∀ᶠ k in atTop, c' ≤ (ν (ψ k) : Measure TripleSpace) (F j) := by
        filter_upwards [hψ.tendsto_atTop.eventually_ge_atTop j] with k hk
        exact (hνgt (ψ k)).le.trans (measure_mono (hanti hk))
      exact hev.frequently
    have hbdd : atTop.IsBoundedUnder (· ≤ ·)
        (fun k => (ν (ψ k) : Measure TripleSpace) (F j)) := by
      refine ⟨1, ?_⟩
      rw [Filter.eventually_map]
      filter_upwards with k
      have hle1 : (ν (ψ k) : Measure TripleSpace) (F j) ≤
          (ν (ψ k) : Measure TripleSpace) Set.univ :=
        measure_mono (Set.subset_univ (F j))
      simpa using hle1
    have hlimsup := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hνψ (hF j)
    exact (le_limsup_of_frequently_le hfreq hbdd).trans hlimsup
  have hInter : c' ≤ (π : Measure TripleSpace) (⋂ j, F j) := by
    rw [hanti.measure_iInter (μ := (π : Measure TripleSpace))
      (fun j => (hF j).measurableSet.nullMeasurableSet)
      ⟨0, (measure_lt_top (π : Measure TripleSpace) (F 0)).ne⟩]
    exact le_iInf hπFj
  exact (not_le_of_gt hc) (hInter.trans (h π hπ))

end BrownianMap

/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Snake.LabelConvergence
public import BrownianMap.Probability.Kolmogorov
public import BrownianMap.Snake.CodeLimit
public import BrownianMap.Snake.ScaledCode
public import BrownianMap.Quadrangulations.Reroot
public import BrownianMap.Snake.Mirror
public import BrownianMap.Quadrangulations.UniformIncrementTree
public import BrownianMap.Quadrangulations.FirstHit
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.Order.Compact

/-!
# Large and small labels of a uniform increment tree

We bound the probability that a uniform tree has a label of large absolute value, using Kolmogorov's
criterion, and the probability that one of its labels is very negative, using rerooting at a uniform
corner.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped unitInterval ENNReal NNReal BoundedContinuousFunction

namespace BrownianMap

private noncomputable def gridTime (N : ℕ) (hN : 0 < N) (i : ℕ) : I :=
  ⟨(min i N : ℝ) / (N : ℝ), by
    constructor
    · exact div_nonneg (by positivity) (Nat.cast_nonneg N)
    · rw [div_le_one (by exact_mod_cast hN)]
      exact_mod_cast Nat.min_le_right i N⟩

private lemma gridTime_coe (N : ℕ) (hN : 0 < N) (i : ℕ) (hi : i ≤ N) :
    (gridTime N hN i : ℝ) = (i : ℝ) / (N : ℝ) := by
  dsimp [gridTime]
  rw [min_eq_left (by exact_mod_cast hi)]

private lemma mul_gridTime (N : ℕ) (hN : 0 < N) (i : ℕ) (hi : i ≤ N) :
    ((N : ℕ) : ℝ) * (gridTime N hN i : ℝ) = i := by
  rw [gridTime_coe N hN i hi]
  have hNreal : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp [hNreal]

private lemma contourLabels_getD_last (T : IncrementTree) (x : ℤ) :
    (T.contourLabels x).getD (2 * T.numNodes) x = x := by
  induction T generalizing x with
  | nil => simp [IncrementTree.contourLabels]
  | node ε t s iht ihs =>
      change (x :: (IncrementTree.contourLabels t (x + ε) ++
          IncrementTree.contourLabels s x)).getD
            (2 * (t.numNodes + s.numNodes + 1)) x = x
      have hpos : 2 * (t.numNodes + s.numNodes + 1) =
          (2 * (t.numNodes + s.numNodes + 1) - 1) + 1 := by omega
      rw [hpos, List.getD_cons_succ]
      have hlenA : (IncrementTree.contourLabels t (x + ε)).length =
          2 * t.numNodes + 1 := IncrementTree.length_contourLabels _ _
      have hle : (IncrementTree.contourLabels t (x + ε)).length ≤
          2 * (t.numNodes + s.numNodes + 1) - 1 := by
        rw [hlenA]; omega
      rw [List.getD_append_right _ _ _ _ hle]
      have hidx2 : 2 * (t.numNodes + s.numNodes + 1) - 1 -
          (IncrementTree.contourLabels t (x + ε)).length = 2 * s.numNodes := by
        rw [hlenA]; omega
      rw [hidx2]
      exact ihs x

private lemma scaledLabels_zero {n : ℕ} (T : IncrementTreeWithEdges n) :
    T.scaledLabels 0 = 0 := by
  have hs : (((2 * n : ℕ) : ℝ)) * ((0 : I) : ℝ) = ((0 : ℕ) : ℝ) := by norm_num
  rw [IncrementTreeWithEdges.scaledLabels_apply_of_eq T (i := 0) (by omega) hs]
  have hget : (T.1.contourLabels 0).getD 0 0 = 0 := by
    cases T.1 <;> simp [IncrementTree.contourLabels]
  rw [hget, Int.cast_zero, mul_zero]

private lemma measurable_iSup_edist_div {p β : ℝ} (hp : 0 < p) (hβ : 0 < β) :
    Measurable (fun f : C(I, ℝ) =>
      ⨆ (s : I) (u : I), edist (f s) (f u) ^ p / edist s u ^ (β * p)) := by
  have hls : LowerSemicontinuous (fun f : C(I, ℝ) =>
      ⨆ (s : I) (u : I), edist (f s) (f u) ^ p / edist s u ^ (β * p)) := by
    refine lowerSemicontinuous_iSup fun s => lowerSemicontinuous_iSup fun u => ?_
    have hcont : Continuous (fun f : C(I, ℝ) =>
        edist (f s) (f u) ^ p / edist s u ^ (β * p)) := by
      have h1 : Continuous (fun f : C(I, ℝ) => edist (f s) (f u)) :=
        continuous_edist.comp ((continuous_eval_const s).prodMk (continuous_eval_const u))
      have h2 : Continuous (fun f : C(I, ℝ) => edist (f s) (f u) ^ p) :=
        ENNReal.continuous_rpow_const.comp h1
      by_cases h0 : edist s u ^ (β * p) = 0
      · have hsu : s = u := by
          apply edist_eq_zero.mp
          exact (ENNReal.rpow_eq_zero_iff_of_pos (mul_pos hβ hp)).mp h0
        subst hsu
        have hconst : (fun f : C(I, ℝ) =>
            edist (f s) (f s) ^ p / edist s s ^ (β * p)) = fun _ => 0 := by
          funext f
          have hnum : edist (f s) (f s) ^ p = 0 := by
            rw [edist_self]
            exact ENNReal.zero_rpow_of_pos hp
          rw [hnum, h0]
          simp
        rw [hconst]
        exact continuous_const
      · exact (ENNReal.continuous_div_const (edist s u ^ (β * p)) h0).comp h2
    exact hcont.lowerSemicontinuous
  exact hls.measurable

private lemma lintegral_sup_scaledLabels_rpow_le :
    ∃ K : ℝ≥0, ∀ n : ℕ,
      ∫⁻ T : IncrementTreeWithEdges n,
        (⨆ s : I, edist (T.scaledLabels s) (T.scaledLabels 0) ^ (12 : ℝ))
      ∂(uniformLaw (IncrementTreeWithEdges n) : Measure _) ≤ K := by
  obtain ⟨M, hM⟩ := exists_lintegral_scaledLabels_le
  obtain ⟨c, hc⟩ := exists_lintegral_iSup_edist_div_le
    (p := (12 : ℝ)) (q := (2 : ℝ)) (β := (1 / 24 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨c * M, ?_⟩
  intro n
  let μ : Measure (IncrementTreeWithEdges n) := uniformLaw (IncrementTreeWithEdges n)
  let P : Measure C(I, ℝ) := μ.map (fun T : IncrementTreeWithEdges n => T.scaledLabels)
  have hmeas : ∀ s u : I, Measurable (fun f : C(I, ℝ) =>
      edist (f s) (f u) ^ (12 : ℝ)) := by
    intro s u
    have hcont : Continuous (fun f : C(I, ℝ) =>
        edist (f s) (f u) ^ (12 : ℝ)) :=
      (ENNReal.continuous_rpow_const (y := (12 : ℝ))).comp
        ((continuous_eval_const s).edist (continuous_eval_const u))
    exact hcont.measurable
  have hP : ∀ s u : I,
      ∫⁻ f : C(I, ℝ), edist (f s) (f u) ^ (12 : ℝ) ∂P ≤
        (M : ℝ≥0∞) * edist s u ^ (2 : ℝ) := by
    intro s u
    have htrans : ∫⁻ f : C(I, ℝ), edist (f s) (f u) ^ (12 : ℝ) ∂P =
        ∫⁻ T : IncrementTreeWithEdges n,
          edist (T.scaledLabels s) (T.scaledLabels u) ^ (12 : ℝ) ∂μ := by
      dsimp [P]
      exact lintegral_map (hmeas s u) Measurable.of_discrete
    rw [htrans]
    exact hM n s u
  have hQmeas : Measurable (fun f : C(I, ℝ) =>
      ⨆ (s : I) (u : I),
        edist (f s) (f u) ^ (12 : ℝ) / edist s u ^ ((1 / 24 : ℝ) * (12 : ℝ))) :=
    measurable_iSup_edist_div (by norm_num) (by norm_num)
  have hQint : ∫⁻ T : IncrementTreeWithEdges n,
        (⨆ (s : I) (u : I),
          edist (T.scaledLabels s) (T.scaledLabels u) ^ (12 : ℝ) /
            edist s u ^ ((1 / 24 : ℝ) * (12 : ℝ))) ∂μ ≤
        (c : ℝ≥0∞) * (M : ℝ≥0∞) := by
    have hmap : ∫⁻ T : IncrementTreeWithEdges n,
          (⨆ (s : I) (u : I),
            edist (T.scaledLabels s) (T.scaledLabels u) ^ (12 : ℝ) /
              edist s u ^ ((1 / 24 : ℝ) * (12 : ℝ))) ∂μ =
        ∫⁻ f : C(I, ℝ), (⨆ (s : I) (u : I),
            edist (f s) (f u) ^ (12 : ℝ) /
              edist s u ^ ((1 / 24 : ℝ) * (12 : ℝ))) ∂P := by
      dsimp [P]
      exact (lintegral_map hQmeas Measurable.of_discrete).symm
    rw [hmap]
    exact hc P M hP
  have hpoint : ∀ T : IncrementTreeWithEdges n,
      (⨆ s : I, edist (T.scaledLabels s) (T.scaledLabels 0) ^ (12 : ℝ)) ≤
        ⨆ (s : I) (u : I),
          edist (T.scaledLabels s) (T.scaledLabels u) ^ (12 : ℝ) /
            edist s u ^ ((1 / 24 : ℝ) * (12 : ℝ)) := by
    intro T
    refine iSup_le fun s => ?_
    by_cases hs : s = 0
    · subst hs
      have hzero := scaledLabels_zero T
      simp [hzero, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 12)]
    · have hs0 : (0 : ℝ) < (s : ℝ) := by
        have hsne : (s : ℝ) ≠ 0 := by
          intro h
          apply hs
          exact Subtype.ext h
        exact lt_of_le_of_ne (unitInterval.nonneg s) (Ne.symm hsne)
      have hed : edist s (0 : I) = ENNReal.ofReal (s : ℝ) := by
        rw [edist_dist, Subtype.dist_eq, Real.dist_eq]
        simp [abs_of_nonneg (unitInterval.nonneg s)]
      have hden_pos : 0 < edist s (0 : I) ^ ((1 / 24 : ℝ) * (12 : ℝ)) := by
        rw [hed]
        refine ENNReal.rpow_pos_of_nonneg ?_ (by norm_num)
        rw [ENNReal.ofReal_pos]
        exact hs0
      have hden_ne : edist s (0 : I) ^ ((1 / 24 : ℝ) * (12 : ℝ)) ≠ 0 := hden_pos.ne'
      have hden_top : edist s (0 : I) ^ ((1 / 24 : ℝ) * (12 : ℝ)) ≠ ∞ := by
        rw [hed]
        exact ENNReal.rpow_ne_top_of_ne_zero
          (ENNReal.ofReal_pos.mpr hs0).ne' ENNReal.ofReal_ne_top
      have hden_le : edist s (0 : I) ^ ((1 / 24 : ℝ) * (12 : ℝ)) ≤ 1 := by
        have h1 : edist s (0 : I) ≤ 1 := by
          rw [hed]
          exact ENNReal.ofReal_le_one.mpr (unitInterval.le_one s)
        calc edist s (0 : I) ^ ((1 / 24 : ℝ) * (12 : ℝ))
            ≤ 1 ^ ((1 / 24 : ℝ) * (12 : ℝ)) :=
              ENNReal.rpow_le_rpow h1 (by norm_num)
          _ = 1 := by simp
      have hcancel : edist (T.scaledLabels s) (T.scaledLabels 0) ^ (12 : ℝ) =
          (edist (T.scaledLabels s) (T.scaledLabels 0) ^ (12 : ℝ) /
            edist s (0 : I) ^ ((1 / 24 : ℝ) * (12 : ℝ))) *
            edist s (0 : I) ^ ((1 / 24 : ℝ) * (12 : ℝ)) := by
        rw [ENNReal.div_mul_cancel hden_ne hden_top]
      calc edist (T.scaledLabels s) (T.scaledLabels 0) ^ (12 : ℝ)
          = (edist (T.scaledLabels s) (T.scaledLabels 0) ^ (12 : ℝ) /
              edist s (0 : I) ^ ((1 / 24 : ℝ) * (12 : ℝ))) *
              edist s (0 : I) ^ ((1 / 24 : ℝ) * (12 : ℝ)) := hcancel
        _ ≤ edist (T.scaledLabels s) (T.scaledLabels 0) ^ (12 : ℝ) /
              edist s (0 : I) ^ ((1 / 24 : ℝ) * (12 : ℝ)) := by
            calc _ ≤ (edist (T.scaledLabels s) (T.scaledLabels 0) ^ (12 : ℝ) /
                edist s (0 : I) ^ ((1 / 24 : ℝ) * (12 : ℝ))) * 1 := by gcongr
              _ = _ := mul_one _
        _ ≤ ⨆ (u : I), edist (T.scaledLabels s) (T.scaledLabels u) ^ (12 : ℝ) /
              edist s u ^ ((1 / 24 : ℝ) * (12 : ℝ)) :=
            le_iSup (fun u : I => edist (T.scaledLabels s) (T.scaledLabels u) ^ (12 : ℝ) /
              edist s u ^ ((1 / 24 : ℝ) * (12 : ℝ))) 0
        _ ≤ ⨆ (s' : I) (u : I), edist (T.scaledLabels s') (T.scaledLabels u) ^ (12 : ℝ) /
              edist s' u ^ ((1 / 24 : ℝ) * (12 : ℝ)) :=
            le_iSup (fun s' : I => ⨆ u : I,
              edist (T.scaledLabels s') (T.scaledLabels u) ^ (12 : ℝ) /
                edist s' u ^ ((1 / 24 : ℝ) * (12 : ℝ))) s
  calc ∫⁻ T : IncrementTreeWithEdges n,
        (⨆ s : I, edist (T.scaledLabels s) (T.scaledLabels 0) ^ (12 : ℝ)) ∂μ
      ≤ ∫⁻ T : IncrementTreeWithEdges n,
        (⨆ (s : I) (u : I),
          edist (T.scaledLabels s) (T.scaledLabels u) ^ (12 : ℝ) /
            edist s u ^ ((1 / 24 : ℝ) * (12 : ℝ))) ∂μ := lintegral_mono hpoint
    _ ≤ (c : ℝ≥0∞) * (M : ℝ≥0∞) := hQint
    _ = ((c * M : ℝ≥0) : ℝ≥0∞) := by norm_cast

private lemma c_pow_twelve {n : ℕ} :
    (((9 / (8 * (n : ℝ))) ^ (1 / 4 : ℝ)) ^ (12 : ℕ)) =
      (9 / (8 * (n : ℝ))) ^ (3 : ℕ) := by
  have h0 : 0 ≤ 9 / (8 * (n : ℝ)) := by positivity
  rw [show (12 : ℕ) = 4 * 3 by norm_num, pow_mul]
  have h4 : ((9 / (8 * (n : ℝ))) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) =
      (9 / (8 * (n : ℝ))) ^ (1 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0]
    norm_num
  rw [h4, Real.rpow_one]

private lemma bound_quotient_eq {n : ℕ} (hn : 1 ≤ n) {l C : ℝ} (hl : 0 < l) :
    C / (((9 / (8 * (n : ℝ))) ^ (1 / 4 : ℝ) * l) ^ (12 : ℕ)) =
      C * (8 / 9 : ℝ) ^ 3 * (n / l ^ 4) ^ 3 := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hl0 : l ≠ 0 := hl.ne'
  rw [mul_pow, c_pow_twelve]
  rw [div_pow, div_pow]
  field_simp [hn0, hl0]

/-- The probability that a uniform tree with `n` edges has a label of absolute value at least
`l` is at most a constant times `(n / l ^ 4) ^ 3`. -/
theorem exists_uniformLaw_exists_le_abs_label_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (l : ℝ), 0 < l →
      (uniformLaw (IncrementTreeWithEdges n) :
          Measure (IncrementTreeWithEdges n))
        {T | ∃ y ∈ T.1.vertexLabels 0, l ≤ |(y : ℝ)|} ≤
      ENNReal.ofReal (C * (n / l ^ 4) ^ 3) := by
  obtain ⟨K, hK⟩ := lintegral_sup_scaledLabels_rpow_le
  let K' : ℝ≥0 := K + 1
  refine ⟨(K' : ℝ) * (8 / 9 : ℝ) ^ 3, by positivity, ?_⟩
  intro n l hl
  let μ : Measure (IncrementTreeWithEdges n) := uniformLaw (IncrementTreeWithEdges n)
  by_cases hn : 1 ≤ n
  · let m : ℕ := 2 * n
    have hm : 0 < m := by omega
    let c : ℝ := (9 / (8 * (n : ℝ))) ^ (1 / 4 : ℝ)
    have hcpos : 0 < c := Real.rpow_pos_of_pos (by positivity) _
    let A : Set (IncrementTreeWithEdges n) :=
      {T | ∃ y ∈ T.1.vertexLabels 0, l ≤ |(y : ℝ)|}
    let F : IncrementTreeWithEdges n → ℝ≥0∞ := fun T =>
      ⨆ s : I, edist (T.scaledLabels s) (T.scaledLabels 0) ^ (12 : ℝ)
    have hA_sub : A ⊆ {T : IncrementTreeWithEdges n |
        ENNReal.ofReal (((c * l) ^ (12 : ℕ) : ℝ)) ≤ F T} := by
      intro T ⟨y, hy, hly⟩
      have hcont : y ∈ T.1.contourLabels 0 :=
        (IncrementTree.mem_contourLabels_iff T.1 0 y).2 hy
      rw [List.mem_iff_getElem] at hcont
      rcases hcont with ⟨i, hi_len, hi_get⟩
      have hlen : (T.1.contourLabels 0).length = m + 1 := by
        rw [IncrementTree.length_contourLabels, T.2]
      have hi_le : i ≤ m := by omega
      have hy_get : (T.1.contourLabels 0).getD i 0 = y := by
        rw [List.getD_eq_getElem _ _ hi_len, hi_get]
      by_cases him : i < m
      · let s : I := gridTime m hm i
        have hs_mul : ((m : ℕ) : ℝ) * (s : ℝ) = i := by
          simpa using mul_gridTime m hm i (by omega)
        have hz : T.scaledLabels s = c * (y : ℝ) := by
          have hsc := IncrementTreeWithEdges.scaledLabels_apply_of_eq T (i := i)
            (by simpa [m] using hi_le) (by simpa [m] using hs_mul)
          change T.scaledLabels s = c * (((T.1.contourLabels 0).getD i 0 : ℤ) : ℝ) at hsc
          rw [hy_get] at hsc
          exact hsc
        have hval : edist (T.scaledLabels s) (T.scaledLabels 0) ^ (12 : ℝ) =
            ENNReal.ofReal (|(T.scaledLabels s) - 0| ^ (12 : ℝ)) := by
          rw [edist_dist, Real.dist_eq, scaledLabels_zero T,
            ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
        have hpow : |(T.scaledLabels s) - 0| ^ (12 : ℝ) = (c * |(y : ℝ)|) ^ 12 := by
          rw [hz, sub_zero, abs_mul, abs_of_pos hcpos]
          rw [show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have hle_real : ((c * l) ^ (12 : ℕ) : ℝ) ≤
            |(T.scaledLabels s) - 0| ^ (12 : ℝ) := by
          rw [hpow]
          have hcl_le : c * l ≤ c * |(y : ℝ)| :=
            mul_le_mul_of_nonneg_left hly hcpos.le
          have hcl_nn : (0 : ℝ) ≤ c * l := by positivity
          exact pow_le_pow_left₀ hcl_nn hcl_le 12
        have hofle : ENNReal.ofReal (((c * l) ^ (12 : ℕ) : ℝ)) ≤
            edist (T.scaledLabels s) (T.scaledLabels 0) ^ (12 : ℝ) := by
          rw [hval]
          exact ENNReal.ofReal_le_ofReal hle_real
        exact hofle.trans (le_iSup (fun s : I =>
          edist (T.scaledLabels s) (T.scaledLabels 0) ^ (12 : ℝ)) s)
      · have hieq : i = m := by omega
        subst hieq
        have hget0 : (T.1.contourLabels 0).getD m 0 = 0 := by
          have h := contourLabels_getD_last T.1 0
          simpa [m, T.2] using h
        have hy0 : y = 0 := by rw [← hy_get, hget0]
        rw [hy0] at hly
        have : (0 : ℝ) < l := hl
        simp at hly
        linarith
    let R : ℝ≥0∞ := ENNReal.ofReal (((c * l) ^ (12 : ℕ) : ℝ))
    have hRpos : 0 < R := by
      refine ENNReal.ofReal_pos.mpr ?_
      positivity
    have hR0 : R ≠ 0 := hRpos.ne'
    have hRtop : R ≠ ∞ := ENNReal.ofReal_ne_top
    have hFmeas : Measurable F := Measurable.of_discrete
    have hmarkov : μ A ≤ (K' : ℝ≥0∞) / R := by
      calc μ A
          ≤ μ {T : IncrementTreeWithEdges n | R ≤ F T} := measure_mono hA_sub
        _ ≤ (∫⁻ T : IncrementTreeWithEdges n, F T ∂μ) / R :=
            meas_ge_le_lintegral_div hFmeas.aemeasurable hR0 hRtop
        _ ≤ (K' : ℝ≥0∞) / R := by
            gcongr
            calc ∫⁻ T, F T ∂μ ≤ (K : ℝ≥0∞) := hK n
              _ ≤ (K' : ℝ≥0∞) := by
                simp [K']
    have hright : (K' : ℝ≥0∞) / R =
        ENNReal.ofReal ((K' : ℝ) * (8 / 9 : ℝ) ^ 3 * (n / l ^ 4) ^ 3) := by
      calc (K' : ℝ≥0∞) / R
          = ENNReal.ofReal (K' : ℝ) / ENNReal.ofReal (((c * l) ^ (12 : ℕ) : ℝ)) := by
              rw [← ENNReal.ofReal_coe_nnreal]
        _ = ENNReal.ofReal ((K' : ℝ) / (((c * l) ^ (12 : ℕ) : ℝ))) := by
              rw [ENNReal.ofReal_div_of_pos (by positivity)]
        _ = ENNReal.ofReal ((K' : ℝ) * (8 / 9 : ℝ) ^ 3 * (n / l ^ 4) ^ 3) := by
              congr 1
              exact bound_quotient_eq hn hl
    rw [← hright]
    exact hmarkov
  · have hn0 : n = 0 := by omega
    subst hn0
    have hA : {T : IncrementTreeWithEdges 0 |
        ∃ y ∈ T.1.vertexLabels 0, l ≤ |(y : ℝ)|} = ∅ := by
      ext T
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨y, hy, hly⟩
      rcases T with ⟨T, hT⟩
      cases T with
      | nil =>
          simp at hy
          subst hy
          simp at hly
          linarith
      | node ε t s => simp [BinaryTree.numNodes] at hT
    rw [hA]
    simp

private lemma contourLabels_getD_zero (T : IncrementTree) (x : ℤ) :
    (T.contourLabels x).getD 0 x = x := by
  cases T <;> simp [IncrementTree.contourLabels]

private lemma list_getD_congr_of_lt {α : Type*} (l : List α) {n : ℕ}
    (h : n < l.length) (d d' : α) : l.getD n d = l.getD n d' := by
  rw [List.getD_eq_getElem _ _ h, List.getD_eq_getElem _ _ h]

private lemma numNodes_iterate_shift (T : IncrementTree) (k : ℕ) :
    (IncrementTree.shift^[k] T).numNodes = T.numNodes := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply', IncrementTree.numNodes_shift, ih]

private lemma contourLabels_succ_le (T : IncrementTree) (x : ℤ) :
    ∀ k, k + 1 < (T.contourLabels x).length →
      (T.contourLabels x).getD (k + 1) x ≤ (T.contourLabels x).getD k x + 1 := by
  induction T generalizing x with
  | nil =>
      intro k hk
      simp [IncrementTree.contourLabels] at hk
  | node ε t s iht ihs =>
      intro k hk
      set A := IncrementTree.contourLabels t (x + (ε : ℤ))
      set B := IncrementTree.contourLabels s x
      have hA_len : A.length = 2 * t.numNodes + 1 :=
        IncrementTree.length_contourLabels _ _
      have hB_len : B.length = 2 * s.numNodes + 1 :=
        IncrementTree.length_contourLabels _ _
      have hAB_len : (A ++ B).length = A.length + B.length := List.length_append
      have hcons_len : (IncrementTree.contourLabels (BinaryTree.node ε t s) x).length =
          1 + (A ++ B).length := by
        change (A ++ B).length + 1 = 1 + (A ++ B).length
        omega
      rcases k with _ | k
      · have hget0 : (IncrementTree.contourLabels (BinaryTree.node ε t s) x).getD 0 x = x := by
          change (x :: (A ++ B)).getD 0 x = x
          rfl
        have hget1 : (IncrementTree.contourLabels (BinaryTree.node ε t s) x).getD 1 x =
            x + (ε : ℤ) := by
          change (x :: (A ++ B)).getD 1 x = x + (ε : ℤ)
          rw [show (1 : ℕ) = 0 + 1 from rfl, List.getD_cons_succ]
          have hne : 0 < A.length := by rw [hA_len]; omega
          rw [List.getD_append _ _ _ _ hne]
          rw [list_getD_congr_of_lt A hne x (x + (ε : ℤ))]
          exact contourLabels_getD_zero t (x + (ε : ℤ))
        rw [hget0, hget1]
        have heps : (ε : ℤ) ≤ 1 := by cases ε <;> simp
        linarith
      · have hkA : k + 1 < (A ++ B).length := by
          rw [hcons_len] at hk
          omega
        have hget1 : (IncrementTree.contourLabels (BinaryTree.node ε t s) x).getD (k + 1) x =
            (A ++ B).getD k x := by
          change (x :: (A ++ B)).getD (k + 1) x = _
          rw [List.getD_cons_succ]
        have hget2 : (IncrementTree.contourLabels (BinaryTree.node ε t s) x).getD (k + 1 + 1) x =
            (A ++ B).getD (k + 1) x := by
          change (x :: (A ++ B)).getD ((k + 1) + 1) x = _
          rw [List.getD_cons_succ]
        rw [hget1, hget2]
        by_cases hA1 : k + 1 < A.length
        · have hk_ltA : k < A.length := by omega
          rw [List.getD_append _ _ _ _ hk_ltA, List.getD_append _ _ _ _ hA1]
          rw [list_getD_congr_of_lt A hk_ltA x (x + (ε : ℤ)),
            list_getD_congr_of_lt A hA1 x (x + (ε : ℤ))]
          exact iht (x + (ε : ℤ)) k hA1
        · by_cases hAeq : k + 1 = A.length
          · have hk_ltA : k < A.length := by omega
            rw [List.getD_append _ _ _ _ hk_ltA]
            rw [List.getD_append_right _ _ _ _ (by omega : A.length ≤ k + 1)]
            have hsub : k + 1 - A.length = 0 := by omega
            rw [hsub]
            have hk_eq : k = 2 * t.numNodes := by omega
            rw [list_getD_congr_of_lt A hk_ltA x (x + (ε : ℤ))]
            have hlast : A.getD k (x + (ε : ℤ)) = x + (ε : ℤ) := by
              rw [hk_eq]
              exact contourLabels_getD_last t (x + (ε : ℤ))
            rw [hlast, contourLabels_getD_zero s x]
            have heps : (-1 : ℤ) ≤ (ε : ℤ) := by cases ε <;> simp
            linarith
          · have hA_le_k : A.length ≤ k := by omega
            have hA_le_k1 : A.length ≤ k + 1 := by omega
            rw [List.getD_append_right _ _ _ _ hA_le_k,
              List.getD_append_right _ _ _ _ hA_le_k1]
            have hkB : k - A.length + 1 < B.length := by
              rw [hAB_len] at hkA
              omega
            have hsub : k + 1 - A.length = (k - A.length) + 1 := by omega
            rw [hsub]
            exact ihs x (k - A.length) hkB

private lemma contourLabels_le_succ_add (T : IncrementTree) (x : ℤ) :
    ∀ k, k + 1 < (T.contourLabels x).length →
      (T.contourLabels x).getD k x ≤ (T.contourLabels x).getD (k + 1) x + 1 := by
  intro k hk
  have hlen := IncrementTree.length_contourLabels T x
  have hk_le : k + 1 ≤ 2 * T.numNodes := by omega
  let k' := 2 * T.numNodes - (k + 1)
  have hk' : k' + 1 < (T.mirror.contourLabels x).length := by
    rw [IncrementTree.contourLabels_mirror, List.length_reverse, hlen]
    dsimp [k']
    omega
  have h := contourLabels_succ_le T.mirror x k' hk'
  have hrev1 : (T.mirror.contourLabels x).getD (k' + 1) x =
      (T.contourLabels x).getD k x := by
    rw [IncrementTree.contourLabels_mirror, List.getD_reverse]
    · congr 1
      rw [hlen]
      dsimp [k']
      omega
    · rw [hlen]
      dsimp [k']
      omega
  have hrev2 : (T.mirror.contourLabels x).getD k' x =
      (T.contourLabels x).getD (k + 1) x := by
    rw [IncrementTree.contourLabels_mirror, List.getD_reverse]
    · congr 1
      rw [hlen]
      dsimp [k']
      omega
    · rw [hlen]
      dsimp [k']
      omega
  rwa [hrev1, hrev2] at h

private noncomputable def minCornerLabel {n : ℕ} (hn : 1 ≤ n)
    (T : IncrementTreeWithEdges n) : ℤ :=
  Finset.inf' (Finset.range (2 * n))
    (Finset.nonempty_range_iff.mpr (by omega))
    (fun k => (T.1.contourLabels 0).getD k 0)

private lemma minCornerLabel_le {n : ℕ} (hn : 1 ≤ n)
    (T : IncrementTreeWithEdges n) {k : ℕ} (hk : k < 2 * n) :
    minCornerLabel hn T ≤ (T.1.contourLabels 0).getD k 0 := by
  unfold minCornerLabel
  exact Finset.inf'_le (fun j => (T.1.contourLabels 0).getD j 0)
    (Finset.mem_range.mpr hk)

private lemma minCornerLabel_le_last {n : ℕ} (hn : 1 ≤ n)
    (T : IncrementTreeWithEdges n) :
    minCornerLabel hn T ≤ (T.1.contourLabels 0).getD (2 * n) 0 := by
  have h0 : minCornerLabel hn T ≤ (T.1.contourLabels 0).getD 0 0 :=
    minCornerLabel_le hn T (by omega)
  have hlast : (T.1.contourLabels 0).getD (2 * n) 0 = 0 := by
    have h := contourLabels_getD_last T.1 0
    simpa [T.2] using h
  rw [hlast]
  have h0zero : (T.1.contourLabels 0).getD 0 0 = 0 := contourLabels_getD_zero T.1 0
  rwa [h0zero] at h0

private lemma exists_minCornerLabel_eq {n : ℕ} (hn : 1 ≤ n)
    (T : IncrementTreeWithEdges n) :
    ∃ k < 2 * n, minCornerLabel hn T = (T.1.contourLabels 0).getD k 0 := by
  obtain ⟨k, hk, hkeq⟩ := Finset.exists_mem_eq_inf'
    (s := Finset.range (2 * n))
    (Finset.nonempty_range_iff.mpr (by omega))
    (fun k => (T.1.contourLabels 0).getD k 0)
  exact ⟨k, Finset.mem_range.mp hk, hkeq⟩

private def allLabelsGt {n : ℕ} (δ : ℝ) (T : IncrementTreeWithEdges n) : Prop :=
  ∀ y ∈ T.1.vertexLabels 0, -δ < (y : ℝ)

private noncomputable instance instDecidableAllLabelsGt {n : ℕ} (δ : ℝ)
    (T : IncrementTreeWithEdges n) : Decidable (allLabelsGt δ T) :=
  Classical.propDecidable _

private lemma getD_mem_contourLabels (T : IncrementTree) {j : ℕ}
    (hj : j ≤ 2 * T.numNodes) :
    (T.contourLabels 0).getD j 0 ∈ T.contourLabels 0 := by
  have hlen : j < (T.contourLabels 0).length := by
    rw [IncrementTree.length_contourLabels]
    omega
  rw [List.getD_eq_getElem _ _ hlen]
  exact List.getElem_mem _

private lemma exists_mod_add_eq {m k i : ℕ} (hm : 0 < m) (hi : i < m) :
    ∃ j < m, (k + j) % m = i := by
  refine ⟨(i + m - k % m) % m, Nat.mod_lt _ hm, ?_⟩
  have hk : k % m < m := Nat.mod_lt _ hm
  rw [Nat.add_mod, Nat.mod_mod, Nat.add_mod_mod]
  have hcalc : k % m + (i + m - k % m) = i + m := by omega
  rw [hcalc, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

private lemma allLabelsGt_shift_iff {n : ℕ} (hn : 1 ≤ n) (δ : ℝ) (hδ : 0 < δ)
    (T : IncrementTreeWithEdges n) {k : ℕ} (hk : k < 2 * n) :
    allLabelsGt δ (IncrementTreeWithEdges.shift^[k] T) ↔
      ((T.1.contourLabels 0).getD k 0 : ℝ) < (minCornerLabel hn T : ℝ) + δ := by
  let m : ℕ := 2 * n
  have hm : 0 < m := by omega
  have hnumT : 1 ≤ T.1.numNodes := by rw [T.2]; exact hn
  have hshift : (IncrementTreeWithEdges.shift^[k] T).1 =
      IncrementTree.shift^[k] T.1 := IncrementTreeWithEdges.coe_iterate_shift T k
  have hkmod : k % (2 * T.1.numNodes) = k := by
    rw [T.2]
    exact Nat.mod_eq_of_lt hk
  constructor
  · intro hgood
    have hgood' : ∀ y ∈ (IncrementTree.shift^[k] T.1).vertexLabels 0,
        -δ < (y : ℝ) := by
      simpa [allLabelsGt, hshift] using hgood
    have hall : ∀ i < m,
        ((T.1.contourLabels 0).getD k 0 : ℝ) <
          ((T.1.contourLabels 0).getD i 0 : ℝ) + δ := by
      intro i hi
      obtain ⟨j, hj, hkj⟩ := exists_mod_add_eq hm hi
      have hget := IncrementTree.getD_contourLabels_iterate_shift T.1 hnumT k j
        (by omega)
      have hmem : ((IncrementTree.shift^[k] T.1).contourLabels 0).getD j 0 ∈
          (IncrementTree.shift^[k] T.1).vertexLabels 0 :=
        (IncrementTree.mem_contourLabels_iff _ 0 _).1
          (getD_mem_contourLabels (IncrementTree.shift^[k] T.1)
            (by rw [numNodes_iterate_shift T.1 k, T.2]; omega))
      have hg := hgood' _ hmem
      have hget' : ((IncrementTree.shift^[k] T.1).contourLabels 0).getD j 0 =
          (T.1.contourLabels 0).getD i 0 - (T.1.contourLabels 0).getD k 0 := by
        have h1 : (T.1.contourLabels 0).getD ((k + j) % (2 * T.1.numNodes)) 0 =
            (T.1.contourLabels 0).getD i 0 := by
          congr 1
          rw [T.2]
          simpa [m] using hkj
        have h2 : (T.1.contourLabels 0).getD (k % (2 * T.1.numNodes)) 0 =
            (T.1.contourLabels 0).getD k 0 := by
          congr 1
        rw [hget, h1, h2]
      rw [hget'] at hg
      have hg' : -δ < ((T.1.contourLabels 0).getD i 0 : ℝ) -
          ((T.1.contourLabels 0).getD k 0 : ℝ) := by
        simpa using hg
      linarith
    obtain ⟨i, hi, hmin⟩ := exists_minCornerLabel_eq hn T
    rw [hmin]
    exact hall i hi
  · intro hlt y hy
    have hy' : y ∈ (IncrementTree.shift^[k] T.1).vertexLabels 0 := by
      simpa [hshift] using hy
    have hcont : y ∈ (IncrementTree.shift^[k] T.1).contourLabels 0 :=
      (IncrementTree.mem_contourLabels_iff _ 0 y).2 hy'
    rw [List.mem_iff_getElem] at hcont
    rcases hcont with ⟨j, hj_len, hj_get⟩
    have hj_le : j ≤ m := by
      have hlen := IncrementTree.length_contourLabels (IncrementTree.shift^[k] T.1) 0
      have hnumS : (IncrementTree.shift^[k] T.1).numNodes = n := by
        simpa [hshift] using (IncrementTreeWithEdges.shift^[k] T).2
      omega
    have hy_get : ((IncrementTree.shift^[k] T.1).contourLabels 0).getD j 0 = y := by
      rw [List.getD_eq_getElem _ _ hj_len, hj_get]
    by_cases hjm : j < m
    · have hget := IncrementTree.getD_contourLabels_iterate_shift T.1 hnumT k j
        (by omega)
      have hget' : ((IncrementTree.shift^[k] T.1).contourLabels 0).getD j 0 =
          (T.1.contourLabels 0).getD ((k + j) % m) 0 -
            (T.1.contourLabels 0).getD k 0 := by
        have h1 : (T.1.contourLabels 0).getD ((k + j) % (2 * T.1.numNodes)) 0 =
            (T.1.contourLabels 0).getD ((k + j) % m) 0 := by
          congr 1
          rw [T.2]
        have h2 : (T.1.contourLabels 0).getD (k % (2 * T.1.numNodes)) 0 =
            (T.1.contourLabels 0).getD k 0 := by
          congr 1
        rw [hget, h1, h2]
      rw [hget'] at hy_get
      have hmod_lt : (k + j) % m < m := Nat.mod_lt _ hm
      have hmin_le : minCornerLabel hn T ≤
          (T.1.contourLabels 0).getD ((k + j) % m) 0 :=
        minCornerLabel_le hn T hmod_lt
      have hmin_real : (minCornerLabel hn T : ℝ) ≤
          ((T.1.contourLabels 0).getD ((k + j) % m) 0 : ℝ) := by
        exact_mod_cast hmin_le
      have hy_real : (y : ℝ) = ((T.1.contourLabels 0).getD ((k + j) % m) 0 : ℝ) -
          ((T.1.contourLabels 0).getD k 0 : ℝ) := by
        rw [← hy_get]
        push_cast
        ring
      rw [hy_real]
      linarith
    · have hjeq : j = m := by omega
      subst hjeq
      have hget := IncrementTree.getD_contourLabels_iterate_shift T.1 hnumT k m
        (by omega)
      have hmod2 : (k + m) % m = k := by
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hk]
      have hget0 : ((IncrementTree.shift^[k] T.1).contourLabels 0).getD m 0 = 0 := by
        have h' : ((IncrementTree.shift^[k] T.1).contourLabels 0).getD m 0 =
            (T.1.contourLabels 0).getD ((k + m) % m) 0 -
              (T.1.contourLabels 0).getD k 0 := by
          have h1 : (T.1.contourLabels 0).getD ((k + m) % (2 * T.1.numNodes)) 0 =
              (T.1.contourLabels 0).getD ((k + m) % m) 0 := by
            congr 1
            rw [T.2]
          have h2 : (T.1.contourLabels 0).getD (k % (2 * T.1.numNodes)) 0 =
              (T.1.contourLabels 0).getD k 0 := by
            congr 1
          rw [hget, h1, h2]
        rw [h', hmod2, sub_self]
      have hy0 : y = 0 := by rw [← hy_get, hget0]
      rw [hy0]
      simpa using hδ

private lemma sum_ite_one_eq_card_filter {α : Type*} [DecidableEq α]
    (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (∑ x ∈ s, if p x then (1 : ℝ) else 0) = ((s.filter p).card : ℝ) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.filter_insert]
      by_cases hp : p a
      · simp only [hp, ite_true]
        rw [ih, Finset.card_insert_of_notMem]
        · rw [Nat.cast_add, Nat.cast_one, add_comm]
        · exact fun h => ha (Finset.mem_filter.mp h).1
      · simp [hp, ih]

private noncomputable def nearMinCount {n : ℕ} (hn : 1 ≤ n) (δ : ℝ)
    (T : IncrementTreeWithEdges n) : ℕ :=
  ((Finset.range (2 * n)).filter fun k =>
    ((T.1.contourLabels 0).getD k 0 : ℝ) < (minCornerLabel hn T : ℝ) + δ).card

private lemma sum_indicator_allLabelsGt_shift_eq_nearMinCount
    {n : ℕ} (hn : 1 ≤ n) (δ : ℝ) (hδ : 0 < δ) (T : IncrementTreeWithEdges n) :
    (∑ k ∈ Finset.range (2 * n),
      if allLabelsGt δ (IncrementTreeWithEdges.shift^[k] T) then (1 : ℝ) else 0) =
      (nearMinCount hn δ T : ℝ) := by
  classical
  have hfilter : (Finset.range (2 * n)).filter
        (fun k => allLabelsGt δ (IncrementTreeWithEdges.shift^[k] T)) =
      (Finset.range (2 * n)).filter (fun k =>
        ((T.1.contourLabels 0).getD k 0 : ℝ) < (minCornerLabel hn T : ℝ) + δ) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hk, h⟩
      exact ⟨hk, (allLabelsGt_shift_iff hn δ hδ T hk).1 h⟩
    · rintro ⟨hk, h⟩
      exact ⟨hk, (allLabelsGt_shift_iff hn δ hδ T hk).2 h⟩
  rw [sum_ite_one_eq_card_filter]
  dsimp [nearMinCount]
  congr 1
  exact congrArg Finset.card hfilter

private lemma prob_good_eq_expect_count {n : ℕ} (hn : 1 ≤ n) (δ : ℝ) (hδ : 0 < δ) :
    (uniformLaw (IncrementTreeWithEdges n) : Measure (IncrementTreeWithEdges n)).real
        {T | allLabelsGt δ T} =
      ∫ T : IncrementTreeWithEdges n,
        (nearMinCount hn δ T : ℝ) / (2 * n : ℝ)
        ∂(uniformLaw (IncrementTreeWithEdges n) : Measure _) := by
  classical
  let μ : Measure (IncrementTreeWithEdges n) := uniformLaw (IncrementTreeWithEdges n)
  let G : Set (IncrementTreeWithEdges n) := {T | allLabelsGt δ T}
  let f : IncrementTreeWithEdges n → ℝ := G.indicator (fun _ => 1)
  have hf : ∀ k ∈ Finset.range (2 * n),
      ∫ T, (if allLabelsGt δ (IncrementTreeWithEdges.shift^[k] T) then (1 : ℝ) else 0) ∂μ =
        μ.real G := by
    intro k hk
    have hmap : μ.map (IncrementTreeWithEdges.shift^[k]) = μ := by
      have h := congrArg (fun ν : ProbabilityMeasure (IncrementTreeWithEdges n) =>
        (ν : Measure (IncrementTreeWithEdges n))) (uniformLaw_map_iterate_shift n k)
      simpa [μ] using h
    have hint : ∫ T, f (IncrementTreeWithEdges.shift^[k] T) ∂μ = ∫ T, f T ∂μ := by
      have h := integral_map (μ := μ) (φ := IncrementTreeWithEdges.shift^[k]) (f := f)
        Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable
      rw [hmap] at h
      exact h.symm
    have hleft : (fun T : IncrementTreeWithEdges n =>
        if allLabelsGt δ (IncrementTreeWithEdges.shift^[k] T) then (1 : ℝ) else 0) =
        fun T => f (IncrementTreeWithEdges.shift^[k] T) := by
      funext T
      by_cases h : allLabelsGt δ (IncrementTreeWithEdges.shift^[k] T) <;>
        simp [f, G, h]
    have hright : ∫ T, f T ∂μ = μ.real G := by
      dsimp [f]
      exact integral_indicator_one trivial
    rw [hleft, hint, hright]
  have hsum_int : ∫ T, (∑ k ∈ Finset.range (2 * n),
        if allLabelsGt δ (IncrementTreeWithEdges.shift^[k] T) then (1 : ℝ) else 0) ∂μ =
      ∑ k ∈ Finset.range (2 * n),
        ∫ T, (if allLabelsGt δ (IncrementTreeWithEdges.shift^[k] T) then (1 : ℝ) else 0) ∂μ := by
    rw [integral_finsetSum]
    intro k hk
    exact Integrable.of_finite
  have hsum_eq : ∫ T, (∑ k ∈ Finset.range (2 * n),
        if allLabelsGt δ (IncrementTreeWithEdges.shift^[k] T) then (1 : ℝ) else 0) ∂μ =
      ∫ T, (nearMinCount hn δ T : ℝ) ∂μ := by
    exact integral_congr_ae (Filter.Eventually.of_forall fun T =>
      sum_indicator_allLabelsGt_shift_eq_nearMinCount hn δ hδ T)
  have hInt : ∫ T, (nearMinCount hn δ T : ℝ) ∂μ = (2 * n : ℝ) * μ.real G := by
    calc ∫ T, (nearMinCount hn δ T : ℝ) ∂μ
        = ∫ T, (∑ k ∈ Finset.range (2 * n),
            if allLabelsGt δ (IncrementTreeWithEdges.shift^[k] T) then (1 : ℝ) else 0) ∂μ :=
            hsum_eq.symm
      _ = ∑ k ∈ Finset.range (2 * n),
            ∫ T, (if allLabelsGt δ (IncrementTreeWithEdges.shift^[k] T) then
        (1 : ℝ) else 0) ∂μ :=
            hsum_int
      _ = ∑ k ∈ Finset.range (2 * n), μ.real G := Finset.sum_congr rfl hf
      _ = (2 * n : ℝ) * μ.real G := by
            simp [Finset.sum_const, nsmul_eq_mul]
  have hmpos : (0 : ℝ) < (2 * n : ℝ) := by positivity
  calc μ.real G
      = ((2 * n : ℝ) * μ.real G) / (2 * n : ℝ) := by field_simp
    _ = (∫ T, (nearMinCount hn δ T : ℝ) ∂μ) / (2 * n : ℝ) := by rw [hInt]
    _ = ∫ T, (nearMinCount hn δ T : ℝ) / (2 * n : ℝ) ∂μ := by rw [integral_div]

private lemma tent_eq_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    tent x = 1 - x := by
  unfold tent
  rw [abs_of_nonneg hx0]
  exact max_eq_right (by linarith)

private lemma tent_eq_one_add {x : ℝ} (hx0 : -1 ≤ x) (hx1 : x ≤ 0) :
    tent x = 1 + x := by
  unfold tent
  rw [abs_of_nonpos hx1]
  have hx : 0 ≤ 1 - -x := by linarith
  rw [max_eq_right hx]
  ring

private lemma tent_eq_zero_of_one_le {x : ℝ} (hx : 1 ≤ x) : tent x = 0 := by
  unfold tent
  rw [abs_of_nonneg (by linarith)]
  exact max_eq_left (by linarith)

private lemma tent_eq_zero_of_le_neg_one {x : ℝ} (hx : x ≤ -1) : tent x = 0 := by
  unfold tent
  rw [abs_of_nonpos (by linarith)]
  exact max_eq_left (by linarith)

private lemma interpolate_cell_eq (N : ℕ) (hN : 0 < N) (a : ℕ → ℝ) {i : ℕ} (hi : i < N)
    {s : I}
    (hlo : (gridTime N hN i : ℝ) ≤ (s : ℝ))
    (hhi : (s : ℝ) ≤ (gridTime N hN (i + 1) : ℝ)) :
    interpolate N a s =
      (1 - ((N : ℝ) * (s : ℝ) - i)) * a i +
        ((N : ℝ) * (s : ℝ) - i) * a (i + 1) := by
  have hNs_lo : (i : ℝ) ≤ (N : ℝ) * (s : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg N)
    rw [mul_gridTime N hN i (by omega)] at h
    simpa using h
  have hNs_hi : (N : ℝ) * (s : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hhi (Nat.cast_nonneg N)
    rw [mul_gridTime N hN (i + 1) (by omega)] at h
    simpa using h
  let z : ℝ := (N : ℝ) * (s : ℝ) - i
  have hz0 : 0 ≤ z := by dsimp [z]; linarith
  have hz1 : z ≤ 1 := by
    dsimp [z]
    have h' : (N : ℝ) * (s : ℝ) ≤ (i : ℝ) + 1 := by simpa using hNs_hi
    linarith
  have hterm : ∀ k ∈ Finset.range (N + 1),
      a k * tent ((N : ℝ) * (s : ℝ) - k) =
        if k = i then a i * (1 - z) else if k = i + 1 then a (i + 1) * z else 0 := by
    intro k hk
    have hk_le : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases hki : k = i
    · subst hki
      simp [z, tent_eq_one_sub hz0 hz1]
    · by_cases hki1 : k = i + 1
      · subst hki1
        have hz' : (N : ℝ) * (s : ℝ) - (i + 1 : ℕ) = z - 1 := by
          dsimp [z]; push_cast; ring
        rw [hz', tent_eq_one_add (by linarith) (by linarith)]
        simp only [hki, ↓reduceIte]
        ring
      · have hzs : (N : ℝ) * (s : ℝ) = z + i := by dsimp [z]; ring
        have hzero : tent ((N : ℝ) * (s : ℝ) - k) = 0 := by
          by_cases hlt : k < i
          · apply tent_eq_zero_of_one_le
            have hki_ge : (k : ℝ) + 1 ≤ i := by exact_mod_cast (Nat.succ_le_of_lt hlt)
            rw [hzs]
            linarith
          · have hgt : i + 1 < k := by omega
            apply tent_eq_zero_of_le_neg_one
            have hik : (i : ℝ) + 2 ≤ k := by exact_mod_cast (Nat.succ_le_of_lt hgt)
            rw [hzs]
            linarith
        simp [hki, hki1, hzero]
  calc interpolate N a s
      = ∑ k ∈ Finset.range (N + 1), a k * tent ((N : ℝ) * (s : ℝ) - k) := rfl
    _ = ∑ k ∈ ({i, i + 1} : Finset ℕ), a k * tent ((N : ℝ) * (s : ℝ) - k) := by
        symm
        refine Finset.sum_subset ?_ ?_
        · intro k hk
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk ⊢
          rcases hk with rfl | rfl
          · exact Finset.mem_range.mpr (by omega)
          · exact Finset.mem_range.mpr (by omega)
        · intro k hk hknot
          rw [Finset.mem_insert, Finset.mem_singleton] at hknot
          have h1 : k ≠ i := by intro h; exact hknot (by simp [h])
          have h2 : k ≠ i + 1 := by intro h; exact hknot (by simp [h])
          rw [hterm k hk]
          simp only [h1, h2, ↓reduceIte]
    _ = a i * (1 - z) + a (i + 1) * z := by
        rw [Finset.sum_pair (by omega)]
        rw [hterm i (Finset.mem_range.mpr (by omega)),
          hterm (i + 1) (Finset.mem_range.mpr (by omega))]
        simp
    _ = (1 - ((N : ℝ) * (s : ℝ) - i)) * a i +
          ((N : ℝ) * (s : ℝ) - i) * a (i + 1) := by
        dsimp [z]
        ring

private lemma scaledLabels_cell_eq {n : ℕ} (hn : 1 ≤ n)
    (T : IncrementTreeWithEdges n) {i : ℕ} (hi : i < 2 * n) {s : I}
    (hlo : (gridTime (2 * n) (by omega) i : ℝ) ≤ (s : ℝ))
    (hhi : (s : ℝ) ≤ (gridTime (2 * n) (by omega) (i + 1) : ℝ)) :
    ∃ lam : ℝ, 0 ≤ lam ∧ lam ≤ 1 ∧
      T.scaledLabels s =
        (1 - lam) * T.scaledLabels (gridTime (2 * n) (by omega) i) +
          lam * T.scaledLabels (gridTime (2 * n) (by omega) (i + 1)) := by
  let N : ℕ := 2 * n
  have hm : 0 < N := by dsimp [N]; omega
  let c : ℝ := (9 / (8 * (n : ℝ))) ^ (1 / 4 : ℝ)
  let a : ℕ → ℝ := fun k => ((T.1.contourLabels 0).getD k 0 : ℝ)
  let lam : ℝ := (N : ℝ) * (s : ℝ) - i
  have hNs_lo : (i : ℝ) ≤ (N : ℝ) * (s : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg N)
    rw [mul_gridTime N hm i (by omega)] at h
    simpa [N] using h
  have hNs_hi : (N : ℝ) * (s : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hhi (Nat.cast_nonneg N)
    rw [mul_gridTime N hm (i + 1) (by omega)] at h
    simpa [N] using h
  have hlam0 : 0 ≤ lam := by dsimp [lam]; linarith
  have hlam1 : lam ≤ 1 := by
    dsimp [lam]
    have h' : (N : ℝ) * (s : ℝ) ≤ (i : ℝ) + 1 := by simpa using hNs_hi
    linarith
  refine ⟨lam, hlam0, hlam1, ?_⟩
  have hzi : T.scaledLabels (gridTime (2 * n) (by omega) i) = c * a i := by
    have hsc := IncrementTreeWithEdges.scaledLabels_apply_of_eq T (i := i)
      (by simpa [N] using le_of_lt hi)
      (by simpa [N] using mul_gridTime N hm i (by omega))
    simpa [c, a] using hsc
  have hzi1 : T.scaledLabels (gridTime (2 * n) (by omega) (i + 1)) = c * a (i + 1) := by
    have hsc := IncrementTreeWithEdges.scaledLabels_apply_of_eq T (i := i + 1)
      (by simpa [N] using (by omega : i + 1 ≤ 2 * n))
      (by simpa [N] using mul_gridTime N hm (i + 1) (by omega))
    simpa [c, a] using hsc
  have hs_eq : T.scaledLabels s = c * ((1 - lam) * a i + lam * a (i + 1)) := by
    change c * interpolate (2 * n) a s = _
    rw [interpolate_cell_eq N hm a hi hlo hhi]
  calc T.scaledLabels s
      = c * ((1 - lam) * a i + lam * a (i + 1)) := hs_eq
    _ = (1 - lam) * (c * a i) + lam * (c * a (i + 1)) := by ring
    _ = (1 - lam) * T.scaledLabels (gridTime (2 * n) (by omega) i) +
          lam * T.scaledLabels (gridTime (2 * n) (by omega) (i + 1)) := by
        rw [← hzi, ← hzi1]

private lemma exists_cell_gridTime (N : ℕ) (hN : 0 < N) (s : I) :
    ∃ i < N, gridTime N hN i ≤ s ∧
      s ≤ gridTime N hN (i + 1) := by
  by_cases hs1 : (s : ℝ) = 1
  · refine ⟨N - 1, by omega, ?_, ?_⟩
    · change (gridTime N hN (N - 1) : ℝ) ≤ (s : ℝ)
      rw [gridTime_coe N hN (N - 1) (by omega)]
      rw [hs1, div_le_one (by exact_mod_cast hN)]
      exact_mod_cast (by omega : N - 1 ≤ N)
    · have hsub : N - 1 + 1 = N := by omega
      rw [hsub]
      change (s : ℝ) ≤ (gridTime N hN N : ℝ)
      rw [gridTime_coe N hN N le_rfl, div_self (by exact_mod_cast hN.ne'), hs1]
  · have hs_lt : (s : ℝ) < 1 := lt_of_le_of_ne (unitInterval.le_one s) hs1
    let i : ℕ := ⌊(N : ℝ) * (s : ℝ)⌋₊
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hNs_lt : (N : ℝ) * (s : ℝ) < (N : ℝ) := by
      nlinarith [hNpos, hs_lt]
    have hi : i < N := (Nat.floor_lt' hN.ne').2 (by simpa using hNs_lt)
    refine ⟨i, hi, ?_, ?_⟩
    · have hfloor_le : (i : ℝ) ≤ (N : ℝ) * (s : ℝ) := by
        dsimp [i]
        exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) (unitInterval.nonneg s))
      change (gridTime N hN i : ℝ) ≤ (s : ℝ)
      rw [gridTime_coe N hN i (Nat.le_of_lt hi), div_le_iff₀ (by exact_mod_cast hN)]
      simpa [mul_comm] using hfloor_le
    · have hfloor_lt : (N : ℝ) * (s : ℝ) < ((i : ℕ) : ℝ) + 1 := by
        dsimp [i]
        simpa using Nat.lt_floor_add_one ((N : ℝ) * (s : ℝ))
      change (s : ℝ) ≤ (gridTime N hN (i + 1) : ℝ)
      rw [gridTime_coe N hN (i + 1) (by omega), le_div_iff₀ (by exact_mod_cast hN)]
      push_cast
      nlinarith

private noncomputable def pathMin (z : C(I, ℝ)) : ℝ := sInf (Set.range z)

private lemma bddBelow_range_coe (z : C(I, ℝ)) : BddBelow (Set.range z) := by
  have h := isCompact_univ.bddBelow_image (z.continuous.continuousOn (s := Set.univ))
  simpa [Set.image_univ] using h

private lemma pathMin_le (z : C(I, ℝ)) (t : I) : pathMin z ≤ z t := by
  unfold pathMin
  exact csInf_le (bddBelow_range_coe z) ⟨t, rfl⟩

private lemma exists_pathMin_eq (z : C(I, ℝ)) : ∃ t : I, pathMin z = z t := by
  have hcompact : IsCompact (Set.range z) := isCompact_range z.continuous
  obtain ⟨y, hy⟩ := hcompact.exists_isLeast ⟨z 0, ⟨0, rfl⟩⟩
  rcases hy.1 with ⟨t, rfl⟩
  refine ⟨t, le_antisymm ?_ ?_⟩
  · exact pathMin_le z t
  · exact le_csInf ⟨z 0, ⟨0, rfl⟩⟩ (fun b hb => hy.2 hb)

private noncomputable def goodVolume (a : ℝ) (z : C(I, ℝ)) : Set I :=
  {t : I | z t < pathMin z + a}

private lemma volume_goodVolume_le_count {n : ℕ} (hn : 1 ≤ n)
    (δ a : ℝ) (hδ : 2 ≤ δ)
    (hac : a = δ * ((9 / (8 * (n : ℝ))) ^ (1 / 4 : ℝ)) / 2)
    (T : IncrementTreeWithEdges n) :
    volume.real (goodVolume a T.scaledLabels) ≤
      (nearMinCount hn δ T : ℝ) / (2 * n : ℝ) := by
  let m : ℕ := 2 * n
  have hm : 0 < m := by omega
  let c : ℝ := (9 / (8 * (n : ℝ))) ^ (1 / 4 : ℝ)
  have hcpos : 0 < c := Real.rpow_pos_of_pos (by positivity) _
  let minL : ℤ := minCornerLabel hn T
  let z := T.scaledLabels
  have hpath_le_min : pathMin z ≤ c * (minL : ℝ) := by
    obtain ⟨kmin, hkmin, hkmin_eq⟩ := exists_minCornerLabel_eq hn T
    have hkm_mul : ((m : ℕ) : ℝ) * (gridTime m hm kmin : ℝ) = kmin :=
      mul_gridTime m hm kmin (by omega)
    have hz_k : z (gridTime m hm kmin) = c * (minL : ℝ) := by
      have hsc := IncrementTreeWithEdges.scaledLabels_apply_of_eq T (i := kmin)
        (by simpa [m] using Nat.le_of_lt hkmin) (by simpa [m] using hkm_mul)
      have hmin_eq : (T.1.contourLabels 0).getD kmin 0 = minL := hkmin_eq.symm
      rw [hmin_eq] at hsc
      simpa [c, z] using hsc
    calc pathMin z ≤ z (gridTime m hm kmin) := pathMin_le z _
      _ = c * (minL : ℝ) := hz_k
  have hcounted : ∀ (t : I), t ∈ goodVolume a z → ∀ (i : ℕ), i < m →
      (gridTime m hm i : ℝ) ≤ (t : ℝ) →
      (t : ℝ) ≤ (gridTime m hm (i + 1) : ℝ) →
      ((T.1.contourLabels 0).getD i 0 : ℝ) < (minL : ℝ) + δ := by
    intro t ht i hi hloR hhiR
    obtain ⟨lam, hlam0, hlam1, hcombo⟩ :=
      scaledLabels_cell_eq hn T (i := i) (by simpa [m] using hi) hloR hhiR
    have hz_lt : z t < c * (minL : ℝ) + a := by
      have ht' : z t < pathMin z + a := ht
      linarith
    let zi := z (gridTime m hm i)
    let zi1 := z (gridTime m hm (i + 1))
    have hmin_combo : min zi zi1 ≤ z t := by
      have hzt : z t = (1 - lam) * zi + lam * zi1 := by simpa [zi, zi1, z] using hcombo
      rw [hzt]
      rcases le_total zi zi1 with hle | hle
      · rw [min_eq_left hle]
        nlinarith
      · rw [min_eq_right hle]
        nlinarith
    have hsome : zi < c * (minL : ℝ) + a ∨ zi1 < c * (minL : ℝ) + a := by
      rcases le_total zi zi1 with hle | hle
      · left
        rw [min_eq_left hle] at hmin_combo
        linarith
      · right
        rw [min_eq_right hle] at hmin_combo
        linarith
    have hzi_eq : zi = c * ((T.1.contourLabels 0).getD i 0 : ℝ) := by
      have hsc := IncrementTreeWithEdges.scaledLabels_apply_of_eq T (i := i)
        (by simpa [m] using Nat.le_of_lt hi)
        (by simpa [m] using mul_gridTime m hm i (by omega))
      simpa [c, z, zi] using hsc
    have hzi1_eq : zi1 = c * ((T.1.contourLabels 0).getD (i + 1) 0 : ℝ) := by
      have hsc := IncrementTreeWithEdges.scaledLabels_apply_of_eq T (i := i + 1)
        (by simpa [m] using (by omega : i + 1 ≤ 2 * n))
        (by simpa [m] using mul_gridTime m hm (i + 1) (by omega))
      simpa [c, z, zi1] using hsc
    rcases hsome with h | h
    · rw [hzi_eq] at h
      have hdiv : ((T.1.contourLabels 0).getD i 0 : ℝ) < (minL : ℝ) + δ / 2 := by
        have h' : c * ((T.1.contourLabels 0).getD i 0 : ℝ) <
            c * ((minL : ℝ) + δ / 2) := by
          calc c * ((T.1.contourLabels 0).getD i 0 : ℝ)
              < c * (minL : ℝ) + a := h
            _ = c * ((minL : ℝ) + δ / 2) := by rw [hac]; ring
        nlinarith
      linarith
    · rw [hzi1_eq] at h
      have hdiv : ((T.1.contourLabels 0).getD (i + 1) 0 : ℝ) < (minL : ℝ) + δ / 2 := by
        have h' : c * ((T.1.contourLabels 0).getD (i + 1) 0 : ℝ) <
            c * ((minL : ℝ) + δ / 2) := by
          calc c * ((T.1.contourLabels 0).getD (i + 1) 0 : ℝ)
              < c * (minL : ℝ) + a := h
            _ = c * ((minL : ℝ) + δ / 2) := by rw [hac]; ring
        nlinarith
      have hadj := contourLabels_le_succ_add T.1 0 i
        (by
          have hlen := IncrementTree.length_contourLabels T.1 0
          have hnum : T.1.numNodes = n := T.2
          rw [hlen, hnum]
          omega)
      have hadj' : ((T.1.contourLabels 0).getD i 0 : ℝ) ≤
          ((T.1.contourLabels 0).getD (i + 1) 0 : ℝ) + 1 := by
        exact_mod_cast hadj
      linarith
  let filtered := (Finset.range m).filter (fun i =>
    ((T.1.contourLabels 0).getD i 0 : ℝ) < (minL : ℝ) + δ)
  have hcover : goodVolume a z ⊆
      ⋃ i ∈ filtered,
        Set.Icc (gridTime m hm i) (gridTime m hm (i + 1)) := by
    intro t ht
    obtain ⟨i, hi, hlo, hhi⟩ := exists_cell_gridTime m hm t
    have hcond : ((T.1.contourLabels 0).getD i 0 : ℝ) < (minL : ℝ) + δ :=
      hcounted t ht i hi hlo hhi
    simp only [Set.mem_iUnion]
    refine ⟨i, ?_, ?_⟩
    · simp only [filtered, Finset.mem_filter, Finset.mem_range]
      exact ⟨hi, hcond⟩
    · exact ⟨hlo, hhi⟩
  have hS_le_enn : volume (goodVolume a z) ≤
      ENNReal.ofReal (((filtered.card : ℕ) : ℝ) * (m : ℝ)⁻¹) := by
    calc volume (goodVolume a z)
        ≤ volume (⋃ i ∈ filtered,
            Set.Icc (gridTime m hm i)
              (gridTime m hm (i + 1))) := measure_mono hcover
      _ ≤ ∑ i ∈ filtered, volume (Set.Icc (gridTime m hm i)
            (gridTime m hm (i + 1))) := measure_biUnion_finset_le _ _
      _ = ∑ i ∈ filtered, ENNReal.ofReal ((m : ℝ)⁻¹) := by
            refine Finset.sum_congr rfl fun i hi_mem => ?_
            rw [unitInterval.volume_Icc]
            congr 1
            have hi_lt : i < m := Finset.mem_range.mp (Finset.mem_filter.mp hi_mem).1
            have hi_le : i ≤ m := Nat.le_of_lt hi_lt
            have hi1_le : i + 1 ≤ m := Nat.succ_le_of_lt hi_lt
            rw [gridTime_coe m hm (i + 1) hi1_le, gridTime_coe m hm i hi_le]
            have hmreal : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
            field_simp [hmreal]
            norm_num
      _ = ENNReal.ofReal (((filtered.card : ℕ) : ℝ) * (m : ℝ)⁻¹) := by
            rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (by positivity)]
  have hvol_real : volume.real (goodVolume a z) ≤
      (((filtered.card : ℕ) : ℝ) * (m : ℝ)⁻¹) := by
    change (volume (goodVolume a z)).toReal ≤ _
    calc (volume (goodVolume a z)).toReal
        ≤ (ENNReal.ofReal (((filtered.card : ℕ) : ℝ) * (m : ℝ)⁻¹)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hS_le_enn
      _ = (((filtered.card : ℕ) : ℝ) * (m : ℝ)⁻¹) :=
          ENNReal.toReal_ofReal (by positivity)
  simpa [nearMinCount, filtered, minL, m, div_eq_mul_inv, z] using hvol_real

private lemma volume_unitInterval_isOpenPosMeasure :
    (volume : Measure I).IsOpenPosMeasure := by
  constructor
  intro U hU hUne
  rcases hUne with ⟨t, ht⟩
  rw [unitInterval.volume_apply]
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
  rw [Set.image_preimage_eq_inter_range, Subtype.range_coe]
  have hc : (t : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact t.property
  exact (((hV.inter isOpen_Ioo).measure_pos volume (mem_closure_iff.mp hc V hV ht)).trans_le
    (measure_mono (Set.inter_subset_inter_right _ Set.Ioo_subset_Icc_self))).ne'

private noncomputable def phiKernel (a : ℝ) (z : C(I, ℝ)) (t : I) : ℝ :=
  min 1 (max 0 ((pathMin z + a - z t) / a))

private noncomputable def phi (a : ℝ) (z : C(I, ℝ)) : ℝ :=
  ∫ t : I, phiKernel a z t ∂volume

private lemma phiKernel_nonneg (a : ℝ) (z : C(I, ℝ)) (t : I) :
    0 ≤ phiKernel a z t := by
  unfold phiKernel
  exact le_min zero_le_one (le_max_left _ _)

private lemma phiKernel_le_one (a : ℝ) (z : C(I, ℝ)) (t : I) :
    phiKernel a z t ≤ 1 := by
  unfold phiKernel
  exact min_le_left _ _

private lemma continuous_pathMin : Continuous pathMin := by
  have h := isCompact_univ.continuous_sInf
    (f := fun (z : C(I, ℝ)) (t : I) => z t) continuous_eval
  convert h using 1
  ext z
  simp [pathMin]

private lemma continuous_phiKernel_left (a : ℝ) (z : C(I, ℝ)) :
    Continuous (fun t : I => phiKernel a z t) := by
  have hnum : Continuous (fun t : I => (pathMin z + a - z t) / a) :=
    ((continuous_const.sub z.continuous).div_const a)
  have hmax : Continuous (fun t : I => max 0 ((pathMin z + a - z t) / a)) :=
    continuous_const.max hnum
  exact continuous_const.min hmax

private lemma abs_clamp_sub_le (x y : ℝ) :
    |min 1 (max 0 x) - min 1 (max 0 y)| ≤ |x - y| := by
  have hmax : |max 0 x - max 0 y| ≤ |x - y| := by
    simpa [max_comm] using abs_max_sub_max_le_abs x y 0
  have hmin := abs_min_sub_min_le_max (1 : ℝ) (max 0 x) 1 (max 0 y)
  calc |min 1 (max 0 x) - min 1 (max 0 y)|
      ≤ max |(1 : ℝ) - 1| |max 0 x - max 0 y| := hmin
    _ = |max 0 x - max 0 y| := by simp
    _ ≤ |x - y| := hmax

private lemma abs_pathMin_sub_le (z w : C(I, ℝ)) :
    |pathMin z - pathMin w| ≤ dist z w := by
  have hz : pathMin z ≤ pathMin w + dist z w := by
    obtain ⟨tw, htw⟩ := exists_pathMin_eq w
    calc pathMin z ≤ z tw := pathMin_le z tw
      _ ≤ w tw + dist z w := by
        have h := ContinuousMap.dist_apply_le_dist (f := z) (g := w) tw
        rw [Real.dist_eq, abs_le] at h
        linarith
      _ = pathMin w + dist z w := by rw [← htw]
  have hw : pathMin w ≤ pathMin z + dist z w := by
    obtain ⟨tz, htz⟩ := exists_pathMin_eq z
    calc pathMin w ≤ w tz := pathMin_le w tz
      _ ≤ z tz + dist z w := by
        have h := ContinuousMap.dist_apply_le_dist (f := w) (g := z) tz
        rw [Real.dist_eq, abs_le] at h
        linarith [dist_comm z w]
      _ = pathMin z + dist z w := by rw [← htz]
  rw [abs_le]
  constructor <;> linarith

private lemma abs_phiKernel_sub_le {a : ℝ} (ha : 0 < a) (z w : C(I, ℝ)) (t : I) :
    |phiKernel a z t - phiKernel a w t| ≤ (2 / a) * dist z w := by
  have hclamp := abs_clamp_sub_le ((pathMin z + a - z t) / a)
    ((pathMin w + a - w t) / a)
  have hpath := abs_pathMin_sub_le z w
  have heval : |z t - w t| ≤ dist z w := by
    have h := ContinuousMap.dist_apply_le_dist (f := z) (g := w) t
    rwa [Real.dist_eq] at h
  have hnum : |(pathMin z + a - z t) / a - (pathMin w + a - w t) / a| ≤
      (2 / a) * dist z w := by
    have habs : |(pathMin z + a - z t) - (pathMin w + a - w t)| ≤ 2 * dist z w := by
      have heq : (pathMin z + a - z t) - (pathMin w + a - w t) =
          (pathMin z - pathMin w) - (z t - w t) := by ring
      rw [heq]
      calc |(pathMin z - pathMin w) - (z t - w t)|
          ≤ |pathMin z - pathMin w| + |z t - w t| := abs_sub _ _
        _ ≤ dist z w + dist z w := add_le_add hpath heval
        _ = 2 * dist z w := by ring
    rw [← sub_div, abs_div, abs_of_pos ha, div_le_iff₀ ha]
    calc |(pathMin z + a - z t) - (pathMin w + a - w t)|
        ≤ 2 * dist z w := habs
      _ = (2 / a * dist z w) * a := by field_simp [ha.ne']
  unfold phiKernel
  exact hclamp.trans hnum

private lemma integrable_phiKernel {a : ℝ} (_ha : 0 < a) (z : C(I, ℝ)) :
    Integrable (fun t : I => phiKernel a z t) volume := by
  have hcont : Continuous (fun t : I => phiKernel a z t) :=
    continuous_phiKernel_left a z
  refine Integrable.of_bound hcont.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (phiKernel_nonneg a z t)]
  exact phiKernel_le_one a z t

private lemma abs_phi_sub_le {a : ℝ} (ha : 0 < a) (z w : C(I, ℝ)) :
    |phi a z - phi a w| ≤ (2 / a) * dist z w := by
  have hintz := integrable_phiKernel ha z
  have hintw := integrable_phiKernel ha w
  have hdiff_int : Integrable (fun t : I => |phiKernel a z t - phiKernel a w t|) volume :=
    (hintz.sub hintw).abs
  have hconst_int : Integrable (fun _ : I => (2 / a) * dist z w) volume := integrable_const _
  have hsub_int : ∫ t : I, (phiKernel a z t - phiKernel a w t) ∂volume =
      phi a z - phi a w := by
    unfold phi
    rw [integral_sub hintz hintw]
  calc |phi a z - phi a w|
      = |∫ t : I, (phiKernel a z t - phiKernel a w t) ∂volume| := by rw [hsub_int]
    _ ≤ ∫ t : I, |phiKernel a z t - phiKernel a w t| ∂volume := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (f := fun t : I => phiKernel a z t - phiKernel a w t)
    _ ≤ ∫ t : I, (2 / a) * dist z w ∂volume :=
        integral_mono hdiff_int hconst_int (fun t => abs_phiKernel_sub_le ha z w t)
    _ = (2 / a) * dist z w := by simp

private lemma continuous_phi {a : ℝ} (ha : 0 < a) : Continuous (phi a) := by
  rw [Metric.continuous_iff]
  intro z ε hε
  refine ⟨ε * a / 2, by positivity, fun w hw => ?_⟩
  have h := abs_phi_sub_le ha w z
  have hdist : dist w z < ε * a / 2 := by simpa [dist_comm] using hw
  have hmul : (2 / a) * dist w z < ε := by
    calc (2 / a) * dist w z < (2 / a) * (ε * a / 2) := by
          exact mul_lt_mul_of_pos_left hdist (by positivity)
      _ = ε := by field_simp [ha.ne']
  have hclose : |phi a w - phi a z| < ε := lt_of_le_of_lt h hmul
  simpa [Real.dist_eq, abs_sub_comm] using hclose

private lemma phi_nonneg (a : ℝ) (z : C(I, ℝ)) : 0 ≤ phi a z := by
  unfold phi
  exact integral_nonneg fun t => phiKernel_nonneg a z t

private lemma phi_le_one {a : ℝ} (ha : 0 < a) (z : C(I, ℝ)) : phi a z ≤ 1 := by
  unfold phi
  calc (∫ t : I, phiKernel a z t ∂volume)
      ≤ ∫ t : I, (1 : ℝ) ∂volume :=
        integral_mono (integrable_phiKernel ha z) (integrable_const 1)
          (fun t => phiKernel_le_one a z t)
    _ = 1 := by simp

private lemma phi_le_goodVolume {a : ℝ} (ha : 0 < a) (z : C(I, ℝ)) :
    phi a z ≤ volume.real (goodVolume a z) := by
  have hmeas : MeasurableSet (goodVolume a z) := by
    exact (isOpen_lt z.continuous continuous_const).measurableSet
  let ind : I → ℝ := (goodVolume a z).indicator (fun _ => 1)
  have hpt : ∀ t : I, phiKernel a z t ≤ ind t := by
    intro t
    by_cases ht : z t < pathMin z + a
    · have hmem : t ∈ goodVolume a z := ht
      rw [show ind t = 1 by simp [ind, hmem]]
      exact phiKernel_le_one a z t
    · have hnot : t ∉ goodVolume a z := ht
      have hle : pathMin z + a ≤ z t := le_of_not_gt ht
      have hnon : (pathMin z + a - z t) / a ≤ 0 := by
        refine div_nonpos_of_nonpos_of_nonneg ?_ ha.le
        linarith
      have hmax0 : max 0 ((pathMin z + a - z t) / a) = 0 := max_eq_left hnon
      have hker : phiKernel a z t = 0 := by
        unfold phiKernel
        rw [hmax0]
        simp
      rw [show ind t = 0 by simp [ind, hnot], hker]
  have hind_meas : AEStronglyMeasurable ind volume :=
    (measurable_const.indicator hmeas).aestronglyMeasurable
  have hind : Integrable ind volume := by
    refine Integrable.of_bound hind_meas 1 (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs]
    by_cases ht : t ∈ goodVolume a z <;> simp [ind, ht, abs_of_nonneg]
  calc phi a z = ∫ t : I, phiKernel a z t ∂volume := rfl
    _ ≤ ∫ t : I, ind t ∂volume :=
        integral_mono (integrable_phiKernel ha z) hind hpt
    _ = volume.real (goodVolume a z) := integral_indicator_one hmeas

private lemma phi_pos {a : ℝ} (ha : 0 < a) (z : C(I, ℝ)) : 0 < phi a z := by
  have _ := volume_unitInterval_isOpenPosMeasure
  obtain ⟨t0, ht0⟩ := exists_pathMin_eq z
  have hker0 : phiKernel a z t0 = 1 := by
    unfold phiKernel
    have hsub : pathMin z + a - z t0 = a := by rw [ht0]; ring
    rw [hsub, div_self ha.ne']
    simp
  have hcont : Continuous (fun t : I => phiKernel a z t) :=
    continuous_phiKernel_left a z
  have hint := integrable_phiKernel ha z
  exact integral_pos_of_integrable_nonneg_nonzero hcont hint
    (fun t => phiKernel_nonneg a z t) (by rw [hker0]; norm_num)

private noncomputable def phiBCF {a : ℝ} (ha : 0 < a) :
    (C(I, ℝ) × C(I, ℝ)) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    { toFun := fun p => phi a p.2
      continuous_toFun := (continuous_phi ha).comp continuous_snd }
    1 (by
      intro p q
      change |phi a p.2 - phi a q.2| ≤ 1
      rw [abs_le]
      have hp0 := phi_nonneg a p.2
      have hp1 := phi_le_one ha p.2
      have hq0 := phi_nonneg a q.2
      have hq1 := phi_le_one ha q.2
      constructor <;> linarith)

private lemma integral_phi_scaledCodeLaw_eq {a : ℝ} (ha : 0 < a) (n : ℕ) :
    (∫ T : IncrementTreeWithEdges n, phi a (T.scaledLabels)
        ∂(uniformLaw (IncrementTreeWithEdges n) : Measure _)) =
      ∫ p : C(I, ℝ) × C(I, ℝ), phi a p.2 ∂(scaledCodeLaw n : Measure _) := by
  rw [scaledCodeLaw, ProbabilityMeasure.toMeasure_map]
  exact (integral_map
    (μ := (uniformLaw (IncrementTreeWithEdges n) :
      Measure (IncrementTreeWithEdges n)))
    (φ := IncrementTreeWithEdges.scaledCode)
    (f := fun p : C(I, ℝ) × C(I, ℝ) => phi a p.2)
    Measurable.of_discrete.aemeasurable
    ((continuous_phi ha).comp continuous_snd).aestronglyMeasurable).symm

private lemma tendsto_integral_phi_scaledCodeLaw {a : ℝ} (ha : 0 < a)
    {μ : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))} (hμ : IsScaledCodeLimit μ) :
    Tendsto (fun n : ℕ =>
        ∫ p : C(I, ℝ) × C(I, ℝ), phi a p.2 ∂(scaledCodeLaw n : Measure _))
      atTop
      (𝓝 (∫ p : C(I, ℝ) × C(I, ℝ), phi a p.2 ∂(μ : Measure _))) := by
  have h := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℝ).1
    hμ.tendsto (phiBCF ha)
  simpa [phiBCF] using h

private lemma a_eq_delta_mul_c {ε : ℝ} {n : ℕ} (hn : 1 ≤ n) :
    ε * (9 / 8 : ℝ) ^ (1 / 4 : ℝ) / 2 =
      (ε * (n : ℝ) ^ (1 / 4 : ℝ)) * (9 / (8 * (n : ℝ))) ^ (1 / 4 : ℝ) / 2 := by
  have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hc0 : 0 ≤ 9 / (8 * (n : ℝ)) := by positivity
  have hmul : (n : ℝ) ^ (1 / 4 : ℝ) * (9 / (8 * (n : ℝ))) ^ (1 / 4 : ℝ) =
      (9 / 8 : ℝ) ^ (1 / 4 : ℝ) := by
    rw [← Real.mul_rpow hn0 hc0]
    congr 1
    have hnne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    field_simp [hnne]
  rw [← hmul]
  ring

private def zeroIncrementTree : ℕ → IncrementTree
  | 0 => .nil
  | n + 1 => BinaryTree.node (0 : SignType) .nil (zeroIncrementTree n)

private lemma numNodes_zeroIncrementTree : ∀ n : ℕ,
    (zeroIncrementTree n).numNodes = n
  | 0 => rfl
  | n + 1 => by
      simp [zeroIncrementTree, BinaryTree.numNodes, numNodes_zeroIncrementTree n]

private lemma mem_vertexLabels_zeroIncrementTree :
    ∀ (n : ℕ) (y : ℤ), y ∈ (zeroIncrementTree n).vertexLabels 0 → y = 0
  | 0, y, hy => by
      simpa [zeroIncrementTree, IncrementTree.vertexLabels] using hy
  | n + 1, y, hy => by
      simp only [zeroIncrementTree, IncrementTree.vertexLabels_node, Multiset.mem_add] at hy
      rcases hy with hy | hy
      · simpa [IncrementTree.vertexLabels] using hy
      · exact mem_vertexLabels_zeroIncrementTree n y hy

private lemma uniformLaw_real_pos_of_mem {n : ℕ}
    {S : Set (IncrementTreeWithEdges n)} {T : IncrementTreeWithEdges n} (hT : T ∈ S) :
    0 < (uniformLaw (IncrementTreeWithEdges n) : Measure (IncrementTreeWithEdges n)).real S := by
  classical
  let _ : Fintype (IncrementTreeWithEdges n) := Fintype.ofFinite _
  let μ : Measure (IncrementTreeWithEdges n) := uniformLaw (IncrementTreeWithEdges n)
  have hS : MeasurableSet S := trivial
  have hlin : ∫⁻ T, S.indicator (fun _ => (1 : ℝ≥0∞)) T ∂μ = μ S :=
    lintegral_indicator_one hS
  have hsum_pos : 0 < ∑ T : IncrementTreeWithEdges n,
      S.indicator (fun _ => (1 : ℝ≥0∞)) T := by
    calc (0 : ℝ≥0∞) < S.indicator (fun _ => (1 : ℝ≥0∞)) T := by
          simp [Set.indicator_of_mem hT]
      _ ≤ ∑ T : IncrementTreeWithEdges n, S.indicator (fun _ => (1 : ℝ≥0∞)) T :=
          Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ T)
  have hμpos : 0 < μ S := by
    rw [← hlin]
    dsimp [μ]
    rw [lintegral_uniformLaw]
    exact ENNReal.div_pos hsum_pos.ne' (ENNReal.natCast_ne_top _)
  change 0 < (μ S).toReal
  exact ENNReal.toReal_pos hμpos.ne' (measure_ne_top _ _)

private lemma exists_b_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ b < 1 ∧ ∀ n : ℕ, 1 ≤ n →
      (uniformLaw (IncrementTreeWithEdges n) : Measure (IncrementTreeWithEdges n)).real
        {T | ∃ y ∈ T.1.vertexLabels 0, (y : ℝ) ≤ -(ε * (n : ℝ) ^ (1 / 4 : ℝ))} ≤ 1 - b := by
  classical
  obtain ⟨μ, hμ⟩ := exists_isScaledCodeLimit
  let a : ℝ := ε * (9 / 8 : ℝ) ^ (1 / 4 : ℝ) / 2
  have ha : 0 < a := by
    dsimp [a]
    have h1 : 0 < (9 / 8 : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    positivity
  let m0 : ℝ := ∫ p : C(I, ℝ) × C(I, ℝ), phi a p.2 ∂(μ : Measure _)
  have hint_m : Integrable (fun p : C(I, ℝ) × C(I, ℝ) => phi a p.2) (μ : Measure _) := by
    refine Integrable.of_bound
      ((continuous_phi ha).comp continuous_snd).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (phi_nonneg a p.2)]
    exact phi_le_one ha p.2
  have hm_pos : 0 < m0 := by
    rw [integral_pos_iff_support_of_nonneg (μ := (μ : Measure _))
      (f := fun p : C(I, ℝ) × C(I, ℝ) => phi a p.2)
      (fun p => phi_nonneg a p.2) hint_m]
    have hsupp : Function.support (fun p : C(I, ℝ) × C(I, ℝ) => phi a p.2) = Set.univ := by
      ext p
      simp only [Function.mem_support, Set.mem_univ, iff_true]
      exact (phi_pos ha p.2).ne'
    rw [hsupp]
    simp
  have hm_le_one : m0 ≤ 1 := by
    calc m0 ≤ ∫ p : C(I, ℝ) × C(I, ℝ), (1 : ℝ) ∂(μ : Measure _) :=
          integral_mono hint_m (integrable_const 1) (fun p => phi_le_one ha p.2)
      _ = 1 := by simp
  let e : ℕ → ℝ := fun n => ∫ T : IncrementTreeWithEdges n,
      phi a (T.scaledLabels) ∂(uniformLaw (IncrementTreeWithEdges n) : Measure _)
  have he_tend : Tendsto e atTop (𝓝 m0) := by
    have h := tendsto_integral_phi_scaledCodeLaw ha hμ
    exact h.congr' (Filter.Eventually.of_forall fun n =>
      (integral_phi_scaledCodeLaw_eq ha n).symm)
  have hδ_tend : Tendsto (fun n : ℕ => ε * (n : ℝ) ^ (1 / 4 : ℝ)) atTop atTop := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 4 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
        tendsto_natCast_atTop_atTop
    exact Tendsto.const_mul_atTop hε h1
  have hlarge_ev : ∀ᶠ n : ℕ in atTop,
      2 ≤ ε * (n : ℝ) ^ (1 / 4 : ℝ) ∧ m0 / 2 < e n := by
    filter_upwards [hδ_tend.eventually (eventually_ge_atTop 2),
      he_tend.eventually (eventually_gt_nhds (by linarith [hm_pos] : m0 / 2 < m0))] with n h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hlarge_ev
  let n0 : ℕ := max N 2
  have hn0 : 2 ≤ n0 := le_max_right _ _
  have hlarge : ∀ n : ℕ, n0 ≤ n →
      (uniformLaw (IncrementTreeWithEdges n) : Measure (IncrementTreeWithEdges n)).real
        {T | ∃ y ∈ T.1.vertexLabels 0, (y : ℝ) ≤ -(ε * (n : ℝ) ^ (1 / 4 : ℝ))} ≤
        1 - m0 / 2 := by
    intro n hn
    have hn1 : 1 ≤ n := by omega
    have hpair := hN n (le_trans (le_max_left _ _) hn)
    obtain ⟨hδ2, he_lt⟩ := hpair
    have he_ge : m0 / 2 ≤ e n := le_of_lt he_lt
    let δ : ℝ := ε * (n : ℝ) ^ (1 / 4 : ℝ)
    have hδpos : 0 < δ := by
      dsimp [δ]
      have h1 : 0 < (n : ℝ) ^ (1 / 4 : ℝ) :=
        Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < n)) _
      positivity
    let μn : Measure (IncrementTreeWithEdges n) := uniformLaw (IncrementTreeWithEdges n)
    have hac : a = δ * ((9 / (8 * (n : ℝ))) ^ (1 / 4 : ℝ)) / 2 := by
      dsimp [a, δ]
      exact a_eq_delta_mul_c hn1
    have hgood_ge : m0 / 2 ≤ μn.real {T | allLabelsGt δ T} := by
      have hle_int : e n ≤ μn.real {T | allLabelsGt δ T} := by
        dsimp [e, μn]
        calc ∫ T : IncrementTreeWithEdges n, phi a (T.scaledLabels)
              ∂(uniformLaw (IncrementTreeWithEdges n) : Measure _)
            ≤ ∫ T : IncrementTreeWithEdges n,
                volume.real (goodVolume a (T.scaledLabels))
                ∂(uniformLaw (IncrementTreeWithEdges n) : Measure _) := by
                refine integral_mono Integrable.of_finite Integrable.of_finite
                  (fun T => phi_le_goodVolume ha (T.scaledLabels))
          _ ≤ ∫ T : IncrementTreeWithEdges n,
                (nearMinCount hn1 δ T : ℝ) / (2 * n : ℝ)
                ∂(uniformLaw (IncrementTreeWithEdges n) : Measure _) := by
                refine integral_mono Integrable.of_finite Integrable.of_finite
                  (fun T => volume_goodVolume_le_count hn1 δ a hδ2 hac T)
          _ = μn.real {T | allLabelsGt δ T} :=
                (prob_good_eq_expect_count hn1 δ hδpos).symm
      linarith
    have hcomp : {T : IncrementTreeWithEdges n |
          ∃ y ∈ T.1.vertexLabels 0, (y : ℝ) ≤ -δ} =
        {T | allLabelsGt δ T}ᶜ := by
      ext T
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, allLabelsGt]
      constructor
      · rintro ⟨y, hy, hle⟩ hgt
        exact (not_lt.mpr hle) (hgt y hy)
      · intro hnot
        by_contra hnone
        apply hnot
        intro y hy
        exact lt_of_not_ge fun hle => hnone ⟨y, hy, hle⟩
    have hEeq : μn.real {T : IncrementTreeWithEdges n |
          ∃ y ∈ T.1.vertexLabels 0, (y : ℝ) ≤ -δ} =
        1 - μn.real {T | allLabelsGt δ T} := by
      rw [hcomp, measureReal_compl (s := {T : IncrementTreeWithEdges n |
        allLabelsGt δ T}) MeasurableSet.of_discrete]
      simp
    calc μn.real {T : IncrementTreeWithEdges n |
          ∃ y ∈ T.1.vertexLabels 0, (y : ℝ) ≤ -δ}
        = 1 - μn.real {T | allLabelsGt δ T} := hEeq
      _ ≤ 1 - m0 / 2 := by linarith
  let small : Finset ℕ := Finset.Icc 1 (n0 - 1)
  have hsmall_ne : small.Nonempty := Finset.nonempty_Icc.mpr (by omega : 1 ≤ n0 - 1)
  let p : ℕ → ℝ := fun n =>
    (uniformLaw (IncrementTreeWithEdges n) : Measure (IncrementTreeWithEdges n)).real
      {T | allLabelsGt (ε * (n : ℝ) ^ (1 / 4 : ℝ)) T}
  have hp_pos : ∀ n ∈ small, 0 < p n := by
    intro n hn_mem
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn_mem).1
    have hδpos : 0 < ε * (n : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 : 0 < (n : ℝ) ^ (1 / 4 : ℝ) :=
        Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < n)) _
      positivity
    let T0 : IncrementTreeWithEdges n :=
      ⟨zeroIncrementTree n, numNodes_zeroIncrementTree n⟩
    have hT0mem : T0 ∈ {T : IncrementTreeWithEdges n |
        allLabelsGt (ε * (n : ℝ) ^ (1 / 4 : ℝ)) T} := by
      intro y hy
      have hy0 : y = 0 := mem_vertexLabels_zeroIncrementTree n y hy
      rw [hy0, Int.cast_zero]
      linarith
    exact uniformLaw_real_pos_of_mem hT0mem
  let bsmall : ℝ := small.inf' hsmall_ne p
  have hbsmall_pos : 0 < bsmall := by
    obtain ⟨nstar, hnstar_mem, hnstar_eq⟩ := Finset.exists_mem_eq_inf' hsmall_ne p
    dsimp [bsmall]
    rw [hnstar_eq]
    exact hp_pos nstar hnstar_mem
  let b : ℝ := min (m0 / 2) bsmall
  refine ⟨b, ?_, ?_, ?_⟩
  · exact lt_min (by linarith [hm_pos]) hbsmall_pos
  · exact lt_of_le_of_lt (min_le_left _ _) (by linarith [hm_le_one])
  · intro n hn1
    let μn : Measure (IncrementTreeWithEdges n) := uniformLaw (IncrementTreeWithEdges n)
    let δ : ℝ := ε * (n : ℝ) ^ (1 / 4 : ℝ)
    have hδpos : 0 < δ := by
      dsimp [δ]
      have h1 : 0 < (n : ℝ) ^ (1 / 4 : ℝ) :=
        Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < n)) _
      positivity
    have hcomp : {T : IncrementTreeWithEdges n |
          ∃ y ∈ T.1.vertexLabels 0, (y : ℝ) ≤ -δ} =
        {T | allLabelsGt δ T}ᶜ := by
      ext T
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, allLabelsGt]
      constructor
      · rintro ⟨y, hy, hle⟩ hgt
        exact (not_lt.mpr hle) (hgt y hy)
      · intro hnot
        by_contra hnone
        apply hnot
        intro y hy
        exact lt_of_not_ge fun hle => hnone ⟨y, hy, hle⟩
    have hEeq : μn.real {T : IncrementTreeWithEdges n |
          ∃ y ∈ T.1.vertexLabels 0, (y : ℝ) ≤ -δ} = 1 - p n := by
      rw [hcomp, measureReal_compl (s := {T : IncrementTreeWithEdges n |
        allLabelsGt δ T}) MeasurableSet.of_discrete]
      simp [p, δ, μn]
    rw [show {T : IncrementTreeWithEdges n |
        ∃ y ∈ T.1.vertexLabels 0, (y : ℝ) ≤ -(ε * (n : ℝ) ^ (1 / 4 : ℝ))} =
        {T : IncrementTreeWithEdges n |
        ∃ y ∈ T.1.vertexLabels 0, (y : ℝ) ≤ -δ} from rfl, hEeq]
    by_cases hnlt : n < n0
    · have hn_mem : n ∈ small := Finset.mem_Icc.mpr ⟨hn1, by omega⟩
      have hbs_le : bsmall ≤ p n := Finset.inf'_le p hn_mem
      have hb_le : b ≤ p n := le_trans (min_le_right _ _) hbs_le
      linarith
    · have hn_ge : n0 ≤ n := by omega
      have hE_large := hlarge n hn_ge
      have hb_le : b ≤ m0 / 2 := min_le_left _ _
      have hrew : ({T : IncrementTreeWithEdges n |
            ∃ y ∈ T.1.vertexLabels 0, (y : ℝ) ≤ -δ} :
            Set (IncrementTreeWithEdges n)) =
          {T : IncrementTreeWithEdges n |
            ∃ y ∈ T.1.vertexLabels 0, (y : ℝ) ≤ -(ε * (n : ℝ) ^ (1 / 4 : ℝ))} := rfl
      rw [hrew, hEeq] at hE_large
      exact le_trans hE_large (by linarith)

private lemma half_mul_le_one_sub_exp_neg {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    z / 2 ≤ 1 - Real.exp (-z) := by
  have hexp : 1 + z ≤ Real.exp z := by linarith [Real.add_one_le_exp z]
  have hpos : 0 < 1 + z := by linarith
  have hinv : (Real.exp z)⁻¹ ≤ (1 + z)⁻¹ := inv_anti₀ hpos hexp
  have hden : (0 : ℝ) < 1 + z := hpos
  have h1 : 1 - (1 + z)⁻¹ = z / (1 + z) := by
    have hne : 1 + z ≠ 0 := hpos.ne'
    rw [eq_div_iff hne]
    calc (1 - (1 + z)⁻¹) * (1 + z)
        = (1 + z) - 1 := by rw [sub_mul, one_mul, inv_mul_cancel₀ hne]
      _ = z := by ring
  have h2 : z / 2 ≤ z / (1 + z) := by
    exact div_le_div_of_nonneg_left hz0 hpos (by linarith)
  rw [Real.exp_neg]
  calc z / 2 ≤ z / (1 + z) := h2
    _ = 1 - (1 + z)⁻¹ := h1.symm
    _ ≤ 1 - (Real.exp z)⁻¹ := by linarith

private lemma n_div_l4_eq_inv_x4 {n : ℕ} (hn : 1 ≤ n) {l : ℝ} (_hl : 0 < l) :
    (n : ℝ) / l ^ 4 = ((l / (n : ℝ) ^ (1 / 4 : ℝ)) ^ 4)⁻¹ := by
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hrpos : 0 < (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hnpos _
  have hr4 : ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = (n : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnpos.le]
    norm_num
  have hx4 : (l / (n : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = l ^ 4 / (n : ℝ) := by
    rw [div_pow, hr4]
  rw [hx4, inv_div]

/-- **All labels stay above `-l` with a probability bounded below.** For
`l ≥ ε n ^ (1 / 4)`, the labels of a uniform tree with `n` edges and root label `0` are all
greater than `-l` with a probability at least `exp (-C n / l ^ 4)`, where `C` depends on `ε`
only. -/
theorem exists_uniformLaw_exists_label_le_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (l : ℝ), 0 < l →
      ε * (n : ℝ) ^ (1 / 4 : ℝ) ≤ l →
      (uniformLaw (IncrementTreeWithEdges n) :
          Measure (IncrementTreeWithEdges n))
        {T | ∃ y ∈ T.1.vertexLabels 0, (y : ℝ) ≤ -l} ≤
      ENNReal.ofReal (1 - Real.exp (-(C * (n / l ^ 4)))) := by
  obtain ⟨C1, hC1pos, hC1⟩ := exists_uniformLaw_exists_le_abs_label_le
  obtain ⟨b, hbpos, hblt1, hb⟩ := exists_b_bound hε
  let x0 : ℝ := max 1 (2 * C1)
  let C : ℝ := max 1 (x0 * Real.log (1 / b))
  have hx0pos : 0 < x0 := by dsimp [x0]; positivity
  have hCpos : 0 < C := by
    have h : 1 ≤ C := le_max_left (1 : ℝ) (x0 * Real.log (1 / b))
    linarith
  refine ⟨C, hCpos, ?_⟩
  intro n l hl hδ_le
  let μ : Measure (IncrementTreeWithEdges n) := uniformLaw (IncrementTreeWithEdges n)
  let E : Set (IncrementTreeWithEdges n) :=
    {T | ∃ y ∈ T.1.vertexLabels 0, (y : ℝ) ≤ -l}
  by_cases hn0 : n = 0
  · subst hn0
    have hE : E = ∅ := by
      ext T
      simp only [E, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨y, hy, hle⟩
      rcases T with ⟨T, hT⟩
      cases T with
      | nil =>
          simp at hy
          subst hy
          simp at hle
          linarith
      | node ε t s => simp [BinaryTree.numNodes] at hT
    rw [show {T : IncrementTreeWithEdges 0 |
        ∃ y ∈ T.1.vertexLabels 0, (y : ℝ) ≤ -l} = E from rfl, hE]
    have hrhs : ENNReal.ofReal (1 - Real.exp (-(C * (((0 : ℕ) : ℝ) / l ^ 4)))) = 0 := by
      simp
    rw [hrhs]
    simp
  · have hn1 : 1 ≤ n := by omega
    have hnpos : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    let r : ℝ := (n : ℝ) ^ (1 / 4 : ℝ)
    have hrpos : 0 < r := Real.rpow_pos_of_pos hnpos _
    let x : ℝ := l / r
    have hxpos : 0 < x := by dsimp [x]; positivity
    have hεx : ε ≤ x := by
      dsimp [x]
      rw [le_div_iff₀ hrpos]
      simpa [r] using hδ_le
    let z : ℝ := (n : ℝ) / l ^ 4
    have hz_eq : z = (x ^ 4)⁻¹ := by
      dsimp [z, x]
      exact n_div_l4_eq_inv_x4 hn1 hl
    have hzpos : 0 < z := by
      dsimp [z]; positivity
    let Abs : Set (IncrementTreeWithEdges n) :=
      {T | ∃ y ∈ T.1.vertexLabels 0, l ≤ |(y : ℝ)|}
    have hsub_abs : E ⊆ Abs := by
      rintro T ⟨y, hy, hle⟩
      refine ⟨y, hy, ?_⟩
      rw [abs_of_nonpos (by linarith)]
      linarith
    have hE_abs : μ.real E ≤ C1 * (n / l ^ 4) ^ 3 := by
      have hAbs_enn := hC1 n l hl
      have hAbs_real : μ.real Abs ≤ C1 * (n / l ^ 4) ^ 3 := by
        change (μ Abs).toReal ≤ C1 * (n / l ^ 4) ^ 3
        calc (μ Abs).toReal
            ≤ (ENNReal.ofReal (C1 * (n / l ^ 4) ^ 3)).toReal :=
              ENNReal.toReal_mono ENNReal.ofReal_ne_top hAbs_enn
          _ = C1 * (n / l ^ 4) ^ 3 := ENNReal.toReal_ofReal (by positivity)
      exact le_trans (measureReal_mono hsub_abs) hAbs_real
    let Eδ : Set (IncrementTreeWithEdges n) :=
      {T | ∃ y ∈ T.1.vertexLabels 0, (y : ℝ) ≤ -(ε * r)}
    have hsub_delta : E ⊆ Eδ := by
      rintro T ⟨y, hy, hle⟩
      exact ⟨y, hy, by linarith⟩
    have hE_b : μ.real E ≤ 1 - b := by
      have hδ_real : μ.real Eδ ≤ 1 - b := by
        dsimp [Eδ, μ, r]
        exact hb n hn1
      exact le_trans (measureReal_mono hsub_delta) hδ_real
    have hz_eq_div : z = n / l ^ 4 := rfl
    by_cases hxlarge : x0 ≤ x ^ 4
    · have hz_le_one : z ≤ 1 := by
        rw [hz_eq]
        exact inv_le_one_of_one_le₀ (a := x ^ 4) (by
          have h : 1 ≤ x0 := by dsimp [x0]; exact le_max_left _ _
          exact le_trans h hxlarge)
      have hx4pos : 0 < x ^ 4 := by positivity
      have h2C_le_x4 : 2 * C1 ≤ x ^ 4 := by
        have h : 2 * C1 ≤ x0 := by dsimp [x0]; exact le_max_right _ _
        exact le_trans h hxlarge
      have hz_le_inv : z ≤ 1 / (2 * C1) := by
        have h := one_div_le_one_div_of_le (by positivity : 0 < 2 * C1) h2C_le_x4
        simpa [hz_eq, one_div] using h
      have hC1z_le_half : C1 * z ≤ 1 / 2 := by
        have h := mul_le_mul_of_nonneg_left hz_le_inv hC1pos.le
        have h' : C1 * (1 / (2 * C1)) = 1 / 2 := by
          field_simp [hC1pos.ne']
        linarith
      have hC1z2_le_half : C1 * z ^ 2 ≤ 1 / 2 := by
        calc C1 * z ^ 2 = (C1 * z) * z := by ring
          _ ≤ (1 / 2) * 1 := by gcongr
          _ = 1 / 2 := by norm_num
      have hC1z3_le_halfz : C1 * z ^ 3 ≤ z / 2 := by
        calc C1 * z ^ 3 = (C1 * z ^ 2) * z := by ring
          _ ≤ (1 / 2) * z := by gcongr
          _ = z / 2 := by ring
      have hz0 : 0 ≤ z := hzpos.le
      have hhalf := half_mul_le_one_sub_exp_neg hz0 hz_le_one
      have hCge1 : 1 ≤ C := le_max_left (1 : ℝ) (x0 * Real.log (1 / b))
      have hCz_ge : z ≤ C * z := by
        calc z = 1 * z := by ring
          _ ≤ C * z := mul_le_mul_of_nonneg_right hCge1 hz0
      have hexp_le : Real.exp (-(C * z)) ≤ Real.exp (-z) :=
        Real.exp_le_exp.mpr (by linarith)
      have htarget : C1 * z ^ 3 ≤ 1 - Real.exp (-(C * z)) := by
        linarith
      have hzbound : z = n / l ^ 4 := hz_eq_div
      have hE_abs_z : μ.real E ≤ C1 * z ^ 3 := by simpa [hzbound] using hE_abs
      have hreal : μ.real E ≤ 1 - Real.exp (-(C * (n / l ^ 4))) := by
        simpa [hzbound] using le_trans hE_abs_z htarget
      rw [← MeasureTheory.ofReal_measureReal (μ := μ) (s := E)]
      exact ENNReal.ofReal_le_ofReal hreal
    · have hxlt : x ^ 4 < x0 := lt_of_not_ge hxlarge
      have hx4pos : 0 < x ^ 4 := by positivity
      have hz_gt : 1 / x0 < z := by
        have h := one_div_lt_one_div_of_lt hx4pos hxlt
        simpa [hz_eq, one_div] using h
      have hlog_pos : 0 < Real.log (1 / b) := by
        exact Real.log_pos (one_lt_one_div hbpos hblt1)
      have hCdiv : Real.log (1 / b) ≤ C / x0 := by
        rw [le_div_iff₀ hx0pos]
        have hmax : x0 * Real.log (1 / b) ≤ C := le_max_right (1 : ℝ) (x0 * Real.log (1 / b))
        rwa [mul_comm] at hmax
      have hCz_ge : Real.log (1 / b) ≤ C * z := by
        have h1 : 1 / x0 ≤ z := le_of_lt hz_gt
        have h2 : C * (1 / x0) ≤ C * z := mul_le_mul_of_nonneg_left h1 hCpos.le
        have h3 : C * (1 / x0) = C / x0 := by ring
        linarith
      have hexp_le_b : Real.exp (-(C * z)) ≤ b := by
        have hlog_exp : Real.exp (-(Real.log (1 / b))) = b := by
          rw [Real.exp_neg, Real.exp_log (by positivity : (0 : ℝ) < 1 / b)]
          field_simp [hbpos.ne']
        calc Real.exp (-(C * z))
            ≤ Real.exp (-(Real.log (1 / b))) := Real.exp_le_exp.mpr (by linarith)
          _ = b := hlog_exp
      have hreal : μ.real E ≤ 1 - Real.exp (-(C * (n / l ^ 4))) := by
        have hzbound : z = n / l ^ 4 := hz_eq_div
        have hb_le : 1 - b ≤ 1 - Real.exp (-(C * (n / l ^ 4))) := by
          rw [← hzbound]
          linarith
        exact le_trans hE_b hb_le
      rw [← MeasureTheory.ofReal_measureReal (μ := μ) (s := E)]
      exact ENNReal.ofReal_le_ofReal hreal

end BrownianMap

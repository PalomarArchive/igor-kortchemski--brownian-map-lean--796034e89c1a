/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Geometry.AncestralLine
public import BrownianMap.Snake.ScaledCode
public import BrownianMap.Snake.ThinLevel
public import BrownianMap.Quadrangulations.SubtreeMass
public import BrownianMap.Snake.LimitTransfer
public import BrownianMap.Snake.CodeLimit
public import BrownianMap.Quadrangulations.UniformIncrementTree
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Topology.Bases

/-!
# Mass near all levels in the subtrees above a point

We show that, for a limit of the rescaled codes of uniform increment trees, almost surely, for every
time `q` and every height `h`, at every level `x` below the label of the ancestor at height `h`
and above some label in the subtree above it, the mass of the points of this subtree with label at
most `x + ε` whose ancestor segment stays above `x` is large compared to `ε ^ (7 / 2)` as
`ε → 0`. -/

@[expose] public section

open Filter Topology MeasureTheory BGW BGW.ContinuumTrees.Coding
open scoped unitInterval ENNReal

namespace BrownianMap

private noncomputable def thinGamma : ℝ := (9 / 8 : ℝ) ^ (1 / 4 : ℝ)

private lemma thinGamma_pos : 0 < thinGamma := by
  unfold thinGamma
  exact Real.rpow_pos_of_pos (by norm_num) _

private lemma weight_tsum_div_self {n : ℕ} :
    (∑' T : IncrementTree, if T.numNodes = n then T.weight else 0) /
      (∑' T : IncrementTree, if T.numNodes = n then T.weight else 0) = 1 := by
  have h := IncrementTreeWithEdges.lintegral_uniformLaw_eq n (fun _ => 1)
  have h1 : (∫⁻ T, (1 : ℝ≥0∞) ∂(uniformLaw (IncrementTreeWithEdges n) :
      Measure (IncrementTreeWithEdges n))) = 1 := by
    simp [lintegral_const, measure_univ]
  simp only [mul_one] at h
  rw [← h, h1]

private lemma weight_tsum_ne_zero {n : ℕ} :
    (∑' T : IncrementTree, if T.numNodes = n then T.weight else 0) ≠ 0 := by
  intro h0
  have h := weight_tsum_div_self (n := n)
  rw [h0] at h
  simp at h

private lemma weight_tsum_ne_top {n : ℕ} :
    (∑' T : IncrementTree, if T.numNodes = n then T.weight else 0) ≠ ∞ := by
  intro htop
  have h := weight_tsum_div_self (n := n)
  rw [htop] at h
  simp at h

private abbrev TreePair := List IncrementTree.SpineStep × IncrementTree

open scoped Classical in
private lemma thin_weight_le_sum (n H : ℕ) (κ a A η c δ : ℝ) :
    (∑' T : IncrementTree, if T.numNodes = n then T.weight *
      (if T.numNodes = n ∧ (∃ (l : List IncrementTree.SpineStep) (R : IncrementTree),
        IncrementTree.assemble l R = T ∧ l.length = H ∧
          (R.numNodes : ℝ) ≤ (1 - κ) * n ∧
          R.HasThinLevel a A η c δ ((n : ℝ) ^ (1 / 4 : ℝ))) then 1 else 0) else 0)
    ≤ ∑' u : TreePair,
      (if (IncrementTree.assemble u.1 u.2).numNodes = n ∧ u.1.length = H ∧
          (u.2.numNodes : ℝ) ≤ (1 - κ) * n ∧
          u.2.HasThinLevel a A η c δ ((n : ℝ) ^ (1 / 4 : ℝ)) then
        (IncrementTree.assemble u.1 u.2).weight else 0) := by
  classical
  let P : IncrementTree → Prop := fun T =>
    ∃ (l : List IncrementTree.SpineStep) (R : IncrementTree),
      IncrementTree.assemble l R = T ∧ l.length = H ∧
        (R.numNodes : ℝ) ≤ (1 - κ) * n ∧
        R.HasThinLevel a A η c δ ((n : ℝ) ^ (1 / 4 : ℝ))
  let g : IncrementTree → TreePair → ℝ≥0∞ := fun T u =>
    if T.numNodes = n then
      (if IncrementTree.assemble u.1 u.2 = T ∧ u.1.length = H ∧
          (u.2.numNodes : ℝ) ≤ (1 - κ) * n ∧
          u.2.HasThinLevel a A η c δ ((n : ℝ) ^ (1 / 4 : ℝ)) then T.weight else 0)
    else 0
  have hpoint : ∀ T : IncrementTree,
      (if T.numNodes = n then T.weight * (if T.numNodes = n ∧ P T then 1 else 0) else 0)
        ≤ ∑' u : TreePair, g T u := by
    intro T
    by_cases hT : T.numNodes = n ∧ P T
    · have hw : (if T.numNodes = n then T.weight * (if T.numNodes = n ∧ P T then 1 else 0)
          else 0) = T.weight := by
        rw [ite_eq_left hT.1, ite_eq_left hT, mul_one]
      rw [hw]
      obtain ⟨l, R, hA, hL, hR, hThin⟩ := hT.2
      have hcond : IncrementTree.assemble l R = T ∧ l.length = H ∧
          (R.numNodes : ℝ) ≤ (1 - κ) * n ∧
          R.HasThinLevel a A η c δ ((n : ℝ) ^ (1 / 4 : ℝ)) := ⟨hA, hL, hR, hThin⟩
      have hg : g T (l, R) = T.weight := by
        dsimp [g]
        rw [ite_eq_left hT.1, ite_eq_left hcond]
      rw [← hg]
      exact ENNReal.le_tsum (f := g T) (a := (l, R))
    · have h0 : (if T.numNodes = n then T.weight * (if T.numNodes = n ∧ P T then 1 else 0)
          else 0) = 0 := by
        by_cases hn : T.numNodes = n
        · have hP : ¬(T.numNodes = n ∧ P T) := fun h => hT h
          rw [ite_eq_left hn, ite_eq_right hP, mul_zero]
        · rw [ite_eq_right hn]
      rw [h0]
      exact zero_le
  calc (∑' T : IncrementTree,
        if T.numNodes = n then T.weight * (if T.numNodes = n ∧ P T then 1 else 0) else 0)
      ≤ ∑' T : IncrementTree, ∑' u : TreePair, g T u := ENNReal.tsum_le_tsum hpoint
    _ = ∑' u : TreePair, ∑' T : IncrementTree, g T u := ENNReal.tsum_comm
    _ = ∑' u : TreePair,
        (if (IncrementTree.assemble u.1 u.2).numNodes = n ∧ u.1.length = H ∧
            (u.2.numNodes : ℝ) ≤ (1 - κ) * n ∧
            u.2.HasThinLevel a A η c δ ((n : ℝ) ^ (1 / 4 : ℝ)) then
          (IncrementTree.assemble u.1 u.2).weight else 0) := by
      refine tsum_congr fun u => ?_
      by_cases hcond : u.1.length = H ∧ (u.2.numNodes : ℝ) ≤ (1 - κ) * n ∧
          u.2.HasThinLevel a A η c δ ((n : ℝ) ^ (1 / 4 : ℝ))
      · rcases hcond with ⟨hL, hR, hThin⟩
        by_cases hn : (IncrementTree.assemble u.1 u.2).numNodes = n
        · have hsum : (∑' T : IncrementTree, g T u) =
              (IncrementTree.assemble u.1 u.2).weight := by
            rw [tsum_eq_single (IncrementTree.assemble u.1 u.2)]
            · dsimp [g]
              rw [ite_eq_left hn, ite_eq_left ⟨rfl, hL, hR, hThin⟩]
            · intro T hT
              have hne : IncrementTree.assemble u.1 u.2 ≠ T := fun h => hT h.symm
              dsimp [g]
              split_ifs with h1 h2
              · exact absurd h2.1 hne
              · rfl
              · rfl
          rw [hsum]
          exact (ite_eq_left ⟨hn, hL, hR, hThin⟩).symm
        · have hsum : (∑' T : IncrementTree, g T u) = 0 := by
            rw [ENNReal.tsum_eq_zero]
            intro T
            by_cases hT : IncrementTree.assemble u.1 u.2 = T
            · have hTn : T.numNodes ≠ n := by
                rw [← hT]
                exact hn
              dsimp [g]
              rw [ite_eq_right hTn]
            · dsimp [g]
              split_ifs with h1 h2
              · exact absurd h2.1 hT
              · rfl
              · rfl
          rw [hsum]
          exact (ite_eq_right (fun h => hn h.1)).symm
      · have hsum : (∑' T : IncrementTree, g T u) = 0 := by
          rw [ENNReal.tsum_eq_zero]
          intro T
          dsimp [g]
          split_ifs with h1 h2
          · exact absurd ⟨h2.2.1, h2.2.2.1, h2.2.2.2⟩ hcond
          · rfl
          · rfl
        rw [hsum]
        have hnot : ¬((IncrementTree.assemble u.1 u.2).numNodes = n ∧ u.1.length = H ∧
            (u.2.numNodes : ℝ) ≤ (1 - κ) * n ∧
            u.2.HasThinLevel a A η c δ ((n : ℝ) ^ (1 / 4 : ℝ))) := by
          rintro ⟨_, hL, hR, hThin⟩
          exact hcond ⟨hL, hR, hThin⟩
        exact (ite_eq_right hnot).symm

open scoped Classical in
private noncomputable def thinEvent (q : I) (h κ a A η c δ : ℝ) :
    Set (C(I, ℝ) × C(I, ℝ)) :=
  {p | p.1 0 = 0 ∧ (∀ s t, codingDist p.1 s t = 0 → p.2 s = p.2 t) ∧
    h < p.1 q ∧ (∀ t : I, (t : ℝ) ≤ 2 * κ → p.1 t < h) ∧
    ∃ i : ℕ, a ≤ i * δ ∧ i * δ ≤ A ∧
      (∃ t, h < intervalMin p.1 q t ∧
        p.2 t < p.2 (ancestorTime p.1 q h) - thinGamma * (i * δ + η)) ∧
      volume.real {t : I | h ≤ intervalMin p.1 q t ∧
        p.2 t ≤ p.2 (ancestorTime p.1 q h) - thinGamma * ((i - 1) * δ) ∧
        ∀ s, IsAncestorTime p.1 s t → h ≤ p.1 s →
          p.2 (ancestorTime p.1 q h) - thinGamma * ((i + 1) * δ) ≤ p.2 s} <
        c / 2 * δ ^ (13 / 4 : ℝ)}

open scoped Classical in
private lemma measure_thinEvent_le_aux {μ : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))}
    (hμ : IsScaledCodeLimit μ) {c C : ℝ} (hc : 0 < c)
    {q : I} {h κ a A η δ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hbound : ∀ δ' : ℝ, 0 < δ' → δ' ≤ 1 → ∃ n₀ : ℕ, ∀ n H : ℕ, n₀ ≤ n →
        (∑' u : TreePair,
          (if (IncrementTree.assemble u.1 u.2).numNodes = n ∧ u.1.length = H ∧
              (u.2.numNodes : ℝ) ≤ (1 - κ) * n ∧
              u.2.HasThinLevel a A η c δ' ((n : ℝ) ^ (1 / 4 : ℝ)) then
            (IncrementTree.assemble u.1 u.2).weight else 0)) ≤
          ENNReal.ofReal (C * δ' ^ (1 / 4 : ℝ)) *
            ∑' T : IncrementTree, if T.numNodes = n then T.weight else 0) :
    (μ : Measure (C(I, ℝ) × C(I, ℝ))) (thinEvent q h κ a A η c δ) ≤
      ENNReal.ofReal (C * δ ^ (1 / 4 : ℝ)) := by
  obtain ⟨n₀, hn₀⟩ := hbound δ hδ hδ1
  let H : ℕ → ℕ := fun n => ⌈h * √(2 * n)⌉₊
  let B : ∀ n : ℕ, Set (IncrementTreeWithEdges n) := fun n =>
    {T | ∃ (l : List IncrementTree.SpineStep) (R : IncrementTree),
      IncrementTree.assemble l R = T.1 ∧ l.length = H n ∧
        (R.numNodes : ℝ) ≤ (1 - κ) * n ∧
        R.HasThinLevel a A η c δ ((n : ℝ) ^ (1 / 4 : ℝ))}
  refine IsScaledCodeLimit.measure_le (B := B) hμ ?_ ?_
  · filter_upwards [eventually_ge_atTop n₀] with n hn
    let S : ℝ≥0∞ := ∑' T : IncrementTree, if T.numNodes = n then T.weight else 0
    let P : IncrementTree → Prop := fun T =>
      ∃ (l : List IncrementTree.SpineStep) (R : IncrementTree),
        IncrementTree.assemble l R = T ∧ l.length = H n ∧
          (R.numNodes : ℝ) ≤ (1 - κ) * n ∧
          R.HasThinLevel a A η c δ ((n : ℝ) ^ (1 / 4 : ℝ))
    let F : IncrementTree → ℝ≥0∞ := fun T => if T.numNodes = n ∧ P T then 1 else 0
    have hlin := IncrementTreeWithEdges.lintegral_uniformLaw_eq n F
    have hL : (∫⁻ T, F T.1 ∂(uniformLaw (IncrementTreeWithEdges n) :
        Measure (IncrementTreeWithEdges n))) =
        (uniformLaw (IncrementTreeWithEdges n) : Measure (IncrementTreeWithEdges n)) (B n) := by
      rw [← lintegral_indicator_one (MeasurableSet.of_discrete (s := B n))]
      refine lintegral_congr fun T => ?_
      simp [F, P, B, T.2, Set.indicator]
    have hnum_eq : (uniformLaw (IncrementTreeWithEdges n) :
        Measure (IncrementTreeWithEdges n)) (B n) =
        (∑' T : IncrementTree, if T.numNodes = n then T.weight * F T else 0) / S := by
      rw [← hL, hlin]
    have hnum_le : (∑' T : IncrementTree, if T.numNodes = n then T.weight * F T else 0) ≤
        ∑' u : TreePair,
          (if (IncrementTree.assemble u.1 u.2).numNodes = n ∧ u.1.length = H n ∧
              (u.2.numNodes : ℝ) ≤ (1 - κ) * n ∧
              u.2.HasThinLevel a A η c δ ((n : ℝ) ^ (1 / 4 : ℝ)) then
            (IncrementTree.assemble u.1 u.2).weight else 0) := by
      simpa [F, P] using thin_weight_le_sum (n := n) (H := H n) (κ := κ) (a := a)
        (A := A) (η := η) (c := c) (δ := δ)
    have hS0 : S ≠ 0 := weight_tsum_ne_zero
    have hStop : S ≠ ∞ := weight_tsum_ne_top
    calc (uniformLaw (IncrementTreeWithEdges n) :
          Measure (IncrementTreeWithEdges n)) (B n)
        = (∑' T : IncrementTree, if T.numNodes = n then T.weight * F T else 0) / S := hnum_eq
      _ ≤ (ENNReal.ofReal (C * δ ^ (1 / 4 : ℝ)) * S) / S :=
          ENNReal.div_le_div_right (hnum_le.trans (hn₀ n (H n) hn)) S
      _ = ENNReal.ofReal (C * δ ^ (1 / 4 : ℝ)) :=
          ENNReal.mul_div_cancel_right hS0 hStop
  · intro p hp
    rcases hp with ⟨h0, hfib, hq, hκe, i, hai, hiA, hdeep, hthin⟩
    refine exists_forall_hasThinLevel h0 hfib hq hκ hκe hc hδ hai hiA ?_ ?_
    · simpa [thinGamma] using hdeep
    · simpa [thinGamma] using hthin

private lemma exists_c_measure_thinEvent_le
    {μ : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))} (hμ : IsScaledCodeLimit μ) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (q : I) (h κ a A η : ℝ), 0 < a → 0 < η → 0 < κ → κ < 1 →
        ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
          (μ : Measure (C(I, ℝ) × C(I, ℝ))) (thinEvent q h κ a A η c δ) ≤
            ENNReal.ofReal (C * δ ^ (1 / 4 : ℝ)) := by
  obtain ⟨c, hc, hmain⟩ := IncrementTree.exists_tsum_subtree_hasThinLevel_le
  refine ⟨c, hc, fun q h κ a A η ha hη hκ hκ1 => ?_⟩
  obtain ⟨C, hC, hbound⟩ := hmain a A η κ ha hη hκ hκ1
  refine ⟨C, hC, fun δ hδ hδ1 => ?_⟩
  exact measure_thinEvent_le_aux hμ hc hκ hδ hδ1 hbound

private abbrev ThinParam (D : Set I) := D × ℚ × ℚ × ℚ × ℚ × ℚ

private def ThinParam.Valid {D : Set I} (θ : ThinParam D) : Prop :=
  0 < θ.2.2.2.1 ∧ 0 < θ.2.2.2.2.2 ∧ 0 < θ.2.2.1 ∧ θ.2.2.1 < 1

private lemma half_pow_rpow (k : ℕ) :
    (((1 / 2 : ℝ) ^ k) ^ (1 / 4 : ℝ)) = ((1 / 2 : ℝ) ^ (1 / 4 : ℝ)) ^ k := by
  have hbase : 0 ≤ (1 / 2 : ℝ) := by norm_num
  rw [← Real.rpow_natCast (1 / 2 : ℝ) k, ← Real.rpow_mul hbase]
  rw [mul_comm (k : ℝ) (1 / 4 : ℝ), Real.rpow_mul hbase, Real.rpow_natCast]

private lemma summable_half_pow_rpow (C : ℝ) :
    Summable (fun k : ℕ => C * (((1 / 2 : ℝ) ^ k) ^ (1 / 4 : ℝ))) := by
  have hlt : (1 / 2 : ℝ) ^ (1 / 4 : ℝ) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  have hnonneg : 0 ≤ (1 / 2 : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by norm_num) _
  have hg : Summable (fun k : ℕ => C * ((1 / 2 : ℝ) ^ (1 / 4 : ℝ)) ^ k) :=
    (summable_geometric_of_lt_one hnonneg hlt).mul_left C
  refine hg.congr fun k => ?_
  rw [half_pow_rpow]

private lemma ae_forall_thinEvent_eventually_false
    {μ : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))} {c : ℝ}
    (hbound : ∀ (q : I) (h κ a A η : ℝ), 0 < a → 0 < η → 0 < κ → κ < 1 →
      ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
        (μ : Measure (C(I, ℝ) × C(I, ℝ))) (thinEvent q h κ a A η c δ) ≤
          ENNReal.ofReal (C * δ ^ (1 / 4 : ℝ))) :
    ∃ D : Set I, D.Countable ∧ Dense D ∧
      ∀ᵐ p ∂(μ : Measure (C(I, ℝ) × C(I, ℝ))),
        ∀ θ : {θ : ThinParam D // θ.Valid},
          ∀ᶠ k in atTop, p ∉ thinEvent θ.1.1 (θ.1.2.1 : ℝ) (θ.1.2.2.1 : ℝ)
            (θ.1.2.2.2.1 : ℝ) (θ.1.2.2.2.2.1 : ℝ) (θ.1.2.2.2.2.2 : ℝ) c
            ((1 / 2 : ℝ) ^ k) := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (I)
  refine ⟨D, hDc, hDd, ?_⟩
  have : Countable D := hDc
  rw [ae_all_iff]
  intro θ
  obtain ⟨C, hC, hCbound⟩ := hbound θ.1.1 (θ.1.2.1 : ℝ) (θ.1.2.2.1 : ℝ)
    (θ.1.2.2.2.1 : ℝ) (θ.1.2.2.2.2.1 : ℝ) (θ.1.2.2.2.2.2 : ℝ)
    (by exact_mod_cast θ.2.1) (by exact_mod_cast θ.2.2.1)
    (by exact_mod_cast θ.2.2.2.1) (by exact_mod_cast θ.2.2.2.2)
  have hsum_lt : (∑' k : ℕ, ENNReal.ofReal (C * (((1 / 2 : ℝ) ^ k) ^ (1 / 4 : ℝ)))) < ∞ :=
    (summable_half_pow_rpow C).tsum_ofReal_lt_top
  have hle : (∑' k : ℕ, (μ : Measure (C(I, ℝ) × C(I, ℝ)))
      (thinEvent θ.1.1 (θ.1.2.1 : ℝ) (θ.1.2.2.1 : ℝ) (θ.1.2.2.2.1 : ℝ)
        (θ.1.2.2.2.2.1 : ℝ) (θ.1.2.2.2.2.2 : ℝ) c ((1 / 2 : ℝ) ^ k))) ≤
      ∑' k : ℕ, ENNReal.ofReal (C * (((1 / 2 : ℝ) ^ k) ^ (1 / 4 : ℝ))) := by
    refine ENNReal.tsum_le_tsum fun k => ?_
    exact hCbound ((1 / 2 : ℝ) ^ k) (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  exact ae_eventually_notMem (hle.trans_lt hsum_lt).ne

private noncomputable def aboveSet (e z : C(I, ℝ)) (q₀ : I) (h₀ x ε : ℝ) : Set I :=
  {t : I | h₀ < intervalMin e q₀ t ∧ z t ≤ x + ε ∧
    ∀ s, IsAncestorTime e s t → h₀ ≤ e s → x < z s}

private lemma aboveSet_mono (e z : C(I, ℝ)) (q₀ : I) (h₀ x : ℝ) :
    ∀ ε₁ ε₂, ε₁ ≤ ε₂ → aboveSet e z q₀ h₀ x ε₁ ⊆ aboveSet e z q₀ h₀ x ε₂ := by
  intro ε₁ ε₂ hle t ⟨h1, h2, h3⟩
  exact ⟨h1, h2.trans (by linarith), h3⟩

private lemma thin_set_subset_aboveSet
    {e z : C(I, ℝ)} {q q₀ : I} {h₀ hr x y δ : ℝ} {i : ℕ}
    (hfib : ∀ s t, codingDist e s t = 0 → z s = z t)
    (hq_min : hr < intervalMin e q₀ q)
    (hq_anc : ∀ r : ℝ, r ≤ hr → ancestorTime e q r = ancestorTime e q₀ r)
    (hh₀hr : h₀ < hr)
    (hanc_gt : ∀ r : ℝ, h₀ ≤ r → r ≤ hr → x < z (ancestorTime e q₀ r))
    (hy : y = (z (ancestorTime e q hr) - x) / thinGamma)
    (hi_ge : y ≤ ((i : ℝ) + 2) * δ)
    (hi_lt : ((i : ℝ) + 1) * δ < y) :
    {t : I | hr ≤ intervalMin e q t ∧
      z t ≤ z (ancestorTime e q hr) - thinGamma * (((i : ℝ) - 1) * δ) ∧
      ∀ s, IsAncestorTime e s t → hr ≤ e s →
        z (ancestorTime e q hr) - thinGamma * (((i : ℝ) + 1) * δ) ≤ z s}
    ⊆ aboveSet e z q₀ h₀ x (3 * thinGamma * δ) := by
  intro t ⟨ht_min, ht_z, ht_anc⟩
  have hγ : 0 < thinGamma := thinGamma_pos
  have h1 : h₀ < intervalMin e q₀ t := by
    have hmin := min_intervalMin_le e q₀ q t
    have hmin_ge : hr ≤ min (intervalMin e q₀ q) (intervalMin e q t) :=
      le_min hq_min.le ht_min
    exact hh₀hr.trans_le (hmin_ge.trans hmin)
  have hz_anc_x : z (ancestorTime e q hr) - thinGamma * y = x := by
    rw [hy]
    field_simp [hγ.ne']
    ring
  have h2 : z t ≤ x + 3 * thinGamma * δ := by
    have hstep : thinGamma * (y - 3 * δ) ≤ thinGamma * (((i : ℝ) - 1) * δ) := by
      apply mul_le_mul_of_nonneg_left _ hγ.le
      nlinarith [hi_ge]
    have hz_le : z (ancestorTime e q hr) - thinGamma * (((i : ℝ) - 1) * δ) ≤
        x + 3 * thinGamma * δ := by
      calc z (ancestorTime e q hr) - thinGamma * (((i : ℝ) - 1) * δ)
          ≤ z (ancestorTime e q hr) - thinGamma * (y - 3 * δ) := by linarith
        _ = z (ancestorTime e q hr) - thinGamma * y + 3 * thinGamma * δ := by ring
        _ = x + 3 * thinGamma * δ := by rw [hz_anc_x]
    exact ht_z.trans hz_le
  have h3 : ∀ s, IsAncestorTime e s t → h₀ ≤ e s → x < z s := by
    intro s hs hh₀s
    by_cases hsh : hr ≤ e s
    · have hle := ht_anc s hs hsh
      have hlt : thinGamma * (((i : ℝ) + 1) * δ) < thinGamma * y :=
        mul_lt_mul_of_pos_left hi_lt hγ
      have hxlt : x < z (ancestorTime e q hr) - thinGamma * (((i : ℝ) + 1) * δ) := by
        linarith [hz_anc_x]
      exact hxlt.trans_le hle
    · have heslt : e s < hr := lt_of_not_ge hsh
      let r : ℝ := e s
      have hr_ge : h₀ ≤ r := hh₀s
      have hr_le : r ≤ hr := heslt.le
      have hcd := IsAncestorTime.codingDist_ancestorTime hs
      have hz_eq1 : z s = z (ancestorTime e t r) := by
        have := hfib s (ancestorTime e t (e s)) hcd
        simpa [r] using this
      have hanc_eq1 : ancestorTime e t r = ancestorTime e q r := by
        have hlt : r < intervalMin e q t := by exact heslt.trans_le ht_min
        exact (ancestorTime_eq_of_lt (g := e) (s := q) (t := t) (r := r) hlt).symm
      have hanc_eq2 : ancestorTime e q r = ancestorTime e q₀ r := hq_anc r hr_le
      have hxlt := hanc_gt r hr_ge hr_le
      rw [hz_eq1, hanc_eq1, hanc_eq2]
      exact hxlt
  exact ⟨h1, h2, h3⟩

private lemma exists_half_pow_interval {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) (hεa : ε < a) :
    ∃ k : ℕ, 1 ≤ k ∧ a * (1 / 2 : ℝ) ^ k < ε ∧ ε ≤ a * (1 / 2 : ℝ) ^ (k - 1) := by
  have hcpos : 0 < ε / a := div_pos hε ha
  have hc1 : ε / a < 1 := (div_lt_one ha).mpr hεa
  have hex : ∃ n : ℕ, (1 / 2 : ℝ) ^ n < ε / a :=
    exists_pow_lt_of_lt_one hcpos (by norm_num : (1 / 2 : ℝ) < 1)
  let k := Nat.find hex
  have hk_lt : (1 / 2 : ℝ) ^ k < ε / a := Nat.find_spec hex
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    rw [hk_eq] at hk_lt
    norm_num at hk_lt
    linarith
  refine ⟨k, hk1, ?_, ?_⟩
  · have := mul_lt_mul_of_pos_left hk_lt ha
    rwa [mul_div_cancel₀ _ ha.ne'] at this
  · have hmin : ¬((1 / 2 : ℝ) ^ (k - 1) < ε / a) := Nat.find_min hex (Nat.sub_one_lt (by omega))
    have hge : ε / a ≤ (1 / 2 : ℝ) ^ (k - 1) := le_of_not_gt hmin
    have := mul_le_mul_of_nonneg_left hge ha.le
    rwa [mul_div_cancel₀ _ ha.ne'] at this

private lemma tendsto_of_scale_lower_bound
    {V : ℝ → Set I} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hmono : ∀ ε₁ ε₂, ε₁ ≤ ε₂ → V ε₁ ⊆ V ε₂)
    (hlower : ∀ᶠ k in atTop,
      b * ((1 / 2 : ℝ) ^ k) ^ (13 / 4 : ℝ) ≤ volume.real (V (a * (1 / 2 : ℝ) ^ k))) :
    Tendsto (fun ε : ℝ => ε ^ (-(7 / 2) : ℝ) * volume.real (V ε)) (𝓝[>] 0) atTop := by
  rw [tendsto_atTop]
  intro M
  obtain ⟨K, hK⟩ := eventually_atTop.mp hlower
  let K' := max K 1
  have hK' : ∀ k : ℕ, K' ≤ k →
      b * ((1 / 2 : ℝ) ^ k) ^ (13 / 4 : ℝ) ≤ volume.real (V (a * (1 / 2 : ℝ) ^ k)) :=
    fun k hk => hK k ((le_max_left _ _).trans hk)
  let C0 : ℝ := b * (2 * a) ^ (-(13 / 4 : ℝ))
  have hC0 : 0 < C0 := by
    dsimp [C0]
    positivity
  have hlim : Tendsto (fun ε : ℝ => C0 * ε ^ (-(1 / 4 : ℝ))) (𝓝[>] 0) atTop := by
    exact Tendsto.const_mul_atTop hC0
      (tendsto_rpow_neg_nhdsGT_zero (by norm_num : (-(1 / 4 : ℝ)) < 0))
  have hev1 : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), M ≤ C0 * ε ^ (-(1 / 4 : ℝ)) :=
    hlim.eventually (eventually_ge_atTop M)
  have hev2 : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < a * (1 / 2 : ℝ) ^ K' := by
    have hpos : 0 < a * (1 / 2 : ℝ) ^ K' := by positivity
    exact eventually_nhdsWithin_of_eventually_nhds (isOpen_Iio.mem_nhds hpos)
  have hself : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), (0 : ℝ) < ε := self_mem_nhdsWithin
  filter_upwards [hev1, hev2, hself] with ε hM hεlt hεpos
  have hpow1 : (1 / 2 : ℝ) ^ K' ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hεa : ε < a := by
    calc ε < a * (1 / 2 : ℝ) ^ K' := hεlt
      _ ≤ a * 1 := mul_le_mul_of_nonneg_left hpow1 ha.le
      _ = a := mul_one a
  obtain ⟨k, hk1, hak, hkε⟩ := exists_half_pow_interval ha hεpos hεa
  have hkK : K' < k := by
    have h1 : a * (1 / 2 : ℝ) ^ k < a * (1 / 2 : ℝ) ^ K' := lt_of_lt_of_le hak hεlt.le
    have h2 : (1 / 2 : ℝ) ^ k < (1 / 2 : ℝ) ^ K' :=
      (mul_lt_mul_iff_right₀ ha).mp h1
    by_contra hnot
    have hle : k ≤ K' := le_of_not_gt hnot
    have hpowle : (1 / 2 : ℝ) ^ K' ≤ (1 / 2 : ℝ) ^ k :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hle
    linarith
  have hlow := hK' k hkK.le
  have hsub : V (a * (1 / 2 : ℝ) ^ k) ⊆ V ε := hmono _ _ hak.le
  have hvol_le : volume.real (V (a * (1 / 2 : ℝ) ^ k)) ≤ volume.real (V ε) :=
    measureReal_mono hsub (measure_ne_top _ _)
  have hδge : ε / (2 * a) ≤ (1 / 2 : ℝ) ^ k := by
    have hpow : (1 / 2 : ℝ) ^ (k - 1) = 2 * (1 / 2 : ℝ) ^ k := by
      have hsucc : (1 / 2 : ℝ) ^ ((k - 1) + 1) = (1 / 2 : ℝ) ^ (k - 1) * (1 / 2 : ℝ) :=
        pow_succ _ _
      have hk_eq : (k - 1) + 1 = k := Nat.sub_add_cancel hk1
      rw [hk_eq] at hsucc
      linarith
    have h1 : ε ≤ a * (2 * (1 / 2 : ℝ) ^ k) := by rwa [hpow] at hkε
    have hpos2a : 0 < 2 * a := by positivity
    rw [div_le_iff₀ hpos2a]
    linarith
  have hrpow : (ε / (2 * a)) ^ (13 / 4 : ℝ) ≤ ((1 / 2 : ℝ) ^ k) ^ (13 / 4 : ℝ) :=
    Real.rpow_le_rpow (by positivity) hδge (by norm_num)
  have hbound1 : C0 * ε ^ (13 / 4 : ℝ) ≤ volume.real (V ε) := by
    have hdiv : (ε / (2 * a)) ^ (13 / 4 : ℝ) = ε ^ (13 / 4 : ℝ) * (2 * a) ^ (-(13 / 4 : ℝ)) := by
      rw [Real.div_rpow hεpos.le (by positivity)]
      rw [div_eq_mul_inv, ← Real.rpow_neg (by positivity)]
    calc C0 * ε ^ (13 / 4 : ℝ)
        = b * (ε / (2 * a)) ^ (13 / 4 : ℝ) := by
          dsimp [C0]
          rw [hdiv]
          ring
      _ ≤ b * ((1 / 2 : ℝ) ^ k) ^ (13 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left hrpow hb.le
      _ ≤ volume.real (V (a * (1 / 2 : ℝ) ^ k)) := hlow
      _ ≤ volume.real (V ε) := hvol_le
  have hmul : C0 * ε ^ (-(1 / 4 : ℝ)) ≤
      ε ^ (-(7 / 2) : ℝ) * volume.real (V ε) := by
    have h := mul_le_mul_of_nonneg_left hbound1 (Real.rpow_nonneg hεpos.le (-(7 / 2 : ℝ)))
    have hpow : ε ^ (-(7 / 2) : ℝ) * ε ^ (13 / 4 : ℝ) = ε ^ (-(1 / 4 : ℝ)) := by
      rw [← Real.rpow_add hεpos]
      norm_num
    calc C0 * ε ^ (-(1 / 4 : ℝ))
        = C0 * (ε ^ (-(7 / 2) : ℝ) * ε ^ (13 / 4 : ℝ)) := by rw [hpow]
      _ = ε ^ (-(7 / 2) : ℝ) * (C0 * ε ^ (13 / 4 : ℝ)) := by ring
      _ ≤ ε ^ (-(7 / 2) : ℝ) * volume.real (V ε) := h
  exact hM.trans hmul

private lemma lower_bound_of_notMem_thinEvent
    {e z : C(I, ℝ)} {q : I} {hr κ a A η c δ : ℝ} {i : ℕ}
    (he0 : e 0 = 0)
    (hfib : ∀ s t, codingDist e s t = 0 → z s = z t)
    (hq : hr < e q)
    (hκe : ∀ t : I, (t : ℝ) ≤ 2 * κ → e t < hr)
    (hnot : (e, z) ∉ thinEvent q hr κ a A η c δ)
    (hai : a ≤ (i : ℝ) * δ) (hiA : (i : ℝ) * δ ≤ A)
    (hdeep : ∃ t : I, hr < intervalMin e q t ∧
      z t < z (ancestorTime e q hr) - thinGamma * ((i : ℝ) * δ + η)) :
    c / 2 * δ ^ (13 / 4 : ℝ) ≤
      volume.real {t : I | hr ≤ intervalMin e q t ∧
        z t ≤ z (ancestorTime e q hr) - thinGamma * (((i : ℝ) - 1) * δ) ∧
        ∀ s, IsAncestorTime e s t → hr ≤ e s →
          z (ancestorTime e q hr) - thinGamma * (((i : ℝ) + 1) * δ) ≤ z s} := by
  by_contra hlt
  rw [not_le] at hlt
  exact hnot ⟨he0, hfib, hq, hκe, i, hai, hiA, hdeep, hlt⟩

private lemma tendsto_volume_above_of_bc
    {e z : C(I, ℝ)} (he0 : e 0 = 0) (henonneg : ∀ t : I, 0 ≤ e t)
    (hfib : ∀ s t, codingDist e s t = 0 → z s = z t)
    {c : ℝ} (hc : 0 < c)
    {D : Set I} (hDd : Dense D)
    (hbc : ∀ (q : D) (h κ a A η : ℚ), 0 < a → 0 < η → 0 < κ → κ < 1 →
      ∀ᶠ k in atTop, (e, z) ∉ thinEvent (q : I) (h : ℝ) (κ : ℝ) (a : ℝ) (A : ℝ)
        (η : ℝ) c ((1 / 2 : ℝ) ^ k))
    (q₀ : I) (h₀ x : ℝ) (hh₀ : 0 ≤ h₀) (hq₀ : h₀ < e q₀)
    (hx : x < z (ancestorTime e q₀ h₀))
    (ht₁ : ∃ t : I, h₀ < intervalMin e q₀ t ∧ z t < x) :
    Tendsto (fun ε : ℝ => ε ^ (-(7 / 2) : ℝ) * volume.real (aboveSet e z q₀ h₀ x ε))
      (𝓝[>] 0) atTop := by
  obtain ⟨t₁, ht₁min, ht₁z⟩ := ht₁
  have hcont : ContinuousAt (fun r : ℝ => z (ancestorTime e q₀ r)) h₀ := by
    have h := continuousAt_apply_ancestorTime (g := e) (z := z) he0 henonneg hfib q₀
      (r := h₀) hh₀
    have hmap : ContinuousAt (fun r : ℝ => (e, z, q₀, r)) h₀ := by fun_prop
    exact h.comp (f := fun r : ℝ => (e, z, q₀, r)) hmap
  have hev : ∀ᶠ r : ℝ in 𝓝 h₀, x < z (ancestorTime e q₀ r) :=
    hcont.eventually (isOpen_Ioi.mem_nhds hx)
  obtain ⟨ρ, hρpos, hρ⟩ := Metric.eventually_nhds_iff.mp hev
  have hM_gt : h₀ < min (min (intervalMin e q₀ t₁) (e q₀)) (h₀ + ρ) := by
    exact lt_min (lt_min ht₁min hq₀) (by linarith)
  obtain ⟨h, hh₀, hhmin⟩ := exists_rat_btwn hM_gt
  let hr : ℝ := (h : ℝ)
  have hhr_gt : h₀ < hr := hh₀
  have hhr_M : hr < min (min (intervalMin e q₀ t₁) (e q₀)) (h₀ + ρ) := hhmin
  have hhr_min_t₁ : hr < intervalMin e q₀ t₁ := (lt_of_lt_of_le hhr_M (min_le_left _ _)).trans_le
    (min_le_left _ _)
  have hhr_eq0 : hr < e q₀ := (lt_of_lt_of_le hhr_M (min_le_left _ _)).trans_le (min_le_right _ _)
  have hhr_ρ : hr < h₀ + ρ := lt_of_lt_of_le hhr_M (min_le_right _ _)
  have hcont_interval : Continuous (fun p : I × I => intervalMin e p.1 p.2) :=
    continuous_intervalMin e
  have hcont_q1 : Continuous (fun q : I => intervalMin e q₀ q) :=
    hcont_interval.comp (continuous_const.prodMk continuous_id)
  have hcont_q2 : Continuous (fun q : I => intervalMin e q t₁) :=
    hcont_interval.comp (continuous_id.prodMk continuous_const)
  have hev_q1 : ∀ᶠ q : I in 𝓝 q₀, hr < intervalMin e q₀ q := by
    have hval : hr < intervalMin e q₀ q₀ := by simpa using hhr_eq0
    exact hcont_q1.continuousAt.eventually (isOpen_Ioi.mem_nhds hval)
  have hev_q2 : ∀ᶠ q : I in 𝓝 q₀, hr < intervalMin e q t₁ :=
    hcont_q2.continuousAt.eventually (isOpen_Ioi.mem_nhds hhr_min_t₁)
  have hU_nhds : ({q : I | hr < intervalMin e q₀ q} ∩ {q : I | hr < intervalMin e q t₁}) ∈
      𝓝 q₀ := hev_q1.and hev_q2
  obtain ⟨V, hVsub, hVopen, hq₀V⟩ := mem_nhds_iff.mp hU_nhds
  obtain ⟨q, hqD, hqV⟩ := hDd.exists_mem_open hVopen ⟨q₀, hq₀V⟩
  have hqU := hVsub hqV
  have hq_min1 : hr < intervalMin e q₀ q := hqU.1
  have hq_min2 : hr < intervalMin e q t₁ := hqU.2
  have hq_eq : hr < e q := hq_min1.trans_le (intervalMin_le_right e q₀ q)
  have hq_anc : ∀ r : ℝ, r ≤ hr → ancestorTime e q r = ancestorTime e q₀ r := by
    intro r hr_le
    have hlt : r < intervalMin e q q₀ := by
      rw [intervalMin_comm]
      exact hr_le.trans_lt hq_min1
    exact ancestorTime_eq_of_lt (g := e) (s := q) (t := q₀) (r := r) hlt
  have hh_anc_gt : x < z (ancestorTime e q hr) := by
    rw [hq_anc hr le_rfl]
    refine hρ ?_
    rw [Real.dist_eq, abs_of_nonneg (by linarith : 0 ≤ hr - h₀)]
    linarith
  let y : ℝ := (z (ancestorTime e q hr) - x) / thinGamma
  have hy_pos : 0 < y := div_pos (by linarith) thinGamma_pos
  have hy_def : y = (z (ancestorTime e q hr) - x) / thinGamma := rfl
  obtain ⟨a, ha0, ha_lt⟩ := exists_rat_btwn (half_pos hy_pos)
  have ha_pos : 0 < a := by exact_mod_cast ha0
  have ha_lt' : (a : ℝ) < y / 2 := ha_lt
  obtain ⟨A, hA_gt⟩ := exists_rat_gt y
  have hdiff_pos : 0 < (x - z t₁) / thinGamma := div_pos (by linarith) thinGamma_pos
  obtain ⟨η, hη0, hη_lt⟩ := exists_rat_btwn hdiff_pos
  have hη_pos : 0 < η := by exact_mod_cast hη0
  have hη_bound : thinGamma * (η : ℝ) < x - z t₁ := by
    have := mul_lt_mul_of_pos_left hη_lt thinGamma_pos
    rwa [mul_div_cancel₀ _ thinGamma_pos.ne'] at this
  have he0_lt : e 0 < hr := by rw [he0]; linarith
  have hev_e : ∀ᶠ t : I in 𝓝 (0 : I), e t < hr :=
    (e.continuous.continuousAt (x := (0 : I))).eventually (isOpen_Iio.mem_nhds he0_lt)
  obtain ⟨δ₀, hδ₀pos, hδ₀⟩ := Metric.eventually_nhds_iff.mp hev_e
  obtain ⟨κ, hκ0, hκ_lt⟩ := exists_rat_btwn (lt_min zero_lt_one (half_pos hδ₀pos))
  have hκ_pos : 0 < κ := by exact_mod_cast hκ0
  have hκ_one : κ < 1 := by
    have := lt_of_lt_of_le hκ_lt (min_le_left _ _)
    exact_mod_cast this
  have hκe : ∀ t : I, (t : ℝ) ≤ 2 * (κ : ℝ) → e t < hr := by
    intro t ht
    have h2κ : 2 * (κ : ℝ) < δ₀ := by
      have := lt_of_lt_of_le hκ_lt (min_le_right _ _)
      linarith
    have ht_dist : dist t (0 : I) < δ₀ := by
      have hdist : dist t (0 : I) = (t : ℝ) := by
        rw [Subtype.dist_eq]
        change dist (t : ℝ) (0 : ℝ) = (t : ℝ)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg t.2.1]
      rw [hdist]
      exact ht.trans_lt h2κ
    exact hδ₀ ht_dist
  let qD : D := ⟨q, hqD⟩
  let θ : ThinParam D := (qD, h, κ, a, A, η)
  have hθvalid : θ.Valid := ⟨ha_pos, hη_pos, hκ_pos, hκ_one⟩
  have hbc_θ : ∀ᶠ k in atTop,
      (e, z) ∉ thinEvent (q : I) (hr) (κ : ℝ) (a : ℝ) (A : ℝ) (η : ℝ) c
        ((1 / 2 : ℝ) ^ k) := by
    have := hbc qD h κ a A η ha_pos hη_pos hκ_pos hκ_one
    simpa [hr, qD, θ] using this
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hbc_θ
  have hδ_tend : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hδ_ev : ∀ᶠ k : ℕ in atTop, (1 / 2 : ℝ) ^ k < y / 4 :=
    hδ_tend.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < y / 4))
  obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp hδ_ev
  have hlower : ∀ᶠ k : ℕ in atTop,
      c / 2 * ((1 / 2 : ℝ) ^ k) ^ (13 / 4 : ℝ) ≤
        volume.real (aboveSet e z q₀ h₀ x (3 * thinGamma * ((1 / 2 : ℝ) ^ k))) := by
    filter_upwards [eventually_ge_atTop (max K₀ K₂)] with k hk
    have hk₀ : K₀ ≤ k := (le_max_left _ _).trans hk
    have hk₂ : K₂ ≤ k := (le_max_right _ _).trans hk
    have hδpos : 0 < (1 / 2 : ℝ) ^ k := by positivity
    have hδle : (1 / 2 : ℝ) ^ k < y / 4 := hK₂ k hk₂
    let δ : ℝ := (1 / 2 : ℝ) ^ k
    let cceil : ℕ := ⌈y / δ⌉₊
    let i : ℕ := cceil - 2
    have hcceil_ge4 : 4 ≤ cceil := by
      have h4 : (4 : ℝ) ≤ y / δ := by
        rw [le_div_iff₀ hδpos]
        linarith
      have hle := Nat.le_ceil (y / δ)
      exact_mod_cast h4.trans hle
    have hcceil_ge2 : 2 ≤ cceil := by omega
    have hi_cast : (i : ℝ) = (cceil : ℝ) - 2 := by
      dsimp [i]
      rw [Nat.cast_sub hcceil_ge2]
      norm_num
    have hi_ge : y ≤ ((i : ℝ) + 2) * δ := by
      have hle : y / δ ≤ (cceil : ℝ) := Nat.le_ceil (y / δ)
      have := mul_le_mul_of_nonneg_right hle hδpos.le
      rw [div_mul_cancel₀ _ hδpos.ne'] at this
      have heq : ((i : ℝ) + 2) * δ = (cceil : ℝ) * δ := by rw [hi_cast]; ring
      rwa [heq]
    have hi_lt : ((i : ℝ) + 1) * δ < y := by
      have hlt : (cceil : ℝ) < y / δ + 1 := Nat.ceil_lt_add_one (div_nonneg hy_pos.le hδpos.le)
      have h1 : ((i : ℝ) + 1) < y / δ := by rw [hi_cast]; linarith
      have := mul_lt_mul_of_pos_right h1 hδpos
      rwa [div_mul_cancel₀ _ hδpos.ne'] at this
    have hi_pos_lt : (i : ℝ) * δ < y := by
      have hexp : ((i : ℝ) + 1) * δ = (i : ℝ) * δ + δ := by ring
      have hlt : (i : ℝ) * δ < ((i : ℝ) + 1) * δ := by linarith [hδpos, hexp]
      exact hlt.trans hi_lt
    have hai : (a : ℝ) ≤ (i : ℝ) * δ := by
      have hexp : ((i : ℝ) + 2) * δ = (i : ℝ) * δ + 2 * δ := by ring
      have h1 : y - 2 * δ ≤ (i : ℝ) * δ := by linarith [hi_ge, hexp]
      have h2 : y / 2 ≤ y - 2 * δ := by linarith
      exact ha_lt'.le.trans (h2.trans h1)
    have hiA : (i : ℝ) * δ ≤ (A : ℝ) := hi_pos_lt.le.trans hA_gt.le
    have hdeep : ∃ t : I, hr < intervalMin e q t ∧
        z t < z (ancestorTime e q hr) - thinGamma * ((i : ℝ) * δ + (η : ℝ)) := by
      refine ⟨t₁, hq_min2, ?_⟩
      have hγ : 0 < thinGamma := thinGamma_pos
      have hz_anc_x : z (ancestorTime e q hr) - thinGamma * y = x := by
        rw [hy_def]
        field_simp [hγ.ne']
        ring
      have hthin_i : thinGamma * ((i : ℝ) * δ) < thinGamma * y :=
        mul_lt_mul_of_pos_left hi_pos_lt hγ
      have hring : thinGamma * ((i : ℝ) * δ + (η : ℝ)) =
          thinGamma * ((i : ℝ) * δ) + thinGamma * (η : ℝ) := by ring
      linarith [hthin_i, hz_anc_x, hη_bound, ht₁z, hring]
    have hnot : (e, z) ∉ thinEvent (q : I) hr (κ : ℝ) (a : ℝ) (A : ℝ) (η : ℝ) c δ :=
      hK₀ k hk₀
    have hF_low := lower_bound_of_notMem_thinEvent he0 hfib hq_eq hκe hnot hai hiA hdeep
    have hsub := thin_set_subset_aboveSet (e := e) (z := z) (q := q) (q₀ := q₀)
      (h₀ := h₀) (hr := hr) (x := x) (y := y) (δ := δ) (i := i) hfib hq_min1 hq_anc
      hhr_gt (fun r h1 h2 => hρ (by
        rw [Real.dist_eq, abs_of_nonneg (by linarith : 0 ≤ r - h₀)]
        linarith)) hy_def hi_ge hi_lt
    have hvol_le : volume.real {t : I | hr ≤ intervalMin e q t ∧
        z t ≤ z (ancestorTime e q hr) - thinGamma * (((i : ℝ) - 1) * δ) ∧
        ∀ s, IsAncestorTime e s t → hr ≤ e s →
          z (ancestorTime e q hr) - thinGamma * (((i : ℝ) + 1) * δ) ≤ z s} ≤
        volume.real (aboveSet e z q₀ h₀ x (3 * thinGamma * δ)) :=
      measureReal_mono hsub (measure_ne_top _ _)
    exact hF_low.trans hvol_le
  exact tendsto_of_scale_lower_bound
    (mul_pos (by norm_num : (0 : ℝ) < 3) thinGamma_pos) (half_pos hc)
    (aboveSet_mono e z q₀ h₀ x) hlower

/-- **Mass near all levels in the subtrees above a point.** Almost surely, for all `q` and `h`,
let `c'` be the ancestor at height `h` of the point visited at time `q`, and let `x` be a level
between the least label of the component above `c'` that is visited at time `q` and the label of
`c'`. The points of this component with label at most `x + ε` whose segment to `c'` stays above
`x` have a mass that is large compared to `ε ^ (7 / 2)`. -/
theorem IsScaledCodeLimit.ae_forall_tendsto_volume_above
    {μ : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))} (hμ : IsScaledCodeLimit μ) :
    ∀ᵐ p ∂(μ : Measure (C(I, ℝ) × C(I, ℝ))), ∀ (q : I) (h x : ℝ), 0 ≤ h → h < p.1 q →
      x < p.2 (ancestorTime p.1 q h) →
      (∃ t, h < intervalMin p.1 q t ∧ p.2 t < x) →
      Tendsto (fun ε : ℝ => ε ^ (-(7 / 2) : ℝ) * volume.real {t : I | h < intervalMin p.1 q t ∧
        p.2 t ≤ x + ε ∧
        ∀ s, IsAncestorTime p.1 s t → h ≤ p.1 s → x < p.2 s}) (𝓝[>] 0) atTop := by
  obtain ⟨c, hc, hbound⟩ := exists_c_measure_thinEvent_le hμ
  obtain ⟨D, hDc, hDd, hbc⟩ := ae_forall_thinEvent_eventually_false hbound
  have hends := IsScaledCodeLimit.ae_apply_ends hμ
  have hfib_ae := IsScaledCodeLimit.ae_forall_eq_of_codingDist_eq_zero hμ
  filter_upwards [hends, hfib_ae, hbc] with p hp_ends hp_fib hp_bc
  intro q h₀ x hh₀ hq hx ht₁
  have he0 : p.1 0 = 0 := hp_ends.2.1
  have hnonneg : ∀ t : I, 0 ≤ p.1 t := by
    intro t
    by_cases ht0 : t = 0
    · rw [ht0, he0]
    by_cases ht1 : t = 1
    · rw [ht1, hp_ends.2.2.1]
    · have htIoo : t ∈ Set.Ioo (0 : I) 1 := by
        constructor
        · exact lt_of_le_of_ne t.2.1 (fun h => ht0 h.symm)
        · exact lt_of_le_of_ne t.2.2 (fun h => ht1 h)
      exact (hp_ends.1 t htIoo).le
  have hbc_p : ∀ (q' : D) (h κ a A η : ℚ), 0 < a → 0 < η → 0 < κ → κ < 1 →
      ∀ᶠ k in atTop, (p.1, p.2) ∉ thinEvent (q' : I) (h : ℝ) (κ : ℝ) (a : ℝ) (A : ℝ)
        (η : ℝ) c ((1 / 2 : ℝ) ^ k) := by
    intro q' h κ a A η ha hη hκ hκ1
    let θ : {θ : ThinParam D // θ.Valid} :=
      ⟨(q', h, κ, a, A, η),
        ⟨by exact_mod_cast ha, by exact_mod_cast hη, by exact_mod_cast hκ, by exact_mod_cast hκ1⟩⟩
    have := hp_bc θ
    simpa [θ] using this
  exact tendsto_volume_above_of_bc he0 hnonneg hp_fib hc hDd hbc_p q h₀ x hh₀ hq hx ht₁

end BrownianMap

/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Snake.PositiveCodeLaw
public import BrownianMap.Snake.Mirror
public import BrownianMap.Quadrangulations.LeastCorners
public import BrownianMap.Probability.ClosedSetSelection
public import BrownianMap.Probability.LimitComparison
public import Mathlib.MeasureTheory.Measure.Tight

/-!
# Uniform positive trees against uniform trees rerooted at the least label

For any family of rescaled codes of trees by a space `E`, with a continuous label function and a
continuous rerooting action, we compare the laws of the codes of uniform positive trees with the
laws of the codes of uniform trees rerooted at a corner of least label. We deduce tightness,
integral comparison bounds, and the transfer of almost sure properties.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped unitInterval ENNReal
open scoped Classical

namespace BrownianMap

/-- A family of codes of trees by the elements of a space `E`, with a continuous label function
`z` and a continuous action `Ψ` of the times, such that rerooting a tree with `n` edges at the
corner `k` of its contour reroots its code at the time `k / (2 n)`. -/
structure IsRerootCode {E : Type*} [TopologicalSpace E]
    (code : ∀ n, IncrementTreeWithEdges n → E) (z : E → C(I, ℝ)) (Ψ : I × E → E) : Prop where
  /-- The label function is continuous. -/
  continuous_label : Continuous z
  /-- Rerooting is continuous in the time and the code. -/
  continuous_reroot : Continuous Ψ
  /-- The label function of the code of a tree is the function of its rescaled labels. -/
  label_code : ∀ (n : ℕ) (T : IncrementTreeWithEdges n), z (code n T) = T.scaledLabels
  /-- Rerooting a tree at a corner reroots its code at the time of this corner. -/
  reroot_code : ∀ (n : ℕ) (T : IncrementTreeWithEdges n) (k : ℕ) (u : I), k ≤ 2 * n →
    ((2 * n : ℕ) : ℝ) * u = k →
      Ψ (u, code n T) = code n (IncrementTreeWithEdges.shift^[k] T)

namespace IsRerootCode

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
  {code : ∀ n, IncrementTreeWithEdges n → E} {z : E → C(I, ℝ)} {Ψ : I × E → E}

private lemma incrementTree_eq_nil_of_numNodes_eq_zero {T : IncrementTree}
    (hT : T.numNodes = 0) : T = .nil := by
  cases T with
  | nil => rfl
  | node ε t s => simp [BinaryTree.numNodes] at hT

/-! ### Interpolation between corners -/

private lemma tent_eq_one_sub_of_mem {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    tent x = 1 - x := by
  unfold tent
  rw [abs_of_nonneg hx0]
  exact max_eq_right (by linarith)

private lemma tent_eq_one_add_of_mem {x : ℝ} (hx0 : -1 ≤ x) (hx1 : x ≤ 0) :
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

private lemma interpolate_eq_comb {N : ℕ} (a : ℕ → ℝ) {i : ℕ} (hi : i < N)
    {s : I} (hlo : (i : ℝ) ≤ (N : ℝ) * (s : ℝ)) (hhi : (N : ℝ) * (s : ℝ) ≤ (i : ℝ) + 1) :
    interpolate N a s = (1 - ((N : ℝ) * (s : ℝ) - i)) * a i +
      ((N : ℝ) * (s : ℝ) - i) * a (i + 1) := by
  set z : ℝ := (N : ℝ) * (s : ℝ) - i with hz_def
  have hz0 : 0 ≤ z := by rw [hz_def]; linarith
  have hz1 : z ≤ 1 := by rw [hz_def]; linarith
  have hterm : ∀ k ∈ Finset.range (N + 1),
      a k * tent ((N : ℝ) * (s : ℝ) - k) =
        if k = i then a i * (1 - z) else if k = i + 1 then a (i + 1) * z else 0 := by
    intro k hk
    have hk_le : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases hki : k = i
    · subst hki
      simp [z, tent_eq_one_sub_of_mem hz0 hz1]
    · by_cases hki1 : k = i + 1
      · subst hki1
        have hz' : (N : ℝ) * (s : ℝ) - (i + 1 : ℕ) = z - 1 := by
          rw [hz_def]; push_cast; ring
        rw [hz', tent_eq_one_add_of_mem (by linarith) (by linarith)]
        simp only [hki, ↓reduceIte]
        ring
      · have hzs : (N : ℝ) * (s : ℝ) = z + i := by rw [hz_def]; ring
        have hzero : tent ((N : ℝ) * (s : ℝ) - k) = 0 := by
          by_cases hlt : k < i
          · apply tent_eq_zero_of_one_le
            have hki_ge : (k : ℝ) + 1 ≤ i := by exact_mod_cast (Nat.succ_le_of_lt hlt)
            rw [hzs]; linarith
          · have hgt : i + 1 < k := by
              have : i ≤ k := le_of_not_gt hlt
              omega
            apply tent_eq_zero_of_le_neg_one
            have hik : (i : ℝ) + 2 ≤ k := by exact_mod_cast (Nat.succ_le_of_lt hgt)
            rw [hzs]; linarith
        simp [hki, hki1, hzero]
  calc interpolate N a s
      = ∑ k ∈ Finset.range (N + 1), a k * tent ((N : ℝ) * (s : ℝ) - k) := rfl
    _ = ∑ k ∈ ({i, i + 1} : Finset ℕ), a k * tent ((N : ℝ) * (s : ℝ) - k) := by
        symm
        refine Finset.sum_subset (by
          intro k hk
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk ⊢
          rcases hk with rfl | rfl
          · exact Finset.mem_range.mpr (by omega)
          · exact Finset.mem_range.mpr (by omega)) ?_
        intro k hk hknot
        rw [hterm k hk]
        have hki : k ≠ i := by
          intro h; exact hknot (by simp [h])
        have hki1 : k ≠ i + 1 := by
          intro h; exact hknot (by simp [h])
        simp [hki, hki1]
    _ = a i * (1 - z) + a (i + 1) * z := by
        rw [Finset.sum_pair (by omega)]
        rw [hterm i (Finset.mem_range.mpr (by omega)),
          hterm (i + 1) (Finset.mem_range.mpr (by omega))]
        simp
    _ = (1 - ((N : ℝ) * (s : ℝ) - i)) * a i +
          ((N : ℝ) * (s : ℝ) - i) * a (i + 1) := by
        rw [hz_def]; ring

private lemma interpolate_ge_of_grid_le {N : ℕ} {a : ℕ → ℝ} {k : ℕ}
    (ha : ∀ i, i ≤ N → a k ≤ a i) (s : I) :
    a k ≤ interpolate N a s := by
  set x : ℝ := (N : ℝ) * (s : ℝ) with hx
  have hx0 : 0 ≤ x := mul_nonneg (Nat.cast_nonneg N) s.2.1
  have hxN : x ≤ (N : ℝ) := by
    calc x = (N : ℝ) * (s : ℝ) := rfl
      _ ≤ (N : ℝ) * 1 := mul_le_mul_of_nonneg_left s.2.2 (Nat.cast_nonneg N)
      _ = N := mul_one _
  by_cases hxeq : x = (N : ℝ)
  · have hs : (N : ℝ) * (s : ℝ) = (N : ℝ) := hxeq
    rw [interpolate_apply_of_eq a le_rfl hs]
    exact ha N le_rfl
  · have hxlt : x < (N : ℝ) := lt_of_le_of_ne hxN hxeq
    let r := ⌊x⌋₊
    have hrle : (r : ℝ) ≤ x := Nat.floor_le hx0
    have hrlt : x < (r : ℝ) + 1 := Nat.lt_floor_add_one x
    have hrN : r < N := by
      have : (r : ℝ) < (N : ℝ) := lt_of_le_of_lt hrle hxlt
      exact_mod_cast this
    have hr1 : r + 1 ≤ N := by omega
    have hw1 : 0 ≤ 1 - (x - (r : ℝ)) := by linarith
    have hw2 : 0 ≤ x - (r : ℝ) := by linarith
    have ha1 : a k ≤ a r := ha r (by omega)
    have ha2 : a k ≤ a (r + 1) := ha (r + 1) hr1
    rw [interpolate_eq_comb a hrN hrle hrlt.le]
    have h1 := mul_le_mul_of_nonneg_left ha1 hw1
    have h2 := mul_le_mul_of_nonneg_left ha2 hw2
    have hsum : (1 - (x - (r : ℝ))) * a k + (x - (r : ℝ)) * a k = a k := by ring
    nlinarith

/-! ### The time of a corner and the minimum of the labels -/

private lemma getD_contourLabels_mem_vertexLabels (T : IncrementTree) {i : ℕ}
    (hi : i ≤ 2 * T.numNodes) :
    (T.contourLabels 0).getD i 0 ∈ T.vertexLabels 0 := by
  apply (IncrementTree.mem_contourLabels_iff T 0 _).1
  have hlen : i < (T.contourLabels 0).length := by
    rw [IncrementTree.length_contourLabels]; omega
  rw [List.getD_eq_getElem _ _ hlen]
  exact List.getElem_mem hlen

private noncomputable def cornerTime (n k : ℕ) (hn : 1 ≤ n) (hk : k ≤ 2 * n) : I :=
  ⟨(k : ℝ) / ((2 * n : ℕ) : ℝ), by
    have hpos : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hcast : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by push_cast; ring
      rw [hcast]; linarith
    refine ⟨div_nonneg (Nat.cast_nonneg k) hpos.le, ?_⟩
    rw [div_le_one hpos]
    exact_mod_cast hk⟩

private lemma cornerTime_mul (n k : ℕ) (hn : 1 ≤ n) (hk : k ≤ 2 * n) :
    ((2 * n : ℕ) : ℝ) * (cornerTime n k hn hk : ℝ) = (k : ℝ) := by
  have hden : ((2 * n : ℕ) : ℝ) ≠ 0 := by
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hcast : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by push_cast; ring
    rw [hcast]; linarith
  dsimp [cornerTime]
  exact mul_div_cancel₀ (k : ℝ) hden

private lemma scaledLabels_min {n : ℕ} (hn : 1 ≤ n) (T : IncrementTreeWithEdges n)
    {k : ℕ} (hk : T.1.IsMinCorner k) (hk_le : k ≤ 2 * n) :
    ∀ s : I, T.scaledLabels (cornerTime n k hn hk_le) ≤ T.scaledLabels s := by
  intro s
  dsimp [IncrementTreeWithEdges.scaledLabels]
  refine mul_le_mul_of_nonneg_left ?_ ?_
  · have ha : ∀ i, i ≤ 2 * n →
        (T.1.contourLabels 0).getD k 0 ≤ (T.1.contourLabels 0).getD i 0 := by
      intro i hi
      have hmem : (T.1.contourLabels 0).getD i 0 ∈ T.1.vertexLabels 0 :=
        getD_contourLabels_mem_vertexLabels T.1 (by rw [T.2]; exact hi)
      exact hk.2 _ hmem
    have hu : interpolate (2 * n) (fun i => ((T.1.contourLabels 0).getD i 0 : ℝ))
        (cornerTime n k hn hk_le) =
        ((T.1.contourLabels 0).getD k 0 : ℝ) := by
      apply interpolate_apply_of_eq _ hk_le
      exact_mod_cast cornerTime_mul n k hn hk_le
    rw [hu]
    exact interpolate_ge_of_grid_le (a := fun i => ((T.1.contourLabels 0).getD i 0 : ℝ))
      (k := k) (fun i hi => by exact_mod_cast ha i hi) s
  · exact Real.rpow_nonneg (by positivity) _

/-! ### The rerooted law -/

private lemma numNodes_shift_iterate (T : IncrementTree) (k : ℕ) :
    (IncrementTree.shift^[k] T).numNodes = T.numNodes := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', IncrementTree.numNodes_shift, ih]

@[instance_reducible] private noncomputable def treeFintype (n : ℕ) :
    Fintype (IncrementTreeWithEdges n) :=
  Fintype.ofFinite _

private noncomputable def rerootedMeasure (code : ∀ n, IncrementTreeWithEdges n → E) (n : ℕ) :
    Measure E :=
  let _ := treeFintype n
  ∑ T : IncrementTreeWithEdges n,
    ((Fintype.card (IncrementTreeWithEdges n) : ℝ≥0∞)⁻¹) •
      ∑ k ∈ (Finset.range (2 * n)).filter T.1.IsMinCorner,
        ((T.1.minCorners : ℝ≥0∞)⁻¹) •
          Measure.dirac (code n (IncrementTreeWithEdges.shift^[k] T))

private lemma card_filter_minCorners (n : ℕ) (T : IncrementTreeWithEdges n) :
    ((Finset.range (2 * n)).filter T.1.IsMinCorner).card = T.1.minCorners := by
  unfold IncrementTree.minCorners
  rw [T.2]

omit [MetricSpace E] [BorelSpace E] in
private lemma rerootedMeasure_univ {n : ℕ} (hn : 1 ≤ n) :
    rerootedMeasure code n Set.univ = 1 := by
  classical
  let _ := treeFintype n
  have hinner : ∀ T : IncrementTreeWithEdges n,
      (∑ k ∈ (Finset.range (2 * n)).filter T.1.IsMinCorner,
        ((T.1.minCorners : ℝ≥0∞)⁻¹) •
          Measure.dirac (code n (IncrementTreeWithEdges.shift^[k] T))) Set.univ = 1 := by
    intro T
    rw [Measure.finsetSum_apply]
    simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [Finset.sum_const, nsmul_eq_mul, card_filter_minCorners]
    have hMpos : (1 : ℝ≥0∞) ≤ (T.1.minCorners : ℝ≥0∞) := by
      exact_mod_cast IncrementTree.one_le_minCorners T.1 (by rw [T.2]; exact hn)
    have hM0 : (T.1.minCorners : ℝ≥0∞) ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hMpos)
    have hMtop : (T.1.minCorners : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
    simpa [mul_comm] using ENNReal.mul_inv_cancel hM0 hMtop
  rw [rerootedMeasure]
  simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, hinner, smul_eq_mul,
    mul_one, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  have hN0 : (Fintype.card (IncrementTreeWithEdges n) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hNtop : (Fintype.card (IncrementTreeWithEdges n) : ℝ≥0∞) ≠ ∞ :=
    ENNReal.natCast_ne_top _
  simpa [mul_comm] using ENNReal.mul_inv_cancel hN0 hNtop

omit [MetricSpace E] [BorelSpace E] in
private noncomputable def rerootedMeasureAll (n : ℕ) : Measure E :=
  if 1 ≤ n then rerootedMeasure code n
  else ((uniformLaw (IncrementTreeWithEdges n)).map (code n) : ProbabilityMeasure E)

omit [MetricSpace E] [BorelSpace E] in
private lemma rerootedMeasureAll_of_ge {n : ℕ} (hn : 1 ≤ n) :
    rerootedMeasureAll (code := code) n = rerootedMeasure code n := by
  unfold rerootedMeasureAll
  rw [ite_eq_left hn]

omit [MetricSpace E] [BorelSpace E] in
private lemma isProbabilityMeasure_rerootedMeasureAll (n : ℕ) :
    IsProbabilityMeasure (rerootedMeasureAll (code := code) n) := by
  by_cases hn : 1 ≤ n
  · rw [rerootedMeasureAll_of_ge (code := code) hn]
    exact ⟨rerootedMeasure_univ (code := code) hn⟩
  · unfold rerootedMeasureAll
    rw [ite_eq_right hn]
    infer_instance

omit [MetricSpace E] [BorelSpace E] in
private noncomputable def rerootedLaw (code : ∀ n, IncrementTreeWithEdges n → E) (n : ℕ) :
    ProbabilityMeasure E :=
  ⟨rerootedMeasureAll (code := code) n,
    isProbabilityMeasure_rerootedMeasureAll (code := code) n⟩

omit [MetricSpace E] [BorelSpace E] in
private lemma rerootedLaw_coe_of_ge {n : ℕ} (hn : 1 ≤ n) :
    (rerootedLaw code n : Measure E) = rerootedMeasure code n := by
  change rerootedMeasureAll (code := code) n = rerootedMeasure code n
  exact rerootedMeasureAll_of_ge (code := code) hn

omit [MetricSpace E] [BorelSpace E] in
private lemma lintegral_rerootedMeasure {n : ℕ} (f : E → ℝ≥0∞)
    (hf : Measurable f) :
    ∫⁻ p, f p ∂(rerootedMeasure code n) =
      IncrementTree.rerootedMean n
        (fun T => if h : T.numNodes = n then f (code n ⟨T, h⟩) else 0) := by
  classical
  let _ := treeFintype n
  set F : IncrementTree → ℝ≥0∞ :=
    fun T => if h : T.numNodes = n then f (code n ⟨T, h⟩) else 0
  have hLHS : ∫⁻ p, f p ∂(rerootedMeasure code n) =
      ∑ T : IncrementTreeWithEdges n,
        ((Fintype.card (IncrementTreeWithEdges n) : ℝ≥0∞)⁻¹) *
          ∑ k ∈ (Finset.range (2 * n)).filter T.1.IsMinCorner,
            ((T.1.minCorners : ℝ≥0∞)⁻¹) *
              f (code n (IncrementTreeWithEdges.shift^[k] T)) := by
    rw [rerootedMeasure]
    simp only [lintegral_finsetSum_measure, lintegral_smul_measure, smul_eq_mul,
      lintegral_dirac' _ hf]
  have hRHS : IncrementTree.rerootedMean n F =
      ∑ T : IncrementTreeWithEdges n,
        ((Fintype.card (IncrementTreeWithEdges n) : ℝ≥0∞)⁻¹) *
          ∑ k ∈ (Finset.range (2 * n)).filter T.1.IsMinCorner,
            ((T.1.minCorners : ℝ≥0∞)⁻¹) *
              f (code n (IncrementTreeWithEdges.shift^[k] T)) := by
    rw [rerootedMean_eq_lintegral n F, lintegral_uniformLaw]
    have hinner : ∀ T : IncrementTreeWithEdges n,
        (∑ k ∈ (Finset.range (2 * n)).filter T.1.IsMinCorner,
          F (IncrementTree.shift^[k] T.1)) =
        ∑ k ∈ (Finset.range (2 * n)).filter T.1.IsMinCorner,
          f (code n (IncrementTreeWithEdges.shift^[k] T)) := by
      intro T
      refine Finset.sum_congr rfl fun k hk => ?_
      have hnum : (IncrementTree.shift^[k] T.1).numNodes = n := by
        rw [numNodes_shift_iterate, T.2]
      dsimp [F]
      rw [dite_eq_left hnum]
      congr 1
      have hsub : (⟨IncrementTree.shift^[k] T.1, hnum⟩ : IncrementTreeWithEdges n) =
          IncrementTreeWithEdges.shift^[k] T :=
        Subtype.ext (IncrementTreeWithEdges.coe_iterate_shift T k).symm
      rw [hsub]
    have hsum : (∑ T : IncrementTreeWithEdges n,
        ((T.1.minCorners : ℝ≥0∞)⁻¹) *
          ∑ k ∈ (Finset.range (2 * n)).filter T.1.IsMinCorner,
            F (IncrementTree.shift^[k] T.1)) =
        ∑ T : IncrementTreeWithEdges n,
          ((T.1.minCorners : ℝ≥0∞)⁻¹) *
            ∑ k ∈ (Finset.range (2 * n)).filter T.1.IsMinCorner,
              f (code n (IncrementTreeWithEdges.shift^[k] T)) :=
      Finset.sum_congr rfl fun T _ => by rw [hinner T]
    rw [hsum, ENNReal.div_eq_inv_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.mul_sum]
  rw [hLHS, hRHS]

omit [MetricSpace E] [BorelSpace E] in
private lemma lintegral_rerootedLaw {n : ℕ} (hn : 1 ≤ n) (f : E → ℝ≥0∞)
    (hf : Measurable f) :
    ∫⁻ p, f p ∂(rerootedLaw code n : Measure E) =
      IncrementTree.rerootedMean n
        (fun T => if h : T.numNodes = n then f (code n ⟨T, h⟩) else 0) := by
  change ∫⁻ p, f p ∂(rerootedMeasureAll (code := code) n) = _
  rw [rerootedMeasureAll_of_ge (code := code) hn]
  exact lintegral_rerootedMeasure f hf

omit [MetricSpace E] [BorelSpace E] in
private lemma lintegral_positiveLaw (n : ℕ) (f : E → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ p, f p ∂(((uniformLaw (PositiveTreeWithEdges n)).map
        (fun T => code n T.1) : ProbabilityMeasure E) : Measure E) =
      IncrementTree.positiveMean n
        (fun T => if h : T.numNodes = n then f (code n ⟨T, h⟩) else 0) := by
  classical
  set F : IncrementTree → ℝ≥0∞ :=
    fun T => if h : T.numNodes = n then f (code n ⟨T, h⟩) else 0
  rw [ProbabilityMeasure.toMeasure_map]
  have hmeas : Measurable (fun T : PositiveTreeWithEdges n => code n T.1) := by measurability
  rw [lintegral_map hf hmeas]
  rw [← PositiveTreeWithEdges.lintegral_uniformLaw_eq n F]
  refine lintegral_congr fun T => ?_
  dsimp [F]
  rw [dite_eq_left T.1.2]

omit [MetricSpace E] [MeasurableSpace E] [BorelSpace E] in
private lemma F_shift_apply (f : E → ℝ≥0∞) {n : ℕ} (T : IncrementTreeWithEdges n) (k : ℕ) :
    (if h : (IncrementTree.shift^[k] T.1).numNodes = n then
        f (code n ⟨IncrementTree.shift^[k] T.1, h⟩) else 0) =
      f (code n (IncrementTreeWithEdges.shift^[k] T)) := by
  have hnum : (IncrementTree.shift^[k] T.1).numNodes = n := by
    rw [numNodes_shift_iterate, T.2]
  rw [dite_eq_left hnum]
  congr 1
  have hsub : (⟨IncrementTree.shift^[k] T.1, hnum⟩ : IncrementTreeWithEdges n) =
      IncrementTreeWithEdges.shift^[k] T :=
    Subtype.ext (IncrementTreeWithEdges.coe_iterate_shift T k).symm
  rw [hsub]

omit [MetricSpace E] [BorelSpace E] in
private lemma map_integral_uniformLaw {n : ℕ} (f : E → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ p, f p ∂(((uniformLaw (IncrementTreeWithEdges n)).map (code n) :
        ProbabilityMeasure E) : Measure E) =
      ∫⁻ T : IncrementTreeWithEdges n, f (code n T)
        ∂(uniformLaw (IncrementTreeWithEdges n) :
          Measure (IncrementTreeWithEdges n)) := by
  rw [ProbabilityMeasure.toMeasure_map]
  exact lintegral_map hf (by measurability)

omit [MetricSpace E] in
private lemma rerootedMeasure_apply_le {n : ℕ} (hn : 1 ≤ n) {B C : Set E}
    (hB : MeasurableSet B) (hC : MeasurableSet C)
    (hBC : ∀ T : IncrementTreeWithEdges n, code n T ∉ C →
      ∀ k ∈ (Finset.range (2 * n)).filter T.1.IsMinCorner,
        code n (IncrementTreeWithEdges.shift^[k] T) ∉ B) :
    rerootedMeasure code n B ≤
      (((uniformLaw (IncrementTreeWithEdges n)).map (code n) :
        ProbabilityMeasure E) : Measure E) C := by
  classical
  let fB : E → ℝ≥0∞ := B.indicator 1
  have hfB : Measurable fB := measurable_const.indicator hB
  let F : IncrementTree → ℝ≥0∞ :=
    fun T => if h : T.numNodes = n then fB (code n ⟨T, h⟩) else 0
  have hstep1 : rerootedMeasure code n B =
      ∫⁻ p, fB p ∂(rerootedMeasure code n) := (lintegral_indicator_one hB).symm
  have hstep2 : ∫⁻ p, fB p ∂(rerootedMeasure code n) =
      IncrementTree.rerootedMean n F :=
    lintegral_rerootedMeasure (code := code) fB hfB
  have hstep3 : IncrementTree.rerootedMean n F =
      ∫⁻ T : IncrementTreeWithEdges n,
        ((T.1.minCorners : ℝ≥0∞)⁻¹) *
          ∑ k ∈ (Finset.range (2 * n)).filter T.1.IsMinCorner,
            F (IncrementTree.shift^[k] T.1)
        ∂(uniformLaw (IncrementTreeWithEdges n) :
          Measure (IncrementTreeWithEdges n)) :=
    rerootedMean_eq_lintegral n F
  have hpoint : ∀ T : IncrementTreeWithEdges n,
      ((T.1.minCorners : ℝ≥0∞)⁻¹) *
          ∑ k ∈ (Finset.range (2 * n)).filter T.1.IsMinCorner,
            F (IncrementTree.shift^[k] T.1) ≤
        C.indicator (1 : E → ℝ≥0∞) (code n T) := by
    intro T
    have hFk : ∀ k,
        F (IncrementTree.shift^[k] T.1) =
          B.indicator (1 : E → ℝ≥0∞)
            (code n (IncrementTreeWithEdges.shift^[k] T)) := by
      intro k
      dsimp [F, fB]
      exact F_shift_apply (code := code) (B.indicator (1 : E → ℝ≥0∞)) (T := T) k
    have hsum_le : (∑ k ∈ (Finset.range (2 * n)).filter T.1.IsMinCorner,
          F (IncrementTree.shift^[k] T.1)) ≤ (T.1.minCorners : ℝ≥0∞) := by
      calc (∑ k ∈ (Finset.range (2 * n)).filter T.1.IsMinCorner,
            F (IncrementTree.shift^[k] T.1))
          ≤ ∑ k ∈ (Finset.range (2 * n)).filter T.1.IsMinCorner,
              (1 : ℝ≥0∞) := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [hFk k]
            by_cases hmem : code n (IncrementTreeWithEdges.shift^[k] T) ∈ B <;> simp [hmem]
        _ = (((Finset.range (2 * n)).filter T.1.IsMinCorner).card : ℝ≥0∞) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        _ = (T.1.minCorners : ℝ≥0∞) := by rw [card_filter_minCorners]
    by_cases hTC : code n T ∈ C
    · rw [Set.indicator_of_mem hTC]
      calc ((T.1.minCorners : ℝ≥0∞)⁻¹) *
            ∑ k ∈ (Finset.range (2 * n)).filter T.1.IsMinCorner,
              F (IncrementTree.shift^[k] T.1)
          ≤ ((T.1.minCorners : ℝ≥0∞)⁻¹) * (T.1.minCorners : ℝ≥0∞) :=
            mul_le_mul_of_nonneg_left hsum_le zero_le
        _ = 1 := by
            have hM0 : (T.1.minCorners : ℝ≥0∞) ≠ 0 := by
              exact_mod_cast (ne_of_gt (IncrementTree.one_le_minCorners T.1
                (by rw [T.2]; exact hn)))
            have hMtop : (T.1.minCorners : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
            simpa [mul_comm] using ENNReal.mul_inv_cancel hM0 hMtop
    · rw [Set.indicator_of_notMem hTC]
      have hzero : ∑ k ∈ (Finset.range (2 * n)).filter T.1.IsMinCorner,
            F (IncrementTree.shift^[k] T.1) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [hFk k]
        have hk_notB := hBC T hTC k hk
        exact Set.indicator_of_notMem hk_notB _
      rw [hzero, mul_zero]
  calc rerootedMeasure code n B
      = IncrementTree.rerootedMean n F := hstep1.trans hstep2
    _ = ∫⁻ T : IncrementTreeWithEdges n,
          ((T.1.minCorners : ℝ≥0∞)⁻¹) *
            ∑ k ∈ (Finset.range (2 * n)).filter T.1.IsMinCorner,
              F (IncrementTree.shift^[k] T.1)
          ∂(uniformLaw (IncrementTreeWithEdges n) :
            Measure (IncrementTreeWithEdges n)) := hstep3
    _ ≤ ∫⁻ T : IncrementTreeWithEdges n,
          C.indicator (1 : E → ℝ≥0∞) (code n T)
          ∂(uniformLaw (IncrementTreeWithEdges n) :
            Measure (IncrementTreeWithEdges n)) := lintegral_mono hpoint
    _ = ∫⁻ p, C.indicator (1 : E → ℝ≥0∞) p
          ∂(((uniformLaw (IncrementTreeWithEdges n)).map (code n) :
            ProbabilityMeasure E) : Measure E) :=
          (map_integral_uniformLaw (code := code)
            (C.indicator (1 : E → ℝ≥0∞))
            (measurable_const.indicator hC)).symm
    _ = (((uniformLaw (IncrementTreeWithEdges n)).map (code n) :
            ProbabilityMeasure E) : Measure E) C :=
          lintegral_indicator_one hC

omit [MetricSpace E] [BorelSpace E] in
private lemma rerootedLaw_le_mul_positiveLaw {n : ℕ} (hn : 1 ≤ n)
    (f : E → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ p, f p ∂(rerootedLaw code n : Measure E) ≤
      12 * ∫⁻ p, f p
        ∂(((uniformLaw (PositiveTreeWithEdges n)).map
            (fun T => code n T.1) : ProbabilityMeasure E) : Measure E) := by
  classical
  let F : IncrementTree → ℝ≥0∞ :=
    fun T => if h : T.numNodes = n then f (code n ⟨T, h⟩) else 0
  rw [lintegral_rerootedLaw (code := code) hn f hf]
  rw [lintegral_positiveLaw (code := code) n f hf]
  exact IncrementTree.rerootedMean_le n hn F

omit [MetricSpace E] [BorelSpace E] in
private lemma positiveLaw_le_sqrt_rerootedLaw {n : ℕ} (hn : 1 ≤ n)
    (f : E → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ p, f p
        ∂(((uniformLaw (PositiveTreeWithEdges n)).map
            (fun T => code n T.1) : ProbabilityMeasure E) : Measure E) ≤
      17 * (∫⁻ p, f p ^ 2 ∂(rerootedLaw code n : Measure E)) ^ (1 / 2 : ℝ) := by
  classical
  let F : IncrementTree → ℝ≥0∞ :=
    fun T => if h : T.numNodes = n then f (code n ⟨T, h⟩) else 0
  have hf2 : Measurable (fun p : E => f p ^ 2) := hf.pow_const 2
  have hR : ∫⁻ p, f p ^ 2 ∂(rerootedLaw code n : Measure E) =
      IncrementTree.rerootedMean n (fun T => F T ^ 2) := by
    rw [lintegral_rerootedLaw (code := code) hn (fun p => f p ^ 2) hf2]
    congr 1
    funext T
    dsimp [F]
    by_cases h : T.numNodes = n
    · rw [dite_eq_left h, dite_eq_left h]
    · rw [dite_eq_right h, dite_eq_right h]
      simp
  rw [lintegral_positiveLaw (code := code) n f hf, hR]
  exact IncrementTree.positiveMean_le n hn F

omit [MetricSpace E] [BorelSpace E] in
private lemma positiveLaw_apply_le_sqrt {n : ℕ} (hn : 1 ≤ n) {S : Set E}
    (hS : MeasurableSet S) :
    (((uniformLaw (PositiveTreeWithEdges n)).map
        (fun T => code n T.1) : ProbabilityMeasure E) : Measure E) S ≤
      17 * (rerootedLaw code n : Measure E) S ^ (1 / 2 : ℝ) := by
  have hf : Measurable (S.indicator (1 : E → ℝ≥0∞)) := measurable_const.indicator hS
  have h := positiveLaw_le_sqrt_rerootedLaw (code := code) hn
    (S.indicator (1 : E → ℝ≥0∞)) hf
  rw [lintegral_indicator_one hS] at h
  have hsq : ∫⁻ p, (S.indicator (1 : E → ℝ≥0∞)) p ^ 2
        ∂(rerootedLaw code n : Measure E) =
      ∫⁻ p, (S.indicator (1 : E → ℝ≥0∞)) p ∂(rerootedLaw code n : Measure E) := by
    exact lintegral_congr fun p => by
      by_cases hp : p ∈ S <;> simp [Set.indicator, hp]
  rw [hsq, lintegral_indicator_one hS] at h
  exact h

/-! ### Closedness of the sets of minimizers -/

private def argminSet {E' : Type*} (z : E' → C(I, ℝ)) : Set (I × E') :=
  {q | ∀ s : I, z q.2 q.1 ≤ z q.2 s}

private lemma isClosed_argminSet {E' : Type*} [TopologicalSpace E'] {z : E' → C(I, ℝ)}
    (hz : Continuous z) : IsClosed (argminSet z) := by
  have hcont : Continuous fun q : I × E' => z q.2 q.1 :=
    continuous_eval.comp ((hz.comp continuous_snd).prodMk continuous_fst)
  have h : argminSet z = ⋂ s : I, {q | z q.2 q.1 ≤ z q.2 s} := by
    ext q
    simp [argminSet]
  rw [h]
  exact isClosed_iInter fun s =>
    isClosed_le hcont ((continuous_eval_const s).comp (hz.comp continuous_snd))

omit [MeasurableSpace E] [BorelSpace E] in
private lemma isClosed_argminImage {m : Set (I × E)} (hm : IsClosed m)
    {Ψ : I × E → E} (hΨ : Continuous Ψ) {A : Set E} (hA : IsClosed A) :
    IsClosed {p : E | ∃ u : I, (u, p) ∈ m ∧ Ψ (u, p) ∈ A} := by
  have hset : {p : E | ∃ u : I, (u, p) ∈ m ∧ Ψ (u, p) ∈ A} =
      Prod.snd '' (m ∩ Ψ ⁻¹' A) := by
    ext p
    constructor
    · rintro ⟨u, hum, huA⟩
      exact ⟨(u, p), ⟨hum, huA⟩, rfl⟩
    · rintro ⟨⟨u, q⟩, ⟨hum, hqA⟩, rfl⟩
      exact ⟨u, hum, hqA⟩
  rw [hset]
  exact isClosedMap_snd_of_compactSpace _ (hm.inter (hA.preimage hΨ))

omit [MeasurableSpace E] [BorelSpace E] in
private lemma cornerTime_mem_argmin (h : IsRerootCode code z Ψ) {n : ℕ} (hn : 1 ≤ n)
    (T : IncrementTreeWithEdges n) {k : ℕ} (hk : T.1.IsMinCorner k) (hk_le : k ≤ 2 * n) :
    (cornerTime n k hn hk_le, code n T) ∈ argminSet z := by
  intro s
  rw [h.label_code n T]
  exact scaledLabels_min hn T hk hk_le s

private lemma rerootedMeasure_apply_le_argmin (h : IsRerootCode code z Ψ) {n : ℕ}
    (hn : 1 ≤ n) {A : Set E} (hA : IsClosed A) :
    rerootedMeasure code n A ≤
      (((uniformLaw (IncrementTreeWithEdges n)).map (code n) :
        ProbabilityMeasure E) : Measure E)
        {p | ∃ u : I, (u, p) ∈ argminSet z ∧ Ψ (u, p) ∈ A} := by
  have hm : IsClosed (argminSet z) := isClosed_argminSet h.continuous_label
  have hC : MeasurableSet {p : E | ∃ u : I, (u, p) ∈ argminSet z ∧ Ψ (u, p) ∈ A} :=
    (isClosed_argminImage hm h.continuous_reroot hA).measurableSet
  refine rerootedMeasure_apply_le (code := code) hn hA.measurableSet hC ?_
  intro T hT k hk hmemA
  apply hT
  have hkmin : T.1.IsMinCorner k := (Finset.mem_filter.1 hk).2
  have hk_le : k ≤ 2 * n := by
    have : k < 2 * T.1.numNodes := hkmin.1
    rw [T.2] at this
    omega
  refine ⟨cornerTime n k hn hk_le, cornerTime_mem_argmin h hn T hkmin hk_le, ?_⟩
  rw [h.reroot_code n T k (cornerTime n k hn hk_le) hk_le
    (cornerTime_mul n k hn hk_le)]
  exact hmemA

/-! ### Main results -/

/-- If the laws of the codes of uniform trees are tight, then the laws of the codes of uniform
positive trees are tight. -/
theorem isTightMeasureSet_positive (h : IsRerootCode code z Ψ)
    (hT : IsTightMeasureSet (range fun n =>
      ((uniformLaw (IncrementTreeWithEdges n)).map (code n) : Measure E))) :
    IsTightMeasureSet (range fun n =>
      ((uniformLaw (PositiveTreeWithEdges n)).map (fun T => code n T.1) : Measure E)) := by
  classical
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hT ⊢
  intro ε hε
  by_cases hεtop : ε = ∞
  · refine ⟨∅, isCompact_empty, fun μ _ => ?_⟩
    simp [hεtop]
  · have hdivpos : 0 < ε / 17 :=
      ENNReal.div_pos (ne_of_gt hε) ENNReal.ofNat_ne_top
    let ε' : ℝ≥0∞ := (ε / 17) ^ 2
    have hε'pos : 0 < ε' := by
      dsimp [ε']
      have hne : ε / 17 ≠ 0 := ne_of_gt hdivpos
      rw [pow_two]
      exact ENNReal.mul_pos hne hne
    have hsqrt : (ε' : ℝ≥0∞) ^ (1 / 2 : ℝ) = ε / 17 := by
      dsimp [ε']
      rw [← ENNReal.rpow_natCast (ε / 17) 2, ← ENNReal.rpow_mul]
      have hhalf : ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
      rw [hhalf, ENNReal.rpow_one]
    have h17 : (17 : ℝ≥0∞) * (ε' : ℝ≥0∞) ^ (1 / 2 : ℝ) = ε := by
      rw [hsqrt]
      exact ENNReal.mul_div_cancel (by norm_num) ENNReal.ofNat_ne_top
    obtain ⟨K, hKcompact, hKle⟩ := hT ε' hε'pos
    have hKmeas : MeasurableSet K := hKcompact.isClosed.measurableSet
    let J : Set E := Ψ '' (Set.univ ×ˢ K)
    have hJcompact : IsCompact J :=
      (isCompact_univ.prod hKcompact).image h.continuous_reroot
    have hJmeas : MeasurableSet J := hJcompact.isClosed.measurableSet
    let T₀ : IncrementTreeWithEdges 0 := ⟨.nil, rfl⟩
    let J' : Set E := J ∪ {code 0 T₀}
    have hJ'compact : IsCompact J' := hJcompact.union isCompact_singleton
    refine ⟨J', hJ'compact, fun μ hμ => ?_⟩
    obtain ⟨n, rfl⟩ := hμ
    have hPK : ∀ n, (((uniformLaw (IncrementTreeWithEdges n)).map (code n) :
        ProbabilityMeasure E) : Measure E) Kᶜ ≤ ε' := by
      intro m
      exact hKle _ (Set.mem_range.mpr ⟨m, rfl⟩)
    have hQ0 : (((uniformLaw (PositiveTreeWithEdges 0)).map
        (fun T : PositiveTreeWithEdges 0 => code 0 T.1) : ProbabilityMeasure E) : Measure E)
        J'ᶜ = 0 := by
      have hmeas : Measurable (fun T : PositiveTreeWithEdges 0 => code 0 T.1) := by
        measurability
      rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hmeas
        (hJ'compact.isClosed.measurableSet.compl)]
      have hempty : (fun T : PositiveTreeWithEdges 0 => code 0 T.1) ⁻¹' J'ᶜ = ∅ := by
        ext T
        have hnil : T.1.1 = .nil := incrementTree_eq_nil_of_numNodes_eq_zero T.1.2
        have hT0 : T.1 = T₀ := Subtype.ext hnil
        have hmem : code 0 T.1 ∈ J' := by
          rw [hT0]
          exact Or.inr (Set.mem_singleton _)
        simpa using hmem
      rw [hempty, measure_empty]
    by_cases hn : n = 0
    · subst hn
      exact hQ0.trans_le hε.le
    · have hn1 : 1 ≤ n := by omega
      have hsub : J'ᶜ ⊆ Jᶜ := by
        intro p hp
        simp only [Set.mem_compl_iff] at hp ⊢
        intro hpJ
        exact hp (Or.inl hpJ)
      have hQJ : (((uniformLaw (PositiveTreeWithEdges n)).map
          (fun T => code n T.1) : ProbabilityMeasure E) : Measure E) Jᶜ ≤
          17 * (rerootedLaw code n : Measure E) Jᶜ ^ (1 / 2 : ℝ) :=
        positiveLaw_apply_le_sqrt (code := code) hn1 hJmeas.compl
      have hRJ : (rerootedLaw code n : Measure E) Jᶜ ≤
          (((uniformLaw (IncrementTreeWithEdges n)).map (code n) :
            ProbabilityMeasure E) : Measure E) Kᶜ := by
        rw [rerootedLaw_coe_of_ge (code := code) hn1]
        refine rerootedMeasure_apply_le (code := code) hn1 hJmeas.compl hKmeas.compl ?_
        intro T hTK k hk
        have hTKmem : code n T ∈ K := by simpa using hTK
        have hkmin : T.1.IsMinCorner k := (Finset.mem_filter.1 hk).2
        have hk_le : k ≤ 2 * n := by
          have : k < 2 * T.1.numNodes := hkmin.1
          rw [T.2] at this
          omega
        have hmemJ : code n (IncrementTreeWithEdges.shift^[k] T) ∈ J := by
          refine ⟨(cornerTime n k hn1 hk_le, code n T), ?_, ?_⟩
          · exact ⟨Set.mem_univ _, hTKmem⟩
          · exact h.reroot_code n T k (cornerTime n k hn1 hk_le) hk_le
              (cornerTime_mul n k hn1 hk_le)
        simp only [Set.mem_compl_iff, not_not]
        exact hmemJ
      calc (((uniformLaw (PositiveTreeWithEdges n)).map
              (fun T => code n T.1) : ProbabilityMeasure E) : Measure E) J'ᶜ
          ≤ (((uniformLaw (PositiveTreeWithEdges n)).map
              (fun T => code n T.1) : ProbabilityMeasure E) : Measure E) Jᶜ :=
              measure_mono hsub
        _ ≤ 17 * (rerootedLaw code n : Measure E) Jᶜ ^ (1 / 2 : ℝ) := hQJ
        _ ≤ 17 * (ε' : ℝ≥0∞) ^ (1 / 2 : ℝ) := by
              gcongr
              exact hRJ.trans (hPK n)
        _ = ε := h17

/-- **Uniform positive trees against uniform trees rerooted at the least label, in the limit.**
Let `μ` and `ν` be the limits, along the same sizes, of the laws of the codes of uniform trees and
of uniform positive trees. Suppose that the least label is attained at a single time, almost surely
for `μ`. The law of the code rerooted at this time, under `μ`, is at most `12 ν`, and the mean of a
function for `ν` is at most `17` times the square root of the mean of its square for this law. -/
theorem exists_compare (h : IsRerootCode code z Ψ) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {μ ν : ProbabilityMeasure E}
    (hμ : Tendsto (fun k => (uniformLaw (IncrementTreeWithEdges (φ k))).map (code (φ k)))
      atTop (𝓝 μ))
    (hν : Tendsto (fun k => (uniformLaw (PositiveTreeWithEdges (φ k))).map
      fun T => code (φ k) T.1) atTop (𝓝 ν))
    (hz : ∀ᵐ p ∂(μ : Measure E), ∃! u, ∀ s, z p u ≤ z p s) :
    ∃ ψ : E → E, Measurable ψ ∧
      (∀ᵐ p ∂(μ : Measure E), ∀ u, (∀ s, z p u ≤ z p s) → ψ p = Ψ (u, p)) ∧
      (∀ f : E → ℝ≥0∞, Measurable f →
        ∫⁻ p, f (ψ p) ∂(μ : Measure E) ≤ 12 * ∫⁻ p, f p ∂(ν : Measure E)) ∧
      ∀ f : E → ℝ≥0∞, Measurable f →
        ∫⁻ p, f p ∂(ν : Measure E) ≤
          17 * (∫⁻ p, f (ψ p) ^ 2 ∂(μ : Measure E)) ^ (1 / 2 : ℝ) := by
  classical
  have hm : IsClosed (argminSet z) := isClosed_argminSet h.continuous_label
  have hz' : ∀ᵐ p ∂(μ : Measure E), ∃! u : I, (u, p) ∈ argminSet z := by
    filter_upwards [hz] with p hp
    simpa [argminSet] using hp
  have hR : ∀ᶠ k in atTop, ∀ A : Set E, IsClosed A →
      (rerootedLaw code (φ k) : Measure E) A ≤
        (((uniformLaw (IncrementTreeWithEdges (φ k))).map (code (φ k)) :
          ProbabilityMeasure E) : Measure E)
          {p | ∃ u : I, (u, p) ∈ argminSet z ∧ Ψ (u, p) ∈ A} := by
    filter_upwards [hφ.eventually (eventually_ge_atTop 1)] with k hk A hA
    rw [rerootedLaw_coe_of_ge (code := code) hk]
    exact rerootedMeasure_apply_le_argmin h hk hA
  obtain ⟨ψ, hψmeas, hψval, htendR⟩ := exists_tendsto_map_of_ae_existsUnique
    (K := I) hm h.continuous_reroot hμ hR hz'
  have hψval' : ∀ᵐ p ∂(μ : Measure E), ∀ u : I, (∀ s, z p u ≤ z p s) → ψ p = Ψ (u, p) := by
    filter_upwards [hψval] with p hp u hu
    exact hp u (by simpa [argminSet] using hu)
  have h12 : ∀ f : E → ℝ≥0∞, Measurable f →
      ∫⁻ p, f (ψ p) ∂(μ : Measure E) ≤ 12 * ∫⁻ p, f p ∂(ν : Measure E) := by
    intro f hf
    have hlim := lintegral_le_mul_of_tendsto
      (Q := fun k => ((uniformLaw (PositiveTreeWithEdges (φ k))).map
        (fun T => code (φ k) T.1) : ProbabilityMeasure E))
      (R := fun k => rerootedLaw code (φ k)) (ν := ν) (ρ := μ.map ψ)
      hν htendR (show (12 : ℝ≥0∞) ≠ ∞ from ENNReal.ofNat_ne_top) ?_ f
    · rw [ProbabilityMeasure.toMeasure_map] at hlim
      rw [lintegral_map hf hψmeas] at hlim
      exact hlim
    · filter_upwards [hφ.eventually (eventually_ge_atTop 1)] with k hk f hf
      exact rerootedLaw_le_mul_positiveLaw (code := code) hk f hf
  have h17 : ∀ f : E → ℝ≥0∞, Measurable f →
      ∫⁻ p, f p ∂(ν : Measure E) ≤
        17 * (∫⁻ p, f (ψ p) ^ 2 ∂(μ : Measure E)) ^ (1 / 2 : ℝ) := by
    intro f hf
    have hlim := lintegral_le_mul_sqrt_of_tendsto
      (Q := fun k => ((uniformLaw (PositiveTreeWithEdges (φ k))).map
        (fun T => code (φ k) T.1) : ProbabilityMeasure E))
      (R := fun k => rerootedLaw code (φ k)) (ν := ν) (ρ := μ.map ψ)
      hν htendR (show (17 : ℝ≥0∞) ≠ ∞ from ENNReal.ofNat_ne_top) ?_ hf
    · rw [ProbabilityMeasure.toMeasure_map] at hlim
      rw [lintegral_map (hf.pow_const 2) hψmeas] at hlim
      exact hlim
    · filter_upwards [hφ.eventually (eventually_ge_atTop 1)] with k hk f hf
      exact positiveLaw_le_sqrt_rerootedLaw (code := code) hk f hf
  exact ⟨ψ, hψmeas, hψval', h12, h17⟩

/-- **Transfer of almost sure properties**, measurable or not: a property that holds almost surely,
under the limit for uniform trees, for the code rerooted at the time of its least label holds
almost surely under the limit for uniform positive trees. -/
theorem ae_of_ae_reroot [SecondCountableTopology E] [CompleteSpace E]
    (h : IsRerootCode code z Ψ) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {μ ν : ProbabilityMeasure E}
    (hμ : Tendsto (fun k => (uniformLaw (IncrementTreeWithEdges (φ k))).map (code (φ k)))
      atTop (𝓝 μ))
    (hν : Tendsto (fun k => (uniformLaw (PositiveTreeWithEdges (φ k))).map
      fun T => code (φ k) T.1) atTop (𝓝 ν))
    (hz : ∀ᵐ p ∂(μ : Measure E), ∃! u, ∀ s, z p u ≤ z p s)
    {P : E → Prop}
    (hP : ∀ᵐ p ∂(μ : Measure E), ∀ u, (∀ s, z p u ≤ z p s) → P (Ψ (u, p))) :
    ∀ᵐ p ∂(ν : Measure E), P p := by
  classical
  have hm : IsClosed (argminSet z) := isClosed_argminSet h.continuous_label
  obtain ⟨ψ, hψmeas, hψval, h12, h17⟩ := exists_compare h hφ hμ hν hz
  have hz' : ∀ᵐ p ∂(μ : Measure E), ∃! u : I, (u, p) ∈ argminSet z := by
    filter_upwards [hz] with p hp
    simpa [argminSet] using hp
  have hν_ac : (ν : Measure E) ≪ ((μ.map ψ : ProbabilityMeasure E) : Measure E) := by
    refine Measure.AbsolutelyContinuous.mk fun A hA hmapA0 => ?_
    let f : E → ℝ≥0∞ := A.indicator 1
    have hf : Measurable f := measurable_const.indicator hA
    have h := h17 f hf
    rw [lintegral_indicator_one hA] at h
    have hsq : ∫⁻ p, f (ψ p) ^ 2 ∂(μ : Measure E) =
        ∫⁻ p, f (ψ p) ∂(μ : Measure E) := by
      exact lintegral_congr fun p => by
        by_cases hp : ψ p ∈ A <;> simp [f, hp]
    rw [hsq] at h
    have hmap_int : ∫⁻ p, f (ψ p) ∂(μ : Measure E) = 0 := by
      rw [← lintegral_map hf hψmeas]
      have hprod : ∫⁻ x, f x ∂Measure.map ψ (μ : Measure E) =
          ((μ.map ψ : ProbabilityMeasure E) : Measure E) A := by
        rw [ProbabilityMeasure.toMeasure_map, lintegral_indicator_one hA]
      rw [hprod]
      exact hmapA0
    rw [hmap_int] at h
    have hzero : (0 : ℝ≥0∞) ^ (1 / 2 : ℝ) = 0 := ENNReal.zero_rpow_of_pos (by norm_num)
    rw [hzero, mul_zero] at h
    exact le_antisymm h zero_le
  have hψm : ∀ᵐ p ∂(μ : Measure E), ∃ u : I, (u, p) ∈ argminSet z ∧ ψ p = Ψ (u, p) := by
    filter_upwards [hz', hψval] with p hp hval
    obtain ⟨u, hu, _⟩ := hp
    exact ⟨u, hu, hval u (by simpa [argminSet] using hu)⟩
  have hP' : ∀ᵐ p ∂(μ : Measure E), ∀ u : I, (u, p) ∈ argminSet z → P (Ψ (u, p)) := by
    filter_upwards [hP] with p hp u hu
    exact hp u (by simpa [argminSet] using hu)
  exact ae_of_absolutelyContinuous_map (K := I) (E := E) (F := E)
    hm h.continuous_reroot hψmeas hψm hν_ac hP'

end IsRerootCode

end BrownianMap

/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Geodesics.LowBlock
public import BrownianMap.Limits.TripleLaw
public import BrownianMap.Quadrangulations.ContourBlock
public import BrownianMap.Quadrangulations.CutGraphDistance
public import BrownianMap.Quadrangulations.TreeContour

/-!
# Limits of low segments and of gaps between their boundaries

The first theorem extracts a subsequence along which the boundaries, minimum corners and least
labels of low segments converge to those of a low block of the limit. The second theorem transfers
the failure of the gap condition for the boundaries of low segments to a low block of the limit.
-/

@[expose] public section

open Filter Topology Set
open scoped unitInterval

namespace BrownianMap

private noncomputable def segGridPoint (N i : ℕ) (hi : i ≤ N) : I :=
  ⟨(i : ℝ) / (N : ℝ), by
    constructor
    · positivity
    · rcases eq_or_ne N 0 with hN | hN
      · subst hN
        simp
      · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN))]
        exact_mod_cast hi⟩

private lemma segGridPoint_coe (N i : ℕ) (hi : i ≤ N) :
    (segGridPoint N i hi : ℝ) = (i : ℝ) / (N : ℝ) := rfl

private lemma mul_segGridPoint (N i : ℕ) (hi : i ≤ N) :
    (N : ℝ) * (segGridPoint N i hi : ℝ) = i := by
  rcases eq_or_ne N 0 with rfl | hN
  · have hi0 : i = 0 := Nat.le_zero.mp hi
    subst hi0
    simp [segGridPoint]
  · rw [segGridPoint_coe]
    exact mul_div_cancel₀ (i : ℝ) (Nat.cast_ne_zero.mpr hN)

private lemma segGridPoint_mono {N i j : ℕ} (hij : i ≤ j) (hi : i ≤ N) (hj : j ≤ N) :
    segGridPoint N i hi ≤ segGridPoint N j hj := by
  show (segGridPoint N i hi : ℝ) ≤ (segGridPoint N j hj : ℝ)
  rw [segGridPoint_coe, segGridPoint_coe]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hij) (Nat.cast_nonneg N)

private lemma segGridPoint_eq_of_mul_eq {N : ℕ} (hN : 0 < N) {i : ℕ} (hi : i ≤ N) {a : I}
    (ha : (N : ℝ) * (a : ℝ) = i) : segGridPoint N i hi = a := by
  apply Subtype.ext
  rw [segGridPoint_coe, div_eq_iff (Nat.cast_ne_zero.mpr hN.ne')]
  rw [mul_comm, ha]

private noncomputable def segGridFloor (N : ℕ) (s : I) : ℕ := ⌊(N : ℝ) * (s : ℝ)⌋₊

private lemma segGridFloor_le (N : ℕ) (s : I) : segGridFloor N s ≤ N := by
  have h1 : (segGridFloor N s : ℝ) ≤ (N : ℝ) * (s : ℝ) :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) s.property.1)
  have h2 : (N : ℝ) * (s : ℝ) ≤ (N : ℝ) := by
    have hs : (s : ℝ) ≤ 1 := s.property.2
    nlinarith [show (0 : ℝ) ≤ (N : ℝ) from Nat.cast_nonneg N]
  have h3 : (segGridFloor N s : ℝ) ≤ (N : ℝ) := h1.trans h2
  exact_mod_cast h3

private lemma segGridFloor_approx (N : ℕ) (s : I) :
    |(segGridFloor N s : ℝ) - (N : ℝ) * (s : ℝ)| ≤ 1 := by
  have h1 : (segGridFloor N s : ℝ) ≤ (N : ℝ) * (s : ℝ) :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) s.property.1)
  have h2 : (N : ℝ) * (s : ℝ) < (segGridFloor N s : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [abs_le]
  constructor <;> linarith

private lemma tendsto_segGridFloor {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) (s : I) :
    Tendsto (fun k => segGridPoint (N k) (segGridFloor (N k) s) (segGridFloor_le _ _))
      atTop (𝓝 s) := by
  rw [tendsto_subtype_rng]
  have hNreal : Tendsto (fun k => (N k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hN
  have hNpos : ∀ᶠ k in atTop, (0 : ℝ) < (N k : ℝ) :=
    hNreal.eventually (eventually_gt_atTop (0 : ℝ))
  have hinv : Tendsto (fun k => ((N k : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hNreal
  have hsub : Tendsto (fun k => (segGridFloor (N k) s : ℝ) / (N k : ℝ) - (s : ℝ))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun k => norm_nonneg _) ?_ hinv
    filter_upwards [hNpos] with k hk
    rw [Real.norm_eq_abs]
    have heq : (segGridFloor (N k) s : ℝ) / (N k : ℝ) - (s : ℝ) =
        ((segGridFloor (N k) s : ℝ) - (N k : ℝ) * (s : ℝ)) / (N k : ℝ) := by
      field_simp [hk.ne']
    rw [heq, abs_div, abs_of_pos hk]
    simpa [one_div] using div_le_div_of_nonneg_right (segGridFloor_approx (N k) s) hk.le
  have h := hsub.add_const (s : ℝ)
  simpa [segGridPoint_coe] using h

private lemma tent_nonneg' (x : ℝ) : 0 ≤ tent x := le_max_left _ _

private lemma tent_eq_zero_of_one_le_abs' {x : ℝ} (hx : 1 ≤ |x|) : tent x = 0 := by
  unfold tent
  exact max_eq_left (by linarith)

private lemma tent_eq_one_sub_of_mem' {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    tent x = 1 - x := by
  unfold tent
  rw [abs_of_nonneg hx0]
  exact max_eq_right (by linarith)

private lemma tent_eq_one_add_of_mem' {x : ℝ} (hx0 : -1 ≤ x) (hx1 : x ≤ 0) :
    tent x = 1 + x := by
  unfold tent
  rw [abs_of_nonpos hx1]
  have hx : 0 ≤ 1 + x := by linarith
  simpa [sub_neg_eq_add] using max_eq_right hx

private lemma sum_tent_range' (N : ℕ) (s : I) :
    ∑ i ∈ Finset.range (N + 1), tent ((N : ℝ) * (s : ℝ) - i) = 1 := by
  let x : ℝ := (N : ℝ) * (s : ℝ)
  have hx0 : 0 ≤ x := mul_nonneg (Nat.cast_nonneg N) (unitInterval.nonneg s)
  have hxN : x ≤ (N : ℝ) := by
    calc x ≤ (N : ℝ) * 1 := mul_le_mul_of_nonneg_left (unitInterval.le_one s)
          (Nat.cast_nonneg N)
      _ = N := mul_one _
  let i : ℕ := ⌊x⌋₊
  have hfl_le : (i : ℝ) ≤ x := Nat.floor_le hx0
  have hfl_lt : x < (i : ℝ) + 1 := Nat.lt_floor_add_one x
  have hiN : i ≤ N := by
    have : (i : ℝ) ≤ (N : ℝ) := hfl_le.trans hxN
    exact_mod_cast this
  change ∑ k ∈ Finset.range (N + 1), tent (x - k) = 1
  by_cases hi_eq : i = N
  · have hx_eq : x = (N : ℝ) :=
      le_antisymm hxN (by simpa [hi_eq] using hfl_le)
    rw [Finset.sum_eq_single N]
    · rw [hx_eq]
      unfold tent
      norm_num
    · intro k hk hkN
      have hk_le : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hk_lt : k < N := lt_of_le_of_ne hk_le hkN
      have hkNr : (k : ℝ) + 1 ≤ (N : ℝ) := by
        exact_mod_cast (Nat.succ_le_of_lt hk_lt)
      have hge : (1 : ℝ) ≤ (N : ℝ) - (k : ℝ) := by linarith
      rw [hx_eq]
      exact tent_eq_zero_of_one_le_abs' (by rwa [abs_of_nonneg (by linarith)])
    · intro hnot
      exfalso
      exact hnot (Finset.mem_range.mpr (Nat.lt_succ_self N))
  · have hi_lt_N : i < N := lt_of_le_of_ne hiN hi_eq
    have hterm : ∀ k ∈ Finset.range (N + 1),
        tent (x - k) = if k = i then 1 - (x - (i : ℝ)) else
          if k = i + 1 then x - (i : ℝ) else 0 := by
      intro k hk
      by_cases hki : k = i
      · subst hki
        simp only [↓reduceIte]
        exact tent_eq_one_sub_of_mem' (by linarith) (by linarith)
      · simp only [hki, ↓reduceIte]
        by_cases hki1 : k = i + 1
        · subst hki1
          simp only [↓reduceIte]
          have h' : x - ((i + 1 : ℕ) : ℝ) = (x - (i : ℝ)) - 1 := by push_cast; ring
          rw [h']
          have := tent_eq_one_add_of_mem' (x := (x - (i : ℝ)) - 1)
            (by linarith) (by linarith)
          linarith
        · simp only [hki1, ↓reduceIte]
          by_cases hlt : k < i
          · have hki_ge : (k : ℝ) + 1 ≤ i := by
              exact_mod_cast (Nat.succ_le_of_lt hlt)
            exact tent_eq_zero_of_one_le_abs' (by
              rw [show x - k = x - (i : ℝ) + ((i : ℝ) - (k : ℝ)) by ring,
                abs_of_nonneg (by linarith)]
              linarith)
          · have hgt : i + 1 < k := by
              have : i ≤ k := le_of_not_gt hlt
              omega
            have hik : (i : ℝ) + 2 ≤ k := by
              exact_mod_cast (Nat.succ_le_of_lt hgt)
            exact tent_eq_zero_of_one_le_abs' (by
              rw [show x - k = (x - (i : ℝ)) - ((k : ℝ) - (i : ℝ)) by ring]
              have hle : x - (i : ℝ) - ((k : ℝ) - (i : ℝ)) ≤ -1 := by linarith
              rw [abs_of_nonpos (by linarith)]
              linarith)
    calc
      ∑ k ∈ Finset.range (N + 1), tent (x - k)
          = ∑ k ∈ ({i, i + 1} : Finset ℕ), tent (x - k) := by
            symm
            refine Finset.sum_subset ?_ ?_
            · intro k hk
              simp only [Finset.mem_insert, Finset.mem_singleton] at hk ⊢
              rcases hk with rfl | rfl
              · exact Finset.mem_range.mpr (by omega)
              · exact Finset.mem_range.mpr (by omega)
            · intro k hk hknot
              simp only [Finset.mem_insert, Finset.mem_singleton] at hknot
              have h1 : k ≠ i := by intro h; exact hknot (by simp [h])
              have h2 : k ≠ i + 1 := by intro h; exact hknot (by simp [h])
              rw [hterm k hk]
              simp [h1, h2]
      _ = 1 := by
            rw [Finset.sum_pair (by omega)]
            rw [hterm i (Finset.mem_range.mpr (by omega)),
              hterm (i + 1) (Finset.mem_range.mpr (by omega))]
            simp

private lemma interpolate_ge_of_interval {N : ℕ} {i₀ i₁ : ℕ}
    {a : ℕ → ℝ} {m : ℝ} (hm : ∀ i, i₀ ≤ i → i ≤ i₁ → m ≤ a i) {s : I}
    (hs₀ : (i₀ : ℝ) ≤ (N : ℝ) * (s : ℝ)) (hs₁ : (N : ℝ) * (s : ℝ) ≤ (i₁ : ℝ)) :
    m ≤ interpolate N a s := by
  change m ≤ ∑ i ∈ Finset.range (N + 1), a i * tent ((N : ℝ) * (s : ℝ) - i)
  have hsum : ∑ i ∈ Finset.range (N + 1), tent ((N : ℝ) * (s : ℝ) - i) = 1 :=
    sum_tent_range' N s
  calc m = m * ∑ i ∈ Finset.range (N + 1), tent ((N : ℝ) * (s : ℝ) - i) := by
        rw [hsum, mul_one]
    _ = ∑ i ∈ Finset.range (N + 1), m * tent ((N : ℝ) * (s : ℝ) - i) := by
        rw [Finset.mul_sum]
    _ ≤ ∑ i ∈ Finset.range (N + 1), a i * tent ((N : ℝ) * (s : ℝ) - i) := by
        refine Finset.sum_le_sum fun i hi => ?_
        by_cases hmem : i₀ ≤ i ∧ i ≤ i₁
        · exact mul_le_mul_of_nonneg_right (hm i hmem.1 hmem.2) (tent_nonneg' _)
        · have hz : tent ((N : ℝ) * (s : ℝ) - i) = 0 := by
            rw [tent_eq_zero_of_one_le_abs']
            by_cases hlt : i < i₀
            · have hge : (i : ℝ) + 1 ≤ (i₀ : ℝ) := by
                exact_mod_cast (Nat.succ_le_of_lt hlt)
              have hnonneg : 0 ≤ (N : ℝ) * (s : ℝ) - i := by linarith
              rw [abs_of_nonneg hnonneg]
              linarith
            · have hgt : i₁ < i := by omega
              have hge : (i₁ : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hgt
              have hnonpos : (N : ℝ) * (s : ℝ) - i ≤ 0 := by linarith
              rw [abs_of_nonpos hnonpos]
              linarith
          rw [hz, mul_zero, mul_zero]

private lemma distanceScale_pos' {n : ℕ} (hn : 0 < n) : 0 < distanceScale n := by
  unfold distanceScale
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  apply Real.rpow_pos_of_pos
  apply div_pos (by norm_num)
  nlinarith

private lemma IncrementTreeWithEdges.IsLowSegment.numNodes_pos {n : ℕ}
    {T : IncrementTreeWithEdges n} {τ : I} {lam : ℝ} {α β μ : ℕ} (hlam : 0 < lam)
    (hseg : T.IsLowSegment τ lam α β μ) : 0 < n := by
  by_contra hn
  have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
  obtain ⟨a, b, o, m, _, _, hblock⟩ := hseg.exists_isLowBlock
  have hz : T.scaledLabels = 0 := by
    ext s
    simp [IncrementTreeWithEdges.scaledLabels, hn0, Real.zero_rpow]
  have h := hblock.min_add_le
  rw [hz] at h
  simp at h
  linarith

private lemma IncrementTreeWithEdges.IsLowSegment.label_right_eq {n : ℕ}
    {T : IncrementTreeWithEdges n} {τ : I} {lam : ℝ} {α β μ : ℕ}
    (hseg : T.IsLowSegment τ lam α β μ) :
    (T.1.contourLabels 0).getD β 0 = (T.1.contourLabels 0).getD α 0 := by
  have hβN : β ≤ 2 * T.1.numNodes := by rw [T.2]; exact hseg.right_le
  have hc := (IncrementTree.cornerVertex_eq_iff (T := T.1) hseg.left_le_right hβN).mpr
    ⟨hseg.height_eq, hseg.height_le⟩
  rw [← IncrementTree.vertexLabel_cornerVertex T.1 α,
    ← IncrementTree.vertexLabel_cornerVertex T.1 β, hc]

private lemma IncrementTreeWithEdges.IsLowSegment.label_min_le {n : ℕ}
    {T : IncrementTreeWithEdges n} {τ : I} {lam : ℝ} {α β μ : ℕ}
    (hseg : T.IsLowSegment τ lam α β μ) {p : ℕ} (hp : p ≤ β - α) :
    (T.1.contourLabels 0).getD α 0 - (μ : ℤ) ≤
      (T.1.contourLabels 0).getD (α + p) 0 := by
  let c := cornerVertex T.1.plane
  let c' := contourSegment c α (β - α)
  have h := hseg.isDepth.2 ⟨c' p, rfl⟩
  have h0 : (T.1.vertexLabel ∘ Subtype.val) (c' 0) =
      (T.1.contourLabels 0).getD α 0 := by
    change T.1.vertexLabel (c' 0).val = _
    have : (c' 0).val = c α := by
      dsimp [c', contourSegment, c]
      have hmin : min 0 (β - α) = 0 := by omega
      rw [hmin, add_zero]
    rw [this]
    exact IncrementTree.vertexLabel_cornerVertex T.1 α
  have hp' : (T.1.vertexLabel ∘ Subtype.val) (c' p) =
      (T.1.contourLabels 0).getD (α + p) 0 := by
    change T.1.vertexLabel (c' p).val = _
    have : (c' p).val = c (α + p) := by
      dsimp [c', contourSegment, c]
      rw [Nat.min_eq_left hp]
    rw [this]
    exact IncrementTree.vertexLabel_cornerVertex T.1 (α + p)
  rw [h0, hp'] at h
  exact h

private lemma IncrementTreeWithEdges.IsLowSegment.exists_label_eq_min {n : ℕ}
    {T : IncrementTreeWithEdges n} {τ : I} {lam : ℝ} {α β μ : ℕ}
    (hseg : T.IsLowSegment τ lam α β μ) :
    ∃ p, p ≤ β - α ∧ (T.1.contourLabels 0).getD (α + p) 0 =
      (T.1.contourLabels 0).getD α 0 - (μ : ℤ) := by
  let c := cornerVertex T.1.plane
  let c' := contourSegment c α (β - α)
  obtain ⟨w, hw⟩ := hseg.isDepth.1
  obtain ⟨q, hq, hcq⟩ := w.2
  refine ⟨q, hq, ?_⟩
  have h0 : (T.1.vertexLabel ∘ Subtype.val) (c' 0) =
      (T.1.contourLabels 0).getD α 0 := by
    change T.1.vertexLabel (c' 0).val = _
    have : (c' 0).val = c α := by
      dsimp [c', contourSegment, c]
      have hmin : min 0 (β - α) = 0 := by omega
      rw [hmin, add_zero]
    rw [this]
    exact IncrementTree.vertexLabel_cornerVertex T.1 α
  have hq' : (T.1.vertexLabel ∘ Subtype.val) w =
      (T.1.contourLabels 0).getD (α + q) 0 := by
    have hwval : w.val = c (α + q) := hcq.symm
    simp only [Function.comp_apply, hwval]
    exact IncrementTree.vertexLabel_cornerVertex T.1 (α + q)
  rw [hq', h0] at hw
  exact hw

private lemma scaledLabels_eq_smul_interpolate {n : ℕ} (T : IncrementTreeWithEdges n) (s : I) :
    T.scaledLabels s = distanceScale n *
      interpolate (2 * n) (fun i => ((T.1.contourLabels 0).getD i 0 : ℝ)) s := by
  simp [IncrementTreeWithEdges.scaledLabels, distanceScale, ContinuousMap.smul_apply,
    smul_eq_mul]

private lemma scaledContour_apply_grid {n : ℕ} (T : IncrementTreeWithEdges n) {i : ℕ}
    (hi : i ≤ 2 * n) :
    T.scaledContour (segGridPoint (2 * n) i hi) =
      (√(2 * n))⁻¹ * ((T.1.contourHeights 0).getD i 0 : ℝ) := by
  rw [IncrementTreeWithEdges.scaledContour_apply_of_eq T hi (mul_segGridPoint _ _ _)]

private lemma scaledLabels_apply_grid {n : ℕ} (T : IncrementTreeWithEdges n) {i : ℕ}
    (hi : i ≤ 2 * n) :
    T.scaledLabels (segGridPoint (2 * n) i hi) =
      distanceScale n * ((T.1.contourLabels 0).getD i 0 : ℝ) := by
  rw [IncrementTreeWithEdges.scaledLabels_apply_of_eq T hi (mul_segGridPoint _ _ _)]
  rfl

private lemma scaledDist_apply_grid {n : ℕ} (T : IncrementTreeWithEdges n) {i j : ℕ}
    (hi : i ≤ 2 * n) (hj : j ≤ 2 * n) :
    T.scaledDist (segGridPoint (2 * n) i hi, segGridPoint (2 * n) j hj) =
      distanceScale n * (T.1.mapDist i j : ℝ) := by
  simp [IncrementTreeWithEdges.scaledDist, ContinuousMap.smul_apply, smul_eq_mul,
    interpolate₂_apply_of_eq _ hi hj (mul_segGridPoint _ _ _) (mul_segGridPoint _ _ _)]

private lemma IncrementTreeWithEdges.IsLowSegment.scaledLabels_ge_min {n : ℕ}
    {T : IncrementTreeWithEdges n} {τ : I} {lam : ℝ} {α β μ : ℕ}
    (hseg : T.IsLowSegment τ lam α β μ) (hn : 0 < n) {a b : I}
    (ha : ((2 * n : ℕ) : ℝ) * (a : ℝ) = (α : ℝ))
    (hb : ((2 * n : ℕ) : ℝ) * (b : ℝ) = (β : ℝ))
    {r : I} (hr : r ∈ Icc a b) :
    distanceScale n * (((T.1.contourLabels 0).getD α 0 - (μ : ℤ) : ℤ) : ℝ) ≤
      T.scaledLabels r := by
  have hNpos : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < 2 * n by omega)
  have hm : ∀ i, α ≤ i → i ≤ β →
      (((T.1.contourLabels 0).getD α 0 - (μ : ℤ) : ℤ) : ℝ) ≤
        ((T.1.contourLabels 0).getD i 0 : ℝ) := by
    intro i hαi hiβ
    have hp : i - α ≤ β - α := by omega
    have h := hseg.label_min_le hp
    have heq : α + (i - α) = i := by omega
    rw [heq] at h
    exact_mod_cast h
  have hs₀ : (α : ℝ) ≤ ((2 * n : ℕ) : ℝ) * (r : ℝ) := by
    have h' : (a : ℝ) ≤ (r : ℝ) := hr.1
    calc (α : ℝ) = ((2 * n : ℕ) : ℝ) * (a : ℝ) := ha.symm
      _ ≤ ((2 * n : ℕ) : ℝ) * (r : ℝ) := mul_le_mul_of_nonneg_left h' hNpos.le
  have hs₁ : ((2 * n : ℕ) : ℝ) * (r : ℝ) ≤ (β : ℝ) := by
    have h' : (r : ℝ) ≤ (b : ℝ) := hr.2
    calc ((2 * n : ℕ) : ℝ) * (r : ℝ) ≤ ((2 * n : ℕ) : ℝ) * (b : ℝ) :=
          mul_le_mul_of_nonneg_left h' hNpos.le
      _ = (β : ℝ) := hb
  have hinterp := interpolate_ge_of_interval hm hs₀ hs₁
  rw [scaledLabels_eq_smul_interpolate]
  exact mul_le_mul_of_nonneg_left hinterp (distanceScale_pos' hn).le

private lemma IncrementTreeWithEdges.IsLowSegment.scaledLabels_eq_min {n : ℕ}
    {T : IncrementTreeWithEdges n} {τ : I} {lam : ℝ} {α β μ : ℕ}
    (hseg : T.IsLowSegment τ lam α β μ) (hn : 0 < n) {a b o m : I}
    (ha : ((2 * n : ℕ) : ℝ) * (a : ℝ) = (α : ℝ))
    (hb : ((2 * n : ℕ) : ℝ) * (b : ℝ) = (β : ℝ))
    (hblock : IsLowBlock τ lam T.scaledContour T.scaledLabels a b o m) :
    T.scaledLabels o = distanceScale n * (((T.1.contourLabels 0).getD α 0 - (μ : ℤ) : ℤ) : ℝ) := by
  have hNpos : 0 < 2 * n := by omega
  have hαβ : α ≤ β := hseg.left_le_right
  have hβN : β ≤ 2 * n := hseg.right_le
  have hge := hseg.scaledLabels_ge_min hn ha hb hblock.mem
  have hle : T.scaledLabels o ≤
      distanceScale n * (((T.1.contourLabels 0).getD α 0 - (μ : ℤ) : ℤ) : ℝ) := by
    obtain ⟨p, hp, hLp⟩ := hseg.exists_label_eq_min
    have hpN : α + p ≤ 2 * n := by omega
    let r : I := segGridPoint (2 * n) (α + p) hpN
    have hr_mem : r ∈ Icc a b := by
      constructor
      · have hαp : α ≤ α + p := Nat.le_add_right α p
        have h1 : segGridPoint (2 * n) α (by omega) ≤ r :=
          segGridPoint_mono hαp (by omega) hpN
        have h2 : segGridPoint (2 * n) α (by omega) = a :=
          segGridPoint_eq_of_mul_eq hNpos (by omega) ha
        rw [h2] at h1
        exact h1
      · have h1 : r ≤ segGridPoint (2 * n) β hβN :=
          segGridPoint_mono (by omega : α + p ≤ β) hpN hβN
        have h2 : segGridPoint (2 * n) β hβN = b :=
          segGridPoint_eq_of_mul_eq hNpos hβN hb
        rw [h2] at h1
        exact h1
    have hle' := hblock.label_le r hr_mem
    have hrval : T.scaledLabels r = distanceScale n *
        ((T.1.contourLabels 0).getD (α + p) 0 : ℝ) := by
      rw [scaledLabels_eq_smul_interpolate]
      have hmul : ((2 * n : ℕ) : ℝ) * (r : ℝ) = (α + p : ℕ) := by
        exact mul_segGridPoint (2 * n) (α + p) hpN
      rw [interpolate_apply_of_eq _ hpN hmul]
    rw [hrval, hLp] at hle'
    exact hle'
  exact le_antisymm hle hge

private lemma tendsto_eval_of_tendsto {z : ℕ → C(I, ℝ)} {z₀ : C(I, ℝ)}
    {u : ℕ → I} {u₀ : I}
    (hz : Tendsto z atTop (𝓝 z₀)) (hu : Tendsto u atTop (𝓝 u₀)) :
    Tendsto (fun k => z k (u k)) atTop (𝓝 (z₀ u₀)) := by
  rw [tendsto_iff_dist_tendsto_zero] at hz ⊢
  have h2 : Tendsto (fun k => z₀ (u k)) atTop (𝓝 (z₀ u₀)) :=
    (z₀.continuous.tendsto u₀).comp hu
  have hdist2 : Tendsto (fun k => dist (z₀ (u k)) (z₀ u₀)) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp h2
  have hsum : Tendsto (fun k => dist (z k) z₀ + dist (z₀ (u k)) (z₀ u₀)) atTop (𝓝 0) := by
    simpa using hz.add hdist2
  refine squeeze_zero (fun k => dist_nonneg) (fun k => ?_) hsum
  calc dist (z k (u k)) (z₀ u₀)
      ≤ dist (z k (u k)) (z₀ (u k)) + dist (z₀ (u k)) (z₀ u₀) := dist_triangle _ _ _
    _ ≤ dist (z k) z₀ + dist (z₀ (u k)) (z₀ u₀) := by
        gcongr
        exact ContinuousMap.dist_apply_le_dist (u k)

private lemma tendsto_eval₂_of_tendsto {D : ℕ → C(I × I, ℝ)} {D₀ : C(I × I, ℝ)}
    {p : ℕ → I × I} {p₀ : I × I}
    (hD : Tendsto D atTop (𝓝 D₀)) (hp : Tendsto p atTop (𝓝 p₀)) :
    Tendsto (fun k => D k (p k)) atTop (𝓝 (D₀ p₀)) := by
  rw [tendsto_iff_dist_tendsto_zero] at hD ⊢
  have h2 : Tendsto (fun k => D₀ (p k)) atTop (𝓝 (D₀ p₀)) :=
    (D₀.continuous.tendsto p₀).comp hp
  have hdist2 : Tendsto (fun k => dist (D₀ (p k)) (D₀ p₀)) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp h2
  have hsum : Tendsto (fun k => dist (D k) D₀ + dist (D₀ (p k)) (D₀ p₀)) atTop (𝓝 0) := by
    simpa using hD.add hdist2
  refine squeeze_zero (fun k => dist_nonneg) (fun k => ?_) hsum
  calc dist (D k (p k)) (D₀ p₀)
      ≤ dist (D k (p k)) (D₀ (p k)) + dist (D₀ (p k)) (D₀ p₀) := dist_triangle _ _ _
    _ ≤ dist (D k) D₀ + dist (D₀ (p k)) (D₀ p₀) := by
        gcongr
        exact ContinuousMap.dist_apply_le_dist (p k)

private lemma isLowBlock_of_tendsto {τ : I} {lam : ℝ}
    {e z : ℕ → C(I, ℝ)} {e₀ z₀ : C(I, ℝ)}
    {a b o m : ℕ → I} {a₀ b₀ o₀ m₀ : I}
    (he : Tendsto e atTop (𝓝 e₀)) (hz : Tendsto z atTop (𝓝 z₀))
    (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀))
    (ho : Tendsto o atTop (𝓝 o₀)) (hm : Tendsto m atTop (𝓝 m₀))
    (hblock : ∀ k, IsLowBlock τ lam (e k) (z k) (a k) (b k) (o k) (m k)) :
    IsLowBlock τ lam e₀ z₀ a₀ b₀ o₀ m₀ := by
  have haR : Tendsto (fun k => (a k : ℝ)) atTop (𝓝 (a₀ : ℝ)) := tendsto_subtype_rng.mp ha
  have hbR : Tendsto (fun k => (b k : ℝ)) atTop (𝓝 (b₀ : ℝ)) := tendsto_subtype_rng.mp hb
  have hoR : Tendsto (fun k => (o k : ℝ)) atTop (𝓝 (o₀ : ℝ)) := tendsto_subtype_rng.mp ho
  have hmR : Tendsto (fun k => (m k : ℝ)) atTop (𝓝 (m₀ : ℝ)) := tendsto_subtype_rng.mp hm
  have hτR : Tendsto (fun _ : ℕ => (τ : ℝ)) atTop (𝓝 (τ : ℝ)) := tendsto_const_nhds
  refine
    { left_le_right := ?_
      right_le := ?_
      contour_eq := ?_
      contour_le := ?_
      mem := ?_
      label_le := ?_
      add_le_of_le := ?_
      add_le_of_mem := ?_
      min_le := ?_
      min_add_le := ?_ }
  · exact Subtype.coe_le_coe.mp (le_of_tendsto_of_tendsto haR hbR
      (Eventually.of_forall fun k => Subtype.coe_le_coe.mpr (hblock k).left_le_right))
  · exact Subtype.coe_le_coe.mp (le_of_tendsto_of_tendsto hbR hτR
      (Eventually.of_forall fun k => Subtype.coe_le_coe.mpr (hblock k).right_le))
  · have h1 := tendsto_eval_of_tendsto he ha
    have h2 := tendsto_eval_of_tendsto he hb
    exact tendsto_nhds_unique h1
      (h2.congr' (Eventually.of_forall fun k => ((hblock k).contour_eq).symm))
  · intro r hr
    let rk : ℕ → I := fun k => max (a k) (min r (b k))
    have hrk_mem : ∀ k, rk k ∈ Icc (a k) (b k) := by
      intro k
      exact ⟨le_max_left _ _, max_le (hblock k).left_le_right (min_le_right _ _)⟩
    have hrk_lim : Tendsto rk atTop (𝓝 r) := by
      have hmax : Tendsto rk atTop (𝓝 (max a₀ (min r b₀))) :=
        ha.max (tendsto_const_nhds.min hb)
      have heq : max a₀ (min r b₀) = r := by
        rw [min_eq_left hr.2, max_eq_right hr.1]
      rwa [heq] at hmax
    have h1 := tendsto_eval_of_tendsto he ha
    have h2 := tendsto_eval_of_tendsto he hrk_lim
    exact le_of_tendsto_of_tendsto h1 h2
      (Eventually.of_forall fun k => (hblock k).contour_le (rk k) (hrk_mem k))
  · exact ⟨Subtype.coe_le_coe.mp (le_of_tendsto_of_tendsto haR hoR
        (Eventually.of_forall fun k => Subtype.coe_le_coe.mpr (hblock k).mem.1)),
      Subtype.coe_le_coe.mp (le_of_tendsto_of_tendsto hoR hbR
        (Eventually.of_forall fun k => Subtype.coe_le_coe.mpr (hblock k).mem.2))⟩
  · intro r hr
    let rk : ℕ → I := fun k => max (a k) (min r (b k))
    have hrk_mem : ∀ k, rk k ∈ Icc (a k) (b k) := by
      intro k
      exact ⟨le_max_left _ _, max_le (hblock k).left_le_right (min_le_right _ _)⟩
    have hrk_lim : Tendsto rk atTop (𝓝 r) := by
      have hmax : Tendsto rk atTop (𝓝 (max a₀ (min r b₀))) :=
        ha.max (tendsto_const_nhds.min hb)
      have heq : max a₀ (min r b₀) = r := by
        rw [min_eq_left hr.2, max_eq_right hr.1]
      rwa [heq] at hmax
    have h1 := tendsto_eval_of_tendsto hz ho
    have h2 := tendsto_eval_of_tendsto hz hrk_lim
    exact le_of_tendsto_of_tendsto h1 h2
      (Eventually.of_forall fun k => (hblock k).label_le (rk k) (hrk_mem k))
  · intro r hr
    let rk : ℕ → I := fun k => min r (a k)
    have hrk_le : ∀ k, rk k ≤ a k := fun k => min_le_right _ _
    have hrk_lim : Tendsto rk atTop (𝓝 r) := by
      have hmin : Tendsto rk atTop (𝓝 (min r a₀)) := tendsto_const_nhds.min ha
      have heq : min r a₀ = r := min_eq_left hr
      rwa [heq] at hmin
    have h1 : Tendsto (fun k => z k (o k) + lam) atTop (𝓝 (z₀ o₀ + lam)) :=
      (tendsto_eval_of_tendsto hz ho).add tendsto_const_nhds
    have h2 := tendsto_eval_of_tendsto hz hrk_lim
    exact le_of_tendsto_of_tendsto h1 h2
      (Eventually.of_forall fun k => (hblock k).add_le_of_le (rk k) (hrk_le k))
  · intro r hr
    let rk : ℕ → I := fun k => max (b k) r
    have hrk_mem : ∀ k, rk k ∈ Icc (b k) τ := by
      intro k
      exact ⟨le_max_left _ _, max_le (hblock k).right_le hr.2⟩
    have hrk_lim : Tendsto rk atTop (𝓝 r) := by
      have hmax : Tendsto rk atTop (𝓝 (max b₀ r)) := hb.max tendsto_const_nhds
      have heq : max b₀ r = r := max_eq_right hr.1
      rwa [heq] at hmax
    have h1 : Tendsto (fun k => z k (o k) + lam) atTop (𝓝 (z₀ o₀ + lam)) :=
      (tendsto_eval_of_tendsto hz ho).add tendsto_const_nhds
    have h2 := tendsto_eval_of_tendsto hz hrk_lim
    exact le_of_tendsto_of_tendsto h1 h2
      (Eventually.of_forall fun k => (hblock k).add_le_of_mem (rk k) (hrk_mem k))
  · intro r
    have h1 := tendsto_eval_of_tendsto hz hm
    have h2 : Tendsto (fun k => z k r) atTop (𝓝 (z₀ r)) :=
      tendsto_eval_of_tendsto hz tendsto_const_nhds
    exact le_of_tendsto_of_tendsto h1 h2 (Eventually.of_forall fun k => (hblock k).min_le r)
  · have h1 : Tendsto (fun k => z k (m k) + lam) atTop (𝓝 (z₀ m₀ + lam)) :=
      (tendsto_eval_of_tendsto hz hm).add tendsto_const_nhds
    have h2 := tendsto_eval_of_tendsto hz ho
    exact le_of_tendsto_of_tendsto h1 h2 (Eventually.of_forall fun k => (hblock k).min_add_le)

private lemma contourLabels_zero' (T : IncrementTree) :
    (T.contourLabels 0).getD 0 0 = 0 := by
  cases T <;> simp [IncrementTree.contourLabels]

private lemma exists_min_corner' (L : ℕ → ℤ) (N : ℕ) :
    ∃ j ≤ N, ∀ i ≤ N, L j ≤ L i := by
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image (Finset.range (N + 1)) L
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
  exact ⟨j, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj), fun i hi =>
    hmin i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))⟩

private lemma forall_le_minCorner' {T : IncrementTree} {j : ℕ}
    (hmin : ∀ i ≤ 2 * T.numNodes, (T.contourLabels 0).getD j 0 ≤ (T.contourLabels 0).getD i 0) :
    ∀ i, (T.contourLabels 0).getD j 0 ≤ (T.contourLabels 0).getD i 0 := by
  intro i
  by_cases hi : i ≤ 2 * T.numNodes
  · exact hmin i hi
  · have hdef : (T.contourLabels 0).getD i 0 = 0 := by
      apply List.getD_eq_default
      rw [IncrementTree.length_contourLabels]
      omega
    rw [hdef]
    have h0 := hmin 0 (Nat.zero_le _)
    rwa [contourLabels_zero' T] at h0

private lemma minCorner_ge_right {n : ℕ} {T : IncrementTreeWithEdges n}
    {τ : I} {lam : ℝ} {α β μ : ℕ} (hlam : 0 < lam)
    (hseg : T.IsLowSegment τ lam α β μ) (hn : 0 < n) {a b o m : I}
    (hb : ((2 * n : ℕ) : ℝ) * (b : ℝ) = (β : ℝ))
    (hblock : IsLowBlock τ lam T.scaledContour T.scaledLabels a b o m)
    {j : ℕ} (hjN : j ≤ 2 * n) (hjglob : ∀ i,
      (T.1.contourLabels 0).getD j 0 ≤ (T.1.contourLabels 0).getD i 0) :
    β ≤ j := by
  by_contra hnot
  have hNpos : 0 < 2 * n := by omega
  have hlt : j < β := by omega
  let r : I := segGridPoint (2 * n) j hjN
  have hr_le_b : r ≤ b := by
    have h1 : segGridPoint (2 * n) j hjN ≤ segGridPoint (2 * n) β hseg.right_le :=
      segGridPoint_mono hlt.le hjN hseg.right_le
    have h2 : segGridPoint (2 * n) β hseg.right_le = b :=
      segGridPoint_eq_of_mul_eq hNpos hseg.right_le hb
    rwa [h2] at h1
  have hzo_le_zr : T.scaledLabels o ≤ T.scaledLabels r := by
    rcases le_total r a with hra | har
    · have h := hblock.add_le_of_le r hra
      have h0 := hblock.min_add_le
      linarith
    · exact hblock.label_le r ⟨har, hr_le_b⟩
  have hzr_le_zm : T.scaledLabels r ≤ T.scaledLabels m := by
    have hL : ∀ i, 0 ≤ i → i ≤ 2 * n →
        ((T.1.contourLabels 0).getD j 0 : ℝ) ≤ ((T.1.contourLabels 0).getD i 0 : ℝ) := by
      intro i _ _
      exact_mod_cast hjglob i
    have hNpos : (0 : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by positivity
    have hs0 : ((0 : ℕ) : ℝ) ≤ ((2 * n : ℕ) : ℝ) * (m : ℝ) := by
      simpa using mul_nonneg hNpos m.property.1
    have hs1 : ((2 * n : ℕ) : ℝ) * (m : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by
      calc ((2 * n : ℕ) : ℝ) * (m : ℝ) ≤ ((2 * n : ℕ) : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left m.property.2 hNpos
        _ = ((2 * n : ℕ) : ℝ) := mul_one _
    have hinterp := interpolate_ge_of_interval hL hs0 hs1
    rw [scaledLabels_apply_grid T hjN, scaledLabels_eq_smul_interpolate]
    exact mul_le_mul_of_nonneg_left hinterp (distanceScale_pos' hn).le
  have hlt_min : T.scaledLabels m < T.scaledLabels o := by
    have h := hblock.min_add_le
    linarith
  linarith

private lemma tendsto_two_mul_atTop {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    Tendsto (fun k => 2 * φ k) atTop atTop := by
  rw [tendsto_atTop] at hφ ⊢
  intro q
  filter_upwards [hφ (q + 1)] with k hk
  omega

/-- **Limits of low segments.** Consider trees whose rescaled contour, labels and distances
converge, and low segments of these trees. Along a subsequence the ends of these segments and a
corner of least label of the whole tree converge to the times of a low block of the limit, and the
least label of the segments, rescaled, converges to that of this block. -/
theorem exists_isLowBlock_of_tendsto {τ : I} {lam : ℝ} (hlam : 0 < lam)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {T : ∀ k, IncrementTreeWithEdges (φ k)}
    {α β μ : ℕ → ℕ} (hT : ∀ k, (T k).IsLowSegment τ lam (α k) (β k) (μ k))
    {x : C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)}
    (hx : Tendsto (fun k => (T k).scaledTriple) atTop (𝓝 x)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ (a b o m : I) (j : ℕ → ℕ),
      IsLowBlock τ lam x.1 x.2.1 a b o m ∧
      (∀ k, β (ψ k) ≤ j k ∧ j k ≤ 2 * φ (ψ k) ∧
        ∀ i, ((T (ψ k)).1.contourLabels 0).getD (j k) 0 ≤
          ((T (ψ k)).1.contourLabels 0).getD i 0) ∧
      Tendsto (fun k => (α (ψ k) : ℝ) / (2 * φ (ψ k) : ℕ)) atTop (𝓝 a) ∧
      Tendsto (fun k => (β (ψ k) : ℝ) / (2 * φ (ψ k) : ℕ)) atTop (𝓝 b) ∧
      Tendsto (fun k => (j k : ℝ) / (2 * φ (ψ k) : ℕ)) atTop (𝓝 m) ∧
      Tendsto (fun k => distanceScale (φ (ψ k)) *
        (((T (ψ k)).1.contourLabels 0).getD (α (ψ k)) 0 - μ (ψ k) : ℝ))
        atTop (𝓝 (x.2.1 o)) := by
  have hφpos : ∀ k, 0 < φ k := fun k => by
    have := IncrementTreeWithEdges.IsLowSegment.numNodes_pos hlam (hT k)
    omega
  have hNpos : ∀ k, 0 < 2 * φ k := fun k => by have := hφpos k; omega
  choose ak bk ok mk hak hbk hblocks using fun k => (hT k).exists_isLowBlock
  let L : ℕ → ℕ → ℤ := fun k i => ((T k).1.contourLabels 0).getD i 0
  let j : ℕ → ℕ := fun k => Classical.choose (exists_min_corner' (L k) (2 * φ k))
  have hjN : ∀ k, j k ≤ 2 * φ k := fun k =>
    (Classical.choose_spec (exists_min_corner' (L k) (2 * φ k))).1
  have hjmin : ∀ k, ∀ i ≤ 2 * φ k, L k (j k) ≤ L k i := fun k =>
    (Classical.choose_spec (exists_min_corner' (L k) (2 * φ k))).2
  have hjglob : ∀ k i, L k (j k) ≤ L k i := by
    intro k
    have hmin' : ∀ i ≤ 2 * (T k).1.numNodes, L k (j k) ≤ L k i := by
      intro i hi
      have hi' : i ≤ 2 * φ k := by
        have := (T k).2
        omega
      exact hjmin k i hi'
    exact forall_le_minCorner' (T := (T k).1) (j := j k) hmin'
  let t : ℕ → I := fun k => segGridPoint (2 * φ k) (j k) (hjN k)
  let u : ℕ → I × I × I × I × I := fun k => (ak k, bk k, ok k, mk k, t k)
  obtain ⟨⟨a, b, o, m₀, m⟩, ψ, hψ_strict, hψ_lim⟩ := CompactSpace.tendsto_subseq u
  have ha_lim : Tendsto (fun k => ak (ψ k)) atTop (𝓝 a) := by
    have h := (continuous_fst.tendsto (a, b, o, m₀, m)).comp hψ_lim
    simpa [u, Function.comp_def] using h
  have hb_lim : Tendsto (fun k => bk (ψ k)) atTop (𝓝 b) := by
    have h := ((continuous_fst.comp continuous_snd).tendsto (a, b, o, m₀, m)).comp hψ_lim
    simpa [u, Function.comp_def] using h
  have ho_lim : Tendsto (fun k => ok (ψ k)) atTop (𝓝 o) := by
    have h := (((continuous_fst.comp continuous_snd).comp continuous_snd).tendsto
      (a, b, o, m₀, m)).comp hψ_lim
    simpa [u, Function.comp_def] using h
  have hm₀_lim : Tendsto (fun k => mk (ψ k)) atTop (𝓝 m₀) := by
    have h := ((((continuous_fst.comp continuous_snd).comp continuous_snd).comp
      continuous_snd).tendsto (a, b, o, m₀, m)).comp hψ_lim
    simpa [u, Function.comp_def] using h
  have hm_lim : Tendsto (fun k => t (ψ k)) atTop (𝓝 m) := by
    have h := ((continuous_snd.comp continuous_snd).comp
      (continuous_snd.comp continuous_snd)).tendsto (a, b, o, m₀, m) |>.comp hψ_lim
    simpa [u, Function.comp_def] using h
  have hα_div : Tendsto (fun k => (α (ψ k) : ℝ) / (2 * φ (ψ k) : ℕ)) atTop (𝓝 a) := by
    have h := tendsto_subtype_rng.mp ha_lim
    refine h.congr' (Eventually.of_forall fun k => ?_)
    have heq : (α (ψ k) : ℝ) / ((2 * φ (ψ k) : ℕ) : ℝ) = (ak (ψ k) : ℝ) := by
      rw [← hak (ψ k)]
      exact mul_div_cancel_left₀ _ (by exact_mod_cast (hNpos (ψ k)).ne')
    exact heq.symm
  have hβ_div : Tendsto (fun k => (β (ψ k) : ℝ) / (2 * φ (ψ k) : ℕ)) atTop (𝓝 b) := by
    have h := tendsto_subtype_rng.mp hb_lim
    refine h.congr' (Eventually.of_forall fun k => ?_)
    have heq : (β (ψ k) : ℝ) / ((2 * φ (ψ k) : ℕ) : ℝ) = (bk (ψ k) : ℝ) := by
      rw [← hbk (ψ k)]
      exact mul_div_cancel_left₀ _ (by exact_mod_cast (hNpos (ψ k)).ne')
    exact heq.symm
  have hm_div : Tendsto (fun k => (j (ψ k) : ℝ) / (2 * φ (ψ k) : ℕ)) atTop (𝓝 m) := by
    have h := tendsto_subtype_rng.mp hm_lim
    refine h.congr' (Eventually.of_forall fun k => ?_)
    exact segGridPoint_coe (2 * φ (ψ k)) (j (ψ k)) (hjN (ψ k))
  have hq : Tendsto (fun k => (T (ψ k)).scaledTriple) atTop (𝓝 x) :=
    hx.comp hψ_strict.tendsto_atTop
  have hqe : Tendsto (fun k => (T (ψ k)).scaledContour) atTop (𝓝 x.1) := by
    have h := (continuous_fst.tendsto x).comp hq
    simpa [IncrementTreeWithEdges.scaledTriple, Function.comp_def] using h
  have hqz : Tendsto (fun k => (T (ψ k)).scaledLabels) atTop (𝓝 x.2.1) := by
    have h := ((continuous_fst.comp continuous_snd).tendsto x).comp hq
    simpa [IncrementTreeWithEdges.scaledTriple, Function.comp_def] using h
  have hblock₀ : IsLowBlock τ lam x.1 x.2.1 a b o m₀ :=
    isLowBlock_of_tendsto hqe hqz ha_lim hb_lim ho_lim hm₀_lim
      (fun k => hblocks (ψ k))
  have hNψ : Tendsto (fun k => 2 * φ (ψ k)) atTop atTop :=
    tendsto_two_mul_atTop (hφ.comp hψ_strict.tendsto_atTop)
  have hmin_m : ∀ r : I, x.2.1 m ≤ x.2.1 r := by
    intro r
    have h1 : Tendsto (fun k => (T (ψ k)).scaledLabels (t (ψ k))) atTop (𝓝 (x.2.1 m)) :=
      tendsto_eval_of_tendsto hqz hm_lim
    have h2 : Tendsto (fun k => (T (ψ k)).scaledLabels
        (segGridPoint (2 * φ (ψ k)) (segGridFloor (2 * φ (ψ k)) r)
          (segGridFloor_le _ _))) atTop (𝓝 (x.2.1 r)) :=
      tendsto_eval_of_tendsto hqz (tendsto_segGridFloor hNψ r)
    refine le_of_tendsto_of_tendsto h1 h2 (Eventually.of_forall fun k => ?_)
    change (T (ψ k)).scaledLabels
        (segGridPoint (2 * φ (ψ k)) (j (ψ k)) (hjN (ψ k))) ≤
      (T (ψ k)).scaledLabels (segGridPoint (2 * φ (ψ k))
        (segGridFloor (2 * φ (ψ k)) r) (segGridFloor_le _ _))
    rw [scaledLabels_apply_grid (T (ψ k)) (hjN (ψ k)),
      scaledLabels_apply_grid (T (ψ k)) (segGridFloor_le _ _)]
    have hL : L (ψ k) (j (ψ k)) ≤ L (ψ k) (segGridFloor (2 * φ (ψ k)) r) :=
      hjglob (ψ k) _
    have hpos : 0 < distanceScale (φ (ψ k)) := distanceScale_pos' (hφpos (ψ k))
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hL) hpos.le
  have hm_le_m₀ : x.2.1 m ≤ x.2.1 m₀ := hmin_m m₀
  have hm₀_le_m : x.2.1 m₀ ≤ x.2.1 m := hblock₀.min_le m
  have hm_eq : x.2.1 m = x.2.1 m₀ := le_antisymm hm_le_m₀ hm₀_le_m
  have hblock : IsLowBlock τ lam x.1 x.2.1 a b o m :=
    { hblock₀ with min_le := hmin_m, min_add_le := by rw [hm_eq]; exact hblock₀.min_add_le }
  have hβj : ∀ k, β (ψ k) ≤ j (ψ k) := by
    intro k
    exact minCorner_ge_right hlam (hT (ψ k)) (hφpos (ψ k))
      (hbk (ψ k)) (hblocks (ψ k)) (hjN (ψ k)) (hjglob (ψ k))
  have hlast : Tendsto (fun k => distanceScale (φ (ψ k)) *
      (((T (ψ k)).1.contourLabels 0).getD (α (ψ k)) 0 - μ (ψ k) : ℝ))
      atTop (𝓝 (x.2.1 o)) := by
    have hcore : Tendsto (fun k => (T (ψ k)).scaledLabels (ok (ψ k))) atTop (𝓝 (x.2.1 o)) :=
      tendsto_eval_of_tendsto hqz ho_lim
    refine hcore.congr' (Eventually.of_forall fun k => ?_)
    have heq := IncrementTreeWithEdges.IsLowSegment.scaledLabels_eq_min
      (hseg := hT (ψ k)) (hn := hφpos (ψ k))
      (ha := hak (ψ k)) (hb := hbk (ψ k)) (hblock := hblocks (ψ k))
      (m := mk (ψ k))
    have hcast : distanceScale (φ (ψ k)) *
        (((T (ψ k)).1.contourLabels 0).getD (α (ψ k)) 0 - (μ (ψ k) : ℤ) : ℤ) =
        distanceScale (φ (ψ k)) *
          (((T (ψ k)).1.contourLabels 0).getD (α (ψ k)) 0 - (μ (ψ k) : ℝ)) := by
      congr 1
      push_cast
      ring
    rw [heq, hcast]
  refine ⟨ψ, hψ_strict, a, b, o, m, fun k => j (ψ k), hblock, ?_, hα_div, hβ_div, hm_div, hlast⟩
  intro k
  exact ⟨hβj k, hjN (ψ k), hjglob (ψ k)⟩

private lemma isLabelledContour_cornerVertex_vertexLabel' (T : IncrementTree) :
    IsLabelledContour (cornerVertex T.plane) (2 * T.numNodes) T.vertexLabel := by
  have hsize : 2 * (T.plane.size - 1) = 2 * T.numNodes := by
    rw [IncrementTree.size_plane]
    omega
  rw [← hsize]
  exact isLabelledContour_cornerVertex T.plane fun u i h => by
    simpa only [IncrementTree.vertexLabel] using IncrementTree.abs_labelAt_sub_le T 0 u i h

private lemma dist_le_of_hom {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : V → W) (hf : ∀ {x y}, G.Adj x y → H.Adj (f x) (f y))
    (hG : G.Connected) (x y : V) :
    H.dist (f x) (f y) ≤ G.dist x y := by
  obtain ⟨w, hw⟩ := hG.exists_walk_length_eq_dist x y
  let fh : G →g H := ⟨f, fun hxy => hf hxy⟩
  have h1 : H.dist (f x) (f y) ≤ (w.map fh).length := SimpleGraph.dist_le (w.map fh)
  rw [SimpleGraph.Walk.length_map, hw] at h1
  exact h1

private lemma sInf_eq_of_mem_of_lt_notMem {S : Set ℕ} {q : ℕ}
    (hq : q ∈ S) (hlt : ∀ p < q, p ∉ S) : sInf S = q := by
  apply le_antisymm
  · exact Nat.sInf_le hq
  · by_contra hnot
    have hlt' : sInf S < q := by omega
    exact hlt (sInf S) hlt' (Nat.sInf_mem ⟨q, hq⟩)

private lemma mapDist_le_cutGraph_aux {n : ℕ} (hn : 0 < n) (T : IncrementTreeWithEdges n)
    {τ : I} {lam : ℝ} {α β μ : ℕ} (hseg : T.IsLowSegment τ lam α β μ)
    {i i' s t : ℕ} (hi : i ≤ μ) (hi' : i' ≤ μ)
    (hs_ge : α ≤ s) (hs_le : s ≤ β)
    (hs_first : ∀ p, α ≤ p → p < s →
      (T.1.contourLabels 0).getD s 0 < (T.1.contourLabels 0).getD p 0)
    (hs_label : (T.1.contourLabels 0).getD s 0 =
      (T.1.contourLabels 0).getD α 0 - ((μ : ℤ) - (i : ℤ)))
    (ht_ge : β ≤ t) (ht_le : t ≤ 2 * n)
    (ht_first : ∀ p, β ≤ p → p < t →
      (T.1.contourLabels 0).getD t 0 < (T.1.contourLabels 0).getD p 0)
    (ht_label : (T.1.contourLabels 0).getD t 0 =
      (T.1.contourLabels 0).getD α 0 - ((μ : ℤ) - (i' : ℤ))) :
    T.1.mapDist s t ≤
      (cutGraph (contourSegment (cornerVertex T.1.plane) α (β - α)) (β - α)
        (T.1.vertexLabel ∘ Subtype.val)).dist
        (cutRight (contourSegment (cornerVertex T.1.plane) α (β - α)) (β - α) (μ - i'))
        (cutLeft (contourSegment (cornerVertex T.1.plane) α (β - α)) (β - α)
          (T.1.vertexLabel ∘ Subtype.val) (μ - i)) := by
  let c := cornerVertex T.1.plane
  let N := 2 * n
  let M := β - α
  let c' := contourSegment c α M
  let ℓ' : {v // ∃ q ≤ M, c (α + q) = v} → ℤ := T.1.vertexLabel ∘ Subtype.val
  have hlc : IsLabelledContour c N T.1.vertexLabel := by
    have h := isLabelledContour_cornerVertex_vertexLabel' T.1
    rwa [T.2] at h
  have hαβ : α ≤ β := hseg.left_le_right
  have hβN : β ≤ N := hseg.right_le
  have hαM : α + M = β := by omega
  have hc : c α = c β := by
    have h := (IncrementTree.cornerVertex_eq_iff (T := T.1) hαβ
      (by rw [T.2]; exact hβN)).mpr ⟨hseg.height_eq, hseg.height_le⟩
    exact h
  have hblock : IsContourBlock c N c' M α Subtype.val := by
    have h := IsLabelledContour.isContourBlock_contourSegment (c := c) (N := N)
      (ℓ := T.1.vertexLabel) hlc (a := α) (M := M) (by omega) (by simpa [hαM] using hc)
    exact h
  have hcontour : IsLabelledContour c' M ℓ' := by
    have h := IsLabelledContour.isLabelledContour_contourSegment (c := c) (N := N)
      (ℓ := T.1.vertexLabel) hlc (a := α) (M := M) (by omega) (by simpa [hαM] using hc)
    exact h
  have hsize : 2 * (T.1.plane.size - 1) = N := by
    rw [IncrementTree.size_plane, T.2]
    rfl
  have hGcyc : IsCyclicCornerGraph c N T.1.vertexLabel
      (cornerGraph T.1.plane T.1.vertexLabel) := by
    rw [← hsize]
    exact (isCyclicCornerGraph_cornerVertex_iff (t := T.1.plane) (ℓ := T.1.vertexLabel)
      (G := cornerGraph T.1.plane T.1.vertexLabel)).mpr
      (isCornerGraph_cornerGraph T.1.plane T.1.vertexLabel)
  have hℓ'q : ∀ q ≤ M, ℓ' (c' q) = (T.1.contourLabels 0).getD (α + q) 0 := by
    intro q hq
    change T.1.vertexLabel (c' q).val = _
    have hval : (c' q).val = c (α + q) := by
      dsimp [c', contourSegment, c]
      rw [Nat.min_eq_left hq]
    rw [hval, IncrementTree.vertexLabel_cornerVertex]
  have h0 : ℓ' (c' 0) = (T.1.contourLabels 0).getD α 0 := by
    have h := hℓ'q 0 (Nat.zero_le M)
    simpa using h
  -- Left boundary
  have hqM : s - α ≤ M := by omega
  have hslabel : (T.1.contourLabels 0).getD s 0 =
      (T.1.contourLabels 0).getD α 0 - ((μ - i : ℕ) : ℤ) := by
    rw [hs_label, Nat.cast_sub hi]
  have hleft_cut : cutLeft c' M ℓ' (μ - i) = .inl (c' (s - α)) := by
    unfold cutLeft
    have hsinf : sInf {p | cutLabelAt c' M ℓ' p = ℓ' (c' 0) - ((μ - i : ℕ) : ℤ)} =
        s - α := by
      apply sInf_eq_of_mem_of_lt_notMem (q := s - α)
      · change cutLabelAt c' M ℓ' (s - α) = ℓ' (c' 0) - ((μ - i : ℕ) : ℤ)
        rw [cutLabelAt_of_le c' M ℓ' hqM]
        have hqval : α + (s - α) = s := by omega
        have h1 : ℓ' (c' (s - α)) = (T.1.contourLabels 0).getD s 0 := by
          rw [hℓ'q (s - α) hqM, hqval]
        rw [h1, h0, hslabel]
      · intro p hp hmem
        change cutLabelAt c' M ℓ' p = ℓ' (c' 0) - ((μ - i : ℕ) : ℤ) at hmem
        have hpM : p ≤ M := by omega
        rw [cutLabelAt_of_le c' M ℓ' hpM] at hmem
        have h1 : ℓ' (c' p) = (T.1.contourLabels 0).getD (α + p) 0 :=
          hℓ'q p hpM
        rw [h1, h0] at hmem
        have hlt : (T.1.contourLabels 0).getD s 0 <
            (T.1.contourLabels 0).getD (α + p) 0 := by
          apply hs_first (α + p) (by omega) (by omega)
        omega
    rw [hsinf]
    exact cutVertex_of_le c' M hqM
  have hleft : cutProj c N T.1.vertexLabel
      (blockMap c N T.1.vertexLabel M α Subtype.val (cutLeft c' M ℓ' (μ - i))) =
      some (c s) := by
    rw [hleft_cut]
    have hval : (c' (s - α)).val = c s := by
      change c (α + min (s - α) M) = c s
      have hmin : min (s - α) M = s - α := Nat.min_eq_left hqM
      rw [hmin, show α + (s - α) = s by omega]
    change some ((c' (s - α)).val) = some (c s)
    rw [hval]
  -- Right boundary
  have hright_cut : cutProj c N T.1.vertexLabel
      (blockMap c N T.1.vertexLabel M α Subtype.val (cutRight c' M (μ - i'))) =
      some (c t) := by
    by_cases hr0 : μ - i' = 0
    · have hi'eq : i' = μ := by omega
      have ht_eq : t = β := by
        by_contra hne
        have hlt : β < t := by omega
        have h := ht_first β (le_rfl) hlt
        have hLt : (T.1.contourLabels 0).getD t 0 =
            (T.1.contourLabels 0).getD α 0 := by
          rw [ht_label, hi'eq]
          omega
        have hLβ : (T.1.contourLabels 0).getD β 0 =
            (T.1.contourLabels 0).getD α 0 :=
          IncrementTreeWithEdges.IsLowSegment.label_right_eq hseg
        omega
      rw [hr0, cutRight_zero, show t = β from ht_eq]
      have hval : (c' M).val = c β := by
        change c (α + min M M) = c β
        rw [Nat.min_self, hαM]
      change some ((c' M).val) = some (c β)
      rw [hval]
    · have hrpos : 0 < μ - i' := Nat.pos_of_ne_zero hr0
      obtain ⟨r, hr⟩ : ∃ r, μ - i' = r + 1 := ⟨μ - i' - 1, by omega⟩
      have hcut : cutRight c' M (μ - i') = .inr r := by
        rw [hr, cutRight_add_one]
      rw [hcut]
      have hsinf : sInf {p | α + M ≤ p ∧
          cutLabelAt c N T.1.vertexLabel p =
            T.1.vertexLabel (c (α + M)) - (r : ℤ) - 1} = t := by
        apply sInf_eq_of_mem_of_lt_notMem (q := t)
        · constructor
          · omega
          · rw [cutLabelAt_of_le c N T.1.vertexLabel ht_le,
              IncrementTree.vertexLabel_cornerVertex T.1 t,
              show α + M = β from hαM,
              IncrementTree.vertexLabel_cornerVertex T.1 β]
            have hr' : (r : ℤ) + 1 = (μ : ℤ) - (i' : ℤ) := by
              have hcast : ((μ - i' : ℕ) : ℤ) = (μ : ℤ) - (i' : ℤ) := Nat.cast_sub hi'
              have hnat : r + 1 = μ - i' := hr.symm
              rw [← hcast, ← hnat]
              push_cast
              ring
            have hLβ : (T.1.contourLabels 0).getD β 0 =
                (T.1.contourLabels 0).getD α 0 :=
              IncrementTreeWithEdges.IsLowSegment.label_right_eq hseg
            rw [hLβ, ht_label]
            omega
        · intro p hp hpS
          change α + M ≤ p ∧ cutLabelAt c N T.1.vertexLabel p =
            T.1.vertexLabel (c (α + M)) - (r : ℤ) - 1 at hpS
          have hpN : p ≤ N := by
            have : p < t := hp
            omega
          rw [cutLabelAt_of_le c N T.1.vertexLabel hpN] at hpS
          have hpβ : β ≤ p := by
            have := hpS.1
            omega
          have h1 : T.1.vertexLabel (c p) = (T.1.contourLabels 0).getD p 0 :=
            IncrementTree.vertexLabel_cornerVertex T.1 p
          rw [h1] at hpS
          have hLt : (T.1.contourLabels 0).getD t 0 =
              (T.1.contourLabels 0).getD β 0 - (r : ℤ) - 1 := by
            have hr' : (r : ℤ) + 1 = (μ : ℤ) - (i' : ℤ) := by
              have hcast : ((μ - i' : ℕ) : ℤ) = (μ : ℤ) - (i' : ℤ) := Nat.cast_sub hi'
              have hnat : r + 1 = μ - i' := hr.symm
              rw [← hcast, ← hnat]
              push_cast
              ring
            have hLβ : (T.1.contourLabels 0).getD β 0 =
                (T.1.contourLabels 0).getD α 0 :=
              IncrementTreeWithEdges.IsLowSegment.label_right_eq hseg
            rw [hLβ, ht_label]
            omega
          have hfirst := ht_first p hpβ hp
          have hβM : α + M = β := hαM
          rw [hβM, IncrementTree.vertexLabel_cornerVertex T.1 β] at hpS
          omega
      change cutProj c N T.1.vertexLabel (cutVertex c N (sInf {p | α + M ≤ p ∧
          cutLabelAt c N T.1.vertexLabel p =
            T.1.vertexLabel (c (α + M)) - (r : ℤ) - 1})) = some (c t)
      rw [hsinf, cutVertex_of_le c N ht_le]
      rfl
  -- inequalities
  have hdist1 : (cornerGraph T.1.plane T.1.vertexLabel).dist (some (c t)) (some (c s)) ≤
      (cutGraph c N T.1.vertexLabel).dist
        (blockMap c N T.1.vertexLabel M α Subtype.val (cutRight c' M (μ - i')))
        (blockMap c N T.1.vertexLabel M α Subtype.val (cutLeft c' M ℓ' (μ - i))) := by
    have h := IsLabelledContour.dist_cutProj_le hlc (by omega : 0 < N) hGcyc
      (blockMap c N T.1.vertexLabel M α Subtype.val (cutRight c' M (μ - i')))
      (blockMap c N T.1.vertexLabel M α Subtype.val (cutLeft c' M ℓ' (μ - i)))
    rw [hright_cut, hleft] at h
    exact h
  have hdist1' : (cornerGraph T.1.plane T.1.vertexLabel).dist (some (c s)) (some (c t)) ≤
      (cutGraph c N T.1.vertexLabel).dist
        (blockMap c N T.1.vertexLabel M α Subtype.val (cutRight c' M (μ - i')))
        (blockMap c N T.1.vertexLabel M α Subtype.val (cutLeft c' M ℓ' (μ - i))) := by
    rw [SimpleGraph.dist_comm]
    exact hdist1
  have hdist2 : (cutGraph c N T.1.vertexLabel).dist
      (blockMap c N T.1.vertexLabel M α Subtype.val (cutRight c' M (μ - i')))
      (blockMap c N T.1.vertexLabel M α Subtype.val (cutLeft c' M ℓ' (μ - i))) ≤
      (cutGraph c' M ℓ').dist (cutRight c' M (μ - i')) (cutLeft c' M ℓ' (μ - i)) :=
    dist_le_of_hom (blockMap c N T.1.vertexLabel M α Subtype.val)
      (fun {x y} hxy => IsContourBlock.adj_blockMap hlc hblock hcontour hxy)
      (IsLabelledContour.connected_cutGraph hcontour) _ _
  calc T.1.mapDist s t
      = (cornerGraph T.1.plane T.1.vertexLabel).dist (some (c s)) (some (c t)) := rfl
    _ ≤ (cutGraph c N T.1.vertexLabel).dist
        (blockMap c N T.1.vertexLabel M α Subtype.val (cutRight c' M (μ - i')))
        (blockMap c N T.1.vertexLabel M α Subtype.val (cutLeft c' M ℓ' (μ - i))) := hdist1'
    _ ≤ (cutGraph c' M ℓ').dist (cutRight c' M (μ - i')) (cutLeft c' M ℓ' (μ - i)) := hdist2

private lemma exists_first_le_int {f : ℕ → ℤ} {p : ℕ} {q : ℤ}
    (hstep : ∀ k < p, f k - 1 ≤ f (k + 1))
    (hle : f p ≤ q) (h0 : q ≤ f 0) :
    ∃ k ≤ p, f k = q ∧ ∀ j < k, q < f j := by
  let S : Set ℕ := {k | k ≤ p ∧ f k ≤ q}
  have hne : S.Nonempty := ⟨p, le_rfl, hle⟩
  have hmem : sInf S ∈ S := Nat.sInf_mem hne
  have hmin : ∀ j < sInf S, j ∉ S := fun j hj => Nat.notMem_of_lt_sInf hj
  have hpS : sInf S ≤ p := hmem.1
  have hqS : f (sInf S) ≤ q := hmem.2
  refine ⟨sInf S, hpS, ?_, ?_⟩
  · by_cases hk0 : sInf S = 0
    · rw [hk0] at hqS ⊢
      omega
    · have hpos : 0 < sInf S := Nat.pos_of_ne_zero hk0
      have hprevlt : sInf S - 1 < sInf S := by omega
      have hprevnot : sInf S - 1 ∉ S := hmin (sInf S - 1) hprevlt
      have hprevp : sInf S - 1 ≤ p := by omega
      have hgt : q < f (sInf S - 1) := by
        by_contra hnot
        exact hprevnot ⟨hprevp, le_of_not_gt hnot⟩
      have hst := hstep (sInf S - 1) (by omega)
      have hsucc : sInf S - 1 + 1 = sInf S := by omega
      rw [hsucc] at hst
      omega
  · intro j hj
    by_contra hnot
    exact hmin j hj ⟨by omega, le_of_not_gt hnot⟩

private lemma exists_first_hit_left {n : ℕ} {T : IncrementTreeWithEdges n}
    {τ : I} {lam : ℝ} {α β μ : ℕ} (hseg : T.IsLowSegment τ lam α β μ)
    {i : ℕ} (hi : i ≤ μ) :
    ∃ s, α ≤ s ∧ s ≤ β ∧
      (∀ p, α ≤ p → p < s →
        (T.1.contourLabels 0).getD s 0 < (T.1.contourLabels 0).getD p 0) ∧
      (T.1.contourLabels 0).getD s 0 =
        (T.1.contourLabels 0).getD α 0 - ((μ : ℤ) - (i : ℤ)) := by
  have hαβ : α ≤ β := hseg.left_le_right
  have hβN : β ≤ 2 * n := hseg.right_le
  obtain ⟨p, hp, hLp⟩ := hseg.exists_label_eq_min
  let f : ℕ → ℤ := fun r => (T.1.contourLabels 0).getD (α + r) 0
  have hstep : ∀ r < p, f r - 1 ≤ f (r + 1) := by
    intro r hr
    have hlt : α + r < 2 * T.1.numNodes := by
      rw [T.2]
      omega
    have hstep' := (IncrementTree.isDistanceTable T.1).label_step (α + r) hlt
    have hlabel : |(T.1.contourLabels 0).getD (α + r + 1) 0 -
        (T.1.contourLabels 0).getD (α + r) 0| ≤ 1 := by
      simpa [T.2] using hstep'
    have habs := abs_le.mp hlabel
    have heq : α + r + 1 = α + (r + 1) := by omega
    rw [heq] at habs
    simp only [f]
    omega
  have hcast : (i : ℤ) ≤ (μ : ℤ) := by exact_mod_cast hi
  have hle : f p ≤ (T.1.contourLabels 0).getD α 0 - ((μ : ℤ) - (i : ℤ)) := by
    simp only [f]
    rw [hLp]
    omega
  have h0 : (T.1.contourLabels 0).getD α 0 - ((μ : ℤ) - (i : ℤ)) ≤ f 0 := by
    simp only [f]
    have hα0 : α + 0 = α := by omega
    rw [hα0]
    omega
  obtain ⟨r, hrp, hfr, hfirst⟩ := exists_first_le_int hstep hle h0
  refine ⟨α + r, by omega, by omega, ?_, ?_⟩
  · intro q hαq hq
    have hj : q - α < r := by omega
    have h := hfirst (q - α) hj
    have heq : α + (q - α) = q := by omega
    simp only [f] at h hfr
    rw [hfr]
    have h' : (T.1.contourLabels 0).getD α 0 - ((μ : ℤ) - (i : ℤ)) <
        (T.1.contourLabels 0).getD q 0 := by
      simpa [heq] using h
    exact h'
  · exact hfr

private lemma exists_first_hit_right {n : ℕ} {T : IncrementTreeWithEdges n}
    {τ : I} {lam : ℝ} {α β μ : ℕ} (hseg : T.IsLowSegment τ lam α β μ)
    {j i' : ℕ} (hjβ : β ≤ j) (hjN : j ≤ 2 * n)
    (hjglob : ∀ p ≤ 2 * n, (T.1.contourLabels 0).getD j 0 ≤
      (T.1.contourLabels 0).getD p 0)
    (hi' : i' ≤ μ) :
    ∃ t, β ≤ t ∧ t ≤ j ∧
      (∀ p, β ≤ p → p < t →
        (T.1.contourLabels 0).getD t 0 < (T.1.contourLabels 0).getD p 0) ∧
      (T.1.contourLabels 0).getD t 0 =
        (T.1.contourLabels 0).getD α 0 - ((μ : ℤ) - (i' : ℤ)) := by
  have hαβ : α ≤ β := hseg.left_le_right
  have hβN : β ≤ 2 * n := hseg.right_le
  obtain ⟨p0, hp0, hLp0⟩ := hseg.exists_label_eq_min
  have hLβ : (T.1.contourLabels 0).getD β 0 = (T.1.contourLabels 0).getD α 0 :=
    IncrementTreeWithEdges.IsLowSegment.label_right_eq hseg
  have hLj : (T.1.contourLabels 0).getD j 0 ≤
      (T.1.contourLabels 0).getD α 0 - (μ : ℤ) := by
    have hp0N : α + p0 ≤ 2 * n := by omega
    have h1 := hjglob (α + p0) hp0N
    rw [hLp0] at h1
    exact h1
  let p : ℕ := j - β
  let g : ℕ → ℤ := fun r => (T.1.contourLabels 0).getD (β + r) 0
  have hstep : ∀ r < p, g r - 1 ≤ g (r + 1) := by
    intro r hr
    have hlt : β + r < 2 * T.1.numNodes := by
      rw [T.2]
      omega
    have hstep' := (IncrementTree.isDistanceTable T.1).label_step (β + r) hlt
    have hlabel : |(T.1.contourLabels 0).getD (β + r + 1) 0 -
        (T.1.contourLabels 0).getD (β + r) 0| ≤ 1 := by
      simpa [T.2] using hstep'
    have habs := abs_le.mp hlabel
    have heq : β + r + 1 = β + (r + 1) := by omega
    rw [heq] at habs
    simp only [g]
    omega
  have hcast : (i' : ℤ) ≤ (μ : ℤ) := by exact_mod_cast hi'
  have hle : g p ≤ (T.1.contourLabels 0).getD α 0 - ((μ : ℤ) - (i' : ℤ)) := by
    simp only [g, p]
    have hβp : β + (j - β) = j := by omega
    rw [hβp]
    omega
  have h0 : (T.1.contourLabels 0).getD α 0 - ((μ : ℤ) - (i' : ℤ)) ≤ g 0 := by
    simp only [g]
    have hβ0 : β + 0 = β := by omega
    rw [hβ0, hLβ]
    omega
  obtain ⟨r, hrp, hgr, hfirst⟩ := exists_first_le_int hstep hle h0
  refine ⟨β + r, by omega, by omega, ?_, ?_⟩
  · intro q hβq hq
    have hj : q - β < r := by omega
    have h := hfirst (q - β) hj
    have heq : β + (q - β) = q := by omega
    simp only [g] at h hgr
    rw [hgr]
    have h' : (T.1.contourLabels 0).getD α 0 - ((μ : ℤ) - (i' : ℤ)) <
        (T.1.contourLabels 0).getD q 0 := by
      simpa [heq] using h
    exact h'
  · exact hgr

private lemma tendsto_distanceScale_atTop {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) :
    Tendsto (fun k => distanceScale (n k)) atTop (𝓝 0) := by
  have h8 : Tendsto (fun k => (8 : ℝ) * (n k : ℝ)) atTop atTop := by
    have hnat : Tendsto (fun k => ((n k : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hn
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hnat.const_mul_atTop (by norm_num : (0 : ℝ) < 8)
  have hinv : Tendsto (fun k => ((8 : ℝ) * (n k : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp h8
  have hzero : Tendsto (fun k => (9 : ℝ) / (8 * (n k : ℝ))) atTop (𝓝 0) := by
    have := hinv.const_mul (9 : ℝ)
    simpa [div_eq_mul_inv, mul_zero] using this
  have hrpow : Tendsto (fun k => (9 / (8 * (n k : ℝ))) ^ (1 / 4 : ℝ)) atTop
      (𝓝 ((0 : ℝ) ^ (1 / 4 : ℝ))) :=
    (Real.continuous_rpow_const (q := (1 / 4 : ℝ)) (by norm_num)).continuousAt.tendsto.comp hzero
  have h0pow : (0 : ℝ) ^ (1 / 4 : ℝ) = 0 := Real.zero_rpow (by norm_num)
  simpa [distanceScale, h0pow] using hrpow

private lemma exists_strictMono_forall_or {P Q : ℕ → Prop} (h : ∀ k, P k ∨ Q k) :
    ∃ χ : ℕ → ℕ, StrictMono χ ∧ ((∀ k, P (χ k)) ∨ (∀ k, Q (χ k))) := by
  by_cases hP : ∃ᶠ k in atTop, P k
  · obtain ⟨χ, hχ, hforall⟩ := extraction_of_frequently_atTop hP
    exact ⟨χ, hχ, Or.inl hforall⟩
  · have hQ : ∀ᶠ k in atTop, Q k := by
      filter_upwards [Filter.not_frequently.mp hP] with k hk
      exact (h k).resolve_left hk
    obtain ⟨χ, hχ, hforall⟩ := extraction_of_frequently_atTop hQ.frequently
    exact ⟨χ, hχ, Or.inr hforall⟩

private lemma tendsto_segGridPoint_of_div {N r : ℕ → ℕ} {hr : ∀ k, r k ≤ N k} {s : I}
    (h : Tendsto (fun k => (r k : ℝ) / (N k : ℝ)) atTop (𝓝 (s : ℝ))) :
    Tendsto (fun k => segGridPoint (N k) (r k) (hr k)) atTop (𝓝 s) := by
  rw [tendsto_subtype_rng]
  simpa [segGridPoint_coe] using h

/-- **Limits of segments whose boundaries are close to each other.** If two points of the two
boundaries of the slices of low segments are at a distance at most the difference of their heights
plus about `r R`, at heights at most `h` and at least `η` for one of the two points, then this holds
for a low block of the limit. -/
theorem mem_lowBlockGapFailures_of_tendsto {τ : I} {lam : ℝ} (hlam : 0 < lam)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {T : ∀ k, IncrementTreeWithEdges (φ k)}
    {α β μ : ℕ → ℕ} (hT : ∀ k, (T k).IsLowSegment τ lam (α k) (β k) (μ k))
    {x : C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)}
    (hx : Tendsto (fun k => (T k).scaledTriple) atTop (𝓝 x))
    {R : ℕ → ℝ} (hR : Tendsto (fun k => R k * distanceScale (φ k)) atTop (𝓝 1))
    {η h r : ℝ} (hh : h < lam) {i i' : ℕ → ℕ}
    (hi : ∀ k, (i k : ℝ) ≤ h * R k + 1)
    (hi' : ∀ k, (i' k : ℝ) ≤ h * R k + 1)
    (hgap : ∀ k,
      (η * R k ≤ i' k + 1 ∧
        (i' k : ℝ) +
          (cutGraph (contourSegment (cornerVertex (T k).1.plane) (α k) (β k - α k))
            (β k - α k) ((T k).1.vertexLabel ∘ Subtype.val)).dist
            (cutRight (contourSegment (cornerVertex (T k).1.plane) (α k) (β k - α k))
              (β k - α k) (μ k - i' k))
            (cutLeft (contourSegment (cornerVertex (T k).1.plane) (α k) (β k - α k))
              (β k - α k) ((T k).1.vertexLabel ∘ Subtype.val) (μ k - i k)) ≤
          i k + r * R k + 1) ∨
      (η * R k ≤ i k + 1 ∧
        (i k : ℝ) +
          (cutGraph (contourSegment (cornerVertex (T k).1.plane) (α k) (β k - α k))
            (β k - α k) ((T k).1.vertexLabel ∘ Subtype.val)).dist
            (cutRight (contourSegment (cornerVertex (T k).1.plane) (α k) (β k - α k))
              (β k - α k) (μ k - i' k))
            (cutLeft (contourSegment (cornerVertex (T k).1.plane) (α k) (β k - α k))
              (β k - α k) ((T k).1.vertexLabel ∘ Subtype.val) (μ k - i k)) ≤
          i' k + r * R k + 1)) :
    x ∈ lowBlockGapFailures τ lam η h r := by
  obtain ⟨ψ₀, hψ₀, a, b, o, m, j, hblock, hjprops, hα₀, hβ₀, hj₀, hlabel₀⟩ :=
    exists_isLowBlock_of_tendsto hlam hφ hT hx
  -- Select the gap alternative.
  let dcut : ℕ → ℕ := fun k =>
    (cutGraph (contourSegment (cornerVertex (T k).1.plane) (α k) (β k - α k))
      (β k - α k) ((T k).1.vertexLabel ∘ Subtype.val)).dist
        (cutRight (contourSegment (cornerVertex (T k).1.plane) (α k) (β k - α k))
          (β k - α k) (μ k - i' k))
        (cutLeft (contourSegment (cornerVertex (T k).1.plane) (α k) (β k - α k))
          (β k - α k) ((T k).1.vertexLabel ∘ Subtype.val) (μ k - i k))
  let P : ℕ → Prop := fun k =>
    η * R (ψ₀ k) ≤ i' (ψ₀ k) + 1 ∧
      (i' (ψ₀ k) : ℝ) + (dcut (ψ₀ k) : ℝ) ≤ i (ψ₀ k) + r * R (ψ₀ k) + 1
  let Q : ℕ → Prop := fun k =>
    η * R (ψ₀ k) ≤ i (ψ₀ k) + 1 ∧
      (i (ψ₀ k) : ℝ) + (dcut (ψ₀ k) : ℝ) ≤ i' (ψ₀ k) + r * R (ψ₀ k) + 1
  have hPQ : ∀ k, P k ∨ Q k := by
    intro k
    simpa [P, Q, dcut] using hgap (ψ₀ k)
  obtain ⟨χ₁, hχ₁, hbranch⟩ := exists_strictMono_forall_or hPQ
  let ψ : ℕ → ℕ := fun k => ψ₀ (χ₁ k)
  have hψ_strict : StrictMono ψ := hψ₀.comp hχ₁
  have hψ_tendsto : Tendsto ψ atTop atTop := hψ_strict.tendsto_atTop
  have hα : Tendsto (fun k => (α (ψ k) : ℝ) / (2 * φ (ψ k) : ℕ)) atTop (𝓝 a) :=
    hα₀.comp hχ₁.tendsto_atTop
  have hβ : Tendsto (fun k => (β (ψ k) : ℝ) / (2 * φ (ψ k) : ℕ)) atTop (𝓝 b) :=
    hβ₀.comp hχ₁.tendsto_atTop
  let j' : ℕ → ℕ := fun k => j (χ₁ k)
  have hjlim : Tendsto (fun k => (j' k : ℝ) / (2 * φ (ψ k) : ℕ)) atTop (𝓝 m) :=
    hj₀.comp hχ₁.tendsto_atTop
  have hjprops' : ∀ k, β (ψ k) ≤ j' k ∧ j' k ≤ 2 * φ (ψ k) ∧
      ∀ i, ((T (ψ k)).1.contourLabels 0).getD (j' k) 0 ≤
        ((T (ψ k)).1.contourLabels 0).getD i 0 :=
    fun k => hjprops (χ₁ k)
  have hlabel : Tendsto (fun k => distanceScale (φ (ψ k)) *
      (((T (ψ k)).1.contourLabels 0).getD (α (ψ k)) 0 - μ (ψ k) : ℝ))
      atTop (𝓝 (x.2.1 o)) :=
    hlabel₀.comp hχ₁.tendsto_atTop
  let n : ℕ → ℕ := fun k => φ (ψ k)
  let N : ℕ → ℕ := fun k => 2 * φ (ψ k)
  let sc : ℕ → ℝ := fun k => distanceScale (n k)
  let L : ℕ → ℕ → ℤ := fun k i => ((T (ψ k)).1.contourLabels 0).getD i 0
  have hn_pos : ∀ k, 0 < n k := fun k =>
    IncrementTreeWithEdges.IsLowSegment.numNodes_pos hlam (hT (ψ k))
  have hsc_pos : ∀ k, 0 < sc k := fun k => distanceScale_pos' (hn_pos k)
  have hN_pos : ∀ k, 0 < N k := fun k => by
    have h := hn_pos k
    simp only [N, n] at h ⊢
    omega
  have hn_top : Tendsto n atTop atTop := hφ.comp hψ_tendsto
  have hN_top : Tendsto N atTop atTop := tendsto_two_mul_atTop hn_top
  have hsc_zero : Tendsto sc atTop (𝓝 0) := tendsto_distanceScale_atTop hn_top
  have hRsc : Tendsto (fun k => R (ψ k) * sc k) atTop (𝓝 1) := by
    have h := hR.comp hψ_tendsto
    simpa [sc, n, Function.comp_def] using h
  have hq : Tendsto (fun k => (T (ψ k)).scaledTriple) atTop (𝓝 x) :=
    hx.comp hψ_tendsto
  have hqz : Tendsto (fun k => (T (ψ k)).scaledLabels) atTop (𝓝 x.2.1) := by
    have h := ((continuous_fst.comp continuous_snd).tendsto x).comp hq
    simpa [IncrementTreeWithEdges.scaledTriple, Function.comp_def] using h
  have hqD : Tendsto (fun k => (T (ψ k)).scaledDist) atTop (𝓝 x.2.2) := by
    have h := ((continuous_snd.comp continuous_snd).tendsto x).comp hq
    simpa [IncrementTreeWithEdges.scaledTriple, Function.comp_def] using h
  have hαN : ∀ k, α (ψ k) ≤ N k := fun k => by
    have h1 := (hT (ψ k)).left_le_right
    have h2 := (hT (ψ k)).right_le
    simp only [N] at h2 ⊢
    omega
  have hdivα : Tendsto (fun k => (α (ψ k) : ℝ) / (N k : ℝ)) atTop (𝓝 (a : ℝ)) := by
    simpa [N] using hα
  have hgridα : Tendsto (fun k => segGridPoint (N k) (α (ψ k)) (hαN k)) atTop (𝓝 a) :=
    tendsto_segGridPoint_of_div hdivα
  have hLα : Tendsto (fun k => sc k * (L k (α (ψ k)) : ℝ)) atTop (𝓝 (x.2.1 a)) := by
    have h := tendsto_eval_of_tendsto hqz hgridα
    refine h.congr' (Eventually.of_forall fun k => ?_)
    have hs := scaledLabels_apply_grid (T (ψ k)) (hαN k)
    simpa [sc, n, L, N] using hs
  have hμ_lim : Tendsto (fun k => sc k * (μ (ψ k) : ℝ)) atTop
      (𝓝 (x.2.1 a - x.2.1 o)) := by
    have h1 := hLα.sub hlabel
    refine h1.congr' (Eventually.of_forall fun k => ?_)
    simp only [sc, n, L]
    ring
  have hblock_lam : lam ≤ x.2.1 a - x.2.1 o := by
    have h := hblock.add_le_of_le a le_rfl
    linarith
  have hupper : ∀ k, sc k * (i (ψ k) : ℝ) ≤ h * (R (ψ k) * sc k) + sc k := by
    intro k
    have h1 : (i (ψ k) : ℝ) ≤ h * R (ψ k) + 1 := hi (ψ k)
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt (hsc_pos k))
    calc sc k * (i (ψ k) : ℝ) ≤ sc k * (h * R (ψ k) + 1) := h2
      _ = h * (R (ψ k) * sc k) + sc k := by ring
  have hupper_lim : Tendsto (fun k => h * (R (ψ k) * sc k) + sc k) atTop (𝓝 h) := by
    have h1 : Tendsto (fun k => h * (R (ψ k) * sc k)) atTop (𝓝 h) := by
      have := hRsc.const_mul h
      simpa using this
    have h2 := h1.add hsc_zero
    simpa using h2
  have hupper' : ∀ k, sc k * (i' (ψ k) : ℝ) ≤ h * (R (ψ k) * sc k) + sc k := by
    intro k
    have h1 : (i' (ψ k) : ℝ) ≤ h * R (ψ k) + 1 := hi' (ψ k)
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt (hsc_pos k))
    calc sc k * (i' (ψ k) : ℝ) ≤ sc k * (h * R (ψ k) + 1) := h2
      _ = h * (R (ψ k) * sc k) + sc k := by ring
  have hev : ∀ᶠ k in atTop,
      i (ψ k) ≤ μ (ψ k) ∧ i' (ψ k) ≤ μ (ψ k) ∧
        sc k * (i (ψ k) : ℝ) ≤ h + 1 ∧ sc k * (i' (ψ k) : ℝ) ≤ h + 1 := by
    have htμ : ∀ᶠ k in atTop, h * (R (ψ k) * sc k) + sc k < sc k * (μ (ψ k) : ℝ) :=
      hupper_lim.eventually_lt hμ_lim (by linarith)
    have hlt_i : ∀ᶠ k in atTop, i (ψ k) ≤ μ (ψ k) := by
      filter_upwards [htμ, Eventually.of_forall hsc_pos] with k hk hpos
      have hlead : (i (ψ k) : ℝ) < (μ (ψ k) : ℝ) :=
        lt_of_mul_lt_mul_left (α := ℝ) (a := sc k) ((hupper k).trans_lt hk) (le_of_lt hpos)
      exact (Nat.cast_le (α := ℝ)).mp hlead.le
    have hlt_i' : ∀ᶠ k in atTop, i' (ψ k) ≤ μ (ψ k) := by
      filter_upwards [htμ, Eventually.of_forall hsc_pos] with k hk hpos
      have hlead : (i' (ψ k) : ℝ) < (μ (ψ k) : ℝ) :=
        lt_of_mul_lt_mul_left (α := ℝ) (a := sc k) ((hupper' k).trans_lt hk) (le_of_lt hpos)
      exact (Nat.cast_le (α := ℝ)).mp hlead.le
    have hb_i : ∀ᶠ k in atTop, sc k * (i (ψ k) : ℝ) ≤ h + 1 := by
      have h := hupper_lim.eventually_lt
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => h + 1) atTop (𝓝 (h + 1))) (by linarith)
      filter_upwards [h] with k hk
      exact le_of_lt ((hupper k).trans_lt hk)
    have hb_i' : ∀ᶠ k in atTop, sc k * (i' (ψ k) : ℝ) ≤ h + 1 := by
      have h := hupper_lim.eventually_lt
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => h + 1) atTop (𝓝 (h + 1))) (by linarith)
      filter_upwards [h] with k hk
      exact le_of_lt ((hupper' k).trans_lt hk)
    filter_upwards [hlt_i, hlt_i', hb_i, hb_i'] with k h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  -- first hits
  let s : ℕ → ℕ := fun k =>
    if hk : i (ψ k) ≤ μ (ψ k) then
      Classical.choose (exists_first_hit_left (hseg := hT (ψ k)) hk)
    else α (ψ k)
  let t : ℕ → ℕ := fun k =>
    if hk : i' (ψ k) ≤ μ (ψ k) then
      Classical.choose (exists_first_hit_right (hseg := hT (ψ k)) (hjβ := (hjprops' k).1)
        (hjN := (hjprops' k).2.1) (hjglob := fun p hp => (hjprops' k).2.2 p) hk)
    else β (ψ k)
  have hs_spec : ∀ k (hk : i (ψ k) ≤ μ (ψ k)),
      α (ψ k) ≤ s k ∧ s k ≤ β (ψ k) ∧
        (∀ p, α (ψ k) ≤ p → p < s k → L k (s k) < L k p) ∧
        L k (s k) = L k (α (ψ k)) - ((μ (ψ k) : ℤ) - (i (ψ k) : ℤ)) := by
    intro k hk
    simp only [s, dite_eq_left hk, L]
    exact Classical.choose_spec (exists_first_hit_left (hseg := hT (ψ k)) hk)
  have ht_spec : ∀ k (hk : i' (ψ k) ≤ μ (ψ k)),
      β (ψ k) ≤ t k ∧ t k ≤ j' k ∧
        (∀ p, β (ψ k) ≤ p → p < t k → L k (t k) < L k p) ∧
        L k (t k) = L k (α (ψ k)) - ((μ (ψ k) : ℤ) - (i' (ψ k) : ℤ)) := by
    intro k hk
    simp only [t, dite_eq_left hk, L]
    exact Classical.choose_spec (exists_first_hit_right (hseg := hT (ψ k)) (hjβ := (hjprops' k).1)
      (hjN := (hjprops' k).2.1) (hjglob := fun p hp => (hjprops' k).2.2 p) hk)
  have hsN : ∀ k, s k ≤ N k := by
    intro k
    by_cases hk : i (ψ k) ≤ μ (ψ k)
    · have h1 := (hs_spec k hk).2.1
      have h2 := (hT (ψ k)).right_le
      simp only [N] at h2 ⊢
      omega
    · simp only [s, dite_eq_right hk]
      have h1 := (hT (ψ k)).left_le_right
      have h2 := (hT (ψ k)).right_le
      simp only [N] at h2 ⊢
      omega
  have htN : ∀ k, t k ≤ N k := by
    intro k
    by_cases hk : i' (ψ k) ≤ μ (ψ k)
    · have h1 := (ht_spec k hk).2.1
      have h2 := (hjprops' k).2.1
      simp only [N] at h2 ⊢
      omega
    · simp only [t, dite_eq_right hk]
      have h1 := (hjprops' k).1
      have h2 := (hjprops' k).2.1
      simp only [N] at h2 ⊢
      omega
  -- compactness
  let u : ℕ → I × I × ℝ × ℝ := fun k =>
    (segGridPoint (N k) (s k) (hsN k),
     segGridPoint (N k) (t k) (htN k),
     sc k * (i (ψ k) : ℝ),
     sc k * (i' (ψ k) : ℝ))
  let Kset : Set (I × I × ℝ × ℝ) :=
    (Set.univ : Set I) ×ˢ ((Set.univ : Set I) ×ˢ
      (Set.Icc (0 : ℝ) (h + 1) ×ˢ Set.Icc (0 : ℝ) (h + 1)))
  have hKset : IsCompact Kset :=
    isCompact_univ.prod (isCompact_univ.prod (isCompact_Icc.prod isCompact_Icc))
  have huK : ∀ᶠ k in atTop, u k ∈ Kset := by
    filter_upwards [hev] with k hk
    refine ⟨trivial, trivial, ⟨?_, hk.2.2.1⟩, ⟨?_, hk.2.2.2⟩⟩
    · exact mul_nonneg (le_of_lt (hsc_pos k)) (Nat.cast_nonneg _)
    · exact mul_nonneg (le_of_lt (hsc_pos k)) (Nat.cast_nonneg _)
  obtain ⟨⟨s₀, t₀, y, y'⟩, _, χ₂, hχ₂_strict, hχ₂_lim⟩ :=
    hKset.tendsto_subseq' huK.frequently
  have hu_s : Tendsto (fun k => segGridPoint (N (χ₂ k)) (s (χ₂ k)) (hsN (χ₂ k)))
      atTop (𝓝 s₀) := by
    have h := (continuous_fst.tendsto (s₀, t₀, y, y')).comp hχ₂_lim
    simpa [u, Function.comp_def] using h
  have hu_t : Tendsto (fun k => segGridPoint (N (χ₂ k)) (t (χ₂ k)) (htN (χ₂ k)))
      atTop (𝓝 t₀) := by
    have h := ((continuous_fst.comp continuous_snd).tendsto (s₀, t₀, y, y')).comp hχ₂_lim
    simpa [u, Function.comp_def] using h
  have hu_y : Tendsto (fun k => sc (χ₂ k) * (i (ψ (χ₂ k)) : ℝ)) atTop (𝓝 y) := by
    have h := (((continuous_fst.comp continuous_snd).comp continuous_snd).tendsto
      (s₀, t₀, y, y')).comp hχ₂_lim
    simpa [u, Function.comp_def] using h
  have hu_y' : Tendsto (fun k => sc (χ₂ k) * (i' (ψ (χ₂ k)) : ℝ)) atTop (𝓝 y') := by
    have h := (continuous_snd.comp (continuous_snd.comp continuous_snd)).tendsto
      (s₀, t₀, y, y') |>.comp hχ₂_lim
    simpa [u, Function.comp_def] using h
  have hs_div : Tendsto (fun k => (s (χ₂ k) : ℝ) / (N (χ₂ k) : ℝ)) atTop (𝓝 (s₀ : ℝ)) := by
    have h := tendsto_subtype_rng.mp hu_s
    refine h.congr' (Eventually.of_forall fun k => ?_)
    exact segGridPoint_coe (N (χ₂ k)) (s (χ₂ k)) (hsN (χ₂ k))
  have ht_div : Tendsto (fun k => (t (χ₂ k) : ℝ) / (N (χ₂ k) : ℝ)) atTop (𝓝 (t₀ : ℝ)) := by
    have h := tendsto_subtype_rng.mp hu_t
    refine h.congr' (Eventually.of_forall fun k => ?_)
    exact segGridPoint_coe (N (χ₂ k)) (t (χ₂ k)) (htN (χ₂ k))
  -- facts along the final subsequence
  let ψ₂ : ℕ → ℕ := fun k => ψ (χ₂ k)
  have hα₂ : Tendsto (fun k => (α (ψ₂ k) : ℝ) / (2 * φ (ψ₂ k) : ℕ)) atTop (𝓝 a) :=
    hα.comp hχ₂_strict.tendsto_atTop
  have hβ₂ : Tendsto (fun k => (β (ψ₂ k) : ℝ) / (2 * φ (ψ₂ k) : ℕ)) atTop (𝓝 b) :=
    hβ.comp hχ₂_strict.tendsto_atTop
  have hj₂ : Tendsto (fun k => (j' (χ₂ k) : ℝ) / (2 * φ (ψ₂ k) : ℕ)) atTop (𝓝 m) :=
    hjlim.comp hχ₂_strict.tendsto_atTop
  have hqz₂ : Tendsto (fun k => (T (ψ₂ k)).scaledLabels) atTop (𝓝 x.2.1) :=
    hqz.comp hχ₂_strict.tendsto_atTop
  have hqD₂ : Tendsto (fun k => (T (ψ₂ k)).scaledDist) atTop (𝓝 x.2.2) :=
    hqD.comp hχ₂_strict.tendsto_atTop
  have hRsc₂ : Tendsto (fun k => R (ψ₂ k) * sc (χ₂ k)) atTop (𝓝 1) :=
    hRsc.comp hχ₂_strict.tendsto_atTop
  have hsc₂_zero : Tendsto (fun k => sc (χ₂ k)) atTop (𝓝 0) :=
    hsc_zero.comp hχ₂_strict.tendsto_atTop
  have hsc₂_pos : ∀ k, 0 < sc (χ₂ k) := fun k => hsc_pos (χ₂ k)
  have hlabel₂ : Tendsto (fun k => distanceScale (φ (ψ₂ k)) *
      (((T (ψ₂ k)).1.contourLabels 0).getD (α (ψ₂ k)) 0 - μ (ψ₂ k) : ℝ))
      atTop (𝓝 (x.2.1 o)) := hlabel.comp hχ₂_strict.tendsto_atTop
  have hα₂N : ∀ k, α (ψ₂ k) ≤ N (χ₂ k) := fun k => hαN (χ₂ k)
  have hβ₂N : ∀ k, β (ψ₂ k) ≤ N (χ₂ k) := fun k => by
    have h1 := (hT (ψ₂ k)).right_le
    simp only [N, ψ₂] at h1 ⊢
    omega
  have hχ₂_id : ∀ k, k ≤ χ₂ k := fun k => hχ₂_strict.id_le k
  have hev₂ : ∀ᶠ k in atTop,
      i (ψ₂ k) ≤ μ (ψ₂ k) ∧ i' (ψ₂ k) ≤ μ (ψ₂ k) ∧
        sc (χ₂ k) * (i (ψ₂ k) : ℝ) ≤ h + 1 ∧ sc (χ₂ k) * (i' (ψ₂ k) : ℝ) ≤ h + 1 := by
    obtain ⟨K, hK⟩ := eventually_atTop.mp hev
    filter_upwards [eventually_ge_atTop K] with k hk
    exact hK (χ₂ k) (le_trans hk (hχ₂_id k))
  have hα₂' : Tendsto (fun k => (α (ψ₂ k) : ℝ) / (N (χ₂ k) : ℝ)) atTop (𝓝 (a : ℝ)) := by
    simpa [N, ψ₂] using hα₂
  have hβ₂' : Tendsto (fun k => (β (ψ₂ k) : ℝ) / (N (χ₂ k) : ℝ)) atTop (𝓝 (b : ℝ)) := by
    simpa [N, ψ₂] using hβ₂
  have hj₂' : Tendsto (fun k => (j' (χ₂ k) : ℝ) / (N (χ₂ k) : ℝ)) atTop (𝓝 (m : ℝ)) := by
    simpa [N, ψ₂] using hj₂
  have hgrids_lim : Tendsto (fun k => segGridPoint (N (χ₂ k)) (s (χ₂ k)) (hsN (χ₂ k)))
      atTop (𝓝 s₀) := hu_s
  have hgridt_lim : Tendsto (fun k => segGridPoint (N (χ₂ k)) (t (χ₂ k)) (htN (χ₂ k)))
      atTop (𝓝 t₀) := hu_t
  have label_eval_eq : ∀ (q : ℕ → ℕ) (hqN : ∀ k, q k ≤ N (χ₂ k)),
      (fun k => (T (ψ₂ k)).scaledLabels (segGridPoint (N (χ₂ k)) (q k) (hqN k))) =
        (fun k => sc (χ₂ k) * (((T (ψ₂ k)).1.contourLabels 0).getD (q k) 0 : ℝ)) := by
    intro q hqN
    funext k
    have h := scaledLabels_apply_grid (T (ψ₂ k)) (hqN k)
    simpa [sc, n, N, ψ₂] using h
  have label_lim : ∀ (q : ℕ → ℕ) (hqN : ∀ k, q k ≤ N (χ₂ k)) (u : I),
      Tendsto (fun k => (q k : ℝ) / (N (χ₂ k) : ℝ)) atTop (𝓝 (u : ℝ)) →
      Tendsto (fun k => sc (χ₂ k) * (((T (ψ₂ k)).1.contourLabels 0).getD (q k) 0 : ℝ))
        atTop (𝓝 (x.2.1 u)) := by
    intro q hqN u hqdiv
    have hgrid : Tendsto (fun k => segGridPoint (N (χ₂ k)) (q k) (hqN k)) atTop (𝓝 u) :=
      tendsto_segGridPoint_of_div (N := fun k => N (χ₂ k)) (r := q) (hr := hqN) (s := u) hqdiv
    have h := tendsto_eval_of_tendsto hqz₂ hgrid
    rwa [label_eval_eq q hqN] at h
  have hgridFloor_div : ∀ (u : I),
      Tendsto (fun k => (segGridFloor (N (χ₂ k)) u : ℝ) / (N (χ₂ k) : ℝ)) atTop (𝓝 (u : ℝ)) := by
    intro u
    have hN₂_top : Tendsto (fun k => N (χ₂ k)) atTop atTop :=
      hN_top.comp hχ₂_strict.tendsto_atTop
    have h := tendsto_segGridFloor hN₂_top u
    have h' := tendsto_subtype_rng.mp h
    simpa [segGridPoint_coe] using h'
  -- membership of s₀, t₀
  have hs_mem : s₀ ∈ Icc a b := by
    constructor
    · refine Subtype.coe_le_coe.mp (le_of_tendsto_of_tendsto hα₂' hs_div ?_)
      filter_upwards [hev₂] with k hk
      have hle : α (ψ₂ k) ≤ s (χ₂ k) := (hs_spec (χ₂ k) hk.1).1
      have hpos : (0 : ℝ) ≤ (N (χ₂ k) : ℝ) := by positivity
      have hleR : (α (ψ₂ k) : ℝ) ≤ (s (χ₂ k) : ℝ) := by exact_mod_cast hle
      exact div_le_div_of_nonneg_right hleR hpos
    · refine Subtype.coe_le_coe.mp (le_of_tendsto_of_tendsto hs_div hβ₂' ?_)
      filter_upwards [hev₂] with k hk
      have hle : s (χ₂ k) ≤ β (ψ₂ k) := (hs_spec (χ₂ k) hk.1).2.1
      have hpos : (0 : ℝ) ≤ (N (χ₂ k) : ℝ) := by positivity
      have hleR : (s (χ₂ k) : ℝ) ≤ (β (ψ₂ k) : ℝ) := by exact_mod_cast hle
      exact div_le_div_of_nonneg_right hleR hpos
  have ht_mem : t₀ ∈ Icc b m := by
    constructor
    · refine Subtype.coe_le_coe.mp (le_of_tendsto_of_tendsto hβ₂' ht_div ?_)
      filter_upwards [hev₂] with k hk
      have hle : β (ψ₂ k) ≤ t (χ₂ k) := (ht_spec (χ₂ k) hk.2.1).1
      have hpos : (0 : ℝ) ≤ (N (χ₂ k) : ℝ) := by positivity
      have hleR : (β (ψ₂ k) : ℝ) ≤ (t (χ₂ k) : ℝ) := by exact_mod_cast hle
      exact div_le_div_of_nonneg_right hleR hpos
    · refine Subtype.coe_le_coe.mp (le_of_tendsto_of_tendsto ht_div hj₂' ?_)
      filter_upwards [hev₂] with k hk
      have hle : t (χ₂ k) ≤ j' (χ₂ k) := (ht_spec (χ₂ k) hk.2.1).2.1
      have hpos : (0 : ℝ) ≤ (N (χ₂ k) : ℝ) := by positivity
      have hleR : (t (χ₂ k) : ℝ) ≤ (j' (χ₂ k) : ℝ) := by exact_mod_cast hle
      exact div_le_div_of_nonneg_right hleR hpos
  -- first hit from a
  have hs_first : IsFirstHitFrom x.2.1 a s₀ := by
    refine ⟨hs_mem.1, ?_⟩
    intro r hr
    by_cases hrs : r = s₀
    · rw [hrs]
    · have hr_lt : (r : ℝ) < (s₀ : ℝ) := by
        exact_mod_cast lt_of_le_of_ne hr.2 hrs
      by_cases hra : r = a
      · rw [hra]
        have hα_lim := label_lim (fun k => α (ψ₂ k)) hα₂N a hα₂'
        have hs_lim := label_lim (fun k => s (χ₂ k)) (fun k => hsN (χ₂ k)) s₀ hs_div
        refine le_of_tendsto_of_tendsto hs_lim hα_lim ?_
        filter_upwards [hev₂] with k hk
        have hspec := (hs_spec (χ₂ k) hk.1).2.2.2
        have hle : (((T (ψ₂ k)).1.contourLabels 0).getD (s (χ₂ k)) 0 : ℝ) ≤
            (((T (ψ₂ k)).1.contourLabels 0).getD (α (ψ₂ k)) 0 : ℝ) := by
          have hcast : (i (ψ₂ k) : ℤ) ≤ (μ (ψ₂ k) : ℤ) := by exact_mod_cast hk.1
          have hle' : ((T (ψ₂ k)).1.contourLabels 0).getD (s (χ₂ k)) 0 ≤
              ((T (ψ₂ k)).1.contourLabels 0).getD (α (ψ₂ k)) 0 := by
            simp only [L, ψ₂] at hspec hcast ⊢
            rw [hspec]
            omega
          exact_mod_cast hle'
        exact mul_le_mul_of_nonneg_left hle (le_of_lt (hsc₂_pos k))
      · have har : a < r := lt_of_le_of_ne hr.1 (Ne.symm hra)
        have hα_lt_r : ∀ᶠ k in atTop, (α (ψ₂ k) : ℝ) / (N (χ₂ k) : ℝ) < (r : ℝ) :=
          hα₂'.eventually_lt tendsto_const_nhds (by exact_mod_cast har)
        have hr_lt_s : ∀ᶠ k in atTop, (r : ℝ) < (s (χ₂ k) : ℝ) / (N (χ₂ k) : ℝ) :=
          tendsto_const_nhds.eventually_lt hs_div hr_lt
        have hα_le_p : ∀ᶠ k in atTop, α (ψ₂ k) ≤ segGridFloor (N (χ₂ k)) r := by
          filter_upwards [hα_lt_r] with k hk
          have hNpos_r : (0 : ℝ) < (N (χ₂ k) : ℝ) := by exact_mod_cast hN_pos (χ₂ k)
          have hmul : (α (ψ₂ k) : ℝ) < (N (χ₂ k) : ℝ) * (r : ℝ) := by
            have := (div_lt_iff₀ hNpos_r).mp hk
            simpa [mul_comm] using this
          exact Nat.le_floor (le_of_lt hmul)
        have h_p_lt_s : ∀ᶠ k in atTop, segGridFloor (N (χ₂ k)) r < s (χ₂ k) := by
          filter_upwards [hr_lt_s] with k hk
          have hNpos_r : (0 : ℝ) < (N (χ₂ k) : ℝ) := by exact_mod_cast hN_pos (χ₂ k)
          have hmul : (N (χ₂ k) : ℝ) * (r : ℝ) < (s (χ₂ k) : ℝ) := by
            have := (lt_div_iff₀ hNpos_r).mp hk
            simpa [mul_comm] using this
          have hp_le : ((segGridFloor (N (χ₂ k)) r : ℕ) : ℝ) ≤
              (N (χ₂ k) : ℝ) * (r : ℝ) :=
            Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) r.property.1)
          exact_mod_cast lt_of_le_of_lt hp_le hmul
        have h_s_lim := label_lim (fun k => s (χ₂ k)) (fun k => hsN (χ₂ k)) s₀ hs_div
        have h_r_lim := label_lim (fun k => segGridFloor (N (χ₂ k)) r)
          (fun k => segGridFloor_le _ _) r (hgridFloor_div r)
        refine le_of_tendsto_of_tendsto h_s_lim h_r_lim ?_
        filter_upwards [hα_le_p, h_p_lt_s, hev₂] with k h1 h2 hk
        have hlt := (hs_spec (χ₂ k) hk.1).2.2.1 (segGridFloor (N (χ₂ k)) r) h1 h2
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast (le_of_lt hlt)) (le_of_lt (hsc₂_pos k))
  -- first hit from b
  have ht_first : IsFirstHitFrom x.2.1 b t₀ := by
    refine ⟨ht_mem.1, ?_⟩
    intro r hr
    by_cases hrt : r = t₀
    · rw [hrt]
    · have hr_lt : (r : ℝ) < (t₀ : ℝ) := by
        exact_mod_cast lt_of_le_of_ne hr.2 hrt
      by_cases hrb : r = b
      · rw [hrb]
        have hβ_lim := label_lim (fun k => β (ψ₂ k)) hβ₂N b hβ₂'
        have ht_lim := label_lim (fun k => t (χ₂ k)) (fun k => htN (χ₂ k)) t₀ ht_div
        refine le_of_tendsto_of_tendsto ht_lim hβ_lim ?_
        filter_upwards [hev₂] with k hk
        have hspec := (ht_spec (χ₂ k) hk.2.1).2.2.2
        have hLβ : (((T (ψ₂ k)).1.contourLabels 0).getD (β (ψ₂ k)) 0 : ℝ) =
            (((T (ψ₂ k)).1.contourLabels 0).getD (α (ψ₂ k)) 0 : ℝ) := by
          exact_mod_cast IncrementTreeWithEdges.IsLowSegment.label_right_eq (hT (ψ₂ k))
        have hle : (((T (ψ₂ k)).1.contourLabels 0).getD (t (χ₂ k)) 0 : ℝ) ≤
            (((T (ψ₂ k)).1.contourLabels 0).getD (β (ψ₂ k)) 0 : ℝ) := by
          have hcast : (i' (ψ₂ k) : ℤ) ≤ (μ (ψ₂ k) : ℤ) := by exact_mod_cast hk.2.1
          have hle' : ((T (ψ₂ k)).1.contourLabels 0).getD (t (χ₂ k)) 0 ≤
              ((T (ψ₂ k)).1.contourLabels 0).getD (α (ψ₂ k)) 0 := by
            simp only [L, ψ₂] at hspec hcast ⊢
            rw [hspec]
            omega
          rw [hLβ]
          exact_mod_cast hle'
        exact mul_le_mul_of_nonneg_left hle (le_of_lt (hsc₂_pos k))
      · have hbr : b < r := lt_of_le_of_ne hr.1 (Ne.symm hrb)
        have hβ_lt_r : ∀ᶠ k in atTop, (β (ψ₂ k) : ℝ) / (N (χ₂ k) : ℝ) < (r : ℝ) :=
          hβ₂'.eventually_lt tendsto_const_nhds (by exact_mod_cast hbr)
        have hr_lt_t : ∀ᶠ k in atTop, (r : ℝ) < (t (χ₂ k) : ℝ) / (N (χ₂ k) : ℝ) :=
          tendsto_const_nhds.eventually_lt ht_div hr_lt
        have hβ_le_p : ∀ᶠ k in atTop, β (ψ₂ k) ≤ segGridFloor (N (χ₂ k)) r := by
          filter_upwards [hβ_lt_r] with k hk
          have hNpos_r : (0 : ℝ) < (N (χ₂ k) : ℝ) := by exact_mod_cast hN_pos (χ₂ k)
          have hmul : (β (ψ₂ k) : ℝ) < (N (χ₂ k) : ℝ) * (r : ℝ) := by
            have := (div_lt_iff₀ hNpos_r).mp hk
            simpa [mul_comm] using this
          exact Nat.le_floor (le_of_lt hmul)
        have h_p_lt_t : ∀ᶠ k in atTop, segGridFloor (N (χ₂ k)) r < t (χ₂ k) := by
          filter_upwards [hr_lt_t] with k hk
          have hNpos_r : (0 : ℝ) < (N (χ₂ k) : ℝ) := by exact_mod_cast hN_pos (χ₂ k)
          have hmul : (N (χ₂ k) : ℝ) * (r : ℝ) < (t (χ₂ k) : ℝ) := by
            have := (lt_div_iff₀ hNpos_r).mp hk
            simpa [mul_comm] using this
          have hp_le : ((segGridFloor (N (χ₂ k)) r : ℕ) : ℝ) ≤
              (N (χ₂ k) : ℝ) * (r : ℝ) :=
            Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) r.property.1)
          exact_mod_cast lt_of_le_of_lt hp_le hmul
        have h_t_lim := label_lim (fun k => t (χ₂ k)) (fun k => htN (χ₂ k)) t₀ ht_div
        have h_r_lim := label_lim (fun k => segGridFloor (N (χ₂ k)) r)
          (fun k => segGridFloor_le _ _) r (hgridFloor_div r)
        refine le_of_tendsto_of_tendsto h_t_lim h_r_lim ?_
        filter_upwards [hβ_le_p, h_p_lt_t, hev₂] with k h1 h2 hk
        have hlt := (ht_spec (χ₂ k) hk.2.1).2.2.1 (segGridFloor (N (χ₂ k)) r) h1 h2
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast (le_of_lt hlt)) (le_of_lt (hsc₂_pos k))
  -- limits of the rescaled labels
  have hy_le : y ≤ h := by
    have hupper_lim₂ : Tendsto (fun k => h * (R (ψ₂ k) * sc (χ₂ k)) + sc (χ₂ k))
        atTop (𝓝 h) := hupper_lim.comp hχ₂_strict.tendsto_atTop
    exact le_of_tendsto_of_tendsto hu_y hupper_lim₂
      (Eventually.of_forall fun k => hupper (χ₂ k))
  have hy'_le : y' ≤ h := by
    have hupper_lim₂ : Tendsto (fun k => h * (R (ψ₂ k) * sc (χ₂ k)) + sc (χ₂ k))
        atTop (𝓝 h) := hupper_lim.comp hχ₂_strict.tendsto_atTop
    exact le_of_tendsto_of_tendsto hu_y' hupper_lim₂
      (Eventually.of_forall fun k => hupper' (χ₂ k))
  have hz_s : x.2.1 s₀ = x.2.1 o + y := by
    have h_s_val := label_lim (fun k => s (χ₂ k)) (fun k => hsN (χ₂ k)) s₀ hs_div
    have h_sum : Tendsto (fun k => distanceScale (φ (ψ₂ k)) *
        (((T (ψ₂ k)).1.contourLabels 0).getD (α (ψ₂ k)) 0 - μ (ψ₂ k) : ℝ) +
        sc (χ₂ k) * (i (ψ₂ k) : ℝ)) atTop (𝓝 (x.2.1 o + y)) :=
      hlabel₂.add hu_y
    have h_eq : (fun k => sc (χ₂ k) *
        (((T (ψ₂ k)).1.contourLabels 0).getD (s (χ₂ k)) 0 : ℝ)) =ᶠ[atTop]
        (fun k => distanceScale (φ (ψ₂ k)) *
          (((T (ψ₂ k)).1.contourLabels 0).getD (α (ψ₂ k)) 0 - μ (ψ₂ k) : ℝ) +
          sc (χ₂ k) * (i (ψ₂ k) : ℝ)) := by
      filter_upwards [hev₂] with k hk
      have hspec := (hs_spec (χ₂ k) hk.1).2.2.2
      have hcast : (i (ψ₂ k) : ℤ) ≤ (μ (ψ₂ k) : ℤ) := by exact_mod_cast hk.1
      simp only [sc, n, ψ₂, L] at hspec ⊢
      rw [hspec]
      push_cast
      ring
    exact tendsto_nhds_unique h_s_val (h_sum.congr' h_eq.symm)
  have hz_t : x.2.1 t₀ = x.2.1 o + y' := by
    have h_t_val := label_lim (fun k => t (χ₂ k)) (fun k => htN (χ₂ k)) t₀ ht_div
    have h_sum : Tendsto (fun k => distanceScale (φ (ψ₂ k)) *
        (((T (ψ₂ k)).1.contourLabels 0).getD (α (ψ₂ k)) 0 - μ (ψ₂ k) : ℝ) +
        sc (χ₂ k) * (i' (ψ₂ k) : ℝ)) atTop (𝓝 (x.2.1 o + y')) :=
      hlabel₂.add hu_y'
    have h_eq : (fun k => sc (χ₂ k) *
        (((T (ψ₂ k)).1.contourLabels 0).getD (t (χ₂ k)) 0 : ℝ)) =ᶠ[atTop]
        (fun k => distanceScale (φ (ψ₂ k)) *
          (((T (ψ₂ k)).1.contourLabels 0).getD (α (ψ₂ k)) 0 - μ (ψ₂ k) : ℝ) +
          sc (χ₂ k) * (i' (ψ₂ k) : ℝ)) := by
      filter_upwards [hev₂] with k hk
      have hspec := (ht_spec (χ₂ k) hk.2.1).2.2.2
      have hcast : (i' (ψ₂ k) : ℤ) ≤ (μ (ψ₂ k) : ℤ) := by exact_mod_cast hk.2.1
      simp only [sc, n, ψ₂, L] at hspec ⊢
      rw [hspec]
      push_cast
      ring
    exact tendsto_nhds_unique h_t_val (h_sum.congr' h_eq.symm)
  -- limit of the rescaled tree distance between s and t
  have hmap_lim : Tendsto (fun k => sc (χ₂ k) *
      ((T (ψ₂ k)).1.mapDist (s (χ₂ k)) (t (χ₂ k)) : ℝ)) atTop (𝓝 (x.2.2 (s₀, t₀))) := by
    have hpair : Tendsto (fun k => (segGridPoint (N (χ₂ k)) (s (χ₂ k)) (hsN (χ₂ k)),
        segGridPoint (N (χ₂ k)) (t (χ₂ k)) (htN (χ₂ k)))) atTop (𝓝 (s₀, t₀)) :=
      hgrids_lim.prodMk_nhds hgridt_lim
    have h := tendsto_eval₂_of_tendsto hqD₂ hpair
    refine h.congr' (Eventually.of_forall fun k => ?_)
    have hsd := scaledDist_apply_grid (T (ψ₂ k)) (hsN (χ₂ k)) (htN (χ₂ k))
    simpa [sc, n, N, ψ₂] using hsd
  -- the mapDist bound
  have hmap_le : ∀ᶠ k in atTop,
      (T (ψ₂ k)).1.mapDist (s (χ₂ k)) (t (χ₂ k)) ≤ dcut (ψ₂ k) := by
    filter_upwards [hev₂] with k hk
    have hn2 : 0 < φ (ψ₂ k) := by simpa [n, ψ₂] using hn_pos (χ₂ k)
    have htN' : t (χ₂ k) ≤ 2 * φ (ψ₂ k) := by
      have h1 := (ht_spec (χ₂ k) hk.2.1).2.1
      have h2 := (hjprops (χ₁ (χ₂ k))).2.1
      simp only [j', ψ, ψ₂] at h1 h2 ⊢
      omega
    exact mapDist_le_cutGraph_aux hn2 (T (ψ₂ k)) (hT (ψ₂ k))
      (i := i (ψ₂ k)) (i' := i' (ψ₂ k)) (s := s (χ₂ k)) (t := t (χ₂ k))
      hk.1 hk.2.1 (hs_spec (χ₂ k) hk.1).1 (hs_spec (χ₂ k) hk.1).2.1
      (hs_spec (χ₂ k) hk.1).2.2.1 (hs_spec (χ₂ k) hk.1).2.2.2
      (ht_spec (χ₂ k) hk.2.1).1 htN'
      (ht_spec (χ₂ k) hk.2.1).2.2.1 (ht_spec (χ₂ k) hk.2.1).2.2.2
  -- conclude the two bounds
  have h_le_s : x.2.1 s₀ ≤ x.2.1 o + h := by
    rw [hz_s]
    linarith
  have h_le_t : x.2.1 t₀ ≤ x.2.1 o + h := by
    rw [hz_t]
    linarith
  have hRsc₂_lim : Tendsto (fun k => R (ψ₂ k) * sc (χ₂ k)) atTop (𝓝 1) := hRsc₂
  have hη_bound : η ≤ y' → η ≤ y → True := fun _ _ => trivial
  have h_disj : (x.2.1 o + η ≤ x.2.1 t₀ ∧ x.2.1 t₀ + x.2.2 (s₀, t₀) ≤ x.2.1 s₀ + r) ∨
      (x.2.1 o + η ≤ x.2.1 s₀ ∧ x.2.1 s₀ + x.2.2 (s₀, t₀) ≤ x.2.1 t₀ + r) := by
    cases hbranch with
    | inl hP =>
      left
      have hPk : ∀ k, P (χ₁ (χ₂ k)) := fun k => hP (χ₂ k)
      -- η ≤ y'
      have hη_le_y' : η ≤ y' := by
        have hLHS : Tendsto (fun k => η * (R (ψ₂ k) * sc (χ₂ k))) atTop (𝓝 η) := by
          have := hRsc₂_lim.const_mul η
          simpa using this
        have hRHS : Tendsto (fun k => sc (χ₂ k) * (i' (ψ₂ k) : ℝ) + sc (χ₂ k))
            atTop (𝓝 (y' + 0)) := hu_y'.add hsc₂_zero
        refine le_of_tendsto_of_tendsto hLHS (by simpa using hRHS) ?_
        filter_upwards [hev₂] with k hk
        have hp := (hPk k).1
        simp only [ψ, ψ₂] at hp ⊢
        have hmul : sc (χ₂ k) * (η * R (ψ₂ k)) ≤ sc (χ₂ k) * ((i' (ψ₂ k) : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hp (le_of_lt (hsc₂_pos k))
        calc η * (R (ψ₂ k) * sc (χ₂ k)) = sc (χ₂ k) * (η * R (ψ₂ k)) := by ring
          _ ≤ sc (χ₂ k) * ((i' (ψ₂ k) : ℝ) + 1) := hmul
          _ = sc (χ₂ k) * (i' (ψ₂ k) : ℝ) + sc (χ₂ k) := by ring
      -- y' + D ≤ y + r
      have hineq : y' + x.2.2 (s₀, t₀) ≤ y + r := by
        have hLHS : Tendsto (fun k => sc (χ₂ k) * (i' (ψ₂ k) : ℝ) +
            sc (χ₂ k) * ((T (ψ₂ k)).1.mapDist (s (χ₂ k)) (t (χ₂ k)) : ℝ))
            atTop (𝓝 (y' + x.2.2 (s₀, t₀))) := hu_y'.add hmap_lim
        have hRHS : Tendsto (fun k => sc (χ₂ k) * (i (ψ₂ k) : ℝ) +
            r * (R (ψ₂ k) * sc (χ₂ k)) + sc (χ₂ k)) atTop (𝓝 (y + r)) := by
          have h1 := (hu_y).add (hRsc₂_lim.const_mul r)
          have h2 := h1.add hsc₂_zero
          simpa [add_assoc, mul_comm, mul_left_comm, mul_assoc] using h2
        refine le_of_tendsto_of_tendsto hLHS hRHS ?_
        filter_upwards [hev₂, hmap_le] with k hk hmapk
        have hp := (hPk k).2
        simp only [ψ, ψ₂] at ⊢
        have hmapk' : ((T (ψ₂ k)).1.mapDist (s (χ₂ k)) (t (χ₂ k)) : ℝ) ≤
            (dcut (ψ₂ k) : ℝ) := by exact_mod_cast hmapk
        have hineq_k : (i' (ψ₂ k) : ℝ) +
            ((T (ψ₂ k)).1.mapDist (s (χ₂ k)) (t (χ₂ k)) : ℝ) ≤
            i (ψ₂ k) + r * R (ψ₂ k) + 1 := by
          have h1 := hp
          linarith
        have hmul := mul_le_mul_of_nonneg_left hineq_k (le_of_lt (hsc₂_pos k))
        calc sc (χ₂ k) * (i' (ψ₂ k) : ℝ) +
              sc (χ₂ k) * ((T (ψ₂ k)).1.mapDist (s (χ₂ k)) (t (χ₂ k)) : ℝ)
            = sc (χ₂ k) * ((i' (ψ₂ k) : ℝ) +
                ((T (ψ₂ k)).1.mapDist (s (χ₂ k)) (t (χ₂ k)) : ℝ)) := by ring
          _ ≤ sc (χ₂ k) * (i (ψ₂ k) + r * R (ψ₂ k) + 1) := hmul
          _ = sc (χ₂ k) * (i (ψ₂ k) : ℝ) +
              r * (R (ψ₂ k) * sc (χ₂ k)) + sc (χ₂ k) := by ring
      constructor
      · rw [hz_t]
        linarith
      · rw [hz_s, hz_t]
        linarith
    | inr hQ =>
      right
      have hQk : ∀ k, Q (χ₁ (χ₂ k)) := fun k => hQ (χ₂ k)
      have hη_le_y : η ≤ y := by
        have hLHS : Tendsto (fun k => η * (R (ψ₂ k) * sc (χ₂ k))) atTop (𝓝 η) := by
          have := hRsc₂_lim.const_mul η
          simpa using this
        have hRHS : Tendsto (fun k => sc (χ₂ k) * (i (ψ₂ k) : ℝ) + sc (χ₂ k))
            atTop (𝓝 (y + 0)) := hu_y.add hsc₂_zero
        refine le_of_tendsto_of_tendsto hLHS (by simpa using hRHS) ?_
        filter_upwards [hev₂] with k hk
        have hp := (hQk k).1
        simp only [ψ, ψ₂] at hp ⊢
        have hmul : sc (χ₂ k) * (η * R (ψ₂ k)) ≤ sc (χ₂ k) * ((i (ψ₂ k) : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hp (le_of_lt (hsc₂_pos k))
        calc η * (R (ψ₂ k) * sc (χ₂ k)) = sc (χ₂ k) * (η * R (ψ₂ k)) := by ring
          _ ≤ sc (χ₂ k) * ((i (ψ₂ k) : ℝ) + 1) := hmul
          _ = sc (χ₂ k) * (i (ψ₂ k) : ℝ) + sc (χ₂ k) := by ring
      have hineq : y + x.2.2 (s₀, t₀) ≤ y' + r := by
        have hLHS : Tendsto (fun k => sc (χ₂ k) * (i (ψ₂ k) : ℝ) +
            sc (χ₂ k) * ((T (ψ₂ k)).1.mapDist (s (χ₂ k)) (t (χ₂ k)) : ℝ))
            atTop (𝓝 (y + x.2.2 (s₀, t₀))) := hu_y.add hmap_lim
        have hRHS : Tendsto (fun k => sc (χ₂ k) * (i' (ψ₂ k) : ℝ) +
            r * (R (ψ₂ k) * sc (χ₂ k)) + sc (χ₂ k)) atTop (𝓝 (y' + r)) := by
          have h1 := (hu_y').add (hRsc₂_lim.const_mul r)
          have h2 := h1.add hsc₂_zero
          simpa [add_assoc, mul_comm, mul_left_comm, mul_assoc] using h2
        refine le_of_tendsto_of_tendsto hLHS hRHS ?_
        filter_upwards [hev₂, hmap_le] with k hk hmapk
        have hp := (hQk k).2
        simp only [ψ, ψ₂] at ⊢
        have hmapk' : ((T (ψ₂ k)).1.mapDist (s (χ₂ k)) (t (χ₂ k)) : ℝ) ≤
            (dcut (ψ₂ k) : ℝ) := by exact_mod_cast hmapk
        have hineq_k : (i (ψ₂ k) : ℝ) +
            ((T (ψ₂ k)).1.mapDist (s (χ₂ k)) (t (χ₂ k)) : ℝ) ≤
            i' (ψ₂ k) + r * R (ψ₂ k) + 1 := by
          have h1 := hp
          linarith
        have hmul := mul_le_mul_of_nonneg_left hineq_k (le_of_lt (hsc₂_pos k))
        calc sc (χ₂ k) * (i (ψ₂ k) : ℝ) +
              sc (χ₂ k) * ((T (ψ₂ k)).1.mapDist (s (χ₂ k)) (t (χ₂ k)) : ℝ)
            = sc (χ₂ k) * ((i (ψ₂ k) : ℝ) +
                ((T (ψ₂ k)).1.mapDist (s (χ₂ k)) (t (χ₂ k)) : ℝ)) := by ring
          _ ≤ sc (χ₂ k) * (i' (ψ₂ k) + r * R (ψ₂ k) + 1) := hmul
          _ = sc (χ₂ k) * (i' (ψ₂ k) : ℝ) +
              r * (R (ψ₂ k) * sc (χ₂ k)) + sc (χ₂ k) := by ring
      constructor
      · rw [hz_s]
        linarith
      · rw [hz_s, hz_t]
        linarith
  refine ⟨a, b, o, m, hblock, s₀, hs_mem, t₀, ht_mem, hs_first, ht_first, h_le_s, h_le_t, h_disj⟩

end BrownianMap

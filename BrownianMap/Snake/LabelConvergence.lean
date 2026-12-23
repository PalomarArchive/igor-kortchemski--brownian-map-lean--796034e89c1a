/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Snake.ScaledCode
public import BrownianMap.Quadrangulations.ConditionalLabels
public import BrownianMap.Snake.ContourMoments
public import BrownianMap.Probability.GridMoments
public import BrownianMap.Probability.Kolmogorov
public import BGW.ContinuumTrees.Coding
public import BGW.ContinuumTrees.StandardBrownianExcursion
public import BGW.StableTrees.ExactContourMirror
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Labels of uniform trees along the contour

We prove uniform moment bounds for the rescaled label increments of uniform trees, tightness of the
laws of their rescaled codes, and convergence of the labels at finitely many times jointly with the
rescaled contour.
-/

@[expose] public section

open MeasureTheory Filter Topology BGW BGW.ContinuumTrees
open scoped unitInterval ENNReal NNReal BoundedContinuousFunction

namespace BrownianMap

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

private lemma interpolate_gridAffine (N : ℕ) (a : ℕ → ℝ) :
    IsGridAffine N (interpolate N a) := by
  intro i hi x y s hx hy hxs hsy
  have hN0 : N ≠ 0 := by
    intro h
    rw [h] at hy
    simp only [Nat.cast_zero, zero_mul] at hy
    exact (ne_of_gt (by positivity : (0 : ℝ) < (i : ℝ) + 1)) hy.symm
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
  have hxN : (N : ℝ) * (x : ℝ) = i := hx
  have hyN : (N : ℝ) * (y : ℝ) = i + 1 := hy
  let z : ℝ := (N : ℝ) * (s : ℝ) - i
  have hz0 : 0 ≤ z := by
    dsimp [z]
    rw [← hxN]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast hxs) hNpos.le)
  have hz1 : z ≤ 1 := by
    have hle := mul_le_mul_of_nonneg_left (by exact_mod_cast hsy) hNpos.le
    rw [hyN] at hle
    dsimp [z]
    linarith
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
          dsimp [z]; push_cast; ring
        rw [hz', tent_eq_one_add_of_mem (by linarith) (by linarith)]
        simp only [hki, ↓reduceIte]
        ring
      · have hzs : (N : ℝ) * (s : ℝ) = z + i := by
          dsimp [z]; ring
        have hzero : tent ((N : ℝ) * (s : ℝ) - k) = 0 := by
          by_cases hlt : k < i
          · apply tent_eq_zero_of_one_le
            have hki_ge : (k : ℝ) + 1 ≤ i := by exact_mod_cast (Nat.succ_le_of_lt hlt)
            rw [hzs]
            linarith
          · have hgt : i + 1 < k := by
              have : i ≤ k := le_of_not_gt hlt
              omega
            apply tent_eq_zero_of_le_neg_one
            have hik : (i : ℝ) + 2 ≤ k := by exact_mod_cast (Nat.succ_le_of_lt hgt)
            rw [hzs]
            have hz0' := hz0
            linarith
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
    _ = interpolate N a x + (N : ℝ) * ((s : ℝ) - (x : ℝ)) *
          (interpolate N a y - interpolate N a x) := by
        have hile : i ≤ N := by omega
        have hi1le : i + 1 ≤ N := by omega
        have hyi : (N : ℝ) * (y : ℝ) = ((i + 1 : ℕ) : ℝ) := by
          push_cast
          exact hy
        rw [interpolate_apply_of_eq a hile hx, interpolate_apply_of_eq a hi1le hyi]
        have hxs' : (N : ℝ) * ((s : ℝ) - (x : ℝ)) = z := by
          dsimp [z]; rw [mul_sub, hxN]
        rw [hxs']
        ring

private lemma gridAffine_smul {N : ℕ} {f : C(I, ℝ)} (h : IsGridAffine N f) (c : ℝ) :
    IsGridAffine N (c • f) := by
  intro i hi a b s ha hb has hsb
  have hf := h i hi a b s ha hb has hsb
  simp only [ContinuousMap.smul_apply, smul_eq_mul]
  rw [hf]
  ring

private lemma scaledContour_gridAffine {n : ℕ} (T : IncrementTreeWithEdges n) :
    IsGridAffine (2 * n) T.scaledContour := by
  have h : T.scaledContour = (√(2 * n))⁻¹ • interpolate (2 * n)
      (fun i => ((T.1.contourHeights 0).getD i 0 : ℝ)) := by
    rw [IncrementTreeWithEdges.scaledContour, IncrementTreeWithEdges.contourFunction_plane]
  rw [h]
  exact gridAffine_smul (interpolate_gridAffine (2 * n) _) _

private lemma scaledLabels_gridAffine {n : ℕ} (T : IncrementTreeWithEdges n) :
    IsGridAffine (2 * n) T.scaledLabels := by
  rw [IncrementTreeWithEdges.scaledLabels]
  exact gridAffine_smul (interpolate_gridAffine (2 * n) _) _

private lemma lintegral_uniformLaw_map_plane (n : ℕ) (F : PlaneTreeWithEdges n → ℝ≥0∞) :
    ∫⁻ T : IncrementTreeWithEdges n,
        F ⟨T.1.plane, by rw [IncrementTree.size_plane, T.2]⟩
      ∂(uniformLaw (IncrementTreeWithEdges n) : Measure _) =
    ∫⁻ t : PlaneTreeWithEdges n, F t
      ∂(uniformLaw (PlaneTreeWithEdges n) : Measure _) := by
  let g : IncrementTreeWithEdges n → PlaneTreeWithEdges n :=
    fun T => ⟨T.1.plane, by rw [IncrementTree.size_plane, T.2]⟩
  have hF : Measurable F := Measurable.of_discrete
  have hg : Measurable g := Measurable.of_discrete
  calc
    ∫⁻ T : IncrementTreeWithEdges n, F (g T)
        ∂(uniformLaw (IncrementTreeWithEdges n) : Measure _)
        = ∫⁻ t : PlaneTreeWithEdges n, F t
            ∂((uniformLaw (IncrementTreeWithEdges n) : Measure _).map g) :=
          (lintegral_map hF hg).symm
    _ = ∫⁻ t : PlaneTreeWithEdges n, F t
          ∂(uniformLaw (PlaneTreeWithEdges n) : Measure _) := by
        change ∫⁻ t : PlaneTreeWithEdges n, F t
          ∂(((uniformLaw (IncrementTreeWithEdges n)).map g :
            ProbabilityMeasure (PlaneTreeWithEdges n)) : Measure _) = _
        rw [IncrementTree.uniformLaw_map_plane n]

private lemma exists_lintegral_scaledContour_increment_le (m : ℕ) :
    ∃ K : ℝ≥0, ∀ (n : ℕ) (s u : I),
      ∫⁻ T : IncrementTreeWithEdges n,
          edist (T.scaledContour s) (T.scaledContour u) ^ (2 * m : ℝ)
        ∂(uniformLaw (IncrementTreeWithEdges n) : Measure _) ≤
        K * edist s u ^ (m : ℝ) := by
  obtain ⟨K, hK⟩ := exists_lintegral_scaledContour_le m
  refine ⟨K, ?_⟩
  intro n s u
  let F : PlaneTreeWithEdges n → ℝ≥0∞ := fun t =>
    edist (scaledContour n t s) (scaledContour n t u) ^ (2 * m : ℝ)
  have h := hK n s u
  have htransfer := lintegral_uniformLaw_map_plane n F
  have hfun : ∀ T : IncrementTreeWithEdges n,
      edist (T.scaledContour s) (T.scaledContour u) ^ (2 * m : ℝ) =
        F ⟨T.1.plane, by rw [IncrementTree.size_plane, T.2]⟩ := by
    intro T
    rfl
  rw [lintegral_congr fun T => hfun T, htransfer]
  exact h

private lemma exists_lintegral_holder_scaledContour_increment_le {p β : ℝ} (hp : 0 < p)
    (hβ : 0 < β) (hβ' : β < 1 / 2) :
    ∃ c : ℝ≥0, ∀ n : ℕ,
      ∫⁻ T : IncrementTreeWithEdges n, (⨆ (s : I) (u : I),
          edist (T.scaledContour s) (T.scaledContour u) ^ p / edist s u ^ (β * p))
        ∂(uniformLaw (IncrementTreeWithEdges n) : Measure _) ≤ c := by
  obtain ⟨c, hc⟩ := exists_lintegral_holder_scaledContour_le hp hβ hβ'
  refine ⟨c, ?_⟩
  intro n
  let F : PlaneTreeWithEdges n → ℝ≥0∞ := fun t =>
    ⨆ (s : I) (u : I),
      edist (scaledContour n t s) (scaledContour n t u) ^ p / edist s u ^ (β * p)
  have h := hc n
  have htransfer := lintegral_uniformLaw_map_plane n F
  have hfun : ∀ T : IncrementTreeWithEdges n,
      (⨆ (s : I) (u : I),
          edist (T.scaledContour s) (T.scaledContour u) ^ p / edist s u ^ (β * p)) =
        F ⟨T.1.plane, by rw [IncrementTree.size_plane, T.2]⟩ := by
    intro T
    rfl
  rw [lintegral_congr fun T => hfun T, htransfer]
  exact h

private lemma getD_contourHeights_zero_local (T : IncrementTree) :
    (T.contourHeights 0).getD 0 0 = 0 := by
  cases T <;> simp [IncrementTree.contourHeights]

private lemma minHeight_le_getD_local (T : IncrementTree) {i j k : ℕ}
    (hk : k ∈ Finset.uIcc i j) :
    IncrementTree.minHeight T i j ≤ (T.contourHeights 0).getD k 0 :=
  Finset.inf'_le _ hk

private lemma exists_minHeight_eq_local (T : IncrementTree) (i j : ℕ) :
    ∃ k ∈ Finset.uIcc i j, IncrementTree.minHeight T i j = (T.contourHeights 0).getD k 0 := by
  obtain ⟨k, hk, hle⟩ :=
    (Finset.inf'_le_iff (f := fun k => (T.contourHeights 0).getD k 0)
      (Finset.nonempty_uIcc (a := i) (b := j))).1 le_rfl
  exact ⟨k, hk, le_antisymm (minHeight_le_getD_local T hk) hle⟩

private noncomputable def gridTime (N : ℕ) (hN : 0 < N) (i : ℕ) (hi : i ≤ N) : I :=
  ⟨(i : ℝ) / (N : ℝ), by
    constructor
    · exact div_nonneg (Nat.cast_nonneg i) (Nat.cast_nonneg N)
    · rw [div_le_one (by exact_mod_cast hN)]
      exact_mod_cast hi⟩

private lemma gridTime_coe (N : ℕ) (hN : 0 < N) (i : ℕ) (hi : i ≤ N) :
    (gridTime N hN i hi : ℝ) = (i : ℝ) / (N : ℝ) := rfl

private lemma mul_gridTime (N : ℕ) (hN : 0 < N) (i : ℕ) (hi : i ≤ N) :
    ((N : ℕ) : ℝ) * (gridTime N hN i hi : ℝ) = i := by
  rw [gridTime_coe]
  have hNreal : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp [hNreal]

private lemma gridTime_mono (N : ℕ) (hN : 0 < N) {i j : ℕ} (hi : i ≤ N) (hj : j ≤ N)
    (hij : i ≤ j) : gridTime N hN i hi ≤ gridTime N hN j hj := by
  change (i : ℝ) / (N : ℝ) ≤ (j : ℝ) / (N : ℝ)
  exact div_le_div_of_nonneg_right (by exact_mod_cast hij) (Nat.cast_nonneg N)

private lemma mem_uIcc_nat_iff_local (i j k : ℕ) :
    k ∈ Finset.uIcc i j ↔ (i ≤ k ∧ k ≤ j) ∨ (j ≤ k ∧ k ≤ i) := by
  simp only [Finset.mem_uIcc, Nat.min_def, Nat.max_def]
  split_ifs <;> omega

private lemma intervalMin_scaledContour_le_minHeight {n : ℕ}
    (T : IncrementTreeWithEdges n) {hn : 1 ≤ n}
    {a b : I} {i j : ℕ} (hi : i ≤ 2 * n) (hj : j ≤ 2 * n)
    (ha : (((2 * n : ℕ) : ℝ)) * (a : ℝ) = i)
    (hb : (((2 * n : ℕ) : ℝ)) * (b : ℝ) = j) (hij : i ≤ j) :
    Coding.intervalMin T.scaledContour a b ≤
      (√(2 * (n : ℝ)))⁻¹ * (IncrementTree.minHeight T.1 i j : ℝ) := by
  let N : ℕ := 2 * n
  have hN : 0 < N := by omega
  obtain ⟨k, hk_mem, hk_min⟩ := exists_minHeight_eq_local T.1 i j
  have hk_iff := (mem_uIcc_nat_iff_local i j k).mp hk_mem
  have hik : i ≤ k := by rcases hk_iff with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hkj : k ≤ j := by rcases hk_iff with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hk_le_N : k ≤ N := le_trans hkj (by exact_mod_cast hj)
  let a' : I := gridTime N hN i (by exact_mod_cast hi)
  let b' : I := gridTime N hN j (by exact_mod_cast hj)
  let r : I := gridTime N hN k hk_le_N
  have hNreal : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hNa : (N : ℝ) * (a : ℝ) = (i : ℝ) := by simpa [N] using ha
  have hNb : (N : ℝ) * (b : ℝ) = (j : ℝ) := by simpa [N] using hb
  have ha' : a = a' := by
    apply Subtype.ext
    rw [gridTime_coe]
    exact (eq_div_iff hNreal).2 (by rwa [mul_comm] at hNa)
  have hb' : b = b' := by
    apply Subtype.ext
    rw [gridTime_coe]
    exact (eq_div_iff hNreal).2 (by rwa [mul_comm] at hNb)
  have hr_mem : r ∈ Set.uIcc a b := by
    rw [ha', hb']
    have hle1 : a' ≤ r := by
      dsimp [a', r]
      exact gridTime_mono N hN (by exact_mod_cast hi) hk_le_N hik
    have hle2 : r ≤ b' := by
      dsimp [b', r]
      exact gridTime_mono N hN hk_le_N (by exact_mod_cast hj) hkj
    exact Set.mem_uIcc_of_le hle1 hle2
  have hle := Coding.intervalMin_le T.scaledContour a b hr_mem
  have hrval : T.scaledContour r =
      (√(2 * (n : ℝ)))⁻¹ * (IncrementTree.minHeight T.1 i j : ℝ) := by
    have hs : (((2 * n : ℕ) : ℝ)) * (r : ℝ) = k := by
      simpa [N] using mul_gridTime N hN k hk_le_N
    rw [IncrementTreeWithEdges.scaledContour_apply_of_eq T (i := k)
      (by simpa [N] using hk_le_N) hs]
    rw [← hk_min]
  rwa [hrval] at hle

private lemma cornerDist_cast (T : IncrementTree) (i j : ℕ) :
    (IncrementTree.cornerDist T i j : ℝ) =
      ((T.contourHeights 0).getD i 0 : ℝ) + ((T.contourHeights 0).getD j 0 : ℝ) -
        2 * (IncrementTree.minHeight T i j : ℝ) := by
  have h1 := minHeight_le_getD_local T (i := i) (j := j) (k := i) (by simp [Finset.mem_uIcc])
  have h2 := minHeight_le_getD_local T (i := i) (j := j) (k := j) (by simp [Finset.mem_uIcc])
  have hle : 2 * IncrementTree.minHeight T i j ≤
      (T.contourHeights 0).getD i 0 + (T.contourHeights 0).getD j 0 := by omega
  rw [IncrementTree.cornerDist, Nat.cast_sub hle]
  push_cast
  ring

private lemma edist_eq_ofReal_sub_of_le {a b : I} (hab : a ≤ b) :
    edist a b = ENNReal.ofReal ((b : ℝ) - (a : ℝ)) := by
  rw [edist_dist, Subtype.dist_eq, Real.dist_eq,
    abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hab))]
  rw [neg_sub]

private lemma edist_le_edist_of_le {a b r : I} (har : a ≤ r) (hrb : r ≤ b) :
    edist a r ≤ edist a b := by
  rw [edist_eq_ofReal_sub_of_le har, edist_eq_ofReal_sub_of_le (har.trans hrb)]
  apply ENNReal.ofReal_le_ofReal
  have har' : (a : ℝ) ≤ (r : ℝ) := by exact_mod_cast har
  have hrb' : (r : ℝ) ≤ (b : ℝ) := by exact_mod_cast hrb
  linarith

private lemma edist_right_le_edist_of_le {a b r : I} (har : a ≤ r) (hrb : r ≤ b) :
    edist b r ≤ edist a b := by
  rw [edist_comm b r, edist_eq_ofReal_sub_of_le hrb,
    edist_eq_ofReal_sub_of_le (har.trans hrb)]
  apply ENNReal.ofReal_le_ofReal
  have har' : (a : ℝ) ≤ (r : ℝ) := by exact_mod_cast har
  have hrb' : (r : ℝ) ≤ (b : ℝ) := by exact_mod_cast hrb
  linarith

private lemma cornerDist_le_sqrt_codingDist {n : ℕ} (T : IncrementTreeWithEdges n) {hn : 1 ≤ n}
    {a b : I} {i j : ℕ} (hi : i ≤ 2 * n) (hj : j ≤ 2 * n)
    (ha : (((2 * n : ℕ) : ℝ)) * (a : ℝ) = i)
    (hb : (((2 * n : ℕ) : ℝ)) * (b : ℝ) = j) (hij : i ≤ j) :
    (IncrementTree.cornerDist T.1 i j : ℝ) ≤
      √(2 * (n : ℝ)) * Coding.codingDist T.scaledContour a b := by
  have hspos : 0 < √(2 * (n : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have hsne : √(2 * (n : ℝ)) ≠ 0 := hspos.ne'
  have hmin := intervalMin_scaledContour_le_minHeight T (hn := hn) (i := i) (j := j) hi hj ha hb hij
  have ha_val := IncrementTreeWithEdges.scaledContour_apply_of_eq T (i := i) hi ha
  have hb_val := IncrementTreeWithEdges.scaledContour_apply_of_eq T (i := j) hj hb
  have hcorner := cornerDist_cast T.1 i j
  rw [Coding.codingDist]
  have hfac : √(2 * (n : ℝ)) * (T.scaledContour a + T.scaledContour b -
      2 * Coding.intervalMin T.scaledContour a b) =
      (√(2 * (n : ℝ)) * T.scaledContour a + √(2 * (n : ℝ)) * T.scaledContour b -
        2 * (√(2 * (n : ℝ)) * Coding.intervalMin T.scaledContour a b)) := by ring
  rw [hfac, ha_val, hb_val]
  have hsa : √(2 * (n : ℝ)) * ((√(2 * (n : ℝ)))⁻¹ *
      ((T.1.contourHeights 0).getD i 0 : ℝ)) =
      ((T.1.contourHeights 0).getD i 0 : ℝ) := by
    rw [← mul_assoc, mul_inv_cancel₀ hsne, one_mul]
  have hsb : √(2 * (n : ℝ)) * ((√(2 * (n : ℝ)))⁻¹ *
      ((T.1.contourHeights 0).getD j 0 : ℝ)) =
      ((T.1.contourHeights 0).getD j 0 : ℝ) := by
    rw [← mul_assoc, mul_inv_cancel₀ hsne, one_mul]
  rw [hsa, hsb]
  have hmul : √(2 * (n : ℝ)) * Coding.intervalMin T.scaledContour a b ≤
      (IncrementTree.minHeight T.1 i j : ℝ) := by
    calc √(2 * (n : ℝ)) * Coding.intervalMin T.scaledContour a b
        ≤ √(2 * (n : ℝ)) * ((√(2 * (n : ℝ)))⁻¹ *
            (IncrementTree.minHeight T.1 i j : ℝ)) :=
          mul_le_mul_of_nonneg_left hmin hspos.le
      _ = (IncrementTree.minHeight T.1 i j : ℝ) := by
          rw [← mul_assoc, mul_inv_cancel₀ hsne, one_mul]
  rw [hcorner]
  linarith

private lemma edist_rpow_le_holder_sup {e : C(I, ℝ)} {x y : I} {p q : ℝ}
    (hp : 0 < p) (hq : 0 ≤ q) :
    edist (e x) (e y) ^ p ≤
      (⨆ (x : I) (y : I), edist (e x) (e y) ^ p / edist x y ^ q) * edist x y ^ q := by
  let S : ℝ≥0∞ := ⨆ (x : I) (y : I), edist (e x) (e y) ^ p / edist x y ^ q
  by_cases hxy : x = y
  · subst hxy
    rw [edist_self, ENNReal.zero_rpow_of_pos hp]
    exact bot_le
  · have hpos : 0 < edist x y := edist_pos.mpr hxy
    have hne0 : edist x y ≠ 0 := hpos.ne'
    have hnetop : edist x y ≠ ⊤ := by
      rw [edist_dist]
      exact ENNReal.ofReal_ne_top
    have hden0 : edist x y ^ q ≠ 0 := by
      exact (ENNReal.rpow_pos hpos hnetop).ne'
    have hdentop : edist x y ^ q ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hq hnetop
    have hle : edist (e x) (e y) ^ p / edist x y ^ q ≤ S :=
      le_iSup₂ (f := fun x y : I => edist (e x) (e y) ^ p / edist x y ^ q) x y
    have hmul := (ENNReal.div_le_iff_le_mul (Or.inl hden0) (Or.inl hdentop)).mp hle
    simpa [mul_comm] using hmul

private lemma cornerDist_pow_le_holder_sup {n : ℕ} (T : IncrementTreeWithEdges n) {hn : 1 ≤ n}
    {a b : I} {i j : ℕ} (hi : i ≤ 2 * n) (hj : j ≤ 2 * n)
    (ha : (((2 * n : ℕ) : ℝ)) * (a : ℝ) = i)
    (hb : (((2 * n : ℕ) : ℝ)) * (b : ℝ) = j) (hij : i ≤ j) :
    ENNReal.ofReal ((IncrementTree.cornerDist T.1 i j : ℝ) ^ (6 : ℝ)) ≤
      (ENNReal.ofReal (√(2 * (n : ℝ))) ^ (6 : ℝ)) *
        (2 : ℝ≥0∞) ^ (6 : ℝ) * 2 *
        (⨆ (x : I) (y : I), edist (T.scaledContour x) (T.scaledContour y) ^ (6 : ℝ) /
          edist x y ^ (2 : ℝ)) *
        edist a b ^ (2 : ℝ) := by
  let e : C(I, ℝ) := T.scaledContour
  let S : ℝ≥0∞ := ⨆ (x : I) (y : I),
    edist (e x) (e y) ^ (6 : ℝ) / edist x y ^ (2 : ℝ)
  have hNpos : (0 : ℝ) < (((2 * n : ℕ) : ℝ)) := by positivity
  have hab : a ≤ b := by
    refine (mul_le_mul_iff_of_pos_left hNpos).mp ?_
    rw [ha, hb]
    exact_mod_cast hij
  have hcd := cornerDist_le_sqrt_codingDist T (hn := hn) (i := i) (j := j) hi hj ha hb hij
  have hcd_nonneg : 0 ≤ Coding.codingDist e a b := Coding.codingDist_nonneg e a b
  have hcorner_nonneg : 0 ≤ (IncrementTree.cornerDist T.1 i j : ℝ) := by positivity
  obtain ⟨r, hr_mem, hr_min⟩ := Coding.exists_intervalMin e a b
  rw [Set.uIcc_of_le hab] at hr_mem
  have har : a ≤ r := hr_mem.1
  have hrb : r ≤ b := hr_mem.2
  have hmin_a : Coding.intervalMin e a b ≤ e a := Coding.intervalMin_le_left e a b
  have hmin_b : Coding.intervalMin e a b ≤ e b := Coding.intervalMin_le_right e a b
  have hda : 0 ≤ e a - e r := by linarith [hmin_a, hr_min]
  have hdb : 0 ≤ e b - e r := by linarith [hmin_b, hr_min]
  let D1 : ℝ≥0∞ := edist (e a) (e r)
  let D2 : ℝ≥0∞ := edist (e b) (e r)
  have hD_eq : ENNReal.ofReal (Coding.codingDist e a b) = D1 + D2 := by
    rw [Coding.codingDist, hr_min]
    have heq : e a + e b - 2 * e r = (e a - e r) + (e b - e r) := by ring
    rw [heq, ENNReal.ofReal_add hda hdb]
    congr 1
    · dsimp [D1]
      rw [edist_dist, Real.dist_eq, abs_of_nonneg hda]
    · dsimp [D2]
      rw [edist_dist, Real.dist_eq, abs_of_nonneg hdb]
  have hterm1 : D1 ^ (6 : ℝ) ≤ S * edist a b ^ (2 : ℝ) := by
    have h := edist_rpow_le_holder_sup (e := e) (x := a) (y := r) (p := 6) (q := 2)
      (by norm_num) (by norm_num)
    have hle_ed : edist a r ^ (2 : ℝ) ≤ edist a b ^ (2 : ℝ) :=
      ENNReal.rpow_le_rpow (edist_le_edist_of_le har hrb) (by norm_num)
    calc D1 ^ (6 : ℝ)
        ≤ S * edist a r ^ (2 : ℝ) := h
      _ ≤ S * edist a b ^ (2 : ℝ) := by gcongr
  have hterm2 : D2 ^ (6 : ℝ) ≤ S * edist a b ^ (2 : ℝ) := by
    have h := edist_rpow_le_holder_sup (e := e) (x := b) (y := r) (p := 6) (q := 2)
      (by norm_num) (by norm_num)
    have hle_ed : edist b r ^ (2 : ℝ) ≤ edist a b ^ (2 : ℝ) :=
      ENNReal.rpow_le_rpow (edist_right_le_edist_of_le har hrb) (by norm_num)
    calc D2 ^ (6 : ℝ)
        ≤ S * edist b r ^ (2 : ℝ) := h
      _ ≤ S * edist a b ^ (2 : ℝ) := by gcongr
  have hsum : D1 ^ (6 : ℝ) + D2 ^ (6 : ℝ) ≤ 2 * S * edist a b ^ (2 : ℝ) := by
    calc D1 ^ (6 : ℝ) + D2 ^ (6 : ℝ)
        ≤ S * edist a b ^ (2 : ℝ) + S * edist a b ^ (2 : ℝ) := add_le_add hterm1 hterm2
      _ = (S + S) * edist a b ^ (2 : ℝ) := (add_mul S S _).symm
      _ = (2 * S) * edist a b ^ (2 : ℝ) := by rw [two_mul]
      _ = 2 * S * edist a b ^ (2 : ℝ) := by rw [mul_assoc]
  have hpow_cd : (ENNReal.ofReal (Coding.codingDist e a b)) ^ (6 : ℝ) ≤
      (2 : ℝ≥0∞) ^ (6 : ℝ) * (2 * S * edist a b ^ (2 : ℝ)) := by
    rw [hD_eq]
    exact (ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow D1 D2 (by norm_num)).trans
      (by gcongr)
  have hcorner_ofReal : ENNReal.ofReal (IncrementTree.cornerDist T.1 i j : ℝ) ≤
      ENNReal.ofReal (√(2 * (n : ℝ))) * ENNReal.ofReal (Coding.codingDist e a b) := by
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hcd
  have hpow_corner : ENNReal.ofReal ((IncrementTree.cornerDist T.1 i j : ℝ) ^ (6 : ℝ)) ≤
      (ENNReal.ofReal (√(2 * (n : ℝ)))) ^ (6 : ℝ) *
        (ENNReal.ofReal (Coding.codingDist e a b)) ^ (6 : ℝ) := by
    rw [show (IncrementTree.cornerDist T.1 i j : ℝ) ^ (6 : ℝ) =
        ((IncrementTree.cornerDist T.1 i j : ℝ)) ^ (6 : ℝ) from rfl]
    rw [← ENNReal.ofReal_rpow_of_nonneg hcorner_nonneg (by norm_num)]
    have h1 := ENNReal.rpow_le_rpow hcorner_ofReal (by norm_num : (0 : ℝ) ≤ 6)
    calc (ENNReal.ofReal (IncrementTree.cornerDist T.1 i j : ℝ)) ^ (6 : ℝ)
        ≤ (ENNReal.ofReal (√(2 * (n : ℝ))) *
            ENNReal.ofReal (Coding.codingDist e a b)) ^ (6 : ℝ) := h1
      _ = (ENNReal.ofReal (√(2 * (n : ℝ)))) ^ (6 : ℝ) *
            (ENNReal.ofReal (Coding.codingDist e a b)) ^ (6 : ℝ) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  calc ENNReal.ofReal ((IncrementTree.cornerDist T.1 i j : ℝ) ^ (6 : ℝ))
      ≤ (ENNReal.ofReal (√(2 * (n : ℝ)))) ^ (6 : ℝ) *
            (ENNReal.ofReal (Coding.codingDist e a b)) ^ (6 : ℝ) := hpow_corner
    _ ≤ (ENNReal.ofReal (√(2 * (n : ℝ)))) ^ (6 : ℝ) *
          ((2 : ℝ≥0∞) ^ (6 : ℝ) * (2 * S * edist a b ^ (2 : ℝ))) := by gcongr
    _ = (ENNReal.ofReal (√(2 * (n : ℝ)))) ^ (6 : ℝ) *
          (2 : ℝ≥0∞) ^ (6 : ℝ) * 2 * S * edist a b ^ (2 : ℝ) := by
        ring

private lemma lintegral_uniformLaw_ofReal_eq_integral {α : Type*} [Finite α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    ∫⁻ a, ENNReal.ofReal (f a) ∂(uniformLaw α : Measure α) =
      ENNReal.ofReal (∫ a, f a ∂(uniformLaw α : Measure α)) := by
  have hint : Integrable f (uniformLaw α : Measure α) := Integrable.of_finite
  exact (ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hf)).symm

private lemma edist_rpow_eq_ofReal_local (x y : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    edist x y ^ r = ENNReal.ofReal (|x - y| ^ r) := by
  rw [edist_dist, Real.dist_eq, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr]

private lemma c_pow_twelve_mul_sqrt_pow_six {n : ℕ} (hn : 1 ≤ n) :
    ((9 / (8 * (n : ℝ)) : ℝ) ^ ((1 : ℝ) / 4)) ^ (12 : ℕ) *
      (√(2 * (n : ℝ))) ^ (6 : ℕ) = (9 / 4 : ℝ) ^ (3 : ℕ) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hn)
  have hx0 : 0 ≤ (9 / (8 * (n : ℝ)) : ℝ) := by positivity
  have hc : ((9 / (8 * (n : ℝ)) : ℝ) ^ ((1 : ℝ) / 4)) ^ (12 : ℕ) =
      (9 / (8 * (n : ℝ)) : ℝ) ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0]
    norm_num
  have hs : (√(2 * (n : ℝ))) ^ (6 : ℕ) = (2 * (n : ℝ)) ^ (3 : ℕ) := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, Real.sq_sqrt (by positivity)]
  rw [hc, hs, ← mul_pow]
  congr 1
  field_simp [hnpos.ne']
  ring

private lemma scaledLabels_grid_diff_pow {n : ℕ} (T : IncrementTreeWithEdges n) {a b : I} {i j : ℕ}
    (hi : i ≤ 2 * n) (hj : j ≤ 2 * n)
    (ha : (((2 * n : ℕ) : ℝ)) * (a : ℝ) = i)
    (hb : (((2 * n : ℕ) : ℝ)) * (b : ℝ) = j) :
    edist (T.scaledLabels a) (T.scaledLabels b) ^ (12 : ℝ) =
      ENNReal.ofReal (((9 / (8 * (n : ℝ)) : ℝ) ^ ((1 : ℝ) / 4)) ^ (12 : ℕ) *
        ((((T.1.contourLabels 0).getD i 0 -
          (T.1.contourLabels 0).getD j 0 : ℤ) : ℝ) ^ (12 : ℕ))) := by
  let c : ℝ := (9 / (8 * (n : ℝ)) : ℝ) ^ ((1 : ℝ) / 4)
  let x : ℝ := (((T.1.contourLabels 0).getD i 0 : ℤ) : ℝ) -
    (((T.1.contourLabels 0).getD j 0 : ℤ) : ℝ)
  have hza := IncrementTreeWithEdges.scaledLabels_apply_of_eq T (i := i) hi ha
  have hzb := IncrementTreeWithEdges.scaledLabels_apply_of_eq T (i := j) hj hb
  have hdiff : T.scaledLabels a - T.scaledLabels b = c * x := by
    rw [hza, hzb]
    dsimp [c, x]
    ring
  have hc0 : 0 ≤ c := Real.rpow_nonneg (by positivity) _
  have hxpow : |x| ^ (12 : ℕ) = x ^ (12 : ℕ) := by
    rw [show (12 : ℕ) = 2 * 6 by norm_num, pow_mul, sq_abs, ← pow_mul]
  have hreal : |T.scaledLabels a - T.scaledLabels b| ^ (12 : ℕ) = c ^ (12 : ℕ) * x ^ (12 : ℕ) := by
    rw [hdiff, abs_mul, abs_of_nonneg hc0, mul_pow, hxpow]
  rw [edist_rpow_eq_ofReal_local _ _ (by norm_num)]
  rw [show |T.scaledLabels a - T.scaledLabels b| ^ (12 : ℝ) =
      |T.scaledLabels a - T.scaledLabels b| ^ (12 : ℕ) by
    rw [show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
  rw [hreal]
  dsimp [c, x]
  rw [Int.cast_sub]

private lemma two_rpow_six_ennreal : (2 : ℝ≥0∞) ^ (6 : ℝ) = 64 := by
  rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
  norm_num

private lemma coeff_scaledLabels_eq {n : ℕ} (hn : 1 ≤ n) (K : ℝ) (hK : 0 ≤ K) :
    ENNReal.ofReal (((9 / (8 * (n : ℝ)) : ℝ) ^ ((1 : ℝ) / 4)) ^ (12 : ℕ) * K) *
      ((ENNReal.ofReal (√(2 * (n : ℝ)))) ^ (6 : ℝ) * (2 : ℝ≥0∞) ^ (6 : ℝ) * 2)
      = ENNReal.ofReal (K * (9 / 4 : ℝ) ^ (3 : ℕ) * 64 * 2) := by
  have hsqrt6 : (ENNReal.ofReal (√(2 * (n : ℝ)))) ^ (6 : ℝ) =
      ENNReal.ofReal ((√(2 * (n : ℝ))) ^ (6 : ℕ)) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) (by norm_num)]
    congr 1
    rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hsqrt6, two_rpow_six_ennreal]
  rw [show (64 : ℝ≥0∞) = ENNReal.ofReal (64 : ℝ) by norm_num,
    show (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) by norm_num]
  have hA : ENNReal.ofReal (((9 / (8 * (n : ℝ)) : ℝ) ^ ((1 : ℝ) / 4)) ^ (12 : ℕ) * K) *
      ENNReal.ofReal ((√(2 * (n : ℝ))) ^ (6 : ℕ)) =
      ENNReal.ofReal ((((9 / (8 * (n : ℝ)) : ℝ) ^ ((1 : ℝ) / 4)) ^ (12 : ℕ) * K) *
        (√(2 * (n : ℝ))) ^ (6 : ℕ)) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
  have hB : ENNReal.ofReal (64 : ℝ) * ENNReal.ofReal (2 : ℝ) =
      ENNReal.ofReal (64 * 2 : ℝ) := by
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 64)]
  have hreassoc :
      ENNReal.ofReal (((9 / (8 * (n : ℝ)) : ℝ) ^ ((1 : ℝ) / 4)) ^ (12 : ℕ) * K) *
        (ENNReal.ofReal ((√(2 * (n : ℝ))) ^ (6 : ℕ)) * ENNReal.ofReal (64 : ℝ) *
          ENNReal.ofReal (2 : ℝ)) =
      (ENNReal.ofReal (((9 / (8 * (n : ℝ)) : ℝ) ^ ((1 : ℝ) / 4)) ^ (12 : ℕ) * K) *
        ENNReal.ofReal ((√(2 * (n : ℝ))) ^ (6 : ℕ))) *
        (ENNReal.ofReal (64 : ℝ) * ENNReal.ofReal (2 : ℝ)) := by
    ring
  rw [hreassoc, hA, hB, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hcp := c_pow_twelve_mul_sqrt_pow_six hn
  calc ((9 / (8 * (n : ℝ)) : ℝ) ^ ((1 : ℝ) / 4)) ^ (12 : ℕ) * K *
        (√(2 * (n : ℝ))) ^ (6 : ℕ) * (64 * 2)
      = (((9 / (8 * (n : ℝ)) : ℝ) ^ ((1 : ℝ) / 4)) ^ (12 : ℕ) *
          (√(2 * (n : ℝ))) ^ (6 : ℕ)) * (K * (64 * 2)) := by ring
    _ = (9 / 4 : ℝ) ^ (3 : ℕ) * (K * (64 * 2)) := by rw [hcp]
    _ = K * (9 / 4 : ℝ) ^ (3 : ℕ) * 64 * 2 := by ring

private lemma exists_lintegral_holder_six_increment_le :
    ∃ C : ℝ≥0, ∀ n : ℕ,
      ∫⁻ T : IncrementTreeWithEdges n, (⨆ (x : I) (y : I),
          edist (T.scaledContour x) (T.scaledContour y) ^ (6 : ℝ) / edist x y ^ (2 : ℝ))
        ∂(uniformLaw (IncrementTreeWithEdges n) : Measure _) ≤ C := by
  obtain ⟨C, hC⟩ := exists_lintegral_holder_scaledContour_increment_le (p := 6) (β := 1 / 3)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨C, fun n => ?_⟩
  have h := hC n
  simpa only [show (1 / 3 : ℝ) * 6 = 2 by norm_num] using h

private lemma exists_lintegral_scaledLabels_grid_le :
    ∃ M : ℝ≥0, ∀ (n : ℕ), 1 ≤ n → ∀ (a b : I),
      (∃ i : ℕ, (((2 * n : ℕ) : ℝ)) * (a : ℝ) = i) →
      (∃ j : ℕ, (((2 * n : ℕ) : ℝ)) * (b : ℝ) = j) →
      ∫⁻ T : IncrementTreeWithEdges n,
          edist (T.scaledLabels a) (T.scaledLabels b) ^ (12 : ℝ)
        ∂(uniformLaw (IncrementTreeWithEdges n) : Measure _) ≤
        M * edist a b ^ (2 : ℝ) := by
  obtain ⟨K, hKpos, hKlab⟩ := IncrementTree.exists_integral_label_sub_pow_le 6
  obtain ⟨C_hold, hHold⟩ := exists_lintegral_holder_six_increment_le
  have hK0 : 0 ≤ K := hKpos.le
  have hC0 : 0 ≤ (C_hold : ℝ) := C_hold.2
  let M : ℝ≥0 := ⟨K * (9 / 4 : ℝ) ^ (3 : ℕ) * 64 * 2 * (C_hold : ℝ), by positivity⟩
  refine ⟨M, ?_⟩
  intro n hn a b ⟨i, ha⟩ ⟨j, hb⟩
  have hNnonneg : (0 : ℝ) ≤ (((2 * n : ℕ) : ℝ)) := by positivity
  have hi_real : (i : ℝ) ≤ (((2 * n : ℕ) : ℝ)) := by
    rw [← ha]
    exact mul_le_of_le_one_right hNnonneg (by exact_mod_cast a.2.2)
  have hj_real : (j : ℝ) ≤ (((2 * n : ℕ) : ℝ)) := by
    rw [← hb]
    exact mul_le_of_le_one_right hNnonneg (by exact_mod_cast b.2.2)
  have hi : i ≤ 2 * n := by exact_mod_cast hi_real
  have hj : j ≤ 2 * n := by exact_mod_cast hj_real
  let μ : Measure (IncrementTreeWithEdges n) := uniformLaw (IncrementTreeWithEdges n)
  let c : ℝ := (9 / (8 * (n : ℝ)) : ℝ) ^ ((1 : ℝ) / 4)
  let S : IncrementTreeWithEdges n → ℝ≥0∞ := fun T =>
    ⨆ (x : I) (y : I), edist (T.scaledContour x) (T.scaledContour y) ^ (6 : ℝ) /
      edist x y ^ (2 : ℝ)
  let Cn : ℝ≥0∞ := (ENNReal.ofReal (√(2 * (n : ℝ)))) ^ (6 : ℝ) *
    (2 : ℝ≥0∞) ^ (6 : ℝ) * 2
  have hcore : ∀ {a b : I} {i j : ℕ} (hi : i ≤ 2 * n) (hj : j ≤ 2 * n)
      (ha : (((2 * n : ℕ) : ℝ)) * (a : ℝ) = i)
      (hb : (((2 * n : ℕ) : ℝ)) * (b : ℝ) = j) (hij : i ≤ j),
      ∫⁻ T : IncrementTreeWithEdges n,
          edist (T.scaledLabels a) (T.scaledLabels b) ^ (12 : ℝ) ∂μ ≤
        (M : ℝ≥0∞) * edist a b ^ (2 : ℝ) := by
    intro a b i j hi hj ha hb hij
    let E : ℝ≥0∞ := edist a b ^ (2 : ℝ)
    let Ldiff : IncrementTreeWithEdges n → ℝ := fun T =>
      (((T.1.contourLabels 0).getD i 0 - (T.1.contourLabels 0).getD j 0 : ℤ) : ℝ)
    have hc0 : 0 ≤ c := Real.rpow_nonneg (by positivity) _
    have hLnn : ∀ T : IncrementTreeWithEdges n, 0 ≤ c ^ (12 : ℕ) * Ldiff T ^ (12 : ℕ) := by
      intro T
      refine mul_nonneg (pow_nonneg hc0 12) ?_
      rw [show (12 : ℕ) = 2 * 6 by norm_num, pow_mul]
      exact pow_nonneg (sq_nonneg _) 6
    have hpoint : ∀ T : IncrementTreeWithEdges n,
        edist (T.scaledLabels a) (T.scaledLabels b) ^ (12 : ℝ) =
          ENNReal.ofReal (c ^ (12 : ℕ) * Ldiff T ^ (12 : ℕ)) := by
      intro T
      rw [scaledLabels_grid_diff_pow T hi hj ha hb]
    have hlab : ∫ T : IncrementTreeWithEdges n, Ldiff T ^ (12 : ℕ) ∂μ ≤
        K * ∫ T : IncrementTreeWithEdges n,
          (IncrementTree.cornerDist T.1 i j : ℝ) ^ (6 : ℕ) ∂μ := by
      have h := hKlab n (fun _ => 1) (fun _ => zero_le_one) i hi j hj
      simpa [Ldiff, μ, show (2 * 6 : ℕ) = 12 by norm_num] using h
    have hpow6 : ∀ T : IncrementTreeWithEdges n,
        (IncrementTree.cornerDist T.1 i j : ℝ) ^ (6 : ℕ) =
          (IncrementTree.cornerDist T.1 i j : ℝ) ^ (6 : ℝ) := by
      intro T
      rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hcorner_int_eq : ∫ T : IncrementTreeWithEdges n,
          (IncrementTree.cornerDist T.1 i j : ℝ) ^ (6 : ℕ) ∂μ =
        ∫ T : IncrementTreeWithEdges n,
          (IncrementTree.cornerDist T.1 i j : ℝ) ^ (6 : ℝ) ∂μ := by
      apply integral_congr_ae
      filter_upwards with T
      exact hpow6 T
    have hstep : ENNReal.ofReal (c ^ (12 : ℕ) * ∫ T : IncrementTreeWithEdges n,
          Ldiff T ^ (12 : ℕ) ∂μ) ≤
        ENNReal.ofReal (c ^ (12 : ℕ) * K * ∫ T : IncrementTreeWithEdges n,
          (IncrementTree.cornerDist T.1 i j : ℝ) ^ (6 : ℝ) ∂μ) := by
      apply ENNReal.ofReal_le_ofReal
      rw [mul_assoc]
      gcongr
      · exact hlab.trans (le_of_eq (by rw [hcorner_int_eq]))
    have hcorner_lintegral : ENNReal.ofReal (∫ T : IncrementTreeWithEdges n,
          (IncrementTree.cornerDist T.1 i j : ℝ) ^ (6 : ℝ) ∂μ) =
        ∫⁻ T : IncrementTreeWithEdges n,
          ENNReal.ofReal ((IncrementTree.cornerDist T.1 i j : ℝ) ^ (6 : ℝ)) ∂μ := by
      exact (lintegral_uniformLaw_ofReal_eq_integral
        (fun T : IncrementTreeWithEdges n =>
          (IncrementTree.cornerDist T.1 i j : ℝ) ^ (6 : ℝ))
        (fun T => Real.rpow_nonneg (by positivity) _)).symm
    have hSmeas : Measurable S := Measurable.of_discrete
    have hmeas1 : Measurable (fun T : IncrementTreeWithEdges n => S T * E) :=
      Measurable.of_discrete
    have hSint : ∫⁻ T, S T ∂μ ≤ (C_hold : ℝ≥0∞) := hHold n
    have hmono : ∫⁻ T : IncrementTreeWithEdges n,
          ENNReal.ofReal ((IncrementTree.cornerDist T.1 i j : ℝ) ^ (6 : ℝ)) ∂μ ≤
        ∫⁻ T : IncrementTreeWithEdges n, Cn * S T * E ∂μ := by
      refine lintegral_mono fun T => ?_
      have h := cornerDist_pow_le_holder_sup T (hn := hn) (i := i) (j := j) hi hj ha hb hij
      simpa [Cn, E, S, mul_assoc] using h
    have hlintegral_rhs : ∫⁻ T : IncrementTreeWithEdges n, Cn * S T * E ∂μ =
        Cn * (∫⁻ T, S T ∂μ) * E := by
      calc ∫⁻ T : IncrementTreeWithEdges n, Cn * S T * E ∂μ
          = ∫⁻ T : IncrementTreeWithEdges n, Cn * (S T * E) ∂μ :=
              lintegral_congr fun T => by rw [mul_assoc]
        _ = Cn * ∫⁻ T : IncrementTreeWithEdges n, S T * E ∂μ :=
              lintegral_const_mul Cn hmeas1
        _ = Cn * ((∫⁻ T, S T ∂μ) * E) := by rw [lintegral_mul_const E hSmeas]
        _ = Cn * (∫⁻ T, S T ∂μ) * E := by ring
    have hcoeff : ENNReal.ofReal (c ^ (12 : ℕ) * K) * Cn =
        ENNReal.ofReal (K * (9 / 4 : ℝ) ^ (3 : ℕ) * 64 * 2) := by
      dsimp [c, Cn]
      exact coeff_scaledLabels_eq hn K hK0
    have hM_eq : (M : ℝ≥0∞) =
        ENNReal.ofReal (K * (9 / 4 : ℝ) ^ (3 : ℕ) * 64 * 2) * (C_hold : ℝ≥0∞) := by
      have hMcoec : (M : ℝ≥0∞) = ENNReal.ofReal (M : ℝ) := by
        rw [ENNReal.ofReal_coe_nnreal]
      have hcoec : (C_hold : ℝ≥0∞) = ENNReal.ofReal (C_hold : ℝ) := by
        rw [ENNReal.ofReal_coe_nnreal]
      rw [hMcoec, hcoec, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
    calc ∫⁻ T : IncrementTreeWithEdges n,
          edist (T.scaledLabels a) (T.scaledLabels b) ^ (12 : ℝ) ∂μ
        = ∫⁻ T : IncrementTreeWithEdges n,
            ENNReal.ofReal (c ^ (12 : ℕ) * Ldiff T ^ (12 : ℕ)) ∂μ :=
          lintegral_congr fun T => hpoint T
      _ = ENNReal.ofReal (∫ T : IncrementTreeWithEdges n,
            c ^ (12 : ℕ) * Ldiff T ^ (12 : ℕ) ∂μ) :=
          lintegral_uniformLaw_ofReal_eq_integral _ hLnn
      _ = ENNReal.ofReal (c ^ (12 : ℕ) * ∫ T : IncrementTreeWithEdges n,
            Ldiff T ^ (12 : ℕ) ∂μ) := by
          congr 1
          rw [integral_const_mul]
      _ ≤ ENNReal.ofReal (c ^ (12 : ℕ) * K * ∫ T : IncrementTreeWithEdges n,
            (IncrementTree.cornerDist T.1 i j : ℝ) ^ (6 : ℝ) ∂μ) := hstep
      _ = ENNReal.ofReal (c ^ (12 : ℕ) * K) *
            ENNReal.ofReal (∫ T : IncrementTreeWithEdges n,
              (IncrementTree.cornerDist T.1 i j : ℝ) ^ (6 : ℝ) ∂μ) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal (c ^ (12 : ℕ) * K) *
            ∫⁻ T : IncrementTreeWithEdges n,
              ENNReal.ofReal ((IncrementTree.cornerDist T.1 i j : ℝ) ^ (6 : ℝ)) ∂μ := by
          rw [hcorner_lintegral]
      _ ≤ ENNReal.ofReal (c ^ (12 : ℕ) * K) *
            ∫⁻ T : IncrementTreeWithEdges n, Cn * S T * E ∂μ := by gcongr
      _ = ENNReal.ofReal (c ^ (12 : ℕ) * K) * (Cn * (∫⁻ T, S T ∂μ) * E) := by
          rw [hlintegral_rhs]
      _ ≤ ENNReal.ofReal (c ^ (12 : ℕ) * K) * (Cn * (C_hold : ℝ≥0∞) * E) := by gcongr
      _ = (ENNReal.ofReal (c ^ (12 : ℕ) * K) * Cn) * (C_hold : ℝ≥0∞) * E := by ring
      _ = (M : ℝ≥0∞) * edist a b ^ (2 : ℝ) := by
          rw [hcoeff, ← hM_eq]
  rcases le_total i j with hij | hij
  · exact hcore hi hj ha hb hij
  · have hswap := hcore (a := b) (b := a) (i := j) (j := i) hj hi hb ha hij
    have hleft : ∫⁻ T : IncrementTreeWithEdges n,
        edist (T.scaledLabels a) (T.scaledLabels b) ^ (12 : ℝ) ∂μ =
        ∫⁻ T : IncrementTreeWithEdges n,
          edist (T.scaledLabels b) (T.scaledLabels a) ^ (12 : ℝ) ∂μ := by
      apply lintegral_congr
      intro T
      rw [edist_comm]
    rw [hleft, edist_comm a b]
    exact hswap

private lemma isClosed_isGridAffine (N : ℕ) :
    IsClosed {f : C(I, ℝ) | IsGridAffine N f} := by
  have hset : {f : C(I, ℝ) | IsGridAffine N f} =
      ⋂ i : ℕ, ⋂ (_hi : i < N), ⋂ (a : I), ⋂ (b : I), ⋂ (s : I),
        {f : C(I, ℝ) | N * (a : ℝ) = i → N * (b : ℝ) = i + 1 → a ≤ s → s ≤ b →
          f s = f a + N * ((s : ℝ) - (a : ℝ)) * (f b - f a)} := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, IsGridAffine]
  rw [hset]
  refine isClosed_iInter fun i => isClosed_iInter fun hi => isClosed_iInter fun a =>
    isClosed_iInter fun b => isClosed_iInter fun s => ?_
  by_cases hcond : N * (a : ℝ) = i ∧ N * (b : ℝ) = i + 1 ∧ a ≤ s ∧ s ≤ b
  · have heq : {f : C(I, ℝ) | N * (a : ℝ) = i → N * (b : ℝ) = i + 1 → a ≤ s → s ≤ b →
          f s = f a + N * ((s : ℝ) - (a : ℝ)) * (f b - f a)} =
        {f : C(I, ℝ) | f s = f a + N * ((s : ℝ) - (a : ℝ)) * (f b - f a)} := by
      ext f
      constructor
      · intro h
        exact h hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2
      · intro h _ _ _ _
        exact h
    rw [heq]
    refine isClosed_eq (continuous_eval_const s) ?_
    refine (continuous_eval_const a).add (Continuous.mul continuous_const ?_)
    exact (continuous_eval_const b).sub (continuous_eval_const a)
  · have heq : {f : C(I, ℝ) | N * (a : ℝ) = i → N * (b : ℝ) = i + 1 → a ≤ s → s ≤ b →
          f s = f a + N * ((s : ℝ) - (a : ℝ)) * (f b - f a)} = Set.univ := by
      ext f
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro h1 h2 h3 h4
      exact absurd ⟨h1, h2, h3, h4⟩ hcond
    rw [heq]
    exact isClosed_univ

/-- The increments of the rescaled labels of a uniform tree have moments of order `12` bounded by a
constant times the square of the time increment, uniformly in the size of the tree. -/
theorem exists_lintegral_scaledLabels_le : ∃ K : ℝ≥0, ∀ (n : ℕ) (s u : I),
    ∫⁻ T : IncrementTreeWithEdges n,
        edist (T.scaledLabels s) (T.scaledLabels u) ^ (12 : ℝ)
      ∂(uniformLaw (IncrementTreeWithEdges n) : Measure _) ≤
      K * edist s u ^ (2 : ℝ) := by
  obtain ⟨M, hM⟩ := exists_lintegral_scaledLabels_grid_le
  obtain ⟨Cgrid, hgrid⟩ := exists_lintegral_edist_le_of_grid (p := 12) (q := 2)
    (by norm_num) (by norm_num)
  refine ⟨Cgrid * M, ?_⟩
  intro n s u
  by_cases hn : 1 ≤ n
  · let μ : Measure (IncrementTreeWithEdges n) := uniformLaw (IncrementTreeWithEdges n)
    let P : Measure C(I, ℝ) :=
      μ.map (fun T : IncrementTreeWithEdges n => T.scaledLabels)
    have hmu_meas : Measurable (fun T : IncrementTreeWithEdges n => T.scaledLabels) :=
      Measurable.of_discrete
    have haff : ∀ᵐ f ∂P, IsGridAffine (2 * n) f := by
      rw [MeasureTheory.ae_map_iff (hf := Measurable.of_discrete.aemeasurable)
        (hp := (isClosed_isGridAffine (2 * n)).measurableSet)]
      exact Filter.Eventually.of_forall fun T => scaledLabels_gridAffine T
    have hFmeas : ∀ a b : I, Measurable (fun f : C(I, ℝ) =>
        edist (f a) (f b) ^ (12 : ℝ)) := by
      intro a b
      have hcont : Continuous (fun f : C(I, ℝ) =>
          edist (f a) (f b) ^ (12 : ℝ)) :=
        (ENNReal.continuous_rpow_const (y := (12 : ℝ))).comp
          ((continuous_eval_const a).edist (continuous_eval_const b))
      exact hcont.measurable
    have hint : ∀ a b : I, (∃ i : ℕ, (((2 * n : ℕ) : ℝ)) * (a : ℝ) = i) →
        (∃ j : ℕ, (((2 * n : ℕ) : ℝ)) * (b : ℝ) = j) →
        ∫⁻ f : C(I, ℝ), edist (f a) (f b) ^ (12 : ℝ) ∂P ≤
          (M : ℝ≥0∞) * edist a b ^ (2 : ℝ) := by
      intro a b ha hb
      have htrans : ∫⁻ f : C(I, ℝ), edist (f a) (f b) ^ (12 : ℝ) ∂P =
          ∫⁻ T : IncrementTreeWithEdges n,
            edist (T.scaledLabels a) (T.scaledLabels b) ^ (12 : ℝ) ∂μ := by
        dsimp [P]
        exact lintegral_map (hFmeas a b) hmu_meas
      rw [htrans]
      exact hM n hn a b ha hb
    have hPbound := hgrid (2 * n) P M (by omega) haff hint s u
    have htrans : ∫⁻ f : C(I, ℝ), edist (f s) (f u) ^ (12 : ℝ) ∂P =
        ∫⁻ T : IncrementTreeWithEdges n,
          edist (T.scaledLabels s) (T.scaledLabels u) ^ (12 : ℝ) ∂μ := by
      dsimp [P]
      exact lintegral_map (hFmeas s u) hmu_meas
    rw [← htrans]
    simpa [mul_assoc] using hPbound
  · have hn0 : n = 0 := by omega
    subst hn0
    have hcoeff : (9 / (8 * ((0 : ℕ) : ℝ)) : ℝ) ^ ((1 : ℝ) / 4) = 0 := by
      rw [show (9 / (8 * ((0 : ℕ) : ℝ)) : ℝ) = 0 by norm_num]
      exact Real.zero_rpow (by norm_num)
    have hzero : ∀ T : IncrementTreeWithEdges 0, ∀ x : I, T.scaledLabels x = 0 := by
      intro T x
      rw [IncrementTreeWithEdges.scaledLabels, hcoeff]
      simp
    have hfun : (fun T : IncrementTreeWithEdges 0 =>
        edist (T.scaledLabels s) (T.scaledLabels u) ^ (12 : ℝ)) = fun _ => 0 := by
      funext T
      rw [hzero T s, hzero T u, edist_self, ENNReal.zero_rpow_of_pos (by norm_num)]
    rw [hfun]
    simp

private lemma measurable_edist_eval_rpow (a b : I) (p : ℝ) :
    Measurable (fun f : C(I, ℝ) => edist (f a) (f b) ^ p) :=
  ((ENNReal.continuous_rpow_const (y := p)).comp
    ((continuous_eval_const a).edist (continuous_eval_const b))).measurable

private lemma scaledCodeLaw_fst_eq_map (n : ℕ) :
    (((scaledCodeLaw n).map Prod.fst : ProbabilityMeasure C(I, ℝ)) :
        Measure C(I, ℝ)) =
      (uniformLaw (IncrementTreeWithEdges n) : Measure _).map
        (fun T : IncrementTreeWithEdges n => T.scaledContour) := by
  rw [ProbabilityMeasure.toMeasure_map, scaledCodeLaw, ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map measurable_fst (Measurable.of_discrete)]
  rfl

private lemma scaledCodeLaw_snd_eq_map (n : ℕ) :
    (((scaledCodeLaw n).map Prod.snd : ProbabilityMeasure C(I, ℝ)) :
        Measure C(I, ℝ)) =
      (uniformLaw (IncrementTreeWithEdges n) : Measure _).map
        (fun T : IncrementTreeWithEdges n => T.scaledLabels) := by
  rw [ProbabilityMeasure.toMeasure_map, scaledCodeLaw, ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map measurable_snd (Measurable.of_discrete)]
  rfl

private lemma scaledContour_zero_local {n : ℕ} (T : IncrementTreeWithEdges n) :
    T.scaledContour 0 = 0 := by
  have hs : (((2 * n : ℕ) : ℝ)) * ((0 : I) : ℝ) = ((0 : ℕ) : ℝ) := by norm_num
  rw [IncrementTreeWithEdges.scaledContour_apply_of_eq T (i := 0) (by omega) hs]
  rw [getD_contourHeights_zero_local]
  simp

private lemma scaledLabels_zero_local {n : ℕ} (T : IncrementTreeWithEdges n) :
    T.scaledLabels 0 = 0 := by
  have hs : (((2 * n : ℕ) : ℝ)) * ((0 : I) : ℝ) = ((0 : ℕ) : ℝ) := by norm_num
  rw [IncrementTreeWithEdges.scaledLabels_apply_of_eq T (i := 0) (by omega) hs]
  rw [IncrementTree.getD_contourLabels_zero]
  simp

/-- The laws of the rescaled codes of uniform trees form a tight family. -/
theorem isTightMeasureSet_range_scaledCodeLaw :
    IsTightMeasureSet (Set.range fun n => (scaledCodeLaw n : Measure (C(I, ℝ) × C(I, ℝ)))) := by
  let P₁ : ℕ → ProbabilityMeasure C(I, ℝ) := fun n => (scaledCodeLaw n).map Prod.fst
  let P₂ : ℕ → ProbabilityMeasure C(I, ℝ) := fun n => (scaledCodeLaw n).map Prod.snd
  have hP₁_eq (n : ℕ) : (P₁ n : Measure C(I, ℝ)) =
      (uniformLaw (IncrementTreeWithEdges n) : Measure _).map
        (fun T : IncrementTreeWithEdges n => T.scaledContour) :=
    scaledCodeLaw_fst_eq_map n
  have hP₂_eq (n : ℕ) : (P₂ n : Measure C(I, ℝ)) =
      (uniformLaw (IncrementTreeWithEdges n) : Measure _).map
        (fun T : IncrementTreeWithEdges n => T.scaledLabels) :=
    scaledCodeLaw_snd_eq_map n
  have h₁_tight : IsTightMeasureSet (Set.range fun n => (P₁ n : Measure C(I, ℝ))) := by
    obtain ⟨K, hK⟩ := exists_lintegral_scaledContour_increment_le (m := 2)
    refine isTightMeasureSet_range_of_lintegral_edist_le (p := 4) (q := 2)
      (by norm_num) (by norm_num) P₁ K ?_ ?_
    · intro n
      rw [hP₁_eq n]
      have hclosed : IsClosed {f : C(I, ℝ) | f 0 = 0} :=
        isClosed_eq (continuous_eval_const 0) continuous_const
      rw [MeasureTheory.ae_map_iff (hf := Measurable.of_discrete.aemeasurable)
        (hp := hclosed.measurableSet)]
      exact Filter.Eventually.of_forall fun T => scaledContour_zero_local T
    · intro n s u
      rw [hP₁_eq n]
      have hmeas := measurable_edist_eval_rpow s u 4
      rw [lintegral_map hmeas Measurable.of_discrete]
      have h := hK n s u
      convert h using 2
      norm_num
  have h₂_tight : IsTightMeasureSet (Set.range fun n => (P₂ n : Measure C(I, ℝ))) := by
    obtain ⟨K, hK⟩ := exists_lintegral_scaledLabels_le
    refine isTightMeasureSet_range_of_lintegral_edist_le (p := 12) (q := 2)
      (by norm_num) (by norm_num) P₂ K ?_ ?_
    · intro n
      rw [hP₂_eq n]
      have hclosed : IsClosed {f : C(I, ℝ) | f 0 = 0} :=
        isClosed_eq (continuous_eval_const 0) continuous_const
      rw [MeasureTheory.ae_map_iff (hf := Measurable.of_discrete.aemeasurable)
        (hp := hclosed.measurableSet)]
      exact Filter.Eventually.of_forall fun T => scaledLabels_zero_local T
    · intro n s u
      rw [hP₂_eq n]
      have hmeas := measurable_edist_eval_rpow s u 12
      rw [lintegral_map hmeas Measurable.of_discrete]
      exact hK n s u
  have hfst_image : Measure.fst '' Set.range
        (fun n => (scaledCodeLaw n : Measure (C(I, ℝ) × C(I, ℝ)))) =
      Set.range fun n => (P₁ n : Measure C(I, ℝ)) := by
    ext μ
    constructor
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, by simp [P₁, Measure.fst]⟩
    · rintro ⟨n, rfl⟩
      refine ⟨(scaledCodeLaw n : Measure _), ⟨n, rfl⟩, ?_⟩
      simp [P₁, Measure.fst]
  have hsnd_image : Measure.snd '' Set.range
        (fun n => (scaledCodeLaw n : Measure (C(I, ℝ) × C(I, ℝ)))) =
      Set.range fun n => (P₂ n : Measure C(I, ℝ)) := by
    ext μ
    constructor
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, by simp [P₂, Measure.snd]⟩
    · rintro ⟨n, rfl⟩
      refine ⟨(scaledCodeLaw n : Measure _), ⟨n, rfl⟩, ?_⟩
      simp [P₂, Measure.snd]
  exact IsTightMeasureSet.prodMk (by rwa [hfst_image]) (by rwa [hsnd_image])

private lemma abs_intervalMin_sub_le_dist (e f : C(I, ℝ)) (s t : I) :
    |Coding.intervalMin e s t - Coding.intervalMin f s t| ≤ dist e f := by
  have h1 : Coding.intervalMin f s t - dist e f ≤ Coding.intervalMin e s t := by
    refine Coding.le_intervalMin e s t ?_
    intro r hr
    have hmin := Coding.intervalMin_le f s t hr
    have hdist : |e r - f r| ≤ dist e f := by
      have := ContinuousMap.dist_apply_le_dist (f := e) (g := f) r
      rwa [Real.dist_eq] at this
    have hle : f r - e r ≤ dist e f := by linarith [abs_le.mp hdist]
    linarith
  have h2 : Coding.intervalMin e s t - dist e f ≤ Coding.intervalMin f s t := by
    refine Coding.le_intervalMin f s t ?_
    intro r hr
    have hmin := Coding.intervalMin_le e s t hr
    have hdist : |f r - e r| ≤ dist e f := by
      have h1 := ContinuousMap.dist_apply_le_dist (f := f) (g := e) r
      rw [Real.dist_eq] at h1
      simpa [dist_comm] using h1
    have hle : e r - f r ≤ dist e f := by linarith [abs_le.mp hdist]
    linarith
  rw [abs_le]
  constructor <;> linarith

private lemma continuous_intervalMin_eval (s t : I) :
    Continuous (fun e : C(I, ℝ) => Coding.intervalMin e s t) := by
  refine continuous_iff_continuousAt.mpr fun e => ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨ε, hε, fun f hf => ?_⟩
  have hdist : dist (Coding.intervalMin f s t) (Coding.intervalMin e s t) ≤ dist f e := by
    rw [Real.dist_eq]
    exact abs_intervalMin_sub_le_dist f e s t
  exact lt_of_le_of_lt hdist hf

private noncomputable def intervalMinForm {k : ℕ} (t : Fin k → I) (θ : Fin k → ℝ)
    (e : C(I, ℝ)) : ℝ :=
  ∑ i, ∑ j, θ i * θ j * Coding.intervalMin e (t i) (t j)

private lemma continuous_intervalMinForm {k : ℕ} (t : Fin k → I) (θ : Fin k → ℝ) :
    Continuous (intervalMinForm t θ) := by
  unfold intervalMinForm
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  have h1 : Continuous (fun _ : C(I, ℝ) => θ i * θ j) := continuous_const
  have h2 : Continuous (fun e : C(I, ℝ) => Coding.intervalMin e (t i) (t j)) :=
    continuous_intervalMin_eval (t i) (t j)
  exact h1.mul h2

private lemma norm_exp_neg_half_le_one {x : ℝ} (hx : 0 ≤ x) :
    ‖(Real.exp (-x / 2) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
  exact Real.exp_le_one_iff.mpr (by linarith)

private lemma phiPlus_bcf {k : ℕ} (t : Fin k → I) (θ : Fin k → ℝ) (f : C(I, ℝ) →ᵇ ℂ) :
    ∃ g : C(I, ℝ) →ᵇ ℂ, ∀ e,
      g e = f e * (Real.exp (-(max 0 (intervalMinForm t θ e)) / 2) : ℂ) := by
  let h : C(I, ℝ) → ℝ := fun e => max 0 (intervalMinForm t θ e)
  have hcont : Continuous h := continuous_const.max (continuous_intervalMinForm t θ)
  let funG : C(I, ℝ) → ℂ := fun e =>
    f e * (Real.exp (-(h e) / 2) : ℂ)
  have hGcont : Continuous funG :=
    f.continuous.mul (Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp (hcont.neg.div_const 2)))
  have hbound : ∀ e₁ e₂, dist (funG e₁) (funG e₂) ≤ 2 * ‖f‖ := by
    intro e₁ e₂
    have hnorm (e : C(I, ℝ)) : ‖funG e‖ ≤ ‖f‖ := by
      dsimp [funG]
      have h1 : ‖(Real.exp (-(h e) / 2) : ℂ)‖ ≤ 1 :=
        norm_exp_neg_half_le_one (le_max_left _ _)
      calc ‖f e * (Real.exp (-(h e) / 2) : ℂ)‖
          = ‖f e‖ * ‖(Real.exp (-(h e) / 2) : ℂ)‖ := norm_mul _ _
        _ ≤ ‖f e‖ * 1 := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
        _ = ‖f e‖ := mul_one _
        _ ≤ ‖f‖ := f.norm_coe_le_norm e
    calc dist (funG e₁) (funG e₂)
        ≤ ‖funG e₁‖ + ‖funG e₂‖ := dist_le_norm_add_norm _ _
      _ ≤ ‖f‖ + ‖f‖ := add_le_add (hnorm e₁) (hnorm e₂)
      _ = 2 * ‖f‖ := by ring
  let g : C(I, ℝ) →ᵇ ℂ :=
    BoundedContinuousFunction.mkOfBound ⟨funG, hGcont⟩ (2 * ‖f‖) hbound
  refine ⟨g, fun e => ?_⟩
  rfl

private lemma scaledContour_eq_lin_local {n : ℕ} (T : IncrementTreeWithEdges n) (s : I) :
    T.scaledContour s = (√(2 * (n : ℝ)))⁻¹ * T.1.plane.contourLin
      (((2 * n : ℕ) : ℝ) * (s : ℝ)) := by
  rw [IncrementTreeWithEdges.scaledContour, ContinuousMap.smul_apply, smul_eq_mul,
    PlaneTree.contourFunction_eq_contourLin]
  have h1 : T.1.plane.size - 1 = n := by rw [IncrementTree.size_plane, T.2]; simp
  have h : ((2 * (T.1.plane.size - 1) : ℕ) : ℝ) = ((2 * n : ℕ) : ℝ) := by
    rw [h1]
  rw [h]

private lemma abs_scaledContour_sub_le_local {n : ℕ} (T : IncrementTreeWithEdges n) {hn : 1 ≤ n}
    (s u : I) :
    |T.scaledContour s - T.scaledContour u| ≤
      √(2 * (n : ℝ)) * |(s : ℝ) - (u : ℝ)| := by
  let x : ℝ := (((2 * n : ℕ) : ℝ) * (s : ℝ))
  let y : ℝ := (((2 * n : ℕ) : ℝ) * (u : ℝ))
  have hfact : T.scaledContour s - T.scaledContour u =
      (√(2 * (n : ℝ)))⁻¹ * (T.1.plane.contourLin x - T.1.plane.contourLin y) := by
    rw [scaledContour_eq_lin_local T s, scaledContour_eq_lin_local T u]
    dsimp [x, y]
    ring
  rw [hfact, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  have hlin := PlaneTree.abs_contourLin_sub_le T.1.plane
    (x := x) (y := y) (mul_nonneg (by positivity) s.2.1) (mul_nonneg (by positivity) u.2.1)
  have harg : |x - y| = ((2 * n : ℕ) : ℝ) * |(s : ℝ) - (u : ℝ)| := by
    dsimp [x, y]
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
  rw [harg] at hlin
  calc (√(2 * (n : ℝ)))⁻¹ * |T.1.plane.contourLin x - T.1.plane.contourLin y|
      ≤ (√(2 * (n : ℝ)))⁻¹ * (((2 * n : ℕ) : ℝ) * |(s : ℝ) - (u : ℝ)|) :=
        mul_le_mul_of_nonneg_left hlin (inv_nonneg.mpr (Real.sqrt_nonneg _))
    _ = √(2 * (n : ℝ)) * |(s : ℝ) - (u : ℝ)| := by
        have hpos : 0 < 2 * (n : ℝ) := by positivity
        have hsqrt_ne : √(2 * (n : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
        have hx_sq : √(2 * (n : ℝ)) * √(2 * (n : ℝ)) = 2 * (n : ℝ) := by
          rw [← sq]; exact Real.sq_sqrt hpos.le
        have hcoef : (√(2 * (n : ℝ)))⁻¹ * ((2 * n : ℕ) : ℝ) = √(2 * (n : ℝ)) := by
          have hcast : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by push_cast; ring
          rw [hcast]
          calc (√(2 * (n : ℝ)))⁻¹ * (2 * (n : ℝ))
              = (√(2 * (n : ℝ)))⁻¹ * (√(2 * (n : ℝ)) * √(2 * (n : ℝ))) := by rw [hx_sq]
            _ = ((√(2 * (n : ℝ)))⁻¹ * √(2 * (n : ℝ))) * √(2 * (n : ℝ)) := by rw [mul_assoc]
            _ = √(2 * (n : ℝ)) := by rw [inv_mul_cancel₀ hsqrt_ne, one_mul]
        rw [← mul_assoc, hcoef]

private lemma contourAt_eq_getD_local (T : IncrementTree) (k : ℕ) :
    T.plane.contourAt k = (T.contourHeights 0).getD k 0 := by
  rw [PlaneTree.contourAt, IncrementTree.contour_plane]

private lemma minHeight_le_scaledContour_of_grid_mem {n : ℕ}
    (T : IncrementTreeWithEdges n) {hn : 1 ≤ n}
    {a b : I} {i j : ℕ} (_hi : i ≤ 2 * n) (_hj : j ≤ 2 * n)
    (ha : (((2 * n : ℕ) : ℝ)) * (a : ℝ) = i)
    (hb : (((2 * n : ℕ) : ℝ)) * (b : ℝ) = j) (hij : i ≤ j)
    {r : I} (hr : r ∈ Set.uIcc a b) :
    (√(2 * (n : ℝ)))⁻¹ * (IncrementTree.minHeight T.1 i j : ℝ) ≤ T.scaledContour r := by
  have hNpos : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by positivity
  have hNreal : (((2 * n : ℕ) : ℝ)) ≠ 0 := hNpos.ne'
  have hab : a ≤ b := by
    refine (mul_le_mul_iff_of_pos_left hNpos).mp ?_
    rw [ha, hb]
    exact_mod_cast hij
  rw [Set.uIcc_of_le hab] at hr
  have har : a ≤ r := hr.1
  have hrb : r ≤ b := hr.2
  let x : ℝ := (((2 * n : ℕ) : ℝ)) * (r : ℝ)
  have hx_ge_i : (i : ℝ) ≤ x := by
    dsimp [x]
    rw [← ha]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast har) hNpos.le
  have hx_le_j : x ≤ (j : ℝ) := by
    dsimp [x]
    rw [← hb]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hrb) hNpos.le
  have hmin_inv_nonneg : 0 ≤ (√(2 * (n : ℝ)))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hH_le (k : ℕ) (hk : k ∈ Finset.uIcc i j) :
      IncrementTree.minHeight T.1 i j ≤ (T.1.contourHeights 0).getD k 0 :=
    minHeight_le_getD_local T.1 hk
  rw [scaledContour_eq_lin_local T r]
  by_cases hxj : x = (j : ℝ)
  · have hr_eq : r = b := by
      apply Subtype.ext
      apply mul_left_cancel₀ hNreal
      have hx' : (((2 * n : ℕ) : ℝ)) * (r : ℝ) = (j : ℝ) := by
        simpa [x] using hxj
      exact hx'.trans hb.symm
    rw [hr_eq]
    have hc : T.1.plane.contourLin (((2 * n : ℕ) : ℝ) * (b : ℝ)) =
        (T.1.plane.contourAt j : ℝ) := by
      rw [hb, PlaneTree.contourLin_natCast]
    rw [hc, contourAt_eq_getD_local]
    have hle : IncrementTree.minHeight T.1 i j ≤ (T.1.contourHeights 0).getD j 0 :=
      hH_le j (by rw [mem_uIcc_nat_iff_local]; left; exact ⟨hij, le_refl j⟩)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hle) hmin_inv_nonneg
  · have hx_lt_j : x < (j : ℝ) := lt_of_le_of_ne hx_le_j hxj
    let k : ℕ := ⌊x⌋₊
    have hk_le_x : (k : ℝ) ≤ x := Nat.floor_le (le_trans (Nat.cast_nonneg i) hx_ge_i)
    have hx_lt_k1 : x < (k : ℝ) + 1 := Nat.lt_floor_add_one x
    have hik : i ≤ k := Nat.le_floor hx_ge_i
    have hkj : k < j := by
      have : (k : ℝ) < (j : ℝ) := lt_of_le_of_lt hk_le_x hx_lt_j
      exact_mod_cast this
    have hx_mem : x ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1) := ⟨hk_le_x, hx_lt_k1.le⟩
    have hcell := PlaneTree.contourLin_cell T.1.plane k hx_mem
    rw [hcell]
    have hk_mem : k ∈ Finset.uIcc i j := by
      rw [mem_uIcc_nat_iff_local]; left; exact ⟨hik, le_trans hkj.le (Nat.le_refl j)⟩
    have hk1_mem : k + 1 ∈ Finset.uIcc i j := by
      rw [mem_uIcc_nat_iff_local]; left; constructor
      · omega
      · omega
    have hHk : (IncrementTree.minHeight T.1 i j : ℝ) ≤
        (T.1.plane.contourAt k : ℝ) := by
      rw [contourAt_eq_getD_local]
      exact_mod_cast hH_le k hk_mem
    have hHk1 : (IncrementTree.minHeight T.1 i j : ℝ) ≤
        (T.1.plane.contourAt (k + 1) : ℝ) := by
      rw [contourAt_eq_getD_local]
      exact_mod_cast hH_le (k + 1) hk1_mem
    have hα0 : 0 ≤ 1 - (x - (k : ℝ)) := by linarith
    have hβ0 : 0 ≤ x - (k : ℝ) := by linarith
    have hcomb : (IncrementTree.minHeight T.1 i j : ℝ) ≤
        (1 - (x - (k : ℝ))) * (T.1.plane.contourAt k : ℝ) +
          (x - (k : ℝ)) * (T.1.plane.contourAt (k + 1) : ℝ) := by
      nlinarith
    exact mul_le_mul_of_nonneg_left hcomb hmin_inv_nonneg

private lemma intervalMin_scaledContour_eq_minHeight {n : ℕ}
    (T : IncrementTreeWithEdges n) {hn : 1 ≤ n}
    {a b : I} {i j : ℕ} (hi : i ≤ 2 * n) (hj : j ≤ 2 * n)
    (ha : (((2 * n : ℕ) : ℝ)) * (a : ℝ) = i)
    (hb : (((2 * n : ℕ) : ℝ)) * (b : ℝ) = j) (hij : i ≤ j) :
    Coding.intervalMin T.scaledContour a b =
      (√(2 * (n : ℝ)))⁻¹ * (IncrementTree.minHeight T.1 i j : ℝ) := by
  apply le_antisymm
  · exact intervalMin_scaledContour_le_minHeight T (hn := hn) (i := i) (j := j) hi hj ha hb hij
  · refine Coding.le_intervalMin T.scaledContour a b ?_
    intro r hr
    exact minHeight_le_scaledContour_of_grid_mem T (hn := hn) hi hj ha hb hij hr

private lemma sqrt_mul_inv_two_mul_nat {n : ℕ} (hn : 1 ≤ n) :
    √(2 * (n : ℝ)) * ((2 * (n : ℝ))⁻¹) = (√(2 * (n : ℝ)))⁻¹ := by
  have hpos : 0 < 2 * (n : ℝ) := by positivity
  have hsqrt_ne : √(2 * (n : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hx_sq : √(2 * (n : ℝ)) * √(2 * (n : ℝ)) = 2 * (n : ℝ) := by
    rw [← sq]; exact Real.sq_sqrt hpos.le
  let x : ℝ := √(2 * (n : ℝ))
  calc x * ((2 * (n : ℝ))⁻¹)
      = x * (x * x)⁻¹ := by rw [hx_sq]
    _ = x * (x⁻¹ * x⁻¹) := by rw [mul_inv_rev]
    _ = (x * x⁻¹) * x⁻¹ := by ring
    _ = x⁻¹ := by rw [mul_inv_cancel₀ hsqrt_ne, one_mul]

private lemma abs_intervalMin_sub_grid_le {n : ℕ} (T : IncrementTreeWithEdges n) {hn : 1 ≤ n}
    {a b t u : I} {i j : ℕ} (_hi : i ≤ 2 * n) (_hj : j ≤ 2 * n)
    (ha : (((2 * n : ℕ) : ℝ)) * (a : ℝ) = i)
    (hb : (((2 * n : ℕ) : ℝ)) * (b : ℝ) = j) (hij : i ≤ j)
    (hat : a ≤ t) (hbu : b ≤ u) (htu : t ≤ u)
    (hta : (t : ℝ) - (a : ℝ) ≤ ((2 * (n : ℝ))⁻¹))
    (hub : (u : ℝ) - (b : ℝ) ≤ ((2 * (n : ℝ))⁻¹)) :
    |Coding.intervalMin T.scaledContour t u -
        Coding.intervalMin T.scaledContour a b| ≤ (√(2 * (n : ℝ)))⁻¹ := by
  have hNpos : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by positivity
  have hab : a ≤ b := by
    refine (mul_le_mul_iff_of_pos_left hNpos).mp ?_
    rw [ha, hb]
    exact_mod_cast hij
  have hδ : √(2 * (n : ℝ)) * ((2 * (n : ℝ))⁻¹) = (√(2 * (n : ℝ)))⁻¹ :=
    sqrt_mul_inv_two_mul_nat hn
  have hstep : ∀ {x y : I}, x ≤ y → |(x : ℝ) - (y : ℝ)| ≤ (2 * (n : ℝ))⁻¹ →
      |T.scaledContour x - T.scaledContour y| ≤ (√(2 * (n : ℝ)))⁻¹ := by
    intro x y hxy hxy_dist
    have hle := abs_scaledContour_sub_le_local T (hn := hn) x y
    have hle' : |T.scaledContour x - T.scaledContour y| ≤
        √(2 * (n : ℝ)) * |(x : ℝ) - (y : ℝ)| := hle
    calc |T.scaledContour x - T.scaledContour y|
        ≤ √(2 * (n : ℝ)) * |(x : ℝ) - (y : ℝ)| := hle'
      _ ≤ √(2 * (n : ℝ)) * ((2 * (n : ℝ))⁻¹) :=
          mul_le_mul_of_nonneg_left hxy_dist (Real.sqrt_nonneg _)
      _ = (√(2 * (n : ℝ)))⁻¹ := hδ
  have hbound1 : Coding.intervalMin T.scaledContour a b ≤
      Coding.intervalMin T.scaledContour t u + (√(2 * (n : ℝ)))⁻¹ := by
    obtain ⟨r, hr_mem, hr_min⟩ := Coding.exists_intervalMin T.scaledContour t u
    rw [Set.uIcc_of_le htu] at hr_mem
    have har : a ≤ r := hat.trans hr_mem.1
    let s : I := min b r
    have has : a ≤ s := le_min hab har
    have hsb : s ≤ b := min_le_left _ _
    have hs_mem : s ∈ Set.uIcc a b := Set.mem_uIcc_of_le has hsb
    have hrs : |(r : ℝ) - (s : ℝ)| ≤ (2 * (n : ℝ))⁻¹ := by
      by_cases hrle : r ≤ b
      · have hs_eq : s = r := min_eq_right hrle
        rw [hs_eq]
        simp
      · have hbr : b ≤ r := le_of_not_ge hrle
        have hs_eq : s = b := min_eq_left hbr
        rw [hs_eq]
        have hbr' : (b : ℝ) ≤ (r : ℝ) := by exact_mod_cast hbr
        have hdist_nonneg : 0 ≤ (r : ℝ) - (b : ℝ) := by linarith
        rw [abs_of_nonneg hdist_nonneg]
        have hru : (r : ℝ) ≤ (u : ℝ) := by exact_mod_cast hr_mem.2
        linarith
    have hsr : s ≤ r := min_le_right _ _
    have hrs' : |(s : ℝ) - (r : ℝ)| ≤ (2 * (n : ℝ))⁻¹ := by
      rw [abs_sub_comm]; exact hrs
    have hdiff_abs := hstep hsr hrs'
    have hdiff : T.scaledContour s - T.scaledContour r ≤ (√(2 * (n : ℝ)))⁻¹ :=
      (le_abs_self _).trans hdiff_abs
    have he_le : T.scaledContour s ≤ T.scaledContour r + (√(2 * (n : ℝ)))⁻¹ := by linarith
    have hint := Coding.intervalMin_le T.scaledContour a b hs_mem
    rw [hr_min]
    linarith
  have hbound2 : Coding.intervalMin T.scaledContour t u ≤
      Coding.intervalMin T.scaledContour a b + (√(2 * (n : ℝ)))⁻¹ := by
    obtain ⟨r, hr_mem, hr_min⟩ := Coding.exists_intervalMin T.scaledContour a b
    rw [Set.uIcc_of_le hab] at hr_mem
    let s : I := max t r
    have hts : t ≤ s := le_max_left _ _
    have hsu : s ≤ u := max_le htu (hr_mem.2.trans hbu)
    have hs_mem : s ∈ Set.uIcc t u := Set.mem_uIcc_of_le hts hsu
    have hrs : |(s : ℝ) - (r : ℝ)| ≤ (2 * (n : ℝ))⁻¹ := by
      by_cases htr : t ≤ r
      · have hs_eq : s = r := max_eq_right htr
        rw [hs_eq]
        simp
      · have hrt : r ≤ t := le_of_not_ge htr
        have hs_eq : s = t := max_eq_left hrt
        rw [hs_eq]
        have hrt' : (r : ℝ) ≤ (t : ℝ) := by exact_mod_cast hrt
        have hdist_nonneg : 0 ≤ (t : ℝ) - (r : ℝ) := by linarith
        rw [abs_of_nonneg hdist_nonneg]
        have hra : (a : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_mem.1
        linarith
    have htrs : r ≤ s := le_max_right _ _
    have hrs_use : |(r : ℝ) - (s : ℝ)| ≤ (2 * (n : ℝ))⁻¹ := by
      rw [abs_sub_comm]; exact hrs
    have hdiff_abs := hstep htrs hrs_use
    have hdiff : T.scaledContour s - T.scaledContour r ≤ (√(2 * (n : ℝ)))⁻¹ := by
      rw [abs_sub_comm] at hdiff_abs
      exact (le_abs_self _).trans hdiff_abs
    have he_le : T.scaledContour s ≤ T.scaledContour r + (√(2 * (n : ℝ)))⁻¹ := by linarith
    have hint := Coding.intervalMin_le T.scaledContour t u hs_mem
    rw [hr_min]
    linarith
  rw [abs_sub_le_iff]
  constructor <;> linarith

private noncomputable def floorGrid (N : ℕ) (hN : 0 < N) (t : I) : I :=
  gridTime N hN ⌊(N : ℝ) * (t : ℝ)⌋₊ (Nat.floor_le_of_le (by
    simpa using mul_le_mul_of_nonneg_left t.2.2 (Nat.cast_nonneg N)))

private lemma mul_floorGrid (N : ℕ) (hN : 0 < N) (t : I) :
    (N : ℝ) * (floorGrid N hN t : ℝ) = (⌊(N : ℝ) * (t : ℝ)⌋₊ : ℝ) :=
  mul_gridTime N hN _ _

private lemma floorGrid_le (N : ℕ) (hN : 0 < N) (t : I) : floorGrid N hN t ≤ t := by
  change (⌊(N : ℝ) * (t : ℝ)⌋₊ : ℝ) / (N : ℝ) ≤ (t : ℝ)
  rw [div_le_iff₀ (by exact_mod_cast hN)]
  have h := Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) t.2.1)
  simpa [mul_comm] using h

private lemma floorGrid_sub_le (N : ℕ) (hN : 0 < N) (t : I) :
    (t : ℝ) - (floorGrid N hN t : ℝ) ≤ ((N : ℝ)⁻¹) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hNreal : (N : ℝ) ≠ 0 := hNpos.ne'
  have hlt : (N : ℝ) * (t : ℝ) < (⌊(N : ℝ) * (t : ℝ)⌋₊ : ℝ) + 1 := by
    simpa using Nat.lt_floor_add_one ((N : ℝ) * (t : ℝ))
  have ht_lt : (t : ℝ) < (⌊(N : ℝ) * (t : ℝ)⌋₊ : ℝ) / (N : ℝ) + (N : ℝ)⁻¹ := by
    calc (t : ℝ) = ((N : ℝ) * (t : ℝ)) / (N : ℝ) := by field_simp [hNreal]
      _ < ((⌊(N : ℝ) * (t : ℝ)⌋₊ : ℝ) + 1) / (N : ℝ) :=
          div_lt_div_of_pos_right hlt hNpos
      _ = (⌊(N : ℝ) * (t : ℝ)⌋₊ : ℝ) / (N : ℝ) + 1 / (N : ℝ) := by ring
      _ = (⌊(N : ℝ) * (t : ℝ)⌋₊ : ℝ) / (N : ℝ) + (N : ℝ)⁻¹ := by rw [one_div]
  change (t : ℝ) - (⌊(N : ℝ) * (t : ℝ)⌋₊ : ℝ) / (N : ℝ) ≤ (N : ℝ)⁻¹
  linarith

private lemma floorGrid_mono (N : ℕ) (hN : 0 < N) {t u : I} (htu : t ≤ u) :
    floorGrid N hN t ≤ floorGrid N hN u := by
  change (⌊(N : ℝ) * (t : ℝ)⌋₊ : ℝ) / (N : ℝ) ≤
    (⌊(N : ℝ) * (u : ℝ)⌋₊ : ℝ) / (N : ℝ)
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast Nat.floor_mono (mul_le_mul_of_nonneg_left (by exact_mod_cast htu)
      (Nat.cast_nonneg N))) (Nat.cast_nonneg N)

private noncomputable def gridPhiForm {k : ℕ} (n : ℕ) (T : IncrementTreeWithEdges n)
    (i : Fin k → ℕ) (θ : Fin k → ℝ) : ℝ :=
  ∑ a, ∑ b, θ a * θ b *
    ((√(2 * (n : ℝ)))⁻¹ * (IncrementTree.minHeight T.1 (i a) (i b) : ℝ))

private lemma minHeight_comm_local (T : IncrementTree) (i j : ℕ) :
    IncrementTree.minHeight T i j = IncrementTree.minHeight T j i := by
  simp [IncrementTree.minHeight, Finset.uIcc_comm]

private lemma floor_mul_le (N : ℕ) (_hN : 0 < N) (t : I) :
    ⌊(N : ℝ) * (t : ℝ)⌋₊ ≤ N := by
  refine Nat.floor_le_of_le ?_
  simpa using mul_le_of_le_one_right (Nat.cast_nonneg N) t.2.2

private lemma abs_intervalMinForm_sub_gridPhi_le {k : ℕ} {n : ℕ} (hn : 1 ≤ n)
    (T : IncrementTreeWithEdges n) (t : Fin k → I) (θ : Fin k → ℝ) :
    |intervalMinForm t θ T.scaledContour -
        gridPhiForm n T (fun j => ⌊(((2 * n : ℕ) : ℝ)) * (t j : ℝ)⌋₊) θ| ≤
      (∑ j, |θ j|) ^ 2 * (√(2 * (n : ℝ)))⁻¹ := by
  let N : ℕ := 2 * n
  have hN : 0 < N := by omega
  let idx : Fin k → ℕ := fun j => ⌊(N : ℝ) * (t j : ℝ)⌋₊
  let gtime : Fin k → I := fun j => floorGrid N hN (t j)
  let e : C(I, ℝ) := T.scaledContour
  have hNcast : (N : ℝ) = ((2 * n : ℕ) : ℝ) := rfl
  have hbinv_nonneg : 0 ≤ (√(2 * (n : ℝ)))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hpair : ∀ a b : Fin k,
      |Coding.intervalMin e (t a) (t b) -
          (√(2 * (n : ℝ)))⁻¹ * (IncrementTree.minHeight T.1 (idx a) (idx b) : ℝ)| ≤
        (√(2 * (n : ℝ)))⁻¹ := by
    intro a b
    have hi_le : idx a ≤ 2 * n := floor_mul_le N hN (t a)
    have hj_le : idx b ≤ 2 * n := floor_mul_le N hN (t b)
    have ha_mul : (((2 * n : ℕ) : ℝ)) * (gtime a : ℝ) = idx a := by
      rw [← hNcast]
      exact mul_floorGrid N hN (t a)
    have hb_mul : (((2 * n : ℕ) : ℝ)) * (gtime b : ℝ) = idx b := by
      rw [← hNcast]
      exact mul_floorGrid N hN (t b)
    have hta : (t a : ℝ) - (gtime a : ℝ) ≤ ((2 * (n : ℝ))⁻¹) := by
      have := floorGrid_sub_le N hN (t a)
      rw [hNcast] at this
      simpa [hNcast] using this
    have hub : (t b : ℝ) - (gtime b : ℝ) ≤ ((2 * (n : ℝ))⁻¹) := by
      have := floorGrid_sub_le N hN (t b)
      rw [hNcast] at this
      simpa [hNcast] using this
    by_cases htu : t a ≤ t b
    · have hij : idx a ≤ idx b := Nat.floor_mono
        (mul_le_mul_of_nonneg_left (by exact_mod_cast htu) (by positivity))
      have hat : gtime a ≤ t a := floorGrid_le N hN (t a)
      have hbu : gtime b ≤ t b := floorGrid_le N hN (t b)
      have h := abs_intervalMin_sub_grid_le T (hn := hn) (a := gtime a) (b := gtime b)
        (t := t a) (u := t b) hi_le hj_le ha_mul hb_mul hij hat hbu htu hta hub
      have hgrid := intervalMin_scaledContour_eq_minHeight T (hn := hn) (i := idx a) (j := idx b)
        hi_le hj_le ha_mul hb_mul hij
      rw [show e = T.scaledContour from rfl]
      simpa [hgrid] using h
    · have hut : t b ≤ t a := le_of_not_ge htu
      have hji : idx b ≤ idx a := Nat.floor_mono
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hut) (by positivity))
      have hat : gtime b ≤ t b := floorGrid_le N hN (t b)
      have hbu : gtime a ≤ t a := floorGrid_le N hN (t a)
      have hswap := abs_intervalMin_sub_grid_le T (hn := hn) (a := gtime b) (b := gtime a)
        (t := t b) (u := t a) hj_le hi_le hb_mul ha_mul hji hat hbu hut hub hta
      have hgrid := intervalMin_scaledContour_eq_minHeight T (hn := hn) (i := idx b) (j := idx a)
        hj_le hi_le hb_mul ha_mul hji
      simpa only [e, Coding.intervalMin_comm T.scaledContour (t a) (t b),
        Coding.intervalMin_comm T.scaledContour (gtime a) (gtime b), hgrid,
        minHeight_comm_local] using hswap
  have hdiff_eq : intervalMinForm t θ T.scaledContour - gridPhiForm n T idx θ =
      ∑ a, ∑ b, θ a * θ b *
        (Coding.intervalMin e (t a) (t b) -
          (√(2 * (n : ℝ)))⁻¹ * (IncrementTree.minHeight T.1 (idx a) (idx b) : ℝ)) := by
    simp only [intervalMinForm, gridPhiForm]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [hdiff_eq]
  calc |∑ a, ∑ b, θ a * θ b *
          (Coding.intervalMin e (t a) (t b) -
            (√(2 * (n : ℝ)))⁻¹ * (IncrementTree.minHeight T.1 (idx a) (idx b) : ℝ))|
      ≤ ∑ a, |∑ b, θ a * θ b *
          (Coding.intervalMin e (t a) (t b) -
            (√(2 * (n : ℝ)))⁻¹ * (IncrementTree.minHeight T.1 (idx a) (idx b) : ℝ))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a, ∑ b, |θ a * θ b *
          (Coding.intervalMin e (t a) (t b) -
            (√(2 * (n : ℝ)))⁻¹ * (IncrementTree.minHeight T.1 (idx a) (idx b) : ℝ))| := by
        exact Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a, ∑ b, |θ a| * |θ b| * (√(2 * (n : ℝ)))⁻¹ := by
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left (hpair a b)
          (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = (∑ j, |θ j|) ^ 2 * (√(2 * (n : ℝ)))⁻¹ := by
        have h1 : ∑ a, ∑ b, |θ a| * |θ b| * (√(2 * (n : ℝ)))⁻¹ =
            (∑ a, ∑ b, |θ a| * |θ b|) * (√(2 * (n : ℝ)))⁻¹ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          exact (Finset.sum_mul _ _ _).symm
        rw [h1]
        have h2 : ∑ a, ∑ b, |θ a| * |θ b| = (∑ a, |θ a|) * (∑ b, |θ b|) := by
          simpa using (Finset.sum_mul_sum Finset.univ Finset.univ
            (fun a => |θ a|) (fun b => |θ b|)).symm
        rw [h2]
        ring

private lemma sum_abs_indicator_sum_le {k R : ℕ} (idx : Fin k → ℕ) (y : Fin k → ℝ)
    (hR : ∀ a, idx a ≤ R) :
    ∑ j ∈ Finset.range (R + 1), |∑ a : Fin k, if idx a = j then y a else 0| ≤
      ∑ a : Fin k, |y a| := by
  calc ∑ j ∈ Finset.range (R + 1), |∑ a : Fin k, if idx a = j then y a else 0|
      ≤ ∑ j ∈ Finset.range (R + 1),
          ∑ a : Fin k, |if idx a = j then y a else 0| := by
        refine Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a : Fin k, ∑ j ∈ Finset.range (R + 1), |if idx a = j then y a else 0| :=
        Finset.sum_comm
    _ = ∑ a : Fin k, |y a| := by
        refine Finset.sum_congr rfl fun a _ => ?_
        have hmem : idx a ∈ Finset.range (R + 1) :=
          Finset.mem_range.mpr (Nat.lt_succ_of_le (hR a))
        rw [Finset.sum_eq_single (idx a)]
        · simp
        · intro j _ hj
          simp [Ne.symm hj]
        · intro hnot
          exact absurd hmem hnot

private lemma sum_indicator_mul {k R : ℕ} (idx : Fin k → ℕ) (y : Fin k → ℝ)
    (hR : ∀ a, idx a ≤ R) (L : ℕ → ℝ) :
    ∑ j ∈ Finset.range (R + 1), (∑ a : Fin k, if idx a = j then y a else 0) * L j =
      ∑ a : Fin k, y a * L (idx a) := by
  calc ∑ j ∈ Finset.range (R + 1), (∑ a : Fin k, if idx a = j then y a else 0) * L j
      = ∑ j ∈ Finset.range (R + 1),
          ∑ a : Fin k, (if idx a = j then y a else 0) * L j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        exact Finset.sum_mul _ _ _
    _ = ∑ a : Fin k, ∑ j ∈ Finset.range (R + 1),
          (if idx a = j then y a else 0) * L j := Finset.sum_comm
    _ = ∑ a : Fin k, y a * L (idx a) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        have hmem : idx a ∈ Finset.range (R + 1) :=
          Finset.mem_range.mpr (Nat.lt_succ_of_le (hR a))
        rw [Finset.sum_eq_single (idx a)]
        · simp
        · intro j _ hj
          simp [Ne.symm hj]
        · intro hnot
          exact absurd hmem hnot

private lemma sum_indicator_bilinear {k R : ℕ} (idx : Fin k → ℕ) (y : Fin k → ℝ)
    (hR : ∀ a, idx a ≤ R) (m : ℕ → ℕ → ℝ) :
    ∑ a ∈ Finset.range (R + 1), ∑ b ∈ Finset.range (R + 1),
        (∑ r : Fin k, if idx r = a then y r else 0) *
          (∑ s : Fin k, if idx s = b then y s else 0) * m a b =
      ∑ r : Fin k, ∑ s : Fin k, y r * y s * m (idx r) (idx s) := by
  let W : ℕ → ℝ := fun a => ∑ r : Fin k, if idx r = a then y r else 0
  have hinner : ∀ a : ℕ,
      ∑ b ∈ Finset.range (R + 1), W b * m a b = ∑ s : Fin k, y s * m a (idx s) :=
    fun a => sum_indicator_mul idx y hR (fun b => m a b)
  calc ∑ a ∈ Finset.range (R + 1), ∑ b ∈ Finset.range (R + 1), W a * W b * m a b
      = ∑ a ∈ Finset.range (R + 1), W a * ∑ b ∈ Finset.range (R + 1), W b * m a b := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        ring
    _ = ∑ a ∈ Finset.range (R + 1), W a * ∑ s : Fin k, y s * m a (idx s) := by
        simp_rw [hinner]
    _ = ∑ a ∈ Finset.range (R + 1), ∑ s : Fin k, W a * (y s * m a (idx s)) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ s : Fin k, ∑ a ∈ Finset.range (R + 1), W a * (y s * m a (idx s)) :=
        Finset.sum_comm
    _ = ∑ s : Fin k, ∑ a ∈ Finset.range (R + 1), W a * (y s * m a (idx s)) := rfl
    _ = ∑ s : Fin k, y s * ∑ a ∈ Finset.range (R + 1), W a * m a (idx s) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        ring
    _ = ∑ s : Fin k, y s * ∑ r : Fin k, y r * m (idx r) (idx s) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        congr 1
        exact sum_indicator_mul idx y hR (fun a => m a (idx s))
    _ = ∑ r : Fin k, ∑ s : Fin k, y r * y s * m (idx r) (idx s) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        ring

private noncomputable def treeWeight (n : ℕ) {k : ℕ} (idx : Fin k → ℕ) (θ : Fin k → ℝ) :
    ℕ → ℝ :=
  fun j => ∑ a : Fin k, if idx a = j then θ a * ((9 / (8 * (n : ℝ)) : ℝ) ^ ((1 : ℝ) / 4)) else 0

private lemma c_nonneg (n : ℕ) :
    0 ≤ ((9 / (8 * (n : ℝ)) : ℝ) ^ ((1 : ℝ) / 4)) :=
  Real.rpow_nonneg (by positivity) _

private lemma sum_abs_treeWeight_le {n k : ℕ} (idx : Fin k → ℕ) (θ : Fin k → ℝ)
    (hR : ∀ a, idx a ≤ 2 * n) :
    ∑ j ∈ Finset.range (2 * n + 1), |treeWeight n idx θ j| ≤
      ((9 / (8 * (n : ℝ)) : ℝ) ^ ((1 : ℝ) / 4)) * ∑ a : Fin k, |θ a| := by
  let c : ℝ := (9 / (8 * (n : ℝ)) : ℝ) ^ ((1 : ℝ) / 4)
  have hc0 : 0 ≤ c := c_nonneg n
  calc ∑ j ∈ Finset.range (2 * n + 1), |treeWeight n idx θ j|
      ≤ ∑ a : Fin k, |θ a * c| :=
        sum_abs_indicator_sum_le idx (fun a => θ a * c) hR
    _ = c * ∑ a : Fin k, |θ a| := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [abs_mul, abs_of_nonneg hc0, mul_comm]

private lemma sum_treeWeight_mul_label {n k : ℕ} (T : IncrementTreeWithEdges n)
    (idx : Fin k → ℕ) (θ : Fin k → ℝ) (hR : ∀ a, idx a ≤ 2 * n) :
    ∑ j ∈ Finset.range (2 * n + 1),
        treeWeight n idx θ j * (((T.1.contourLabels 0).getD j 0 : ℤ) : ℝ) =
      ∑ a : Fin k, θ a * ((9 / (8 * (n : ℝ)) : ℝ) ^ ((1 : ℝ) / 4)) *
        (((T.1.contourLabels 0).getD (idx a) 0 : ℤ) : ℝ) := by
  let c : ℝ := (9 / (8 * (n : ℝ)) : ℝ) ^ ((1 : ℝ) / 4)
  let L : ℕ → ℝ := fun j => (((T.1.contourLabels 0).getD j 0 : ℤ) : ℝ)
  calc ∑ j ∈ Finset.range (2 * n + 1), treeWeight n idx θ j * L j
      = ∑ j ∈ Finset.range (2 * n + 1),
          (∑ a : Fin k, if idx a = j then θ a * c else 0) * L j := rfl
    _ = ∑ a : Fin k, (θ a * c) * L (idx a) :=
        sum_indicator_mul idx (fun a => θ a * c) hR L
    _ = ∑ a : Fin k, θ a * c * (((T.1.contourLabels 0).getD (idx a) 0 : ℤ) : ℝ) := rfl

private lemma heightForm_treeWeight_eq {n k : ℕ} (T : IncrementTreeWithEdges n)
    (idx : Fin k → ℕ) (θ : Fin k → ℝ) (hR : ∀ a, idx a ≤ 2 * n) :
    T.1.heightForm (treeWeight n idx θ) =
      (((9 / (8 * (n : ℝ)) : ℝ) ^ ((1 : ℝ) / 4)) ^ 2) *
        ∑ r : Fin k, ∑ s : Fin k,
          θ r * θ s * (IncrementTree.minHeight T.1 (idx r) (idx s) : ℝ) := by
  let c : ℝ := (9 / (8 * (n : ℝ)) : ℝ) ^ ((1 : ℝ) / 4)
  let W : ℕ → ℝ := fun a => ∑ r : Fin k, if idx r = a then θ r else 0
  have hw : treeWeight n idx θ = fun a => c * W a := by
    funext a
    dsimp [treeWeight, W, c]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : idx r = a
    · simp [hr, mul_comm]
    · simp [hr]
  have hf : T.1.heightForm (treeWeight n idx θ) =
      c ^ 2 * ∑ a ∈ Finset.range (2 * n + 1), ∑ b ∈ Finset.range (2 * n + 1),
        W a * W b * (IncrementTree.minHeight T.1 a b : ℝ) := by
    rw [IncrementTree.heightForm, hw]
    rw [show 2 * T.1.numNodes + 1 = 2 * n + 1 by rw [T.2]]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [hf]
  congr 1
  exact sum_indicator_bilinear idx θ hR (fun a b => (IncrementTree.minHeight T.1 a b : ℝ))

private noncomputable def cornerMaxHeight (n : ℕ) (T : IncrementTreeWithEdges n) : ℕ :=
  (Finset.range (2 * n + 1)).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩
    (fun i => (T.1.contourHeights 0).getD i 0)

private lemma cornerMaxHeight_mem (n : ℕ) (T : IncrementTreeWithEdges n) :
    ∃ i ∈ Finset.range (2 * n + 1),
      cornerMaxHeight n T = (T.1.contourHeights 0).getD i 0 := by
  obtain ⟨i, hi, h⟩ := Finset.exists_mem_eq_sup' (s := Finset.range (2 * n + 1))
    (H := ⟨0, Finset.mem_range.mpr (by simp)⟩)
    (f := fun i => (T.1.contourHeights 0).getD i 0)
  exact ⟨i, hi, by simpa [cornerMaxHeight] using h⟩

private lemma heightForm_treeWeight_le {n : ℕ} (T : IncrementTreeWithEdges n)
    {k : ℕ} (idx : Fin k → ℕ) (θ : Fin k → ℝ) (_hR : ∀ a, idx a ≤ 2 * n) :
    T.1.heightForm (treeWeight n idx θ) ≤
      (∑ j ∈ Finset.range (2 * n + 1), |treeWeight n idx θ j|) ^ 2 *
        (cornerMaxHeight n T : ℝ) := by
  let M : ℝ := (cornerMaxHeight n T : ℝ)
  have hMnonneg : 0 ≤ M := Nat.cast_nonneg _
  have hmin_le_M : ∀ a ∈ Finset.range (2 * n + 1), ∀ b ∈ Finset.range (2 * n + 1),
      (IncrementTree.minHeight T.1 a b : ℝ) ≤ M := by
    intro a ha b hb
    have hmin_le : IncrementTree.minHeight T.1 a b ≤ (T.1.contourHeights 0).getD a 0 :=
      minHeight_le_getD_local T.1 (by simp [Finset.mem_uIcc])
    have hle_max : (T.1.contourHeights 0).getD a 0 ≤ cornerMaxHeight n T := by
      simpa [cornerMaxHeight] using
        Finset.le_sup' (s := Finset.range (2 * n + 1))
          (f := fun i => (T.1.contourHeights 0).getD i 0) ha
    have hmin_real : (IncrementTree.minHeight T.1 a b : ℝ) ≤
        ((T.1.contourHeights 0).getD a 0 : ℝ) := by exact_mod_cast hmin_le
    have hreal : ((T.1.contourHeights 0).getD a 0 : ℝ) ≤ M := by
      dsimp [M]
      exact_mod_cast hle_max
    exact hmin_real.trans hreal
  have hterm : ∀ a ∈ Finset.range (2 * n + 1), ∀ b ∈ Finset.range (2 * n + 1),
      treeWeight n idx θ a * treeWeight n idx θ b * (IncrementTree.minHeight T.1 a b : ℝ) ≤
        |treeWeight n idx θ a| * |treeWeight n idx θ b| * M := by
    intro a ha b hb
    have hm0 : 0 ≤ (IncrementTree.minHeight T.1 a b : ℝ) := Nat.cast_nonneg _
    have hmM := hmin_le_M a ha b hb
    by_cases hsign : 0 ≤ treeWeight n idx θ a * treeWeight n idx θ b
    · have h1 : treeWeight n idx θ a * treeWeight n idx θ b * (IncrementTree.minHeight T.1 a b : ℝ)
          ≤ treeWeight n idx θ a * treeWeight n idx θ b * M :=
        mul_le_mul_of_nonneg_left hmM hsign
      have h2 : treeWeight n idx θ a * treeWeight n idx θ b ≤
          |treeWeight n idx θ a| * |treeWeight n idx θ b| := by
        rw [← abs_mul]
        exact le_abs_self _
      exact h1.trans (mul_le_mul_of_nonneg_right h2 hMnonneg)
    · have h1 : treeWeight n idx θ a * treeWeight n idx θ b * (IncrementTree.minHeight T.1 a b : ℝ)
          ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hsign) hm0
      have h2 : 0 ≤ |treeWeight n idx θ a| * |treeWeight n idx θ b| * M :=
        mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hMnonneg
      linarith
  unfold IncrementTree.heightForm
  rw [show 2 * T.1.numNodes + 1 = 2 * n + 1 by rw [T.2]]
  calc ∑ a ∈ Finset.range (2 * n + 1), ∑ b ∈ Finset.range (2 * n + 1),
        treeWeight n idx θ a * treeWeight n idx θ b * (IncrementTree.minHeight T.1 a b : ℝ)
      ≤ ∑ a ∈ Finset.range (2 * n + 1), ∑ b ∈ Finset.range (2 * n + 1),
          |treeWeight n idx θ a| * |treeWeight n idx θ b| * M :=
        Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => hterm a ha b hb
    _ = (∑ j ∈ Finset.range (2 * n + 1), |treeWeight n idx θ j|) ^ 2 * M := by
        have h1 : ∑ a ∈ Finset.range (2 * n + 1), ∑ b ∈ Finset.range (2 * n + 1),
            |treeWeight n idx θ a| * |treeWeight n idx θ b| * M =
            (∑ a ∈ Finset.range (2 * n + 1), ∑ b ∈ Finset.range (2 * n + 1),
              |treeWeight n idx θ a| * |treeWeight n idx θ b|) * M := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          exact (Finset.sum_mul _ _ _).symm
        rw [h1]
        have h2 : (∑ a ∈ Finset.range (2 * n + 1), ∑ b ∈ Finset.range (2 * n + 1),
              |treeWeight n idx θ a| * |treeWeight n idx θ b|) =
            (∑ a ∈ Finset.range (2 * n + 1), |treeWeight n idx θ a|) *
              (∑ b ∈ Finset.range (2 * n + 1), |treeWeight n idx θ b|) := by
          simpa using (Finset.sum_mul_sum (Finset.range (2 * n + 1))
            (Finset.range (2 * n + 1)) (fun a => |treeWeight n idx θ a|)
            (fun b => |treeWeight n idx θ b|)).symm
        rw [h2]
        ring

private lemma c_sq_mul_sqrt_eq {n : ℕ} (hn : 1 ≤ n) :
    (((9 / (8 * (n : ℝ)) : ℝ) ^ ((1 : ℝ) / 4)) ^ 2) * √(2 * (n : ℝ)) = 3 / 2 := by
  let c : ℝ := (9 / (8 * (n : ℝ)) : ℝ) ^ ((1 : ℝ) / 4)
  let A : ℝ := c ^ 2 * √(2 * (n : ℝ))
  have hc0 : 0 ≤ c := c_nonneg n
  have hA0 : 0 ≤ A := mul_nonneg (pow_nonneg hc0 2) (Real.sqrt_nonneg _)
  have hc4 : c ^ 4 = (9 / (8 * (n : ℝ)) : ℝ) := by
    have hx0 : 0 ≤ (9 / (8 * (n : ℝ)) : ℝ) := by positivity
    dsimp [c]
    rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hx0]
    norm_num
  have hA_sq : A ^ 2 = (3 / 2 : ℝ) ^ 2 := by
    dsimp [A]
    have h1 : (c ^ 2) ^ 2 = c ^ 4 := by ring
    rw [mul_pow, h1, hc4, Real.sq_sqrt (by positivity)]
    norm_num
    field_simp
    ring
  have hsq := sq_eq_sq_iff_eq_or_eq_neg.mp hA_sq
  rcases hsq with h | h
  · dsimp [A] at h
    exact h
  · have : A = -(3 / 2) := by linarith
    linarith

private lemma c_sq_div_three_eq {n : ℕ} (hn : 1 ≤ n) :
    (((9 / (8 * (n : ℝ)) : ℝ) ^ ((1 : ℝ) / 4)) ^ 2) / 3 =
      (1 / 2) * (√(2 * (n : ℝ)))⁻¹ := by
  have hA := c_sq_mul_sqrt_eq hn
  have hspos : 0 < √(2 * (n : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have hc2 : ((9 / (8 * (n : ℝ)) : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 =
      (3 / 2) * (√(2 * (n : ℝ)))⁻¹ := by
    calc ((9 / (8 * (n : ℝ)) : ℝ) ^ ((1 : ℝ) / 4)) ^ 2
        = (((9 / (8 * (n : ℝ)) : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 *
            √(2 * (n : ℝ))) * (√(2 * (n : ℝ)))⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ hspos.ne', mul_one]
      _ = (3 / 2) * (√(2 * (n : ℝ)))⁻¹ := by rw [hA]
  rw [hc2]
  calc ((3 / 2) * (√(2 * (n : ℝ)))⁻¹) / 3 =
        ((3 / 2) / 3) * (√(2 * (n : ℝ)))⁻¹ := by ring
    _ = (1 / 2) * (√(2 * (n : ℝ)))⁻¹ := by norm_num

private lemma exists_lintegral_holder_quarter_le :
    ∃ C : ℝ≥0, ∀ n : ℕ,
      ∫⁻ T : IncrementTreeWithEdges n, (⨆ (x : I) (y : I),
          edist (T.scaledContour x) (T.scaledContour y) ^ (1 : ℝ) /
            edist x y ^ ((1 : ℝ) / 4))
        ∂(uniformLaw (IncrementTreeWithEdges n) : Measure _) ≤ C := by
  obtain ⟨C, hC⟩ := exists_lintegral_holder_scaledContour_increment_le (p := 1) (β := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨C, fun n => ?_⟩
  have h := hC n
  simpa only [show (1 / 4 : ℝ) * 1 = ((1 : ℝ) / 4) by norm_num] using h

private lemma exists_lintegral_cornerMaxHeight_le :
    ∃ C : ℝ≥0, ∀ n : ℕ, 1 ≤ n →
      ∫ T : IncrementTreeWithEdges n, (cornerMaxHeight n T : ℝ)
        ∂(uniformLaw (IncrementTreeWithEdges n) : Measure _) ≤
        √(2 * (n : ℝ)) * (C : ℝ) := by
  obtain ⟨C, hC⟩ := exists_lintegral_holder_quarter_le
  refine ⟨C, ?_⟩
  intro n hn
  let N : ℕ := 2 * n
  have hN : 0 < N := by omega
  have hsqrt_pos : 0 < √(2 * (n : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have hsqrt_ne : √(2 * (n : ℝ)) ≠ 0 := hsqrt_pos.ne'
  let Q : IncrementTreeWithEdges n → ℝ≥0∞ := fun T =>
    ⨆ (x : I) (y : I), edist (T.scaledContour x) (T.scaledContour y) ^ (1 : ℝ) /
      edist x y ^ ((1 : ℝ) / 4)
  have hpoint : ∀ T : IncrementTreeWithEdges n,
      ENNReal.ofReal (cornerMaxHeight n T : ℝ) ≤
        ENNReal.ofReal (√(2 * (n : ℝ))) * Q T := by
    intro T
    obtain ⟨i, hi_mem, hi_max⟩ := cornerMaxHeight_mem n T
    have hi : i ≤ 2 * n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_mem)
    let s : I := gridTime N hN i (by simpa [N] using hi)
    have hs_mul : (((2 * n : ℕ) : ℝ)) * (s : ℝ) = i := by
      rw [← (show (N : ℝ) = ((2 * n : ℕ) : ℝ) by rfl)]
      exact mul_gridTime N hN i (by simpa [N] using hi)
    have hsc := IncrementTreeWithEdges.scaledContour_apply_of_eq T (i := i) hi hs_mul
    have hHreal : (cornerMaxHeight n T : ℝ) = √(2 * (n : ℝ)) * T.scaledContour s := by
      have htmp : √(2 * (n : ℝ)) * T.scaledContour s =
          ((T.1.contourHeights 0).getD i 0 : ℝ) := by
        rw [hsc, ← mul_assoc, mul_inv_cancel₀ hsqrt_ne, one_mul]
      rw [hi_max]
      exact htmp.symm
    have hed0 : edist (T.scaledContour s) (T.scaledContour 0) =
        ENNReal.ofReal (T.scaledContour s) := by
      rw [scaledContour_zero_local T, edist_dist, Real.dist_eq, sub_zero,
        abs_of_nonneg (T.scaledContour_nonneg s)]
    have hQterm := edist_rpow_le_holder_sup (e := T.scaledContour) (x := s) (y := 0)
      (p := 1) (q := ((1 : ℝ) / 4)) (by norm_num) (by norm_num)
    rw [ENNReal.rpow_one] at hQterm
    have hd_le1 : edist s (0 : I) ^ ((1 : ℝ) / 4) ≤ 1 := by
      have hs0 : edist s (0 : I) = ENNReal.ofReal (s : ℝ) := by
        rw [edist_comm, edist_eq_ofReal_sub_of_le (show (0 : I) ≤ s from s.2.1)]
        simp
      rw [hs0]
      apply ENNReal.rpow_le_one _ (by norm_num)
      simpa using ENNReal.ofReal_le_ofReal s.2.2
    have hleQ : ENNReal.ofReal (T.scaledContour s) ≤ Q T := by
      calc ENNReal.ofReal (T.scaledContour s)
          = edist (T.scaledContour s) (T.scaledContour 0) := hed0.symm
        _ ≤ Q T * edist s (0 : I) ^ ((1 : ℝ) / 4) := hQterm
        _ ≤ Q T * 1 := by gcongr
        _ = Q T := mul_one _
    rw [hHreal, ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left hleQ bot_le
  have hlin : ∫⁻ T : IncrementTreeWithEdges n,
        ENNReal.ofReal (cornerMaxHeight n T : ℝ) ∂
          (uniformLaw (IncrementTreeWithEdges n) : Measure _) ≤
      ENNReal.ofReal (√(2 * (n : ℝ))) * (C : ℝ≥0∞) := by
    calc ∫⁻ T : IncrementTreeWithEdges n,
          ENNReal.ofReal (cornerMaxHeight n T : ℝ) ∂
            (uniformLaw (IncrementTreeWithEdges n) : Measure _)
        ≤ ∫⁻ T : IncrementTreeWithEdges n,
            ENNReal.ofReal (√(2 * (n : ℝ))) * Q T ∂
              (uniformLaw (IncrementTreeWithEdges n) : Measure _) :=
          lintegral_mono fun T => hpoint T
      _ = ENNReal.ofReal (√(2 * (n : ℝ))) *
            ∫⁻ T : IncrementTreeWithEdges n, Q T ∂
              (uniformLaw (IncrementTreeWithEdges n) : Measure _) :=
          lintegral_const_mul _ Measurable.of_discrete
      _ ≤ ENNReal.ofReal (√(2 * (n : ℝ))) * (C : ℝ≥0∞) := by
          gcongr
          exact hC n
  have hlin' : ENNReal.ofReal (∫ T : IncrementTreeWithEdges n,
        (cornerMaxHeight n T : ℝ) ∂
          (uniformLaw (IncrementTreeWithEdges n) : Measure _)) ≤
      ENNReal.ofReal (√(2 * (n : ℝ)) * (C : ℝ)) := by
    rw [show ENNReal.ofReal (∫ T : IncrementTreeWithEdges n,
          (cornerMaxHeight n T : ℝ) ∂
            (uniformLaw (IncrementTreeWithEdges n) : Measure _)) =
        ∫⁻ T : IncrementTreeWithEdges n,
          ENNReal.ofReal (cornerMaxHeight n T : ℝ) ∂
            (uniformLaw (IncrementTreeWithEdges n) : Measure _) from
      (lintegral_uniformLaw_ofReal_eq_integral
        (fun T : IncrementTreeWithEdges n => (cornerMaxHeight n T : ℝ))
        (fun T => Nat.cast_nonneg _)).symm]
    calc ∫⁻ T : IncrementTreeWithEdges n,
          ENNReal.ofReal (cornerMaxHeight n T : ℝ) ∂
            (uniformLaw (IncrementTreeWithEdges n) : Measure _)
        ≤ ENNReal.ofReal (√(2 * (n : ℝ))) * (C : ℝ≥0∞) := hlin
      _ = ENNReal.ofReal (√(2 * (n : ℝ))) * ENNReal.ofReal (C : ℝ) := by
          rw [ENNReal.ofReal_coe_nnreal]
      _ = ENNReal.ofReal (√(2 * (n : ℝ)) * (C : ℝ)) :=
          (ENNReal.ofReal_mul (Real.sqrt_nonneg _)).symm
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlin'

private noncomputable def treeG (n : ℕ) (f : C(I, ℝ) →ᵇ ℂ) : List ℕ → ℂ :=
  fun H => f ((√(2 * (n : ℝ)))⁻¹ • interpolate (2 * n) (fun i => (H.getD i 0 : ℝ)))

private lemma treeG_contour {n : ℕ} (T : IncrementTreeWithEdges n)
    (f : C(I, ℝ) →ᵇ ℂ) :
    treeG n f (T.1.contourHeights 0) = f T.scaledContour := by
  dsimp [treeG]
  rw [IncrementTreeWithEdges.scaledContour, IncrementTreeWithEdges.contourFunction_plane]

private lemma treeG_norm_le {n : ℕ} (f : C(I, ℝ) →ᵇ ℂ) (H : List ℕ) :
    ‖treeG n f H‖ ≤ ‖f‖ :=
  f.norm_coe_le_norm _

private lemma tendsto_c_zero :
    Tendsto (fun n : ℕ => (9 / (8 * (n : ℝ)) : ℝ) ^ ((1 : ℝ) / 4)) atTop (𝓝 0) := by
  have hbase : Tendsto (fun n : ℕ => (9 / 8 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (9 / 8)
  have hlim : Tendsto (fun n : ℕ => ((9 / 8 : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / 4))
      atTop (𝓝 ((0 : ℝ) ^ ((1 : ℝ) / 4))) :=
    (Real.continuousAt_rpow_const 0 ((1 : ℝ) / 4) (Or.inr (by norm_num))).tendsto.comp hbase
  rw [Real.zero_rpow (by norm_num)] at hlim
  refine hlim.congr' (Eventually.of_forall fun n => ?_)
  by_cases hn0 : n = 0
  · subst hn0
    norm_num
  · have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
    congr 1
    field_simp [hnr]

private lemma tendsto_inv_sqrt_two_mul_nat :
    Tendsto (fun n : ℕ => (√(2 * (n : ℝ)))⁻¹) atTop (𝓝 0) := by
  have h2 : Tendsto (fun n : ℕ => 2 * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
  have hsqrt : Tendsto (fun n : ℕ => √(2 * (n : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp h2
  exact hsqrt.inv_tendsto_atTop

private lemma exists_step2_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (t : Fin k → I) (θ : Fin k → ℝ)
      (f : C(I, ℝ) →ᵇ ℂ) (n : ℕ), 1 ≤ n →
      let idx : Fin k → ℕ := fun j => ⌊(((2 * n : ℕ) : ℝ)) * (t j : ℝ)⌋₊
      let w : ℕ → ℝ := treeWeight n idx θ
      let μ : Measure (IncrementTreeWithEdges n) := uniformLaw (IncrementTreeWithEdges n)
      ‖(∫ T : IncrementTreeWithEdges n, f T.scaledContour *
          Complex.exp (Complex.I * ((∑ i ∈ Finset.range (2 * n + 1),
            w i * (((T.1.contourLabels 0).getD i 0 : ℤ) : ℝ) : ℝ) : ℂ)) ∂μ) -
        (∫ T : IncrementTreeWithEdges n, f T.scaledContour *
          (Real.exp (-(T.1.heightForm w / 3)) : ℂ) ∂μ)‖ ≤
        C * ‖f‖ * (∑ j, |θ j|) ^ 4 *
          (((9 / (8 * (n : ℝ)) : ℝ) ^ ((1 : ℝ) / 4)) ^ 2) * (3 / 2) := by
  obtain ⟨C_cexp, hCpos, hCexp⟩ := IncrementTree.exists_norm_integral_cexp_labels_sub_le
  obtain ⟨C_hold, hHold⟩ := exists_lintegral_cornerMaxHeight_le
  refine ⟨C_cexp * (C_hold : ℝ), by positivity, ?_⟩
  intro k t θ f n hn
  dsimp only
  let idx : Fin k → ℕ := fun j => ⌊(((2 * n : ℕ) : ℝ)) * (t j : ℝ)⌋₊
  let w : ℕ → ℝ := treeWeight n idx θ
  let μ : Measure (IncrementTreeWithEdges n) := uniformLaw (IncrementTreeWithEdges n)
  let c : ℝ := (9 / (8 * (n : ℝ)) : ℝ) ^ ((1 : ℝ) / 4)
  let S1 : ℝ := ∑ j, |θ j|
  have hR : ∀ a : Fin k, idx a ≤ 2 * n := fun a => floor_mul_le (2 * n) (by omega) (t a)
  have hc0 : 0 ≤ c := c_nonneg n
  have hS10 : 0 ≤ S1 := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hc := hCexp n (treeG n f) ‖f‖ w (fun H => treeG_norm_le f H)
  have hc' : ‖(∫ T : IncrementTreeWithEdges n, f T.scaledContour *
        Complex.exp (Complex.I * ((∑ i ∈ Finset.range (2 * n + 1),
          w i * (((T.1.contourLabels 0).getD i 0 : ℤ) : ℝ) : ℝ) : ℂ)) ∂μ) -
      (∫ T : IncrementTreeWithEdges n, f T.scaledContour *
        (Real.exp (-(T.1.heightForm w / 3)) : ℂ) ∂μ)‖ ≤
      C_cexp * ‖f‖ * (∑ i ∈ Finset.range (2 * n + 1), |w i|) ^ 2 *
        ∫ T : IncrementTreeWithEdges n, T.1.heightForm w ∂μ := by
    simpa [μ, treeG_contour] using hc
  have hsumw_nonneg : 0 ≤ ∑ i ∈ Finset.range (2 * n + 1), |w i| :=
    Finset.sum_nonneg fun i _ => abs_nonneg _
  have hsumw_le : ∑ i ∈ Finset.range (2 * n + 1), |w i| ≤ c * S1 :=
    sum_abs_treeWeight_le idx θ hR
  have hheight_int : ∫ T : IncrementTreeWithEdges n, T.1.heightForm w ∂μ ≤
      (∑ i ∈ Finset.range (2 * n + 1), |w i|) ^ 2 *
        ∫ T : IncrementTreeWithEdges n, (cornerMaxHeight n T : ℝ) ∂μ := by
    calc ∫ T : IncrementTreeWithEdges n, T.1.heightForm w ∂μ
        ≤ ∫ T : IncrementTreeWithEdges n,
            (∑ i ∈ Finset.range (2 * n + 1), |w i|) ^ 2 *
              (cornerMaxHeight n T : ℝ) ∂μ := by
          exact integral_mono (Integrable.of_finite) (Integrable.of_finite)
            (fun T => heightForm_treeWeight_le T idx θ hR)
      _ = (∑ i ∈ Finset.range (2 * n + 1), |w i|) ^ 2 *
            ∫ T : IncrementTreeWithEdges n, (cornerMaxHeight n T : ℝ) ∂μ := by
          rw [integral_const_mul]
  have hmax_int := hHold n hn
  have hc_sq_sqrt := c_sq_mul_sqrt_eq hn
  have hbound_prod : (∑ i ∈ Finset.range (2 * n + 1), |w i|) ^ 2 *
        ∫ T : IncrementTreeWithEdges n, T.1.heightForm w ∂μ ≤
      S1 ^ 4 * (C_hold : ℝ) * (c ^ 2 * (3 / 2)) := by
    have hstep1 : (∑ i ∈ Finset.range (2 * n + 1), |w i|) ^ 2 *
          ∫ T : IncrementTreeWithEdges n, T.1.heightForm w ∂μ ≤
        (∑ i ∈ Finset.range (2 * n + 1), |w i|) ^ 2 *
          ((∑ i ∈ Finset.range (2 * n + 1), |w i|) ^ 2 *
            (√(2 * (n : ℝ)) * (C_hold : ℝ))) := by
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hsumw_nonneg 2)
      calc ∫ T : IncrementTreeWithEdges n, T.1.heightForm w ∂μ
          ≤ (∑ i ∈ Finset.range (2 * n + 1), |w i|) ^ 2 *
              ∫ T : IncrementTreeWithEdges n, (cornerMaxHeight n T : ℝ) ∂μ := hheight_int
        _ ≤ (∑ i ∈ Finset.range (2 * n + 1), |w i|) ^ 2 *
              (√(2 * (n : ℝ)) * (C_hold : ℝ)) := by
            exact mul_le_mul_of_nonneg_left hmax_int (pow_nonneg hsumw_nonneg 2)
    have hpow_le : (∑ i ∈ Finset.range (2 * n + 1), |w i|) ^ 4 ≤ (c * S1) ^ 4 := by
      have := pow_le_pow_left₀ hsumw_nonneg hsumw_le 4
      simpa [pow_succ] using this
    have hsqrt_nonneg : 0 ≤ √(2 * (n : ℝ)) := Real.sqrt_nonneg _
    have hCnonneg : 0 ≤ (C_hold : ℝ) := C_hold.2
    have hstep2 : (∑ i ∈ Finset.range (2 * n + 1), |w i|) ^ 2 *
          ((∑ i ∈ Finset.range (2 * n + 1), |w i|) ^ 2 *
            (√(2 * (n : ℝ)) * (C_hold : ℝ))) =
        (∑ i ∈ Finset.range (2 * n + 1), |w i|) ^ 4 *
          (√(2 * (n : ℝ)) * (C_hold : ℝ)) := by ring
    have hstep3 : (∑ i ∈ Finset.range (2 * n + 1), |w i|) ^ 4 *
          (√(2 * (n : ℝ)) * (C_hold : ℝ)) ≤
        (c * S1) ^ 4 * (√(2 * (n : ℝ)) * (C_hold : ℝ)) :=
      mul_le_mul_of_nonneg_right hpow_le (mul_nonneg hsqrt_nonneg hCnonneg)
    have hstep4 : (c * S1) ^ 4 * (√(2 * (n : ℝ)) * (C_hold : ℝ)) =
        S1 ^ 4 * (C_hold : ℝ) * (c ^ 2 * (3 / 2)) := by
      have hc4sqrt : c ^ 4 * √(2 * (n : ℝ)) = c ^ 2 * (3 / 2) := by
        calc c ^ 4 * √(2 * (n : ℝ))
            = c ^ 2 * (c ^ 2 * √(2 * (n : ℝ))) := by ring
          _ = c ^ 2 * (3 / 2) := by rw [hc_sq_sqrt]
      calc (c * S1) ^ 4 * (√(2 * (n : ℝ)) * (C_hold : ℝ))
          = S1 ^ 4 * (C_hold : ℝ) * (c ^ 4 * √(2 * (n : ℝ))) := by ring
        _ = S1 ^ 4 * (C_hold : ℝ) * (c ^ 2 * (3 / 2)) := by rw [hc4sqrt]
    linarith
  calc ‖(∫ T : IncrementTreeWithEdges n, f T.scaledContour *
        Complex.exp (Complex.I * ((∑ i ∈ Finset.range (2 * n + 1),
          w i * (((T.1.contourLabels 0).getD i 0 : ℤ) : ℝ) : ℝ) : ℂ)) ∂μ) -
      (∫ T : IncrementTreeWithEdges n, f T.scaledContour *
        (Real.exp (-(T.1.heightForm w / 3)) : ℂ) ∂μ)‖
      ≤ C_cexp * ‖f‖ * (∑ i ∈ Finset.range (2 * n + 1), |w i|) ^ 2 *
          ∫ T : IncrementTreeWithEdges n, T.1.heightForm w ∂μ := hc'
    _ = (C_cexp * ‖f‖) *
          ((∑ i ∈ Finset.range (2 * n + 1), |w i|) ^ 2 *
            ∫ T : IncrementTreeWithEdges n, T.1.heightForm w ∂μ) := by ring
    _ ≤ (C_cexp * ‖f‖) * (S1 ^ 4 * (C_hold : ℝ) * (c ^ 2 * (3 / 2))) := by
        have hfac : 0 ≤ C_cexp * ‖f‖ := mul_nonneg hCpos.le (norm_nonneg f)
        exact mul_le_mul_of_nonneg_left hbound_prod hfac
    _ = (C_cexp * (C_hold : ℝ)) * ‖f‖ * S1 ^ 4 * c ^ 2 * (3 / 2) := by ring

private lemma rpow_identity_step1 {N : ℝ} (hN : 0 < N) :
    ((N)⁻¹) ^ 2 / (N ^ (-(1 : ℝ) / 6)) ^ 11 = N ^ (-(1 : ℝ) / 6) := by
  have hδpow : (N ^ (-(1 : ℝ) / 6)) ^ 11 = N ^ (-(11 : ℝ) / 6) := by
    rw [← Real.rpow_natCast (N ^ (-(1 : ℝ) / 6)) 11]
    rw [← Real.rpow_mul hN.le]
    norm_num
  have hN2 : ((N)⁻¹) ^ 2 = N ^ (-(2 : ℝ)) := by
    rw [Real.rpow_neg hN.le]
    norm_num [inv_pow]
  have h11 : (N ^ (-(11 : ℝ) / 6))⁻¹ = N ^ ((11 : ℝ) / 6) := by
    rw [show -(11 : ℝ) / 6 = -((11 : ℝ) / 6) by norm_num, Real.rpow_neg hN.le, inv_inv]
  rw [hδpow, hN2, div_eq_mul_inv, h11, ← Real.rpow_add hN]
  norm_num

private lemma real_le_delta_add_pow_div {x δ : ℝ} (hx : 0 ≤ x) (hδ : 0 < δ) :
    x ≤ δ + x ^ 12 / δ ^ 11 := by
  by_cases hxδ : x ≤ δ
  · have hnonneg : 0 ≤ x ^ 12 / δ ^ 11 := div_nonneg (pow_nonneg hx 12) (pow_nonneg hδ.le 11)
    linarith
  · have hxgt : δ ≤ x := le_of_not_ge hxδ
    have h1 : δ ^ 11 ≤ x ^ 11 := pow_le_pow_left₀ hδ.le hxgt 11
    have hδ11 : 0 < δ ^ 11 := pow_pos hδ 11
    have hx12 : x * δ ^ 11 ≤ x ^ 12 := by
      calc x * δ ^ 11 ≤ x * x ^ 11 := mul_le_mul_of_nonneg_left h1 hx
        _ = x ^ 12 := by ring
    have hdiv : x ≤ x ^ 12 / δ ^ 11 := by
      rw [le_div_iff₀ hδ11]
      exact hx12
    linarith

private lemma exists_integral_abs_scaledLabels_grid_diff_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (hn : 1 ≤ n) (t : I),
      let μ : Measure (IncrementTreeWithEdges n) := uniformLaw (IncrementTreeWithEdges n)
      let a : I := floorGrid (2 * n) (by omega) t
      ∫ T : IncrementTreeWithEdges n, |T.scaledLabels t - T.scaledLabels a| ∂μ ≤
        C * (((2 * n : ℕ) : ℝ) ^ (-(1 : ℝ) / 6)) := by
  obtain ⟨K, hK⟩ := exists_lintegral_scaledLabels_le
  refine ⟨(K : ℝ) + 1, by positivity, ?_⟩
  intro n hn t
  let N : ℕ := 2 * n
  let hN : 0 < N := by dsimp [N]; omega
  let μ : Measure (IncrementTreeWithEdges n) := uniformLaw (IncrementTreeWithEdges n)
  let a : I := floorGrid N hN t
  let Nreal : ℝ := (N : ℝ)
  have hNreal_pos : 0 < Nreal := by dsimp [Nreal, N]; positivity
  let δ : ℝ := Nreal ^ (-(1 : ℝ) / 6)
  have hδpos : 0 < δ := Real.rpow_pos_of_pos hNreal_pos _
  have ha_mul : Nreal * (a : ℝ) = (⌊Nreal * (t : ℝ)⌋₊ : ℝ) := by
    dsimp [Nreal, a]
    rw [show (N : ℝ) = ((2 * n : ℕ) : ℝ) from rfl]
    exact mul_floorGrid N hN t
  -- lintegral moment bound at t and a
  have hgrid_le : a ≤ t := floorGrid_le N hN t
  have hsub_le : (t : ℝ) - (a : ℝ) ≤ (Nreal)⁻¹ := by
    dsimp [Nreal]
    simpa [N] using floorGrid_sub_le N hN t
  have hed_le : edist t a ≤ ENNReal.ofReal (Nreal⁻¹) := by
    rw [edist_comm, edist_eq_ofReal_sub_of_le hgrid_le]
    exact ENNReal.ofReal_le_ofReal hsub_le
  have hed_pow_le : edist t a ^ (2 : ℝ) ≤ ENNReal.ofReal ((Nreal⁻¹) ^ 2) := by
    calc edist t a ^ (2 : ℝ)
        ≤ (ENNReal.ofReal (Nreal⁻¹)) ^ (2 : ℝ) :=
          ENNReal.rpow_le_rpow hed_le (by norm_num)
      _ = ENNReal.ofReal ((Nreal⁻¹) ^ 2) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
            ENNReal.ofReal_pow (by positivity)]
  have hlin12 : ∫⁻ T : IncrementTreeWithEdges n,
        edist (T.scaledLabels t) (T.scaledLabels a) ^ (12 : ℝ) ∂μ ≤
      (K : ℝ≥0∞) * ENNReal.ofReal ((Nreal⁻¹) ^ 2) := by
    calc ∫⁻ T : IncrementTreeWithEdges n,
          edist (T.scaledLabels t) (T.scaledLabels a) ^ (12 : ℝ) ∂μ
        ≤ (K : ℝ≥0∞) * edist t a ^ (2 : ℝ) := hK n t a
      _ ≤ (K : ℝ≥0∞) * ENNReal.ofReal ((Nreal⁻¹) ^ 2) := by gcongr
  have hint12_real : ∫ T : IncrementTreeWithEdges n,
        |T.scaledLabels t - T.scaledLabels a| ^ 12 ∂μ ≤
      (K : ℝ) * (Nreal⁻¹) ^ 2 := by
    have hlin_eq : ∫⁻ T : IncrementTreeWithEdges n,
          edist (T.scaledLabels t) (T.scaledLabels a) ^ (12 : ℝ) ∂μ =
        ENNReal.ofReal (∫ T : IncrementTreeWithEdges n,
          |T.scaledLabels t - T.scaledLabels a| ^ 12 ∂μ) := by
      have hfun : (fun T : IncrementTreeWithEdges n =>
          edist (T.scaledLabels t) (T.scaledLabels a) ^ (12 : ℝ)) =
          fun T => ENNReal.ofReal (|T.scaledLabels t - T.scaledLabels a| ^ 12) := by
        funext T
        rw [edist_rpow_eq_ofReal_local _ _ (by norm_num)]
        congr 1
        rw [show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [hfun]
      exact lintegral_uniformLaw_ofReal_eq_integral
        (fun T : IncrementTreeWithEdges n => |T.scaledLabels t - T.scaledLabels a| ^ 12)
        (fun T => pow_nonneg (abs_nonneg _) 12)
    have hbound_enn : ENNReal.ofReal (∫ T : IncrementTreeWithEdges n,
          |T.scaledLabels t - T.scaledLabels a| ^ 12 ∂μ) ≤
        ENNReal.ofReal ((K : ℝ) * (Nreal⁻¹) ^ 2) := by
      rw [← hlin_eq]
      calc ∫⁻ T : IncrementTreeWithEdges n,
            edist (T.scaledLabels t) (T.scaledLabels a) ^ (12 : ℝ) ∂μ
          ≤ (K : ℝ≥0∞) * ENNReal.ofReal ((Nreal⁻¹) ^ 2) := hlin12
        _ = ENNReal.ofReal ((K : ℝ) * (Nreal⁻¹) ^ 2) := by
            rw [← ENNReal.ofReal_coe_nnreal]
            exact (ENNReal.ofReal_mul (by positivity)).symm
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hbound_enn
  have hint_abs : ∫ T : IncrementTreeWithEdges n,
        |T.scaledLabels t - T.scaledLabels a| ∂μ ≤
      δ + (1 / δ ^ 11) * ∫ T : IncrementTreeWithEdges n,
        |T.scaledLabels t - T.scaledLabels a| ^ 12 ∂μ := by
    calc ∫ T : IncrementTreeWithEdges n,
          |T.scaledLabels t - T.scaledLabels a| ∂μ
        ≤ ∫ T : IncrementTreeWithEdges n,
            (δ + |T.scaledLabels t - T.scaledLabels a| ^ 12 / δ ^ 11) ∂μ := by
          exact integral_mono (Integrable.of_finite) (Integrable.of_finite)
            (fun T => real_le_delta_add_pow_div (abs_nonneg _) hδpos)
      _ = δ + ∫ T : IncrementTreeWithEdges n,
            |T.scaledLabels t - T.scaledLabels a| ^ 12 / δ ^ 11 ∂μ := by
          rw [integral_add (Integrable.of_finite) (Integrable.of_finite), integral_const]
          simp
      _ = δ + (1 / δ ^ 11) * ∫ T : IncrementTreeWithEdges n,
            |T.scaledLabels t - T.scaledLabels a| ^ 12 ∂μ := by
          congr 1
          have hfun : (fun T : IncrementTreeWithEdges n =>
              |T.scaledLabels t - T.scaledLabels a| ^ 12 / δ ^ 11) =
              fun T => (1 / δ ^ 11) * |T.scaledLabels t - T.scaledLabels a| ^ 12 := by
            funext T; rw [one_div, inv_mul_eq_div]
          rw [hfun, integral_const_mul]
  have hmain : δ + (1 / δ ^ 11) * ∫ T : IncrementTreeWithEdges n,
        |T.scaledLabels t - T.scaledLabels a| ^ 12 ∂μ ≤
      ((K : ℝ) + 1) * Nreal ^ (-(1 : ℝ) / 6) := by
    have h1 : (1 / δ ^ 11) * ∫ T : IncrementTreeWithEdges n,
          |T.scaledLabels t - T.scaledLabels a| ^ 12 ∂μ ≤
        (1 / δ ^ 11) * ((K : ℝ) * (Nreal⁻¹) ^ 2) := by
      refine mul_le_mul_of_nonneg_left hint12_real ?_
      positivity
    have h2 : (1 / δ ^ 11) * ((K : ℝ) * (Nreal⁻¹) ^ 2) =
        (K : ℝ) * Nreal ^ (-(1 : ℝ) / 6) := by
      have hid := rpow_identity_step1 hNreal_pos
      calc (1 / δ ^ 11) * ((K : ℝ) * (Nreal⁻¹) ^ 2)
          = (K : ℝ) * (((Nreal)⁻¹) ^ 2 / δ ^ 11) := by ring
        _ = (K : ℝ) * Nreal ^ (-(1 : ℝ) / 6) := by rw [hid]
    have h3 : δ = Nreal ^ (-(1 : ℝ) / 6) := rfl
    have hK0 : (0 : ℝ) ≤ (K : ℝ) := NNReal.coe_nonneg K
    nlinarith [h1, h2, h3, hK0]
  simpa [Nreal, N] using (hint_abs.trans hmain)

private lemma norm_exp_I_mul_sub_le (x y : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (y : ℂ))‖ ≤
      2 * |x - y| := by
  have hx : Complex.I * (x : ℂ) = (x : ℂ) * Complex.I := mul_comm _ _
  have hy : Complex.I * (y : ℂ) = (y : ℂ) * Complex.I := mul_comm _ _
  have hre :
      (Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (y : ℂ))).re =
        Real.cos x - Real.cos y := by
    simp [hx, hy, Complex.exp_ofReal_mul_I, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  have him :
      (Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (y : ℂ))).im =
        Real.sin x - Real.sin y := by
    simp [hx, hy, Complex.exp_ofReal_mul_I, Complex.sin_ofReal_re]
  have hnorm := Complex.norm_le_abs_re_add_abs_im
    (Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (y : ℂ)))
  rw [hre, him] at hnorm
  have hcos : |Real.cos x - Real.cos y| ≤ |x - y| := by
    have h := Real.lipschitzWith_cos.dist_le_mul x y
    simpa [Real.dist_eq, mul_one] using h
  have hsin : |Real.sin x - Real.sin y| ≤ |x - y| := by
    have h := Real.lipschitzWith_sin.dist_le_mul x y
    simpa [Real.dist_eq, mul_one] using h
  linarith

private lemma exists_step1_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (t : Fin k → I) (θ : Fin k → ℝ)
      (f : C(I, ℝ) →ᵇ ℂ) (n : ℕ) (hn : 1 ≤ n),
      let N : ℕ := 2 * n
      let a : Fin k → I := fun j => floorGrid N (by dsimp [N]; omega) (t j)
      let μ : Measure (IncrementTreeWithEdges n) := uniformLaw (IncrementTreeWithEdges n)
      ‖(∫ T : IncrementTreeWithEdges n, f T.scaledContour *
          Complex.exp (Complex.I * (∑ j, θ j * T.scaledLabels (t j) : ℝ)) ∂μ) -
        (∫ T : IncrementTreeWithEdges n, f T.scaledContour *
          Complex.exp (Complex.I * (∑ j, θ j * T.scaledLabels (a j) : ℝ)) ∂μ)‖ ≤
        C * ‖f‖ * (∑ j, |θ j|) * (((N : ℕ) : ℝ) ^ (-(1 : ℝ) / 6)) := by
  obtain ⟨Cgrid, hCgrid, hgrid⟩ := exists_integral_abs_scaledLabels_grid_diff_le
  refine ⟨2 * Cgrid, by positivity, ?_⟩
  intro k t θ f n hn
  dsimp only
  let N : ℕ := 2 * n
  let hN : 0 < N := by dsimp [N]; omega
  let a : Fin k → I := fun j => floorGrid N hN (t j)
  let μ : Measure (IncrementTreeWithEdges n) := uniformLaw (IncrementTreeWithEdges n)
  let δ : ℝ := ((N : ℕ) : ℝ) ^ (-(1 : ℝ) / 6)
  let S1 : ℝ := ∑ j, |θ j|
  let A : IncrementTreeWithEdges n → ℂ := fun T =>
    f T.scaledContour * Complex.exp (Complex.I * (∑ j, θ j * T.scaledLabels (t j) : ℝ))
  let B : IncrementTreeWithEdges n → ℂ := fun T =>
    f T.scaledContour * Complex.exp (Complex.I * (∑ j, θ j * T.scaledLabels (a j) : ℝ))
  have hpoint : ∀ T : IncrementTreeWithEdges n,
      ‖A T - B T‖ ≤ ‖f‖ * 2 *
        (∑ j, |θ j| * |T.scaledLabels (t j) - T.scaledLabels (a j)|) := by
    intro T
    let x : ℝ := ∑ j, θ j * T.scaledLabels (t j)
    let y : ℝ := ∑ j, θ j * T.scaledLabels (a j)
    have hfac : A T - B T = f T.scaledContour *
        (Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (y : ℂ))) := by
      dsimp [A, B, x, y]
      ring
    have hxy : |x - y| ≤
        ∑ j, |θ j| * |T.scaledLabels (t j) - T.scaledLabels (a j)| := by
      have hsub : x - y = ∑ j, θ j * (T.scaledLabels (t j) - T.scaledLabels (a j)) := by
        dsimp [x, y]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [hsub]
      calc |∑ j, θ j * (T.scaledLabels (t j) - T.scaledLabels (a j))|
          ≤ ∑ j, |θ j * (T.scaledLabels (t j) - T.scaledLabels (a j))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j, |θ j| * |T.scaledLabels (t j) - T.scaledLabels (a j)| := by
            simp_rw [abs_mul]
    rw [hfac, norm_mul]
    calc ‖f T.scaledContour‖ * ‖Complex.exp (Complex.I * (x : ℂ)) -
          Complex.exp (Complex.I * (y : ℂ))‖
        ≤ ‖f‖ * (2 * |x - y|) :=
          mul_le_mul (f.norm_coe_le_norm _) (norm_exp_I_mul_sub_le x y)
            (norm_nonneg _) (norm_nonneg _)
      _ ≤ ‖f‖ * (2 * ∑ j, |θ j| * |T.scaledLabels (t j) - T.scaledLabels (a j)|) := by
          gcongr
      _ = ‖f‖ * 2 * (∑ j, |θ j| * |T.scaledLabels (t j) - T.scaledLabels (a j)|) := by ring
  have hnormint : ‖(∫ T : IncrementTreeWithEdges n, A T ∂μ) -
        (∫ T : IncrementTreeWithEdges n, B T ∂μ)‖ ≤
      ‖f‖ * 2 * ∑ j, |θ j| *
        (∫ T : IncrementTreeWithEdges n, |T.scaledLabels (t j) - T.scaledLabels (a j)| ∂μ) := by
    calc ‖(∫ T : IncrementTreeWithEdges n, A T ∂μ) -
          (∫ T : IncrementTreeWithEdges n, B T ∂μ)‖
        = ‖∫ T : IncrementTreeWithEdges n, (A T - B T) ∂μ‖ := by
            rw [integral_sub Integrable.of_finite Integrable.of_finite]
      _ ≤ ∫ T : IncrementTreeWithEdges n, ‖A T - B T‖ ∂μ :=
            norm_integral_le_integral_norm _
      _ ≤ ∫ T : IncrementTreeWithEdges n, ‖f‖ * 2 *
            (∑ j, |θ j| * |T.scaledLabels (t j) - T.scaledLabels (a j)|) ∂μ :=
            integral_mono Integrable.of_finite Integrable.of_finite hpoint
      _ = ‖f‖ * 2 * ∑ j, |θ j| *
            (∫ T : IncrementTreeWithEdges n,
              |T.scaledLabels (t j) - T.scaledLabels (a j)| ∂μ) := by
            rw [show (∫ T : IncrementTreeWithEdges n, ‖f‖ * 2 *
                  (∑ j, |θ j| * |T.scaledLabels (t j) - T.scaledLabels (a j)|) ∂μ) =
                (‖f‖ * 2) * ∫ T : IncrementTreeWithEdges n,
                  (∑ j, |θ j| * |T.scaledLabels (t j) - T.scaledLabels (a j)|) ∂μ from
              integral_const_mul _ _]
            congr 1
            rw [integral_finsetSum]
            · refine Finset.sum_congr rfl fun j _ => ?_
              rw [integral_const_mul]
            · intro j _
              exact Integrable.of_finite
  have hsum_bound : (∑ j, |θ j| *
        (∫ T : IncrementTreeWithEdges n,
          |T.scaledLabels (t j) - T.scaledLabels (a j)| ∂μ)) ≤ S1 * (Cgrid * δ) := by
    calc ∑ j, |θ j| * (∫ T : IncrementTreeWithEdges n,
            |T.scaledLabels (t j) - T.scaledLabels (a j)| ∂μ)
        ≤ ∑ j, |θ j| * (Cgrid * δ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have h := hgrid n hn (t j)
          have ha_eq : floorGrid (2 * n) (by omega) (t j) = a j := rfl
          rw [ha_eq] at h
          exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
      _ = S1 * (Cgrid * δ) := by
          rw [← Finset.sum_mul]
  have hfinal : ‖(∫ T : IncrementTreeWithEdges n, A T ∂μ) -
        (∫ T : IncrementTreeWithEdges n, B T ∂μ)‖ ≤
      (2 * Cgrid) * ‖f‖ * S1 * δ := by
    calc ‖(∫ T : IncrementTreeWithEdges n, A T ∂μ) -
          (∫ T : IncrementTreeWithEdges n, B T ∂μ)‖
        ≤ ‖f‖ * 2 * ∑ j, |θ j| *
            (∫ T : IncrementTreeWithEdges n,
              |T.scaledLabels (t j) - T.scaledLabels (a j)| ∂μ) := hnormint
      _ = ‖f‖ * 2 * (∑ j, |θ j| *
            (∫ T : IncrementTreeWithEdges n,
              |T.scaledLabels (t j) - T.scaledLabels (a j)| ∂μ)) := by ring
      _ ≤ ‖f‖ * 2 * (S1 * (Cgrid * δ)) := by
          have hfac : 0 ≤ ‖f‖ * 2 := by positivity
          exact mul_le_mul_of_nonneg_left hsum_bound hfac
      _ = (2 * Cgrid) * ‖f‖ * S1 * δ := by ring
  simpa [A, B, S1, δ, N] using hfinal

private lemma heightForm_treeWeight_div_three {n k : ℕ} (hn : 1 ≤ n)
    (T : IncrementTreeWithEdges n) (idx : Fin k → ℕ) (θ : Fin k → ℝ)
    (hR : ∀ a, idx a ≤ 2 * n) :
    T.1.heightForm (treeWeight n idx θ) / 3 = (1 / 2) * gridPhiForm n T idx θ := by
  let c : ℝ := (9 / (8 * (n : ℝ)) : ℝ) ^ ((1 : ℝ) / 4)
  let S : ℝ := ∑ r : Fin k, ∑ s : Fin k,
    θ r * θ s * (IncrementTree.minHeight T.1 (idx r) (idx s) : ℝ)
  have hheight : T.1.heightForm (treeWeight n idx θ) = c ^ 2 * S := by
    dsimp [c, S]
    exact heightForm_treeWeight_eq T idx θ hR
  have hgrid : gridPhiForm n T idx θ = (√(2 * (n : ℝ)))⁻¹ * S := by
    dsimp [gridPhiForm, S]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    ring
  have hc : c ^ 2 / 3 = (1 / 2) * (√(2 * (n : ℝ)))⁻¹ := by
    dsimp [c]
    exact c_sq_div_three_eq hn
  rw [hheight, hgrid]
  calc (c ^ 2 * S) / 3 = (c ^ 2 / 3) * S := by ring
    _ = ((1 / 2) * (√(2 * (n : ℝ)))⁻¹) * S := by rw [hc]
    _ = (1 / 2) * ((√(2 * (n : ℝ)))⁻¹ * S) := by ring

private lemma one_sub_exp_neg_le (t : ℝ) :
    1 - Real.exp (-t) ≤ t := by
  have h := Real.add_one_le_exp (-t)
  linarith

private lemma abs_exp_neg_sub_exp_neg_le_of_le {x y : ℝ} (hxy : x ≤ y) (hx : 0 ≤ x) :
    |Real.exp (-x) - Real.exp (-y)| ≤ |x - y| := by
  have hexp : Real.exp (-y) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by linarith)
  have hdiff_nonneg : 0 ≤ Real.exp (-x) - Real.exp (-y) := by linarith
  have h1 : Real.exp (-x) - Real.exp (-y) =
      Real.exp (-x) * (1 - Real.exp (-(y - x))) := by
    have hmul : Real.exp (-x) * Real.exp (-(y - x)) = Real.exp (-y) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [mul_sub, mul_one, hmul]
  have h2 : Real.exp (-x) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    linarith
  have h3 : 0 ≤ 1 - Real.exp (-(y - x)) := by
    have hexp_ge : Real.exp (-(y - x)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have h4 : 1 - Real.exp (-(y - x)) ≤ y - x := one_sub_exp_neg_le (y - x)
  rw [abs_of_nonneg hdiff_nonneg, abs_of_nonpos (sub_nonpos.mpr hxy)]
  calc Real.exp (-x) - Real.exp (-y)
      = Real.exp (-x) * (1 - Real.exp (-(y - x))) := h1
    _ ≤ 1 * (1 - Real.exp (-(y - x))) := mul_le_mul_of_nonneg_right h2 h3
    _ = 1 - Real.exp (-(y - x)) := one_mul _
    _ ≤ y - x := h4
    _ = -(x - y) := by ring

private lemma abs_exp_neg_sub_exp_neg_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.exp (-x) - Real.exp (-y)| ≤ |x - y| := by
  by_cases hxy : x ≤ y
  · exact abs_exp_neg_sub_exp_neg_le_of_le hxy hx
  · have hyx : y ≤ x := le_of_not_ge hxy
    have h := abs_exp_neg_sub_exp_neg_le_of_le hyx hy
    rw [abs_sub_comm (Real.exp (-x)), abs_sub_comm x y]
    exact h

private lemma step3_norm_bound {k n : ℕ} (hn : 1 ≤ n) (t : Fin k → I) (θ : Fin k → ℝ)
    (f : C(I, ℝ) →ᵇ ℂ) (T : IncrementTreeWithEdges n) :
    let idx : Fin k → ℕ := fun j => ⌊(((2 * n : ℕ) : ℝ)) * (t j : ℝ)⌋₊
    let w : ℕ → ℝ := treeWeight n idx θ
    ‖f T.scaledContour * (Real.exp (-(T.1.heightForm w / 3)) : ℂ) -
      f T.scaledContour * (Real.exp (-(max 0 (intervalMinForm t θ T.scaledContour)) / 2) : ℂ)‖ ≤
      ‖f‖ * ((∑ j, |θ j|) ^ 2 * (√(2 * (n : ℝ)))⁻¹ / 2) := by
  dsimp only
  let idx : Fin k → ℕ := fun j => ⌊(((2 * n : ℕ) : ℝ)) * (t j : ℝ)⌋₊
  let w : ℕ → ℝ := treeWeight n idx θ
  let e : C(I, ℝ) := T.scaledContour
  let gridPhi : ℝ := gridPhiForm n T idx θ
  let phi : ℝ := intervalMinForm t θ e
  let x : ℝ := gridPhi / 2
  let y : ℝ := max 0 phi / 2
  have hR : ∀ a, idx a ≤ 2 * n := fun a => floor_mul_le (2 * n) (by omega) (t a)
  have hheight_eq : T.1.heightForm w / 3 = x := by
    have h := heightForm_treeWeight_div_three hn T idx θ hR
    dsimp [w, x, gridPhi]
    rw [h]
    ring
  have hx_nonneg : 0 ≤ x := by
    rw [← hheight_eq]
    exact div_nonneg (T.1.heightForm_nonneg w) (by norm_num)
  have hy_nonneg : 0 ≤ y := div_nonneg (le_max_left _ _) (by norm_num)
  have hgrid_nonneg : 0 ≤ gridPhi := by
    have := hheight_eq
    dsimp [x] at this
    nlinarith
  have hphi_diff : |gridPhi - phi| ≤ (∑ j, |θ j|) ^ 2 * (√(2 * (n : ℝ)))⁻¹ := by
    rw [abs_sub_comm]
    dsimp [gridPhi, phi, e, idx]
    exact abs_intervalMinForm_sub_gridPhi_le hn T t θ
  have hmax_diff : |gridPhi - max 0 phi| ≤ |gridPhi - phi| := by
    have hmax := abs_max_sub_max_le_abs gridPhi phi 0
    rw [max_comm gridPhi 0, max_comm phi 0] at hmax
    rwa [max_eq_right hgrid_nonneg] at hmax
  have hxy : |x - y| ≤ (∑ j, |θ j|) ^ 2 * (√(2 * (n : ℝ)))⁻¹ / 2 := by
    have hxy_eq : x - y = (gridPhi - max 0 phi) / 2 := by
      dsimp [x, y]; ring
    rw [hxy_eq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right (hmax_diff.trans hphi_diff) (by norm_num)
  have hcomplex : f T.scaledContour * (Real.exp (-(T.1.heightForm w / 3)) : ℂ) -
        f T.scaledContour * (Real.exp (-(max 0 (intervalMinForm t θ T.scaledContour)) / 2) : ℂ) =
      f T.scaledContour * ((Real.exp (-x) : ℂ) - (Real.exp (-y) : ℂ)) := by
    rw [hheight_eq]
    dsimp [y, phi, e]
    ring_nf
  rw [hcomplex, norm_mul]
  have hexp : ‖(Real.exp (-x) : ℂ) - (Real.exp (-y) : ℂ)‖ ≤ |x - y| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact abs_exp_neg_sub_exp_neg_le hx_nonneg hy_nonneg
  calc ‖f T.scaledContour‖ * ‖(Real.exp (-x) : ℂ) - (Real.exp (-y) : ℂ)‖
      ≤ ‖f‖ * |x - y| :=
        mul_le_mul (f.norm_coe_le_norm _) hexp (norm_nonneg _) (norm_nonneg _)
    _ ≤ ‖f‖ * ((∑ j, |θ j|) ^ 2 * (√(2 * (n : ℝ)))⁻¹ / 2) := by gcongr

private lemma integral_scaledCodeLaw_eq (n : ℕ)
    (G : C(I, ℝ) × C(I, ℝ) → ℂ) (hG : Continuous G) :
    ∫ p, G p ∂(scaledCodeLaw n : Measure _) =
      ∫ T : IncrementTreeWithEdges n, G T.scaledCode
        ∂(uniformLaw (IncrementTreeWithEdges n) : Measure _) := by
  rw [scaledCodeLaw, ProbabilityMeasure.toMeasure_map]
  exact integral_map Measurable.of_discrete.aemeasurable hG.aestronglyMeasurable

private lemma grid_exponent_eq {k n : ℕ} (hn : 1 ≤ n) (T : IncrementTreeWithEdges n)
    (t : Fin k → I) (θ : Fin k → ℝ) :
    let N : ℕ := 2 * n
    let hN : 0 < N := by dsimp [N]; omega
    let idx : Fin k → ℕ := fun j => ⌊(((2 * n : ℕ) : ℝ)) * (t j : ℝ)⌋₊
    let a : Fin k → I := fun j => floorGrid N hN (t j)
    ∑ i ∈ Finset.range (2 * n + 1), treeWeight n idx θ i *
        (((T.1.contourLabels 0).getD i 0 : ℤ) : ℝ) =
      ∑ j, θ j * T.scaledLabels (a j) := by
  dsimp only
  let N : ℕ := 2 * n
  let hN : 0 < N := by dsimp [N]; omega
  let idx : Fin k → ℕ := fun j => ⌊(((2 * n : ℕ) : ℝ)) * (t j : ℝ)⌋₊
  let a : Fin k → I := fun j => floorGrid N hN (t j)
  have hR : ∀ j : Fin k, idx j ≤ 2 * n := fun j => floor_mul_le (2 * n) (by omega) (t j)
  rw [sum_treeWeight_mul_label T idx θ hR]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hs : (((2 * n : ℕ) : ℝ)) * (a j : ℝ) = idx j := by
    rw [show (((2 * n : ℕ) : ℝ)) = (N : ℝ) from rfl]
    dsimp [a, N, idx]
    exact mul_floorGrid (2 * n) hN (t j)
  rw [IncrementTreeWithEdges.scaledLabels_apply_of_eq T (hR j) hs]
  ring_nf

private lemma ae_intervalMinForm_nonneg {k : ℕ} (t : Fin k → I) (θ : Fin k → ℝ) :
    ∀ᵐ e ∂(StandardBrownianExcursion.law : Measure C(I, ℝ)),
      0 ≤ intervalMinForm t θ e := by
  let S1 : ℝ := ∑ j, |θ j|
  have hδ_tendsto : Tendsto (fun n : ℕ => S1 ^ 2 * (√(2 * (n : ℝ)))⁻¹) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := S1 ^ 2)).mul tendsto_inv_sqrt_two_mul_nat
    simpa using h
  have hU_null : ∀ m : ℕ,
      (StandardBrownianExcursion.law : Measure C(I, ℝ))
        {e | intervalMinForm t θ e < -(1 / ((m : ℝ) + 1))} = 0 := by
    intro m
    let ε : ℝ := 1 / ((m : ℝ) + 1)
    have hε : 0 < ε := by dsimp [ε]; positivity
    let U : Set C(I, ℝ) := {e | intervalMinForm t θ e < -ε}
    have hUopen : IsOpen U := isOpen_Iio.preimage (continuous_intervalMinForm t θ)
    have hport := ProbabilityMeasure.le_liminf_measure_open_of_tendsto
      (tendsto_scaledCodeLaw_fst) hUopen
    have hzero_event : ∀ᶠ n in atTop,
        (((scaledCodeLaw n).map Prod.fst : ProbabilityMeasure C(I, ℝ)) :
          Measure C(I, ℝ)) U = 0 := by
      filter_upwards [eventually_ge_atTop 1, hδ_tendsto.eventually (Iio_mem_nhds hε)]
        with n hn hδlt
      let N : ℕ := 2 * n
      let hN : 0 < N := by dsimp [N]; omega
      let idx : Fin k → ℕ := fun j => ⌊(((2 * n : ℕ) : ℝ)) * (t j : ℝ)⌋₊
      let w : ℕ → ℝ := treeWeight n idx θ
      have hR : ∀ a, idx a ≤ 2 * n := fun a => floor_mul_le (2 * n) (by omega) (t a)
      have hpre_empty :
          (fun T : IncrementTreeWithEdges n => T.scaledContour) ⁻¹' U = ∅ := by
        ext T
        simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        intro hmem
        have hdi := abs_intervalMinForm_sub_gridPhi_le (n := n) hn T t θ
        have hg0 : 0 ≤ gridPhiForm n T idx θ := by
          have hdiv := heightForm_treeWeight_div_three hn T idx θ hR
          have hh := T.1.heightForm_nonneg w
          dsimp [w] at hh
          linarith
        have hlow : - (S1 ^ 2 * (√(2 * (n : ℝ)))⁻¹) ≤
            intervalMinForm t θ T.scaledContour := by
          have h1 := (abs_le.mp hdi).1
          linarith
        have hmem' : intervalMinForm t θ T.scaledContour < -ε := hmem
        linarith
      rw [scaledCodeLaw_fst_eq_map n,
        Measure.map_apply Measurable.of_discrete hUopen.measurableSet, hpre_empty,
        measure_empty]
    have htoward0 : Tendsto (fun n : ℕ =>
        (((scaledCodeLaw n).map Prod.fst : ProbabilityMeasure C(I, ℝ)) :
          Measure C(I, ℝ)) U) atTop (𝓝 0) := by
      have hconst : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0) := tendsto_const_nhds
      exact hconst.congr' (hzero_event.mono fun n hn => hn.symm)
    have hliminf : atTop.liminf (fun n : ℕ =>
        (((scaledCodeLaw n).map Prod.fst : ProbabilityMeasure C(I, ℝ)) :
          Measure C(I, ℝ)) U) = 0 := htoward0.liminf_eq
    have hlezero : (StandardBrownianExcursion.law : Measure C(I, ℝ))
        {e | intervalMinForm t θ e < -(1 / ((m : ℝ) + 1))} ≤ 0 := by
      change (StandardBrownianExcursion.law : Measure C(I, ℝ)) U ≤ 0
      calc (StandardBrownianExcursion.law : Measure C(I, ℝ)) U
          ≤ atTop.liminf (fun n : ℕ =>
              (((scaledCodeLaw n).map Prod.fst : ProbabilityMeasure C(I, ℝ)) :
                Measure C(I, ℝ)) U) := hport
        _ = 0 := hliminf
    exact le_antisymm hlezero bot_le
  have hbad : (StandardBrownianExcursion.law : Measure C(I, ℝ))
      {e | intervalMinForm t θ e < 0} = 0 := by
    let Bad : Set C(I, ℝ) := {e | intervalMinForm t θ e < 0}
    have hcover : Bad ⊆ ⋃ m : ℕ,
        {e | intervalMinForm t θ e < -(1 / ((m : ℝ) + 1))} := by
      intro e he
      have he' : intervalMinForm t θ e < 0 := he
      have hε : 0 < -intervalMinForm t θ e := by linarith
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
      refine Set.mem_iUnion.mpr ⟨m, ?_⟩
      simp only [Set.mem_ofPred_eq] at hm ⊢
      linarith [he']
    exact measure_mono_null hcover (measure_iUnion_null hU_null)
  exact ae_iff.mpr (by simpa [not_le] using hbad)

/-- **The labels of a uniform tree at given times, jointly with its contour.** For a bounded
continuous function `f` of the contour, the mean of `f` times the characteristic function of the
labels at the times `t j` converges to the corresponding mean for the Brownian excursion `e` and the
centred Gaussian vector with covariance `min e` over the interval between `t i` and `t j`. -/
theorem tendsto_integral_scaledCode_cexp {k : ℕ} (t : Fin k → I) (θ : Fin k → ℝ)
    (f : C(I, ℝ) →ᵇ ℂ) :
    Tendsto (fun n : ℕ => ∫ p, f p.1 * Complex.exp (Complex.I * (∑ j, θ j * p.2 (t j) : ℝ))
        ∂(scaledCodeLaw n : Measure (C(I, ℝ) × C(I, ℝ))))
      atTop (𝓝 (∫ e, f e *
        (Real.exp (-(∑ i, ∑ j, θ i * θ j * Coding.intervalMin e (t i) (t j)) / 2) : ℂ)
        ∂(StandardBrownianExcursion.law : Measure C(I, ℝ)))) := by
  let S1 : ℝ := ∑ j, |θ j|
  let A : ℕ → ℂ := fun n =>
    ∫ p, f p.1 * Complex.exp (Complex.I * (∑ j, θ j * p.2 (t j) : ℝ))
      ∂(scaledCodeLaw n : Measure (C(I, ℝ) × C(I, ℝ)))
  let U : ℕ → ℂ := fun n =>
    ∫ T : IncrementTreeWithEdges n, f T.scaledContour *
      Complex.exp (Complex.I * (∑ j, θ j * T.scaledLabels (t j) : ℝ))
      ∂(uniformLaw (IncrementTreeWithEdges n) : Measure _)
  let B : ℕ → ℂ := fun n =>
    let idx : Fin k → ℕ := fun j => ⌊(((2 * n : ℕ) : ℝ)) * (t j : ℝ)⌋₊
    let w : ℕ → ℝ := treeWeight n idx θ
    ∫ T : IncrementTreeWithEdges n, f T.scaledContour *
      Complex.exp (Complex.I * ((∑ i ∈ Finset.range (2 * n + 1),
        w i * (((T.1.contourLabels 0).getD i 0 : ℤ) : ℝ) : ℝ) : ℂ))
      ∂(uniformLaw (IncrementTreeWithEdges n) : Measure _)
  let H : ℕ → ℂ := fun n =>
    let idx : Fin k → ℕ := fun j => ⌊(((2 * n : ℕ) : ℝ)) * (t j : ℝ)⌋₊
    let w : ℕ → ℝ := treeWeight n idx θ
    ∫ T : IncrementTreeWithEdges n, f T.scaledContour *
      (Real.exp (-(T.1.heightForm w / 3)) : ℂ)
      ∂(uniformLaw (IncrementTreeWithEdges n) : Measure _)
  let D : ℕ → ℂ := fun n =>
    ∫ T : IncrementTreeWithEdges n, f T.scaledContour *
      (Real.exp (-(max 0 (intervalMinForm t θ T.scaledContour)) / 2) : ℂ)
      ∂(uniformLaw (IncrementTreeWithEdges n) : Measure _)
  have hsum_cont : Continuous (fun p : C(I, ℝ) × C(I, ℝ) => ∑ j, θ j * p.2 (t j)) := by
    refine continuous_finsetSum _ fun j _ => ?_
    exact continuous_const.mul ((continuous_eval_const (t j)).comp continuous_snd)
  have hGcont : Continuous (fun p : C(I, ℝ) × C(I, ℝ) =>
      f p.1 * Complex.exp (Complex.I * (∑ j, θ j * p.2 (t j) : ℝ))) := by
    refine (f.continuous.comp continuous_fst).mul ?_
    exact Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp hsum_cont))
  have hAeq : ∀ n, A n = U n := by
    intro n
    exact integral_scaledCodeLaw_eq n
      (fun p : C(I, ℝ) × C(I, ℝ) =>
        f p.1 * Complex.exp (Complex.I * (∑ j, θ j * p.2 (t j) : ℝ))) hGcont
  obtain ⟨C1, hC1nonneg, hstep1⟩ := exists_step1_bound
  obtain ⟨C2, hC2nonneg, hstep2⟩ := exists_step2_bound
  have hUB_bound : ∀ n : ℕ, 1 ≤ n →
      ‖U n - B n‖ ≤ C1 * ‖f‖ * S1 *
        (((2 * n : ℕ) : ℝ) ^ (-(1 : ℝ) / 6)) := by
    intro n hn
    let N : ℕ := 2 * n
    let hN : 0 < N := by dsimp [N]; omega
    let idx : Fin k → ℕ := fun j => ⌊(((2 * n : ℕ) : ℝ)) * (t j : ℝ)⌋₊
    let a : Fin k → I := fun j => floorGrid N hN (t j)
    have hCint_eq :
        (∫ T : IncrementTreeWithEdges n, f T.scaledContour *
            Complex.exp (Complex.I * (∑ j, θ j * T.scaledLabels (a j) : ℝ))
            ∂(uniformLaw (IncrementTreeWithEdges n) : Measure _)) = B n := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun T => ?_)
      have hgrid := grid_exponent_eq hn T t θ
      dsimp [B, idx, a, N, hN]
      rw [hgrid]
    have h1 := hstep1 k t θ f n hn
    dsimp only at h1
    calc ‖U n - B n‖
        = ‖U n - (∫ T : IncrementTreeWithEdges n, f T.scaledContour *
            Complex.exp (Complex.I * (∑ j, θ j * T.scaledLabels (a j) : ℝ))
            ∂(uniformLaw (IncrementTreeWithEdges n) : Measure _))‖ := by rw [hCint_eq]
      _ ≤ C1 * ‖f‖ * S1 * (((N : ℕ) : ℝ) ^ (-(1 : ℝ) / 6)) := by
          simpa [U, N, S1, a, hN] using h1
  have hUB_norm : Tendsto (fun n : ℕ => ‖U n - B n‖) atTop (𝓝 0) := by
    have hbound_tendsto : Tendsto (fun n : ℕ => C1 * ‖f‖ * S1 *
        (((2 * n : ℕ) : ℝ) ^ (-(1 : ℝ) / 6))) atTop (𝓝 0) := by
      have hpow : Tendsto (fun n : ℕ => (((2 * n : ℕ) : ℝ) ^ (-(1 : ℝ) / 6)))
          atTop (𝓝 0) := by
        have hscale : Tendsto (fun n : ℕ => 2 * (n : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
        have hneg : Tendsto (fun x : ℝ => x ^ (-(1 : ℝ) / 6)) atTop (𝓝 0) := by
          simpa [show (-(1 : ℝ) / 6) = -((1 : ℝ) / 6) by norm_num]
            using (tendsto_rpow_neg_atTop (y := (1 : ℝ) / 6) (by norm_num))
        have hcomp := hneg.comp hscale
        refine hcomp.congr' (Eventually.of_forall fun n => ?_)
        change (2 * (n : ℝ)) ^ (-(1 : ℝ) / 6) = (((2 * n : ℕ) : ℝ) ^ (-(1 : ℝ) / 6))
        have hbase : 2 * (n : ℝ) = ((2 * n : ℕ) : ℝ) := by push_cast; ring
        rw [hbase]
      have hconst : Tendsto (fun _ : ℕ => C1 * ‖f‖ * S1) atTop
          (𝓝 (C1 * ‖f‖ * S1)) := tendsto_const_nhds
      simpa using hconst.mul hpow
    exact squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _)
      (eventually_atTop.mpr ⟨1, fun n hn => hUB_bound n hn⟩) hbound_tendsto
  have hUB : Tendsto (fun n : ℕ => U n - B n) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hUB_norm
  have hBH_bound : ∀ n : ℕ, 1 ≤ n →
      ‖B n - H n‖ ≤ C2 * ‖f‖ * S1 ^ 4 *
        (((9 / (8 * (n : ℝ)) : ℝ) ^ ((1 : ℝ) / 4)) ^ 2) * (3 / 2) := by
    intro n hn
    have h2 := hstep2 k t θ f n hn
    dsimp only at h2
    simpa [B, H, S1] using h2
  have hBH_norm : Tendsto (fun n : ℕ => ‖B n - H n‖) atTop (𝓝 0) := by
    have hc2_tendsto : Tendsto (fun n : ℕ =>
        (((9 / (8 * (n : ℝ)) : ℝ) ^ ((1 : ℝ) / 4)) ^ 2)) atTop (𝓝 0) := by
      have h := tendsto_c_zero.mul tendsto_c_zero
      simpa [sq] using h
    have hbound_tendsto : Tendsto (fun n : ℕ => C2 * ‖f‖ * S1 ^ 4 *
        (((9 / (8 * (n : ℝ)) : ℝ) ^ ((1 : ℝ) / 4)) ^ 2) * (3 / 2)) atTop (𝓝 0) := by
      have hconst : Tendsto (fun _ : ℕ => C2 * ‖f‖ * S1 ^ 4 * (3 / 2)) atTop
          (𝓝 (C2 * ‖f‖ * S1 ^ 4 * (3 / 2))) := tendsto_const_nhds
      simpa [mul_assoc, mul_comm, mul_left_comm] using hconst.mul hc2_tendsto
    exact squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _)
      (eventually_atTop.mpr ⟨1, fun n hn => hBH_bound n hn⟩) hbound_tendsto
  have hBH : Tendsto (fun n : ℕ => B n - H n) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hBH_norm
  have hHD_bound : ∀ n : ℕ, 1 ≤ n →
      ‖H n - D n‖ ≤ ‖f‖ * (S1 ^ 2 * (√(2 * (n : ℝ)))⁻¹ / 2) := by
    intro n hn
    let idx : Fin k → ℕ := fun j => ⌊(((2 * n : ℕ) : ℝ)) * (t j : ℝ)⌋₊
    let w : ℕ → ℝ := treeWeight n idx θ
    let μ : Measure (IncrementTreeWithEdges n) := uniformLaw (IncrementTreeWithEdges n)
    let FH : IncrementTreeWithEdges n → ℂ := fun T =>
      f T.scaledContour * (Real.exp (-(T.1.heightForm (treeWeight n idx θ) / 3)) : ℂ)
    let FD : IncrementTreeWithEdges n → ℂ := fun T =>
      f T.scaledContour *
        (Real.exp (-(max 0 (intervalMinForm t θ T.scaledContour)) / 2) : ℂ)
    have hHD_eq : H n = ∫ T : IncrementTreeWithEdges n, FH T ∂μ := rfl
    have hD_eq : D n = ∫ T : IncrementTreeWithEdges n, FD T ∂μ := rfl
    rw [hHD_eq, hD_eq]
    calc ‖(∫ T : IncrementTreeWithEdges n, FH T ∂μ) -
          (∫ T : IncrementTreeWithEdges n, FD T ∂μ)‖
        = ‖∫ T : IncrementTreeWithEdges n, (FH T - FD T) ∂μ‖ := by
            rw [integral_sub Integrable.of_finite Integrable.of_finite]
      _ ≤ ∫ T : IncrementTreeWithEdges n, ‖FH T - FD T‖ ∂μ :=
            norm_integral_le_integral_norm _
      _ ≤ ∫ T : IncrementTreeWithEdges n,
            ‖f‖ * (S1 ^ 2 * (√(2 * (n : ℝ)))⁻¹ / 2) ∂μ := by
            refine integral_mono Integrable.of_finite Integrable.of_finite fun T => ?_
            have := step3_norm_bound hn t θ f T
            simpa [FH, FD, S1, idx, w] using this
      _ = ‖f‖ * (S1 ^ 2 * (√(2 * (n : ℝ)))⁻¹ / 2) := by
            rw [integral_const, probReal_univ, one_smul]
  have hHD_norm : Tendsto (fun n : ℕ => ‖H n - D n‖) atTop (𝓝 0) := by
    have hbound_tendsto : Tendsto (fun n : ℕ =>
        ‖f‖ * (S1 ^ 2 * (√(2 * (n : ℝ)))⁻¹ / 2)) atTop (𝓝 0) := by
      have hconst : Tendsto (fun _ : ℕ => ‖f‖ * (S1 ^ 2 / 2)) atTop
          (𝓝 (‖f‖ * (S1 ^ 2 / 2))) := tendsto_const_nhds
      have h := hconst.mul tendsto_inv_sqrt_two_mul_nat
      simpa [mul_assoc, mul_comm, mul_left_comm, div_eq_mul_inv] using h
    exact squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _)
      (eventually_atTop.mpr ⟨1, fun n hn => hHD_bound n hn⟩) hbound_tendsto
  have hHD : Tendsto (fun n : ℕ => H n - D n) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hHD_norm
  obtain ⟨g, hg⟩ := phiPlus_bcf t θ f
  have hDlim_raw := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto
    (Ω := C(I, ℝ)) ℂ).mp tendsto_scaledCodeLaw_fst g
  have hDlim : Tendsto D atTop
      (𝓝 (∫ e, g e ∂(StandardBrownianExcursion.law : Measure C(I, ℝ)))) := by
    refine hDlim_raw.congr' (Eventually.of_forall fun n => ?_)
    rw [scaledCodeLaw_fst_eq_map n]
    rw [integral_map Measurable.of_discrete.aemeasurable g.continuous.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards with T
    rw [hg (T.scaledContour)]
  have hsum : Tendsto (fun n : ℕ => (U n - B n) + (B n - H n) + (H n - D n))
      atTop (𝓝 0) := by
    simpa using (hUB.add hBH).add hHD
  have hcombined := hsum.add hDlim
  have heq : (fun n : ℕ => ((U n - B n) + (B n - H n) + (H n - D n)) + D n) = U := by
    funext n
    ring_nf
  rw [heq, zero_add] at hcombined
  have hg_target : (∫ e, g e ∂(StandardBrownianExcursion.law : Measure C(I, ℝ))) =
      ∫ e, f e * (Real.exp (-(intervalMinForm t θ e) / 2) : ℂ)
        ∂(StandardBrownianExcursion.law : Measure C(I, ℝ)) := by
    apply integral_congr_ae
    filter_upwards [ae_intervalMinForm_nonneg t θ] with e he
    rw [hg e]
    have hmax : max 0 (intervalMinForm t θ e) = intervalMinForm t θ e := max_eq_right he
    rw [hmax]
  have hgoal : Tendsto U atTop
      (𝓝 (∫ e, f e * (Real.exp (-(intervalMinForm t θ e) / 2) : ℂ)
        ∂(StandardBrownianExcursion.law : Measure C(I, ℝ)))) := by
    rwa [hg_target] at hcombined
  have hres : Tendsto A atTop
      (𝓝 (∫ e, f e * (Real.exp (-(intervalMinForm t θ e) / 2) : ℂ)
        ∂(StandardBrownianExcursion.law : Measure C(I, ℝ)))) :=
    hgoal.congr' (Eventually.of_forall fun n => (hAeq n).symm)
  simpa [A, intervalMinForm] using hres

end BrownianMap

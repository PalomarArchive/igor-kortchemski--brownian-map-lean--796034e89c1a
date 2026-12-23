/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Limits.TripleLaw
public import BrownianMap.Quadrangulations.Graft
public import BrownianMap.Quadrangulations.GraftContour
public import BrownianMap.Quadrangulations.GraftDistance
public import BrownianMap.Quadrangulations.Interpolation
public import BrownianMap.Snake.ScaledCode
public import BrownianMap.Geodesics.RadialJump

/-!
# Relations between a tree and the tree without a grafted part in the limit

We pass to the limit the relations between a tree obtained by grafting and the tree with the
grafted part removed.
-/

@[expose] public section

open Filter Topology Set
open scoped unitInterval

namespace BrownianMap

section Helpers

/-- The grid point `i / N` of the unit interval, with value `0` when `N = 0`. -/
private noncomputable def cornerTime (N i : ℕ) (hi : i ≤ N) : I :=
  ⟨(i : ℝ) / (N : ℝ), by
    constructor
    · positivity
    · rcases eq_or_ne N 0 with hN | hN
      · subst hN
        have hi0 : i = 0 := Nat.le_zero.mp hi
        simp [hi0]
      · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN))]
        exact_mod_cast hi⟩

private lemma coe_cornerTime (N i : ℕ) (hi : i ≤ N) :
    (cornerTime N i hi : ℝ) = (i : ℝ) / (N : ℝ) := rfl

private lemma mul_coe_cornerTime (N i : ℕ) (hi : i ≤ N) :
    (N : ℝ) * (cornerTime N i hi : ℝ) = (i : ℝ) := by
  rw [coe_cornerTime]
  rcases eq_or_ne N 0 with hN | hN
  · subst hN
    have hi0 : i = 0 := Nat.le_zero.mp hi
    subst hi0
    simp
  · exact mul_div_cancel₀ (i : ℝ) (Nat.cast_ne_zero.mpr hN)

private lemma tendsto_cornerTime {N r : ℕ → ℕ} {s : I} (hr : ∀ j, r j ≤ N j)
    (h : Tendsto (fun j => (r j : ℝ) / (N j : ℝ)) atTop (𝓝 (s : ℝ))) :
    Tendsto (fun j => cornerTime (N j) (r j) (hr j)) atTop (𝓝 s) := by
  rw [tendsto_subtype_rng]
  simpa only [coe_cornerTime] using h

private lemma tendsto_scaledContour_corner {n : ℕ → ℕ}
    {U : ∀ j, IncrementTreeWithEdges (n j)} {e : C(I, ℝ)}
    (he : Tendsto (fun j => (U j).scaledContour) atTop (𝓝 e))
    {r : ℕ → ℕ} (hr : ∀ j, r j ≤ 2 * n j) {s : I}
    (hs : Tendsto (fun j => (r j : ℝ) / ((2 * n j : ℕ) : ℝ)) atTop (𝓝 (s : ℝ))) :
    Tendsto (fun j => (√(2 * n j))⁻¹ *
        (((U j).1.contourHeights 0).getD (r j) 0 : ℝ)) atTop (𝓝 (e s)) := by
  have hx := tendsto_cornerTime (N := fun j => 2 * n j) hr hs
  have h := he.eval hx
  refine h.congr' (Eventually.of_forall fun j => ?_)
  rw [IncrementTreeWithEdges.scaledContour_apply_of_eq (U j) (hr j)
    (mul_coe_cornerTime _ _ _)]

private lemma tendsto_scaledLabels_corner {n : ℕ → ℕ}
    {U : ∀ j, IncrementTreeWithEdges (n j)} {z : C(I, ℝ)}
    (hz : Tendsto (fun j => (U j).scaledLabels) atTop (𝓝 z))
    {r : ℕ → ℕ} (hr : ∀ j, r j ≤ 2 * n j) {s : I}
    (hs : Tendsto (fun j => (r j : ℝ) / ((2 * n j : ℕ) : ℝ)) atTop (𝓝 (s : ℝ))) :
    Tendsto (fun j => distanceScale (n j) * (((U j).1.contourLabels 0).getD (r j) 0 : ℝ))
      atTop (𝓝 (z s)) := by
  have hx := tendsto_cornerTime (N := fun j => 2 * n j) hr hs
  have h := hz.eval hx
  refine h.congr' (Eventually.of_forall fun j => ?_)
  rw [IncrementTreeWithEdges.scaledLabels_apply_of_eq (U j) (hr j)
    (mul_coe_cornerTime _ _ _)]
  rfl

private lemma tendsto_scaledDist_corner {n : ℕ → ℕ}
    {U : ∀ j, IncrementTreeWithEdges (n j)} {D : C(I × I, ℝ)}
    (hD : Tendsto (fun j => (U j).scaledDist) atTop (𝓝 D))
    {r r' : ℕ → ℕ} (hr : ∀ j, r j ≤ 2 * n j)
    (hr' : ∀ j, r' j ≤ 2 * n j) {s t : I}
    (hs : Tendsto (fun j => (r j : ℝ) / ((2 * n j : ℕ) : ℝ)) atTop (𝓝 (s : ℝ)))
    (ht : Tendsto (fun j => (r' j : ℝ) / ((2 * n j : ℕ) : ℝ)) atTop (𝓝 (t : ℝ))) :
    Tendsto (fun j => distanceScale (n j) * ((U j).1.mapDist (r j) (r' j) : ℝ))
      atTop (𝓝 (D (s, t))) := by
  have hx := tendsto_cornerTime (N := fun j => 2 * n j) hr hs
  have hy := tendsto_cornerTime (N := fun j => 2 * n j) hr' ht
  have h := hD.eval (hx.prodMk_nhds hy)
  refine h.congr' (Eventually.of_forall fun j => ?_)
  rw [IncrementTreeWithEdges.scaledDist, ContinuousMap.smul_apply,
    interpolate₂_apply_of_eq _ (hr j) (hr' j)
      (mul_coe_cornerTime _ _ _) (mul_coe_cornerTime _ _ _)]
  simp [smul_eq_mul]

private lemma tent_nonneg (x : ℝ) : 0 ≤ tent x := by
  unfold tent
  exact le_max_left _ _

private lemma tent_eq_one_sub {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : tent x = 1 - x := by
  unfold tent
  rw [abs_of_nonneg h0]
  exact max_eq_right (by linarith)

private lemma tent_eq_one_add {x : ℝ} (h0 : -1 ≤ x) (h1 : x ≤ 0) : tent x = 1 + x := by
  unfold tent
  rw [abs_of_nonpos h1]
  simp only [sub_neg_eq_add]
  exact max_eq_right (by linarith)

private lemma tent_eq_zero_of_le_neg_one {x : ℝ} (h : x ≤ -1) : tent x = 0 := by
  unfold tent
  rw [abs_of_nonpos (by linarith)]
  exact max_eq_left (by linarith)

private lemma tent_eq_zero_of_one_le {x : ℝ} (h : 1 ≤ x) : tent x = 0 := by
  unfold tent
  rw [abs_of_nonneg (by linarith)]
  exact max_eq_left (by linarith)

private lemma sum_tent_range (N : ℕ) (s : I) :
    ∑ i ∈ Finset.range (N + 1), tent ((N : ℝ) * (s : ℝ) - (i : ℝ)) = 1 := by
  let x : ℝ := (N : ℝ) * (s : ℝ)
  have hx0 : 0 ≤ x := mul_nonneg (Nat.cast_nonneg N) s.2.1
  have hxN : x ≤ (N : ℝ) := by
    calc x ≤ (N : ℝ) * 1 := mul_le_mul_of_nonneg_left s.2.2 (Nat.cast_nonneg N)
      _ = N := mul_one _
  let i : ℕ := ⌊x⌋₊
  have hfl_le : (i : ℝ) ≤ x := Nat.floor_le hx0
  have hfl_lt : x < (i : ℝ) + 1 := Nat.lt_floor_add_one x
  have hiN : i ≤ N := by
    have : (i : ℝ) ≤ (N : ℝ) := hfl_le.trans hxN
    exact_mod_cast this
  change ∑ k ∈ Finset.range (N + 1), tent (x - (k : ℝ)) = 1
  by_cases hi_eq : i = N
  · have hx_eq : x = (N : ℝ) := le_antisymm hxN (by simpa [hi_eq] using hfl_le)
    rw [Finset.sum_eq_single_of_mem N (Finset.mem_range.mpr (Nat.lt_succ_self N))]
    · rw [hx_eq]
      norm_num [tent]
    · intro k hk hkN
      have hk_le : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hk_lt : k < N := lt_of_le_of_ne hk_le hkN
      have hkNr : (k : ℝ) + 1 ≤ (N : ℝ) := by
        exact_mod_cast (Nat.succ_le_of_lt hk_lt)
      exact tent_eq_zero_of_one_le (by rw [hx_eq]; linarith)
  · have hi_lt_N : i < N := lt_of_le_of_ne hiN hi_eq
    have hsub : ({i, i + 1} : Finset ℕ) ⊆ Finset.range (N + 1) := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl <;> simp only [Finset.mem_range] <;> omega
    have hzero : ∀ k ∈ Finset.range (N + 1), k ∉ ({i, i + 1} : Finset ℕ) →
        tent (x - (k : ℝ)) = 0 := by
      intro k _ hmem
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
      obtain ⟨hki, hki1⟩ := hmem
      by_cases hlt : k < i
      · have hki_le : (k : ℝ) + 1 ≤ (i : ℝ) := by
          exact_mod_cast (Nat.succ_le_of_lt hlt)
        exact tent_eq_zero_of_one_le (by linarith)
      · have hgt : i + 1 < k := by omega
        have hge : (i : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast hgt
        exact tent_eq_zero_of_le_neg_one (by linarith)
    rw [← Finset.sum_subset hsub hzero]
    have h1 : tent (x - (i : ℝ)) = 1 - (x - (i : ℝ)) :=
      tent_eq_one_sub (by linarith) (by linarith)
    have h2 : tent (x - ((i + 1 : ℕ) : ℝ)) = x - (i : ℝ) := by
      have hx_eq : x - ((i + 1 : ℕ) : ℝ) = (x - (i : ℝ)) - 1 := by
        push_cast
        ring
      rw [hx_eq]
      have h := tent_eq_one_add (x := (x - (i : ℝ)) - 1) (by linarith) (by linarith)
      linarith
    rw [Finset.sum_pair (by omega : i ≠ i + 1), h1, h2]
    ring

private lemma interpolate_sub_eq_sum (N : ℕ) (a : ℕ → ℝ) (s t : I) :
    interpolate N a s - interpolate N a t =
      ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
        (a i - a j) * (tent ((N : ℝ) * (s : ℝ) - (i : ℝ)) *
          tent ((N : ℝ) * (t : ℝ) - (j : ℝ))) := by
  let S := Finset.range (N + 1)
  let ws : ℕ → ℝ := fun i => tent ((N : ℝ) * (s : ℝ) - (i : ℝ))
  let wt : ℕ → ℝ := fun j => tent ((N : ℝ) * (t : ℝ) - (j : ℝ))
  have hws : ∑ i ∈ S, ws i = 1 := sum_tent_range N s
  have hwt : ∑ j ∈ S, wt j = 1 := sum_tent_range N t
  have h1 : interpolate N a s = ∑ i ∈ S, ∑ j ∈ S, a i * (ws i * wt j) := by
    change ∑ i ∈ S, a i * ws i = _
    calc
      ∑ i ∈ S, a i * ws i = ∑ i ∈ S, (a i * ws i) * (∑ j ∈ S, wt j) := by
        simp [hwt]
      _ = ∑ i ∈ S, ∑ j ∈ S, a i * (ws i * wt j) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
  have h2 : interpolate N a t = ∑ i ∈ S, ∑ j ∈ S, a j * (ws i * wt j) := by
    change ∑ j ∈ S, a j * wt j = _
    calc
      ∑ j ∈ S, a j * wt j = ∑ j ∈ S, (a j * wt j) * (∑ i ∈ S, ws i) := by
        simp [hws]
      _ = ∑ j ∈ S, ∑ i ∈ S, a j * (ws i * wt j) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = ∑ i ∈ S, ∑ j ∈ S, a j * (ws i * wt j) := Finset.sum_comm
  rw [h1, h2, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

private lemma abs_sub_interpolate_le {N : ℕ} {ℓ : ℕ → ℤ} {d : ℕ → ℕ → ℕ}
    (hℓ : ∀ i j, i ≤ N → j ≤ N → |(ℓ i : ℝ) - (ℓ j : ℝ)| ≤ (d i j : ℝ))
    (s t : I) :
    |interpolate N (fun i => (ℓ i : ℝ)) s - interpolate N (fun i => (ℓ i : ℝ)) t|
      ≤ interpolate₂ N (fun i j => (d i j : ℝ)) (s, t) := by
  let S := Finset.range (N + 1)
  let ws : ℕ → ℝ := fun i => tent ((N : ℝ) * (s : ℝ) - (i : ℝ))
  let wt : ℕ → ℝ := fun j => tent ((N : ℝ) * (t : ℝ) - (j : ℝ))
  rw [interpolate_sub_eq_sum]
  calc
    |∑ i ∈ S, ∑ j ∈ S, ((ℓ i : ℝ) - (ℓ j : ℝ)) * (ws i * wt j)|
        ≤ ∑ i ∈ S, |∑ j ∈ S, ((ℓ i : ℝ) - (ℓ j : ℝ)) * (ws i * wt j)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ S, ∑ j ∈ S, |((ℓ i : ℝ) - (ℓ j : ℝ)) * (ws i * wt j)| := by
      apply Finset.sum_le_sum
      intro i _
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ S, ∑ j ∈ S, (d i j : ℝ) * (ws i * wt j) := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      have hiN : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hnonneg : 0 ≤ ws i * wt j := mul_nonneg (tent_nonneg _) (tent_nonneg _)
      rw [abs_mul, abs_of_nonneg hnonneg]
      exact mul_le_mul_of_nonneg_right (hℓ i j hiN hjN) hnonneg
    _ = interpolate₂ N (fun i j => (d i j : ℝ)) (s, t) := rfl

private lemma distanceScale_nonneg (n : ℕ) : 0 ≤ distanceScale n := by
  unfold distanceScale
  positivity

private lemma scaled_abs_sub_le {n : ℕ} (T : IncrementTreeWithEdges n) (s t : I) :
    |T.scaledLabels s - T.scaledLabels t| ≤ T.scaledDist (s, t) := by
  have htab := IncrementTree.isDistanceTable T.1
  rw [T.2] at htab
  have hℓ : ∀ i j, i ≤ 2 * n → j ≤ 2 * n →
      |((T.1.contourLabels 0).getD i 0 : ℝ) - ((T.1.contourLabels 0).getD j 0 : ℝ)| ≤
        (T.1.mapDist i j : ℝ) := by
    intro i j hi hj
    have h := htab.abs_sub_le i j hi hj
    have hcast : ((|(T.1.contourLabels 0).getD i 0 -
        (T.1.contourLabels 0).getD j 0| : ℤ) : ℝ) ≤ (T.1.mapDist i j : ℝ) := by
      exact_mod_cast h
    simpa only [Int.cast_abs, Int.cast_sub] using hcast
  have hI := abs_sub_interpolate_le (N := 2 * n) hℓ s t
  have hsc := distanceScale_nonneg n
  rw [IncrementTreeWithEdges.scaledLabels, IncrementTreeWithEdges.scaledDist]
  simp only [ContinuousMap.smul_apply, smul_eq_mul]
  change |distanceScale n * interpolate (2 * n)
        (fun i => ((T.1.contourLabels 0).getD i 0 : ℝ)) s -
      distanceScale n * interpolate (2 * n)
        (fun i => ((T.1.contourLabels 0).getD i 0 : ℝ)) t| ≤
    distanceScale n * interpolate₂ (2 * n) (fun i j => (T.1.mapDist i j : ℝ)) (s, t)
  have hsub : distanceScale n * interpolate (2 * n)
        (fun i => ((T.1.contourLabels 0).getD i 0 : ℝ)) s -
      distanceScale n * interpolate (2 * n)
        (fun i => ((T.1.contourLabels 0).getD i 0 : ℝ)) t =
      distanceScale n * (interpolate (2 * n)
        (fun i => ((T.1.contourLabels 0).getD i 0 : ℝ)) s -
        interpolate (2 * n) (fun i => ((T.1.contourLabels 0).getD i 0 : ℝ)) t) := by
    ring
  rw [hsub, abs_mul, abs_of_nonneg hsc]
  exact mul_le_mul_of_nonneg_left hI hsc

private lemma interpolate₂_nonneg (N : ℕ) (a : ℕ → ℕ → ℝ)
    (ha : ∀ i j, 0 ≤ a i j) (p : I × I) :
    0 ≤ interpolate₂ N a p := by
  change 0 ≤ (interpolate₂ N a).toFun p
  change 0 ≤ ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
    a i j * (tent ((N : ℝ) * (p.1 : ℝ) - (i : ℝ)) *
      tent ((N : ℝ) * (p.2 : ℝ) - (j : ℝ)))
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  exact mul_nonneg (ha i j) (mul_nonneg (tent_nonneg _) (tent_nonneg _))

private lemma tendsto_scaledDist_nonneg {n : ℕ → ℕ}
    {U : ∀ j, IncrementTreeWithEdges (n j)} {D : C(I × I, ℝ)}
    (hD : Tendsto (fun j => (U j).scaledDist) atTop (𝓝 D)) (s t : I) :
    0 ≤ D (s, t) := by
  have h := hD.eval (tendsto_const_nhds (x := (s, t)))
  refine ge_of_tendsto h (Eventually.of_forall fun j => ?_)
  rw [IncrementTreeWithEdges.scaledDist, ContinuousMap.smul_apply, smul_eq_mul]
  exact mul_nonneg (distanceScale_nonneg (n j))
    (interpolate₂_nonneg _ _ (fun i k => Nat.cast_nonneg _) (s, t))

private lemma tendsto_natFloor_div (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (s : I) :
    Tendsto (fun j => (⌊(N j : ℝ) * (s : ℝ)⌋₊ : ℝ) / (N j : ℝ))
      atTop (𝓝 (s : ℝ)) := by
  have hNtopR : Tendsto (fun j => (N j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hN
  have hNpos : ∀ᶠ j in atTop, (0 : ℝ) < (N j : ℝ) :=
    hNtopR.eventually (eventually_gt_atTop (0 : ℝ))
  have hinv : Tendsto (fun j => ((N j : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hNtopR
  have hdiff : Tendsto (fun j =>
      |(⌊(N j : ℝ) * (s : ℝ)⌋₊ : ℝ) / (N j : ℝ) - (s : ℝ)|) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hinv
    filter_upwards [hNpos] with j hj
    have hfloor : |(⌊(N j : ℝ) * (s : ℝ)⌋₊ : ℝ) - (N j : ℝ) * (s : ℝ)| ≤ 1 := by
      rw [abs_le]
      constructor
      · linarith [Nat.lt_floor_add_one ((N j : ℝ) * (s : ℝ))]
      · linarith [Nat.floor_le (mul_nonneg (Nat.cast_nonneg (N j)) s.2.1)]
    have heq : (⌊(N j : ℝ) * (s : ℝ)⌋₊ : ℝ) / (N j : ℝ) - (s : ℝ) =
        ((⌊(N j : ℝ) * (s : ℝ)⌋₊ : ℝ) - (N j : ℝ) * (s : ℝ)) / (N j : ℝ) := by
      field_simp [hj.ne']
    rw [heq, abs_div, abs_of_pos hj]
    simpa [one_div] using div_le_div_of_nonneg_right hfloor hj.le
  have hsub : Tendsto (fun j =>
      (⌊(N j : ℝ) * (s : ℝ)⌋₊ : ℝ) / (N j : ℝ) - (s : ℝ)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hdiff)
  simpa using hsub.add_const (s : ℝ)

private lemma tendsto_atTop_of_ratio {A B : ℕ → ℕ} {c : ℝ}
    (hB : Tendsto B atTop atTop)
    (hA : Tendsto (fun j => (A j : ℝ) / (B j : ℝ)) atTop (𝓝 c)) (hc : 0 < c) :
    Tendsto A atTop atTop := by
  rw [tendsto_atTop]
  intro q
  have hc2 : 0 < c / 2 := by linarith
  have hnear : ∀ᶠ j in atTop, |(A j : ℝ) / (B j : ℝ) - c| < c / 2 :=
    Metric.tendsto_nhds.1 hA (c / 2) hc2
  have hBpos : ∀ᶠ j in atTop, (0 : ℝ) < (B j : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp hB).eventually (eventually_gt_atTop 0)
  have hBq : ∀ᶠ j in atTop, (2 * (q : ℝ) / c) ≤ (B j : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp hB).eventually (eventually_ge_atTop (2 * q / c))
  filter_upwards [hnear, hBpos, hBq] with j hj1 hj2 hj3
  have hratio : c / 2 < (A j : ℝ) / (B j : ℝ) := by
    rw [abs_lt] at hj1
    linarith
  have hmul := mul_lt_mul_of_pos_right hratio hj2
  rw [div_mul_cancel₀ _ hj2.ne'] at hmul
  have hBge := mul_le_mul_of_nonneg_left hj3 hc2.le
  have hcalc : c / 2 * (2 * (q : ℝ) / c) = (q : ℝ) := by
    field_simp [hc.ne']
  rw [hcalc] at hBge
  have hq : (q : ℝ) ≤ (A j : ℝ) := by linarith
  exact_mod_cast hq

private lemma contourLabels_getD_last_zero (T : IncrementTree) (x : ℤ) :
    (T.contourLabels x).getD (2 * T.numNodes) 0 = x := by
  induction T generalizing x with
  | nil => simp [IncrementTree.contourLabels]
  | node ε t s iht ihs =>
      change (x :: (IncrementTree.contourLabels t (x + (ε : ℤ)) ++
        IncrementTree.contourLabels s x)).getD
        (2 * (BinaryTree.node ε t s).numNodes) 0 = x
      have hpos : 2 * (BinaryTree.node ε t s).numNodes =
          (2 * (BinaryTree.node ε t s).numNodes - 1) + 1 := by
        simp [BinaryTree.numNodes]
        omega
      rw [hpos, List.getD_cons_succ]
      have hlenA : (IncrementTree.contourLabels t (x + (ε : ℤ))).length =
          2 * t.numNodes + 1 :=
        IncrementTree.length_contourLabels t _
      have hle : (IncrementTree.contourLabels t (x + (ε : ℤ))).length ≤
          2 * (BinaryTree.node ε t s).numNodes - 1 := by
        rw [hlenA]
        simp [BinaryTree.numNodes]
        omega
      rw [List.getD_append_right _ _ _ _ hle]
      have hidx : 2 * (BinaryTree.node ε t s).numNodes - 1 -
          (IncrementTree.contourLabels t (x + (ε : ℤ))).length = 2 * s.numNodes := by
        rw [hlenA]
        simp [BinaryTree.numNodes]
        omega
      rw [hidx]
      exact ihs x

private lemma label_graft_at_p (T J : IncrementTree) {p : ℕ}
    (hp : p ≤ 2 * T.numNodes) :
    ((IncrementTree.graft T p J).contourLabels 0).getD p 0 =
      (T.contourLabels 0).getD p 0 := by
  have hle : p ≤ 2 * (T.numNodes + J.numNodes) := by omega
  rw [IncrementTree.getD_contourLabels_graft T J hp hle]
  rw [ite_eq_right (by omega : ¬ p < p), ite_eq_left (by omega : p ≤ p + 2 * J.numNodes)]
  have hsub : p - p = 0 := by omega
  rw [hsub, IncrementTree.getD_contourLabels_zero J 0 0, add_zero]

private lemma label_graft_after (T J : IncrementTree) {p i : ℕ}
    (hp : p ≤ 2 * T.numNodes) (hi : i ≤ 2 * T.numNodes) (hpi : p ≤ i) :
    ((IncrementTree.graft T p J).contourLabels 0).getD (i + 2 * J.numNodes) 0 =
      (T.contourLabels 0).getD i 0 := by
  have hle : i + 2 * J.numNodes ≤ 2 * (T.numNodes + J.numNodes) := by omega
  rw [IncrementTree.getD_contourLabels_graft T J hp hle]
  rw [ite_eq_right (by omega : ¬ i + 2 * J.numNodes < p)]
  by_cases hipe : i = p
  · rw [hipe, ite_eq_left (by omega : p + 2 * J.numNodes ≤ p + 2 * J.numNodes)]
    have hsub : p + 2 * J.numNodes - p = 2 * J.numNodes := by omega
    rw [hsub, contourLabels_getD_last_zero J 0, add_zero]
  · have hgt : ¬ i + 2 * J.numNodes ≤ p + 2 * J.numNodes := by omega
    rw [ite_eq_right hgt]
    have hsub : i + 2 * J.numNodes - 2 * J.numNodes = i := by omega
    rw [hsub]

private lemma mapDist_zero_of_endpoints (T : IncrementTree) {i j : ℕ}
    (hi : i = 0 ∨ i = 2 * T.numNodes) (hj : j = 0 ∨ j = 2 * T.numNodes) :
    T.mapDist i j = 0 := by
  have h0last : cornerVertex T.plane 0 = cornerVertex T.plane (2 * T.numNodes) := by
    have htab := IncrementTree.isDistanceTable T
    rw [IncrementTree.cornerVertex_eq_iff T (Nat.zero_le _) le_rfl]
    constructor
    · rw [htab.height_zero, htab.height_last]
    · intro k _ _
      rw [htab.height_zero]
      exact Nat.zero_le _
  have hi' : cornerVertex T.plane i = cornerVertex T.plane 0 := by
    rcases hi with rfl | rfl
    · rfl
    · exact h0last.symm
  have hj' : cornerVertex T.plane j = cornerVertex T.plane 0 := by
    rcases hj with rfl | rfl
    · rfl
    · exact h0last.symm
  unfold IncrementTree.mapDist
  rw [hi', hj']
  exact SimpleGraph.dist_self

private lemma mapDist_congr_cornerVertex (T : IncrementTree) {i j i' j' : ℕ}
    (hi : cornerVertex T.plane i = cornerVertex T.plane i')
    (hj : cornerVertex T.plane j = cornerVertex T.plane j') :
    T.mapDist i j = T.mapDist i' j' := by
  unfold IncrementTree.mapDist
  rw [hi, hj]

private lemma isTimeAfterRemoval_eq_zero_or_one {β₁ β₂ s t : I}
    (hzero : (1 - ((β₂ : ℝ) - (β₁ : ℝ))) = 0) (h : IsTimeAfterRemoval β₁ β₂ s t) :
    s = 0 ∨ s = 1 := by
  rcases h with ⟨_, hst⟩ | ⟨_, hst⟩
  · left
    apply Subtype.ext
    rw [← hst, hzero, zero_mul]
    simp
  · right
    apply Subtype.ext
    have hΔ : ((β₂ : ℝ) - (β₁ : ℝ)) = 1 := by linarith
    have hs0 : (s : ℝ) - ((β₂ : ℝ) - (β₁ : ℝ)) = 0 := by
      rw [← hst, hzero, zero_mul]
    rw [show ((1 : I) : ℝ) = 1 by simp]
    linarith

private lemma distanceScale_eq_ratio_mul {n n₀ : ℕ} (hn : n ≠ 0) (hn0 : n₀ ≠ 0) :
    distanceScale n = ((n₀ : ℝ) / (n : ℝ)) ^ (1 / 4 : ℝ) * distanceScale n₀ := by
  unfold distanceScale
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hn0R : (0 : ℝ) < n₀ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  congr 1
  field_simp [hnR.ne', hn0R.ne']

private lemma div_eq_div_mul_div_of_le {N₀ N r : ℕ → ℕ}
    (hr : ∀ j, r j ≤ N₀ j) (hle : ∀ j, N₀ j ≤ N j) :
    ∀ j, (r j : ℝ) / (N j : ℝ) =
      ((r j : ℝ) / (N₀ j : ℝ)) * ((N₀ j : ℝ) / (N j : ℝ)) := by
  intro j
  by_cases h0 : N₀ j = 0
  · have hr0 : r j = 0 := Nat.eq_zero_of_le_zero (h0 ▸ hr j)
    simp [h0, hr0]
  · have hNnz : (N j : ℝ) ≠ 0 := by
      have : N j ≠ 0 := by have := hle j; omega
      exact Nat.cast_ne_zero.mpr this
    have hN0nz : (N₀ j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0
    field_simp [hN0nz, hNnz]

private lemma floor_mul_le (N : ℕ) (s : I) : ⌊(N : ℝ) * (s : ℝ)⌋₊ ≤ N := by
  have h1 : (⌊(N : ℝ) * (s : ℝ)⌋₊ : ℝ) ≤ (N : ℝ) * (s : ℝ) :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) s.2.1)
  have h2 : (N : ℝ) * (s : ℝ) ≤ (N : ℝ) := by
    calc (N : ℝ) * (s : ℝ) ≤ (N : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left s.2.2 (Nat.cast_nonneg N)
      _ = (N : ℝ) := mul_one _
  exact_mod_cast (h1.trans h2)

private lemma mem_uIcc_of_tendsto_div {N k v b : ℕ → ℕ} {k' v' b' : I}
    (hk : Tendsto (fun j => (k j : ℝ) / (N j : ℝ)) atTop (𝓝 (k' : ℝ)))
    (hv : Tendsto (fun j => (v j : ℝ) / (N j : ℝ)) atTop (𝓝 (v' : ℝ)))
    (hb : Tendsto (fun j => (b j : ℝ) / (N j : ℝ)) atTop (𝓝 (b' : ℝ)))
    (hmem : ∀ j, b j ∈ Set.uIcc (k j) (v j)) :
    b' ∈ Set.uIcc k' v' := by
  have hminlim : Tendsto (fun j => ((min (k j) (v j) : ℕ) : ℝ) / (N j : ℝ))
      atTop (𝓝 (min (k' : ℝ) (v' : ℝ))) := by
    have h := hk.min hv
    refine h.congr' (Eventually.of_forall fun j => ?_)
    change min ((k j : ℝ) / (N j : ℝ)) ((v j : ℝ) / (N j : ℝ)) =
      ((min (k j) (v j) : ℕ) : ℝ) / (N j : ℝ)
    rw [Nat.cast_min]
    exact min_div_div_right (Nat.cast_nonneg (N j)) (k j : ℝ) (v j : ℝ)
  have hmaxlim : Tendsto (fun j => ((max (k j) (v j) : ℕ) : ℝ) / (N j : ℝ))
      atTop (𝓝 (max (k' : ℝ) (v' : ℝ))) := by
    have h := hk.max hv
    refine h.congr' (Eventually.of_forall fun j => ?_)
    change max ((k j : ℝ) / (N j : ℝ)) ((v j : ℝ) / (N j : ℝ)) =
      ((max (k j) (v j) : ℕ) : ℝ) / (N j : ℝ)
    rw [Nat.cast_max]
    exact max_div_div_right (Nat.cast_nonneg (N j)) (k j : ℝ) (v j : ℝ)
  have hmin_le : ∀ j, min (k j) (v j) ≤ b j := by
    intro j
    rcases Set.mem_uIcc.mp (hmem j) with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact (min_le_left _ _).trans h1
    · exact (min_le_right _ _).trans h1
  have hle_max : ∀ j, b j ≤ max (k j) (v j) := by
    intro j
    rcases Set.mem_uIcc.mp (hmem j) with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact h2.trans (le_max_right _ _)
    · exact h2.trans (le_max_left _ _)
  have hlb : min (k' : ℝ) (v' : ℝ) ≤ (b' : ℝ) :=
    le_of_tendsto_of_tendsto hminlim hb (Eventually.of_forall fun j =>
      div_le_div_of_nonneg_right (by exact_mod_cast hmin_le j) (Nat.cast_nonneg _))
  have hub : (b' : ℝ) ≤ max (k' : ℝ) (v' : ℝ) :=
    le_of_tendsto_of_tendsto hb hmaxlim (Eventually.of_forall fun j =>
      div_le_div_of_nonneg_right (by exact_mod_cast hle_max j) (Nat.cast_nonneg _))
  rw [Set.mem_uIcc]
  rcases le_total k' v' with hkv | hvk
  · left
    constructor
    · change (k' : ℝ) ≤ (b' : ℝ)
      have h : (k' : ℝ) = min (k' : ℝ) (v' : ℝ) := by
        rw [min_eq_left (show (k' : ℝ) ≤ (v' : ℝ) from hkv)]
      rw [h]
      exact hlb
    · change (b' : ℝ) ≤ (v' : ℝ)
      have h : (v' : ℝ) = max (k' : ℝ) (v' : ℝ) := by
        rw [max_eq_right (show (k' : ℝ) ≤ (v' : ℝ) from hkv)]
      rw [h]
      exact hub
  · right
    constructor
    · change (v' : ℝ) ≤ (b' : ℝ)
      have h : (v' : ℝ) = min (k' : ℝ) (v' : ℝ) := by
        rw [min_eq_right (show (v' : ℝ) ≤ (k' : ℝ) from hvk)]
      rw [h]
      exact hlb
    · change (b' : ℝ) ≤ (k' : ℝ)
      have h : (k' : ℝ) = max (k' : ℝ) (v' : ℝ) := by
        rw [max_eq_left (show (v' : ℝ) ≤ (k' : ℝ) from hvk)]
      rw [h]
      exact hub

private lemma scaledDist_eq_zero_of_endpoints {n : ℕ} (T : IncrementTreeWithEdges n)
    {s t : I} (hs : s = 0 ∨ s = 1) (ht : t = 0 ∨ t = 1) :
    T.scaledDist (s, t) = 0 := by
  rcases eq_or_ne n 0 with hn | hn
  · subst hn
    rw [IncrementTreeWithEdges.scaledDist, ContinuousMap.smul_apply, smul_eq_mul]
    rw [show distanceScale 0 = 0 by
      unfold distanceScale
      simp]
    simp
  · have hNpos : 0 < 2 * n := by omega
    rcases hs with hs | hs <;> rcases ht with ht | ht
    · rw [hs, ht, IncrementTreeWithEdges.scaledDist, ContinuousMap.smul_apply, smul_eq_mul,
        interpolate₂_apply_of_eq _ (i := 0) (j := 0) (Nat.zero_le _) (Nat.zero_le _)
          (by simp) (by simp)]
      rw [show T.1.mapDist 0 0 = 0 from (IncrementTree.isDistanceTable T.1).dist_self 0]
      simp
    · rw [hs, ht, IncrementTreeWithEdges.scaledDist, ContinuousMap.smul_apply, smul_eq_mul,
        interpolate₂_apply_of_eq _ (i := 0) (j := 2 * n) (Nat.zero_le _) le_rfl
          (by simp) (by simp)]
      rw [mapDist_zero_of_endpoints T.1 (i := 0) (j := 2 * n) (Or.inl rfl) (Or.inr (by rw [T.2]))]
      simp
    · rw [hs, ht, IncrementTreeWithEdges.scaledDist, ContinuousMap.smul_apply, smul_eq_mul,
        interpolate₂_apply_of_eq _ (i := 2 * n) (j := 0) le_rfl (Nat.zero_le _)
          (by simp) (by simp)]
      rw [mapDist_zero_of_endpoints T.1 (i := 2 * n) (j := 0) (Or.inr (by rw [T.2])) (Or.inl rfl)]
      simp
    · rw [hs, ht, IncrementTreeWithEdges.scaledDist, ContinuousMap.smul_apply, smul_eq_mul,
        interpolate₂_apply_of_eq _ (i := 2 * n) (j := 2 * n) le_rfl le_rfl
          (by simp) (by simp)]
      rw [mapDist_zero_of_endpoints T.1 (i := 2 * n) (j := 2 * n)
        (Or.inr (by rw [T.2])) (Or.inr (by rw [T.2]))]
      simp

end Helpers

/-- **The relations between a tree and the tree without a grafted part pass to the limit.** Let
trees whose sizes tend to infinity be obtained by grafting, and let their rescaled contours, labels
and distances converge, as well as those of the trees without the grafted parts, and the rescaled
times of the corners. Then the limits satisfy the relations of a removal. -/
theorem isRemoval_of_tendsto {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {T : ∀ j, IncrementTreeWithEdges (n j)} {T₀ J : ℕ → IncrementTree}
    {p b k v : ℕ → ℕ}
    (hg : ∀ j, IncrementTree.IsGraftAt (T j).1 (T₀ j) (J j) (p j) (b j) (k j) (v j))
    {x x₀ : C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)} {k' v' β₁ β₂ b' u : I}
    (hT : Tendsto (fun j => (T j).scaledTriple) atTop (𝓝 x))
    (hT₀ : Tendsto (fun j => IncrementTreeWithEdges.scaledTriple
      (n := (T₀ j).numNodes) ⟨T₀ j, rfl⟩) atTop (𝓝 x₀))
    (hk : Tendsto (fun j => (k j : ℝ) / (2 * n j : ℕ)) atTop (𝓝 k'))
    (hv : Tendsto (fun j => (v j : ℝ) / (2 * n j : ℕ)) atTop (𝓝 v'))
    (hb : Tendsto (fun j => (b j : ℝ) / (2 * n j : ℕ)) atTop (𝓝 b'))
    (hβ₁ : Tendsto (fun j => (p j : ℝ) / (2 * n j : ℕ)) atTop (𝓝 β₁))
    (hβ₂ : Tendsto (fun j => ((p j + 2 * (J j).numNodes : ℕ) : ℝ) /
      (2 * n j : ℕ)) atTop (𝓝 β₂))
    (hu : Tendsto (fun j => (p j : ℝ) / (2 * (T₀ j).numNodes : ℕ)) atTop (𝓝 u)) :
    IsRemoval x.1 x.2.1 x.2.2 k' v' β₁ β₂ b' x₀.2.1 x₀.2.2 u := by
  let N : ℕ → ℕ := fun j => 2 * n j
  let N₀ : ℕ → ℕ := fun j => 2 * (T₀ j).numNodes
  let M : ℕ → ℕ := fun j => 2 * (J j).numNodes
  let T₀E : ∀ j, IncrementTreeWithEdges (T₀ j).numNodes := fun j => ⟨T₀ j, rfl⟩
  have hN_add : ∀ j, N j = N₀ j + M j := by
    intro j
    have hgraft := (hg j).eq_graft
    have hnum : (T j).1.numNodes = n j := (T j).2
    have h := congrArg (fun T : IncrementTree => T.numNodes) hgraft
    rw [hnum, IncrementTree.numNodes_graft] at h
    dsimp [N, N₀, M]
    omega
  have hNtop : Tendsto N atTop atTop := by
    rw [tendsto_atTop] at hn ⊢
    intro q
    filter_upwards [hn q] with j hj
    dsimp [N]
    omega
  have hNposR : ∀ᶠ j in atTop, (0 : ℝ) < (N j : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp hNtop).eventually (eventually_gt_atTop 0)
  have hTfull : Tendsto (fun j => ((T j).scaledContour, (T j).scaledLabels,
      (T j).scaledDist)) atTop (𝓝 x) := by
    simpa [IncrementTreeWithEdges.scaledTriple] using hT
  have hTe : Tendsto (fun j => (T j).scaledContour) atTop (𝓝 x.1) :=
    (continuous_fst.tendsto x).comp hTfull
  have hTz : Tendsto (fun j => (T j).scaledLabels) atTop (𝓝 x.2.1) :=
    ((continuous_fst.comp continuous_snd).tendsto x).comp hTfull
  have hTD : Tendsto (fun j => (T j).scaledDist) atTop (𝓝 x.2.2) :=
    ((continuous_snd.comp continuous_snd).tendsto x).comp hTfull
  have hT0full : Tendsto (fun j => (T₀E j).scaledTriple) atTop (𝓝 x₀) := by
    simpa [T₀E, IncrementTreeWithEdges.scaledTriple] using hT₀
  have hTe0 : Tendsto (fun j => (T₀E j).scaledContour) atTop (𝓝 x₀.1) :=
    (continuous_fst.tendsto x₀).comp hT0full
  have hTz0 : Tendsto (fun j => (T₀E j).scaledLabels) atTop (𝓝 x₀.2.1) :=
    ((continuous_fst.comp continuous_snd).tendsto x₀).comp hT0full
  have hTD0 : Tendsto (fun j => (T₀E j).scaledDist) atTop (𝓝 x₀.2.2) :=
    ((continuous_snd.comp continuous_snd).tendsto x₀).comp hT0full
  have hpN : Tendsto (fun j => (p j : ℝ) / (N j : ℝ)) atTop (𝓝 (β₁ : ℝ)) := by
    simpa [N] using hβ₁
  have hpMN : Tendsto (fun j => ((p j + M j : ℕ) : ℝ) / (N j : ℝ))
      atTop (𝓝 (β₂ : ℝ)) := by
    simpa [N, M] using hβ₂
  have hkN : Tendsto (fun j => (k j : ℝ) / (N j : ℝ)) atTop (𝓝 (k' : ℝ)) := by
    simpa [N] using hk
  have hvN : Tendsto (fun j => (v j : ℝ) / (N j : ℝ)) atTop (𝓝 (v' : ℝ)) := by
    simpa [N] using hv
  have hbN : Tendsto (fun j => (b j : ℝ) / (N j : ℝ)) atTop (𝓝 (b' : ℝ)) := by
    simpa [N] using hb
  have hpN0 : Tendsto (fun j => (p j : ℝ) / (N₀ j : ℝ)) atTop (𝓝 (u : ℝ)) := by
    simpa [N₀] using hu
  have hMdivN : Tendsto (fun j => (M j : ℝ) / (N j : ℝ)) atTop
      (𝓝 ((β₂ : ℝ) - (β₁ : ℝ))) := by
    have hsub := hpMN.sub hpN
    refine hsub.congr' (Eventually.of_forall fun j => ?_)
    rw [← sub_div]
    congr 1
    push_cast
    ring
  let lam : ℝ := 1 - ((β₂ : ℝ) - (β₁ : ℝ))
  have hN0divN : Tendsto (fun j => (N₀ j : ℝ) / (N j : ℝ)) atTop (𝓝 lam) := by
    have h1 : Tendsto (fun j => 1 - (M j : ℝ) / (N j : ℝ)) atTop
        (𝓝 (1 - ((β₂ : ℝ) - (β₁ : ℝ)))) := tendsto_const_nhds.sub hMdivN
    refine h1.congr' ?_
    filter_upwards [hNposR] with j hj
    have hsum : (N j : ℝ) = (N₀ j : ℝ) + (M j : ℝ) := by
      exact_mod_cast hN_add j
    field_simp [hj.ne']
    linarith [hsum]
  have hlam_nonneg : 0 ≤ lam :=
    ge_of_tendsto hN0divN (Eventually.of_forall fun j => by positivity)
  have hlam_le_one : lam ≤ 1 := by
    have hr_le : ∀ j, (N₀ j : ℝ) / (N j : ℝ) ≤ 1 := by
      intro j
      rcases eq_or_ne (N j) 0 with hzero | hpos
      · have hN0 : N₀ j = 0 := by have := hN_add j; omega
        simp [hzero, hN0]
      · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hpos))]
        exact_mod_cast (by have := hN_add j; omega : N₀ j ≤ N j)
    exact le_of_tendsto_of_tendsto hN0divN (tendsto_const_nhds (x := (1 : ℝ)))
      (Eventually.of_forall hr_le)
  have hp_le_N0 : ∀ j, p j ≤ N₀ j := fun j => (hg j).le
  have hp_le_N : ∀ j, p j ≤ N j := by
    intro j
    have := hN_add j
    have := hp_le_N0 j
    omega
  have hN0_le_N : ∀ j, N₀ j ≤ N j := by
    intro j
    have := hN_add j
    omega
  have hβle : β₁ ≤ β₂ := by
    change (β₁ : ℝ) ≤ (β₂ : ℝ)
    exact le_of_tendsto_of_tendsto hpN hpMN (Eventually.of_forall fun j =>
      div_le_div_of_nonneg_right
        (by exact_mod_cast Nat.le_add_right (p j) (M j)) (Nat.cast_nonneg (N j)))
  have hp_eq : ∀ j, (p j : ℝ) / (N j : ℝ) =
      ((p j : ℝ) / (N₀ j : ℝ)) * ((N₀ j : ℝ) / (N j : ℝ)) :=
    div_eq_div_mul_div_of_le hp_le_N0 hN0_le_N
  have hprod := hpN0.mul hN0divN
  have hβ1_real : (β₁ : ℝ) = (u : ℝ) * lam := by
    have hcongr := hprod.congr' (Eventually.of_forall fun j => (hp_eq j).symm)
    exact tendsto_nhds_unique hpN hcongr
  have htime : IsTimeAfterRemoval β₁ β₂ β₁ u := by
    left
    refine ⟨le_rfl, ?_⟩
    change lam * (u : ℝ) = (β₁ : ℝ)
    linarith
  have hleft_mem : k' ∈ Icc β₁ β₂ := by
    refine ⟨?_, ?_⟩
    · change (β₁ : ℝ) ≤ (k' : ℝ)
      exact le_of_tendsto_of_tendsto hpN hkN (Eventually.of_forall fun j =>
        div_le_div_of_nonneg_right (by exact_mod_cast (hg j).left_mem.1)
          (Nat.cast_nonneg (N j)))
    · change (k' : ℝ) ≤ (β₂ : ℝ)
      exact le_of_tendsto_of_tendsto hkN hpMN (Eventually.of_forall fun j =>
        div_le_div_of_nonneg_right (by exact_mod_cast (hg j).left_mem.2)
          (Nat.cast_nonneg (N j)))
  have hright_mem : v' ∈ Icc β₁ β₂ := by
    refine ⟨?_, ?_⟩
    · change (β₁ : ℝ) ≤ (v' : ℝ)
      exact le_of_tendsto_of_tendsto hpN hvN (Eventually.of_forall fun j =>
        div_le_div_of_nonneg_right (by exact_mod_cast (hg j).right_mem.1)
          (Nat.cast_nonneg (N j)))
    · change (v' : ℝ) ≤ (β₂ : ℝ)
      exact le_of_tendsto_of_tendsto hvN hpMN (Eventually.of_forall fun j =>
        div_le_div_of_nonneg_right (by exact_mod_cast (hg j).right_mem.2)
          (Nat.cast_nonneg (N j)))
  have hmem_uIcc : b' ∈ uIcc k' v' :=
    mem_uIcc_of_tendsto_div hkN hvN hbN (fun j => (hg j).mem_uIcc)
  have hb_in : ∀ j, p j ≤ b j ∧ b j ≤ p j + 2 * (J j).numNodes := by
    intro j
    rcases Set.mem_uIcc.mp (hg j).mem_uIcc with ⟨hkb, hbv⟩ | ⟨hvb, hbk⟩
    · exact ⟨(hg j).left_mem.1.trans hkb, hbv.trans (hg j).right_mem.2⟩
    · exact ⟨(hg j).right_mem.1.trans hvb, hbk.trans (hg j).left_mem.2⟩
  have hb_le_N : ∀ j, b j ≤ N j := by
    intro j
    have hbi := hb_in j
    have hsum := hN_add j
    have hp0 := hp_le_N0 j
    dsimp [M] at hsum
    omega
  have hHb_eq_p : ∀ j, ((T j).1.contourHeights 0).getD (b j) 0 =
      ((T j).1.contourHeights 0).getD (p j) 0 := by
    intro j
    let G := IncrementTree.graft (T₀ j) (p j) (J j)
    have hG : (T j).1 = G := (hg j).eq_graft
    have hbi := hb_in j
    have hle_b : b j ≤ 2 * ((T₀ j).numNodes + (J j).numNodes) := by
      have hp0 : p j ≤ 2 * (T₀ j).numNodes := (hg j).le
      omega
    have hGb : (G.contourHeights 0).getD (b j) 0 =
        ((T₀ j).contourHeights 0).getD (p j) 0 := by
      change ((IncrementTree.graft (T₀ j) (p j) (J j)).contourHeights 0).getD (b j) 0 = _
      rw [IncrementTree.getD_contourHeights_graft (T₀ j) (J j) (hg j).le hle_b]
      rw [ite_eq_right (by omega : ¬ b j < p j), ite_eq_left hbi.2,
        (hg j).height_eq_zero, add_zero]
    have hGp : (G.contourHeights 0).getD (p j) 0 =
        ((T₀ j).contourHeights 0).getD (p j) 0 := by
      change ((IncrementTree.graft (T₀ j) (p j) (J j)).contourHeights 0).getD (p j) 0 = _
      have hle_p : p j ≤ 2 * ((T₀ j).numNodes + (J j).numNodes) := by
        have hp0 : p j ≤ 2 * (T₀ j).numNodes := (hg j).le
        omega
      rw [IncrementTree.getD_contourHeights_graft (T₀ j) (J j) (hg j).le hle_p]
      rw [ite_eq_right (by omega : ¬ p j < p j),
        ite_eq_left (by omega : p j ≤ p j + 2 * (J j).numNodes)]
      have hsub : p j - p j = 0 := by omega
      rw [hsub, (IncrementTree.isDistanceTable (J j)).height_zero, add_zero]
    rw [hG]
    exact hGb.trans hGp.symm
  have hHpM_eq_p : ∀ j, ((T j).1.contourHeights 0).getD (p j) 0 =
      ((T j).1.contourHeights 0).getD (p j + M j) 0 := by
    intro j
    let G := IncrementTree.graft (T₀ j) (p j) (J j)
    have hG : (T j).1 = G := (hg j).eq_graft
    have hle_pM : p j + M j ≤ 2 * ((T₀ j).numNodes + (J j).numNodes) := by
      have hp0 := hp_le_N0 j
      dsimp [N₀, M] at hp0 ⊢
      omega
    have hGp : (G.contourHeights 0).getD (p j) 0 =
        ((T₀ j).contourHeights 0).getD (p j) 0 := by
      change ((IncrementTree.graft (T₀ j) (p j) (J j)).contourHeights 0).getD (p j) 0 = _
      have hle_p : p j ≤ 2 * ((T₀ j).numNodes + (J j).numNodes) := by
        have hp0 : p j ≤ 2 * (T₀ j).numNodes := (hg j).le
        omega
      rw [IncrementTree.getD_contourHeights_graft (T₀ j) (J j) (hg j).le hle_p]
      rw [ite_eq_right (by omega : ¬ p j < p j),
        ite_eq_left (by omega : p j ≤ p j + 2 * (J j).numNodes)]
      have hsub : p j - p j = 0 := by omega
      rw [hsub, (IncrementTree.isDistanceTable (J j)).height_zero, add_zero]
    have hGpM : (G.contourHeights 0).getD (p j + M j) 0 =
        ((T₀ j).contourHeights 0).getD (p j) 0 := by
      change ((IncrementTree.graft (T₀ j) (p j) (J j)).contourHeights 0).getD
        (p j + M j) 0 = _
      rw [IncrementTree.getD_contourHeights_graft (T₀ j) (J j) (hg j).le hle_pM]
      rw [ite_eq_right (by omega : ¬ p j + M j < p j),
        ite_eq_left (by dsimp [M]; omega : p j + M j ≤ p j + 2 * (J j).numNodes)]
      have hsub : p j + M j - p j = M j := by omega
      rw [hsub]
      change ((T₀ j).contourHeights 0).getD (p j) 0 +
        ((J j).contourHeights 0).getD (2 * (J j).numNodes) 0 = _
      rw [(IncrementTree.isDistanceTable (J j)).height_last, add_zero]
    rw [hG]
    exact hGp.trans hGpM.symm
  have hcontour_eq : x.1 b' = x.1 β₁ := by
    have h1 := tendsto_scaledContour_corner hTe hb_le_N hbN
    have h2 := tendsto_scaledContour_corner hTe hp_le_N hpN
    refine tendsto_nhds_unique ?_ h2
    exact h1.congr' (Eventually.of_forall fun j => by rw [hHb_eq_p j])
  have hcontour_eq' : x.1 β₂ = x.1 β₁ := by
    have hpM_le_N : ∀ j, p j + M j ≤ 2 * n j := by
      intro j
      have hsum := hN_add j
      have hp0 := hp_le_N0 j
      dsimp [N, N₀, M] at hsum hp0 ⊢
      omega
    have h1 := tendsto_scaledContour_corner hTe (r := fun j => p j + M j) hpM_le_N hpMN
    have h2 := tendsto_scaledContour_corner hTe hp_le_N hpN
    refine tendsto_nhds_unique ?_ h2
    exact h1.congr' (Eventually.of_forall fun j => by rw [← hHpM_eq_p j])
  have hcontour_le : ∀ s : I, s ∈ Icc β₁ β₂ → x.1 β₁ ≤ x.1 s := by
    intro s hs
    let i : ℕ → ℕ := fun j =>
      max (p j) (min (⌊(N j : ℝ) * (s : ℝ)⌋₊) (p j + M j))
    have hi_le_N : ∀ j, i j ≤ N j := by
      intro j
      have h1 : p j ≤ N j := hp_le_N j
      have h2 : min (⌊(N j : ℝ) * (s : ℝ)⌋₊) (p j + M j) ≤ N j := by
        refine le_trans (min_le_right _ _) ?_
        have hsum := hN_add j
        have hp0 := hp_le_N0 j
        dsimp [N, N₀, M] at hsum hp0 ⊢
        omega
      exact max_le h1 h2
    have hi_ge_p : ∀ j, p j ≤ i j := fun j => le_max_left _ _
    have hi_le_pM : ∀ j, i j ≤ p j + M j := by
      intro j
      exact max_le (by omega) (min_le_right _ _)
    have hi_tendsto : Tendsto (fun j => (i j : ℝ) / (N j : ℝ)) atTop (𝓝 (s : ℝ)) := by
      have hmin := (tendsto_natFloor_div N hNtop s).min hpMN
      have hmax := hpN.max hmin
      have hmin_eq : min (s : ℝ) (β₂ : ℝ) = (s : ℝ) :=
        min_eq_left (show (s : ℝ) ≤ (β₂ : ℝ) from hs.2)
      have hmax_eq : max (β₁ : ℝ) (min (s : ℝ) (β₂ : ℝ)) = (s : ℝ) := by
        rw [hmin_eq]
        exact max_eq_right (show (β₁ : ℝ) ≤ (s : ℝ) from hs.1)
      rw [hmax_eq] at hmax
      refine hmax.congr' (Eventually.of_forall fun j => ?_)
      dsimp [i]
      change max ((p j : ℝ) / (N j : ℝ))
          (min ((⌊(N j : ℝ) * (s : ℝ)⌋₊ : ℝ) / (N j : ℝ))
            (((p j + M j : ℕ) : ℝ) / (N j : ℝ))) =
        ((max (p j) (min (⌊(N j : ℝ) * (s : ℝ)⌋₊) (p j + M j)) : ℕ) : ℝ) /
          (N j : ℝ)
      rw [Nat.cast_max, Nat.cast_min]
      rw [← max_div_div_right (Nat.cast_nonneg (N j)),
        ← min_div_div_right (Nat.cast_nonneg (N j))]
    have hHi_ge_Hp : ∀ j, ((T j).1.contourHeights 0).getD (p j) 0 ≤
        ((T j).1.contourHeights 0).getD (i j) 0 := by
      intro j
      let G := IncrementTree.graft (T₀ j) (p j) (J j)
      have hG : (T j).1 = G := (hg j).eq_graft
      have hle_i : i j ≤ 2 * ((T₀ j).numNodes + (J j).numNodes) := by
        have hsum := hN_add j
        have hiN := hi_le_N j
        dsimp [N, N₀, M] at hsum hiN ⊢
        omega
      have hGp : (G.contourHeights 0).getD (p j) 0 =
          ((T₀ j).contourHeights 0).getD (p j) 0 := by
        change ((IncrementTree.graft (T₀ j) (p j) (J j)).contourHeights 0).getD
          (p j) 0 = _
        have hle_p : p j ≤ 2 * ((T₀ j).numNodes + (J j).numNodes) := by
          have hp0 : p j ≤ 2 * (T₀ j).numNodes := (hg j).le
          omega
        rw [IncrementTree.getD_contourHeights_graft (T₀ j) (J j) (hg j).le hle_p]
        rw [ite_eq_right (by omega : ¬ p j < p j),
          ite_eq_left (by omega : p j ≤ p j + 2 * (J j).numNodes)]
        have hsub : p j - p j = 0 := by omega
        rw [hsub, (IncrementTree.isDistanceTable (J j)).height_zero, add_zero]
      have hGi : (G.contourHeights 0).getD (i j) 0 =
          ((T₀ j).contourHeights 0).getD (p j) 0 +
            ((J j).contourHeights 0).getD (i j - p j) 0 := by
        change ((IncrementTree.graft (T₀ j) (p j) (J j)).contourHeights 0).getD
          (i j) 0 = _
        rw [IncrementTree.getD_contourHeights_graft (T₀ j) (J j) (hg j).le hle_i]
        have hip := hi_ge_p j
        rw [ite_eq_right (by omega : ¬ i j < p j), ite_eq_left (hi_le_pM j)]
      rw [hG]
      change (G.contourHeights 0).getD (p j) 0 ≤ (G.contourHeights 0).getD (i j) 0
      rw [hGp, hGi]
      exact Nat.le_add_right _ _
    have hscaled_le : ∀ j, (√(2 * n j))⁻¹ *
          (((T j).1.contourHeights 0).getD (p j) 0 : ℝ) ≤
        (√(2 * n j))⁻¹ * (((T j).1.contourHeights 0).getD (i j) 0 : ℝ) := by
      intro j
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hHi_ge_Hp j)
        (inv_nonneg.mpr (Real.sqrt_nonneg _))
    have hlim_p := tendsto_scaledContour_corner hTe (r := p) hp_le_N hpN
    have hlim_i := tendsto_scaledContour_corner hTe hi_le_N hi_tendsto
    exact le_of_tendsto_of_tendsto hlim_p hlim_i (Eventually.of_forall hscaled_le)
  have hscale_event : 0 < lam → ∀ᶠ j in atTop,
      distanceScale (n j) = ((N₀ j : ℝ) / (N j : ℝ)) ^ (1 / 4 : ℝ) *
        distanceScale ((T₀ j).numNodes) := by
    intro hpos
    have hN0top := tendsto_atTop_of_ratio hNtop hN0divN hpos
    have hnpos : ∀ᶠ j in atTop, 0 < n j := by
      have h := (tendsto_atTop.1 hn) 1
      filter_upwards [h] with j hj
      omega
    have hn0pos : ∀ᶠ j in atTop, 0 < (T₀ j).numNodes := by
      have h := (tendsto_atTop.1 hN0top) 1
      filter_upwards [h] with j hj
      dsimp [N₀] at hj
      omega
    filter_upwards [hnpos, hn0pos] with j hnj hn0j
    have hnz : n j ≠ 0 := by omega
    have hn0z : (T₀ j).numNodes ≠ 0 := by omega
    rw [distanceScale_eq_ratio_mul hnz hn0z]
    congr 1
    dsimp [N₀, N]
    push_cast
    field_simp [show (n j : ℝ) ≠ 0 by exact_mod_cast hnz]
  have hpow_tendsto : Tendsto (fun j => ((N₀ j : ℝ) / (N j : ℝ)) ^ (1 / 4 : ℝ))
      atTop (𝓝 (lam ^ (1 / 4 : ℝ))) :=
    ((Real.continuous_rpow_const (q := (1 / 4 : ℝ)) (by positivity)).tendsto lam).comp hN0divN
  have hlabel_zero : x.2.1 0 = 0 := by
    have hlim := hTz.eval (tendsto_const_nhds (x := (0 : I)))
    have hfun : (fun j => (T j).scaledLabels (0 : I)) = fun _ => 0 := by
      funext j
      rw [IncrementTreeWithEdges.scaledLabels_apply_of_eq (T j) (i := 0)
        (Nat.zero_le _) (by simp)]
      rw [IncrementTree.getD_contourLabels_zero (T j).1 0 0]
      simp
    rw [hfun] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hlabel_one : x.2.1 1 = 0 := by
    have hlim := hTz.eval (tendsto_const_nhds (x := (1 : I)))
    have hfun : (fun j => (T j).scaledLabels (1 : I)) = fun _ => 0 := by
      funext j
      rw [IncrementTreeWithEdges.scaledLabels_apply_of_eq (T j) (i := 2 * n j)
        le_rfl (by simp)]
      have hnum : 2 * n j = 2 * BinaryTree.numNodes (T j).1 :=
        congrArg (fun k => 2 * k) (T j).2.symm
      rw [hnum, contourLabels_getD_last_zero (T j).1 0]
      simp
    rw [hfun] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hdist_zero_endpoints : ∀ {s s' : I}, (s = 0 ∨ s = 1) → (s' = 0 ∨ s' = 1) →
      x.2.2 (s, s') = 0 := by
    intro s s' hs hs'
    have hlim := hTD.eval (tendsto_const_nhds (x := (s, s')))
    have hfun : (fun j => (T j).scaledDist (s, s')) = fun _ => 0 :=
      funext fun j => scaledDist_eq_zero_of_endpoints (T j) hs hs'
    rw [hfun] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have habs_sub_le : ∀ s t : I, |x₀.2.1 s - x₀.2.1 t| ≤ x₀.2.2 (s, t) := by
    intro s t
    have hLs : Tendsto (fun j => (T₀E j).scaledLabels s) atTop (𝓝 (x₀.2.1 s)) :=
      hTz0.eval (tendsto_const_nhds (x := s))
    have hLt : Tendsto (fun j => (T₀E j).scaledLabels t) atTop (𝓝 (x₀.2.1 t)) :=
      hTz0.eval (tendsto_const_nhds (x := t))
    have hAbs : Tendsto (fun j => |(T₀E j).scaledLabels s - (T₀E j).scaledLabels t|)
        atTop (𝓝 |x₀.2.1 s - x₀.2.1 t|) := (hLs.sub hLt).abs
    have hD : Tendsto (fun j => (T₀E j).scaledDist (s, t)) atTop (𝓝 (x₀.2.2 (s, t))) :=
      hTD0.eval (tendsto_const_nhds (x := (s, t)))
    exact le_of_tendsto_of_tendsto hAbs hD
      (Eventually.of_forall fun j => scaled_abs_sub_le (T₀E j) s t)
  have corners : ∀ {s t : I}, IsTimeAfterRemoval β₁ β₂ s t →
      ∃ r rhat : ℕ → ℕ,
        (∀ j, r j ≤ N₀ j) ∧ (∀ j, rhat j ≤ N j) ∧
        (lam ≠ 0 → Tendsto (fun j => (r j : ℝ) / (N₀ j : ℝ)) atTop (𝓝 (t : ℝ))) ∧
        Tendsto (fun j => (rhat j : ℝ) / (N j : ℝ)) atTop (𝓝 (s : ℝ)) ∧
        (∀ j, ((T j).1.contourLabels 0).getD (rhat j) 0 =
          ((T₀ j).contourLabels 0).getD (r j) 0) ∧
        (∀ j, cornerVertex (T j).1.plane (rhat j) =
          cornerVertex (T j).1.plane (skipBlock (p j) (M j) (r j))) := by
    intro s t hst
    by_cases hlam0 : lam = 0
    · have hs01 := isTimeAfterRemoval_eq_zero_or_one hlam0 hst
      rcases hs01 with hs0 | hs1
      · refine ⟨fun _ => 0, fun _ => 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · exact fun j => Nat.zero_le _
        · exact fun j => Nat.zero_le _
        · intro hne
          exact (hne hlam0).elim
        · rw [hs0]
          simp
        · intro j
          have h0 : ((T j).1.contourLabels 0).getD 0 0 = 0 :=
            IncrementTree.getD_contourLabels_zero (T j).1 0 0
          have h00 : ((T₀ j).contourLabels 0).getD 0 0 = 0 :=
            IncrementTree.getD_contourLabels_zero (T₀ j) 0 0
          rw [h0, h00]
        · intro j
          have hsk : skipBlock (p j) (M j) 0 = 0 := by
            simp [skipBlock]
          rw [hsk]
      · refine ⟨fun j => N₀ j, fun j => N j, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · exact fun j => le_rfl
        · exact fun j => le_rfl
        · intro hne
          exact (hne hlam0).elim
        · rw [hs1]
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hNposR] with j hj
          field_simp [hj.ne']
          simp
        · intro j
          dsimp only
          have hG := (hg j).eq_graft
          have hp0 : p j ≤ N₀ j := (hg j).le
          rw [hG, hN_add j]
          exact label_graft_after (T₀ j) (J j) hp0 le_rfl hp0
        · intro j
          dsimp only
          have hG := (hg j).eq_graft
          rw [hG]
          have hp0 : p j ≤ N₀ j := (hg j).le
          by_cases hpeq : N₀ j = p j
          · have hsk : skipBlock (p j) (M j) (N₀ j) = p j := by
              dsimp [skipBlock]
              rw [ite_eq_left (by omega : N₀ j ≤ p j)]
              exact hpeq
            have hindex : N j = p j + M j := by
              have := hN_add j
              omega
            rw [hsk, hindex]
            exact (IncrementTree.cornerVertex_graft_left (T₀ j) (J j) hp0).symm
          · have hsk : skipBlock (p j) (M j) (N₀ j) = N₀ j + M j := by
              dsimp [skipBlock]
              rw [ite_eq_right (by omega : ¬ N₀ j ≤ p j)]
            rw [hsk, ← hN_add j]
    · have hpos : 0 < lam := lt_of_le_of_ne hlam_nonneg (Ne.symm hlam0)
      have hN0top := tendsto_atTop_of_ratio hNtop hN0divN hpos
      rcases hst with ⟨hsle, hst_eq⟩ | ⟨hsge, hst_eq⟩
      · have htleu : (t : ℝ) ≤ (u : ℝ) := by
          have h1 : lam * (t : ℝ) ≤ lam * (u : ℝ) := by
            calc lam * (t : ℝ) = (s : ℝ) := hst_eq
              _ ≤ (β₁ : ℝ) := hsle
              _ = lam * (u : ℝ) := by rw [hβ1_real]; ring
          exact (mul_le_mul_iff_of_pos_left hpos).mp h1
        let r : ℕ → ℕ := fun j => min (⌊(N₀ j : ℝ) * (t : ℝ)⌋₊) (p j)
        have hrN0 : ∀ j, r j ≤ N₀ j := fun j =>
          (min_le_left _ _).trans (floor_mul_le (N₀ j) t)
        have hr_lim : Tendsto (fun j => (r j : ℝ) / (N₀ j : ℝ)) atTop (𝓝 (t : ℝ)) := by
          have hmin := (tendsto_natFloor_div N₀ hN0top t).min hpN0
          rw [min_eq_left htleu] at hmin
          refine hmin.congr' (Eventually.of_forall fun j => ?_)
          dsimp [r]
          change min ((⌊(N₀ j : ℝ) * (t : ℝ)⌋₊ : ℝ) / (N₀ j : ℝ))
              ((p j : ℝ) / (N₀ j : ℝ)) =
            ((min (⌊(N₀ j : ℝ) * (t : ℝ)⌋₊) (p j) : ℕ) : ℝ) / (N₀ j : ℝ)
          rw [Nat.cast_min]
          exact min_div_div_right (Nat.cast_nonneg (N₀ j)) _ _
        have hrN : Tendsto (fun j => (r j : ℝ) / (N j : ℝ)) atTop (𝓝 (s : ℝ)) := by
          have hprod := hr_lim.mul hN0divN
          have hlim_s : (t : ℝ) * lam = (s : ℝ) := by linarith
          rw [hlim_s] at hprod
          refine hprod.congr' (Eventually.of_forall fun j => ?_)
          exact (div_eq_div_mul_div_of_le hrN0 hN0_le_N j).symm
        refine ⟨r, r, hrN0, ?_, ?_, ?_, ?_, ?_⟩
        · exact fun j => (hrN0 j).trans (hN0_le_N j)
        · intro _
          exact hr_lim
        · exact hrN
        · intro j
          have hG := (hg j).eq_graft
          have hle_g : r j ≤ 2 * ((T₀ j).numNodes + (J j).numNodes) := by
            have hr0 := hrN0 j
            dsimp [N₀] at hr0
            omega
          rw [hG, IncrementTree.getD_contourLabels_graft (T₀ j) (J j) (hg j).le hle_g]
          by_cases hlt : r j < p j
          · rw [ite_eq_left hlt]
          · have heq : r j = p j := le_antisymm (min_le_right _ _) (le_of_not_gt hlt)
            rw [heq, ite_eq_right (by omega : ¬ p j < p j),
              ite_eq_left (by omega : p j ≤ p j + 2 * (J j).numNodes)]
            have hsub : p j - p j = 0 := by omega
            rw [hsub, IncrementTree.getD_contourLabels_zero (J j) 0 0, add_zero]
        · intro j
          dsimp [r]
          have hsk : skipBlock (p j) (M j) (min (⌊(N₀ j : ℝ) * (t : ℝ)⌋₊) (p j)) =
              min (⌊(N₀ j : ℝ) * (t : ℝ)⌋₊) (p j) := by
            dsimp [skipBlock]
            rw [ite_eq_left (min_le_right _ _)]
          rw [hsk]
      · have hu_le_t : (u : ℝ) ≤ (t : ℝ) := by
          have hst_ge : (β₁ : ℝ) ≤ (s : ℝ) - ((β₂ : ℝ) - (β₁ : ℝ)) := by
            have hsβ : (β₂ : ℝ) ≤ (s : ℝ) := hsge
            linarith
          have h1 : lam * (u : ℝ) ≤ lam * (t : ℝ) := by
            calc lam * (u : ℝ) = (β₁ : ℝ) := by rw [hβ1_real]; ring
              _ ≤ (s : ℝ) - ((β₂ : ℝ) - (β₁ : ℝ)) := hst_ge
              _ = lam * (t : ℝ) := hst_eq.symm
          exact (mul_le_mul_iff_of_pos_left hpos).mp h1
        let r : ℕ → ℕ := fun j => max (⌊(N₀ j : ℝ) * (t : ℝ)⌋₊) (p j)
        let rhat : ℕ → ℕ := fun j => r j + M j
        have hrN0 : ∀ j, r j ≤ N₀ j :=
          fun j => max_le (floor_mul_le (N₀ j) t) ((hg j).le)
        have hr_lim : Tendsto (fun j => (r j : ℝ) / (N₀ j : ℝ)) atTop (𝓝 (t : ℝ)) := by
          have hmax := (tendsto_natFloor_div N₀ hN0top t).max hpN0
          rw [max_eq_left hu_le_t] at hmax
          refine hmax.congr' (Eventually.of_forall fun j => ?_)
          dsimp [r]
          change max ((⌊(N₀ j : ℝ) * (t : ℝ)⌋₊ : ℝ) / (N₀ j : ℝ))
              ((p j : ℝ) / (N₀ j : ℝ)) =
            ((max (⌊(N₀ j : ℝ) * (t : ℝ)⌋₊) (p j) : ℕ) : ℝ) / (N₀ j : ℝ)
          rw [Nat.cast_max]
          exact max_div_div_right (Nat.cast_nonneg (N₀ j)) _ _
        have hrN : Tendsto (fun j => (r j : ℝ) / (N j : ℝ)) atTop (𝓝 ((t : ℝ) * lam)) := by
          have hprod := hr_lim.mul hN0divN
          refine hprod.congr' (Eventually.of_forall fun j => ?_)
          exact (div_eq_div_mul_div_of_le hrN0 hN0_le_N j).symm
        have hrhs : Tendsto (fun j => (rhat j : ℝ) / (N j : ℝ)) atTop (𝓝 (s : ℝ)) := by
          have hsum := hrN.add hMdivN
          have hlim_s : (t : ℝ) * lam + ((β₂ : ℝ) - (β₁ : ℝ)) = (s : ℝ) := by linarith
          rw [hlim_s] at hsum
          refine hsum.congr' (Eventually.of_forall fun j => ?_)
          dsimp [rhat]
          push_cast
          rw [add_div]
        refine ⟨r, rhat, hrN0, ?_, ?_, ?_, ?_, ?_⟩
        · intro j
          dsimp [rhat]
          have hr0 := hrN0 j
          have hsum := hN_add j
          dsimp [N, N₀, M] at hsum hr0 ⊢
          omega
        · intro _
          exact hr_lim
        · exact hrhs
        · intro j
          have hG := (hg j).eq_graft
          have hri : r j ≤ 2 * (T₀ j).numNodes := by
            simpa [N₀] using hrN0 j
          rw [hG]
          exact label_graft_after (T₀ j) (J j) (hg j).le hri (le_max_right _ _)
        · intro j
          have hG := (hg j).eq_graft
          rw [hG]
          have hpr : p j ≤ r j := le_max_right _ _
          by_cases hrp : r j = p j
          · have hsk : skipBlock (p j) (M j) (r j) = p j := by
              dsimp [skipBlock]
              rw [ite_eq_left (by omega : r j ≤ p j)]
              exact hrp
            have hrhat_eq : rhat j = p j + M j := by
              dsimp [rhat]
              rw [hrp]
            rw [hsk, hrhat_eq]
            exact (IncrementTree.cornerVertex_graft_left (T₀ j) (J j) (hg j).le).symm
          · have hsk : skipBlock (p j) (M j) (r j) = r j + M j := by
              dsimp [skipBlock]
              rw [ite_eq_right (by omega : ¬ r j ≤ p j)]
            rw [hsk]
  have hlabel_eq : ∀ s t : I, IsTimeAfterRemoval β₁ β₂ s t →
      lam ^ (1 / 4 : ℝ) * x₀.2.1 t = x.2.1 s := by
    intro s t hst
    by_cases hlam0 : lam = 0
    · have hs01 := isTimeAfterRemoval_eq_zero_or_one hlam0 hst
      have hzs : x.2.1 s = 0 := by
        rcases hs01 with rfl | rfl
        · exact hlabel_zero
        · exact hlabel_one
      rw [hlam0, Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0), zero_mul, hzs]
    · have hpos : 0 < lam := lt_of_le_of_ne hlam_nonneg (Ne.symm hlam0)
      obtain ⟨r, rhat, hrN0, hrhatN, hrt, hrs, hlab, _⟩ := corners hst
      have hzrhat : Tendsto (fun j => distanceScale (n j) *
          (((T j).1.contourLabels 0).getD (rhat j) 0 : ℝ)) atTop (𝓝 (x.2.1 s)) :=
        tendsto_scaledLabels_corner hTz hrhatN hrs
      have hz0r : Tendsto (fun j => distanceScale ((T₀ j).numNodes) *
          (((T₀ j).contourLabels 0).getD (r j) 0 : ℝ)) atTop (𝓝 (x₀.2.1 t)) :=
        tendsto_scaledLabels_corner hTz0 hrN0 (hrt hlam0)
      have hlim_left : Tendsto (fun j => ((N₀ j : ℝ) / (N j : ℝ)) ^ (1 / 4 : ℝ) *
          (distanceScale ((T₀ j).numNodes) *
            (((T₀ j).contourLabels 0).getD (r j) 0 : ℝ))) atTop
          (𝓝 (lam ^ (1 / 4 : ℝ) * x₀.2.1 t)) :=
        hpow_tendsto.mul hz0r
      have hzrhat' : Tendsto (fun j => distanceScale (n j) *
          (((T j).1.contourLabels 0).getD (rhat j) 0 : ℝ)) atTop
          (𝓝 (lam ^ (1 / 4 : ℝ) * x₀.2.1 t)) := by
        refine hlim_left.congr' ?_
        filter_upwards [hscale_event hpos] with j hscale
        rw [hlab j, hscale]
        ring
      exact tendsto_nhds_unique hzrhat' hzrhat
  have hdist_le : ∀ s t s' t' : I, IsTimeAfterRemoval β₁ β₂ s t →
      IsTimeAfterRemoval β₁ β₂ s' t' →
      lam ^ (1 / 4 : ℝ) * x₀.2.2 (t, t') ≤ x.2.2 (s, s') := by
    intro s t s' t' hst hst'
    by_cases hlam0 : lam = 0
    · rw [hlam0, Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0), zero_mul]
      exact tendsto_scaledDist_nonneg hTD s s'
    · have hpos : 0 < lam := lt_of_le_of_ne hlam_nonneg (Ne.symm hlam0)
      obtain ⟨r1, rhat1, hr1N0, hrhat1N, hrt1, hrs1, hlab1, hvert1⟩ := corners hst
      obtain ⟨r2, rhat2, hr2N0, hrhat2N, hrt2, hrs2, hlab2, hvert2⟩ := corners hst'
      have hd0lim : Tendsto (fun j => distanceScale ((T₀ j).numNodes) *
          ((T₀ j).mapDist (r1 j) (r2 j) : ℝ)) atTop (𝓝 (x₀.2.2 (t, t'))) :=
        tendsto_scaledDist_corner hTD0 hr1N0 hr2N0 (hrt1 hlam0) (hrt2 hlam0)
      have hleft : Tendsto (fun j => ((N₀ j : ℝ) / (N j : ℝ)) ^ (1 / 4 : ℝ) *
          (distanceScale ((T₀ j).numNodes) *
            ((T₀ j).mapDist (r1 j) (r2 j) : ℝ))) atTop
          (𝓝 (lam ^ (1 / 4 : ℝ) * x₀.2.2 (t, t'))) :=
        hpow_tendsto.mul hd0lim
      have hright : Tendsto (fun j => distanceScale (n j) *
          ((T j).1.mapDist (rhat1 j) (rhat2 j) : ℝ)) atTop (𝓝 (x.2.2 (s, s'))) :=
        tendsto_scaledDist_corner hTD hrhat1N hrhat2N hrs1 hrs2
      have hdistj : ∀ j, (T₀ j).mapDist (r1 j) (r2 j) ≤
          (T j).1.mapDist (rhat1 j) (rhat2 j) := by
        intro j
        have hG := (hg j).eq_graft
        have hle_g := IncrementTree.mapDist_le_mapDist_graft (T₀ j) (J j) (hg j).le
          (by simpa [N₀] using hr1N0 j) (by simpa [N₀] using hr2N0 j)
        have hle_g' := hle_g
        rw [← hG] at hle_g'
        have hMapt : (T j).1.mapDist (rhat1 j) (rhat2 j) =
            (T j).1.mapDist (skipBlock (p j) (M j) (r1 j))
              (skipBlock (p j) (M j) (r2 j)) :=
          mapDist_congr_cornerVertex (T j).1 (hvert1 j) (hvert2 j)
        rw [← hMapt] at hle_g'
        simpa [M] using hle_g'
      have hle_event : ∀ᶠ j in atTop,
          ((N₀ j : ℝ) / (N j : ℝ)) ^ (1 / 4 : ℝ) *
            (distanceScale ((T₀ j).numNodes) *
              ((T₀ j).mapDist (r1 j) (r2 j) : ℝ)) ≤
          distanceScale (n j) * ((T j).1.mapDist (rhat1 j) (rhat2 j) : ℝ) := by
        filter_upwards [hscale_event hpos] with j hscale
        rw [hscale]
        have hfac : 0 ≤ ((N₀ j : ℝ) / (N j : ℝ)) ^ (1 / 4 : ℝ) *
            distanceScale ((T₀ j).numNodes) :=
          mul_nonneg (Real.rpow_nonneg (by positivity) _) (distanceScale_nonneg _)
        have hdistj_real : ((T₀ j).mapDist (r1 j) (r2 j) : ℝ) ≤
            ((T j).1.mapDist (rhat1 j) (rhat2 j) : ℝ) := by
          exact_mod_cast hdistj j
        have h := mul_le_mul_of_nonneg_left hdistj_real hfac
        simpa [mul_assoc] using h
      exact le_of_tendsto_of_tendsto hleft hright hle_event
  have hle_dist : ∀ s t s' t' : I, IsTimeAfterRemoval β₁ β₂ s t →
      IsTimeAfterRemoval β₁ β₂ s' t' →
      2 * x.2.1 β₁ < x.2.1 s + x.2.1 s' - lam ^ (1 / 4 : ℝ) * x₀.2.2 (t, t') →
      x.2.2 (s, s') ≤ lam ^ (1 / 4 : ℝ) * x₀.2.2 (t, t') := by
    intro s t s' t' hst hst' hstrict
    by_cases hlam0 : lam = 0
    · have hs01 := isTimeAfterRemoval_eq_zero_or_one hlam0 hst
      have hs'01 := isTimeAfterRemoval_eq_zero_or_one hlam0 hst'
      have hzero := hdist_zero_endpoints hs01 hs'01
      rw [hlam0, Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0), zero_mul, hzero]
    · have hpos : 0 < lam := lt_of_le_of_ne hlam_nonneg (Ne.symm hlam0)
      obtain ⟨r1, rhat1, hr1N0, hrhat1N, hrt1, hrs1, hlab1, hvert1⟩ := corners hst
      obtain ⟨r2, rhat2, hr2N0, hrhat2N, hrt2, hrs2, hlab2, hvert2⟩ := corners hst'
      have hL1T := tendsto_scaledLabels_corner hTz hrhat1N hrs1
      have hL1 : Tendsto (fun j => distanceScale (n j) *
          (((T₀ j).contourLabels 0).getD (r1 j) 0 : ℝ)) atTop (𝓝 (x.2.1 s)) := by
        refine hL1T.congr' (Eventually.of_forall fun j => ?_)
        rw [hlab1 j]
      have hL2T := tendsto_scaledLabels_corner hTz hrhat2N hrs2
      have hL2 : Tendsto (fun j => distanceScale (n j) *
          (((T₀ j).contourLabels 0).getD (r2 j) 0 : ℝ)) atTop (𝓝 (x.2.1 s')) := by
        refine hL2T.congr' (Eventually.of_forall fun j => ?_)
        rw [hlab2 j]
      have hd0lim := tendsto_scaledDist_corner hTD0 hr1N0 hr2N0 (hrt1 hlam0) (hrt2 hlam0)
      have hDist0 : Tendsto (fun j => distanceScale (n j) *
          ((T₀ j).mapDist (r1 j) (r2 j) : ℝ)) atTop
          (𝓝 (lam ^ (1 / 4 : ℝ) * x₀.2.2 (t, t'))) := by
        have hleft := hpow_tendsto.mul hd0lim
        refine hleft.congr' ?_
        filter_upwards [hscale_event hpos] with j hscale
        rw [hscale]
        ring
      have hLpT := tendsto_scaledLabels_corner hTz hp_le_N hpN
      have hLp : Tendsto (fun j => distanceScale (n j) *
          (((T₀ j).contourLabels 0).getD (p j) 0 : ℝ)) atTop (𝓝 (x.2.1 β₁)) := by
        refine hLpT.congr' (Eventually.of_forall fun j => ?_)
        have hG := (hg j).eq_graft
        have hlp : ((T j).1.contourLabels 0).getD (p j) 0 =
            ((T₀ j).contourLabels 0).getD (p j) 0 := by
          rw [hG]
          exact label_graft_at_p (T₀ j) (J j) (hg j).le
        rw [hlp]
      let E : ℕ → ℤ := fun j =>
        ((T₀ j).contourLabels 0).getD (r1 j) 0 +
          ((T₀ j).contourLabels 0).getD (r2 j) 0 -
          ((T₀ j).mapDist (r1 j) (r2 j) : ℤ) -
          2 * ((T₀ j).contourLabels 0).getD (p j) 0
      have hcomb := ((hL1.add hL2).sub hDist0).sub (hLp.const_mul 2)
      have hF : Tendsto (fun j => distanceScale (n j) * (E j : ℝ)) atTop
          (𝓝 (x.2.1 s + x.2.1 s' - lam ^ (1 / 4 : ℝ) * x₀.2.2 (t, t') -
            2 * x.2.1 β₁)) := by
        refine hcomb.congr' (Eventually.of_forall fun j => ?_)
        dsimp [E]
        push_cast
        ring
      have hposlim : 0 < x.2.1 s + x.2.1 s' -
          lam ^ (1 / 4 : ℝ) * x₀.2.2 (t, t') - 2 * x.2.1 β₁ := by linarith
      have hev_pos : ∀ᶠ j in atTop, 0 < distanceScale (n j) * (E j : ℝ) :=
        (tendsto_order.1 hF).1 0 hposlim
      have hnpos : ∀ᶠ j in atTop, 0 < n j := by
        have h := (tendsto_atTop.1 hn) 1
        filter_upwards [h] with j hj
        omega
      have hle_event : ∀ᶠ j in atTop,
          distanceScale (n j) * ((T j).1.mapDist (rhat1 j) (rhat2 j) : ℝ) ≤
          ((N₀ j : ℝ) / (N j : ℝ)) ^ (1 / 4 : ℝ) *
            (distanceScale ((T₀ j).numNodes) *
              ((T₀ j).mapDist (r1 j) (r2 j) : ℝ)) := by
        filter_upwards [hev_pos, hnpos, hscale_event hpos] with j hEj hnj hscale
        have hEpos : 0 < E j := by
          have hscale_pos : 0 < distanceScale (n j) := by
            unfold distanceScale
            have hcast : (0 : ℝ) < (n j : ℝ) := by exact_mod_cast hnj
            positivity
          have hEreal : 0 < (E j : ℝ) := by
            by_contra hle
            have hE_nonpos : (E j : ℝ) ≤ 0 := le_of_not_gt hle
            have hprod_nonpos : distanceScale (n j) * (E j : ℝ) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos hscale_pos.le hE_nonpos
            linarith
          exact_mod_cast hEreal
        have hlow : 2 * ((T₀ j).contourLabels 0).getD (p j) 0 ≤
            ((T₀ j).contourLabels 0).getD (r1 j) 0 +
              ((T₀ j).contourLabels 0).getD (r2 j) 0 -
              ((T₀ j).mapDist (r1 j) (r2 j) : ℤ) := by
          dsimp [E] at hEpos
          omega
        have hmap := IncrementTree.mapDist_graft_le (T₀ j) (J j) (hg j).le
          (by simpa [N₀] using hr1N0 j) (by simpa [N₀] using hr2N0 j) hlow
        have hG := (hg j).eq_graft
        rw [← hG] at hmap
        have hMapt : (T j).1.mapDist (rhat1 j) (rhat2 j) =
            (T j).1.mapDist (skipBlock (p j) (M j) (r1 j))
              (skipBlock (p j) (M j) (r2 j)) :=
          mapDist_congr_cornerVertex (T j).1 (hvert1 j) (hvert2 j)
        rw [hMapt]
        have hmap' : (T j).1.mapDist (skipBlock (p j) (M j) (r1 j))
            (skipBlock (p j) (M j) (r2 j)) ≤ (T₀ j).mapDist (r1 j) (r2 j) := by
          simpa [M] using hmap
        rw [hscale]
        have hfac : 0 ≤ ((N₀ j : ℝ) / (N j : ℝ)) ^ (1 / 4 : ℝ) *
            distanceScale ((T₀ j).numNodes) :=
          mul_nonneg (Real.rpow_nonneg (by positivity) _) (distanceScale_nonneg _)
        have hmap'_real : ((T j).1.mapDist (skipBlock (p j) (M j) (r1 j))
            (skipBlock (p j) (M j) (r2 j)) : ℝ) ≤
            ((T₀ j).mapDist (r1 j) (r2 j) : ℝ) := by
          exact_mod_cast hmap'
        have h := mul_le_mul_of_nonneg_left hmap'_real hfac
        simpa [mul_assoc] using h
      have hright : Tendsto (fun j => distanceScale (n j) *
          ((T j).1.mapDist (rhat1 j) (rhat2 j) : ℝ)) atTop (𝓝 (x.2.2 (s, s'))) :=
        tendsto_scaledDist_corner hTD hrhat1N hrhat2N hrs1 hrs2
      have hleft : Tendsto (fun j => ((N₀ j : ℝ) / (N j : ℝ)) ^ (1 / 4 : ℝ) *
          (distanceScale ((T₀ j).numNodes) *
            ((T₀ j).mapDist (r1 j) (r2 j) : ℝ))) atTop
          (𝓝 (lam ^ (1 / 4 : ℝ) * x₀.2.2 (t, t'))) :=
        hpow_tendsto.mul hd0lim
      exact le_of_tendsto_of_tendsto hright hleft hle_event
  exact
    { left_mem := hleft_mem
      right_mem := hright_mem
      mem_uIcc := hmem_uIcc
      contour_eq := hcontour_eq
      contour_eq' := hcontour_eq'
      contour_le := hcontour_le
      isTimeAfterRemoval := htime
      abs_sub_le := habs_sub_le
      label_eq := hlabel_eq
      dist_le := hdist_le
      le_dist := hle_dist }

end BrownianMap

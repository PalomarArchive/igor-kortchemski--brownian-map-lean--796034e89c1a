/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Geodesics.LowBlock
public import BrownianMap.Limits.TripleLaw
import BrownianMap.Quadrangulations.SegmentDistance
import BrownianMap.Limits.DistanceTable
import all BrownianMap.Geodesics.SegmentLimit

/-!
# Limits of low segments without confluence

Theorems transferring the failure of the confluence condition at the left or right boundary of the
slices of low segments to a low block of the limit.
-/

@[expose] public section

open Filter Topology Set
open scoped unitInterval

namespace BrownianMap

private lemma isLabelledContour_cornerVertex_tree {n : ℕ} (T : IncrementTreeWithEdges n) :
    IsLabelledContour (cornerVertex T.1.plane) (2 * n) T.1.vertexLabel := by
  simpa [T.2] using isLabelledContour_cornerVertex_vertexLabel' T.1

private lemma isCyclicCornerGraph_cornerGraph_tree {n : ℕ} (T : IncrementTreeWithEdges n) :
    IsCyclicCornerGraph (cornerVertex T.1.plane) (2 * n) T.1.vertexLabel
      (cornerGraph T.1.plane T.1.vertexLabel) := by
  have hs : 2 * n = 2 * (T.1.plane.size - 1) := by
    rw [IncrementTree.size_plane, T.2]
    omega
  rw [hs]
  exact isCyclicCornerGraph_cornerVertex_iff.mpr (isCornerGraph_cornerGraph _ _)

private lemma isLowSegment_cornerVertex_eq {n : ℕ} {T : IncrementTreeWithEdges n}
    {τ : I} {lam : ℝ} {α β μ : ℕ} (hseg : T.IsLowSegment τ lam α β μ) :
    cornerVertex T.1.plane α = cornerVertex T.1.plane β := by
  have hβN : β ≤ 2 * T.1.numNodes := by
    rw [T.2]
    exact hseg.right_le
  exact (IncrementTree.cornerVertex_eq_iff T.1 hseg.left_le_right hβN).mpr
    ⟨hseg.height_eq, hseg.height_le⟩

private lemma scaledLabels_ge_const {n : ℕ} (T : IncrementTreeWithEdges n) (hn : 0 < n)
    {i₀ i₁ : ℕ} {m : ℤ}
    (hL : ∀ q, i₀ ≤ q → q ≤ i₁ → m ≤ (T.1.contourLabels 0).getD q 0)
    {s : I} (hs₀ : (i₀ : ℝ) ≤ ((2 * n : ℕ) : ℝ) * (s : ℝ))
    (hs₁ : ((2 * n : ℕ) : ℝ) * (s : ℝ) ≤ (i₁ : ℝ)) :
    distanceScale n * (m : ℝ) ≤ T.scaledLabels s := by
  have hL' : ∀ q, i₀ ≤ q → q ≤ i₁ → (m : ℝ) ≤
      (((T.1.contourLabels 0).getD q 0 : ℤ) : ℝ) := by
    intro q h1 h2
    exact_mod_cast hL q h1 h2
  have hinterp := interpolate_ge_of_interval hL' hs₀ hs₁
  rw [scaledLabels_eq_smul_interpolate]
  exact mul_le_mul_of_nonneg_left hinterp (distanceScale_pos' hn).le

private lemma scaledContour_ge_grid {n : ℕ} (T : IncrementTreeWithEdges n) (hn : 0 < n)
    {i₀ i₁ : ℕ} (h₁ : i₁ ≤ 2 * n)
    (hH : ∀ q, i₀ ≤ q → q ≤ i₁ →
      (T.1.contourHeights 0).getD i₁ 0 ≤ (T.1.contourHeights 0).getD q 0)
    {s : I} (hs₀ : (i₀ : ℝ) ≤ ((2 * n : ℕ) : ℝ) * (s : ℝ))
    (hs₁ : ((2 * n : ℕ) : ℝ) * (s : ℝ) ≤ (i₁ : ℝ)) :
    T.scaledContour (segGridPoint (2 * n) i₁ h₁) ≤ T.scaledContour s := by
  have hsc_pos : 0 < (√(2 * n))⁻¹ := by
    have h2n : (0 : ℝ) < (2 * n : ℕ) := by
      exact_mod_cast Nat.mul_pos (by norm_num) hn
    positivity
  have hH' : ∀ q, i₀ ≤ q → q ≤ i₁ →
      (((T.1.contourHeights 0).getD i₁ 0 : ℕ) : ℝ) ≤
        (((T.1.contourHeights 0).getD q 0 : ℕ) : ℝ) := by
    intro q h1 h2
    exact_mod_cast hH q h1 h2
  have hinterp := interpolate_ge_of_interval hH' hs₀ hs₁
  rw [IncrementTreeWithEdges.scaledContour_apply_of_eq T h₁ (mul_segGridPoint _ _ _)]
  rw [IncrementTreeWithEdges.scaledContour, IncrementTreeWithEdges.contourFunction_plane,
    ContinuousMap.smul_apply, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left hinterp hsc_pos.le

private lemma scaledContour_ge_grid_left {n : ℕ} (T : IncrementTreeWithEdges n) (hn : 0 < n)
    {i₀ i₁ : ℕ} (h₀ : i₀ ≤ 2 * n)
    (hH : ∀ q, i₀ ≤ q → q ≤ i₁ →
      (T.1.contourHeights 0).getD i₀ 0 ≤ (T.1.contourHeights 0).getD q 0)
    {s : I} (hs₀ : (i₀ : ℝ) ≤ ((2 * n : ℕ) : ℝ) * (s : ℝ))
    (hs₁ : ((2 * n : ℕ) : ℝ) * (s : ℝ) ≤ (i₁ : ℝ)) :
    T.scaledContour (segGridPoint (2 * n) i₀ h₀) ≤ T.scaledContour s := by
  have hsc_pos : 0 < (√(2 * n))⁻¹ := by
    have h2n : (0 : ℝ) < (2 * n : ℕ) := by
      exact_mod_cast Nat.mul_pos (by norm_num) hn
    positivity
  have hH' : ∀ q, i₀ ≤ q → q ≤ i₁ →
      (((T.1.contourHeights 0).getD i₀ 0 : ℕ) : ℝ) ≤
        (((T.1.contourHeights 0).getD q 0 : ℕ) : ℝ) := by
    intro q h1 h2
    exact_mod_cast hH q h1 h2
  have hinterp := interpolate_ge_of_interval hH' hs₀ hs₁
  rw [IncrementTreeWithEdges.scaledContour_apply_of_eq T h₀ (mul_segGridPoint _ _ _)]
  rw [IncrementTreeWithEdges.scaledContour, IncrementTreeWithEdges.contourFunction_plane,
    ContinuousMap.smul_apply, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left hinterp hsc_pos.le

private lemma ge_of_tendsto_interval {f : ℕ → C(I, ℝ)} {f₀ : C(I, ℝ)}
    {a b : ℕ → I} {a₀ b₀ : I}
    (hf : Tendsto f atTop (𝓝 f₀)) (ha : Tendsto a atTop (𝓝 a₀))
    (hb : Tendsto b atTop (𝓝 b₀)) (hab : ∀ k, a k ≤ b k)
    (hle : ∀ k, ∀ r ∈ Icc (a k) (b k), f k (b k) ≤ f k r) :
    ∀ r ∈ Icc a₀ b₀, f₀ b₀ ≤ f₀ r := by
  have hat : Tendsto (fun k => (a k : ℝ)) atTop (𝓝 (a₀ : ℝ)) := tendsto_subtype_rng.mp ha
  have hbt : Tendsto (fun k => (b k : ℝ)) atTop (𝓝 (b₀ : ℝ)) := tendsto_subtype_rng.mp hb
  intro r hr
  rcases eq_or_lt_of_le hr.1 with hra | har
  · rw [← hra]
    have h1 : Tendsto (fun k => f k (b k)) atTop (𝓝 (f₀ b₀)) :=
      tendsto_eval_of_tendsto hf hb
    have h2 : Tendsto (fun k => f k (a k)) atTop (𝓝 (f₀ a₀)) :=
      tendsto_eval_of_tendsto hf ha
    refine le_of_tendsto_of_tendsto h1 h2 (Eventually.of_forall fun k => ?_)
    exact hle k (a k) ⟨le_rfl, hab k⟩
  rcases eq_or_lt_of_le hr.2 with hrb | hrb
  · rw [hrb]
  · have hrin : ∀ᶠ k in atTop, a k < r ∧ r < b k := by
      have h1 : ∀ᶠ k in atTop, (a k : ℝ) < (r : ℝ) :=
        hat.eventually_lt tendsto_const_nhds har
      have h2 : ∀ᶠ k in atTop, (r : ℝ) < (b k : ℝ) :=
        tendsto_const_nhds.eventually_lt hbt hrb
      filter_upwards [h1, h2] with k hk1 hk2
      exact ⟨Subtype.coe_lt_coe.mp hk1, Subtype.coe_lt_coe.mp hk2⟩
    have h1 : Tendsto (fun k => f k (b k)) atTop (𝓝 (f₀ b₀)) :=
      tendsto_eval_of_tendsto hf hb
    have h2 : Tendsto (fun k => f k r) atTop (𝓝 (f₀ r)) :=
      tendsto_eval_of_tendsto hf tendsto_const_nhds
    refine le_of_tendsto_of_tendsto h1 h2 ?_
    filter_upwards [hrin] with k hk
    exact hle k r ⟨hk.1.le, hk.2.le⟩

private lemma left_le_of_tendsto_interval {f : ℕ → C(I, ℝ)} {f₀ : C(I, ℝ)}
    {a b : ℕ → I} {a₀ b₀ : I}
    (hf : Tendsto f atTop (𝓝 f₀)) (ha : Tendsto a atTop (𝓝 a₀))
    (hb : Tendsto b atTop (𝓝 b₀)) (hab : ∀ k, a k ≤ b k)
    (hle : ∀ k, ∀ r ∈ Icc (a k) (b k), f k (a k) ≤ f k r) :
    ∀ r ∈ Icc a₀ b₀, f₀ a₀ ≤ f₀ r := by
  have hat : Tendsto (fun k => (a k : ℝ)) atTop (𝓝 (a₀ : ℝ)) := tendsto_subtype_rng.mp ha
  have hbt : Tendsto (fun k => (b k : ℝ)) atTop (𝓝 (b₀ : ℝ)) := tendsto_subtype_rng.mp hb
  intro r hr
  rcases eq_or_lt_of_le hr.1 with hra | har
  · rw [← hra]
  rcases eq_or_lt_of_le hr.2 with hrb | hrb
  · rw [hrb]
    have h1 : Tendsto (fun k => f k (a k)) atTop (𝓝 (f₀ a₀)) :=
      tendsto_eval_of_tendsto hf ha
    have h2 : Tendsto (fun k => f k (b k)) atTop (𝓝 (f₀ b₀)) :=
      tendsto_eval_of_tendsto hf hb
    refine le_of_tendsto_of_tendsto h1 h2 (Eventually.of_forall fun k => ?_)
    exact hle k (b k) ⟨hab k, le_rfl⟩
  · have hrin : ∀ᶠ k in atTop, a k < r ∧ r < b k := by
      have h1 : ∀ᶠ k in atTop, (a k : ℝ) < (r : ℝ) :=
        hat.eventually_lt tendsto_const_nhds har
      have h2 : ∀ᶠ k in atTop, (r : ℝ) < (b k : ℝ) :=
        tendsto_const_nhds.eventually_lt hbt hrb
      filter_upwards [h1, h2] with k hk1 hk2
      exact ⟨Subtype.coe_lt_coe.mp hk1, Subtype.coe_lt_coe.mp hk2⟩
    have h1 : Tendsto (fun k => f k (a k)) atTop (𝓝 (f₀ a₀)) :=
      tendsto_eval_of_tendsto hf ha
    have h2 : Tendsto (fun k => f k r) atTop (𝓝 (f₀ r)) :=
      tendsto_eval_of_tendsto hf tendsto_const_nhds
    refine le_of_tendsto_of_tendsto h1 h2 ?_
    filter_upwards [hrin] with k hk
    exact hle k r ⟨hk.1.le, hk.2.le⟩

private lemma interval_lower_bound_tendsto {f : ℕ → C(I, ℝ)} {f₀ : C(I, ℝ)}
    {c : ℕ → ℝ} {c₀ : ℝ} {a b : ℕ → I} {a₀ b₀ : I}
    (hf : Tendsto f atTop (𝓝 f₀)) (hc : Tendsto c atTop (𝓝 c₀))
    (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀))
    (hab : ∀ k, a k ≤ b k)
    (hle : ∀ k, ∀ r ∈ Icc (a k) (b k), c k ≤ f k r) :
    ∀ r ∈ Icc a₀ b₀, c₀ ≤ f₀ r := by
  have hat : Tendsto (fun k => (a k : ℝ)) atTop (𝓝 (a₀ : ℝ)) := tendsto_subtype_rng.mp ha
  have hbt : Tendsto (fun k => (b k : ℝ)) atTop (𝓝 (b₀ : ℝ)) := tendsto_subtype_rng.mp hb
  intro r hr
  rcases eq_or_lt_of_le hr.1 with hra | har
  · rw [← hra]
    have h1 : Tendsto (fun k => f k (a k)) atTop (𝓝 (f₀ a₀)) :=
      tendsto_eval_of_tendsto hf ha
    refine le_of_tendsto_of_tendsto hc h1 (Eventually.of_forall fun k => ?_)
    exact hle k (a k) ⟨le_rfl, hab k⟩
  rcases eq_or_lt_of_le hr.2 with hrb | hrb
  · rw [hrb]
    have h1 : Tendsto (fun k => f k (b k)) atTop (𝓝 (f₀ b₀)) :=
      tendsto_eval_of_tendsto hf hb
    refine le_of_tendsto_of_tendsto hc h1 (Eventually.of_forall fun k => ?_)
    exact hle k (b k) ⟨hab k, le_rfl⟩
  · have hrin : ∀ᶠ k in atTop, a k < r ∧ r < b k := by
      have h1 : ∀ᶠ k in atTop, (a k : ℝ) < (r : ℝ) :=
        hat.eventually_lt tendsto_const_nhds har
      have h2 : ∀ᶠ k in atTop, (r : ℝ) < (b k : ℝ) :=
        tendsto_const_nhds.eventually_lt hbt hrb
      filter_upwards [h1, h2] with k hk1 hk2
      exact ⟨Subtype.coe_lt_coe.mp hk1, Subtype.coe_lt_coe.mp hk2⟩
    have h1 : Tendsto (fun k => f k r) atTop (𝓝 (f₀ r)) :=
      tendsto_eval_of_tendsto hf tendsto_const_nhds
    refine le_of_tendsto_of_tendsto hc h1 ?_
    filter_upwards [hrin] with k hk
    exact hle k r ⟨hk.1.le, hk.2.le⟩

private lemma tendsto_scaledLabels_of_div {φ : ℕ → ℕ}
    {T : ∀ k, IncrementTreeWithEdges (φ k)} {z : C(I, ℝ)}
    (hz : Tendsto (fun k => (T k).scaledLabels) atTop (𝓝 z))
    {r : ℕ → ℕ} (hr : ∀ k, r k ≤ 2 * φ k) {s : I}
    (hdiv : Tendsto (fun k => (r k : ℝ) / (2 * φ k : ℕ)) atTop (𝓝 (s : ℝ))) :
    Tendsto (fun k => distanceScale (φ k) *
      (((T k).1.contourLabels 0).getD (r k) 0 : ℝ)) atTop (𝓝 (z s)) := by
  have hgrid : Tendsto (fun k => segGridPoint (2 * φ k) (r k) (hr k)) atTop (𝓝 s) :=
    tendsto_segGridPoint_of_div hdiv
  have h := tendsto_eval_of_tendsto hz hgrid
  refine h.congr' (Eventually.of_forall fun k => ?_)
  exact scaledLabels_apply_grid (T k) (hr k)

private lemma tendsto_scaledDist_of_div {φ : ℕ → ℕ}
    {T : ∀ k, IncrementTreeWithEdges (φ k)} {D : C(I × I, ℝ)}
    (hD : Tendsto (fun k => (T k).scaledDist) atTop (𝓝 D))
    {r r' : ℕ → ℕ} (hr : ∀ k, r k ≤ 2 * φ k) (hr' : ∀ k, r' k ≤ 2 * φ k)
    {s t : I}
    (hdiv : Tendsto (fun k => (r k : ℝ) / (2 * φ k : ℕ)) atTop (𝓝 (s : ℝ)))
    (hdiv' : Tendsto (fun k => (r' k : ℝ) / (2 * φ k : ℕ)) atTop (𝓝 (t : ℝ))) :
    Tendsto (fun k => distanceScale (φ k) *
      ((T k).1.mapDist (r k) (r' k) : ℝ)) atTop (𝓝 (D (s, t))) := by
  have hgrid : Tendsto (fun k => segGridPoint (2 * φ k) (r k) (hr k)) atTop (𝓝 s) :=
    tendsto_segGridPoint_of_div hdiv
  have hgrid' : Tendsto (fun k => segGridPoint (2 * φ k) (r' k) (hr' k)) atTop (𝓝 t) :=
    tendsto_segGridPoint_of_div hdiv'
  have hpair : Tendsto (fun k => (segGridPoint (2 * φ k) (r k) (hr k),
      segGridPoint (2 * φ k) (r' k) (hr' k))) atTop (𝓝 (s, t)) :=
    hgrid.prodMk_nhds hgrid'
  have h := tendsto_eval₂_of_tendsto hD hpair
  refine h.congr' (Eventually.of_forall fun k => ?_)
  exact scaledDist_apply_grid (T k) (hr k) (hr' k)

private lemma isFirstHitFrom_of_tendsto {φ : ℕ → ℕ}
    {T : ∀ k, IncrementTreeWithEdges (φ k)} {z : C(I, ℝ)}
    (hφpos : ∀ k, 0 < φ k)
    (hz : Tendsto (fun k => (T k).scaledLabels) atTop (𝓝 z))
    {c p : ℕ → ℕ} {c₀ s : I}
    (hcN : ∀ k, c k ≤ 2 * φ k) (hpN : ∀ k, p k ≤ 2 * φ k)
    (hcp : ∀ k, c k ≤ p k)
    (hfirst : ∀ k, ∀ q, c k ≤ q → q < p k →
      ((T k).1.contourLabels 0).getD (p k) 0 <
        ((T k).1.contourLabels 0).getD q 0)
    (hcdiv : Tendsto (fun k => (c k : ℝ) / (2 * φ k : ℕ)) atTop (𝓝 (c₀ : ℝ)))
    (hpdiv : Tendsto (fun k => (p k : ℝ) / (2 * φ k : ℕ)) atTop (𝓝 (s : ℝ))) :
    IsFirstHitFrom z c₀ s := by
  refine ⟨?_, ?_⟩
  · change (c₀ : ℝ) ≤ (s : ℝ)
    refine le_of_tendsto_of_tendsto hcdiv hpdiv (Eventually.of_forall fun k => ?_)
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcp k) (Nat.cast_nonneg _)
  · have hcgrid : Tendsto (fun k => segGridPoint (2 * φ k) (c k) (hcN k)) atTop (𝓝 c₀) :=
      tendsto_segGridPoint_of_div hcdiv
    have hpgrid : Tendsto (fun k => segGridPoint (2 * φ k) (p k) (hpN k)) atTop (𝓝 s) :=
      tendsto_segGridPoint_of_div hpdiv
    have hab : ∀ k, segGridPoint (2 * φ k) (c k) (hcN k) ≤
        segGridPoint (2 * φ k) (p k) (hpN k) := fun k =>
      segGridPoint_mono (hcp k) (hcN k) (hpN k)
    have hle : ∀ k, ∀ r ∈ Icc (segGridPoint (2 * φ k) (c k) (hcN k))
        (segGridPoint (2 * φ k) (p k) (hpN k)),
        (T k).scaledLabels (segGridPoint (2 * φ k) (p k) (hpN k)) ≤
          (T k).scaledLabels r := by
      intro k r hr
      have hL : ∀ q, c k ≤ q → q ≤ p k →
          ((T k).1.contourLabels 0).getD (p k) 0 ≤
            ((T k).1.contourLabels 0).getD q 0 := by
        intro q hcq hqp
        rcases eq_or_lt_of_le hqp with hqp' | hqp'
        · rw [hqp']
        · exact (hfirst k q hcq hqp').le
      have hNpos : (0 : ℝ) < ((2 * φ k : ℕ) : ℝ) := by
        have := hφpos k
        exact_mod_cast (show 0 < 2 * φ k by omega)
      have hs₀ : (c k : ℝ) ≤ ((2 * φ k : ℕ) : ℝ) * (r : ℝ) := by
        have h' : (segGridPoint (2 * φ k) (c k) (hcN k) : ℝ) ≤ (r : ℝ) := hr.1
        calc (c k : ℝ) = ((2 * φ k : ℕ) : ℝ) *
              (segGridPoint (2 * φ k) (c k) (hcN k) : ℝ) :=
              (mul_segGridPoint _ _ _).symm
          _ ≤ ((2 * φ k : ℕ) : ℝ) * (r : ℝ) :=
              mul_le_mul_of_nonneg_left h' hNpos.le
      have hs₁ : ((2 * φ k : ℕ) : ℝ) * (r : ℝ) ≤ (p k : ℝ) := by
        have h' : (r : ℝ) ≤ (segGridPoint (2 * φ k) (p k) (hpN k) : ℝ) := hr.2
        calc ((2 * φ k : ℕ) : ℝ) * (r : ℝ)
            ≤ ((2 * φ k : ℕ) : ℝ) * (segGridPoint (2 * φ k) (p k) (hpN k) : ℝ) :=
              mul_le_mul_of_nonneg_left h' hNpos.le
          _ = (p k : ℝ) := mul_segGridPoint _ _ _
      have hcont := scaledLabels_ge_const (T k) (hφpos k)
        (m := ((T k).1.contourLabels 0).getD (p k) 0) hL hs₀ hs₁
      rw [scaledLabels_apply_grid (T k) (hpN k)]
      exact hcont
    exact ge_of_tendsto_interval hz hcgrid hpgrid hab hle

private lemma tendsto_scaledContour_of_scaledTriple {φ : ℕ → ℕ}
    {T : ∀ k, IncrementTreeWithEdges (φ k)}
    {x : C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)}
    (hx : Tendsto (fun k => (T k).scaledTriple) atTop (𝓝 x)) :
    Tendsto (fun k => (T k).scaledContour) atTop (𝓝 x.1) := by
  have h := (continuous_fst.tendsto x).comp hx
  simpa [IncrementTreeWithEdges.scaledTriple, Function.comp_def] using h

private lemma tendsto_scaledLabels_of_scaledTriple {φ : ℕ → ℕ}
    {T : ∀ k, IncrementTreeWithEdges (φ k)}
    {x : C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)}
    (hx : Tendsto (fun k => (T k).scaledTriple) atTop (𝓝 x)) :
    Tendsto (fun k => (T k).scaledLabels) atTop (𝓝 x.2.1) := by
  have h := ((continuous_fst.comp continuous_snd).tendsto x).comp hx
  simpa [IncrementTreeWithEdges.scaledTriple, Function.comp_def] using h

private lemma tendsto_scaledDist_of_scaledTriple {φ : ℕ → ℕ}
    {T : ∀ k, IncrementTreeWithEdges (φ k)}
    {x : C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)}
    (hx : Tendsto (fun k => (T k).scaledTriple) atTop (𝓝 x)) :
    Tendsto (fun k => (T k).scaledDist) atTop (𝓝 x.2.2) := by
  have h := ((continuous_snd.comp continuous_snd).tendsto x).comp hx
  simpa [IncrementTreeWithEdges.scaledTriple, Function.comp_def] using h

private lemma isDistanceTableLimit_of_scaledTriple {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) {T : ∀ k, IncrementTreeWithEdges (φ k)}
    {x : C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)}
    (hx : Tendsto (fun k => (T k).scaledTriple) atTop (𝓝 x)) :
    IsDistanceTableLimit x.1 x.2.1 x.2.2 := by
  have hcont := tendsto_scaledContour_of_scaledTriple hx
  have hlab := tendsto_scaledLabels_of_scaledTriple hx
  have hdist := tendsto_scaledDist_of_scaledTriple hx
  have he : Tendsto (fun k => (T k).scaledCode) atTop (𝓝 (x.1, x.2.1)) := by
    have h := hcont.prodMk_nhds hlab
    simpa [IncrementTreeWithEdges.scaledCode] using h
  exact IncrementTreeWithEdges.isDistanceTableLimit hφ T he hdist

private lemma isSegmentTime_of_first_hit {V : Type*} {c : ℕ → V} {ℓ : V → ℤ}
    {α β p : ℕ} (hαβ : α ≤ β) (hpα : α ≤ p)
    (hfirst : p ≤ β ∨ ∀ q, β ≤ q → q < p → ℓ (c p) < ℓ (c q)) :
    IsSegmentTime c ℓ α (β - α) p := by
  have hαM : α + (β - α) = β := Nat.add_sub_of_le hαβ
  refine ⟨hpα, ?_⟩
  rw [hαM]
  exact hfirst

private lemma tendsto_scaledContour_of_div {φ : ℕ → ℕ}
    {T : ∀ k, IncrementTreeWithEdges (φ k)} {e : C(I, ℝ)}
    (he : Tendsto (fun k => (T k).scaledContour) atTop (𝓝 e))
    {r : ℕ → ℕ} (hr : ∀ k, r k ≤ 2 * φ k) {s : I}
    (hdiv : Tendsto (fun k => (r k : ℝ) / (2 * φ k : ℕ)) atTop (𝓝 (s : ℝ))) :
    Tendsto (fun k => (√(2 * φ k))⁻¹ *
      (((T k).1.contourHeights 0).getD (r k) 0 : ℝ)) atTop (𝓝 (e s)) := by
  have hgrid : Tendsto (fun k => segGridPoint (2 * φ k) (r k) (hr k)) atTop (𝓝 s) :=
    tendsto_segGridPoint_of_div hdiv
  have h := tendsto_eval_of_tendsto he hgrid
  refine h.congr' (Eventually.of_forall fun k => ?_)
  exact IncrementTreeWithEdges.scaledContour_apply_of_eq (T k) (hr k)
    (mul_segGridPoint _ _ _)

private lemma dist_t_o_le_of_tendsto
    {τ : I} {lam : ℝ} (hlam : 0 < lam)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {T : ∀ k, IncrementTreeWithEdges (φ k)}
    {α β μ : ℕ → ℕ} (hT : ∀ k, (T k).IsLowSegment τ lam (α k) (β k) (μ k))
    {x : C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)}
    (hx : Tendsto (fun k => (T k).scaledTriple) atTop (𝓝 x))
    {R : ℕ → ℝ}
    (hR : Tendsto (fun k => R k * distanceScale (φ k)) atTop (𝓝 1))
    {a b o m : I} (hblock : IsLowBlock τ lam x.1 x.2.1 a b o m)
    {j : ℕ → ℕ}
    (hjprops : ∀ k, β k ≤ j k ∧ j k ≤ 2 * φ k ∧
      ∀ p, ((T k).1.contourLabels 0).getD (j k) 0 ≤ ((T k).1.contourLabels 0).getD p 0)
    (hαlim : Tendsto (fun k => (α k : ℝ) / (2 * φ k : ℕ)) atTop (𝓝 a))
    (hlamlim : Tendsto (fun k => distanceScale (φ k) *
      (((T k).1.contourLabels 0).getD (α k) 0 - μ k : ℝ)) atTop (𝓝 (x.2.1 o)))
    {t : ℕ → ℕ} {t₀ : I}
    (htseg : ∀ k, IsSegmentTime (cornerVertex (T k).1.plane) (T k).1.vertexLabel
      (α k) (β k - α k) (t k))
    (htj : ∀ k, t k ≤ j k)
    (htdiv : Tendsto (fun k => (t k : ℝ) / (2 * φ k : ℕ)) atTop (𝓝 (t₀ : ℝ)))
    {r : ℝ}
    (hLt_le : ∀ k, (((T k).1.contourLabels 0).getD (t k) 0 : ℝ) ≤
      (((T k).1.contourLabels 0).getD (α k) 0 : ℝ) - (μ k : ℝ) + r * R k + 1)
    (hLt_all : ∀ k, ∀ q', α k ≤ q' → q' ≤ t k →
      ((T k).1.contourLabels 0).getD (α k) 0 - (μ k : ℤ) ≤
        ((T k).1.contourLabels 0).getD q' 0) :
    x.2.2 (t₀, o) ≤ r := by
  let N : ℕ → ℕ := fun k => 2 * φ k
  let sc : ℕ → ℝ := fun k => distanceScale (φ k)
  have hn_pos : ∀ k, 0 < φ k := fun k =>
    IncrementTreeWithEdges.IsLowSegment.numNodes_pos hlam (hT k)
  have hsc_pos : ∀ k, 0 < sc k := fun k => distanceScale_pos' (hn_pos k)
  have hN_pos : ∀ k, 0 < N k := fun k => by
    have := hn_pos k
    simp only [N]
    omega
  have hsc_zero : Tendsto sc atTop (𝓝 0) := tendsto_distanceScale_atTop hφ
  have hqz : Tendsto (fun k => (T k).scaledLabels) atTop (𝓝 x.2.1) :=
    tendsto_scaledLabels_of_scaledTriple hx
  have hαN : ∀ k, α k ≤ N k := fun k => by
    have h1 := (hT k).left_le_right
    have h2 := (hT k).right_le
    simp only [N]
    omega
  have htN : ∀ k, t k ≤ N k := fun k => by
    have h1 := htj k
    have h2 := (hjprops k).2.1
    simp only [N] at h2 ⊢
    omega
  have hαgrid : Tendsto (fun k => segGridPoint (N k) (α k) (hαN k)) atTop (𝓝 a) :=
    tendsto_segGridPoint_of_div hαlim
  have htgrid : Tendsto (fun k => segGridPoint (N k) (t k) (htN k)) atTop (𝓝 t₀) :=
    tendsto_segGridPoint_of_div htdiv
  let lam0 : ℕ → ℤ := fun k =>
    ((T k).1.contourLabels 0).getD (α k) 0 - (μ k : ℤ)
  have hlam0_cast : ∀ k, (lam0 k : ℝ) =
      ((T k).1.contourLabels 0).getD (α k) 0 - μ k := by
    intro k
    simp only [lam0]
    push_cast
    ring
  have hlamlim0 : Tendsto (fun k => sc k * (lam0 k : ℝ)) atTop (𝓝 (x.2.1 o)) := by
    refine hlamlim.congr' (Eventually.of_forall fun k => ?_)
    simp only [sc, hlam0_cast k]
  have harc_at : ∀ r₀ ∈ Icc a t₀, x.2.1 o ≤ x.2.1 r₀ := by
    refine interval_lower_bound_tendsto hqz hlamlim0 hαgrid htgrid ?_ ?_
    · intro k
      exact segGridPoint_mono (htseg k).1 (hαN k) (htN k)
    · intro k r₀ hr₀
      have hNposr : (0 : ℝ) < (N k : ℝ) := by exact_mod_cast hN_pos k
      have hs₀ : (α k : ℝ) ≤ (N k : ℝ) * (r₀ : ℝ) := by
        have h' : (segGridPoint (N k) (α k) (hαN k) : ℝ) ≤ (r₀ : ℝ) := hr₀.1
        calc (α k : ℝ) = (N k : ℝ) * (segGridPoint (N k) (α k) (hαN k) : ℝ) :=
              (mul_segGridPoint _ _ _).symm
          _ ≤ (N k : ℝ) * (r₀ : ℝ) := mul_le_mul_of_nonneg_left h' hNposr.le
      have hs₁ : (N k : ℝ) * (r₀ : ℝ) ≤ (t k : ℝ) := by
        have h' : (r₀ : ℝ) ≤ (segGridPoint (N k) (t k) (htN k) : ℝ) := hr₀.2
        calc (N k : ℝ) * (r₀ : ℝ)
            ≤ (N k : ℝ) * (segGridPoint (N k) (t k) (htN k) : ℝ) :=
              mul_le_mul_of_nonneg_left h' hNposr.le
          _ = (t k : ℝ) := mul_segGridPoint _ _ _
      exact scaledLabels_ge_const (T k) (hn_pos k) (m := lam0 k) (hLt_all k) hs₀ hs₁
  have ha_o : a ≤ o := hblock.mem.1
  have ha_le_t0 : a ≤ t₀ := by
    have h': Tendsto (fun k => (α k : ℝ) / (N k : ℝ)) atTop (𝓝 (a : ℝ)) := hαlim
    have h'' : Tendsto (fun k => (t k : ℝ) / (N k : ℝ)) atTop (𝓝 (t₀ : ℝ)) := htdiv
    have hle : a ≤ t₀ := by
      rw [← Subtype.coe_le_coe]
      exact le_of_tendsto_of_tendsto h' h''
        (Eventually.of_forall fun k => by
          exact div_le_div_of_nonneg_right (by exact_mod_cast (htseg k).1) (Nat.cast_nonneg _))
    exact hle
  have hD_arc : ∀ r₀ ∈ Icc (min o t₀) (max o t₀), x.2.1 o ≤ x.2.1 r₀ := by
    intro r₀ hr₀
    rcases le_total o t₀ with hot | hto
    · have hmem : r₀ ∈ Icc a t₀ := by
        refine ⟨?_, ?_⟩
        · rw [min_eq_left hot] at hr₀
          exact le_trans ha_o hr₀.1
        · rw [max_eq_right hot] at hr₀
          exact hr₀.2
      exact harc_at r₀ hmem
    · have hmem : r₀ ∈ Icc a b := by
        refine ⟨?_, ?_⟩
        · rw [min_eq_right hto] at hr₀
          exact le_trans ha_le_t0 hr₀.1
        · rw [max_eq_left hto] at hr₀
          exact le_trans hr₀.2 hblock.mem.2
      exact hblock.label_le r₀ hmem
  have hDT : IsDistanceTableLimit x.1 x.2.1 x.2.2 :=
    isDistanceTableLimit_of_scaledTriple hφ hx
  have hD_to_le : x.2.2 (t₀, o) ≤ x.2.1 t₀ - x.2.1 o := by
    rcases le_total t₀ o with hto | hot
    · have h := hDT.le_add_sub (s := t₀) (t := o) hto
        (Or.inl fun r₀ h1 h2 => hD_arc r₀
          ⟨by rw [min_eq_right hto]; exact h1, by rw [max_eq_left hto]; exact h2⟩)
      linarith
    · have h := hDT.le_add_sub (s := o) (t := t₀) hot
        (Or.inl fun r₀ h1 h2 => hD_arc r₀
          ⟨by rw [min_eq_left hot]; exact h1, by rw [max_eq_right hot]; exact h2⟩)
      rw [hDT.isPseudoDist.symm t₀ o] at *
      linarith
  have hLtlim : Tendsto (fun k => sc k * (((T k).1.contourLabels 0).getD (t k) 0 : ℝ))
      atTop (𝓝 (x.2.1 t₀)) :=
    tendsto_scaledLabels_of_div hqz htN htdiv
  have hRHS_lim : Tendsto (fun k => sc k *
      ((((T k).1.contourLabels 0).getD (α k) 0 : ℝ) - (μ k : ℝ) + r * R k + 1))
      atTop (𝓝 (x.2.1 o + r)) := by
    have h2 : Tendsto (fun k => r * (R k * sc k)) atTop (𝓝 r) := by
      have := hR.const_mul r
      simpa [mul_comm, mul_left_comm, mul_assoc] using this
    have hsum : Tendsto (fun k => sc k *
        ((((T k).1.contourLabels 0).getD (α k) 0 : ℝ) - (μ k : ℝ)) +
        r * (R k * sc k) + sc k) atTop (𝓝 (x.2.1 o + r)) := by
      have := (hlamlim.add h2).add hsc_zero
      simpa [add_assoc] using this
    refine hsum.congr' (Eventually.of_forall fun k => ?_)
    ring
  have hzt_le : x.2.1 t₀ ≤ x.2.1 o + r := by
    refine le_of_tendsto_of_tendsto hLtlim hRHS_lim (Eventually.of_forall fun k => ?_)
    exact mul_le_mul_of_nonneg_left (hLt_le k) (hsc_pos k).le
  linarith

private lemma global_min_vertexLabel {n : ℕ} (T : IncrementTreeWithEdges n) {j : ℕ}
    (hglob : ∀ p, ((T.1.contourLabels 0).getD j 0) ≤ ((T.1.contourLabels 0).getD p 0)) :
    ∀ v, T.1.vertexLabel (cornerVertex T.1.plane j) ≤ T.1.vertexLabel v := by
  intro v
  obtain ⟨p, _, hpv⟩ := (isLabelledContour_cornerVertex_tree T).exists_eq v
  calc T.1.vertexLabel (cornerVertex T.1.plane j)
      = ((T.1.contourLabels 0).getD j 0) := IncrementTree.vertexLabel_cornerVertex _ _
    _ ≤ ((T.1.contourLabels 0).getD p 0) := hglob p
    _ = T.1.vertexLabel (cornerVertex T.1.plane p) :=
        (IncrementTree.vertexLabel_cornerVertex _ _).symm
    _ = T.1.vertexLabel v := by rw [hpv]

private lemma label_contourSegment_zero {V : Type*} {c : ℕ → V} {ℓ : V → ℤ}
    {α M : ℕ} :
    (ℓ ∘ Subtype.val) (contourSegment c α M 0) = ℓ (c α) := by
  simp [contourSegment]

private lemma IsLowSegment.depth_le_vertex {n : ℕ} {T : IncrementTreeWithEdges n}
    {τ : I} {lam : ℝ} {α β μ : ℕ} (hseg : T.IsLowSegment τ lam α β μ)
    (v : {v // ∃ p ≤ β - α, cornerVertex T.1.plane (α + p) = v}) :
    (T.1.contourLabels 0).getD α 0 - (μ : ℤ) ≤ T.1.vertexLabel v := by
  have h0 : T.1.vertexLabel (contourSegment (cornerVertex T.1.plane) α (β - α) 0).1 =
      (T.1.contourLabels 0).getD α 0 := by
    change (T.1.vertexLabel ∘ Subtype.val)
      (contourSegment (cornerVertex T.1.plane) α (β - α) 0) =
      (T.1.contourLabels 0).getD α 0
    rw [label_contourSegment_zero, IncrementTree.vertexLabel_cornerVertex]
  have h := hseg.isDepth.2 ⟨v, rfl⟩
  change T.1.vertexLabel (contourSegment (cornerVertex T.1.plane) α (β - α) 0).1 -
      (μ : ℤ) ≤ T.1.vertexLabel v at h
  rwa [h0] at h

private lemma IsLowSegment.exists_position_of_y {n : ℕ} {T : IncrementTreeWithEdges n}
    {τ : I} {lam : ℝ} {α β μ : ℕ} (hseg : T.IsLowSegment τ lam α β μ)
    {j : ℕ} (hjβ : β ≤ j) (hjN : j ≤ 2 * n)
    (hjglob : ∀ p, ((T.1.contourLabels 0).getD j 0) ≤ ((T.1.contourLabels 0).getD p 0))
    (y : {v : T.1.plane.Vertex // ∃ p ≤ β - α, cornerVertex T.1.plane (α + p) = v} ⊕ ℕ)
    (hy_pos : ∀ r : ℕ, y = Sum.inr r → r + 1 ≤ μ) :
    ∃ t : ℕ, α ≤ t ∧ t ≤ j ∧
      segmentPoint (cornerVertex T.1.plane) T.1.vertexLabel α (β - α) t = y ∧
      IsSegmentTime (cornerVertex T.1.plane) T.1.vertexLabel α (β - α) t ∧
      ((T.1.contourLabels 0).getD t 0 = cutLabel (contourSegment (cornerVertex T.1.plane)
        α (β - α)) (T.1.vertexLabel ∘ Subtype.val) y) ∧
      ((T.1.contourLabels 0).getD α 0 - (μ : ℤ) ≤ (T.1.contourLabels 0).getD t 0) ∧
      (∀ q, α ≤ q → q ≤ t →
        (T.1.contourLabels 0).getD α 0 - (μ : ℤ) ≤ (T.1.contourLabels 0).getD q 0) := by
  have hαβ : α ≤ β := hseg.left_le_right
  have hM : α + (β - α) = β := Nat.add_sub_of_le hαβ
  have hcαβ : cornerVertex T.1.plane α = cornerVertex T.1.plane (α + (β - α)) := by
    rw [hM]
    exact isLowSegment_cornerVertex_eq hseg
  cases y with
  | inl v =>
    obtain ⟨p, hpM, hpv⟩ := v.2
    refine ⟨α + p, Nat.le_add_right α p, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact le_trans (by omega : α + p ≤ β) hjβ
    · have htM : α + p ≤ α + (β - α) := by omega
      simp only [segmentPoint, htM, ↓reduceIte]
      congr 1
      apply Subtype.ext
      rw [← hpv]
      simp only [contourSegment, min_eq_left (by omega : α + p - α ≤ β - α)]
      congr 1
      omega
    · exact isSegmentTime_of_first_hit hαβ (Nat.le_add_right α p) (Or.inl (by omega))
    · change ((T.1.contourLabels 0).getD (α + p) 0) =
        cutLabel (contourSegment (cornerVertex T.1.plane) α (β - α))
          (T.1.vertexLabel ∘ Subtype.val) (Sum.inl v)
      rw [cutLabel_inl]
      change ((T.1.contourLabels 0).getD (α + p) 0) = T.1.vertexLabel v
      rw [← hpv, IncrementTree.vertexLabel_cornerVertex]
    · have hLt_eq : (T.1.contourLabels 0).getD (α + p) 0 = T.1.vertexLabel v := by
        rw [← IncrementTree.vertexLabel_cornerVertex, hpv]
      change ((T.1.contourLabels 0).getD α 0 - (μ : ℤ)) ≤
        ((T.1.contourLabels 0).getD (α + p) 0)
      rw [hLt_eq]
      exact IsLowSegment.depth_le_vertex hseg v
    · intro q hαq hqt
      have hqβ : q ≤ β := by omega
      have hq : q - α ≤ β - α := by omega
      have := hseg.label_min_le hq
      have hqeq : α + (q - α) = q := by omega
      rwa [hqeq] at this
  | inr r =>
    have hrμ : r + 1 ≤ μ := hy_pos r rfl
    let i0 : ℕ := μ - (r + 1)
    have hi0 : i0 ≤ μ := Nat.sub_le _ _
    have hμi0 : μ - i0 = r + 1 := by
      simp only [i0]
      omega
    obtain ⟨t, hβt, htj, hfirst, hLt⟩ :=
      exists_first_hit_right (hseg := hseg) (hjβ := hjβ) (hjN := hjN)
        (hjglob := fun p _ => hjglob p) (hi' := hi0)
    have hμi0z : (μ : ℤ) - (i0 : ℤ) = ((r + 1 : ℕ) : ℤ) := by
      rw [← Nat.cast_sub hi0, hμi0]
    rw [hμi0z] at hLt
    have hLt' : T.1.vertexLabel (cornerVertex T.1.plane t) =
        T.1.vertexLabel (cornerVertex T.1.plane α) - ((r + 1 : ℕ) : ℤ) := by
      simpa [IncrementTree.vertexLabel_cornerVertex] using hLt
    have hltVL : ∀ p, α + (β - α) ≤ p → p < t →
        T.1.vertexLabel (cornerVertex T.1.plane t) <
          T.1.vertexLabel (cornerVertex T.1.plane p) := by
      intro p hp hpt
      rw [IncrementTree.vertexLabel_cornerVertex, IncrementTree.vertexLabel_cornerVertex]
      exact hfirst p (by rwa [hM] at hp) hpt
    have hsp : segmentPoint (cornerVertex T.1.plane) T.1.vertexLabel α (β - α) t = Sum.inr r := by
      have hcr := cutRight_contourSegment_eq_segmentPoint (c := cornerVertex T.1.plane)
        (ℓ := T.1.vertexLabel) (a := α) (M := β - α) (t := t) (r := r + 1)
        hcαβ (by rwa [hM]) hltVL hLt'
      rw [← hcr]
      exact cutRight_add_one (c := contourSegment (cornerVertex T.1.plane) α (β - α))
        (N := β - α) r
    have hLt_ge : (T.1.contourLabels 0).getD α 0 - (μ : ℤ) ≤
        (T.1.contourLabels 0).getD t 0 := by
      rw [hLt]
      have hcast : ((r + 1 : ℕ) : ℤ) ≤ (μ : ℤ) := by exact_mod_cast hrμ
      omega
    refine ⟨t, le_trans hαβ hβt, htj, hsp, ?_, ?_, hLt_ge, ?_⟩
    · refine isSegmentTime_of_first_hit hαβ (le_trans hαβ hβt) ?_
      by_cases htb : t ≤ β
      · exact Or.inl htb
      · refine Or.inr fun q hβq hqt => ?_
        rw [IncrementTree.vertexLabel_cornerVertex, IncrementTree.vertexLabel_cornerVertex]
        exact hfirst q hβq hqt
    · calc (T.1.contourLabels 0).getD t 0
          = (T.1.contourLabels 0).getD α 0 - ((r + 1 : ℕ) : ℤ) := hLt
        _ = cutLabel (contourSegment (cornerVertex T.1.plane) α (β - α))
              (T.1.vertexLabel ∘ Subtype.val) (Sum.inr r) := by
            simp only [cutLabel_inr]
            rw [label_contourSegment_zero, IncrementTree.vertexLabel_cornerVertex]
            push_cast
            ring
    · intro q hαq hqt
      by_cases hqβ : q ≤ β
      · have hq : q - α ≤ β - α := by omega
        have := hseg.label_min_le hq
        have hqeq : α + (q - α) = q := by omega
        rwa [hqeq] at this
      · have hβq : β ≤ q := le_of_not_ge hqβ
        rcases eq_or_lt_of_le hqt with hqt' | hqt'
        · rw [hqt']; exact hLt_ge
        · have hlt := hfirst q hβq hqt'
          omega

private noncomputable def boundaryPoint {V : Type*} (left : Bool) (c : ℕ → V) (N : ℕ)
    (ℓ : V → ℤ) (r : ℕ) : V ⊕ ℕ :=
  if left then cutLeft c N ℓ r else cutRight c N r

private lemma isLabelledContour_segment {n : ℕ} {T : IncrementTreeWithEdges n}
    {τ : I} {lam : ℝ} {α β μ : ℕ} (hseg : T.IsLowSegment τ lam α β μ) :
    IsLabelledContour (contourSegment (cornerVertex T.1.plane) α (β - α)) (β - α)
      (T.1.vertexLabel ∘ Subtype.val) := by
  have hN : α + (β - α) ≤ 2 * n := by
    rw [Nat.add_sub_of_le hseg.left_le_right]
    exact hseg.right_le
  have ha : cornerVertex T.1.plane α =
      cornerVertex T.1.plane (α + (β - α)) := by
    rw [Nat.add_sub_of_le hseg.left_le_right]
    exact isLowSegment_cornerVertex_eq hseg
  exact (isLabelledContour_cornerVertex_tree T).isLabelledContour_contourSegment hN ha

private lemma exists_boundary_positions {n : ℕ} {T : IncrementTreeWithEdges n}
    {τ : I} {lam : ℝ} {α β μ j : ℕ} (hseg : T.IsLowSegment τ lam α β μ)
    (hjβ : β ≤ j) (hjN : j ≤ 2 * n)
    (hjglob : ∀ p, ((T.1.contourLabels 0).getD j 0) ≤ ((T.1.contourLabels 0).getD p 0))
    (i Q : ℕ) (hi : i ≤ μ) (hQ : Q ≤ μ) (hleft : Bool) :
    ∃ pI pQ : ℕ,
      (if hleft then
        (α ≤ pQ ∧ pQ ≤ β ∧ α ≤ pI ∧ pI ≤ β ∧
          (∀ q, α ≤ q → q < pQ →
            (T.1.contourLabels 0).getD pQ 0 < (T.1.contourLabels 0).getD q 0) ∧
          (∀ q, α ≤ q → q < pI →
            (T.1.contourLabels 0).getD pI 0 < (T.1.contourLabels 0).getD q 0))
      else
        (β ≤ pQ ∧ pQ ≤ j ∧ β ≤ pI ∧ pI ≤ j ∧
          (∀ q, β ≤ q → q < pQ →
            (T.1.contourLabels 0).getD pQ 0 < (T.1.contourLabels 0).getD q 0) ∧
          (∀ q, β ≤ q → q < pI →
            (T.1.contourLabels 0).getD pI 0 < (T.1.contourLabels 0).getD q 0))) ∧
      ((T.1.contourLabels 0).getD pQ 0 =
          (T.1.contourLabels 0).getD α 0 - (μ : ℤ) + (Q : ℤ)) ∧
      ((T.1.contourLabels 0).getD pI 0 =
          (T.1.contourLabels 0).getD α 0 - (μ : ℤ) + (i : ℤ)) ∧
      segmentPoint (cornerVertex T.1.plane) T.1.vertexLabel α (β - α) pQ =
        boundaryPoint hleft (contourSegment (cornerVertex T.1.plane) α (β - α)) (β - α)
          (T.1.vertexLabel ∘ Subtype.val) (μ - Q) ∧
      segmentPoint (cornerVertex T.1.plane) T.1.vertexLabel α (β - α) pI =
        boundaryPoint hleft (contourSegment (cornerVertex T.1.plane) α (β - α)) (β - α)
          (T.1.vertexLabel ∘ Subtype.val) (μ - i) := by
  have hαβ : α ≤ β := hseg.left_le_right
  have hM : α + (β - α) = β := Nat.add_sub_of_le hαβ
  have ha : cornerVertex T.1.plane α = cornerVertex T.1.plane (α + (β - α)) := by
    rw [hM]
    exact isLowSegment_cornerVertex_eq hseg
  cases hleft with
  | true =>
    obtain ⟨pQ, hpQ⟩ := exists_first_hit_left (hseg := hseg) (i := Q) hQ
    obtain ⟨pI, hpI⟩ := exists_first_hit_left (hseg := hseg) (i := i) hi
    have hfirstVL_Q : ∀ p, α ≤ p → p < pQ →
        T.1.vertexLabel (cornerVertex T.1.plane pQ) <
          T.1.vertexLabel (cornerVertex T.1.plane p) := by
      intro p hp hpq
      rw [IncrementTree.vertexLabel_cornerVertex, IncrementTree.vertexLabel_cornerVertex]
      exact hpQ.2.2.1 p hp hpq
    have hfirstVL_I : ∀ p, α ≤ p → p < pI →
        T.1.vertexLabel (cornerVertex T.1.plane pI) <
          T.1.vertexLabel (cornerVertex T.1.plane p) := by
      intro p hp hpq
      rw [IncrementTree.vertexLabel_cornerVertex, IncrementTree.vertexLabel_cornerVertex]
      exact hpI.2.2.1 p hp hpq
    refine ⟨pI, pQ, ?_, ?_, ?_, ?_, ?_⟩
    · have hL : α ≤ pQ ∧ pQ ≤ β ∧ α ≤ pI ∧ pI ≤ β ∧
          (∀ q, α ≤ q → q < pQ →
            (T.1.contourLabels 0).getD pQ 0 < (T.1.contourLabels 0).getD q 0) ∧
          (∀ q, α ≤ q → q < pI →
            (T.1.contourLabels 0).getD pI 0 < (T.1.contourLabels 0).getD q 0) :=
        ⟨hpQ.1, hpQ.2.1, hpI.1, hpI.2.1, hpQ.2.2.1, hpI.2.2.1⟩
      simpa using hL
    · have := hpQ.2.2.2
      omega
    · have := hpI.2.2.2
      omega
    · have hsp := cutLeft_contourSegment_eq_segmentPoint (c := cornerVertex T.1.plane)
        (ℓ := T.1.vertexLabel) (a := α) (M := β - α) (t := pQ) (r := μ - Q)
        hpQ.1 (by rw [hM]; exact hpQ.2.1) hfirstVL_Q (by
          rw [show T.1.vertexLabel (cornerVertex T.1.plane pQ) =
              (T.1.contourLabels 0).getD pQ 0 from IncrementTree.vertexLabel_cornerVertex _ _,
            show T.1.vertexLabel (cornerVertex T.1.plane α) =
              (T.1.contourLabels 0).getD α 0 from IncrementTree.vertexLabel_cornerVertex _ _]
          have hcast : ((μ - Q : ℕ) : ℤ) = (μ : ℤ) - (Q : ℤ) := Nat.cast_sub hQ
          rw [hcast]
          have := hpQ.2.2.2
          omega)
      change segmentPoint (cornerVertex T.1.plane) T.1.vertexLabel α (β - α) pQ =
        cutLeft (contourSegment (cornerVertex T.1.plane) α (β - α)) (β - α)
          (T.1.vertexLabel ∘ Subtype.val) (μ - Q)
      exact hsp.symm
    · have hsp := cutLeft_contourSegment_eq_segmentPoint (c := cornerVertex T.1.plane)
        (ℓ := T.1.vertexLabel) (a := α) (M := β - α) (t := pI) (r := μ - i)
        hpI.1 (by rw [hM]; exact hpI.2.1) hfirstVL_I (by
          rw [show T.1.vertexLabel (cornerVertex T.1.plane pI) =
              (T.1.contourLabels 0).getD pI 0 from IncrementTree.vertexLabel_cornerVertex _ _,
            show T.1.vertexLabel (cornerVertex T.1.plane α) =
              (T.1.contourLabels 0).getD α 0 from IncrementTree.vertexLabel_cornerVertex _ _]
          have hcast : ((μ - i : ℕ) : ℤ) = (μ : ℤ) - (i : ℤ) := Nat.cast_sub hi
          rw [hcast]
          have := hpI.2.2.2
          omega)
      change segmentPoint (cornerVertex T.1.plane) T.1.vertexLabel α (β - α) pI =
        cutLeft (contourSegment (cornerVertex T.1.plane) α (β - α)) (β - α)
          (T.1.vertexLabel ∘ Subtype.val) (μ - i)
      exact hsp.symm
  | false =>
    obtain ⟨pQ, hpQ⟩ := exists_first_hit_right (hseg := hseg) (i' := Q) hjβ hjN
      (fun p _ => hjglob p) hQ
    obtain ⟨pI, hpI⟩ := exists_first_hit_right (hseg := hseg) (i' := i) hjβ hjN
      (fun p _ => hjglob p) hi
    have hfirstVL_Q : ∀ p, β ≤ p → p < pQ →
        T.1.vertexLabel (cornerVertex T.1.plane pQ) <
          T.1.vertexLabel (cornerVertex T.1.plane p) := by
      intro p hp hpq
      rw [IncrementTree.vertexLabel_cornerVertex, IncrementTree.vertexLabel_cornerVertex]
      exact hpQ.2.2.1 p hp hpq
    have hfirstVL_I : ∀ p, β ≤ p → p < pI →
        T.1.vertexLabel (cornerVertex T.1.plane pI) <
          T.1.vertexLabel (cornerVertex T.1.plane p) := by
      intro p hp hpq
      rw [IncrementTree.vertexLabel_cornerVertex, IncrementTree.vertexLabel_cornerVertex]
      exact hpI.2.2.1 p hp hpq
    refine ⟨pI, pQ, ?_, ?_, ?_, ?_, ?_⟩
    · have hR : β ≤ pQ ∧ pQ ≤ j ∧ β ≤ pI ∧ pI ≤ j ∧
          (∀ q, β ≤ q → q < pQ →
            (T.1.contourLabels 0).getD pQ 0 < (T.1.contourLabels 0).getD q 0) ∧
          (∀ q, β ≤ q → q < pI →
            (T.1.contourLabels 0).getD pI 0 < (T.1.contourLabels 0).getD q 0) :=
        ⟨hpQ.1, hpQ.2.1, hpI.1, hpI.2.1, hpQ.2.2.1, hpI.2.2.1⟩
      simpa using hR
    · have := hpQ.2.2.2
      omega
    · have := hpI.2.2.2
      omega
    · have hsp := cutRight_contourSegment_eq_segmentPoint (c := cornerVertex T.1.plane)
        (ℓ := T.1.vertexLabel) (a := α) (M := β - α) (t := pQ) (r := μ - Q)
        ha (by rw [hM]; exact hpQ.1) (by intro p hp hpt; exact hfirstVL_Q p (by rwa [hM] at hp) hpt)
        (by
          rw [show T.1.vertexLabel (cornerVertex T.1.plane pQ) =
              (T.1.contourLabels 0).getD pQ 0 from IncrementTree.vertexLabel_cornerVertex _ _,
            show T.1.vertexLabel (cornerVertex T.1.plane α) =
              (T.1.contourLabels 0).getD α 0 from IncrementTree.vertexLabel_cornerVertex _ _]
          have hcast : ((μ - Q : ℕ) : ℤ) = (μ : ℤ) - (Q : ℤ) := Nat.cast_sub hQ
          rw [hcast]
          have := hpQ.2.2.2
          omega)
      change segmentPoint (cornerVertex T.1.plane) T.1.vertexLabel α (β - α) pQ =
        cutRight (contourSegment (cornerVertex T.1.plane) α (β - α)) (β - α) (μ - Q)
      exact hsp.symm
    · have hsp := cutRight_contourSegment_eq_segmentPoint (c := cornerVertex T.1.plane)
        (ℓ := T.1.vertexLabel) (a := α) (M := β - α) (t := pI) (r := μ - i)
        ha (by rw [hM]; exact hpI.1) (by intro p hp hpt; exact hfirstVL_I p (by rwa [hM] at hp) hpt)
        (by
          rw [show T.1.vertexLabel (cornerVertex T.1.plane pI) =
              (T.1.contourLabels 0).getD pI 0 from IncrementTree.vertexLabel_cornerVertex _ _,
            show T.1.vertexLabel (cornerVertex T.1.plane α) =
              (T.1.contourLabels 0).getD α 0 from IncrementTree.vertexLabel_cornerVertex _ _]
          have hcast : ((μ - i : ℕ) : ℤ) = (μ : ℤ) - (i : ℤ) := Nat.cast_sub hi
          rw [hcast]
          have := hpI.2.2.2
          omega)
      change segmentPoint (cornerVertex T.1.plane) T.1.vertexLabel α (β - α) pI =
        cutRight (contourSegment (cornerVertex T.1.plane) α (β - α)) (β - α) (μ - i)
      exact hsp.symm

private lemma dist_inr_boundaryPoint {n : ℕ} {T : IncrementTreeWithEdges n}
    {τ : I} {lam : ℝ} {α β μ : ℕ} (hseg : T.IsLowSegment τ lam α β μ)
    (hleft : Bool) {i r : ℕ} (hi : i ≤ μ) (hμr : μ < r + 1) :
    ((cutGraph (contourSegment (cornerVertex T.1.plane) α (β - α)) (β - α)
        (T.1.vertexLabel ∘ Subtype.val)).dist (Sum.inr r)
        (boundaryPoint hleft (contourSegment (cornerVertex T.1.plane) α (β - α)) (β - α)
          (T.1.vertexLabel ∘ Subtype.val) (μ - i)) : ℤ) =
      (i : ℤ) + ((r + 1 : ℕ) : ℤ) - (μ : ℤ) := by
  have hLC := isLabelledContour_segment hseg
  cases hleft with
  | true =>
    have hcut : cutLeft (contourSegment (cornerVertex T.1.plane) α (β - α)) (β - α)
        (T.1.vertexLabel ∘ Subtype.val) (r + 1) = Sum.inr r := by
      refine (hLC.cutLeft_eq_cutRight (r := r + 1) ?_).trans ?_
      · intro v
        have h0 : (T.1.vertexLabel ∘ Subtype.val)
            (contourSegment (cornerVertex T.1.plane) α (β - α) 0) =
            (T.1.contourLabels 0).getD α 0 := by
          rw [label_contourSegment_zero, IncrementTree.vertexLabel_cornerVertex]
        rw [h0]
        change (T.1.contourLabels 0).getD α 0 - ((r + 1 : ℕ) : ℤ) < T.1.vertexLabel v
        have hv : (T.1.contourLabels 0).getD α 0 - (μ : ℤ) ≤ T.1.vertexLabel v :=
          IsLowSegment.depth_le_vertex hseg v
        have hcast : ((r + 1 : ℕ) : ℤ) > (μ : ℤ) := by exact_mod_cast hμr
        omega
      · exact cutRight_add_one (c := contourSegment (cornerVertex T.1.plane) α (β - α))
          (N := β - α) r
    change ((cutGraph (contourSegment (cornerVertex T.1.plane) α (β - α)) (β - α)
        (T.1.vertexLabel ∘ Subtype.val)).dist (Sum.inr r)
        (cutLeft (contourSegment (cornerVertex T.1.plane) α (β - α)) (β - α)
          (T.1.vertexLabel ∘ Subtype.val) (μ - i)) : ℤ) = _
    rw [hcut.symm, hLC.dist_cutLeft]
    have hle : ((μ - i : ℕ) : ℤ) ≤ ((r + 1 : ℕ) : ℤ) := by
      have : μ - i ≤ r + 1 := by omega
      exact_mod_cast this
    rw [abs_of_nonneg (by linarith)]
    have hcast : ((μ - i : ℕ) : ℤ) = (μ : ℤ) - (i : ℤ) := Nat.cast_sub hi
    linarith
  | false =>
    have hcut : cutRight (contourSegment (cornerVertex T.1.plane) α (β - α)) (β - α)
        (r + 1) = Sum.inr r :=
      cutRight_add_one (c := contourSegment (cornerVertex T.1.plane) α (β - α)) (N := β - α) r
    change ((cutGraph (contourSegment (cornerVertex T.1.plane) α (β - α)) (β - α)
        (T.1.vertexLabel ∘ Subtype.val)).dist (Sum.inr r)
        (cutRight (contourSegment (cornerVertex T.1.plane) α (β - α)) (β - α) (μ - i)) : ℤ) = _
    rw [hcut.symm, hLC.dist_cutRight]
    have hle : ((μ - i : ℕ) : ℤ) ≤ ((r + 1 : ℕ) : ℤ) := by
      have : μ - i ≤ r + 1 := by omega
      exact_mod_cast this
    rw [abs_of_nonneg (by linarith)]
    have hcast : ((μ - i : ℕ) : ℤ) = (μ : ℤ) - (i : ℤ) := Nat.cast_sub hi
    linarith

private lemma not_low_of_hfail {n : ℕ} {T : IncrementTreeWithEdges n}
    {τ : I} {lam : ℝ} {α β μ : ℕ} (hseg : T.IsLowSegment τ lam α β μ)
    (hleft : Bool) {i Q r : ℕ} (hi : i ≤ μ) (hQ : Q ≤ μ) (hμr : μ < r + 1)
    {R δ : ℝ} (hδR : 0 < δ * R)
    (hfail : ((cutGraph (contourSegment (cornerVertex T.1.plane) α (β - α)) (β - α)
        (T.1.vertexLabel ∘ Subtype.val)).dist (Sum.inr r)
        (boundaryPoint hleft (contourSegment (cornerVertex T.1.plane) α (β - α)) (β - α)
          (T.1.vertexLabel ∘ Subtype.val) (μ - i)) : ℝ) + δ * R ≤
      ((cutGraph (contourSegment (cornerVertex T.1.plane) α (β - α)) (β - α)
        (T.1.vertexLabel ∘ Subtype.val)).dist (Sum.inr r)
        (boundaryPoint hleft (contourSegment (cornerVertex T.1.plane) α (β - α)) (β - α)
          (T.1.vertexLabel ∘ Subtype.val) (μ - Q)) : ℝ) + ((i : ℝ) - (Q : ℝ))) :
    False := by
  have hdI := dist_inr_boundaryPoint hseg hleft hi hμr
  have hdQ := dist_inr_boundaryPoint hseg hleft hQ hμr
  have hdIr : ((cutGraph (contourSegment (cornerVertex T.1.plane) α (β - α)) (β - α)
        (T.1.vertexLabel ∘ Subtype.val)).dist (Sum.inr r)
        (boundaryPoint hleft (contourSegment (cornerVertex T.1.plane) α (β - α)) (β - α)
          (T.1.vertexLabel ∘ Subtype.val) (μ - i)) : ℝ) =
      (i : ℝ) + (((r + 1 : ℕ) : ℝ) - (μ : ℝ)) := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hdI
    push_cast at this ⊢
    linarith
  have hdQr : ((cutGraph (contourSegment (cornerVertex T.1.plane) α (β - α)) (β - α)
        (T.1.vertexLabel ∘ Subtype.val)).dist (Sum.inr r)
        (boundaryPoint hleft (contourSegment (cornerVertex T.1.plane) α (β - α)) (β - α)
          (T.1.vertexLabel ∘ Subtype.val) (μ - Q)) : ℝ) =
      (Q : ℝ) + (((r + 1 : ℕ) : ℝ) - (μ : ℝ)) := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hdQ
    push_cast at this ⊢
    linarith
  have h : (i : ℝ) + (((r + 1 : ℕ) : ℝ) - (μ : ℝ)) + δ * R ≤
      (Q : ℝ) + (((r + 1 : ℕ) : ℝ) - (μ : ℝ)) + ((i : ℝ) - (Q : ℝ)) := by
    simpa [hdIr, hdQr] using hfail
  linarith

private lemma exists_t_of_y_sequence {φ : ℕ → ℕ}
    {T : ∀ k, IncrementTreeWithEdges (φ k)} {τ : I} {lam : ℝ} {α β μ : ℕ → ℕ}
    (hT : ∀ k, (T k).IsLowSegment τ lam (α k) (β k) (μ k))
    {j : ℕ → ℕ} (hjprops : ∀ k, β k ≤ j k ∧ j k ≤ 2 * φ k ∧
      ∀ p, ((T k).1.contourLabels 0).getD (j k) 0 ≤ ((T k).1.contourLabels 0).getD p 0)
    (y : ∀ k, {v : (T k).1.plane.Vertex //
      ∃ p ≤ β k - α k, cornerVertex (T k).1.plane (α k + p) = v} ⊕ ℕ)
    (hy_not_low : ∀ k, ∀ r : ℕ, y k = Sum.inr r → r + 1 ≤ μ k) :
    ∃ t : ℕ → ℕ, ∀ k, α k ≤ t k ∧ t k ≤ j k ∧
      segmentPoint (cornerVertex (T k).1.plane) (T k).1.vertexLabel
        (α k) (β k - α k) (t k) = y k ∧
      IsSegmentTime (cornerVertex (T k).1.plane) (T k).1.vertexLabel
        (α k) (β k - α k) (t k) ∧
      ((T k).1.contourLabels 0).getD (t k) 0 =
        cutLabel (contourSegment (cornerVertex (T k).1.plane) (α k) (β k - α k))
          ((T k).1.vertexLabel ∘ Subtype.val) (y k) ∧
      ((T k).1.contourLabels 0).getD (α k) 0 - (μ k : ℤ) ≤
        ((T k).1.contourLabels 0).getD (t k) 0 ∧
      (∀ q, α k ≤ q → q ≤ t k →
        ((T k).1.contourLabels 0).getD (α k) 0 - (μ k : ℤ) ≤
          ((T k).1.contourLabels 0).getD q 0) := by
  have h : ∀ k, ∃ t : ℕ, α k ≤ t ∧ t ≤ j k ∧
      segmentPoint (cornerVertex (T k).1.plane) (T k).1.vertexLabel
        (α k) (β k - α k) t = y k ∧
      IsSegmentTime (cornerVertex (T k).1.plane) (T k).1.vertexLabel
        (α k) (β k - α k) t ∧
      ((T k).1.contourLabels 0).getD t 0 =
        cutLabel (contourSegment (cornerVertex (T k).1.plane) (α k) (β k - α k))
          ((T k).1.vertexLabel ∘ Subtype.val) (y k) ∧
      ((T k).1.contourLabels 0).getD (α k) 0 - (μ k : ℤ) ≤
        ((T k).1.contourLabels 0).getD t 0 ∧
      (∀ q, α k ≤ q → q ≤ t →
        ((T k).1.contourLabels 0).getD (α k) 0 - (μ k : ℤ) ≤
          ((T k).1.contourLabels 0).getD q 0) := by
    intro k
    exact IsLowSegment.exists_position_of_y (hT k) (hjprops k).1 (hjprops k).2.1
      (hjprops k).2.2 (y k) (hy_not_low k)
  choose t ht using h
  exact ⟨t, fun k => ht k⟩

private lemma mem_lowBlockFailures_of_segmentData
    {τ : I} {lam : ℝ} (hlam : 0 < lam)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {T : ∀ k, IncrementTreeWithEdges (φ k)}
    {α β μ : ℕ → ℕ}
    (hT : ∀ k, (T k).IsLowSegment τ lam (α k) (β k) (μ k))
    {x : C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)}
    (hx : Tendsto (fun k => (T k).scaledTriple) atTop (𝓝 x))
    {R : ℕ → ℝ}
    (hR : Tendsto (fun k => R k * distanceScale (φ k)) atTop (𝓝 1))
    (hRpos : ∀ k, 0 < R k)
    {q h r δ : ℝ} (hq : 0 < q) (hh : h < lam) (hδ : 0 < δ)
    {i : ℕ → ℕ} (hqi : ∀ k, ⌈q * R k⌉₊ ≤ i k)
    (hi : ∀ k, (i k : ℝ) ≤ h * R k + 1)
    {a b o m : I} {j : ℕ → ℕ}
    (hblock : IsLowBlock τ lam x.1 x.2.1 a b o m)
    (hjprops : ∀ k, β k ≤ j k ∧ j k ≤ 2 * φ k ∧
      ∀ p, ((T k).1.contourLabels 0).getD (j k) 0 ≤ ((T k).1.contourLabels 0).getD p 0)
    (hαlim : Tendsto (fun k => (α k : ℝ) / (2 * φ k : ℕ)) atTop (𝓝 a))
    (hβlim : Tendsto (fun k => (β k : ℝ) / (2 * φ k : ℕ)) atTop (𝓝 b))
    (hjlim : Tendsto (fun k => (j k : ℝ) / (2 * φ k : ℕ)) atTop (𝓝 m))
    (hlamlim : Tendsto (fun k => distanceScale (φ k) *
      (((T k).1.contourLabels 0).getD (α k) 0 - μ k : ℝ)) atTop (𝓝 (x.2.1 o)))
    {pQ pI t : ℕ → ℕ}
    (htseg : ∀ k, IsSegmentTime (cornerVertex (T k).1.plane) (T k).1.vertexLabel
      (α k) (β k - α k) (t k))
    (htj : ∀ k, t k ≤ j k)
    (hside :
      (∀ k, α k ≤ pQ k ∧ pQ k ≤ β k ∧ α k ≤ pI k ∧ pI k ≤ β k ∧
        (∀ q', α k ≤ q' → q' < pQ k →
          ((T k).1.contourLabels 0).getD (pQ k) 0 <
            ((T k).1.contourLabels 0).getD q' 0) ∧
        (∀ q', α k ≤ q' → q' < pI k →
          ((T k).1.contourLabels 0).getD (pI k) 0 <
            ((T k).1.contourLabels 0).getD q' 0))
      ∨
      (∀ k, β k ≤ pQ k ∧ pQ k ≤ j k ∧ β k ≤ pI k ∧ pI k ≤ j k ∧
        (∀ q', β k ≤ q' → q' < pQ k →
          ((T k).1.contourLabels 0).getD (pQ k) 0 <
            ((T k).1.contourLabels 0).getD q' 0) ∧
        (∀ q', β k ≤ q' → q' < pI k →
          ((T k).1.contourLabels 0).getD (pI k) 0 <
            ((T k).1.contourLabels 0).getD q' 0)))
    (hLQeq : ∀ k, ((T k).1.contourLabels 0).getD (pQ k) 0 =
      ((T k).1.contourLabels 0).getD (α k) 0 - (μ k : ℤ) + (⌈q * R k⌉₊ : ℤ))
    (hLIeq : ∀ k, ((T k).1.contourLabels 0).getD (pI k) 0 =
      ((T k).1.contourLabels 0).getD (α k) 0 - (μ k : ℤ) + (i k : ℤ))
    (hLt_le : ∀ k, (((T k).1.contourLabels 0).getD (t k) 0 : ℝ) ≤
      (((T k).1.contourLabels 0).getD (α k) 0 : ℝ) - (μ k : ℝ) + r * R k + 1)
    (hLt_all : ∀ k, ∀ q', α k ≤ q' → q' ≤ t k →
      ((T k).1.contourLabels 0).getD (α k) 0 - (μ k : ℤ) ≤
        ((T k).1.contourLabels 0).getD q' 0)
    (hfail_s : ∀ k,
      (cutGraph (contourSegment (cornerVertex (T k).1.plane) (α k) (β k - α k))
        (β k - α k) ((T k).1.vertexLabel ∘ Subtype.val)).dist
        (segmentPoint (cornerVertex (T k).1.plane) (T k).1.vertexLabel
          (α k) (β k - α k) (t k))
        (segmentPoint (cornerVertex (T k).1.plane) (T k).1.vertexLabel
          (α k) (β k - α k) (pI k)) +
        δ * R k ≤
      (cutGraph (contourSegment (cornerVertex (T k).1.plane) (α k) (β k - α k))
        (β k - α k) ((T k).1.vertexLabel ∘ Subtype.val)).dist
        (segmentPoint (cornerVertex (T k).1.plane) (T k).1.vertexLabel
          (α k) (β k - α k) (t k))
        (segmentPoint (cornerVertex (T k).1.plane) (T k).1.vertexLabel
          (α k) (β k - α k) (pQ k)) +
        (i k - ⌈q * R k⌉₊)) :
    x ∈ lowBlockConfluenceFailures τ lam q h r ∪ lowBlockLineFailures τ lam q h r := by
  have _ : h < lam := hh
  let N : ℕ → ℕ := fun k => 2 * φ k
  let sc : ℕ → ℝ := fun k => distanceScale (φ k)
  have hn_pos : ∀ k, 0 < φ k := fun k =>
    IncrementTreeWithEdges.IsLowSegment.numNodes_pos hlam (hT k)
  have hsc_pos : ∀ k, 0 < sc k := fun k => distanceScale_pos' (hn_pos k)
  have hN_pos : ∀ k, 0 < N k := fun k => by
    have := hn_pos k
    simp only [N]
    omega
  have hsc_zero : Tendsto sc atTop (𝓝 0) := tendsto_distanceScale_atTop hφ
  have hqz : Tendsto (fun k => (T k).scaledLabels) atTop (𝓝 x.2.1) :=
    tendsto_scaledLabels_of_scaledTriple hx
  have hqD : Tendsto (fun k => (T k).scaledDist) atTop (𝓝 x.2.2) :=
    tendsto_scaledDist_of_scaledTriple hx
  have hqe : Tendsto (fun k => (T k).scaledContour) atTop (𝓝 x.1) :=
    tendsto_scaledContour_of_scaledTriple hx
  have hDT : IsDistanceTableLimit x.1 x.2.1 x.2.2 :=
    isDistanceTableLimit_of_scaledTriple hφ hx
  have hαN : ∀ k, α k ≤ N k := fun k => by
    have h1 := (hT k).left_le_right
    have h2 := (hT k).right_le
    simp only [N]
    omega
  have hLαlim : Tendsto (fun k => sc k * (((T k).1.contourLabels 0).getD (α k) 0 : ℝ))
      atTop (𝓝 (x.2.1 a)) :=
    tendsto_scaledLabels_of_div hqz hαN hαlim
  have hQ_lim : Tendsto (fun k => sc k * (⌈q * R k⌉₊ : ℝ)) atTop (𝓝 q) := by
    have hlow : Tendsto (fun k => q * (R k * sc k)) atTop (𝓝 q) := by
      have := hR.const_mul q
      simpa [mul_comm, mul_left_comm, mul_assoc] using this
    have hhigh : Tendsto (fun k => q * (R k * sc k) + sc k) atTop (𝓝 q) := by
      have := hlow.add hsc_zero
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh
      (Eventually.of_forall fun k => ?_) (Eventually.of_forall fun k => ?_)
    · have hceil : q * R k ≤ (⌈q * R k⌉₊ : ℝ) := Nat.le_ceil _
      calc q * (R k * sc k) = sc k * (q * R k) := by ring
        _ ≤ sc k * (⌈q * R k⌉₊ : ℝ) :=
          mul_le_mul_of_nonneg_left hceil (hsc_pos k).le
    · have hceil : (⌈q * R k⌉₊ : ℝ) ≤ q * R k + 1 := by
        have h := Nat.ceil_lt_add_one (mul_nonneg hq.le (hRpos k).le)
        linarith
      calc sc k * (⌈q * R k⌉₊ : ℝ) ≤ sc k * (q * R k + 1) :=
            mul_le_mul_of_nonneg_left hceil (hsc_pos k).le
        _ = q * (R k * sc k) + sc k := by ring
  let lam0 : ℕ → ℤ := fun k =>
    ((T k).1.contourLabels 0).getD (α k) 0 - (μ k : ℤ)
  have hlam0_cast : ∀ k, (lam0 k : ℝ) =
      ((T k).1.contourLabels 0).getD (α k) 0 - μ k := by
    intro k
    simp only [lam0]
    push_cast
    ring
  have hlamlim0 : Tendsto (fun k => sc k * (lam0 k : ℝ)) atTop (𝓝 (x.2.1 o)) := by
    refine hlamlim.congr' (Eventually.of_forall fun k => ?_)
    simp only [sc, hlam0_cast k]
  have hQseg : ∀ k, IsSegmentTime (cornerVertex (T k).1.plane) (T k).1.vertexLabel
      (α k) (β k - α k) (pQ k) := by
    intro k
    rcases hside with hL | hR
    · exact isSegmentTime_of_first_hit (hT k).left_le_right (hL k).1 (Or.inl (hL k).2.1)
    · have h := hR k
      refine isSegmentTime_of_first_hit (hT k).left_le_right
        (le_trans (hT k).left_le_right h.1) ?_
      by_cases hpβ : pQ k ≤ β k
      · exact Or.inl hpβ
      · refine Or.inr fun q' hq' hq'p => ?_
        rw [IncrementTree.vertexLabel_cornerVertex, IncrementTree.vertexLabel_cornerVertex]
        exact h.2.2.2.2.1 q' hq' hq'p
  have hIseg : ∀ k, IsSegmentTime (cornerVertex (T k).1.plane) (T k).1.vertexLabel
      (α k) (β k - α k) (pI k) := by
    intro k
    rcases hside with hL | hR
    · exact isSegmentTime_of_first_hit (hT k).left_le_right (hL k).2.2.1
        (Or.inl (hL k).2.2.2.1)
    · have h := hR k
      refine isSegmentTime_of_first_hit (hT k).left_le_right
        (le_trans (hT k).left_le_right h.2.2.1) ?_
      by_cases hpβ : pI k ≤ β k
      · exact Or.inl hpβ
      · refine Or.inr fun q' hq' hq'p => ?_
        rw [IncrementTree.vertexLabel_cornerVertex, IncrementTree.vertexLabel_cornerVertex]
        exact h.2.2.2.2.2 q' hq' hq'p
  have hQj : ∀ k, pQ k ≤ j k := by
    intro k
    rcases hside with hL | hR
    · exact le_trans (hL k).2.1 (hjprops k).1
    · exact (hR k).2.1
  have hIj : ∀ k, pI k ≤ j k := by
    intro k
    rcases hside with hL | hR
    · exact le_trans (hL k).2.2.2.1 (hjprops k).1
    · exact (hR k).2.2.2.1
  have hQN : ∀ k, pQ k ≤ N k := fun k => le_trans (hQj k) (hjprops k).2.1
  have hIN : ∀ k, pI k ≤ N k := fun k => le_trans (hIj k) (hjprops k).2.1
  have htN : ∀ k, t k ≤ N k := fun k => le_trans (htj k) (hjprops k).2.1
  have hMk : ∀ k, α k + (β k - α k) ≤ j k := by
    intro k
    rw [Nat.add_sub_of_le (hT k).left_le_right]
    exact (hjprops k).1
  have hak : ∀ k, cornerVertex (T k).1.plane (α k) =
      cornerVertex (T k).1.plane (α k + (β k - α k)) := by
    intro k
    rw [Nat.add_sub_of_le (hT k).left_le_right]
    exact isLowSegment_cornerVertex_eq (hT k)
  -- extract a subsequence where the positions of the three points converge
  let u : ℕ → I × I × I := fun k =>
    (segGridPoint (N k) (pQ k) (hQN k),
      segGridPoint (N k) (pI k) (hIN k),
      segGridPoint (N k) (t k) (htN k))
  obtain ⟨⟨s, s', t₀⟩, χ, hχ_strict, hχ_lim⟩ := CompactSpace.tendsto_subseq u
  have hχ_top : Tendsto χ atTop atTop := hχ_strict.tendsto_atTop
  have hu_Q : Tendsto (fun k => segGridPoint (N (χ k)) (pQ (χ k)) (hQN (χ k)))
      atTop (𝓝 s) := by
    have h := (continuous_fst.tendsto (s, s', t₀)).comp hχ_lim
    simpa [u, Function.comp_def] using h
  have hu_I : Tendsto (fun k => segGridPoint (N (χ k)) (pI (χ k)) (hIN (χ k)))
      atTop (𝓝 s') := by
    have h := ((continuous_fst.comp continuous_snd).tendsto (s, s', t₀)).comp hχ_lim
    simpa [u, Function.comp_def] using h
  have hu_t : Tendsto (fun k => segGridPoint (N (χ k)) (t (χ k)) (htN (χ k)))
      atTop (𝓝 t₀) := by
    have h := (continuous_snd.comp continuous_snd).tendsto (s, s', t₀) |>.comp hχ_lim
    simpa [u, Function.comp_def] using h
  have hQdiv : Tendsto (fun k => (pQ (χ k) : ℝ) / (2 * φ (χ k) : ℕ)) atTop (𝓝 (s : ℝ)) := by
    have h := tendsto_subtype_rng.mp hu_Q
    refine h.congr' (Eventually.of_forall fun k => ?_)
    exact segGridPoint_coe (2 * φ (χ k)) (pQ (χ k)) _
  have hIdiv : Tendsto (fun k => (pI (χ k) : ℝ) / (2 * φ (χ k) : ℕ)) atTop (𝓝 (s' : ℝ)) := by
    have h := tendsto_subtype_rng.mp hu_I
    refine h.congr' (Eventually.of_forall fun k => ?_)
    exact segGridPoint_coe (2 * φ (χ k)) (pI (χ k)) _
  have htdiv : Tendsto (fun k => (t (χ k) : ℝ) / (2 * φ (χ k) : ℕ)) atTop (𝓝 (t₀ : ℝ)) := by
    have h := tendsto_subtype_rng.mp hu_t
    refine h.congr' (Eventually.of_forall fun k => ?_)
    exact segGridPoint_coe (2 * φ (χ k)) (t (χ k)) _
  -- compose the limit facts with χ
  have hαlimχ : Tendsto (fun k => (α (χ k) : ℝ) / (2 * φ (χ k) : ℕ)) atTop (𝓝 (a : ℝ)) :=
    by simpa [N, Function.comp_def] using hαlim.comp hχ_top
  have hβlimχ : Tendsto (fun k => (β (χ k) : ℝ) / (2 * φ (χ k) : ℕ)) atTop (𝓝 (b : ℝ)) :=
    by simpa [N, Function.comp_def] using hβlim.comp hχ_top
  have hjlimχ : Tendsto (fun k => (j (χ k) : ℝ) / (2 * φ (χ k) : ℕ)) atTop (𝓝 (m : ℝ)) :=
    by simpa [N, Function.comp_def] using hjlim.comp hχ_top
  have hxχ : Tendsto (fun k => (T (χ k)).scaledTriple) atTop (𝓝 x) := hx.comp hχ_top
  have hRχ : Tendsto (fun k => R (χ k) * distanceScale (φ (χ k))) atTop (𝓝 1) := by
    have h := hR.comp hχ_top
    simpa [sc, Function.comp_def] using h
  have hsc_zeroχ : Tendsto (fun k => sc (χ k)) atTop (𝓝 0) := hsc_zero.comp hχ_top
  have hlamlimχ : Tendsto (fun k => sc (χ k) * (lam0 (χ k) : ℝ)) atTop (𝓝 (x.2.1 o)) :=
    hlamlim0.comp hχ_top
  have hlamlimχ_raw : Tendsto (fun k => sc (χ k) *
      (((T (χ k)).1.contourLabels 0).getD (α (χ k)) 0 - μ (χ k) : ℝ))
      atTop (𝓝 (x.2.1 o)) := by
    have h := hlamlim.comp hχ_top
    simpa [sc, Function.comp_def] using h
  have hQlimχ : Tendsto (fun k => sc (χ k) * (⌈q * R (χ k)⌉₊ : ℝ)) atTop (𝓝 q) :=
    hQ_lim.comp hχ_top
  have hqzχ : Tendsto (fun k => (T (χ k)).scaledLabels) atTop (𝓝 x.2.1) :=
    hqz.comp hχ_top
  have hqDχ : Tendsto (fun k => (T (χ k)).scaledDist) atTop (𝓝 x.2.2) :=
    hqD.comp hχ_top
  have hqeχ : Tendsto (fun k => (T (χ k)).scaledContour) atTop (𝓝 x.1) :=
    hqe.comp hχ_top
  have hTχ : ∀ k, (T (χ k)).IsLowSegment τ lam (α (χ k)) (β (χ k)) (μ (χ k)) :=
    fun k => hT (χ k)
  have hjpropsχ : ∀ k, β (χ k) ≤ j (χ k) ∧ j (χ k) ≤ N (χ k) ∧
      ∀ p, ((T (χ k)).1.contourLabels 0).getD (j (χ k)) 0 ≤
        ((T (χ k)).1.contourLabels 0).getD p 0 := fun k => hjprops (χ k)
  -- label limits at s and s'
  have hLQlim : Tendsto (fun k => sc (χ k) *
      (((T (χ k)).1.contourLabels 0).getD (pQ (χ k)) 0 : ℝ)) atTop (𝓝 (x.2.1 s)) :=
    tendsto_scaledLabels_of_div hqzχ (fun k => hQN (χ k)) hQdiv
  have hLIlim : Tendsto (fun k => sc (χ k) *
      (((T (χ k)).1.contourLabels 0).getD (pI (χ k)) 0 : ℝ)) atTop (𝓝 (x.2.1 s')) :=
    tendsto_scaledLabels_of_div hqzχ (fun k => hIN (χ k)) hIdiv
  have hzs_eq : x.2.1 s = x.2.1 o + q := by
    have hsum : Tendsto (fun k => sc (χ k) * (lam0 (χ k) : ℝ) +
        sc (χ k) * (⌈q * R (χ k)⌉₊ : ℝ)) atTop (𝓝 (x.2.1 o + q)) :=
      hlamlimχ.add hQlimχ
    have hsum' : Tendsto (fun k => sc (χ k) *
        (((T (χ k)).1.contourLabels 0).getD (pQ (χ k)) 0 : ℝ))
        atTop (𝓝 (x.2.1 o + q)) := by
      refine hsum.congr' (Eventually.of_forall fun k => ?_)
      change sc (χ k) * (lam0 (χ k) : ℝ) + sc (χ k) * (⌈q * R (χ k)⌉₊ : ℝ) =
        sc (χ k) * (((T (χ k)).1.contourLabels 0).getD (pQ (χ k)) 0 : ℝ)
      have hcast : (((T (χ k)).1.contourLabels 0).getD (pQ (χ k)) 0 : ℝ) =
          (lam0 (χ k) : ℝ) + (⌈q * R (χ k)⌉₊ : ℝ) := by
        have h' : ((T (χ k)).1.contourLabels 0).getD (pQ (χ k)) 0 =
            lam0 (χ k) + (⌈q * R (χ k)⌉₊ : ℤ) := by
          simp only [lam0]
          rw [hLQeq (χ k)]
        exact_mod_cast h'
      rw [hcast]
      ring
    exact tendsto_nhds_unique hLQlim hsum'
  have hLI_cast : ∀ k, (((T (χ k)).1.contourLabels 0).getD (pI (χ k)) 0 : ℝ) =
      (lam0 (χ k) : ℝ) + (i (χ k) : ℝ) := by
    intro k
    have h' : ((T (χ k)).1.contourLabels 0).getD (pI (χ k)) 0 =
        lam0 (χ k) + (i (χ k) : ℤ) := by
      simp only [lam0]
      rw [hLIeq (χ k)]
    exact_mod_cast h'
  have hscI_lim : Tendsto (fun k => sc (χ k) * (i (χ k) : ℝ))
      atTop (𝓝 (x.2.1 s' - x.2.1 o)) := by
    have hsub := hLIlim.sub hlamlimχ
    refine hsub.congr' (Eventually.of_forall fun k => ?_)
    change sc (χ k) * (((T (χ k)).1.contourLabels 0).getD (pI (χ k)) 0 : ℝ) -
        sc (χ k) * (lam0 (χ k) : ℝ) = sc (χ k) * (i (χ k) : ℝ)
    rw [hLI_cast k]
    ring
  have hzs_le_s' : x.2.1 o + q ≤ x.2.1 s' := by
    have hle : q ≤ x.2.1 s' - x.2.1 o := by
      refine le_of_tendsto_of_tendsto hQlimχ hscI_lim ?_
      filter_upwards [] with k
      have hQle := hqi (χ k)
      have h := mul_le_mul_of_nonneg_left (by exact_mod_cast hQle : (⌈q * R (χ k)⌉₊ : ℝ) ≤ i (χ k))
        (hsc_pos (χ k)).le
      simpa [mul_comm] using h
    linarith
  have hs'_le : x.2.1 s' ≤ x.2.1 o + h := by
    have hRlim : Tendsto (fun k => h * (R (χ k) * sc (χ k))) atTop (𝓝 h) := by
      have := hRχ.const_mul h
      simpa using this
    have hRHS : Tendsto (fun k => sc (χ k) * (lam0 (χ k) : ℝ) +
        h * (R (χ k) * sc (χ k)) + sc (χ k)) atTop (𝓝 (x.2.1 o + h)) := by
      have := (hlamlimχ.add hRlim).add hsc_zeroχ
      simpa [add_assoc] using this
    refine le_of_tendsto_of_tendsto hLIlim hRHS ?_
    filter_upwards [] with k
    have hmul : sc (χ k) * (i (χ k) : ℝ) ≤ h * (R (χ k) * sc (χ k)) + sc (χ k) := by
      have h1 := mul_le_mul_of_nonneg_left (hi (χ k)) (hsc_pos (χ k)).le
      calc sc (χ k) * (i (χ k) : ℝ) ≤ sc (χ k) * (h * R (χ k) + 1) := h1
        _ = h * (R (χ k) * sc (χ k)) + sc (χ k) := by ring
    calc sc (χ k) * (((T (χ k)).1.contourLabels 0).getD (pI (χ k)) 0 : ℝ)
        = sc (χ k) * ((lam0 (χ k) : ℝ) + (i (χ k) : ℝ)) := by rw [hLI_cast k]
      _ = sc (χ k) * (lam0 (χ k) : ℝ) + sc (χ k) * (i (χ k) : ℝ) := by ring
      _ ≤ sc (χ k) * (lam0 (χ k) : ℝ) + (h * (R (χ k) * sc (χ k)) + sc (χ k)) := by
          linarith
      _ = sc (χ k) * (lam0 (χ k) : ℝ) + h * (R (χ k) * sc (χ k)) + sc (χ k) := by ring
  have hLI_eq_lam0 : ∀ k, ((T (χ k)).1.contourLabels 0).getD (pI (χ k)) 0 =
      lam0 (χ k) + (i (χ k) : ℤ) := by
    intro k
    simp only [lam0]
    rw [hLIeq (χ k)]
  have hLQ_eq_lam0 : ∀ k, ((T (χ k)).1.contourLabels 0).getD (pQ (χ k)) 0 =
      lam0 (χ k) + (⌈q * R (χ k)⌉₊ : ℤ) := by
    intro k
    simp only [lam0]
    rw [hLQeq (χ k)]
  -- side membership
  have hside_mem : (s ∈ Icc a b ∧ s' ∈ Icc a b ∧
        IsFirstHitFrom x.2.1 a s ∧ IsFirstHitFrom x.2.1 a s') ∨
      (s ∈ Icc b m ∧ s' ∈ Icc b m ∧
        IsFirstHitFrom x.2.1 b s ∧ IsFirstHitFrom x.2.1 b s') := by
    rcases hside with hL | hR
    · left
      have hsc_a : Tendsto (fun k => (α (χ k) : ℝ) / (N (χ k) : ℝ))
          atTop (𝓝 (a : ℝ)) := hαlimχ
      have hfirstQ : ∀ k, ∀ q', α (χ k) ≤ q' → q' < pQ (χ k) →
          ((T (χ k)).1.contourLabels 0).getD (pQ (χ k)) 0 <
            ((T (χ k)).1.contourLabels 0).getD q' 0 := fun k => (hL (χ k)).2.2.2.2.1
      have hfirstI : ∀ k, ∀ q', α (χ k) ≤ q' → q' < pI (χ k) →
          ((T (χ k)).1.contourLabels 0).getD (pI (χ k)) 0 <
            ((T (χ k)).1.contourLabels 0).getD q' 0 := fun k => (hL (χ k)).2.2.2.2.2
      have hFHQ : IsFirstHitFrom x.2.1 a s :=
        isFirstHitFrom_of_tendsto (fun k => hn_pos (χ k)) hqzχ
          (fun k => hαN (χ k)) (fun k => hQN (χ k)) (fun k => (hL (χ k)).1) hfirstQ
          hαlimχ hQdiv
      have hFHI : IsFirstHitFrom x.2.1 a s' :=
        isFirstHitFrom_of_tendsto (fun k => hn_pos (χ k)) hqzχ
          (fun k => hαN (χ k)) (fun k => hIN (χ k)) (fun k => (hL (χ k)).2.2.1) hfirstI
          hαlimχ hIdiv
      refine ⟨?_, ?_, hFHQ, hFHI⟩
      · refine ⟨hFHQ.1, ?_⟩
        have hb : a ≤ (b : ℝ) := by
          refine le_of_tendsto_of_tendsto hαlimχ hβlimχ (Eventually.of_forall fun k => ?_)
          exact div_le_div_of_nonneg_right
            (by exact_mod_cast (hT (χ k)).left_le_right) (Nat.cast_nonneg _)
        have hs_le : (s : ℝ) ≤ (b : ℝ) := by
          refine le_of_tendsto_of_tendsto hQdiv hβlimχ (Eventually.of_forall fun k => ?_)
          exact div_le_div_of_nonneg_right
            (by exact_mod_cast (hL (χ k)).2.1) (Nat.cast_nonneg _)
        exact Subtype.coe_le_coe.mp hs_le
      · refine ⟨hFHI.1, ?_⟩
        have hs_le : (s' : ℝ) ≤ (b : ℝ) := by
          refine le_of_tendsto_of_tendsto hIdiv hβlimχ (Eventually.of_forall fun k => ?_)
          exact div_le_div_of_nonneg_right
            (by exact_mod_cast (hL (χ k)).2.2.2.1) (Nat.cast_nonneg _)
        exact Subtype.coe_le_coe.mp hs_le
    · right
      have hfirstQ : ∀ k, ∀ q', β (χ k) ≤ q' → q' < pQ (χ k) →
          ((T (χ k)).1.contourLabels 0).getD (pQ (χ k)) 0 <
            ((T (χ k)).1.contourLabels 0).getD q' 0 := fun k => (hR (χ k)).2.2.2.2.1
      have hfirstI : ∀ k, ∀ q', β (χ k) ≤ q' → q' < pI (χ k) →
          ((T (χ k)).1.contourLabels 0).getD (pI (χ k)) 0 <
            ((T (χ k)).1.contourLabels 0).getD q' 0 := fun k => (hR (χ k)).2.2.2.2.2
      have hβNχ : ∀ k, β (χ k) ≤ N (χ k) := fun k => by
        have := (hT (χ k)).right_le
        simp only [N]
        exact this
      have hFHQ : IsFirstHitFrom x.2.1 b s :=
        isFirstHitFrom_of_tendsto (fun k => hn_pos (χ k)) hqzχ
          hβNχ (fun k => hQN (χ k)) (fun k => (hR (χ k)).1) hfirstQ hβlimχ hQdiv
      have hFHI : IsFirstHitFrom x.2.1 b s' :=
        isFirstHitFrom_of_tendsto (fun k => hn_pos (χ k)) hqzχ
          hβNχ (fun k => hIN (χ k)) (fun k => (hR (χ k)).2.2.1) hfirstI hβlimχ hIdiv
      refine ⟨?_, ?_, hFHQ, hFHI⟩
      · refine ⟨hFHQ.1, ?_⟩
        have hs_le : (s : ℝ) ≤ (m : ℝ) := by
          refine le_of_tendsto_of_tendsto hQdiv hjlimχ (Eventually.of_forall fun k => ?_)
          exact div_le_div_of_nonneg_right
            (by exact_mod_cast (hR (χ k)).2.1) (Nat.cast_nonneg _)
        exact Subtype.coe_le_coe.mp hs_le
      · refine ⟨hFHI.1, ?_⟩
        have hs_le : (s' : ℝ) ≤ (m : ℝ) := by
          refine le_of_tendsto_of_tendsto hIdiv hjlimχ (Eventually.of_forall fun k => ?_)
          exact div_le_div_of_nonneg_right
            (by exact_mod_cast (hR (χ k)).2.2.2.1) (Nat.cast_nonneg _)
        exact Subtype.coe_le_coe.mp hs_le
  -- distance to o is at most r
  have hD_to_le_r : x.2.2 (t₀, o) ≤ r := by
    refine dist_t_o_le_of_tendsto (τ := τ) (lam := lam) (φ := fun k => φ (χ k))
      hlam (hφ.comp hχ_top) (T := fun k => T (χ k))
      (α := fun k => α (χ k)) (β := fun k => β (χ k)) (μ := fun k => μ (χ k))
      (hT := fun k => hT (χ k)) (hx := hxχ) (R := fun k => R (χ k)) (hR := hRχ)
      (a := a) (b := b) (o := o) (m := m) (hblock := hblock)
      (j := fun k => j (χ k)) (hjprops := fun k => hjprops (χ k))
      (hαlim := hαlimχ) (hlamlim := hlamlimχ_raw)
      (t := fun k => t (χ k)) (t₀ := t₀)
      (htseg := fun k => htseg (χ k)) (htj := fun k => htj (χ k)) (htdiv := htdiv)
      (r := r) (hLt_le := fun k => hLt_le (χ k)) (hLt_all := fun k => hLt_all (χ k))
  -- mapDist limits
  have hmapQ_lim : Tendsto (fun k => sc (χ k) *
      ((T (χ k)).1.mapDist (t (χ k)) (pQ (χ k)) : ℝ))
      atTop (𝓝 (x.2.2 (t₀, s))) :=
    tendsto_scaledDist_of_div hqDχ (fun k => htN (χ k)) (fun k => hQN (χ k)) htdiv hQdiv
  have hmapI_lim : Tendsto (fun k => sc (χ k) *
      ((T (χ k)).1.mapDist (t (χ k)) (pI (χ k)) : ℝ))
      atTop (𝓝 (x.2.2 (t₀, s'))) :=
    tendsto_scaledDist_of_div hqDχ (fun k => htN (χ k)) (fun k => hIN (χ k)) htdiv hIdiv

  have hIQ_lim : Tendsto (fun k => sc (χ k) *
      ((i (χ k) - ⌈q * R (χ k)⌉₊ : ℕ) : ℝ)) atTop (𝓝 (x.2.1 s' - x.2.1 s)) := by
    have hsub := hscI_lim.sub hQlimχ
    have hlim : Tendsto (fun k => sc (χ k) *
        ((i (χ k) - ⌈q * R (χ k)⌉₊ : ℕ) : ℝ))
        atTop (𝓝 (x.2.1 s' - x.2.1 o - q)) := by
      refine hsub.congr' (Eventually.of_forall fun k => ?_)
      change sc (χ k) * (i (χ k) : ℝ) - sc (χ k) * (⌈q * R (χ k)⌉₊ : ℝ) =
        sc (χ k) * ((i (χ k) - ⌈q * R (χ k)⌉₊ : ℕ) : ℝ)
      rw [Nat.cast_sub (hqi (χ k))]
      ring
    convert hlim using 2
    rw [hzs_eq]
    ring
  have hRχ_sc : Tendsto (fun k => R (χ k) * sc (χ k)) atTop (𝓝 1) := by
    simpa [sc] using hRχ
  have hδRχ : Tendsto (fun k => δ * (R (χ k) * sc (χ k))) atTop (𝓝 δ) := by
    have := hRχ_sc.const_mul δ
    simpa [mul_comm, mul_left_comm, mul_assoc] using this
  -- the cut graph distance is at most the tree distance for the point of height i
  have hmapI_le_dhat : ∀ k, ((T (χ k)).1.mapDist (t (χ k)) (pI (χ k)) : ℕ) ≤
      (cutGraph (contourSegment (cornerVertex (T (χ k)).1.plane) (α (χ k))
        (β (χ k) - α (χ k))) (β (χ k) - α (χ k))
        ((T (χ k)).1.vertexLabel ∘ Subtype.val)).dist
        (segmentPoint (cornerVertex (T (χ k)).1.plane) (T (χ k)).1.vertexLabel
          (α (χ k)) (β (χ k) - α (χ k)) (t (χ k)))
        (segmentPoint (cornerVertex (T (χ k)).1.plane) (T (χ k)).1.vertexLabel
          (α (χ k)) (β (χ k) - α (χ k)) (pI (χ k))) := by
    intro k
    have h := (isLabelledContour_cornerVertex_tree (T (χ k))).dist_le_dist_segmentPoint
      (hN := hN_pos (χ k))
      (hG := isCyclicCornerGraph_cornerGraph_tree (T (χ k)))
      (hmN := (hjprops (χ k)).2.1)
      (hM := hMk (χ k)) (ha := hak (χ k))
      (ht := htseg (χ k)) (htm := htj (χ k))
      (ht' := hIseg (χ k)) (htm' := hIj (χ k))
    simpa [IncrementTree.mapDist] using h
  -- either the cut graph distance is small, or a geodesic passes through a line point
  have hor : ∀ k,
      (cutGraph (contourSegment (cornerVertex (T (χ k)).1.plane) (α (χ k))
        (β (χ k) - α (χ k))) (β (χ k) - α (χ k))
        ((T (χ k)).1.vertexLabel ∘ Subtype.val)).dist
        (segmentPoint (cornerVertex (T (χ k)).1.plane) (T (χ k)).1.vertexLabel
          (α (χ k)) (β (χ k) - α (χ k)) (t (χ k)))
        (segmentPoint (cornerVertex (T (χ k)).1.plane) (T (χ k)).1.vertexLabel
          (α (χ k)) (β (χ k) - α (χ k)) (pQ (χ k))) ≤
        ((T (χ k)).1.mapDist (t (χ k)) (pQ (χ k)) : ℕ) ∨
      ∃ k', β (χ k) ≤ k' ∧ k' ≤ j (χ k) ∧
        ((∃ p ≤ α (χ k), cornerVertex (T (χ k)).1.plane p =
            cornerVertex (T (χ k)).1.plane k') ∨
          ∃ p, j (χ k) ≤ p ∧ p ≤ 2 * φ (χ k) ∧
            cornerVertex (T (χ k)).1.plane p =
              cornerVertex (T (χ k)).1.plane k') ∧
        ((T (χ k)).1.mapDist (t (χ k)) k' + (T (χ k)).1.mapDist k' (pQ (χ k)) ≤
          (T (χ k)).1.mapDist (t (χ k)) (pQ (χ k)) + 2) := by
    intro k
    have h := (isLabelledContour_cornerVertex_tree (T (χ k))).dist_segmentPoint_le_or
      (hN := hN_pos (χ k))
      (hG := isCyclicCornerGraph_cornerGraph_tree (T (χ k)))
      (hmin := global_min_vertexLabel (T (χ k)) (hjprops (χ k)).2.2)
      (hmN := (hjprops (χ k)).2.1)
      (hM := hMk (χ k)) (ha := hak (χ k))
      (ht := htseg (χ k)) (htm := htj (χ k))
      (ht' := hQseg (χ k)) (htm' := hQj (χ k))
    simpa [IncrementTree.mapDist, Nat.add_sub_of_le (hT (χ k)).left_le_right] using h
  obtain ⟨χ₂, hχ₂_strict, hbranch⟩ := exists_strictMono_forall_or hor
  have hχ₂_top : Tendsto χ₂ atTop atTop := hχ₂_strict.tendsto_atTop
  let χf : ℕ → ℕ := fun k => χ (χ₂ k)
  have hmapQ_lim₂ : Tendsto (fun k => sc (χf k) *
      ((T (χf k)).1.mapDist (t (χf k)) (pQ (χf k)) : ℝ))
      atTop (𝓝 (x.2.2 (t₀, s))) := by
    have h := hmapQ_lim.comp hχ₂_top
    simpa [χf, Function.comp_def] using h
  have hmapI_lim₂ : Tendsto (fun k => sc (χf k) *
      ((T (χf k)).1.mapDist (t (χf k)) (pI (χf k)) : ℝ))
      atTop (𝓝 (x.2.2 (t₀, s'))) := by
    have h := hmapI_lim.comp hχ₂_top
    simpa [χf, Function.comp_def] using h
  have hIQ_lim₂ : Tendsto (fun k => sc (χf k) *
      ((i (χf k) - ⌈q * R (χf k)⌉₊ : ℕ) : ℝ))
      atTop (𝓝 (x.2.1 s' - x.2.1 s)) := by
    have h := hIQ_lim.comp hχ₂_top
    simpa [χf, Function.comp_def] using h
  have hδR_lim₂ : Tendsto (fun k => δ * (R (χf k) * sc (χf k))) atTop (𝓝 δ) := by
    have h := hδRχ.comp hχ₂_top
    simpa [χf, Function.comp_def] using h
  rcases hbranch with hA | hB
  · left
    have hcomb : ∀ k, sc (χf k) *
        ((T (χf k)).1.mapDist (t (χf k)) (pI (χf k)) : ℝ) +
        δ * (R (χf k) * sc (χf k)) ≤
        sc (χf k) * ((T (χf k)).1.mapDist (t (χf k)) (pQ (χf k)) : ℝ) +
        sc (χf k) * ((i (χf k) - ⌈q * R (χf k)⌉₊ : ℕ) : ℝ) := by
      intro k
      have h1 : ((T (χf k)).1.mapDist (t (χf k)) (pI (χf k)) : ℝ) ≤
          ((cutGraph (contourSegment (cornerVertex (T (χf k)).1.plane) (α (χf k))
            (β (χf k) - α (χf k))) (β (χf k) - α (χf k))
            ((T (χf k)).1.vertexLabel ∘ Subtype.val)).dist
            (segmentPoint (cornerVertex (T (χf k)).1.plane) (T (χf k)).1.vertexLabel
              (α (χf k)) (β (χf k) - α (χf k)) (t (χf k)))
            (segmentPoint (cornerVertex (T (χf k)).1.plane) (T (χf k)).1.vertexLabel
              (α (χf k)) (β (χf k) - α (χf k)) (pI (χf k))) : ℝ) := by
        exact_mod_cast hmapI_le_dhat (χ₂ k)
      have h3 : (((cutGraph (contourSegment (cornerVertex (T (χf k)).1.plane) (α (χf k))
            (β (χf k) - α (χf k))) (β (χf k) - α (χf k))
            ((T (χf k)).1.vertexLabel ∘ Subtype.val)).dist
            (segmentPoint (cornerVertex (T (χf k)).1.plane) (T (χf k)).1.vertexLabel
              (α (χf k)) (β (χf k) - α (χf k)) (t (χf k)))
            (segmentPoint (cornerVertex (T (χf k)).1.plane) (T (χf k)).1.vertexLabel
              (α (χf k)) (β (χf k) - α (χf k)) (pQ (χf k)))) : ℝ) ≤
          ((T (χf k)).1.mapDist (t (χf k)) (pQ (χf k)) : ℝ) := by
        exact_mod_cast hA k
      have h2 := hfail_s (χf k)
      have hbase : ((T (χf k)).1.mapDist (t (χf k)) (pI (χf k)) : ℝ) +
          δ * R (χf k) ≤
          ((T (χf k)).1.mapDist (t (χf k)) (pQ (χf k)) : ℝ) +
            ((i (χf k) : ℝ) - (⌈q * R (χf k)⌉₊ : ℝ)) := by
        calc ((T (χf k)).1.mapDist (t (χf k)) (pI (χf k)) : ℝ) + δ * R (χf k)
            ≤ ((cutGraph (contourSegment (cornerVertex (T (χf k)).1.plane)
                (α (χf k)) (β (χf k) - α (χf k))) (β (χf k) - α (χf k))
                ((T (χf k)).1.vertexLabel ∘ Subtype.val)).dist
                (segmentPoint (cornerVertex (T (χf k)).1.plane) (T (χf k)).1.vertexLabel
                  (α (χf k)) (β (χf k) - α (χf k)) (t (χf k)))
                (segmentPoint (cornerVertex (T (χf k)).1.plane) (T (χf k)).1.vertexLabel
                  (α (χf k)) (β (χf k) - α (χf k)) (pI (χf k))) : ℝ) +
                δ * R (χf k) := by linarith
          _ ≤ ((cutGraph (contourSegment (cornerVertex (T (χf k)).1.plane)
                (α (χf k)) (β (χf k) - α (χf k))) (β (χf k) - α (χf k))
                ((T (χf k)).1.vertexLabel ∘ Subtype.val)).dist
                (segmentPoint (cornerVertex (T (χf k)).1.plane) (T (χf k)).1.vertexLabel
                  (α (χf k)) (β (χf k) - α (χf k)) (t (χf k)))
                (segmentPoint (cornerVertex (T (χf k)).1.plane) (T (χf k)).1.vertexLabel
                  (α (χf k)) (β (χf k) - α (χf k)) (pQ (χf k))) : ℝ) +
                ((i (χf k) : ℝ) - (⌈q * R (χf k)⌉₊ : ℝ)) := by linarith
          _ ≤ ((T (χf k)).1.mapDist (t (χf k)) (pQ (χf k)) : ℝ) +
                ((i (χf k) : ℝ) - (⌈q * R (χf k)⌉₊ : ℝ)) := by linarith
      have hcastIQ : ((i (χf k) - ⌈q * R (χf k)⌉₊ : ℕ) : ℝ) =
          (i (χf k) : ℝ) - (⌈q * R (χf k)⌉₊ : ℝ) := Nat.cast_sub (hqi (χf k))
      have hmul := mul_le_mul_of_nonneg_left hbase (hsc_pos (χf k)).le
      calc sc (χf k) * ((T (χf k)).1.mapDist (t (χf k)) (pI (χf k)) : ℝ) +
            δ * (R (χf k) * sc (χf k))
          = sc (χf k) * (((T (χf k)).1.mapDist (t (χf k)) (pI (χf k)) : ℝ) +
              δ * R (χf k)) := by ring
        _ ≤ sc (χf k) * (((T (χf k)).1.mapDist (t (χf k)) (pQ (χf k)) : ℝ) +
              ((i (χf k) : ℝ) - (⌈q * R (χf k)⌉₊ : ℝ))) := hmul
        _ = sc (χf k) * ((T (χf k)).1.mapDist (t (χf k)) (pQ (χf k)) : ℝ) +
              sc (χf k) * ((i (χf k) - ⌈q * R (χf k)⌉₊ : ℕ) : ℝ) := by
            rw [hcastIQ]
            ring
    have hlim : x.2.2 (t₀, s') + δ ≤
        x.2.2 (t₀, s) + (x.2.1 s' - x.2.1 s) :=
      le_of_tendsto_of_tendsto (hmapI_lim₂.add hδR_lim₂)
        (hmapQ_lim₂.add hIQ_lim₂) (Eventually.of_forall hcomb)
    have hneq : x.2.2 (t₀, s') ≠ x.2.2 (t₀, s) + (x.2.1 s' - x.2.1 s) := by
      intro heq
      linarith
    refine ⟨a, b, o, m, hblock, t₀, s, s', hD_to_le_r, hside_mem, ?_, ?_, hs'_le, hneq⟩
    · linarith
    · linarith

  · right
    let k' : ℕ → ℕ := fun k => Classical.choose (hB k)
    have hk' : ∀ k, β (χf k) ≤ k' k ∧ k' k ≤ j (χf k) ∧
        ((∃ p ≤ α (χf k), cornerVertex (T (χf k)).1.plane p =
            cornerVertex (T (χf k)).1.plane (k' k)) ∨
          ∃ p, j (χf k) ≤ p ∧ p ≤ 2 * φ (χf k) ∧
            cornerVertex (T (χf k)).1.plane p =
              cornerVertex (T (χf k)).1.plane (k' k)) ∧
        ((T (χf k)).1.mapDist (t (χf k)) (k' k) +
            (T (χf k)).1.mapDist (k' k) (pQ (χf k)) ≤
          (T (χf k)).1.mapDist (t (χf k)) (pQ (χf k)) + 2) :=
      fun k => Classical.choose_spec (hB k)
    let P : ℕ → Prop := fun k => ∃ p ≤ α (χf k),
      cornerVertex (T (χf k)).1.plane p = cornerVertex (T (χf k)).1.plane (k' k)
    let Q : ℕ → Prop := fun k => ∃ p, j (χf k) ≤ p ∧ p ≤ 2 * φ (χf k) ∧
      cornerVertex (T (χf k)).1.plane p = cornerVertex (T (χf k)).1.plane (k' k)
    have hPQ : ∀ k, P k ∨ Q k := fun k => (hk' k).2.2.1
    obtain ⟨χ₃, hχ₃_strict, hχ₃_branch⟩ := exists_strictMono_forall_or hPQ
    have hχ₃_top : Tendsto χ₃ atTop atTop := hχ₃_strict.tendsto_atTop
    let ψ : ℕ → ℕ := fun k => χf (χ₃ k)
    let k'' : ℕ → ℕ := fun k => k' (χ₃ k)
    have hk'' : ∀ k, β (ψ k) ≤ k'' k ∧ k'' k ≤ j (ψ k) ∧
        ((∃ p ≤ α (ψ k), cornerVertex (T (ψ k)).1.plane p =
            cornerVertex (T (ψ k)).1.plane (k'' k)) ∨
          ∃ p, j (ψ k) ≤ p ∧ p ≤ 2 * φ (ψ k) ∧
            cornerVertex (T (ψ k)).1.plane p =
              cornerVertex (T (ψ k)).1.plane (k'' k)) ∧
        ((T (ψ k)).1.mapDist (t (ψ k)) (k'' k) +
            (T (ψ k)).1.mapDist (k'' k) (pQ (ψ k)) ≤
          (T (ψ k)).1.mapDist (t (ψ k)) (pQ (ψ k)) + 2) :=
      fun k => hk' (χ₃ k)
    have hk''N : ∀ k, k'' k ≤ N (ψ k) := fun k =>
      le_trans (hk'' k).2.1 (hjprops (ψ k)).2.1
    obtain ⟨v, χ₄, hχ₄_strict, hχ₄_lim⟩ :=
      CompactSpace.tendsto_subseq (fun k => segGridPoint (N (ψ k)) (k'' k) (hk''N k))
    have hχ₄_top : Tendsto χ₄ atTop atTop := hχ₄_strict.tendsto_atTop
    let ω : ℕ → ℕ := fun k => ψ (χ₄ k)
    let kfin : ℕ → ℕ := fun k => k'' (χ₄ k)
    have hkinspec : ∀ k, β (ω k) ≤ kfin k ∧ kfin k ≤ j (ω k) ∧
        ((∃ p ≤ α (ω k), cornerVertex (T (ω k)).1.plane p =
            cornerVertex (T (ω k)).1.plane (kfin k)) ∨
          ∃ p, j (ω k) ≤ p ∧ p ≤ 2 * φ (ω k) ∧
            cornerVertex (T (ω k)).1.plane p =
              cornerVertex (T (ω k)).1.plane (kfin k)) ∧
        ((T (ω k)).1.mapDist (t (ω k)) (kfin k) +
            (T (ω k)).1.mapDist (kfin k) (pQ (ω k)) ≤
          (T (ω k)).1.mapDist (t (ω k)) (pQ (ω k)) + 2) :=
      fun k => hk'' (χ₄ k)
    have hkinN : ∀ k, kfin k ≤ N (ω k) := fun k =>
      le_trans (hkinspec k).2.1 (hjprops (ω k)).2.1
    have hkinN' : ∀ k, kfin k ≤ 2 * φ (ω k) := fun k => hkinN k
    have hkingrid : Tendsto (fun k => segGridPoint (N (ω k)) (kfin k) (hkinN k))
        atTop (𝓝 v) := by
      have h := hχ₄_lim
      simpa [ω, kfin, Function.comp_def] using h
    have hkindiv : Tendsto (fun k => (kfin k : ℝ) / (2 * φ (ω k) : ℕ))
        atTop (𝓝 (v : ℝ)) := by
      have h := tendsto_subtype_rng.mp hkingrid
      refine h.congr' (Eventually.of_forall fun k => ?_)
      exact segGridPoint_coe (2 * φ (ω k)) (kfin k) _
    have hχ₂_top : Tendsto χ₂ atTop atTop := hχ₂_strict.tendsto_atTop
    have hχf_top : Tendsto χf atTop atTop := hχ_top.comp hχ₂_top
    have hψ_top : Tendsto ψ atTop atTop := hχf_top.comp hχ₃_top
    have hω_top : Tendsto ω atTop atTop := hψ_top.comp hχ₄_top
    let hrest : ℕ → ℕ := fun k => χ₂ (χ₃ (χ₄ k))
    have hrest_top : Tendsto hrest atTop atTop :=
      hχ₂_top.comp (hχ₃_top.comp hχ₄_top)
    have hβlimω : Tendsto (fun k => (β (ω k) : ℝ) / (2 * φ (ω k) : ℕ))
        atTop (𝓝 (b : ℝ)) := hβlimχ.comp hrest_top
    have hjlimω : Tendsto (fun k => (j (ω k) : ℝ) / (2 * φ (ω k) : ℕ))
        atTop (𝓝 (m : ℝ)) := hjlimχ.comp hrest_top
    have hQdivω : Tendsto (fun k => (pQ (ω k) : ℝ) / (2 * φ (ω k) : ℕ))
        atTop (𝓝 (s : ℝ)) := hQdiv.comp hrest_top
    have htdivω : Tendsto (fun k => (t (ω k) : ℝ) / (2 * φ (ω k) : ℕ))
        atTop (𝓝 (t₀ : ℝ)) := htdiv.comp hrest_top
    have hqDω : Tendsto (fun k => (T (ω k)).scaledDist) atTop (𝓝 x.2.2) :=
      hqDχ.comp hrest_top
    have hqeω : Tendsto (fun k => (T (ω k)).scaledContour) atTop (𝓝 x.1) :=
      hqeχ.comp hrest_top
    have hQNω : ∀ k, pQ (ω k) ≤ 2 * φ (ω k) := fun k => hQN (ω k)
    have htNω : ∀ k, t (ω k) ≤ 2 * φ (ω k) := fun k => htN (ω k)
    have hmapQ_limω : Tendsto (fun k => sc (ω k) *
        ((T (ω k)).1.mapDist (t (ω k)) (pQ (ω k)) : ℝ))
        atTop (𝓝 (x.2.2 (t₀, s))) := by
      have h := hmapQ_lim.comp hrest_top
      simpa [ω, hrest, Function.comp_def] using h
    have hmap_t_k_lim : Tendsto (fun k => sc (ω k) *
        ((T (ω k)).1.mapDist (t (ω k)) (kfin k) : ℝ))
        atTop (𝓝 (x.2.2 (t₀, v))) :=
      tendsto_scaledDist_of_div hqDω htNω hkinN' htdivω hkindiv
    have hmap_k_pQ_lim : Tendsto (fun k => sc (ω k) *
        ((T (ω k)).1.mapDist (kfin k) (pQ (ω k)) : ℝ))
        atTop (𝓝 (x.2.2 (v, s))) :=
      tendsto_scaledDist_of_div hqDω hkinN' hQNω hkindiv hQdivω
    have hv_mem : v ∈ Icc b m := by
      refine ⟨?_, ?_⟩
      · rw [← Subtype.coe_le_coe]
        refine le_of_tendsto_of_tendsto hβlimω hkindiv (Eventually.of_forall fun k => ?_)
        exact div_le_div_of_nonneg_right
          (by exact_mod_cast (hkinspec k).1) (Nat.cast_nonneg _)
      · rw [← Subtype.coe_le_coe]
        refine le_of_tendsto_of_tendsto hkindiv hjlimω (Eventually.of_forall fun k => ?_)
        exact div_le_div_of_nonneg_right
          (by exact_mod_cast (hkinspec k).2.1) (Nat.cast_nonneg _)
    have hβNω : ∀ k, β (ω k) ≤ N (ω k) := fun k => by
      have := (hT (ω k)).right_le
      simpa [N] using this
    have hjNω : ∀ k, j (ω k) ≤ N (ω k) := fun k => (hjprops (ω k)).2.1
    have hline : IsLineTime x.1 b m v := by
      refine ⟨hv_mem, ?_⟩
      rcases hχ₃_branch with hP | hQ
      · left
        have hH : ∀ k, ∀ q, β (ω k) ≤ q → q ≤ kfin k →
            ((T (ω k)).1.contourHeights 0).getD (kfin k) 0 ≤
              ((T (ω k)).1.contourHeights 0).getD q 0 := by
          intro k q hq1 hq2
          obtain ⟨p, hpα, hpc⟩ := hP (χ₄ k)
          have hαβ := (hT (ω k)).left_le_right
          have hpk : p ≤ kfin k := le_trans hpα (le_trans hαβ (hkinspec k).1)
          have hkN : kfin k ≤ 2 * (T (ω k)).1.numNodes := by
            rw [(T (ω k)).2]
            exact hkinN' k
          have hc := (IncrementTree.cornerVertex_eq_iff (T (ω k)).1 hpk hkN).mp hpc
          have hpq : p ≤ q := le_trans hpα (le_trans hαβ hq1)
          have h1 := hc.2 q hpq hq2
          rwa [hc.1] at h1
        have hbgrid : Tendsto (fun k => segGridPoint (N (ω k)) (β (ω k)) (hβNω k))
            atTop (𝓝 b) := tendsto_segGridPoint_of_div hβlimω
        have hkgrid : Tendsto (fun k => segGridPoint (N (ω k)) (kfin k) (hkinN k))
            atTop (𝓝 v) := hkingrid
        have hab : ∀ k, segGridPoint (N (ω k)) (β (ω k)) (hβNω k) ≤
            segGridPoint (N (ω k)) (kfin k) (hkinN k) := fun k =>
          segGridPoint_mono (hkinspec k).1 (hβNω k) (hkinN k)
        have hle : ∀ k, ∀ r ∈ Icc (segGridPoint (N (ω k)) (β (ω k)) (hβNω k))
            (segGridPoint (N (ω k)) (kfin k) (hkinN k)),
            (T (ω k)).scaledContour (segGridPoint (N (ω k)) (kfin k) (hkinN k)) ≤
              (T (ω k)).scaledContour r := by
          intro k r hr
          have hNposr : (0 : ℝ) < (N (ω k) : ℝ) := by exact_mod_cast hN_pos (ω k)
          have hs₀ : (β (ω k) : ℝ) ≤ (N (ω k) : ℝ) * (r : ℝ) := by
            have h' : (segGridPoint (N (ω k)) (β (ω k)) (hβNω k) : ℝ) ≤ (r : ℝ) := hr.1
            calc (β (ω k) : ℝ) =
                  (N (ω k) : ℝ) * (segGridPoint (N (ω k)) (β (ω k)) (hβNω k) : ℝ) :=
                  (mul_segGridPoint _ _ _).symm
              _ ≤ (N (ω k) : ℝ) * (r : ℝ) := mul_le_mul_of_nonneg_left h' hNposr.le
          have hs₁ : (N (ω k) : ℝ) * (r : ℝ) ≤ (kfin k : ℝ) := by
            have h' : (r : ℝ) ≤ (segGridPoint (N (ω k)) (kfin k) (hkinN k) : ℝ) := hr.2
            calc (N (ω k) : ℝ) * (r : ℝ)
                ≤ (N (ω k) : ℝ) *
                    (segGridPoint (N (ω k)) (kfin k) (hkinN k) : ℝ) :=
                  mul_le_mul_of_nonneg_left h' hNposr.le
              _ = (kfin k : ℝ) := mul_segGridPoint _ _ _
          exact scaledContour_ge_grid (T (ω k)) (hn_pos (ω k)) (hkinN k)
            (hH k) hs₀ hs₁
        exact ge_of_tendsto_interval hqeω hbgrid hkgrid hab hle
      · right
        have hH : ∀ k, ∀ q, kfin k ≤ q → q ≤ j (ω k) →
            ((T (ω k)).1.contourHeights 0).getD (kfin k) 0 ≤
              ((T (ω k)).1.contourHeights 0).getD q 0 := by
          intro k q hq1 hq2
          obtain ⟨p, hjp, hpN, hpc⟩ := hQ (χ₄ k)
          have hk'p : kfin k ≤ p := le_trans (hkinspec k).2.1 hjp
          have hpN' : p ≤ 2 * (T (ω k)).1.numNodes := by
            rw [(T (ω k)).2]
            exact hpN
          have hc := (IncrementTree.cornerVertex_eq_iff (T (ω k)).1 hk'p hpN').mp hpc.symm
          exact hc.2 q hq1 (le_trans hq2 hjp)
        have hkgrid : Tendsto (fun k => segGridPoint (N (ω k)) (kfin k) (hkinN k))
            atTop (𝓝 v) := hkingrid
        have hjgrid : Tendsto (fun k => segGridPoint (N (ω k)) (j (ω k)) (hjNω k))
            atTop (𝓝 m) := tendsto_segGridPoint_of_div hjlimω
        have hab : ∀ k, segGridPoint (N (ω k)) (kfin k) (hkinN k) ≤
            segGridPoint (N (ω k)) (j (ω k)) (hjNω k) := fun k =>
          segGridPoint_mono (hkinspec k).2.1 (hkinN k) (hjNω k)
        have hle : ∀ k, ∀ r ∈ Icc (segGridPoint (N (ω k)) (kfin k) (hkinN k))
            (segGridPoint (N (ω k)) (j (ω k)) (hjNω k)),
            (T (ω k)).scaledContour (segGridPoint (N (ω k)) (kfin k) (hkinN k)) ≤
              (T (ω k)).scaledContour r := by
          intro k r hr
          have hNposr : (0 : ℝ) < (N (ω k) : ℝ) := by exact_mod_cast hN_pos (ω k)
          have hs₀ : (kfin k : ℝ) ≤ (N (ω k) : ℝ) * (r : ℝ) := by
            have h' : (segGridPoint (N (ω k)) (kfin k) (hkinN k) : ℝ) ≤ (r : ℝ) := hr.1
            calc (kfin k : ℝ) =
                  (N (ω k) : ℝ) * (segGridPoint (N (ω k)) (kfin k) (hkinN k) : ℝ) :=
                  (mul_segGridPoint _ _ _).symm
              _ ≤ (N (ω k) : ℝ) * (r : ℝ) := mul_le_mul_of_nonneg_left h' hNposr.le
          have hs₁ : (N (ω k) : ℝ) * (r : ℝ) ≤ (j (ω k) : ℝ) := by
            have h' : (r : ℝ) ≤ (segGridPoint (N (ω k)) (j (ω k)) (hjNω k) : ℝ) := hr.2
            calc (N (ω k) : ℝ) * (r : ℝ)
                ≤ (N (ω k) : ℝ) *
                    (segGridPoint (N (ω k)) (j (ω k)) (hjNω k) : ℝ) :=
                  mul_le_mul_of_nonneg_left h' hNposr.le
              _ = (j (ω k) : ℝ) := mul_segGridPoint _ _ _
          exact scaledContour_ge_grid_left (T (ω k)) (hn_pos (ω k)) (hkinN k)
            (hH k) hs₀ hs₁
        exact left_le_of_tendsto_interval hqeω hkgrid hjgrid hab hle
    have hdist : x.2.2 (t₀, v) + x.2.2 (v, s) ≤ x.2.2 (t₀, s) := by
      have hcomb : ∀ k, sc (ω k) *
          ((T (ω k)).1.mapDist (t (ω k)) (kfin k) : ℝ) +
          sc (ω k) * ((T (ω k)).1.mapDist (kfin k) (pQ (ω k)) : ℝ) ≤
          sc (ω k) * ((T (ω k)).1.mapDist (t (ω k)) (pQ (ω k)) : ℝ) +
          2 * sc (ω k) := by
        intro k
        have h := (hkinspec k).2.2.2
        have h' : ((T (ω k)).1.mapDist (t (ω k)) (kfin k) : ℝ) +
            ((T (ω k)).1.mapDist (kfin k) (pQ (ω k)) : ℝ) ≤
            ((T (ω k)).1.mapDist (t (ω k)) (pQ (ω k)) : ℝ) + 2 := by
          exact_mod_cast h
        have hmul := mul_le_mul_of_nonneg_left h' (hsc_pos (ω k)).le
        calc sc (ω k) * ((T (ω k)).1.mapDist (t (ω k)) (kfin k) : ℝ) +
              sc (ω k) * ((T (ω k)).1.mapDist (kfin k) (pQ (ω k)) : ℝ)
            = sc (ω k) * (((T (ω k)).1.mapDist (t (ω k)) (kfin k) : ℝ) +
                ((T (ω k)).1.mapDist (kfin k) (pQ (ω k)) : ℝ)) := by ring
          _ ≤ sc (ω k) * (((T (ω k)).1.mapDist (t (ω k)) (pQ (ω k)) : ℝ) + 2) := hmul
          _ = sc (ω k) * ((T (ω k)).1.mapDist (t (ω k)) (pQ (ω k)) : ℝ) +
              2 * sc (ω k) := by ring
      have hsc_zeroω : Tendsto (fun k => sc (ω k)) atTop (𝓝 0) := hsc_zero.comp hω_top
      have hRHS : Tendsto (fun k => sc (ω k) *
          ((T (ω k)).1.mapDist (t (ω k)) (pQ (ω k)) : ℝ) + 2 * sc (ω k))
          atTop (𝓝 (x.2.2 (t₀, s))) := by
        have h2 : Tendsto (fun k => 2 * sc (ω k)) atTop (𝓝 0) := by
          simpa using hsc_zeroω.const_mul 2
        have := hmapQ_limω.add h2
        simpa using this
      refine le_of_tendsto_of_tendsto (hmap_t_k_lim.add hmap_k_pQ_lim)
        hRHS (Eventually.of_forall hcomb)
    have hside_s : (s ∈ Icc a b ∧ IsFirstHitFrom x.2.1 a s) ∨
        (s ∈ Icc b m ∧ IsFirstHitFrom x.2.1 b s) := by
      rcases hside_mem with ⟨hs1, _, hFH, _⟩ | ⟨hs1, _, hFH, _⟩
      · exact Or.inl ⟨hs1, hFH⟩
      · exact Or.inr ⟨hs1, hFH⟩
    have hzs_le_h : x.2.1 s ≤ x.2.1 o + h := by
      have h1 : x.2.1 o + q ≤ x.2.1 s' := hzs_le_s'
      have h2 : x.2.1 s' ≤ x.2.1 o + h := hs'_le
      have h3 : x.2.1 s = x.2.1 o + q := hzs_eq
      linarith
    refine ⟨a, b, o, m, hblock, t₀, s, v, hD_to_le_r, hside_s, ?_, hzs_le_h, hline, hdist⟩
    · linarith

private theorem mem_lowBlockFailures_of_tendsto_side
    (hleft : Bool) {τ : I} {lam : ℝ} (hlam : 0 < lam)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {T : ∀ k, IncrementTreeWithEdges (φ k)}
    {α β μ : ℕ → ℕ} (hT : ∀ k, (T k).IsLowSegment τ lam (α k) (β k) (μ k))
    {x : C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)}
    (hx : Tendsto (fun k => (T k).scaledTriple) atTop (𝓝 x))
    {R : ℕ → ℝ}
    (hR : Tendsto (fun k => R k * distanceScale (φ k)) atTop (𝓝 1))
    {q h r δ : ℝ} (hq : 0 < q) (hh : h < lam) (hδ : 0 < δ)
    {i : ℕ → ℕ} (hqi : ∀ k, ⌈q * R k⌉₊ ≤ i k)
    (hi : ∀ k, (i k : ℝ) ≤ h * R k + 1)
    (y : ∀ k, {v : (T k).1.plane.Vertex //
      ∃ p ≤ β k - α k, cornerVertex (T k).1.plane (α k + p) = v} ⊕ ℕ)
    (hy : ∀ k, (cutLabel (contourSegment (cornerVertex (T k).1.plane) (α k) (β k - α k))
      ((T k).1.vertexLabel ∘ Subtype.val) (y k) : ℝ) ≤
      (((T k).1.contourLabels 0).getD (α k) 0 : ℝ) - (μ k : ℝ) + r * R k + 1)
    (hfail : ∀ k,
      ((cutGraph (contourSegment (cornerVertex (T k).1.plane) (α k) (β k - α k))
        (β k - α k) ((T k).1.vertexLabel ∘ Subtype.val)).dist (y k)
        (boundaryPoint hleft (contourSegment (cornerVertex (T k).1.plane) (α k) (β k - α k))
          (β k - α k) ((T k).1.vertexLabel ∘ Subtype.val) (μ k - i k)) : ℝ) + δ * R k ≤
      ((cutGraph (contourSegment (cornerVertex (T k).1.plane) (α k) (β k - α k))
        (β k - α k) ((T k).1.vertexLabel ∘ Subtype.val)).dist (y k)
        (boundaryPoint hleft (contourSegment (cornerVertex (T k).1.plane) (α k) (β k - α k))
          (β k - α k) ((T k).1.vertexLabel ∘ Subtype.val) (μ k - ⌈q * R k⌉₊)) : ℝ) +
        (i k - ⌈q * R k⌉₊)) :
    x ∈ lowBlockConfluenceFailures τ lam q h r ∪ lowBlockLineFailures τ lam q h r := by
  obtain ⟨ψ₀, hψ₀, a, b, o, m, j₀, hblock, hjprops₀, hαlim₀, hβlim₀, hjlim₀, hlamlim₀⟩ :=
    exists_isLowBlock_of_tendsto hlam hφ hT hx
  have hψ₀_top : Tendsto ψ₀ atTop atTop := hψ₀.tendsto_atTop
  let n₀ : ℕ → ℕ := fun k => φ (ψ₀ k)
  let sc₀ : ℕ → ℝ := fun k => distanceScale (n₀ k)
  have hn₀_pos : ∀ k, 0 < n₀ k := fun k =>
    IncrementTreeWithEdges.IsLowSegment.numNodes_pos hlam (hT (ψ₀ k))
  have hsc₀_pos : ∀ k, 0 < sc₀ k := fun k => distanceScale_pos' (hn₀_pos k)
  have hsc₀_zero : Tendsto sc₀ atTop (𝓝 0) := tendsto_distanceScale_atTop (hφ.comp hψ₀_top)
  have hx₀ : Tendsto (fun k => (T (ψ₀ k)).scaledTriple) atTop (𝓝 x) := hx.comp hψ₀_top
  have hqz₀ : Tendsto (fun k => (T (ψ₀ k)).scaledLabels) atTop (𝓝 x.2.1) :=
    tendsto_scaledLabels_of_scaledTriple hx₀
  have hR₀ : Tendsto (fun k => R (ψ₀ k) * distanceScale (φ (ψ₀ k))) atTop (𝓝 1) := by
    have h := hR.comp hψ₀_top
    simpa [Function.comp_def] using h
  have hRsc₀ : Tendsto (fun k => R (ψ₀ k) * sc₀ k) atTop (𝓝 1) := by
    simpa [sc₀, n₀] using hR₀
  have hαN₀ : ∀ k, α (ψ₀ k) ≤ 2 * n₀ k := fun k => by
    have h1 := (hT (ψ₀ k)).left_le_right
    have h2 := (hT (ψ₀ k)).right_le
    simp only [n₀]
    omega
  have hLαlim₀ : Tendsto (fun k => sc₀ k *
      (((T (ψ₀ k)).1.contourLabels 0).getD (α (ψ₀ k)) 0 : ℝ))
      atTop (𝓝 (x.2.1 a)) :=
    tendsto_scaledLabels_of_div hqz₀ hαN₀ hαlim₀
  have hμlim₀ : Tendsto (fun k => sc₀ k * (μ (ψ₀ k) : ℝ))
      atTop (𝓝 (x.2.1 a - x.2.1 o)) := by
    have hsub := hLαlim₀.sub hlamlim₀
    refine hsub.congr' (Eventually.of_forall fun k => ?_)
    ring
  have hblock_lam : lam ≤ x.2.1 a - x.2.1 o := by
    have h := hblock.add_le_of_le a le_rfl
    linarith
  have hle_i_μ₀ : ∀ᶠ k in atTop, i (ψ₀ k) ≤ μ (ψ₀ k) := by
    have hupper : Tendsto (fun k => h * (R (ψ₀ k) * sc₀ k) + sc₀ k) atTop (𝓝 h) := by
      have := (hRsc₀.const_mul h).add hsc₀_zero
      simpa using this
    have hlim_lt : ∀ᶠ k in atTop, h * (R (ψ₀ k) * sc₀ k) + sc₀ k <
        sc₀ k * (μ (ψ₀ k) : ℝ) :=
      hupper.eventually_lt hμlim₀ (by linarith)
    filter_upwards [hlim_lt] with k hk
    have hlt : (i (ψ₀ k) : ℝ) < (μ (ψ₀ k) : ℝ) := by
      by_contra hnot
      have hge : (μ (ψ₀ k) : ℝ) ≤ (i (ψ₀ k) : ℝ) := le_of_not_gt hnot
      have hmul := mul_le_mul_of_nonneg_left hge (hsc₀_pos k).le
      have hi_k := mul_le_mul_of_nonneg_left (hi (ψ₀ k)) (hsc₀_pos k).le
      have hring : h * (R (ψ₀ k) * sc₀ k) + sc₀ k = sc₀ k * (h * R (ψ₀ k) + 1) := by ring
      linarith
    exact (Nat.cast_lt (α := ℝ)).mp hlt |>.le
  have hQ_le_μ₀ : ∀ᶠ k in atTop, ⌈q * R (ψ₀ k)⌉₊ ≤ μ (ψ₀ k) := by
    filter_upwards [hle_i_μ₀] with k hk
    exact le_trans (hqi (ψ₀ k)) hk
  have hR₀_pos : ∀ᶠ k in atTop, 0 < R (ψ₀ k) := by
    have hhalf : ∀ᶠ k in atTop, (1 / 2 : ℝ) < R (ψ₀ k) * sc₀ k :=
      hRsc₀.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
    filter_upwards [hhalf] with k hk
    by_contra hnot
    have hle : R (ψ₀ k) ≤ 0 := le_of_not_gt hnot
    have hmul : R (ψ₀ k) * sc₀ k ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle (hsc₀_pos k).le
    linarith
  have h_not_low₀ : ∀ᶠ k in atTop, ∀ r : ℕ, y (ψ₀ k) = Sum.inr r → r + 1 ≤ μ (ψ₀ k) := by
    filter_upwards [hle_i_μ₀, hQ_le_μ₀, hR₀_pos] with k hiμ hQμ hRpos
    intro r hyr
    by_contra hnot
    have hμr : μ (ψ₀ k) < r + 1 := by omega
    have hfail_k := hfail (ψ₀ k)
    rw [hyr] at hfail_k
    exact not_low_of_hfail (hT (ψ₀ k)) hleft hiμ hQμ hμr (mul_pos hδ hRpos) hfail_k
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    (hR₀_pos.and (hle_i_μ₀.and (hQ_le_μ₀.and h_not_low₀)))
  let ψ : ℕ → ℕ := fun k => ψ₀ (k + K)
  have hshift_strict : StrictMono (fun k : ℕ => k + K) := fun i j hij => Nat.add_lt_add_right hij K
  have hshift_top : Tendsto (fun k : ℕ => k + K) atTop atTop := hshift_strict.tendsto_atTop
  have hψ_strict : StrictMono ψ := hψ₀.comp hshift_strict
  have hψ_top : Tendsto ψ atTop atTop := hψ_strict.tendsto_atTop
  let T' : ∀ k, IncrementTreeWithEdges (φ (ψ k)) := fun k => T (ψ k)
  let α' : ℕ → ℕ := fun k => α (ψ k)
  let β' : ℕ → ℕ := fun k => β (ψ k)
  let μ' : ℕ → ℕ := fun k => μ (ψ k)
  let j' : ℕ → ℕ := fun k => j₀ (k + K)
  have hT' : ∀ k, (T' k).IsLowSegment τ lam (α' k) (β' k) (μ' k) := fun k => hT (ψ k)
  have hx' : Tendsto (fun k => (T' k).scaledTriple) atTop (𝓝 x) := hx.comp hψ_top
  have hR' : Tendsto (fun k => R (ψ k) * distanceScale (φ (ψ k))) atTop (𝓝 1) := by
    have h := hR.comp hψ_top
    simpa [Function.comp_def] using h
  have hR'pos : ∀ k, 0 < R (ψ k) := fun k => (hK (k + K) (by omega)).1
  have hαlim' : Tendsto (fun k => (α' k : ℝ) / (2 * φ (ψ k) : ℕ)) atTop (𝓝 (a : ℝ)) := by
    have h := hαlim₀.comp hshift_top
    simpa [α', ψ, Function.comp_def] using h
  have hβlim' : Tendsto (fun k => (β' k : ℝ) / (2 * φ (ψ k) : ℕ)) atTop (𝓝 (b : ℝ)) := by
    have h := hβlim₀.comp hshift_top
    simpa [β', ψ, Function.comp_def] using h
  have hjlim' : Tendsto (fun k => (j' k : ℝ) / (2 * φ (ψ k) : ℕ)) atTop (𝓝 (m : ℝ)) := by
    have h := hjlim₀.comp hshift_top
    simpa [j', ψ, Function.comp_def] using h
  have hlamlim' : Tendsto (fun k => distanceScale (φ (ψ k)) *
      (((T' k).1.contourLabels 0).getD (α' k) 0 - μ' k : ℝ)) atTop (𝓝 (x.2.1 o)) := by
    have h := hlamlim₀.comp hshift_top
    simpa [T', α', μ', ψ, Function.comp_def] using h
  have hjprops' : ∀ k, β' k ≤ j' k ∧ j' k ≤ 2 * φ (ψ k) ∧
      ∀ p, ((T' k).1.contourLabels 0).getD (j' k) 0 ≤
        ((T' k).1.contourLabels 0).getD p 0 := fun k => hjprops₀ (k + K)
  have hiμ' : ∀ k, i (ψ k) ≤ μ' k := fun k => (hK (k + K) (by omega)).2.1
  have hQμ' : ∀ k, ⌈q * R (ψ k)⌉₊ ≤ μ' k := fun k => (hK (k + K) (by omega)).2.2.1
  have hnotlow' : ∀ k, ∀ r : ℕ, y (ψ k) = Sum.inr r → r + 1 ≤ μ' k :=
    fun k => (hK (k + K) (by omega)).2.2.2
  obtain ⟨t, ht⟩ := exists_t_of_y_sequence (T := T') (α := α') (β := β') (μ := μ')
    hT' (j := j') hjprops' (fun k => y (ψ k)) hnotlow'
  have hpos : ∀ k, ∃ pI pQ : ℕ,
      (if hleft then
        (α' k ≤ pQ ∧ pQ ≤ β' k ∧ α' k ≤ pI ∧ pI ≤ β' k ∧
          (∀ q, α' k ≤ q → q < pQ →
            ((T' k).1.contourLabels 0).getD pQ 0 < ((T' k).1.contourLabels 0).getD q 0) ∧
          (∀ q, α' k ≤ q → q < pI →
            ((T' k).1.contourLabels 0).getD pI 0 < ((T' k).1.contourLabels 0).getD q 0))
      else
        (β' k ≤ pQ ∧ pQ ≤ j' k ∧ β' k ≤ pI ∧ pI ≤ j' k ∧
          (∀ q, β' k ≤ q → q < pQ →
            ((T' k).1.contourLabels 0).getD pQ 0 < ((T' k).1.contourLabels 0).getD q 0) ∧
          (∀ q, β' k ≤ q → q < pI →
            ((T' k).1.contourLabels 0).getD pI 0 < ((T' k).1.contourLabels 0).getD q 0))) ∧
      ((T' k).1.contourLabels 0).getD pQ 0 =
          ((T' k).1.contourLabels 0).getD (α' k) 0 - (μ' k : ℤ) + (⌈q * R (ψ k)⌉₊ : ℤ) ∧
      ((T' k).1.contourLabels 0).getD pI 0 =
          ((T' k).1.contourLabels 0).getD (α' k) 0 - (μ' k : ℤ) + (i (ψ k) : ℤ) ∧
      segmentPoint (cornerVertex (T' k).1.plane) (T' k).1.vertexLabel
        (α' k) (β' k - α' k) pQ =
        boundaryPoint hleft (contourSegment (cornerVertex (T' k).1.plane) (α' k) (β' k - α' k))
          (β' k - α' k) ((T' k).1.vertexLabel ∘ Subtype.val) (μ' k - ⌈q * R (ψ k)⌉₊) ∧
      segmentPoint (cornerVertex (T' k).1.plane) (T' k).1.vertexLabel
        (α' k) (β' k - α' k) pI =
        boundaryPoint hleft (contourSegment (cornerVertex (T' k).1.plane) (α' k) (β' k - α' k))
          (β' k - α' k) ((T' k).1.vertexLabel ∘ Subtype.val) (μ' k - i (ψ k)) := by
    intro k
    exact exists_boundary_positions (T := T' k) (hseg := hT' k) (hjβ := (hjprops' k).1)
      (hjN := (hjprops' k).2.1) (hjglob := (hjprops' k).2.2)
      (i (ψ k)) (⌈q * R (ψ k)⌉₊) (hiμ' k) (hQμ' k) hleft
  choose pI pQ hprops using hpos
  have hside' : (∀ k, α' k ≤ pQ k ∧ pQ k ≤ β' k ∧ α' k ≤ pI k ∧ pI k ≤ β' k ∧
        (∀ q, α' k ≤ q → q < pQ k →
          ((T' k).1.contourLabels 0).getD (pQ k) 0 <
            ((T' k).1.contourLabels 0).getD q 0) ∧
        (∀ q, α' k ≤ q → q < pI k →
          ((T' k).1.contourLabels 0).getD (pI k) 0 <
            ((T' k).1.contourLabels 0).getD q 0)) ∨
      (∀ k, β' k ≤ pQ k ∧ pQ k ≤ j' k ∧ β' k ≤ pI k ∧ pI k ≤ j' k ∧
        (∀ q, β' k ≤ q → q < pQ k →
          ((T' k).1.contourLabels 0).getD (pQ k) 0 <
            ((T' k).1.contourLabels 0).getD q 0) ∧
        (∀ q, β' k ≤ q → q < pI k →
          ((T' k).1.contourLabels 0).getD (pI k) 0 <
            ((T' k).1.contourLabels 0).getD q 0)) := by
    cases hleft with
    | true =>
      left
      intro k
      simpa using (hprops k).1
    | false =>
      right
      intro k
      simpa using (hprops k).1
  have hLQeq' : ∀ k, ((T' k).1.contourLabels 0).getD (pQ k) 0 =
      ((T' k).1.contourLabels 0).getD (α' k) 0 - (μ' k : ℤ) + (⌈q * R (ψ k)⌉₊ : ℤ) :=
    fun k => (hprops k).2.1
  have hLIeq' : ∀ k, ((T' k).1.contourLabels 0).getD (pI k) 0 =
      ((T' k).1.contourLabels 0).getD (α' k) 0 - (μ' k : ℤ) + (i (ψ k) : ℤ) :=
    fun k => (hprops k).2.2.1
  have hspQ' : ∀ k, segmentPoint (cornerVertex (T' k).1.plane) (T' k).1.vertexLabel
      (α' k) (β' k - α' k) (pQ k) =
      boundaryPoint hleft (contourSegment (cornerVertex (T' k).1.plane) (α' k) (β' k - α' k))
        (β' k - α' k) ((T' k).1.vertexLabel ∘ Subtype.val) (μ' k - ⌈q * R (ψ k)⌉₊) :=
    fun k => (hprops k).2.2.2.1
  have hspI' : ∀ k, segmentPoint (cornerVertex (T' k).1.plane) (T' k).1.vertexLabel
      (α' k) (β' k - α' k) (pI k) =
      boundaryPoint hleft (contourSegment (cornerVertex (T' k).1.plane) (α' k) (β' k - α' k))
        (β' k - α' k) ((T' k).1.vertexLabel ∘ Subtype.val) (μ' k - i (ψ k)) :=
    fun k => (hprops k).2.2.2.2
  have hLt_le' : ∀ k, (((T' k).1.contourLabels 0).getD (t k) 0 : ℝ) ≤
      (((T' k).1.contourLabels 0).getD (α' k) 0 : ℝ) - (μ' k : ℝ) + r * R (ψ k) + 1 := by
    intro k
    have h1 := hy (ψ k)
    have h2 : (((T' k).1.contourLabels 0).getD (t k) 0 : ℝ) =
        (cutLabel (contourSegment (cornerVertex (T' k).1.plane) (α' k) (β' k - α' k))
          ((T' k).1.vertexLabel ∘ Subtype.val) (y (ψ k)) : ℝ) := by
      rw [(ht k).2.2.2.2.1]
    rw [h2]
    simpa [T', α', μ', β', ψ] using h1
  have hLt_all' : ∀ k, ∀ q', α' k ≤ q' → q' ≤ t k →
      ((T' k).1.contourLabels 0).getD (α' k) 0 - (μ' k : ℤ) ≤
        ((T' k).1.contourLabels 0).getD q' 0 :=
    fun k => (ht k).2.2.2.2.2.2
  have hfail_s' : ∀ k,
      (cutGraph (contourSegment (cornerVertex (T' k).1.plane) (α' k) (β' k - α' k))
        (β' k - α' k) ((T' k).1.vertexLabel ∘ Subtype.val)).dist
        (segmentPoint (cornerVertex (T' k).1.plane) (T' k).1.vertexLabel
          (α' k) (β' k - α' k) (t k))
        (segmentPoint (cornerVertex (T' k).1.plane) (T' k).1.vertexLabel
          (α' k) (β' k - α' k) (pI k)) +
        δ * R (ψ k) ≤
      (cutGraph (contourSegment (cornerVertex (T' k).1.plane) (α' k) (β' k - α' k))
        (β' k - α' k) ((T' k).1.vertexLabel ∘ Subtype.val)).dist
        (segmentPoint (cornerVertex (T' k).1.plane) (T' k).1.vertexLabel
          (α' k) (β' k - α' k) (t k))
        (segmentPoint (cornerVertex (T' k).1.plane) (T' k).1.vertexLabel
          (α' k) (β' k - α' k) (pQ k)) +
        (i (ψ k) - ⌈q * R (ψ k)⌉₊) := by
    intro k
    have h := hfail (ψ k)
    rw [← (ht k).2.2.1] at h
    rw [← hspI' k] at h
    rw [← hspQ' k] at h
    exact h
  exact mem_lowBlockFailures_of_segmentData (τ := τ) (lam := lam) hlam
    (hφ.comp hψ_top) (T := T') (α := α') (β := β') (μ := μ') hT'
    hx' (R := fun k => R (ψ k)) hR' hR'pos hq hh hδ
    (i := fun k => i (ψ k)) (fun k => hqi (ψ k)) (fun k => hi (ψ k))
    (a := a) (b := b) (o := o) (m := m) (j := j') hblock hjprops'
    hαlim' hβlim' hjlim' hlamlim'
    (pQ := pQ) (pI := pI) (t := t)
    (fun k => (ht k).2.2.2.1) (fun k => (ht k).2.1)
    hside' hLQeq' hLIeq' hLt_le' hLt_all' hfail_s'

/-- **Limits of segments without confluence at the left boundary.** If, for vertices `y` of
height at most `r` in the slices of low segments, the distance to the points of the left boundary
does not grow like the height between `q` and `i`, then a low block of the limit fails the
confluence, or the avoidance of the line. -/
theorem mem_lowBlockFailures_of_tendsto_left {τ : I} {lam : ℝ} (hlam : 0 < lam)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {T : ∀ k, IncrementTreeWithEdges (φ k)}
    {α β μ : ℕ → ℕ} (hT : ∀ k, (T k).IsLowSegment τ lam (α k) (β k) (μ k))
    {x : C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)}
    (hx : Tendsto (fun k => (T k).scaledTriple) atTop (𝓝 x))
    {R : ℕ → ℝ} (hR : Tendsto (fun k => R k * distanceScale (φ k)) atTop (𝓝 1))
    {q h r δ : ℝ} (hq : 0 < q) (hh : h < lam) (hδ : 0 < δ) {i : ℕ → ℕ}
    (hqi : ∀ k, ⌈q * R k⌉₊ ≤ i k) (hi : ∀ k, (i k : ℝ) ≤ h * R k + 1)
    (y : ∀ k, {v : (T k).1.plane.Vertex //
      ∃ p ≤ β k - α k, cornerVertex (T k).1.plane (α k + p) = v} ⊕ ℕ)
    (hy : ∀ k, (cutLabel (contourSegment (cornerVertex (T k).1.plane) (α k) (β k - α k))
      ((T k).1.vertexLabel ∘ Subtype.val) (y k) : ℝ) ≤
      ((T k).1.contourLabels 0).getD (α k) 0 - μ k + r * R k + 1)
    (hfail : ∀ k,
      ((cutGraph (contourSegment (cornerVertex (T k).1.plane) (α k) (β k - α k))
        (β k - α k) ((T k).1.vertexLabel ∘ Subtype.val)).dist (y k)
        (cutLeft (contourSegment (cornerVertex (T k).1.plane) (α k) (β k - α k))
          (β k - α k) ((T k).1.vertexLabel ∘ Subtype.val) (μ k - i k)) : ℝ) + δ * R k ≤
      ((cutGraph (contourSegment (cornerVertex (T k).1.plane) (α k) (β k - α k))
        (β k - α k) ((T k).1.vertexLabel ∘ Subtype.val)).dist (y k)
        (cutLeft (contourSegment (cornerVertex (T k).1.plane) (α k) (β k - α k))
          (β k - α k) ((T k).1.vertexLabel ∘ Subtype.val)
            (μ k - ⌈q * R k⌉₊)) : ℝ) + (i k - ⌈q * R k⌉₊)) :
    x ∈ lowBlockConfluenceFailures τ lam q h r ∪ lowBlockLineFailures τ lam q h r := by
  refine mem_lowBlockFailures_of_tendsto_side true (τ := τ) (lam := lam) hlam
    hφ hT hx hR hq hh hδ hqi hi y ?_ ?_
  · exact hy
  · intro k
    simpa [boundaryPoint] using hfail k

/-- **Limits of segments without confluence at the right boundary.** If, for vertices `y` of height
at most `r` in the slices of low segments, the distance to the points of the right boundary does not
grow like the height between `q` and `i`, then a low block of the limit fails the confluence, or
the avoidance of the line. -/
theorem mem_lowBlockFailures_of_tendsto_right {τ : I} {lam : ℝ} (hlam : 0 < lam)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {T : ∀ k, IncrementTreeWithEdges (φ k)}
    {α β μ : ℕ → ℕ} (hT : ∀ k, (T k).IsLowSegment τ lam (α k) (β k) (μ k))
    {x : C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)}
    (hx : Tendsto (fun k => (T k).scaledTriple) atTop (𝓝 x))
    {R : ℕ → ℝ} (hR : Tendsto (fun k => R k * distanceScale (φ k)) atTop (𝓝 1))
    {q h r δ : ℝ} (hq : 0 < q) (hh : h < lam) (hδ : 0 < δ) {i : ℕ → ℕ}
    (hqi : ∀ k, ⌈q * R k⌉₊ ≤ i k) (hi : ∀ k, (i k : ℝ) ≤ h * R k + 1)
    (y : ∀ k, {v : (T k).1.plane.Vertex //
      ∃ p ≤ β k - α k, cornerVertex (T k).1.plane (α k + p) = v} ⊕ ℕ)
    (hy : ∀ k, (cutLabel (contourSegment (cornerVertex (T k).1.plane) (α k) (β k - α k))
      ((T k).1.vertexLabel ∘ Subtype.val) (y k) : ℝ) ≤
      ((T k).1.contourLabels 0).getD (α k) 0 - μ k + r * R k + 1)
    (hfail : ∀ k,
      ((cutGraph (contourSegment (cornerVertex (T k).1.plane) (α k) (β k - α k))
        (β k - α k) ((T k).1.vertexLabel ∘ Subtype.val)).dist (y k)
        (cutRight (contourSegment (cornerVertex (T k).1.plane) (α k) (β k - α k))
          (β k - α k) (μ k - i k)) : ℝ) + δ * R k ≤
      ((cutGraph (contourSegment (cornerVertex (T k).1.plane) (α k) (β k - α k))
        (β k - α k) ((T k).1.vertexLabel ∘ Subtype.val)).dist (y k)
        (cutRight (contourSegment (cornerVertex (T k).1.plane) (α k) (β k - α k))
          (β k - α k) (μ k - ⌈q * R k⌉₊)) : ℝ) + (i k - ⌈q * R k⌉₊)) :
    x ∈ lowBlockConfluenceFailures τ lam q h r ∪ lowBlockLineFailures τ lam q h r := by
  refine mem_lowBlockFailures_of_tendsto_side false (τ := τ) (lam := lam) hlam
    hφ hT hx hR hq hh hδ hqi hi y ?_ ?_
  · exact hy
  · intro k
    simpa [boundaryPoint] using hfail k

end BrownianMap

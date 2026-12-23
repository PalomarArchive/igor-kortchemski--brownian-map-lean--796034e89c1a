/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Quadrangulations.DistanceTable
public import BrownianMap.Identification.TwoMetrics
public import BGW.ContinuumTrees.Coding

/-!
# Uniform limits of distance tables

We pass to the limit in the elementary properties of distance tables: nonnegativity and endpoint
values of the height limit, the pseudodistance axioms, the Lipschitz bound for the labels, the
upper and lower bounds on distances coming from labels and heights, the identification of times
of zero coded distance, and interpolation of distances between two times.
-/

@[expose] public section

open Filter Topology Set BGW.ContinuumTrees.Coding
open scoped unitInterval

namespace BrownianMap.IsDistanceTableLimit

section Helpers

variable {e z : C(I, ℝ)} {D : C(I × I, ℝ)}

/-- The grid point `i / N` of the unit interval, with value `0` when `N = 0`. -/
private noncomputable def gridPoint (N i : ℕ) (h : i ≤ N) : I :=
  ⟨(i : ℝ) / (N : ℝ), by
    constructor
    · positivity
    · rcases eq_or_ne N 0 with hN | hN
      · subst hN
        simp
      · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN))]
        exact_mod_cast h⟩

private lemma coe_gridPoint (N i : ℕ) (h : i ≤ N) :
    (gridPoint N i h : ℝ) = (i : ℝ) / (N : ℝ) := rfl

private lemma mul_coe_gridPoint (N i : ℕ) (h : i ≤ N) :
    (N : ℝ) * (gridPoint N i h : ℝ) = (i : ℝ) := by
  rw [coe_gridPoint]
  rcases eq_or_ne N 0 with hN | hN
  · subst hN
    have hi : i = 0 := Nat.le_zero.mp h
    subst hi
    simp
  · exact mul_div_cancel₀ (i : ℝ) (Nat.cast_ne_zero.mpr hN)

/-- The largest grid point not exceeding `N * s`. -/
private noncomputable def floorCorner (N : ℕ) (s : I) : ℕ :=
  ⌊(N : ℝ) * (s : ℝ)⌋₊

/-- The smallest grid point not less than `N * s`. -/
private noncomputable def ceilCorner (N : ℕ) (s : I) : ℕ :=
  ⌈(N : ℝ) * (s : ℝ)⌉₊

private lemma floorCorner_le (N : ℕ) (s : I) : floorCorner N s ≤ N := by
  have h1 : (floorCorner N s : ℝ) ≤ (N : ℝ) * (s : ℝ) :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) s.property.1)
  have h2 : (N : ℝ) * (s : ℝ) ≤ (N : ℝ) := by
    have hs : (s : ℝ) ≤ 1 := s.property.2
    nlinarith [show (0 : ℝ) ≤ (N : ℝ) from Nat.cast_nonneg N]
  have h3 : (floorCorner N s : ℝ) ≤ (N : ℝ) := h1.trans h2
  exact_mod_cast h3

private lemma ceilCorner_le (N : ℕ) (s : I) : ceilCorner N s ≤ N := by
  unfold ceilCorner
  exact (Nat.ceil_le (a := (N : ℝ) * (s : ℝ)) (n := N)).mpr <| by
    have hs : (s : ℝ) ≤ 1 := s.property.2
    nlinarith [show (0 : ℝ) ≤ (N : ℝ) from Nat.cast_nonneg N]

private lemma floorCorner_approx (N : ℕ) (s : I) :
    |(floorCorner N s : ℝ) - (N : ℝ) * (s : ℝ)| ≤ 1 := by
  have h1 : (floorCorner N s : ℝ) ≤ (N : ℝ) * (s : ℝ) :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) s.property.1)
  have h2 : (N : ℝ) * (s : ℝ) < (floorCorner N s : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [abs_le]
  constructor <;> linarith

private lemma ceilCorner_approx (N : ℕ) (s : I) :
    |(ceilCorner N s : ℝ) - (N : ℝ) * (s : ℝ)| ≤ 1 := by
  have h1 : (N : ℝ) * (s : ℝ) ≤ (ceilCorner N s : ℝ) := Nat.le_ceil _
  have h2 : (ceilCorner N s : ℝ) < (N : ℝ) * (s : ℝ) + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg N) s.property.1)
  rw [abs_le]
  constructor <;> linarith

private lemma tendsto_gridPoint_of_approx {N r : ℕ → ℕ} {s : I}
    (hN : Tendsto N atTop atTop) (hrN : ∀ n, r n ≤ N n)
    (happrox : ∀ n, |(r n : ℝ) - (N n : ℝ) * (s : ℝ)| ≤ 1) :
    Tendsto (fun n => gridPoint (N n) (r n) (hrN n)) atTop (𝓝 s) := by
  rw [tendsto_subtype_rng]
  have hNtop : Tendsto (fun n => (N n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hN
  have hNpos : ∀ᶠ n in atTop, (0 : ℝ) < (N n : ℝ) :=
    hNtop.eventually (eventually_gt_atTop (0 : ℝ))
  have hinv : Tendsto (fun n => ((N n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hNtop
  have hzero : Tendsto (fun n => |(gridPoint (N n) (r n) (hrN n) : ℝ) - (s : ℝ)|)
      atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hinv
    filter_upwards [hNpos] with n hn
    have heq : (gridPoint (N n) (r n) (hrN n) : ℝ) - (s : ℝ) =
        ((r n : ℝ) - (N n : ℝ) * (s : ℝ)) / (N n : ℝ) := by
      rw [coe_gridPoint, div_sub' hn.ne']
    rw [heq, abs_div, abs_of_pos hn]
    simpa [one_div] using div_le_div_of_nonneg_right (happrox n) hn.le
  have hsub : Tendsto (fun n => (gridPoint (N n) (r n) (hrN n) : ℝ) - (s : ℝ))
      atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hzero)
  simpa using hsub.add_const (s : ℝ)

private lemma tendsto_floorCorner {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) (s : I) :
    Tendsto (fun n => gridPoint (N n) (floorCorner (N n) s) (floorCorner_le _ _))
      atTop (𝓝 s) :=
  tendsto_gridPoint_of_approx hN _ fun n => floorCorner_approx (N n) s

private lemma tendsto_ceilCorner {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) (s : I) :
    Tendsto (fun n => gridPoint (N n) (ceilCorner (N n) s) (ceilCorner_le _ _))
      atTop (𝓝 s) :=
  tendsto_gridPoint_of_approx hN _ fun n => ceilCorner_approx (N n) s

private lemma tendsto_height_corner {N : ℕ → ℕ} {H : ℕ → ℕ → ℕ} {a : ℕ → ℝ}
    (he : Tendsto (fun n => a n • interpolate (N n) fun i => (H n i : ℝ)) atTop (𝓝 e))
    {r : ℕ → ℕ} {hrN : ∀ n, r n ≤ N n} {s : I}
    (hx : Tendsto (fun n => gridPoint (N n) (r n) (hrN n)) atTop (𝓝 s)) :
    Tendsto (fun n => a n * (H n (r n) : ℝ)) atTop (𝓝 (e s)) := by
  have heval := he.eval hx
  refine heval.congr' (Eventually.of_forall fun n => ?_)
  rw [ContinuousMap.smul_apply, interpolate_apply_of_eq _ (hrN n) (mul_coe_gridPoint _ _ _)]
  simp [smul_eq_mul]

private lemma tendsto_label_corner {N : ℕ → ℕ} {ℓ : ℕ → ℕ → ℤ} {b : ℕ → ℝ}
    (hz : Tendsto (fun n => b n • interpolate (N n) fun i => (ℓ n i : ℝ)) atTop (𝓝 z))
    {r : ℕ → ℕ} {hrN : ∀ n, r n ≤ N n} {s : I}
    (hx : Tendsto (fun n => gridPoint (N n) (r n) (hrN n)) atTop (𝓝 s)) :
    Tendsto (fun n => b n * (ℓ n (r n) : ℝ)) atTop (𝓝 (z s)) := by
  have heval := hz.eval hx
  refine heval.congr' (Eventually.of_forall fun n => ?_)
  rw [ContinuousMap.smul_apply, interpolate_apply_of_eq _ (hrN n) (mul_coe_gridPoint _ _ _)]
  simp [smul_eq_mul]

private lemma tendsto_dist_corner {N : ℕ → ℕ} {d : ℕ → ℕ → ℕ → ℕ} {b : ℕ → ℝ}
    (hD : Tendsto (fun n => b n • interpolate₂ (N n) fun i j => (d n i j : ℝ)) atTop (𝓝 D))
    {r r' : ℕ → ℕ} {hrN : ∀ n, r n ≤ N n} {hr'N : ∀ n, r' n ≤ N n} {s t : I}
    (hx : Tendsto (fun n => gridPoint (N n) (r n) (hrN n)) atTop (𝓝 s))
    (hy : Tendsto (fun n => gridPoint (N n) (r' n) (hr'N n)) atTop (𝓝 t)) :
    Tendsto (fun n => b n * (d n (r n) (r' n) : ℝ)) atTop (𝓝 (D (s, t))) := by
  have heval := hD.eval (hx.prodMk_nhds hy)
  refine heval.congr' (Eventually.of_forall fun n => ?_)
  rw [ContinuousMap.smul_apply, interpolate₂_apply_of_eq _ (hrN n) (hr'N n)
    (mul_coe_gridPoint _ _ _) (mul_coe_gridPoint _ _ _)]
  simp [smul_eq_mul]

private lemma eventually_height_close {N : ℕ → ℕ} {H : ℕ → ℕ → ℕ} {a : ℕ → ℝ}
    (he : Tendsto (fun n => a n • interpolate (N n) fun i => (H n i : ℝ)) atTop (𝓝 e))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ k (hk : k ≤ N n),
      |a n * (H n k : ℝ) - e (gridPoint (N n) k hk)| < ε := by
  have hu := ContinuousMap.tendsto_iff_tendstoUniformly.mp he
  have hu' := (Metric.tendstoUniformly_iff.mp hu) ε hε
  filter_upwards [hu'] with n hn k hk
  have h := hn (gridPoint (N n) k hk)
  rw [Real.dist_eq] at h
  rw [ContinuousMap.smul_apply, interpolate_apply_of_eq _ hk (mul_coe_gridPoint _ _ _),
    smul_eq_mul] at h
  rwa [abs_sub_comm]

private lemma eventually_label_close {N : ℕ → ℕ} {ℓ : ℕ → ℕ → ℤ} {b : ℕ → ℝ}
    (hz : Tendsto (fun n => b n • interpolate (N n) fun i => (ℓ n i : ℝ)) atTop (𝓝 z))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ k (hk : k ≤ N n),
      |b n * (ℓ n k : ℝ) - z (gridPoint (N n) k hk)| < ε := by
  have hu := ContinuousMap.tendsto_iff_tendstoUniformly.mp hz
  have hu' := (Metric.tendstoUniformly_iff.mp hu) ε hε
  filter_upwards [hu'] with n hn k hk
  have h := hn (gridPoint (N n) k hk)
  rw [Real.dist_eq] at h
  rw [ContinuousMap.smul_apply, interpolate_apply_of_eq _ hk (mul_coe_gridPoint _ _ _),
    smul_eq_mul] at h
  rwa [abs_sub_comm]

private lemma eventually_dist_close {N : ℕ → ℕ} {d : ℕ → ℕ → ℕ → ℕ} {b : ℕ → ℝ}
    (hD : Tendsto (fun n => b n • interpolate₂ (N n) fun i j => (d n i j : ℝ)) atTop (𝓝 D))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ i j (hi : i ≤ N n) (hj : j ≤ N n),
      |b n * (d n i j : ℝ) -
        D (gridPoint (N n) i hi, gridPoint (N n) j hj)| < ε := by
  have hu := ContinuousMap.tendsto_iff_tendstoUniformly.mp hD
  have hu' := (Metric.tendstoUniformly_iff.mp hu) ε hε
  filter_upwards [hu'] with n hn i j hi hj
  have h := hn (gridPoint (N n) i hi, gridPoint (N n) j hj)
  rw [Real.dist_eq] at h
  rw [ContinuousMap.smul_apply, interpolate₂_apply_of_eq _ hi hj
    (mul_coe_gridPoint _ _ _) (mul_coe_gridPoint _ _ _), smul_eq_mul] at h
  rwa [abs_sub_comm]

private lemma coe_le_ceilCorner {N : ℕ} (hN : 0 < N) (s : I) :
    (s : ℝ) ≤ (ceilCorner N s : ℝ) / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have h1 : (N : ℝ) * (s : ℝ) ≤ (ceilCorner N s : ℝ) := Nat.le_ceil _
  rw [le_div_iff₀ hNpos]
  rwa [mul_comm]

private lemma floorCorner_coe_le {N : ℕ} (hN : 0 < N) (s : I) :
    (floorCorner N s : ℝ) / (N : ℝ) ≤ (s : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have h1 : (floorCorner N s : ℝ) ≤ (N : ℝ) * (s : ℝ) :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) s.property.1)
  rw [div_le_iff₀ hNpos]
  linarith

private lemma gridPoint_mono {N : ℕ} {i j : ℕ} (hij : i ≤ j)
    (hi : i ≤ N) (hj : j ≤ N) :
    gridPoint N i hi ≤ gridPoint N j hj := by
  change (i : ℝ) / (N : ℝ) ≤ (j : ℝ) / (N : ℝ)
  exact div_le_div_of_nonneg_right (by exact_mod_cast hij) (Nat.cast_nonneg N)

private lemma eventually_N_pos {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) :
    ∀ᶠ n in atTop, 0 < N n := by
  have hNtop : Tendsto (fun n => (N n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hN
  filter_upwards [hNtop.eventually (eventually_gt_atTop (0 : ℝ))] with n hn
  exact_mod_cast hn

private lemma limit_step_of_dist_le {N : ℕ → ℕ} {ℓ : ℕ → ℕ → ℤ} {d : ℕ → ℕ → ℕ → ℕ}
    {b : ℕ → ℝ} {z : C(I, ℝ)} {D : C(I × I, ℝ)} {m : ℝ} {s t : I}
    (hz : Tendsto (fun n => b n • interpolate (N n) fun i => (ℓ n i : ℝ)) atTop (𝓝 z))
    (hD : Tendsto (fun n => b n • interpolate₂ (N n) fun i j => (d n i j : ℝ)) atTop (𝓝 D))
    (hb0 : Tendsto b atTop (𝓝 0)) {i j : ℕ → ℕ}
    {hiN : ∀ n, i n ≤ N n} {hjN : ∀ n, j n ≤ N n}
    (hgi : Tendsto (fun n => gridPoint (N n) (i n) (hiN n)) atTop (𝓝 s))
    (hgj : Tendsto (fun n => gridPoint (N n) (j n) (hjN n)) atTop (𝓝 t))
    (hineq : ∀ ε > 0, ∀ᶠ n in atTop,
      b n * (d n (i n) (j n) : ℝ) ≤ b n * (ℓ n (i n) : ℝ) + b n * (ℓ n (j n) : ℝ)
        - 2 * (m - ε) + 2 * b n) :
    D (s, t) ≤ z s + z t - 2 * m := by
  have hlim_lhs := tendsto_dist_corner hD hgi hgj
  have h1 := tendsto_label_corner hz hgi
  have h2 := tendsto_label_corner hz hgj
  have h3 : Tendsto (fun n => (2 : ℝ) * b n) atTop (𝓝 0) := by
    simpa using hb0.const_mul (2 : ℝ)
  have hbound : ∀ ε > 0, D (s, t) ≤ z s + z t - 2 * m + 2 * ε := by
    intro ε hε
    have hlim_rhs' : Tendsto (fun n => b n * (ℓ n (i n) : ℝ) + b n * (ℓ n (j n) : ℝ)
        - 2 * (m - ε) + 2 * b n) atTop (𝓝 (z s + z t - 2 * m + 2 * ε)) := by
      have hc : Tendsto (fun _ : ℕ => 2 * (m - ε)) atTop (𝓝 (2 * (m - ε))) :=
        tendsto_const_nhds
      have h := ((h1.add h2).sub hc).add h3
      convert h using 1
      ring_nf
    have hle := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs' (hineq ε hε)
    linarith
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have h := hbound (δ / 2) (by linarith)
  linarith

private lemma tendsto_mul_floor_div {b : ℕ → ℝ} {x : ℝ} (hb0 : Tendsto b atTop (𝓝 0))
    (hbpos : ∀ n, 0 < b n) (hx : 0 ≤ x) :
    Tendsto (fun n => b n * (⌊x / b n⌋₊ : ℝ)) atTop (𝓝 x) := by
  have hbound : ∀ n, |b n * (⌊x / b n⌋₊ : ℝ) - x| ≤ b n := by
    intro n
    have hbn : 0 < b n := hbpos n
    have hxbn : 0 ≤ x / b n := div_nonneg hx hbn.le
    have h1 : (⌊x / b n⌋₊ : ℝ) ≤ x / b n := Nat.floor_le hxbn
    have h2 : x / b n < (⌊x / b n⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have h3 : b n * (⌊x / b n⌋₊ : ℝ) ≤ x := by
      have h := mul_le_mul_of_nonneg_left h1 hbn.le
      rwa [mul_div_cancel₀ x hbn.ne'] at h
    have h4 : x < b n * (⌊x / b n⌋₊ : ℝ) + b n := by
      have h := mul_lt_mul_of_pos_left h2 hbn
      rwa [mul_div_cancel₀ x hbn.ne', mul_add, mul_one] at h
    rw [abs_le]
    constructor <;> linarith
  have hzero : Tendsto (fun n => |b n * (⌊x / b n⌋₊ : ℝ) - x|) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
      (Eventually.of_forall hbound) hb0
  exact tendsto_iff_dist_tendsto_zero.mpr (by simpa [Real.dist_eq] using hzero)

private lemma tendsto_height_corner_comp {N : ℕ → ℕ} {H : ℕ → ℕ → ℕ} {a : ℕ → ℝ}
    {e : C(I, ℝ)} (he : Tendsto (fun n => a n • interpolate (N n) fun i => (H n i : ℝ))
      atTop (𝓝 e))
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {r : ℕ → ℕ} {hrN : ∀ n, r n ≤ N n} {s : I}
    (hx : Tendsto (fun m => gridPoint (N (φ m)) (r (φ m)) (hrN (φ m))) atTop (𝓝 s)) :
    Tendsto (fun m => a (φ m) * (H (φ m) (r (φ m)) : ℝ)) atTop (𝓝 (e s)) := by
  have heφ : Tendsto (fun m => a (φ m) • interpolate (N (φ m))
      fun i => (H (φ m) i : ℝ)) atTop (𝓝 e) := he.comp hφ
  exact tendsto_height_corner (N := fun m => N (φ m)) (H := fun m => H (φ m))
    (a := fun m => a (φ m)) (r := fun m => r (φ m)) (hrN := fun m => hrN (φ m))
    heφ hx

private lemma tendsto_label_corner_comp {N : ℕ → ℕ} {ℓ : ℕ → ℕ → ℤ} {b : ℕ → ℝ}
    {z : C(I, ℝ)} (hz : Tendsto (fun n => b n • interpolate (N n) fun i => (ℓ n i : ℝ))
      atTop (𝓝 z))
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {r : ℕ → ℕ} {hrN : ∀ n, r n ≤ N n} {s : I}
    (hx : Tendsto (fun m => gridPoint (N (φ m)) (r (φ m)) (hrN (φ m))) atTop (𝓝 s)) :
    Tendsto (fun m => b (φ m) * (ℓ (φ m) (r (φ m)) : ℝ)) atTop (𝓝 (z s)) := by
  have hzφ : Tendsto (fun m => b (φ m) • interpolate (N (φ m))
      fun i => (ℓ (φ m) i : ℝ)) atTop (𝓝 z) := hz.comp hφ
  exact tendsto_label_corner (N := fun m => N (φ m)) (ℓ := fun m => ℓ (φ m))
    (b := fun m => b (φ m)) (r := fun m => r (φ m)) (hrN := fun m => hrN (φ m))
    hzφ hx

private lemma tendsto_dist_corner_comp {N : ℕ → ℕ} {d : ℕ → ℕ → ℕ → ℕ} {b : ℕ → ℝ}
    {D : C(I × I, ℝ)}
    (hD : Tendsto (fun n => b n • interpolate₂ (N n) fun i j => (d n i j : ℝ)) atTop (𝓝 D))
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {r r' : ℕ → ℕ}
    {hrN : ∀ n, r n ≤ N n} {hr'N : ∀ n, r' n ≤ N n} {s t : I}
    (hx : Tendsto (fun m => gridPoint (N (φ m)) (r (φ m)) (hrN (φ m))) atTop (𝓝 s))
    (hy : Tendsto (fun m => gridPoint (N (φ m)) (r' (φ m)) (hr'N (φ m))) atTop (𝓝 t)) :
    Tendsto (fun m => b (φ m) * (d (φ m) (r (φ m)) (r' (φ m)) : ℝ)) atTop (𝓝 (D (s, t))) := by
  have hDφ : Tendsto (fun m => b (φ m) • interpolate₂ (N (φ m))
      fun i j => (d (φ m) i j : ℝ)) atTop (𝓝 D) := hD.comp hφ
  exact tendsto_dist_corner (N := fun m => N (φ m)) (d := fun m => d (φ m))
    (b := fun m => b (φ m)) (r := fun m => r (φ m)) (r' := fun m => r' (φ m))
    (hrN := fun m => hrN (φ m)) (hr'N := fun m => hr'N (φ m)) hDφ hx hy

private lemma ceilCorner_mono {N : ℕ} {s t : I} (hst : s ≤ t) :
    ceilCorner N s ≤ ceilCorner N t := by
  unfold ceilCorner
  exact Nat.ceil_mono (mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg N))

private lemma floorCorner_mono {N : ℕ} {s t : I} (hst : s ≤ t) :
    floorCorner N s ≤ floorCorner N t := by
  unfold floorCorner
  exact Nat.floor_mono (mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg N))

private lemma floorCorner_le_ceilCorner {N : ℕ} {s t : I} (hst : s ≤ t) :
    floorCorner N s ≤ ceilCorner N t := by
  have h1 : (floorCorner N s : ℝ) ≤ (N : ℝ) * (s : ℝ) :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) s.property.1)
  have h2 : (N : ℝ) * (s : ℝ) ≤ (N : ℝ) * (t : ℝ) :=
    mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg N)
  have h3 : (N : ℝ) * (t : ℝ) ≤ (ceilCorner N t : ℝ) := Nat.le_ceil _
  exact_mod_cast h1.trans (h2.trans h3)

private lemma exists_min_between (H : ℕ → ℕ) {i p : ℕ} (hip : i ≤ p) :
    ∃ m, i ≤ m ∧ m ≤ p ∧ ∀ k, i ≤ k → k ≤ p → H m ≤ H k := by
  have hne : (Finset.Icc i p).Nonempty := Finset.nonempty_Icc.mpr hip
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image (Finset.Icc i p) H hne
  exact ⟨m, (Finset.mem_Icc.mp hm).1, (Finset.mem_Icc.mp hm).2,
    fun k hik hkp => hmin k (Finset.mem_Icc.mpr ⟨hik, hkp⟩)⟩

private lemma ceilCorner_coe_lt_add {N : ℕ} (hN : 0 < N) (s : I) :
    (ceilCorner N s : ℝ) / (N : ℝ) < (s : ℝ) + 1 / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have h1 : (ceilCorner N s : ℝ) < (N : ℝ) * (s : ℝ) + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg N) s.property.1)
  rw [div_lt_iff₀ hNpos]
  have h2 : ((s : ℝ) + 1 / (N : ℝ)) * (N : ℝ) = (s : ℝ) * (N : ℝ) + 1 := by
    field_simp
  rw [h2]
  linarith

private lemma floorCorner_coe_gt_sub {N : ℕ} (hN : 0 < N) (s : I) :
    (s : ℝ) - 1 / (N : ℝ) < (floorCorner N s : ℝ) / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have h1 : (N : ℝ) * (s : ℝ) < (floorCorner N s : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [lt_div_iff₀ hNpos]
  have h2 : ((s : ℝ) - 1 / (N : ℝ)) * (N : ℝ) = (s : ℝ) * (N : ℝ) - 1 := by
    field_simp
  rw [h2]
  linarith

private lemma isPseudoDist_nonneg {M : Type*} {D : M → M → ℝ} (h : IsPseudoDist D) (x y : M) :
    0 ≤ D x y := by
  have htri := h.triangle x y x
  rw [h.self x, h.symm y x] at htri
  linarith

private lemma eq_intervalMin_of_codingDist_eq_zero {g : C(I, ℝ)} {s t : I}
    (h : codingDist g s t = 0) : g s = intervalMin g s t ∧ g t = intervalMin g s t := by
  have hl := intervalMin_le_left g s t
  have hr := intervalMin_le_right g s t
  dsimp [codingDist] at h
  constructor <;> linarith

private lemma abs_sub_of_step {f : ℕ → ℕ} {k : ℕ}
    (h : |(f (k + 1) : ℤ) - f k| = 1) :
    (f (k + 1) : ℤ) = (f k : ℤ) + 1 ∨ (f (k + 1) : ℤ) = (f k : ℤ) - 1 := by
  rcases le_or_gt 0 ((f (k + 1) : ℤ) - f k) with h0 | h0
  · left
    rw [abs_of_nonneg h0] at h
    omega
  · right
    rw [abs_of_neg h0] at h
    linarith

private lemma exists_eq_of_step {f : ℕ → ℕ} {M : ℕ}
    (hstep : ∀ k < M, |(f (k + 1) : ℤ) - f k| = 1) {L : ℕ} :
    ∀ j i : ℕ, j ≤ M → i ≤ j → f i ≤ L → L ≤ f j → ∃ k, i ≤ k ∧ k ≤ j ∧ f k = L := by
  intro j
  induction j with
  | zero =>
    intro i hM hij hfi hfj
    have hi0 : i = 0 := Nat.le_zero.mp hij
    subst hi0
    exact ⟨0, le_rfl, le_rfl, le_antisymm hfi hfj⟩
  | succ j ih =>
    intro i hM hij hfi hfj
    rcases eq_or_lt_of_le hij with rfl | hi_lt
    · exact ⟨j + 1, le_rfl, le_rfl, le_antisymm hfi hfj⟩
    · have hij' : i ≤ j := Nat.lt_succ_iff.mp hi_lt
      have hjM : j ≤ M := Nat.le_of_succ_le hM
      by_cases hj : L ≤ f j
      · obtain ⟨k, hik, hkj, hfk⟩ := ih i hjM hij' hfi hj
        exact ⟨k, hik, hkj.trans (Nat.le_succ j), hfk⟩
      · have hfj_lt : f j < L := Nat.lt_of_not_ge hj
        have hfj1 : f (j + 1) = L := by
          have hstepj := abs_sub_of_step (hstep j (Nat.lt_of_succ_le hM))
          omega
        exact ⟨j + 1, by omega, le_rfl, hfj1⟩

private lemma exists_eq_of_step_down {f : ℕ → ℕ} {M : ℕ}
    (hstep : ∀ k < M, |(f (k + 1) : ℤ) - f k| = 1) {L : ℕ} :
    ∀ j i : ℕ, j ≤ M → i ≤ j → L ≤ f i → f j ≤ L → ∃ k, i ≤ k ∧ k ≤ j ∧ f k = L := by
  intro j
  induction j with
  | zero =>
    intro i hM hij hfi hfj
    have hi0 : i = 0 := Nat.le_zero.mp hij
    subst hi0
    exact ⟨0, le_rfl, le_rfl, le_antisymm hfj hfi⟩
  | succ j ih =>
    intro i hM hij hfi hfj
    rcases eq_or_lt_of_le hij with rfl | hi_lt
    · exact ⟨j + 1, le_rfl, le_rfl, le_antisymm hfj hfi⟩
    · have hij' : i ≤ j := Nat.lt_succ_iff.mp hi_lt
      have hjM : j ≤ M := Nat.le_of_succ_le hM
      rcases lt_trichotomy (f j) L with hlt | heq | hgt
      · obtain ⟨k, hik, hkj, hfk⟩ := ih i hjM hij' hfi hlt.le
        exact ⟨k, hik, hkj.trans (Nat.le_succ j), hfk⟩
      · exact ⟨j, hij', Nat.le_succ j, heq⟩
      · have hfj1 : f (j + 1) = L := by
          have hstepj := abs_sub_of_step (hstep j (Nat.lt_of_succ_le hM))
          omega
        exact ⟨j + 1, by omega, le_rfl, hfj1⟩

private lemma exists_zero_corners_strict {N : ℕ → ℕ} {H : ℕ → ℕ → ℕ}
    {d : ℕ → ℕ → ℕ → ℕ} {a : ℕ → ℝ} {e : C(I, ℝ)} {s t : I}
    (hstep : ∀ n, ∀ k < N n, |(H n (k + 1) : ℤ) - H n k| = 1)
    (hdist0 : ∀ n i j, i ≤ j → j ≤ N n → H n i = H n j →
      (∀ k, i ≤ k → k ≤ j → H n i ≤ H n k) → d n i j = 0)
    (hN : Tendsto N atTop atTop) (hapos : ∀ n, 0 < a n) (ha0 : Tendsto a atTop (𝓝 0))
    (he : Tendsto (fun n => a n • interpolate (N n) fun i => (H n i : ℝ)) atTop (𝓝 e))
    (hst : s < t) (h0nonneg : 0 ≤ e s) (het : e t = e s)
    (hstrict : ∀ r : I, s < r → r < t → e s < e r) :
    ∀ η > 0, ∃ N0 : ℕ, ∀ n ≥ N0, ∃ i j, ∃ hi : i ≤ N n, ∃ hj : j ≤ N n,
      |(gridPoint (N n) i hi : ℝ) - (s : ℝ)| ≤ η ∧
      |(gridPoint (N n) j hj : ℝ) - (t : ℝ)| ≤ η ∧ d n i j = 0 := by
  intro η hη
  have hts : 0 < (t : ℝ) - (s : ℝ) := sub_pos.mpr hst
  let δ0 : ℝ := min (η / 2) (((t : ℝ) - (s : ℝ)) / 4)
  have hδ0pos : 0 < δ0 := lt_min (by linarith) (by linarith)
  have hδ0η : δ0 ≤ η / 2 := min_le_left _ _
  have hδ0gap : δ0 ≤ ((t : ℝ) - (s : ℝ)) / 4 := min_le_right _ _
  let s' : I := ⟨(s : ℝ) + δ0, by
    constructor
    · linarith [s.property.1, hδ0pos.le]
    · nlinarith [s.property.2, t.property.2, hδ0gap, hts]⟩
  let t' : I := ⟨(t : ℝ) - δ0, by
    constructor
    · nlinarith [s.property.1, t.property.1, hδ0gap, hts]
    · linarith [t.property.2, hδ0pos.le]⟩
  have hss' : s < s' := by
    change (s : ℝ) < (s : ℝ) + δ0
    linarith
  have ht't : t' < t := by
    change (t : ℝ) - δ0 < (t : ℝ)
    linarith
  have hs't' : s' < t' := by
    change (s : ℝ) + δ0 < (t : ℝ) - δ0
    linarith
  let m0 : ℝ := intervalMin e s' t'
  obtain ⟨r0, hr0_mem, hr0⟩ := exists_intervalMin e s' t'
  have hr0_Icc : s' ≤ r0 ∧ r0 ≤ t' := by
    have h := hr0_mem
    rw [Set.uIcc_of_le hs't'.le] at h
    exact h
  have hr0_s : s < r0 := lt_of_lt_of_le hss' hr0_Icc.1
  have hr0_t : r0 < t := lt_of_le_of_lt hr0_Icc.2 ht't
  let δ : ℝ := m0 - e s
  have hδpos : 0 < δ := by
    dsimp [δ, m0]
    linarith [hstrict r0 hr0_s hr0_t, hr0]
  have hNpos := eventually_N_pos hN
  have hNtop : Tendsto (fun n => (N n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hN
  have hinv_top : Tendsto (fun n => ((N n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hNtop
  have hsmall_inv : ∀ᶠ n in atTop, ((N n : ℝ))⁻¹ < η / 2 :=
    hinv_top.eventually (Iio_mem_nhds (by linarith))
  have ha_small : ∀ᶠ n in atTop, a n < δ / 4 :=
    ha0.eventually (Iio_mem_nhds (show (0 : ℝ) < δ / 4 by linarith))
  have hclose_mid : ∀ᶠ n in atTop, ∀ k (hk : k ≤ N n),
      |a n * (H n k : ℝ) - e (gridPoint (N n) k hk)| < δ / 4 :=
    eventually_height_close he (show 0 < δ / 4 by linarith)
  have hHic_lim : Tendsto (fun n => a n * (H n (ceilCorner (N n) s) : ℝ)) atTop
      (𝓝 (e s)) := tendsto_height_corner he (tendsto_ceilCorner hN s)
  have hHic_small : ∀ᶠ n in atTop,
      a n * (H n (ceilCorner (N n) s) : ℝ) < e s + δ / 4 :=
    hHic_lim.eventually (Iio_mem_nhds (by linarith))
  have hHjc_lim : Tendsto (fun n => a n * (H n (floorCorner (N n) t) : ℝ)) atTop
      (𝓝 (e t)) := tendsto_height_corner he (tendsto_floorCorner hN t)
  have hHjc_small : ∀ᶠ n in atTop,
      a n * (H n (floorCorner (N n) t) : ℝ) < e s + δ / 4 :=
    hHjc_lim.eventually (Iio_mem_nhds (by rw [het]; linarith))
  have hmid_ord : ∀ᶠ n in atTop, ceilCorner (N n) s' ≤ floorCorner (N n) t' := by
    have hlt : ∀ᶠ n in atTop,
        (gridPoint (N n) (ceilCorner (N n) s') (ceilCorner_le _ _) : ℝ) <
        (gridPoint (N n) (floorCorner (N n) t') (floorCorner_le _ _) : ℝ) :=
      (tendsto_subtype_rng.mp (tendsto_ceilCorner hN s')).eventually_lt
        (tendsto_subtype_rng.mp (tendsto_floorCorner hN t')) hs't'
    filter_upwards [hlt, hNpos] with n hn hNn
    have hmul : (N n : ℝ) * (gridPoint (N n) (ceilCorner (N n) s')
        (ceilCorner_le _ _) : ℝ) <
        (N n : ℝ) * (gridPoint (N n) (floorCorner (N n) t')
          (floorCorner_le _ _) : ℝ) :=
      mul_lt_mul_of_pos_left hn (Nat.cast_pos.mpr hNn)
    rw [mul_coe_gridPoint, mul_coe_gridPoint] at hmul
    exact le_of_lt (by exact_mod_cast hmul)
  have hgood : ∀ᶠ n in atTop, 0 < N n ∧ ((N n : ℝ))⁻¹ < η / 2 ∧ a n < δ / 4 ∧
      (∀ k (hk : k ≤ N n),
        |a n * (H n k : ℝ) - e (gridPoint (N n) k hk)| < δ / 4) ∧
      a n * (H n (ceilCorner (N n) s) : ℝ) < e s + δ / 4 ∧
      a n * (H n (floorCorner (N n) t) : ℝ) < e s + δ / 4 ∧
      ceilCorner (N n) s' ≤ floorCorner (N n) t' := by
    filter_upwards [hNpos, hsmall_inv, ha_small, hclose_mid, hHic_small, hHjc_small, hmid_ord]
      with n h1 h2 h3 h4 h5 h6 h7
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  rw [eventually_atTop] at hgood
  obtain ⟨N0, hN0⟩ := hgood
  refine ⟨N0, fun n hn => ?_⟩
  obtain ⟨hNn, hinv_n, ha_n, hclose, hHic_n, hHjc_n, hord⟩ := hN0 n hn
  have han : 0 < a n := hapos n
  have hNreal : (0 : ℝ) < (N n : ℝ) := Nat.cast_pos.mpr hNn
  let ic : ℕ := ceilCorner (N n) s
  let jc : ℕ := floorCorner (N n) t
  let b' : ℕ := ceilCorner (N n) s'
  let a' : ℕ := floorCorner (N n) t'
  have hicN : ic ≤ N n := ceilCorner_le _ _
  have hjcN : jc ≤ N n := floorCorner_le _ _
  have hb'N : b' ≤ N n := ceilCorner_le _ _
  have ha'N : a' ≤ N n := floorCorner_le _ _
  have hicb' : ic ≤ b' := ceilCorner_mono hss'.le
  have ha'jc : a' ≤ jc := floorCorner_mono ht't.le
  have hmid_ge : ∀ k (hk : k ≤ N n), b' ≤ k → k ≤ a' →
      e s + δ ≤ e (gridPoint (N n) k hk) := by
    intro k hk hbk hka
    have hb_ge : (s' : ℝ) ≤ (gridPoint (N n) k hk : ℝ) := by
      have h1 : (gridPoint (N n) b' hb'N : ℝ) ≤ (gridPoint (N n) k hk : ℝ) :=
        gridPoint_mono hbk hb'N hk
      have h2 : (s' : ℝ) ≤ (gridPoint (N n) b' hb'N : ℝ) := by
        rw [coe_gridPoint]
        exact coe_le_ceilCorner hNn s'
      exact le_trans h2 h1
    have hk_t' : (gridPoint (N n) k hk : ℝ) ≤ (t' : ℝ) := by
      have h1 : (gridPoint (N n) k hk : ℝ) ≤ (gridPoint (N n) a' ha'N : ℝ) :=
        gridPoint_mono hka hk ha'N
      have h2 : (gridPoint (N n) a' ha'N : ℝ) ≤ (t' : ℝ) := by
        rw [coe_gridPoint]
        exact floorCorner_coe_le hNn t'
      exact le_trans h1 h2
    have hI : gridPoint (N n) k hk ∈ Set.uIcc s' t' := by
      rw [Set.uIcc_of_le hs't'.le]
      exact ⟨hb_ge, hk_t'⟩
    have hm := intervalMin_le e s' t' hI
    dsimp [δ, m0]
    linarith
  let L : ℕ := ⌊(e s + δ / 2) / a n⌋₊
  have hL_le : (L : ℝ) ≤ (e s + δ / 2) / a n :=
    Nat.floor_le (div_nonneg (by linarith) han.le)
  have hL_lt : (e s + δ / 2) / a n < (L : ℝ) + 1 := Nat.lt_floor_add_one _
  have hL_hi : a n * (L : ℝ) < e s + 3 * δ / 4 := by
    have hmul := mul_le_mul_of_nonneg_left hL_le han.le
    rw [mul_div_cancel₀ _ han.ne'] at hmul
    linarith
  have hL_lo : e s + δ / 4 < a n * (L : ℝ) := by
    have hmul := mul_lt_mul_of_pos_left hL_lt han
    rw [mul_div_cancel₀ _ han.ne', mul_add, mul_one] at hmul
    linarith
  have hmid_gt : ∀ k (hk : k ≤ N n), b' ≤ k → k ≤ a' → L < H n k := by
    intro k hk hbk hka
    have hcl := hclose k hk
    rw [abs_lt] at hcl
    have hge := hmid_ge k hk hbk hka
    have hbig : a n * (L : ℝ) < a n * (H n k : ℝ) := by
      linarith [hcl.1, hge, hL_hi]
    have hreal : (L : ℝ) < (H n k : ℝ) := lt_of_mul_lt_mul_left hbig han.le
    exact_mod_cast hreal
  have hHic_lt : H n ic < L := by
    have h1 : a n * (H n ic : ℝ) < a n * (L : ℝ) := by linarith [hHic_n, hL_lo]
    have hreal : (H n ic : ℝ) < (L : ℝ) := lt_of_mul_lt_mul_left h1 han.le
    exact_mod_cast hreal
  have hHjc_lt : H n jc < L := by
    have h1 : a n * (H n jc : ℝ) < a n * (L : ℝ) := by linarith [hHjc_n, hL_lo]
    have hreal : (H n jc : ℝ) < (L : ℝ) := lt_of_mul_lt_mul_left h1 han.le
    exact_mod_cast hreal
  have hHb_gt : L < H n b' := hmid_gt b' hb'N le_rfl hord
  have hHa_gt : L < H n a' := hmid_gt a' ha'N hord le_rfl
  let S : Finset ℕ := (Finset.Icc ic b').filter (fun k => H n k = L)
  have hSne : S.Nonempty := by
    obtain ⟨k, hik, hkb, hkL⟩ := exists_eq_of_step (M := N n) (hstep := hstep n) (L := L)
      b' ic hb'N hicb' (le_of_lt hHic_lt) (le_of_lt hHb_gt)
    exact ⟨k, by simp [S, Finset.mem_Icc, hik, hkb, hkL]⟩
  let im : ℕ := S.max' hSne
  have him_mem : im ∈ S := Finset.max'_mem S hSne
  have him_ic : ic ≤ im := (Finset.mem_Icc.mp (Finset.mem_filter.mp him_mem).1).1
  have him_b : im ≤ b' := (Finset.mem_Icc.mp (Finset.mem_filter.mp him_mem).1).2
  have him_L : H n im = L := (Finset.mem_filter.mp him_mem).2
  have hleft_ge : ∀ k, im ≤ k → k ≤ b' → L ≤ H n k := by
    intro k hik hkb
    by_contra hnot
    have hklt : H n k < L := Nat.lt_of_not_ge hnot
    have hkim : im < k := lt_of_le_of_ne hik (by
      intro heq
      rw [← heq] at hklt
      rw [him_L] at hklt
      exact lt_irrefl _ hklt)
    obtain ⟨k', hkk', hk'b, hk'L⟩ := exists_eq_of_step (M := N n) (hstep := hstep n) (L := L)
      b' k hb'N hkb (le_of_lt hklt) (le_of_lt hHb_gt)
    have hk'S : k' ∈ S := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_Icc.mpr ⟨le_trans him_ic (le_trans hik hkk'), hk'b⟩, hk'L⟩
    have hle : k' ≤ im := Finset.le_max' S k' hk'S
    exact not_le_of_gt (lt_of_lt_of_le hkim hkk') hle
  let T : Finset ℕ := (Finset.Icc a' jc).filter (fun k => H n k = L)
  have hTne : T.Nonempty := by
    obtain ⟨k, hka, hkj, hkL⟩ := exists_eq_of_step_down (M := N n) (hstep := hstep n) (L := L)
      jc a' hjcN ha'jc (le_of_lt hHa_gt) (le_of_lt hHjc_lt)
    exact ⟨k, by simp [T, Finset.mem_Icc, hka, hkj, hkL]⟩
  let jm : ℕ := T.min' hTne
  have hjm_mem : jm ∈ T := Finset.min'_mem T hTne
  have hjm_a : a' ≤ jm := (Finset.mem_Icc.mp (Finset.mem_filter.mp hjm_mem).1).1
  have hjm_jc : jm ≤ jc := (Finset.mem_Icc.mp (Finset.mem_filter.mp hjm_mem).1).2
  have hjm_L : H n jm = L := (Finset.mem_filter.mp hjm_mem).2
  have hright_ge : ∀ k, a' ≤ k → k ≤ jm → L ≤ H n k := by
    intro k hak hkj
    by_contra hnot
    have hklt : H n k < L := Nat.lt_of_not_ge hnot
    have hkjm : k < jm := lt_of_le_of_ne hkj (by
      intro heq
      rw [heq] at hklt
      rw [hjm_L] at hklt
      exact lt_irrefl _ hklt)
    obtain ⟨k', hak', hk'k, hk'L⟩ := exists_eq_of_step_down (M := N n) (hstep := hstep n) (L := L)
      k a' (le_trans hkj (le_trans hjm_jc hjcN)) hak (le_of_lt hHa_gt) (le_of_lt hklt)
    have hk'T : k' ∈ T := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_Icc.mpr ⟨hak', le_trans hk'k (le_trans hkj hjm_jc)⟩, hk'L⟩
    have hle : jm ≤ k' := Finset.min'_le T k' hk'T
    exact not_le_of_gt hkjm (le_trans hle hk'k)
  have him_jm : im ≤ jm := le_trans him_b (le_trans hord hjm_a)
  have hge_all : ∀ k, im ≤ k → k ≤ jm → L ≤ H n k := by
    intro k hik hkj
    by_cases hkb : k ≤ b'
    · exact hleft_ge k hik hkb
    · have hbk : b' ≤ k := le_of_lt (lt_of_not_ge hkb)
      by_cases hka : k ≤ a'
      · exact (hmid_gt k (le_trans hkj (le_trans hjm_jc hjcN)) hbk hka).le
      · have hak : a' ≤ k := le_of_lt (lt_of_not_ge hka)
        exact hright_ge k hak hkj
  have hd0 : d n im jm = 0 :=
    hdist0 n im jm him_jm (le_trans hjm_jc hjcN) (by rw [him_L, hjm_L])
      (fun k hik hkj => by rw [him_L]; exact hge_all k hik hkj)
  have hiN : im ≤ N n := le_trans him_b hb'N
  have hjN : jm ≤ N n := le_trans hjm_jc hjcN
  refine ⟨im, jm, hiN, hjN, ?_, ?_, hd0⟩
  · have hs_le : (s : ℝ) ≤ (gridPoint (N n) im hiN : ℝ) := by
      have h1 : (gridPoint (N n) ic hicN : ℝ) ≤ (gridPoint (N n) im hiN : ℝ) :=
        gridPoint_mono him_ic hicN hiN
      have h2 : (s : ℝ) ≤ (gridPoint (N n) ic hicN : ℝ) := by
        rw [coe_gridPoint]
        exact coe_le_ceilCorner hNn s
      exact le_trans h2 h1
    have hs_ub : (gridPoint (N n) im hiN : ℝ) < (s : ℝ) + η := by
      have h1 : (gridPoint (N n) im hiN : ℝ) ≤ (gridPoint (N n) b' hb'N : ℝ) :=
        gridPoint_mono him_b hiN hb'N
      have h2 : (gridPoint (N n) b' hb'N : ℝ) < (s' : ℝ) + 1 / (N n : ℝ) := by
        rw [coe_gridPoint]
        exact ceilCorner_coe_lt_add hNn s'
      have h3 : (s' : ℝ) + 1 / (N n : ℝ) ≤ (s : ℝ) + η := by
        have hs' : (s' : ℝ) = (s : ℝ) + δ0 := rfl
        rw [hs']
        have hinv_eq : 1 / (N n : ℝ) = ((N n : ℝ))⁻¹ := one_div _
        linarith [hδ0η, hinv_n]
      linarith
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  · have ht_le : (gridPoint (N n) jm hjN : ℝ) ≤ (t : ℝ) := by
      have h1 : (gridPoint (N n) jm hjN : ℝ) ≤ (gridPoint (N n) jc hjcN : ℝ) :=
        gridPoint_mono hjm_jc hjN hjcN
      have h2 : (gridPoint (N n) jc hjcN : ℝ) ≤ (t : ℝ) := by
        rw [coe_gridPoint]
        exact floorCorner_coe_le hNn t
      exact le_trans h1 h2
    have ht_lb : (t : ℝ) - η < (gridPoint (N n) jm hjN : ℝ) := by
      have h1 : (gridPoint (N n) a' ha'N : ℝ) ≤ (gridPoint (N n) jm hjN : ℝ) :=
        gridPoint_mono hjm_a ha'N hjN
      have h2 : (t' : ℝ) - 1 / (N n : ℝ) < (gridPoint (N n) a' ha'N : ℝ) := by
        rw [coe_gridPoint]
        exact floorCorner_coe_gt_sub hNn t'
      have h3 : (t : ℝ) - η ≤ (t' : ℝ) - 1 / (N n : ℝ) := by
        have ht' : (t' : ℝ) = (t : ℝ) - δ0 := rfl
        rw [ht']
        have hinv_eq : 1 / (N n : ℝ) = ((N n : ℝ))⁻¹ := one_div _
        linarith [hδ0η, hinv_n]
      linarith
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩

end Helpers

variable {e z : C(I, ℝ)} {D : C(I × I, ℝ)}

/-- The limit of the heights is nonnegative. -/
theorem contour_nonneg (h : IsDistanceTableLimit e z D) (t : I) : 0 ≤ e t := by
  obtain ⟨N, H, ℓ, d, a, b, htab, hN, hapos, ha0, hbpos, hb0, he, hz, hD⟩ := h
  have ht := tendsto_height_corner he (tendsto_floorCorner hN t)
  exact ge_of_tendsto ht (Eventually.of_forall fun n =>
    mul_nonneg (hapos n).le (Nat.cast_nonneg _))

/-- The limit of the heights vanishes at `0`. -/
theorem contour_zero (h : IsDistanceTableLimit e z D) : e 0 = 0 := by
  obtain ⟨N, H, ℓ, d, a, b, htab, hN, hapos, ha0, hbpos, hb0, he, hz, hD⟩ := h
  have hx : Tendsto (fun n => gridPoint (N n) 0 (Nat.zero_le _)) atTop (𝓝 0) := by
    rw [tendsto_subtype_rng]
    simp [gridPoint]
  have ht := tendsto_height_corner he hx
  have hzero : (fun n => a n * (H n 0 : ℝ)) = fun _ => 0 := by
    funext n
    rw [(htab n).height_zero, Nat.cast_zero, mul_zero]
  rw [hzero] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

/-- The limit of the heights vanishes at `1`. -/
theorem contour_one (h : IsDistanceTableLimit e z D) : e 1 = 0 := by
  obtain ⟨N, H, ℓ, d, a, b, htab, hN, hapos, ha0, hbpos, hb0, he, hz, hD⟩ := h
  have hx : Tendsto (fun n => gridPoint (N n) (N n) le_rfl) atTop (𝓝 1) := by
    rw [tendsto_subtype_rng]
    have hNtop : Tendsto (fun n => (N n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hN
    have hNpos : ∀ᶠ n in atTop, (0 : ℝ) < (N n : ℝ) :=
      hNtop.eventually (eventually_gt_atTop (0 : ℝ))
    have heq : (fun n => (gridPoint (N n) (N n) le_rfl : ℝ)) =ᶠ[atTop] fun _ => (1 : ℝ) := by
      filter_upwards [hNpos] with n hn
      rw [coe_gridPoint]
      field_simp
    exact tendsto_const_nhds.congr' heq.symm
  have ht := tendsto_height_corner he hx
  have hzero : (fun n => a n * (H n (N n) : ℝ)) = fun _ => 0 := by
    funext n
    rw [(htab n).height_last, Nat.cast_zero, mul_zero]
  rw [hzero] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

/-- The limit of the distances is a pseudodistance. -/
theorem isPseudoDist (h : IsDistanceTableLimit e z D) : IsPseudoDist fun s t => D (s, t) := by
  obtain ⟨N, H, ℓ, d, a, b, htab, hN, hapos, ha0, hbpos, hb0, he, hz, hD⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro x
    have hlim := tendsto_dist_corner hD (tendsto_floorCorner hN x) (tendsto_floorCorner hN x)
    have hzero : (fun n => b n * (d n (floorCorner (N n) x) (floorCorner (N n) x) : ℝ)) =
        fun _ => 0 := by
      funext n
      rw [(htab n).dist_self, Nat.cast_zero, mul_zero]
    rw [hzero] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  · intro x y
    have hxy := tendsto_dist_corner hD (tendsto_floorCorner hN x) (tendsto_floorCorner hN y)
    have hyx := tendsto_dist_corner hD (tendsto_floorCorner hN y) (tendsto_floorCorner hN x)
    have heq : (fun n => b n * (d n (floorCorner (N n) x) (floorCorner (N n) y) : ℝ)) =
        fun n => b n * (d n (floorCorner (N n) y) (floorCorner (N n) x) : ℝ) := by
      funext n
      rw [(htab n).dist_comm]
    rw [heq] at hxy
    exact tendsto_nhds_unique hxy hyx
  · intro x y w
    have hxy := tendsto_dist_corner hD (tendsto_floorCorner hN x) (tendsto_floorCorner hN y)
    have hyw := tendsto_dist_corner hD (tendsto_floorCorner hN y) (tendsto_floorCorner hN w)
    have hxw := tendsto_dist_corner hD (tendsto_floorCorner hN x) (tendsto_floorCorner hN w)
    refine le_of_tendsto_of_tendsto hxw (hxy.add hyw) (Eventually.of_forall fun n => ?_)
    have htri := (htab n).dist_triangle (floorCorner (N n) x) (floorCorner (N n) y)
      (floorCorner (N n) w)
    have htri' : (d n (floorCorner (N n) x) (floorCorner (N n) w) : ℝ) ≤
        (d n (floorCorner (N n) x) (floorCorner (N n) y) : ℝ) +
          (d n (floorCorner (N n) y) (floorCorner (N n) w) : ℝ) := by
      exact_mod_cast htri
    nlinarith [htri', (hbpos n).le]

/-- The labels are `1`-Lipschitz for the limit distance. -/
theorem abs_sub_le (h : IsDistanceTableLimit e z D) (s t : I) : |z s - z t| ≤ D (s, t) := by
  obtain ⟨N, H, ℓ, d, a, b, htab, hN, hapos, ha0, hbpos, hb0, he, hz, hD⟩ := h
  have hzs := tendsto_label_corner hz (tendsto_floorCorner hN s)
  have hzt := tendsto_label_corner hz (tendsto_floorCorner hN t)
  have hdst := tendsto_dist_corner hD (tendsto_floorCorner hN s) (tendsto_floorCorner hN t)
  have hlim : Tendsto (fun n => |b n * (ℓ n (floorCorner (N n) s) : ℝ) -
      b n * (ℓ n (floorCorner (N n) t) : ℝ)|) atTop (𝓝 |z s - z t|) :=
    (hzs.sub hzt).abs
  refine le_of_tendsto_of_tendsto hlim hdst (Eventually.of_forall fun n => ?_)
  change |b n * (ℓ n (floorCorner (N n) s) : ℝ) -
      b n * (ℓ n (floorCorner (N n) t) : ℝ)| ≤
    b n * (d n (floorCorner (N n) s) (floorCorner (N n) t) : ℝ)
  have hle := (htab n).abs_sub_le (floorCorner (N n) s) (floorCorner (N n) t)
    (floorCorner_le _ _) (floorCorner_le _ _)
  have hle' : |(ℓ n (floorCorner (N n) s) : ℝ) - (ℓ n (floorCorner (N n) t) : ℝ)| ≤
      (d n (floorCorner (N n) s) (floorCorner (N n) t) : ℝ) := by
    exact_mod_cast hle
  have hfac : |b n * (ℓ n (floorCorner (N n) s) : ℝ) -
      b n * (ℓ n (floorCorner (N n) t) : ℝ)| =
      b n * |(ℓ n (floorCorner (N n) s) : ℝ) - (ℓ n (floorCorner (N n) t) : ℝ)| := by
    rw [← mul_sub, abs_mul, abs_of_pos (hbpos n)]
  rw [hfac]
  exact mul_le_mul_of_nonneg_left hle' (hbpos n).le

private lemma sub_le_left_case {N : ℕ → ℕ} {H : ℕ → ℕ → ℕ} {ℓ : ℕ → ℕ → ℤ}
    {d : ℕ → ℕ → ℕ → ℕ} {a b : ℕ → ℝ} {e z : C(I, ℝ)} {D : C(I × I, ℝ)}
    (htab : ∀ n, IsDistanceTable (N n) (H n) (ℓ n) (d n))
    (hN : Tendsto N atTop atTop) (hapos : ∀ n, 0 < a n) (hbpos : ∀ n, 0 < b n)
    (he : Tendsto (fun n => a n • interpolate (N n) fun i => (H n i : ℝ)) atTop (𝓝 e))
    (hzlim : Tendsto (fun n => b n • interpolate (N n) fun i => (ℓ n i : ℝ)) atTop (𝓝 z))
    (hD : Tendsto (fun n => b n • interpolate₂ (N n) fun i j => (d n i j : ℝ)) atTop (𝓝 D))
    (hz : ∀ s t : I, codingDist e s t = 0 → z s = z t)
    {s r t : I} (hsr : s < r) (hrt : r ≤ t)
    (hfirst : e r = intervalMin e s r) :
    z s + z t - 2 * z r ≤ D (s, t) := by
  let ic : ℕ → ℕ := fun n => ceilCorner (N n) s
  let pc : ℕ → ℕ := fun n => floorCorner (N n) r
  let jc : ℕ → ℕ := fun n => ceilCorner (N n) t
  have hicN : ∀ n, ic n ≤ N n := fun n => ceilCorner_le _ _
  have hpcN : ∀ n, pc n ≤ N n := fun n => floorCorner_le _ _
  have hjcN : ∀ n, jc n ≤ N n := fun n => ceilCorner_le _ _
  have hpcjc : ∀ n, pc n ≤ jc n := fun n => floorCorner_le_ceilCorner hrt
  have hgi : Tendsto (fun n => gridPoint (N n) (ic n) (hicN n)) atTop (𝓝 s) :=
    tendsto_ceilCorner hN s
  have hgp : Tendsto (fun n => gridPoint (N n) (pc n) (hpcN n)) atTop (𝓝 r) :=
    tendsto_floorCorner hN r
  have hgj : Tendsto (fun n => gridPoint (N n) (jc n) (hjcN n)) atTop (𝓝 t) :=
    tendsto_ceilCorner hN t
  have hNpos := eventually_N_pos hN
  have hicpc : ∀ᶠ n in atTop, ic n ≤ pc n := by
    have hlt : ∀ᶠ n in atTop, (gridPoint (N n) (ic n) (hicN n) : ℝ) <
        (gridPoint (N n) (pc n) (hpcN n) : ℝ) :=
      (tendsto_subtype_rng.mp hgi).eventually_lt (tendsto_subtype_rng.mp hgp) hsr
    filter_upwards [hlt, hNpos] with n hn hNn
    have hmul : (N n : ℝ) * (gridPoint (N n) (ic n) (hicN n) : ℝ) <
        (N n : ℝ) * (gridPoint (N n) (pc n) (hpcN n) : ℝ) :=
      mul_lt_mul_of_pos_left hn (Nat.cast_pos.mpr hNn)
    rw [mul_coe_gridPoint, mul_coe_gridPoint] at hmul
    exact le_of_lt (by exact_mod_cast hmul)
  let mc : ℕ → ℕ := fun n => if h : ic n ≤ pc n then
    Classical.choose (exists_min_between (H n) h) else ic n
  have hmcN : ∀ n, mc n ≤ N n := by
    intro n
    dsimp [mc]
    split_ifs with h
    · exact (Classical.choose_spec (exists_min_between (H n) h)).2.1.trans (hpcN n)
    · exact hicN n
  have hmc_spec : ∀ᶠ n in atTop, ic n ≤ mc n ∧ mc n ≤ pc n ∧
      ∀ k, ic n ≤ k → k ≤ pc n → H n (mc n) ≤ H n k := by
    filter_upwards [hicpc] with n hn
    dsimp [mc]
    rw [dite_eq_left hn]
    exact Classical.choose_spec (exists_min_between (H n) hn)
  obtain ⟨ρ, φ, hφ, hlim_ρ⟩ := CompactSpace.tendsto_subseq
    (fun n => gridPoint (N n) (mc n) (hmcN n))
  have hφtop : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have hlim_ρ' : Tendsto (fun m => gridPoint (N (φ m)) (mc (φ m)) (hmcN (φ m))) atTop
      (𝓝 ρ) := hlim_ρ
  have hρ_mem : s ≤ ρ ∧ ρ ≤ r := by
    have h1 : Tendsto (fun m => (gridPoint (N (φ m)) (ic (φ m)) (hicN (φ m)) : ℝ)) atTop
        (𝓝 (s : ℝ)) := (tendsto_subtype_rng.mp hgi).comp hφtop
    have h2 : Tendsto (fun m => (gridPoint (N (φ m)) (mc (φ m)) (hmcN (φ m)) : ℝ)) atTop
        (𝓝 (ρ : ℝ)) := tendsto_subtype_rng.mp hlim_ρ'
    have h3 : Tendsto (fun m => (gridPoint (N (φ m)) (pc (φ m)) (hpcN (φ m)) : ℝ)) atTop
        (𝓝 (r : ℝ)) := (tendsto_subtype_rng.mp hgp).comp hφtop
    have hle1 : ∀ᶠ m in atTop,
        (gridPoint (N (φ m)) (ic (φ m)) (hicN (φ m)) : ℝ) ≤
        (gridPoint (N (φ m)) (mc (φ m)) (hmcN (φ m)) : ℝ) := by
      filter_upwards [hφtop.eventually hmc_spec] with m hm
      exact gridPoint_mono hm.1 (hicN (φ m)) (hmcN (φ m))
    have hle2 : ∀ᶠ m in atTop,
        (gridPoint (N (φ m)) (mc (φ m)) (hmcN (φ m)) : ℝ) ≤
        (gridPoint (N (φ m)) (pc (φ m)) (hpcN (φ m)) : ℝ) := by
      filter_upwards [hφtop.eventually hmc_spec] with m hm
      exact gridPoint_mono hm.2.1 (hmcN (φ m)) (hpcN (φ m))
    have h_sρ : (s : ℝ) ≤ (ρ : ℝ) := le_of_tendsto_of_tendsto h1 h2 hle1
    have h_ρr : (ρ : ℝ) ≤ (r : ℝ) := le_of_tendsto_of_tendsto h2 h3 hle2
    exact ⟨h_sρ, h_ρr⟩
  have her'_le : ∀ x : I, s ≤ x → x ≤ r → e ρ ≤ e x := by
    intro x hsx hxr
    have hρ_lim : Tendsto (fun m => a (φ m) * (H (φ m) (mc (φ m)) : ℝ)) atTop
        (𝓝 (e ρ)) :=
      tendsto_height_corner_comp he hφtop (r := mc) (hrN := hmcN) hlim_ρ'
    rcases eq_or_lt_of_le hxr with hxr_eq | hxlt
    · rw [hxr_eq]
      have hpc_lim : Tendsto (fun m => a (φ m) * (H (φ m) (pc (φ m)) : ℝ)) atTop
          (𝓝 (e r)) :=
        tendsto_height_corner_comp he hφtop (r := pc) (hrN := hpcN) (hgp.comp hφtop)
      refine le_of_tendsto_of_tendsto hρ_lim hpc_lim ?_
      filter_upwards [hφtop.eventually hmc_spec] with m hm
      exact mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (hm.2.2 (pc (φ m)) (hm.1.trans hm.2.1) le_rfl)) (hapos (φ m)).le
    · let kx : ℕ → ℕ := fun n => ceilCorner (N n) x
      have hkxN : ∀ n, kx n ≤ N n := fun n => ceilCorner_le _ _
      have hgx : Tendsto (fun n => gridPoint (N n) (kx n) (hkxN n)) atTop (𝓝 x) :=
        tendsto_ceilCorner hN x
      have hkx_pc : ∀ᶠ n in atTop, kx n ≤ pc n := by
        have hlt : ∀ᶠ n in atTop, (gridPoint (N n) (kx n) (hkxN n) : ℝ) <
            (gridPoint (N n) (pc n) (hpcN n) : ℝ) :=
          (tendsto_subtype_rng.mp hgx).eventually_lt (tendsto_subtype_rng.mp hgp) hxlt
        filter_upwards [hlt, hNpos] with n hn hNn
        have hmul : (N n : ℝ) * (gridPoint (N n) (kx n) (hkxN n) : ℝ) <
            (N n : ℝ) * (gridPoint (N n) (pc n) (hpcN n) : ℝ) :=
          mul_lt_mul_of_pos_left hn (Nat.cast_pos.mpr hNn)
        rw [mul_coe_gridPoint, mul_coe_gridPoint] at hmul
        exact le_of_lt (by exact_mod_cast hmul)
      have hx_lim : Tendsto (fun m => a (φ m) * (H (φ m) (kx (φ m)) : ℝ)) atTop
          (𝓝 (e x)) :=
        tendsto_height_corner_comp he hφtop (r := kx) (hrN := hkxN) (hgx.comp hφtop)
      refine le_of_tendsto_of_tendsto hρ_lim hx_lim ?_
      filter_upwards [hφtop.eventually hmc_spec, hφtop.eventually hkx_pc] with m hm hkp
      have h1 : ic (φ m) ≤ kx (φ m) := ceilCorner_mono hsx
      exact mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (hm.2.2 (kx (φ m)) h1 hkp)) (hapos (φ m)).le
  have hρ_r : e ρ = e r := by
    have h1 : e ρ ≤ e r := her'_le r hsr.le le_rfl
    have h2 : intervalMin e s r ≤ e ρ :=
      intervalMin_le e s r (by rw [Set.uIcc_of_le hsr.le]; exact hρ_mem)
    exact le_antisymm h1 (by rw [hfirst]; exact h2)
  have hmin_ρr : intervalMin e ρ r = e r := by
    have hle1 : e r ≤ intervalMin e ρ r := by
      rw [hfirst]
      refine le_intervalMin e ρ r ?_
      intro x hx
      have hx' : x ∈ Set.Icc ρ r := by simpa [Set.uIcc_of_le hρ_mem.2] using hx
      exact intervalMin_le e s r
        (by rw [Set.uIcc_of_le hsr.le]; exact ⟨hρ_mem.1.trans hx'.1, hx'.2⟩)
    exact le_antisymm (intervalMin_le_right e ρ r) hle1
  have hcd : codingDist e ρ r = 0 := by
    dsimp [codingDist]
    rw [hρ_r, hmin_ρr]
    ring
  have hzρ : z ρ = z r := hz ρ r hcd
  have hineq_ev : ∀ᶠ m in atTop,
      b (φ m) * (ℓ (φ m) (ic (φ m)) : ℝ) + b (φ m) * (ℓ (φ m) (jc (φ m)) : ℝ)
        - 2 * (b (φ m) * (ℓ (φ m) (mc (φ m)) : ℝ)) ≤
      b (φ m) * (d (φ m) (ic (φ m)) (jc (φ m)) : ℝ) := by
    filter_upwards [hφtop.eventually hmc_spec] with m hm
    have h1 : ic (φ m) ≤ mc (φ m) := hm.1
    have h2 : mc (φ m) ≤ jc (φ m) := hm.2.1.trans (hpcjc (φ m))
    have hmin' : ∀ k, ic (φ m) ≤ k → k ≤ mc (φ m) → H (φ m) (mc (φ m)) ≤ H (φ m) k := by
      intro k hik hkm
      exact hm.2.2 k hik (hkm.trans hm.2.1)
    have hld := (htab (φ m)).le_dist (ic (φ m)) (mc (φ m)) (jc (φ m)) h1 h2 (hjcN (φ m))
      (Or.inl hmin')
    have hld' : (ℓ (φ m) (ic (φ m)) : ℝ) + (ℓ (φ m) (jc (φ m)) : ℝ)
        - 2 * (ℓ (φ m) (mc (φ m)) : ℝ) ≤ (d (φ m) (ic (φ m)) (jc (φ m)) : ℝ) := by
      have h : ((ℓ (φ m) (ic (φ m)) + ℓ (φ m) (jc (φ m)) -
          2 * ℓ (φ m) (mc (φ m)) : ℤ) : ℝ) ≤
          (d (φ m) (ic (φ m)) (jc (φ m)) : ℝ) := Int.cast_le.mpr hld
      push_cast at h
      simpa using h
    have hbmul := mul_le_mul_of_nonneg_left hld' (hbpos (φ m)).le
    have hrew : b (φ m) * ((ℓ (φ m) (ic (φ m)) : ℝ) + (ℓ (φ m) (jc (φ m)) : ℝ)
        - 2 * (ℓ (φ m) (mc (φ m)) : ℝ)) =
        b (φ m) * (ℓ (φ m) (ic (φ m)) : ℝ) + b (φ m) * (ℓ (φ m) (jc (φ m)) : ℝ)
          - 2 * (b (φ m) * (ℓ (φ m) (mc (φ m)) : ℝ)) := by ring
    rwa [hrew] at hbmul
  have h_l1 : Tendsto (fun m => b (φ m) * (ℓ (φ m) (ic (φ m)) : ℝ)) atTop (𝓝 (z s)) :=
    tendsto_label_corner_comp hzlim hφtop (r := ic) (hrN := hicN) (hgi.comp hφtop)
  have h_l2 : Tendsto (fun m => b (φ m) * (ℓ (φ m) (jc (φ m)) : ℝ)) atTop (𝓝 (z t)) :=
    tendsto_label_corner_comp hzlim hφtop (r := jc) (hrN := hjcN) (hgj.comp hφtop)
  have h_l3 : Tendsto (fun m => b (φ m) * (ℓ (φ m) (mc (φ m)) : ℝ)) atTop (𝓝 (z ρ)) :=
    tendsto_label_corner_comp hzlim hφtop (r := mc) (hrN := hmcN) hlim_ρ'
  have h_lhs : Tendsto (fun m => b (φ m) * (ℓ (φ m) (ic (φ m)) : ℝ) +
      b (φ m) * (ℓ (φ m) (jc (φ m)) : ℝ) - 2 * (b (φ m) * (ℓ (φ m) (mc (φ m)) : ℝ)))
      atTop (𝓝 (z s + z t - 2 * z ρ)) :=
    (h_l1.add h_l2).sub (h_l3.const_mul 2)
  have h_rhs : Tendsto (fun m => b (φ m) * (d (φ m) (ic (φ m)) (jc (φ m)) : ℝ)) atTop
      (𝓝 (D (s, t))) :=
    tendsto_dist_corner_comp hD hφtop (r := ic) (r' := jc) (hrN := hicN) (hr'N := hjcN)
      (hgi.comp hφtop) (hgj.comp hφtop)
  have hfinal := le_of_tendsto_of_tendsto h_lhs h_rhs hineq_ev
  rwa [hzρ] at hfinal

/-- The limit distance is bounded by the labels of its two times and a lower bound of the labels on
one of the two arcs between them. -/
theorem le_add_sub (h : IsDistanceTableLimit e z D) {s t : I} {m : ℝ} (hst : s ≤ t)
    (hm : (∀ r, s ≤ r → r ≤ t → m ≤ z r) ∨
      ∀ r, r ≤ s ∨ t ≤ r → m ≤ z r) :
    D (s, t) ≤ z s + z t - 2 * m := by
  have hP := isPseudoDist h
  obtain ⟨N, H, ℓ, d, a, b, htab, hN, hapos, ha0, hbpos, hb0, he, hz, hD⟩ := h
  rcases eq_or_lt_of_le hst with hst_eq | hst_lt
  · subst hst_eq
    have hD0 : D (s, s) = 0 := hP.self s
    have hmz : m ≤ z s := by
      rcases hm with hm1 | hm2
      · exact hm1 s le_rfl le_rfl
      · exact hm2 s (Or.inl le_rfl)
    rw [hD0]
    linarith
  · have hNpos := eventually_N_pos hN
    have hdist_bound : ∀ (n : ℕ) (i j : ℕ) (M : ℤ), i ≤ j → j ≤ N n →
        ((∀ k, i ≤ k → k ≤ j → M ≤ ℓ n k) ∨
          ∀ k ≤ N n, k ≤ i ∨ j ≤ k → M ≤ ℓ n k) →
        b n * (d n i j : ℝ) ≤ b n * (ℓ n i : ℝ) + b n * (ℓ n j : ℝ)
          - 2 * (b n * (M : ℝ)) + 2 * b n := by
      intro n i j M hij hjN hM
      have hdle := (htab n).dist_le i j M hij hjN hM
      have hdle' : (d n i j : ℝ) ≤ (ℓ n i : ℝ) + (ℓ n j : ℝ) - 2 * (M : ℝ) + 2 := by
        have h : ((d n i j : ℤ) : ℝ) ≤
            ((ℓ n i + ℓ n j - 2 * M + 2 : ℤ) : ℝ) := Int.cast_le.mpr hdle
        push_cast at h
        simpa using h
      have hbposn : 0 < b n := hbpos n
      have hmul := mul_le_mul_of_nonneg_left hdle' hbposn.le
      have hrew : b n * ((ℓ n i : ℝ) + (ℓ n j : ℝ) - 2 * (M : ℝ) + 2) =
          b n * (ℓ n i : ℝ) + b n * (ℓ n j : ℝ) - 2 * (b n * (M : ℝ)) + 2 * b n := by
        ring
      rwa [hrew] at hmul
    rcases hm with hm1 | hm2
    · let i : ℕ → ℕ := fun n => ceilCorner (N n) s
      let j : ℕ → ℕ := fun n => floorCorner (N n) t
      have hiN : ∀ n, i n ≤ N n := fun n => ceilCorner_le _ _
      have hjN : ∀ n, j n ≤ N n := fun n => floorCorner_le _ _
      have hgi := tendsto_ceilCorner hN s
      have hgj := tendsto_floorCorner hN t
      have hij : ∀ᶠ n in atTop, i n ≤ j n := by
        have hlt : ∀ᶠ n in atTop,
            (gridPoint (N n) (i n) (hiN n) : ℝ) <
              (gridPoint (N n) (j n) (hjN n) : ℝ) :=
          (tendsto_subtype_rng.mp hgi).eventually_lt (tendsto_subtype_rng.mp hgj) hst_lt
        filter_upwards [hlt, hNpos] with n hn hNn
        have hmul : (N n : ℝ) * (gridPoint (N n) (i n) (hiN n) : ℝ) <
            (N n : ℝ) * (gridPoint (N n) (j n) (hjN n) : ℝ) :=
          mul_lt_mul_of_pos_left hn (Nat.cast_pos.mpr hNn)
        rw [mul_coe_gridPoint, mul_coe_gridPoint] at hmul
        exact le_of_lt (by exact_mod_cast hmul)
      refine limit_step_of_dist_le hz hD hb0 hgi hgj ?_
      intro ε hε
      filter_upwards [hNpos, hij, eventually_label_close hz hε] with n hNn hnij hclose
      have hbound := hdist_bound n (i n) (j n) ⌈(m - ε) / b n⌉ hnij (hjN n)
      have hM_ge : m - ε ≤ b n * ((⌈(m - ε) / b n⌉ : ℤ) : ℝ) := by
        have h := Int.le_ceil ((m - ε) / b n)
        rw [div_le_iff₀ (hbpos n)] at h
        linarith
      have hmain := hbound (Or.inl (by
        intro k hik hkj
        have hkN : k ≤ N n := hkj.trans (hjN n)
        have hgi_ge : (s : ℝ) ≤ (gridPoint (N n) (i n) (hiN n) : ℝ) := by
          rw [coe_gridPoint]
          exact coe_le_ceilCorner hNn s
        have hgj_le : (gridPoint (N n) (j n) (hjN n) : ℝ) ≤ (t : ℝ) := by
          rw [coe_gridPoint]
          exact floorCorner_coe_le hNn t
        have hmono1 : (gridPoint (N n) (i n) (hiN n) : ℝ) ≤
            (gridPoint (N n) k hkN : ℝ) :=
          gridPoint_mono hik (hiN n) hkN
        have hmono2 : (gridPoint (N n) k hkN : ℝ) ≤
            (gridPoint (N n) (j n) (hjN n) : ℝ) :=
          gridPoint_mono hkj hkN (hjN n)
        have hsk : s ≤ gridPoint (N n) k hkN := le_trans hgi_ge hmono1
        have hkt : gridPoint (N n) k hkN ≤ t := le_trans hmono2 hgj_le
        have hz_ge : m ≤ z (gridPoint (N n) k hkN) := hm1 _ hsk hkt
        have hcl := hclose k hkN
        rw [Int.ceil_le, div_le_iff₀ (hbpos n)]
        rw [abs_lt] at hcl
        nlinarith [hcl.1, hz_ge]))
      linarith
    · let i : ℕ → ℕ := fun n => floorCorner (N n) s
      let j : ℕ → ℕ := fun n => ceilCorner (N n) t
      have hiN : ∀ n, i n ≤ N n := fun n => floorCorner_le _ _
      have hjN : ∀ n, j n ≤ N n := fun n => ceilCorner_le _ _
      have hgi := tendsto_floorCorner hN s
      have hgj := tendsto_ceilCorner hN t
      have hij_all : ∀ n, i n ≤ j n := by
        intro n
        have h1 : (floorCorner (N n) s : ℝ) ≤ (N n : ℝ) * (s : ℝ) :=
          Nat.floor_le (mul_nonneg (Nat.cast_nonneg (N n)) s.property.1)
        have h2 : (N n : ℝ) * (s : ℝ) ≤ (N n : ℝ) * (t : ℝ) :=
          mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg (N n))
        have h3 : (N n : ℝ) * (t : ℝ) ≤ (ceilCorner (N n) t : ℝ) := Nat.le_ceil _
        have h4 : (floorCorner (N n) s : ℝ) ≤ (ceilCorner (N n) t : ℝ) :=
          h1.trans (h2.trans h3)
        exact_mod_cast h4
      refine limit_step_of_dist_le hz hD hb0 hgi hgj ?_
      intro ε hε
      filter_upwards [hNpos, eventually_label_close hz hε] with n hNn hclose
      have hbound := hdist_bound n (i n) (j n) ⌈(m - ε) / b n⌉ (hij_all n) (hjN n)
      have hM_ge : m - ε ≤ b n * ((⌈(m - ε) / b n⌉ : ℤ) : ℝ) := by
        have h := Int.le_ceil ((m - ε) / b n)
        rw [div_le_iff₀ (hbpos n)] at h
        linarith
      have hmain := hbound (Or.inr (by
        intro k hkN hkij
        have hcl := hclose k hkN
        rw [Int.ceil_le, div_le_iff₀ (hbpos n)]
        rcases hkij with hki | hkj
        · have hmono : (gridPoint (N n) k hkN : ℝ) ≤
              (gridPoint (N n) (i n) (hiN n) : ℝ) :=
            gridPoint_mono hki hkN (hiN n)
          have hgi_le : (gridPoint (N n) (i n) (hiN n) : ℝ) ≤ (s : ℝ) := by
            rw [coe_gridPoint]
            exact floorCorner_coe_le hNn s
          have hks : gridPoint (N n) k hkN ≤ s := le_trans hmono hgi_le
          have hz_ge : m ≤ z (gridPoint (N n) k hkN) := hm2 _ (Or.inl hks)
          rw [abs_lt] at hcl
          nlinarith [hcl.1, hz_ge]
        · have hmono : (gridPoint (N n) (j n) (hjN n) : ℝ) ≤
              (gridPoint (N n) k hkN : ℝ) :=
            gridPoint_mono hkj (hjN n) hkN
          have hgj_ge : (t : ℝ) ≤ (gridPoint (N n) (j n) (hjN n) : ℝ) := by
            rw [coe_gridPoint]
            exact coe_le_ceilCorner hNn t
          have hkt : t ≤ gridPoint (N n) k hkN := le_trans hgj_ge hmono
          have hz_ge : m ≤ z (gridPoint (N n) k hkN) := hm2 _ (Or.inr hkt)
          rw [abs_lt] at hcl
          nlinarith [hcl.1, hz_ge]))
      linarith

/-- The limit distance to a time of least label is the difference of the labels. -/
theorem eq_sub_of_forall_le (h : IsDistanceTableLimit e z D) {t : I}
    (ht : ∀ r, z t ≤ z r) (s : I) : D (s, t) = z s - z t := by
  have hP := isPseudoDist h
  have hlow : z s - z t ≤ D (s, t) := (le_abs_self (z s - z t)).trans (abs_sub_le h s t)
  refine le_antisymm ?_ hlow
  rcases le_total s t with hst | hts
  · have hle := le_add_sub h hst (Or.inl fun r _ _ => ht r)
    linarith
  · have hle := le_add_sub h hts (Or.inl fun r _ _ => ht r)
    rw [hP.symm s t]
    linarith

/-- Between two times there are times at all distances. -/
theorem exists_between (h : IsDistanceTableLimit e z D) (s t : I) {x : ℝ} (hx : 0 ≤ x)
    (hx' : x ≤ D (s, t)) : ∃ r, D (s, r) = x ∧ D (r, t) = D (s, t) - x := by
  obtain ⟨N, H, ℓ, d, a, b, htab, hN, hapos, ha0, hbpos, hb0, he, hz, hD⟩ := h
  let ic : ℕ → ℕ := fun n => floorCorner (N n) s
  let jc : ℕ → ℕ := fun n => floorCorner (N n) t
  have hicN : ∀ n, ic n ≤ N n := fun n => floorCorner_le _ _
  have hjcN : ∀ n, jc n ≤ N n := fun n => floorCorner_le _ _
  have hgi : Tendsto (fun n => gridPoint (N n) (ic n) (hicN n)) atTop (𝓝 s) :=
    tendsto_floorCorner hN s
  have hgj : Tendsto (fun n => gridPoint (N n) (jc n) (hjcN n)) atTop (𝓝 t) :=
    tendsto_floorCorner hN t
  have hdist : Tendsto (fun n => b n * (d n (ic n) (jc n) : ℝ)) atTop (𝓝 (D (s, t))) :=
    tendsto_dist_corner hD hgi hgj
  let rc : ℕ → ℕ := fun n => min ⌊x / b n⌋₊ (d n (ic n) (jc n))
  have hfloor : Tendsto (fun n => b n * (⌊x / b n⌋₊ : ℝ)) atTop (𝓝 x) :=
    tendsto_mul_floor_div hb0 hbpos hx
  have hmin : Tendsto (fun n => min (b n * (⌊x / b n⌋₊ : ℝ))
      (b n * (d n (ic n) (jc n) : ℝ))) atTop (𝓝 (min x (D (s, t)))) :=
    hfloor.min hdist
  have hmin_eq : min x (D (s, t)) = x := min_eq_left hx'
  rw [hmin_eq] at hmin
  have hr : Tendsto (fun n => b n * (rc n : ℝ)) atTop (𝓝 x) := by
    refine hmin.congr' ?_
    filter_upwards with n
    dsimp [rc]
    rw [Nat.cast_min, mul_min_of_nonneg _ _ (hbpos n).le]
  have hk_exists : ∀ n, ∃ k ≤ N n, d n (ic n) k + d n k (jc n) = d n (ic n) (jc n) ∧
      rc n ≤ d n (ic n) k ∧ d n (ic n) k ≤ rc n + 1 := by
    intro n
    exact (htab n).exists_between (ic n) (jc n) (rc n) (hicN n) (hjcN n) (min_le_right _ _)
  let kc : ℕ → ℕ := fun n => Classical.choose (hk_exists n)
  have hk_spec : ∀ n, kc n ≤ N n ∧ (d n (ic n) (kc n) + d n (kc n) (jc n) = d n (ic n) (jc n) ∧
      rc n ≤ d n (ic n) (kc n) ∧ d n (ic n) (kc n) ≤ rc n + 1) :=
    fun n => Classical.choose_spec (hk_exists n)
  have hkcN : ∀ n, kc n ≤ N n := fun n => (hk_spec n).1
  obtain ⟨ρ, φ, hφ, hlim_ρ⟩ := CompactSpace.tendsto_subseq
    (fun n => gridPoint (N n) (kc n) (hkcN n))
  have hφtop : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have hlim_ρ' : Tendsto (fun m => gridPoint (N (φ m)) (kc (φ m)) (hkcN (φ m))) atTop
      (𝓝 ρ) := hlim_ρ
  have h_ik_lim : Tendsto (fun m => b (φ m) * (d (φ m) (ic (φ m)) (kc (φ m)) : ℝ)) atTop
      (𝓝 (D (s, ρ))) :=
    tendsto_dist_corner_comp (r := ic) (r' := kc) (hrN := hicN) (hr'N := hkcN)
      hD hφtop (hgi.comp hφtop) hlim_ρ'
  have h_kj : Tendsto (fun m => b (φ m) * (d (φ m) (kc (φ m)) (jc (φ m)) : ℝ)) atTop
      (𝓝 (D (ρ, t))) :=
    tendsto_dist_corner_comp (r := kc) (r' := jc) (hrN := hkcN) (hr'N := hjcN)
      hD hφtop hlim_ρ' (hgj.comp hφtop)
  have h_ij : Tendsto (fun m => b (φ m) * (d (φ m) (ic (φ m)) (jc (φ m)) : ℝ)) atTop
      (𝓝 (D (s, t))) :=
    tendsto_dist_corner_comp (r := ic) (r' := jc) (hrN := hicN) (hr'N := hjcN)
      hD hφtop (hgi.comp hφtop) (hgj.comp hφtop)
  have hlow : Tendsto (fun m => b (φ m) * (rc (φ m) : ℝ)) atTop (𝓝 x) := hr.comp hφtop
  have hup : Tendsto (fun m => b (φ m) * (rc (φ m) : ℝ) + b (φ m)) atTop (𝓝 x) := by
    have hbφ : Tendsto (fun m => b (φ m)) atTop (𝓝 0) := hb0.comp hφtop
    simpa using hlow.add hbφ
  have h_ik_x : Tendsto (fun m => b (φ m) * (d (φ m) (ic (φ m)) (kc (φ m)) : ℝ)) atTop
      (𝓝 x) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hup ?_ ?_
    · intro m
      have h1 : (rc (φ m) : ℝ) ≤ (d (φ m) (ic (φ m)) (kc (φ m)) : ℝ) :=
        Nat.cast_le.mpr (hk_spec (φ m)).2.2.1
      have hb : 0 < b (φ m) := hbpos (φ m)
      exact mul_le_mul_of_nonneg_left h1 hb.le
    · intro m
      have h1 := (hk_spec (φ m)).2.2.2
      have hb : 0 < b (φ m) := hbpos (φ m)
      have h1' : (d (φ m) (ic (φ m)) (kc (φ m)) : ℝ) ≤ (rc (φ m) : ℝ) + 1 := by
        have h1'' : (d (φ m) (ic (φ m)) (kc (φ m)) : ℝ) ≤ ((rc (φ m) + 1 : ℕ) : ℝ) :=
          Nat.cast_le.mpr h1
        simpa using h1''
      calc b (φ m) * (d (φ m) (ic (φ m)) (kc (φ m)) : ℝ)
          ≤ b (φ m) * ((rc (φ m) : ℝ) + 1) := mul_le_mul_of_nonneg_left h1' hb.le
        _ = b (φ m) * (rc (φ m) : ℝ) + b (φ m) := by ring
  have hD_sρ : D (s, ρ) = x := tendsto_nhds_unique h_ik_lim h_ik_x
  have hsum : Tendsto (fun m => b (φ m) * (d (φ m) (ic (φ m)) (kc (φ m)) : ℝ) +
      b (φ m) * (d (φ m) (kc (φ m)) (jc (φ m)) : ℝ)) atTop
      (𝓝 (D (s, ρ) + D (ρ, t))) := h_ik_lim.add h_kj
  have hsum_eq : (fun m => b (φ m) * (d (φ m) (ic (φ m)) (kc (φ m)) : ℝ) +
      b (φ m) * (d (φ m) (kc (φ m)) (jc (φ m)) : ℝ)) =ᶠ[atTop]
      fun m => b (φ m) * (d (φ m) (ic (φ m)) (jc (φ m)) : ℝ) := by
    filter_upwards with m
    have hrel := (hk_spec (φ m)).2.1
    have hrel' : (d (φ m) (ic (φ m)) (kc (φ m)) : ℝ) +
        (d (φ m) (kc (φ m)) (jc (φ m)) : ℝ) =
        (d (φ m) (ic (φ m)) (jc (φ m)) : ℝ) := by
      exact_mod_cast hrel
    calc b (φ m) * (d (φ m) (ic (φ m)) (kc (φ m)) : ℝ) +
        b (φ m) * (d (φ m) (kc (φ m)) (jc (φ m)) : ℝ)
        = b (φ m) * ((d (φ m) (ic (φ m)) (kc (φ m)) : ℝ) +
          (d (φ m) (kc (φ m)) (jc (φ m)) : ℝ)) := by ring
      _ = b (φ m) * (d (φ m) (ic (φ m)) (jc (φ m)) : ℝ) := by rw [hrel']
  have hsum' : Tendsto (fun m => b (φ m) * (d (φ m) (ic (φ m)) (jc (φ m)) : ℝ)) atTop
      (𝓝 (D (s, ρ) + D (ρ, t))) := hsum.congr' hsum_eq
  have hDst : D (s, t) = D (s, ρ) + D (ρ, t) := tendsto_nhds_unique h_ij hsum'
  refine ⟨ρ, hD_sρ, ?_⟩
  linarith

private lemma sub_le_right_case {N : ℕ → ℕ} {H : ℕ → ℕ → ℕ} {ℓ : ℕ → ℕ → ℤ}
    {d : ℕ → ℕ → ℕ → ℕ} {a b : ℕ → ℝ} {e z : C(I, ℝ)} {D : C(I × I, ℝ)}
    (htab : ∀ n, IsDistanceTable (N n) (H n) (ℓ n) (d n))
    (hN : Tendsto N atTop atTop) (hapos : ∀ n, 0 < a n) (hbpos : ∀ n, 0 < b n)
    (he : Tendsto (fun n => a n • interpolate (N n) fun i => (H n i : ℝ)) atTop (𝓝 e))
    (hzlim : Tendsto (fun n => b n • interpolate (N n) fun i => (ℓ n i : ℝ)) atTop (𝓝 z))
    (hD : Tendsto (fun n => b n • interpolate₂ (N n) fun i j => (d n i j : ℝ)) atTop (𝓝 D))
    (hz : ∀ s t : I, codingDist e s t = 0 → z s = z t)
    {s r t : I} (hsr : s ≤ r) (hrt : r < t)
    (hsecond : e r = intervalMin e r t) :
    z s + z t - 2 * z r ≤ D (s, t) := by
  let ic : ℕ → ℕ := fun n => ceilCorner (N n) s
  let pc : ℕ → ℕ := fun n => ceilCorner (N n) r
  let jc : ℕ → ℕ := fun n => ceilCorner (N n) t
  have hicN : ∀ n, ic n ≤ N n := fun n => ceilCorner_le _ _
  have hpcN : ∀ n, pc n ≤ N n := fun n => ceilCorner_le _ _
  have hjcN : ∀ n, jc n ≤ N n := fun n => ceilCorner_le _ _
  have hicpc : ∀ n, ic n ≤ pc n := fun n => ceilCorner_mono hsr
  have hpcjc : ∀ n, pc n ≤ jc n := fun n => ceilCorner_mono hrt.le
  have hgi : Tendsto (fun n => gridPoint (N n) (ic n) (hicN n)) atTop (𝓝 s) :=
    tendsto_ceilCorner hN s
  have hgp : Tendsto (fun n => gridPoint (N n) (pc n) (hpcN n)) atTop (𝓝 r) :=
    tendsto_ceilCorner hN r
  have hgj : Tendsto (fun n => gridPoint (N n) (jc n) (hjcN n)) atTop (𝓝 t) :=
    tendsto_ceilCorner hN t
  have hNpos := eventually_N_pos hN
  let mc : ℕ → ℕ := fun n => Classical.choose (exists_min_between (H n) (hpcjc n))
  have hmc_spec : ∀ n, pc n ≤ mc n ∧ mc n ≤ jc n ∧
      ∀ k, pc n ≤ k → k ≤ jc n → H n (mc n) ≤ H n k :=
    fun n => Classical.choose_spec (exists_min_between (H n) (hpcjc n))
  have hmcN : ∀ n, mc n ≤ N n := fun n => (hmc_spec n).2.1.trans (hjcN n)
  obtain ⟨ρ, φ, hφ, hlim_ρ⟩ := CompactSpace.tendsto_subseq
    (fun n => gridPoint (N n) (mc n) (hmcN n))
  have hφtop : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have hlim_ρ' : Tendsto (fun m => gridPoint (N (φ m)) (mc (φ m)) (hmcN (φ m))) atTop
      (𝓝 ρ) := hlim_ρ
  have hρ_mem : r ≤ ρ ∧ ρ ≤ t := by
    have h2 : Tendsto (fun m => (gridPoint (N (φ m)) (mc (φ m)) (hmcN (φ m)) : ℝ)) atTop
        (𝓝 (ρ : ℝ)) := tendsto_subtype_rng.mp hlim_ρ'
    have h3 : Tendsto (fun m => (gridPoint (N (φ m)) (pc (φ m)) (hpcN (φ m)) : ℝ)) atTop
        (𝓝 (r : ℝ)) := (tendsto_subtype_rng.mp hgp).comp hφtop
    have h4 : Tendsto (fun m => (gridPoint (N (φ m)) (jc (φ m)) (hjcN (φ m)) : ℝ)) atTop
        (𝓝 (t : ℝ)) := (tendsto_subtype_rng.mp hgj).comp hφtop
    have hle1 : ∀ᶠ m in atTop,
        (gridPoint (N (φ m)) (pc (φ m)) (hpcN (φ m)) : ℝ) ≤
        (gridPoint (N (φ m)) (mc (φ m)) (hmcN (φ m)) : ℝ) := by
      filter_upwards with m
      exact gridPoint_mono (hmc_spec (φ m)).1 (hpcN (φ m)) (hmcN (φ m))
    have hle2 : ∀ᶠ m in atTop,
        (gridPoint (N (φ m)) (mc (φ m)) (hmcN (φ m)) : ℝ) ≤
        (gridPoint (N (φ m)) (jc (φ m)) (hjcN (φ m)) : ℝ) := by
      filter_upwards with m
      exact gridPoint_mono (hmc_spec (φ m)).2.1 (hmcN (φ m)) (hjcN (φ m))
    have h_rρ : (r : ℝ) ≤ (ρ : ℝ) := le_of_tendsto_of_tendsto h3 h2 hle1
    have h_ρt : (ρ : ℝ) ≤ (t : ℝ) := le_of_tendsto_of_tendsto h2 h4 hle2
    exact ⟨h_rρ, h_ρt⟩
  have her'_le : ∀ x : I, r ≤ x → x ≤ t → e ρ ≤ e x := by
    intro x hrx hxt
    have hρ_lim : Tendsto (fun m => a (φ m) * (H (φ m) (mc (φ m)) : ℝ)) atTop
        (𝓝 (e ρ)) :=
      tendsto_height_corner_comp he hφtop (r := mc) (hrN := hmcN) hlim_ρ'
    rcases eq_or_lt_of_le hrx with hrx_eq | hrx_lt
    · have hx_eq : x = r := hrx_eq.symm
      rw [hx_eq]
      have hpc_lim : Tendsto (fun m => a (φ m) * (H (φ m) (pc (φ m)) : ℝ)) atTop
          (𝓝 (e r)) :=
        tendsto_height_corner_comp he hφtop (r := pc) (hrN := hpcN) (hgp.comp hφtop)
      refine le_of_tendsto_of_tendsto hρ_lim hpc_lim ?_
      filter_upwards with m
      exact mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr ((hmc_spec (φ m)).2.2 (pc (φ m)) le_rfl (hpcjc (φ m))))
        (hapos (φ m)).le
    · let kx : ℕ → ℕ := fun n => floorCorner (N n) x
      have hkxN : ∀ n, kx n ≤ N n := fun n => floorCorner_le _ _
      have hgx : Tendsto (fun n => gridPoint (N n) (kx n) (hkxN n)) atTop (𝓝 x) :=
        tendsto_floorCorner hN x
      have hpc_kx : ∀ᶠ n in atTop, pc n ≤ kx n := by
        have hlt : ∀ᶠ n in atTop, (gridPoint (N n) (pc n) (hpcN n) : ℝ) <
            (gridPoint (N n) (kx n) (hkxN n) : ℝ) :=
          (tendsto_subtype_rng.mp hgp).eventually_lt (tendsto_subtype_rng.mp hgx) hrx_lt
        filter_upwards [hlt, hNpos] with n hn hNn
        have hmul : (N n : ℝ) * (gridPoint (N n) (pc n) (hpcN n) : ℝ) <
            (N n : ℝ) * (gridPoint (N n) (kx n) (hkxN n) : ℝ) :=
          mul_lt_mul_of_pos_left hn (Nat.cast_pos.mpr hNn)
        rw [mul_coe_gridPoint, mul_coe_gridPoint] at hmul
        exact le_of_lt (by exact_mod_cast hmul)
      have hkx_jc : ∀ n, kx n ≤ jc n := fun n => floorCorner_le_ceilCorner hxt
      have hx_lim : Tendsto (fun m => a (φ m) * (H (φ m) (kx (φ m)) : ℝ)) atTop
          (𝓝 (e x)) :=
        tendsto_height_corner_comp he hφtop (r := kx) (hrN := hkxN) (hgx.comp hφtop)
      refine le_of_tendsto_of_tendsto hρ_lim hx_lim ?_
      filter_upwards [hφtop.eventually hpc_kx] with m hpk
      exact mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr ((hmc_spec (φ m)).2.2 (kx (φ m)) hpk (hkx_jc (φ m))))
        (hapos (φ m)).le
  have hρ_r : e ρ = e r := by
    have h1 : e ρ ≤ e r := her'_le r le_rfl hrt.le
    have h2 : intervalMin e r t ≤ e ρ :=
      intervalMin_le e r t (by rw [Set.uIcc_of_le hrt.le]; exact hρ_mem)
    exact le_antisymm h1 (by rw [hsecond]; exact h2)
  have hmin_rρ : intervalMin e r ρ = e r := by
    have hle1 : e r ≤ intervalMin e r ρ := by
      rw [hsecond]
      refine le_intervalMin e r ρ ?_
      intro x hx
      have hx' : x ∈ Set.Icc r ρ := by simpa [Set.uIcc_of_le hρ_mem.1] using hx
      exact intervalMin_le e r t
        (by rw [Set.uIcc_of_le hrt.le]; exact ⟨hx'.1, hx'.2.trans hρ_mem.2⟩)
    exact le_antisymm (intervalMin_le_left e r ρ) hle1
  have hcd : codingDist e r ρ = 0 := by
    dsimp [codingDist]
    rw [hρ_r, hmin_rρ]
    ring
  have hzρ : z r = z ρ := hz r ρ hcd
  have hineq_ev : ∀ᶠ m in atTop,
      b (φ m) * (ℓ (φ m) (ic (φ m)) : ℝ) + b (φ m) * (ℓ (φ m) (jc (φ m)) : ℝ)
        - 2 * (b (φ m) * (ℓ (φ m) (mc (φ m)) : ℝ)) ≤
      b (φ m) * (d (φ m) (ic (φ m)) (jc (φ m)) : ℝ) := by
    filter_upwards with m
    have h1 : ic (φ m) ≤ mc (φ m) := (hicpc (φ m)).trans (hmc_spec (φ m)).1
    have h2 : mc (φ m) ≤ jc (φ m) := (hmc_spec (φ m)).2.1
    have hmin' : ∀ k, mc (φ m) ≤ k → k ≤ jc (φ m) → H (φ m) (mc (φ m)) ≤ H (φ m) k := by
      intro k hmk hkj
      exact (hmc_spec (φ m)).2.2 k ((hmc_spec (φ m)).1.trans hmk) hkj
    have hld := (htab (φ m)).le_dist (ic (φ m)) (mc (φ m)) (jc (φ m)) h1 h2 (hjcN (φ m))
      (Or.inr hmin')
    have hld' : (ℓ (φ m) (ic (φ m)) : ℝ) + (ℓ (φ m) (jc (φ m)) : ℝ)
        - 2 * (ℓ (φ m) (mc (φ m)) : ℝ) ≤ (d (φ m) (ic (φ m)) (jc (φ m)) : ℝ) := by
      have h : ((ℓ (φ m) (ic (φ m)) + ℓ (φ m) (jc (φ m)) -
          2 * ℓ (φ m) (mc (φ m)) : ℤ) : ℝ) ≤
          (d (φ m) (ic (φ m)) (jc (φ m)) : ℝ) := Int.cast_le.mpr hld
      push_cast at h
      simpa using h
    have hbmul := mul_le_mul_of_nonneg_left hld' (hbpos (φ m)).le
    have hrew : b (φ m) * ((ℓ (φ m) (ic (φ m)) : ℝ) + (ℓ (φ m) (jc (φ m)) : ℝ)
        - 2 * (ℓ (φ m) (mc (φ m)) : ℝ)) =
        b (φ m) * (ℓ (φ m) (ic (φ m)) : ℝ) + b (φ m) * (ℓ (φ m) (jc (φ m)) : ℝ)
          - 2 * (b (φ m) * (ℓ (φ m) (mc (φ m)) : ℝ)) := by ring
    rwa [hrew] at hbmul
  have h_l1 : Tendsto (fun m => b (φ m) * (ℓ (φ m) (ic (φ m)) : ℝ)) atTop (𝓝 (z s)) :=
    tendsto_label_corner_comp hzlim hφtop (r := ic) (hrN := hicN) (hgi.comp hφtop)
  have h_l2 : Tendsto (fun m => b (φ m) * (ℓ (φ m) (jc (φ m)) : ℝ)) atTop (𝓝 (z t)) :=
    tendsto_label_corner_comp hzlim hφtop (r := jc) (hrN := hjcN) (hgj.comp hφtop)
  have h_l3 : Tendsto (fun m => b (φ m) * (ℓ (φ m) (mc (φ m)) : ℝ)) atTop (𝓝 (z ρ)) :=
    tendsto_label_corner_comp hzlim hφtop (r := mc) (hrN := hmcN) hlim_ρ'
  have h_lhs : Tendsto (fun m => b (φ m) * (ℓ (φ m) (ic (φ m)) : ℝ) +
      b (φ m) * (ℓ (φ m) (jc (φ m)) : ℝ) - 2 * (b (φ m) * (ℓ (φ m) (mc (φ m)) : ℝ)))
      atTop (𝓝 (z s + z t - 2 * z ρ)) :=
    (h_l1.add h_l2).sub (h_l3.const_mul 2)
  have h_rhs : Tendsto (fun m => b (φ m) * (d (φ m) (ic (φ m)) (jc (φ m)) : ℝ)) atTop
      (𝓝 (D (s, t))) :=
    tendsto_dist_corner_comp hD hφtop (r := ic) (r' := jc) (hrN := hicN) (hr'N := hjcN)
      (hgi.comp hφtop) (hgj.comp hφtop)
  have hfinal : z s + z t - 2 * z ρ ≤ D (s, t) :=
    le_of_tendsto_of_tendsto h_lhs h_rhs hineq_ev
  rwa [← hzρ] at hfinal

/-- **Cactus bound.** If the time `r` between `s` and `t` is that of an ancestor of `s` or of `t`,
the distance is at least the sum of the labels of `s` and `t` minus twice that of `r`. -/
theorem sub_le_of_intervalMin_eq (h : IsDistanceTableLimit e z D)
    (hz : ∀ s t : I, codingDist e s t = 0 → z s = z t) {s r t : I} (hsr : s ≤ r)
    (hrt : r ≤ t) (hr : e r = intervalMin e s r ∨ e r = intervalMin e r t) :
    z s + z t - 2 * z r ≤ D (s, t) := by
  have hsub := abs_sub_le h s t
  obtain ⟨N, H, ℓ, d, a, b, htab, hN, hapos, ha0, hbpos, hb0, he, hzlim, hD⟩ := h
  rcases hr with hfirst | hsecond
  · rcases eq_or_lt_of_le hsr with hsr_eq | hsr_lt
    · have hneg := neg_le_abs (z s - z t)
      rw [hsr_eq] at hsub hneg ⊢
      linarith
    · exact sub_le_left_case htab hN hapos hbpos he hzlim hD hz hsr_lt hrt hfirst
  · rcases eq_or_lt_of_le hrt with hrt_eq | hrt_lt
    · have hpos := le_abs_self (z s - z t)
      rw [hrt_eq]
      linarith
    · exact sub_le_right_case htab hN hapos hbpos he hzlim hD hz hsr hrt_lt hsecond

private lemma D_eq_zero_of_strict (h : IsDistanceTableLimit e z D)
    {s t : I} (hst : s < t) (hcd : codingDist e s t = 0)
    (hstrict : ∀ r : I, s < r → r < t → e s < e r) : D (s, t) = 0 := by
  have h0nonneg : 0 ≤ e s := contour_nonneg h s
  obtain ⟨N, H, ℓ, d, a, b, htab, hN, hapos, ha0, hbpos, hb0, he, hz, hD⟩ := h
  have hcdm := eq_intervalMin_of_codingDist_eq_zero hcd
  have het : e t = e s := by rw [hcdm.2, hcdm.1]
  have hcorn := exists_zero_corners_strict
    (fun n k hk => (htab n).height_step k hk)
    (fun n i j hij hjN hi hmin => (htab n).dist_eq_zero i j hij hjN hi hmin)
    hN hapos ha0 he hst h0nonneg het hstrict
  let η : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1)
  have hηpos : ∀ m, 0 < η m := fun m => by dsimp [η]; positivity
  have hη0 : Tendsto η atTop (𝓝 0) := by
    simpa [η] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hcorn' : ∀ m : ℕ, ∃ N0 : ℕ, ∀ n ≥ N0, ∃ i j, ∃ hi : i ≤ N n, ∃ hj : j ≤ N n,
      |(gridPoint (N n) i hi : ℝ) - (s : ℝ)| ≤ η m ∧
      |(gridPoint (N n) j hj : ℝ) - (t : ℝ)| ≤ η m ∧ d n i j = 0 :=
    fun m => hcorn (η m) (hηpos m)
  choose N0 hN0 using hcorn'
  let n : ℕ → ℕ := fun m => max (N0 m) m
  have hn_top : Tendsto n atTop atTop :=
    tendsto_atTop_mono (fun m => le_max_right (N0 m) m) tendsto_id
  have hnex : ∀ m, ∃ i j, ∃ hi : i ≤ N (n m), ∃ hj : j ≤ N (n m),
      |(gridPoint (N (n m)) i hi : ℝ) - (s : ℝ)| ≤ η m ∧
      |(gridPoint (N (n m)) j hj : ℝ) - (t : ℝ)| ≤ η m ∧ d (n m) i j = 0 :=
    fun m => hN0 m (n m) (le_max_left _ _)
  choose iseq jseq hi hj hcls_s hcls_t hd0 using hnex
  have hI_lim : Tendsto (fun m => gridPoint (N (n m)) (iseq m) (hi m)) atTop (𝓝 s) := by
    rw [tendsto_subtype_rng]
    have hzero : Tendsto (fun m => |(gridPoint (N (n m)) (iseq m) (hi m) : ℝ) - (s : ℝ)|)
        atTop (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
        (Eventually.of_forall hcls_s) hη0
    have hsub : Tendsto (fun m => (gridPoint (N (n m)) (iseq m) (hi m) : ℝ) - (s : ℝ))
        atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hzero)
    simpa using hsub.add_const (s : ℝ)
  have hJ_lim : Tendsto (fun m => gridPoint (N (n m)) (jseq m) (hj m)) atTop (𝓝 t) := by
    rw [tendsto_subtype_rng]
    have hzero : Tendsto (fun m => |(gridPoint (N (n m)) (jseq m) (hj m) : ℝ) - (t : ℝ)|)
        atTop (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
        (Eventually.of_forall hcls_t) hη0
    have hsub : Tendsto (fun m => (gridPoint (N (n m)) (jseq m) (hj m) : ℝ) - (t : ℝ))
        atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hzero)
    simpa using hsub.add_const (t : ℝ)
  have hD' : Tendsto (fun m => b (n m) • interpolate₂ (N (n m))
      fun i j => (d (n m) i j : ℝ)) atTop (𝓝 D) := hD.comp hn_top
  have hlim : Tendsto (fun m => b (n m) * (d (n m) (iseq m) (jseq m) : ℝ)) atTop
      (𝓝 (D (s, t))) :=
    tendsto_dist_corner (N := fun m => N (n m)) (d := fun m => d (n m))
      (b := fun m => b (n m)) (r := iseq) (r' := jseq) (hrN := hi) (hr'N := hj)
      hD' hI_lim hJ_lim
  have hzero : (fun m => b (n m) * (d (n m) (iseq m) (jseq m) : ℝ)) = fun _ => 0 := by
    funext m
    rw [hd0 m, Nat.cast_zero, mul_zero]
  rw [hzero] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- Two times of the same point of the tree are at distance `0`, when no point of the tree is
visited infinitely often. -/
theorem eq_zero_of_codingDist_eq_zero (h : IsDistanceTableLimit e z D)
    (hfin : ∀ s t : I, s < t → codingDist e s t = 0 →
      {r | s < r ∧ r < t ∧ e r = e s}.Finite)
    {s t : I} (hst : codingDist e s t = 0) : D (s, t) = 0 := by
  have hP := isPseudoDist h
  have key : ∀ k : ℕ, ∀ s t : I, ∀ (hst : s < t) (hcd : codingDist e s t = 0),
      (hfin s t hst hcd).toFinset.card = k → D (s, t) = 0 := by
    intro k
    refine Nat.strong_induction_on k ?_
    intro k ih s t hst hcd hcard
    have hcdm := eq_intervalMin_of_codingDist_eq_zero hcd
    have hle_on : ∀ r ∈ Set.uIcc s t, e s ≤ e r := by
      intro r hr
      rw [hcdm.1]
      exact intervalMin_le e s t hr
    by_cases hSne : (hfin s t hst hcd).toFinset.Nonempty
    · obtain ⟨r, hrS⟩ := hSne
      have hr : s < r ∧ r < t ∧ e r = e s :=
        (hfin s t hst hcd).mem_toFinset.mp hrS
      have hsr : s < r := hr.1
      have hrt : r < t := hr.2.1
      have her : e r = e s := hr.2.2
      have hmin_sr : intervalMin e s r = e s := by
        have hle : intervalMin e s r ≤ e s := intervalMin_le_left e s r
        have hge : e s ≤ intervalMin e s r := by
          rw [hcdm.1]
          refine le_intervalMin e s r ?_
          intro x hx
          have hx2 : x ∈ Set.Icc s r := by
            have h := hx
            rw [Set.uIcc_of_le hsr.le] at h
            exact h
          exact intervalMin_le e s t
            (by rw [Set.uIcc_of_le hst.le]; exact ⟨hx2.1, hx2.2.trans hrt.le⟩)
        exact le_antisymm hle hge
      have hcd_sr : codingDist e s r = 0 := by
        dsimp [codingDist]
        rw [her, hmin_sr]
        ring
      have het_eq : e t = e r := by
        calc e t = intervalMin e s t := hcdm.2
          _ = e s := hcdm.1.symm
          _ = e r := her.symm
      have hmin_rt : intervalMin e r t = e r := by
        have hle : intervalMin e r t ≤ e r := intervalMin_le_left e r t
        have hge : e r ≤ intervalMin e r t := by
          have hle_rt : intervalMin e s t ≤ intervalMin e r t := by
            refine le_intervalMin e r t ?_
            intro x hx
            have hx2 : x ∈ Set.Icc r t := by
              have h := hx
              rw [Set.uIcc_of_le hrt.le] at h
              exact h
            exact intervalMin_le e s t
              (by rw [Set.uIcc_of_le hst.le]; exact ⟨hsr.le.trans hx2.1, hx2.2⟩)
          rw [her, hcdm.1]
          exact hle_rt
        exact le_antisymm hle hge
      have hcd_rt : codingDist e r t = 0 := by
        dsimp [codingDist]
        rw [hmin_rt, het_eq, her]
        ring
      have hr_mem : r ∈ (hfin s t hst hcd).toFinset := hrS
      have hsub_sr : (hfin s r hsr hcd_sr).toFinset ⊆ (hfin s t hst hcd).toFinset := by
        intro x hx
        have hxmem := (hfin s r hsr hcd_sr).mem_toFinset.mp hx
        exact (hfin s t hst hcd).mem_toFinset.mpr
          ⟨hxmem.1, lt_trans hxmem.2.1 hrt, hxmem.2.2⟩
      have hr_not_sr : r ∉ (hfin s r hsr hcd_sr).toFinset := by
        intro hx
        have hxmem := (hfin s r hsr hcd_sr).mem_toFinset.mp hx
        exact lt_irrefl _ hxmem.2.1
      have hssub_sr : (hfin s r hsr hcd_sr).toFinset ⊂ (hfin s t hst hcd).toFinset :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hsub_sr, fun heq => hr_not_sr (heq ▸ hr_mem)⟩
      have hcard_sr : (hfin s r hsr hcd_sr).toFinset.card < k := by
        rw [← hcard]
        exact Finset.card_lt_card hssub_sr
      have hD_sr : D (s, r) = 0 := ih _ hcard_sr s r hsr hcd_sr rfl
      have hsub_rt : (hfin r t hrt hcd_rt).toFinset ⊆ (hfin s t hst hcd).toFinset := by
        intro x hx
        have hxmem := (hfin r t hrt hcd_rt).mem_toFinset.mp hx
        exact (hfin s t hst hcd).mem_toFinset.mpr
          ⟨lt_trans hsr hxmem.1, hxmem.2.1, by rw [hxmem.2.2, her]⟩
      have hr_not_rt : r ∉ (hfin r t hrt hcd_rt).toFinset := by
        intro hx
        have hxmem := (hfin r t hrt hcd_rt).mem_toFinset.mp hx
        exact lt_irrefl _ hxmem.1
      have hssub_rt : (hfin r t hrt hcd_rt).toFinset ⊂ (hfin s t hst hcd).toFinset :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hsub_rt, fun heq => hr_not_rt (heq ▸ hr_mem)⟩
      have hcard_rt : (hfin r t hrt hcd_rt).toFinset.card < k := by
        rw [← hcard]
        exact Finset.card_lt_card hssub_rt
      have hD_rt : D (r, t) = 0 := ih _ hcard_rt r t hrt hcd_rt rfl
      have htri := hP.triangle s r t
      rw [hD_sr, hD_rt] at htri
      linarith [htri, isPseudoDist_nonneg hP s t]
    · have hstrict : ∀ r : I, s < r → r < t → e s < e r := by
        intro r hsr hrt
        have hle := hle_on r (by rw [Set.uIcc_of_le hst.le]; exact ⟨hsr.le, hrt.le⟩)
        have hne : e r ≠ e s := by
          intro heq
          have hmem : r ∈ (hfin s t hst hcd).toFinset :=
            (hfin s t hst hcd).mem_toFinset.mpr ⟨hsr, hrt, heq⟩
          exact hSne ⟨r, hmem⟩
        exact lt_of_le_of_ne hle (Ne.symm hne)
      exact D_eq_zero_of_strict h hst hcd hstrict
  rcases lt_trichotomy s t with hlt | heq | hgt
  · exact key _ s t hlt hst rfl
  · rw [heq]
    exact hP.self t
  · have hcd' : codingDist e t s = 0 := by
      rw [codingDist_comm]
      exact hst
    have hDts : D (t, s) = 0 := key _ t s hgt hcd' rfl
    rw [hP.symm s t]
    exact hDts

end BrownianMap.IsDistanceTableLimit

/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Probability.Kolmogorov

/-!
# Grid-affine increment moment bounds

If a random continuous function on `[0, 1]` is affine on each interval of the uniform grid
of mesh `1 / N`, then increment moment bounds at the grid points extend to all points with
a constant independent of `N`.
-/

@[expose] public section

open MeasureTheory Filter
open scoped unitInterval ENNReal NNReal

namespace BrownianMap

/-- The function `f` is affine on each interval `[i / N, (i + 1) / N]`. -/
def IsGridAffine (N : ℕ) (f : C(I, ℝ)) : Prop :=
  ∀ i < N, ∀ a b s : I, N * (a : ℝ) = i → N * (b : ℝ) = i + 1 → a ≤ s → s ≤ b →
    f s = f a + N * ((s : ℝ) - a) * (f b - f a)

private noncomputable def gridConst (p : ℝ) : ℝ≥0 := (3 : ℝ≥0) ^ (p + 1)

private noncomputable def gridPt (N : ℕ) (hN : 0 < N) (i : ℕ) (hi : i ≤ N) : I :=
  ⟨(i : ℝ) / N, by
    constructor
    · exact div_nonneg (Nat.cast_nonneg i) (Nat.cast_nonneg N)
    · rw [div_le_one (by exact_mod_cast hN)]
      exact_mod_cast hi⟩

private lemma gridPt_coe (N : ℕ) (hN : 0 < N) (i : ℕ) (hi : i ≤ N) :
    (gridPt N hN i hi : ℝ) = (i : ℝ) / N := rfl

private lemma mul_gridPt_coe (N : ℕ) (hN : 0 < N) (i : ℕ) (hi : i ≤ N) :
    (N : ℝ) * (gridPt N hN i hi : ℝ) = (i : ℝ) := by
  rw [gridPt_coe]
  have hNreal : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp [hNreal]

private lemma gridPt_le_gridPt {N : ℕ} (hN : 0 < N) {i j : ℕ} (hi : i ≤ N) (hj : j ≤ N)
    (hij : i ≤ j) : gridPt N hN i hi ≤ gridPt N hN j hj := by
  change (i : ℝ) / N ≤ (j : ℝ) / N
  exact div_le_div_of_nonneg_right (by exact_mod_cast hij) (Nat.cast_nonneg N)

private lemma floor_gridPt_le_self {N : ℕ} (hN : 0 < N) (t : I) :
    gridPt N hN ⌊(N : ℝ) * (t : ℝ)⌋₊
      (Nat.floor_le_of_le (by
        simpa using mul_le_mul_of_nonneg_left (unitInterval.le_one t)
          (Nat.cast_nonneg N))) ≤ t := by
  change ((⌊(N : ℝ) * (t : ℝ)⌋₊ : ℝ) / N) ≤ (t : ℝ)
  rw [div_le_iff₀ (by exact_mod_cast hN)]
  have h := Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) (unitInterval.nonneg t))
  simpa [mul_comm] using h

private lemma le_gridPt_succ_of_floor {N : ℕ} (hN : 0 < N) (t : I)
    (hi : ⌊(N : ℝ) * (t : ℝ)⌋₊ + 1 ≤ N) :
    t ≤ gridPt N hN (⌊(N : ℝ) * (t : ℝ)⌋₊ + 1) hi := by
  change (t : ℝ) ≤ (((⌊(N : ℝ) * (t : ℝ)⌋₊ + 1 : ℕ) : ℝ) / N)
  have hlt : (N : ℝ) * (t : ℝ) < ((⌊(N : ℝ) * (t : ℝ)⌋₊ + 1 : ℕ) : ℝ) := by
    simpa using Nat.lt_floor_add_one ((N : ℝ) * (t : ℝ))
  rw [le_div_iff₀ (by exact_mod_cast hN)]
  simpa [mul_comm] using hlt.le

private lemma sub_eq_inv_of_grid {N : ℕ} (hN : 0 < N) {i : ℕ} {a b : I}
    (ha : (N : ℝ) * (a : ℝ) = i) (hb : (N : ℝ) * (b : ℝ) = i + 1) :
    (b : ℝ) - (a : ℝ) = (N : ℝ)⁻¹ := by
  have hNreal : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hsub : (N : ℝ) * ((b : ℝ) - (a : ℝ)) = 1 := by
    rw [mul_sub, hb, ha]
    norm_num
  calc (b : ℝ) - (a : ℝ)
      = ((N : ℝ) * ((b : ℝ) - (a : ℝ))) / (N : ℝ) := by field_simp [hNreal]
    _ = 1 / (N : ℝ) := by rw [hsub]
    _ = (N : ℝ)⁻¹ := one_div _

private lemma edist_eq_inv_of_grid {N : ℕ} (hN : 0 < N) {i : ℕ} {a b : I}
    (ha : (N : ℝ) * (a : ℝ) = i) (hb : (N : ℝ) * (b : ℝ) = i + 1) :
    edist a b = ENNReal.ofReal ((N : ℝ)⁻¹) := by
  have hba : (b : ℝ) - (a : ℝ) = (N : ℝ)⁻¹ := sub_eq_inv_of_grid hN ha hb
  have hab : (a : ℝ) ≤ (b : ℝ) := by
    rw [← sub_nonneg, hba]
    positivity
  rw [edist_dist, Subtype.dist_eq, Real.dist_eq,
    abs_of_nonpos (sub_nonpos.mpr hab), show -((a : ℝ) - (b : ℝ)) = (b : ℝ) - (a : ℝ) by ring,
    hba]

private lemma edist_le_of_mem_Icc {s u x y : I} (hsx : s ≤ x) (hxy : x ≤ y) (hyu : y ≤ u) :
    edist x y ≤ edist s u := by
  rw [edist_dist, edist_dist, Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
  apply ENNReal.ofReal_le_ofReal
  have hsx' : (s : ℝ) ≤ (x : ℝ) := hsx
  have hxy' : (x : ℝ) ≤ (y : ℝ) := hxy
  have hyu' : (y : ℝ) ≤ (u : ℝ) := hyu
  have hsu' : (s : ℝ) ≤ (u : ℝ) := hsx'.trans (hxy'.trans hyu')
  rw [abs_of_nonpos (sub_nonpos.mpr hxy'), abs_of_nonpos (sub_nonpos.mpr hsu')]
  linarith

private lemma grid_affine_sub {N : ℕ} {f : C(I, ℝ)} {i : ℕ} {a b s u : I}
    (haff : IsGridAffine N f) (hi : i < N)
    (ha : N * (a : ℝ) = i) (hb : N * (b : ℝ) = i + 1)
    (has : a ≤ s) (hsb : s ≤ b) (hau : a ≤ u) (hub : u ≤ b) :
    f s - f u = (N : ℝ) * ((s : ℝ) - (u : ℝ)) * (f b - f a) := by
  rw [haff i hi a b s ha hb has hsb, haff i hi a b u ha hb hau hub]
  ring

private lemma edist_grid_affine {N : ℕ} {f : C(I, ℝ)} {i : ℕ} {a b s u : I}
    (haff : IsGridAffine N f) (hi : i < N)
    (ha : N * (a : ℝ) = i) (hb : N * (b : ℝ) = i + 1)
    (has : a ≤ s) (hsb : s ≤ b) (hau : a ≤ u) (hub : u ≤ b) :
    edist (f s) (f u) =
      ENNReal.ofReal ((N : ℝ) * |(s : ℝ) - (u : ℝ)|) * edist (f a) (f b) := by
  have hsub : f s - f u = (N : ℝ) * ((s : ℝ) - (u : ℝ)) * (f b - f a) :=
    grid_affine_sub haff hi ha hb has hsb hau hub
  have hdist : dist (f s) (f u) = ((N : ℝ) * |(s : ℝ) - (u : ℝ)|) * |f b - f a| := by
    rw [Real.dist_eq, hsub, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg N)]
  rw [edist_dist, edist_dist, hdist, Real.dist_eq, abs_sub_comm (f a) (f b)]
  exact ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg N) (abs_nonneg _))

private lemma measurable_edist_eval_rpow (x y : I) (p : ℝ) :
    Measurable fun f : C(I, ℝ) => edist (f x) (f y) ^ p := by
  have hcont : Continuous fun f : C(I, ℝ) => edist (f x) (f y) :=
    continuous_edist.comp ((continuous_eval_const x).prodMk (continuous_eval_const y))
  exact (ENNReal.continuous_rpow_const.comp hcont).measurable

private lemma add_add_add_rpow_le {p : ℝ} (hp : 0 < p) (x y z : ℝ≥0∞) :
    (x + y + z) ^ p ≤ (3 : ℝ≥0∞) ^ p * (x ^ p + y ^ p + z ^ p) := by
  let m := max (max x y) z
  have hx : x ≤ m := (le_max_left x y).trans (le_max_left (max x y) z)
  have hy : y ≤ m := (le_max_right x y).trans (le_max_left (max x y) z)
  have hz : z ≤ m := le_max_right (max x y) z
  have hsum : x + y + z ≤ (3 : ℝ≥0∞) * m := by
    calc x + y + z ≤ m + m + m := add_le_add (add_le_add hx hy) hz
      _ = 3 * m := by
        rw [show (3 : ℝ≥0∞) = 1 + 1 + 1 by norm_num]
        simp [add_mul]
  have hm : m ^ p ≤ x ^ p + y ^ p + z ^ p := by
    have hm_eq : m ^ p = max (max (x ^ p) (y ^ p)) (z ^ p) := by
      rw [show m = max (max x y) z from rfl, ENNReal.max_rpow hp.le,
        ENNReal.max_rpow hp.le]
    rw [hm_eq]
    refine max_le (max_le ?_ ?_) ?_
    · calc x ^ p ≤ x ^ p + y ^ p := le_add_of_nonneg_right zero_le
        _ ≤ x ^ p + y ^ p + z ^ p := le_add_of_nonneg_right zero_le
    · calc y ^ p ≤ x ^ p + y ^ p := le_add_of_nonneg_left zero_le
        _ ≤ x ^ p + y ^ p + z ^ p := le_add_of_nonneg_right zero_le
    · exact le_add_of_nonneg_left zero_le
  have hstep1 : (x + y + z) ^ p ≤ ((3 : ℝ≥0∞) * m) ^ p :=
    ENNReal.rpow_le_rpow hsum hp.le
  have hstep2 : ((3 : ℝ≥0∞) * m) ^ p = (3 : ℝ≥0∞) ^ p * m ^ p :=
    ENNReal.mul_rpow_of_nonneg _ _ hp.le
  exact hstep1.trans (hstep2.le.trans (mul_le_mul_right hm ((3 : ℝ≥0∞) ^ p)))

private lemma lintegral_edist_le_of_same_cell {p q : ℝ} (hq : 0 < q) (hqp : q ≤ p)
    {N : ℕ} (hN : 1 ≤ N) {P : Measure C(I, ℝ)} {M : ℝ≥0} {i : ℕ} (hi : i < N)
    {a b s u : I} (ha : N * (a : ℝ) = i) (hb : N * (b : ℝ) = i + 1)
    (has : a ≤ s) (hsb : s ≤ b) (hau : a ≤ u) (hub : u ≤ b)
    (haff : ∀ᵐ f ∂P, IsGridAffine N f)
    (hint : ∫⁻ f, edist (f a) (f b) ^ p ∂P ≤ M * edist a b ^ q) :
    ∫⁻ f, edist (f s) (f u) ^ p ∂P ≤ M * edist s u ^ q := by
  have hNpos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one hN
  have hp : 0 < p := lt_of_lt_of_le hq hqp
  have hNreal : (N : ℝ) ≠ 0 := by exact_mod_cast hNpos.ne'
  let d : ℝ := |(s : ℝ) - (u : ℝ)|
  let A : ℝ≥0∞ := ENNReal.ofReal ((N : ℝ) * d)
  have hpoint : ∀ᵐ f ∂P, edist (f s) (f u) ^ p = A ^ p * edist (f a) (f b) ^ p := by
    filter_upwards [haff] with f hf
    rw [edist_grid_affine hf hi ha hb has hsb hau hub, ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  have hAf : A ^ p ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top
  have hd_le : d ≤ (N : ℝ)⁻¹ := by
    have hba : (b : ℝ) - (a : ℝ) = (N : ℝ)⁻¹ := sub_eq_inv_of_grid hNpos ha hb
    have h1 : (s : ℝ) - (u : ℝ) ≤ (b : ℝ) - (a : ℝ) := by
      have : (s : ℝ) ≤ (b : ℝ) := hsb
      have : (a : ℝ) ≤ (u : ℝ) := hau
      linarith
    have h2 : (u : ℝ) - (s : ℝ) ≤ (b : ℝ) - (a : ℝ) := by
      have : (u : ℝ) ≤ (b : ℝ) := hub
      have : (a : ℝ) ≤ (s : ℝ) := has
      linarith
    exact abs_sub_le_iff.mpr ⟨h1.trans hba.le, h2.trans hba.le⟩
  have hNd_le : (N : ℝ) * d ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hd_le (Nat.cast_nonneg N)
    rwa [show (N : ℝ) * (N : ℝ)⁻¹ = 1 by exact mul_inv_cancel₀ hNreal] at this
  have hinner : A ^ p * edist a b ^ q ≤ edist s u ^ q := by
    rw [edist_eq_inv_of_grid hNpos ha hb]
    have hA_le_one : A ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hNd_le
    have hA_pow : A ^ p ≤ A ^ q :=
      ENNReal.rpow_le_rpow_of_exponent_ge hA_le_one hqp
    have hed : edist s u = ENNReal.ofReal d := by
      rw [edist_dist, Subtype.dist_eq, Real.dist_eq]
    calc
      A ^ p * ENNReal.ofReal ((N : ℝ)⁻¹) ^ q
          ≤ A ^ q * ENNReal.ofReal ((N : ℝ)⁻¹) ^ q := mul_le_mul_left hA_pow _
      _ = (A * ENNReal.ofReal ((N : ℝ)⁻¹)) ^ q := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le]
      _ = (ENNReal.ofReal d) ^ q := by
        change (ENNReal.ofReal ((N : ℝ) * d) * ENNReal.ofReal ((N : ℝ)⁻¹)) ^ q = _
        rw [← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg N) (abs_nonneg _))]
        have hcancel : ((N : ℝ) * d) * (N : ℝ)⁻¹ = d := by
          calc ((N : ℝ) * d) * (N : ℝ)⁻¹ = d * ((N : ℝ) * (N : ℝ)⁻¹) := by ring
            _ = d := by rw [mul_inv_cancel₀ hNreal, mul_one]
        rw [hcancel]
      _ = edist s u ^ q := by rw [hed]
  calc
    ∫⁻ f, edist (f s) (f u) ^ p ∂P
        = A ^ p * ∫⁻ f, edist (f a) (f b) ^ p ∂P := by
          rw [lintegral_congr_ae hpoint]
          exact lintegral_const_mul' _ _ hAf
    _ ≤ A ^ p * (M * edist a b ^ q) := by gcongr
    _ = M * (A ^ p * edist a b ^ q) := by ac_rfl
    _ ≤ M * edist s u ^ q := by gcongr

private lemma lintegral_edist_le_of_le_grid {p q : ℝ} (hq : 0 < q) (hqp : q ≤ p)
    {N : ℕ} (hN : 1 ≤ N) {P : Measure C(I, ℝ)} {M : ℝ≥0}
    (haff : ∀ᵐ f ∂P, IsGridAffine N f)
    (hint : ∀ a b : I, (∃ i : ℕ, N * (a : ℝ) = i) → (∃ j : ℕ, N * (b : ℝ) = j) →
      ∫⁻ f, edist (f a) (f b) ^ p ∂P ≤ M * edist a b ^ q)
    {s u : I} (hsu : s ≤ u) :
    ∫⁻ f, edist (f s) (f u) ^ p ∂P ≤
      (gridConst p : ℝ≥0∞) * M * edist s u ^ q := by
  have hNpos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one hN
  have hp : 0 < p := lt_of_lt_of_le hq hqp
  have hNreal : (N : ℝ) ≠ 0 := by exact_mod_cast hNpos.ne'
  have hC1 : (1 : ℝ≥0∞) ≤ (gridConst p : ℝ≥0∞) := by
    have h1 : (1 : ℝ≥0) ≤ gridConst p := by
      unfold gridConst
      exact NNReal.one_le_rpow (by norm_num) (by linarith : (0 : ℝ) ≤ p + 1)
    exact ENNReal.coe_le_coe.mpr h1
  by_cases hsu_eq : s = u
  · subst hsu_eq
    simp [ENNReal.zero_rpow_of_pos hp, ENNReal.zero_rpow_of_pos hq]
  have hsu_lt : s < u := lt_of_le_of_ne hsu hsu_eq
  let i : ℕ := ⌊(N : ℝ) * (s : ℝ)⌋₊
  let j : ℕ := ⌊(N : ℝ) * (u : ℝ)⌋₊
  have hfloor_s : ⌊(N : ℝ) * (s : ℝ)⌋₊ = i := rfl
  have hfloor_u : ⌊(N : ℝ) * (u : ℝ)⌋₊ = j := rfl
  have hNs_nonneg : 0 ≤ (N : ℝ) * (s : ℝ) :=
    mul_nonneg (Nat.cast_nonneg N) (unitInterval.nonneg s)
  have hNu_nonneg : 0 ≤ (N : ℝ) * (u : ℝ) :=
    mul_nonneg (Nat.cast_nonneg N) (unitInterval.nonneg u)
  have hi_le_N : i ≤ N := by
    apply Nat.floor_le_of_le
    simpa using mul_le_mul_of_nonneg_left (unitInterval.le_one s) (Nat.cast_nonneg N)
  have hj_le_N : j ≤ N := by
    apply Nat.floor_le_of_le
    simpa using mul_le_mul_of_nonneg_left (unitInterval.le_one u) (Nat.cast_nonneg N)
  have hgrid_le_s : gridPt N hNpos i hi_le_N ≤ s := by
    simpa [hfloor_s] using floor_gridPt_le_self hNpos s
  have hgrid_le_u : gridPt N hNpos j hj_le_N ≤ u := by
    simpa [hfloor_u] using floor_gridPt_le_self hNpos u
  have hs_lt_one : (s : ℝ) < 1 := lt_of_lt_of_le hsu_lt (unitInterval.le_one u)
  have hNs_lt_N : (N : ℝ) * (s : ℝ) < (N : ℝ) := by
    simpa using mul_lt_mul_of_pos_left hs_lt_one (show (0 : ℝ) < N by exact_mod_cast hNpos)
  have hi_lt_N : i < N := by
    rw [show i = ⌊(N : ℝ) * (s : ℝ)⌋₊ from hfloor_s.symm]
    exact (Nat.floor_lt' hNpos.ne').2 hNs_lt_N
  have hi1_le_N : i + 1 ≤ N := Nat.succ_le_of_lt hi_lt_N
  have hij_le : i ≤ j := by
    change ⌊(N : ℝ) * (s : ℝ)⌋₊ ≤ ⌊(N : ℝ) * (u : ℝ)⌋₊
    exact Nat.floor_mono (mul_le_mul_of_nonneg_left hsu (Nat.cast_nonneg N))
  rcases lt_or_eq_of_le hij_le with hij_lt | hij_eq
  · let A1 : I := gridPt N hNpos (i + 1) hi1_le_N
    let B0 : I := gridPt N hNpos j hj_le_N
    have hA1_mul : N * (A1 : ℝ) = i + 1 := by
      simpa [A1] using mul_gridPt_coe N hNpos (i + 1) hi1_le_N
    have hB0_mul : N * (B0 : ℝ) = j := by
      simpa [B0] using mul_gridPt_coe N hNpos j hj_le_N
    have hs_le_A1 : s ≤ A1 := by
      simpa [A1, hfloor_s] using le_gridPt_succ_of_floor hNpos s hi1_le_N
    have hA1_le_B0 : A1 ≤ B0 :=
      gridPt_le_gridPt hNpos hi1_le_N hj_le_N (Nat.succ_le_of_lt hij_lt)
    have hB0_le_u : B0 ≤ u := by simpa [B0] using hgrid_le_u
    have hgrid_le_A1 : gridPt N hNpos i hi_le_N ≤ A1 :=
      gridPt_le_gridPt hNpos hi_le_N hi1_le_N (Nat.le_succ i)
    have hI1a : ∫⁻ f, edist (f s) (f A1) ^ p ∂P ≤ M * edist s A1 ^ q :=
      lintegral_edist_le_of_same_cell hq hqp hN hi_lt_N
        (by simpa [gridPt] using mul_gridPt_coe N hNpos i hi_le_N)
        (by simpa [A1] using hA1_mul)
        hgrid_le_s hs_le_A1 hgrid_le_A1 le_rfl haff
        (hint (gridPt N hNpos i hi_le_N) A1
          ⟨i, by simpa [gridPt] using mul_gridPt_coe N hNpos i hi_le_N⟩
          ⟨i + 1, by simpa [A1] using hA1_mul⟩)
    have hI1 : ∫⁻ f, edist (f s) (f A1) ^ p ∂P ≤ M * edist s u ^ q := by
      have hdist : edist s A1 ^ q ≤ edist s u ^ q :=
        ENNReal.rpow_le_rpow
          (edist_le_of_mem_Icc le_rfl hs_le_A1 (hA1_le_B0.trans hB0_le_u)) hq.le
      exact hI1a.trans (by gcongr)
    have hI2a : ∫⁻ f, edist (f A1) (f B0) ^ p ∂P ≤ M * edist A1 B0 ^ q :=
      hint A1 B0 ⟨i + 1, by simpa [A1] using hA1_mul⟩ ⟨j, by simpa [B0] using hB0_mul⟩
    have hI2 : ∫⁻ f, edist (f A1) (f B0) ^ p ∂P ≤ M * edist s u ^ q := by
      have hdist : edist A1 B0 ^ q ≤ edist s u ^ q :=
        ENNReal.rpow_le_rpow (edist_le_of_mem_Icc hs_le_A1 hA1_le_B0 hB0_le_u) hq.le
      exact hI2a.trans (by gcongr)
    have hI3 : ∫⁻ f, edist (f B0) (f u) ^ p ∂P ≤ M * edist s u ^ q := by
      by_cases hjN : j < N
      · let B1 : I := gridPt N hNpos (j + 1) (Nat.succ_le_of_lt hjN)
        have hB1_mul : N * (B1 : ℝ) = j + 1 := by
          simpa [B1] using mul_gridPt_coe N hNpos (j + 1) (Nat.succ_le_of_lt hjN)
        have hu_le_B1 : u ≤ B1 := by
          simpa [B1, hfloor_u] using le_gridPt_succ_of_floor hNpos u (Nat.succ_le_of_lt hjN)
        have hB0_le_B1 : B0 ≤ B1 :=
          gridPt_le_gridPt hNpos hj_le_N (Nat.succ_le_of_lt hjN) (Nat.le_succ j)
        have hI3a : ∫⁻ f, edist (f B0) (f u) ^ p ∂P ≤ M * edist B0 u ^ q :=
          lintegral_edist_le_of_same_cell hq hqp hN hjN
            (by simpa [B0] using hB0_mul)
            (by simpa [B1] using hB1_mul)
            le_rfl hB0_le_B1 hB0_le_u hu_le_B1 haff
            (hint B0 B1 ⟨j, by simpa [B0] using hB0_mul⟩
              ⟨j + 1, by simpa [B1] using hB1_mul⟩)
        have hdist : edist B0 u ^ q ≤ edist s u ^ q :=
          ENNReal.rpow_le_rpow
            (edist_le_of_mem_Icc (hs_le_A1.trans hA1_le_B0) hB0_le_u le_rfl) hq.le
        exact hI3a.trans (by gcongr)
      · have hjN_eq : j = N := le_antisymm hj_le_N (le_of_not_gt hjN)
        have hNu_eq : (N : ℝ) * (u : ℝ) = (N : ℝ) := by
          apply le_antisymm
          · simpa using mul_le_mul_of_nonneg_left (unitInterval.le_one u) (Nat.cast_nonneg N)
          · have h := Nat.floor_le hNu_nonneg
            rw [hfloor_u, hjN_eq] at h
            exact h
        have hu_eq_one : (u : ℝ) = 1 := by
          have h1 : (N : ℝ) * (u : ℝ) = (N : ℝ) * 1 := by simpa using hNu_eq
          exact mul_left_cancel₀ hNreal h1
        have hB0_eq_u : B0 = u := by
          apply Subtype.ext
          change (gridPt N hNpos j hj_le_N : ℝ) = (u : ℝ)
          rw [gridPt_coe, hjN_eq, div_self hNreal, hu_eq_one]
        have hzero : ∫⁻ f, edist (f B0) (f u) ^ p ∂P = 0 := by
          simp [hB0_eq_u, ENNReal.zero_rpow_of_pos hp]
        rw [hzero]
        exact zero_le
    have htri : ∀ᵐ f ∂P, edist (f s) (f u) ≤
        edist (f s) (f A1) + edist (f A1) (f B0) + edist (f B0) (f u) := by
      filter_upwards with f
      calc edist (f s) (f u) ≤ edist (f s) (f A1) + edist (f A1) (f u) :=
            edist_triangle _ _ _
        _ ≤ edist (f s) (f A1) + (edist (f A1) (f B0) + edist (f B0) (f u)) :=
            add_le_add (le_refl _) (edist_triangle (f A1) (f B0) (f u))
        _ = edist (f s) (f A1) + edist (f A1) (f B0) + edist (f B0) (f u) := by
            rw [add_assoc]
    have hpoint : ∀ᵐ f ∂P, edist (f s) (f u) ^ p ≤
        (3 : ℝ≥0∞) ^ p * (edist (f s) (f A1) ^ p + edist (f A1) (f B0) ^ p +
          edist (f B0) (f u) ^ p) := by
      filter_upwards [htri] with f hf
      exact (ENNReal.rpow_le_rpow hf hp.le).trans (add_add_add_rpow_le hp _ _ _)
    have hmeasA : Measurable fun f : C(I, ℝ) => edist (f s) (f A1) ^ p :=
      measurable_edist_eval_rpow s A1 p
    have hmeasC : Measurable fun f : C(I, ℝ) => edist (f B0) (f u) ^ p :=
      measurable_edist_eval_rpow B0 u p
    have hsplit1 : ∫⁻ f, (edist (f s) (f A1) ^ p + edist (f A1) (f B0) ^ p) ∂P =
        ∫⁻ f, edist (f s) (f A1) ^ p ∂P + ∫⁻ f, edist (f A1) (f B0) ^ p ∂P :=
      lintegral_add_left hmeasA _
    have hsplit2 : ∫⁻ f, (edist (f s) (f A1) ^ p + edist (f A1) (f B0) ^ p +
          edist (f B0) (f u) ^ p) ∂P =
        ∫⁻ f, edist (f s) (f A1) ^ p ∂P + ∫⁻ f, edist (f A1) (f B0) ^ p ∂P +
          ∫⁻ f, edist (f B0) (f u) ^ p ∂P := by
      rw [lintegral_add_right _ hmeasC, hsplit1]
    have hconst_finite : (3 : ℝ≥0∞) ^ p ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg hp.le (by norm_num)
    have hsum_le : ∫⁻ f, (edist (f s) (f A1) ^ p + edist (f A1) (f B0) ^ p +
          edist (f B0) (f u) ^ p) ∂P ≤
        (3 : ℝ≥0∞) * (M * edist s u ^ q) := by
      rw [hsplit2]
      calc
        ∫⁻ f, edist (f s) (f A1) ^ p ∂P + ∫⁻ f, edist (f A1) (f B0) ^ p ∂P +
            ∫⁻ f, edist (f B0) (f u) ^ p ∂P
            ≤ (M * edist s u ^ q) + (M * edist s u ^ q) + (M * edist s u ^ q) :=
              add_le_add (add_le_add hI1 hI2) hI3
        _ = (3 : ℝ≥0∞) * (M * edist s u ^ q) := by
          rw [show (3 : ℝ≥0∞) = 1 + 1 + 1 by norm_num]
          simp [add_mul]
    have hC : (gridConst p : ℝ≥0∞) = (3 : ℝ≥0∞) ^ (p + 1) := by
      unfold gridConst
      rw [ENNReal.coe_rpow_of_nonneg _ (by positivity : (0 : ℝ) ≤ p + 1)]
      norm_num
    have hpow_succ : (3 : ℝ≥0∞) ^ (p + 1) = (3 : ℝ≥0∞) ^ p * 3 := by
      rw [ENNReal.rpow_add_of_nonneg p 1 hp.le zero_le_one, ENNReal.rpow_one]
    calc
      ∫⁻ f, edist (f s) (f u) ^ p ∂P
          ≤ ∫⁻ f, (3 : ℝ≥0∞) ^ p * (edist (f s) (f A1) ^ p +
              edist (f A1) (f B0) ^ p + edist (f B0) (f u) ^ p) ∂P :=
            lintegral_mono_ae hpoint
      _ = (3 : ℝ≥0∞) ^ p * ∫⁻ f, (edist (f s) (f A1) ^ p +
              edist (f A1) (f B0) ^ p + edist (f B0) (f u) ^ p) ∂P := by
            rw [lintegral_const_mul' _ _ hconst_finite]
      _ ≤ (3 : ℝ≥0∞) ^ p * ((3 : ℝ≥0∞) * (M * edist s u ^ q)) :=
            mul_le_mul_right hsum_le ((3 : ℝ≥0∞) ^ p)
      _ = ((3 : ℝ≥0∞) ^ p * 3) * (M * edist s u ^ q) := by ac_rfl
      _ = (3 : ℝ≥0∞) ^ (p + 1) * (M * edist s u ^ q) := by rw [hpow_succ]
      _ = (gridConst p : ℝ≥0∞) * M * edist s u ^ q := by
            rw [← mul_assoc, ← hC]
  · have hsb : s ≤ gridPt N hNpos (i + 1) hi1_le_N := by
      simpa [hfloor_s] using le_gridPt_succ_of_floor hNpos s hi1_le_N
    have hfloor_u_eq_i : ⌊(N : ℝ) * (u : ℝ)⌋₊ = i := by
      rw [hfloor_u]
      exact hij_eq.symm
    have hsucc_u : ⌊(N : ℝ) * (u : ℝ)⌋₊ + 1 ≤ N := by
      rw [hfloor_u_eq_i]
      exact hi1_le_N
    have hub : u ≤ gridPt N hNpos (i + 1) hi1_le_N := by
      simpa [hfloor_u_eq_i] using le_gridPt_succ_of_floor hNpos u hsucc_u
    have hcell : ∫⁻ f, edist (f s) (f u) ^ p ∂P ≤ M * edist s u ^ q :=
      lintegral_edist_le_of_same_cell hq hqp hN hi_lt_N
        (by simpa [gridPt] using mul_gridPt_coe N hNpos i hi_le_N)
        (by simpa using mul_gridPt_coe N hNpos (i + 1) hi1_le_N)
        hgrid_le_s hsb (hgrid_le_s.trans hsu) hub haff
        (hint (gridPt N hNpos i hi_le_N) (gridPt N hNpos (i + 1) hi1_le_N)
          ⟨i, by simpa [gridPt] using mul_gridPt_coe N hNpos i hi_le_N⟩
          ⟨i + 1, by simpa using mul_gridPt_coe N hNpos (i + 1) hi1_le_N⟩)
    calc
      ∫⁻ f, edist (f s) (f u) ^ p ∂P ≤ M * edist s u ^ q := hcell
      _ = 1 * (M * edist s u ^ q) := (one_mul _).symm
      _ ≤ (gridConst p : ℝ≥0∞) * (M * edist s u ^ q) := by gcongr
      _ = (gridConst p : ℝ≥0∞) * M * edist s u ^ q := by rw [mul_assoc]

/-- Moment bounds for the increments of a random function that is affine between the points
`i / N` extend from these points to the whole interval, with a constant that does not depend
on `N`. -/
theorem exists_lintegral_edist_le_of_grid {p q : ℝ} (hq : 0 < q) (hqp : q ≤ p) :
    ∃ C : ℝ≥0, ∀ (N : ℕ) (P : Measure C(I, ℝ)) (M : ℝ≥0), 1 ≤ N →
      (∀ᵐ f ∂P, IsGridAffine N f) →
      (∀ a b : I, (∃ i : ℕ, N * (a : ℝ) = i) → (∃ j : ℕ, N * (b : ℝ) = j) →
        ∫⁻ f, edist (f a) (f b) ^ p ∂P ≤ M * edist a b ^ q) →
      ∀ s u : I, ∫⁻ f, edist (f s) (f u) ^ p ∂P ≤ C * M * edist s u ^ q := by
  refine ⟨gridConst p, ?_⟩
  intro N P M hN haff hint s u
  rcases le_total s u with hsu | hus
  · exact lintegral_edist_le_of_le_grid hq hqp hN haff hint hsu
  · have h := lintegral_edist_le_of_le_grid hq hqp hN haff hint hus
    have hleft : ∫⁻ f, edist (f s) (f u) ^ p ∂P =
        ∫⁻ f, edist (f u) (f s) ^ p ∂P := by
      apply lintegral_congr_ae
      filter_upwards with f
      rw [edist_comm]
    rw [hleft, edist_comm s u]
    exact h

end BrownianMap

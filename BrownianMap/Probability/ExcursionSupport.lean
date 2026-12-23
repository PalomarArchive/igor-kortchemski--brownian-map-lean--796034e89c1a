/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Probability.GaussianSupport
public import BGW.ContinuumTrees.BrownianBridge
public import BGW.ContinuumTrees.StandardBrownianExcursion
public import Mathlib.MeasureTheory.Measure.Support

/-!
# Supports of the Brownian bridge and Brownian excursion laws

This file identifies the topological supports of the Brownian bridge law and the standard Brownian
excursion law on continuous paths.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology BGW.ContinuumTrees
open scoped unitInterval

namespace BrownianMap

private noncomputable def bridgeCov (u : I) : C(I, ℝ) where
  toFun t := min (u : ℝ) (t : ℝ) - (u : ℝ) * (t : ℝ)
  continuous_toFun := by fun_prop

private lemma bridge_integral_mul (u t : I) :
    ∫ f : C(I, ℝ), f u * f t ∂(BrownianBridge.law : Measure C(I, ℝ)) =
      min (u : ℝ) (t : ℝ) - (u : ℝ) * (t : ℝ) := by
  have hg := BrownianBridge.isGaussianProcess_eval
  have hmem (v : I) : MemLp (fun f : C(I, ℝ) => f v) 2
      (BrownianBridge.law : Measure C(I, ℝ)) :=
    (hg.hasGaussianLaw_eval v).memLp_two
  have hcov := BrownianBridge.covariance_eval u t
  rw [covariance_eq_sub (hmem u) (hmem t),
    BrownianBridge.integral_eval u, BrownianBridge.integral_eval t] at hcov
  simpa using hcov

private lemma bridgeCov_mem_support (u : I) :
    bridgeCov u ∈ (BrownianBridge.law : Measure C(I, ℝ)).support := by
  refine mem_support_of_eq_sum_covariance BrownianBridge.isGaussianProcess_eval
    BrownianBridge.integral_eval {u} (fun _ => 1) ?_
  intro t
  simp only [Finset.sum_singleton, one_mul]
  exact (bridge_integral_mul u t).symm.trans (by rfl)

private noncomputable def gridHat (n k : ℕ) : C(I, ℝ) where
  toFun t := max 0 (1 - |(n : ℝ) * (t : ℝ) - (k : ℝ)|)
  continuous_toFun := by fun_prop

@[simp] private lemma gridHat_apply (n k : ℕ) (t : I) :
    gridHat n k t = max 0 (1 - |(n : ℝ) * (t : ℝ) - (k : ℝ)|) := rfl

private noncomputable def gridPt (n k : ℕ) (hn : 0 < n) (hk : k ≤ n) : I :=
  ⟨(k : ℝ) / n, by
    refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
    rw [div_le_one (by exact_mod_cast hn)]
    exact_mod_cast hk⟩

@[simp] private lemma gridPt_coe (n k : ℕ) (hn : 0 < n) (hk : k ≤ n) :
    (gridPt n k hn hk : ℝ) = (k : ℝ) / n := rfl

private lemma min_second_diff (a t h : ℝ) (hh : 0 ≤ h) :
    min (a - h) t - 2 * min a t + min (a + h) t =
      -max 0 (h - |t - a|) := by
  rcases le_total t (a - h) with h1 | h1
  · have h2 : t ≤ a := by linarith
    have h3 : t ≤ a + h := by linarith
    have habs : |t - a| = a - t := by rw [abs_of_nonpos (by linarith)]; ring
    rw [min_eq_right h1, min_eq_right h2, min_eq_right h3, habs]
    have hmax : max 0 (h - (a - t)) = 0 := by
      rw [max_eq_left (by linarith)]
    rw [hmax]
    ring
  · rcases le_total t a with h2 | h2
    · have h3 : t ≤ a + h := by linarith
      have habs : |t - a| = a - t := by rw [abs_of_nonpos (by linarith)]; ring
      rw [min_eq_left h1, min_eq_right h2, min_eq_right h3, habs]
      have hmax : max 0 (h - (a - t)) = h - (a - t) := by
        rw [max_eq_right (by linarith)]
      rw [hmax]
      ring
    · rcases le_total t (a + h) with h3 | h3
      · have habs : |t - a| = t - a := by rw [abs_of_nonneg (by linarith)]
        rw [min_eq_left h1, min_eq_left h2, min_eq_right h3, habs]
        have hmax : max 0 (h - (t - a)) = h - (t - a) := by
          rw [max_eq_right (by linarith)]
        rw [hmax]
        ring
      · have habs : |t - a| = t - a := by rw [abs_of_nonneg (by linarith)]
        rw [min_eq_left h1, min_eq_left h2, min_eq_left h3, habs]
        have hmax : max 0 (h - (t - a)) = 0 := by
          rw [max_eq_left (by linarith)]
        rw [hmax]
        ring

private lemma gridHat_interior_eq (n k : ℕ) (hn : 0 < n) (hk1 : 1 ≤ k) (hk2 : k < n) :
    gridHat n k = (-(n : ℝ)) •
      (bridgeCov (gridPt n (k - 1) hn (by omega)) -
        (2 : ℝ) • bridgeCov (gridPt n k hn (by omega)) +
        bridgeCov (gridPt n (k + 1) hn (by omega))) := by
  ext t
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hdiff := min_second_diff ((k : ℝ) / n) (t : ℝ) (1 / (n : ℝ)) (by positivity)
  have hu1 : ((gridPt n (k - 1) hn (by omega) : I) : ℝ) = ((k : ℝ) - 1) / n := by
    rw [gridPt_coe]
    have hk1' : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub hk1]
      norm_num
    rw [hk1']
  have hu2 : ((gridPt n k hn (by omega) : I) : ℝ) = (k : ℝ) / n := gridPt_coe _ _ _ _
  have hu3 : ((gridPt n (k + 1) hn (by omega) : I) : ℝ) = ((k : ℝ) + 1) / n := by
    rw [gridPt_coe]
    norm_num
  have hlin : ((k : ℝ) - 1) / n - 2 * ((k : ℝ) / n) + ((k : ℝ) + 1) / n = 0 := by ring
  have hmin : min (((k : ℝ) - 1) / n) (t : ℝ) - 2 * min ((k : ℝ) / n) (t : ℝ) +
      min (((k : ℝ) + 1) / n) (t : ℝ) =
      -max 0 (1 / (n : ℝ) - |(t : ℝ) - (k : ℝ) / n|) := by
    have e1 : (((k : ℝ) - 1) / n) = ((k : ℝ) / n - 1 / (n : ℝ)) := by
      field_simp
    have e3 : (((k : ℝ) + 1) / n) = ((k : ℝ) / n + 1 / (n : ℝ)) := by
      field_simp
    rw [e1, e3]
    exact hdiff
  have hmaxeq : max 0 (1 - |(n : ℝ) * (t : ℝ) - (k : ℝ)|) =
      (n : ℝ) * max 0 (1 / (n : ℝ) - |(t : ℝ) - (k : ℝ) / n|) := by
    have harg : (1 : ℝ) - |(n : ℝ) * (t : ℝ) - (k : ℝ)| =
        (n : ℝ) * (1 / (n : ℝ) - |(t : ℝ) - (k : ℝ) / n|) := by
      have hfactor : (n : ℝ) * (t : ℝ) - (k : ℝ) =
          (n : ℝ) * ((t : ℝ) - (k : ℝ) / n) := by
        field_simp
      have habs : |(n : ℝ) * (t : ℝ) - (k : ℝ)| =
          (n : ℝ) * |(t : ℝ) - (k : ℝ) / n| := by
        rw [hfactor, abs_mul, abs_of_pos hnR]
      rw [habs]
      field_simp
    rw [harg, mul_max_of_nonneg _ _ hnR.le, mul_zero]
  have hcov : ((-(n : ℝ)) •
      (bridgeCov (gridPt n (k - 1) hn (by omega)) -
        (2 : ℝ) • bridgeCov (gridPt n k hn (by omega)) +
        bridgeCov (gridPt n (k + 1) hn (by omega)))) t =
      -(n : ℝ) * (min (((k : ℝ) - 1) / n) (t : ℝ) -
        2 * min ((k : ℝ) / n) (t : ℝ) + min (((k : ℝ) + 1) / n) (t : ℝ)) := by
    simp only [ContinuousMap.coe_smul, Pi.smul_apply, ContinuousMap.coe_sub, Pi.sub_apply,
      ContinuousMap.coe_add, Pi.add_apply, smul_eq_mul, bridgeCov, ContinuousMap.coe_mk,
      hu1, hu2, hu3]
    have hinside :
        (min (((k : ℝ) - 1) / n) (t : ℝ) - ((k : ℝ) - 1) / n * (t : ℝ)) -
          2 * (min ((k : ℝ) / n) (t : ℝ) - (k : ℝ) / n * (t : ℝ)) +
          (min (((k : ℝ) + 1) / n) (t : ℝ) - ((k : ℝ) + 1) / n * (t : ℝ)) =
        (min (((k : ℝ) - 1) / n) (t : ℝ) - 2 * min ((k : ℝ) / n) (t : ℝ) +
          min (((k : ℝ) + 1) / n) (t : ℝ)) -
          (((k : ℝ) - 1) / n - 2 * ((k : ℝ) / n) + ((k : ℝ) + 1) / n) * (t : ℝ) := by ring
    rw [hinside, hlin]
    ring
  rw [gridHat_apply, hcov, hmin, hmaxeq]
  ring

private lemma gridHat_eq_zero_of_one_le_abs (n k : ℕ) (t : I)
    (h : 1 ≤ |(n : ℝ) * (t : ℝ) - (k : ℝ)|) : gridHat n k t = 0 := by
  rw [gridHat_apply]
  exact max_eq_left (by linarith)

private lemma sum_gridHat (n : ℕ) (hn : 0 < n) (t : I) :
    ∑ k ∈ Finset.range (n + 1), gridHat n k t = 1 := by
  let x : ℝ := (n : ℝ) * (t : ℝ)
  have hx0 : 0 ≤ x := mul_nonneg (Nat.cast_nonneg n) (unitInterval.nonneg t)
  have hxn : x ≤ n := by
    dsimp only [x]
    have h := mul_le_mul_of_nonneg_left (unitInterval.le_one t) (Nat.cast_nonneg n)
    simpa using h
  let j : ℕ := min (Nat.floor x) (n - 1)
  have hjn1 : j ≤ n - 1 := min_le_right _ _
  have hj1n : j + 1 ≤ n := by omega
  have hfx : j ≤ Nat.floor x := min_le_left _ _
  have hjx : (j : ℝ) ≤ x := (Nat.cast_le.mpr hfx).trans (Nat.floor_le hx0)
  have hxj1 : x ≤ (j : ℝ) + 1 := by
    by_cases hfl : Nat.floor x ≤ n - 1
    · have hj : j = Nat.floor x := by
        dsimp only [j]
        exact min_eq_left hfl
      rw [hj]
      exact (Nat.lt_floor_add_one x).le
    · have hge : n ≤ Nat.floor x := by omega
      have hle : Nat.floor x ≤ n := by
        have : (Nat.floor x : ℝ) ≤ x := Nat.floor_le hx0
        exact_mod_cast this.trans hxn
      have heq : Nat.floor x = n := le_antisymm hle hge
      have hxeq : x = n := by
        have h1 : (n : ℝ) ≤ x := (Nat.cast_le.mpr hge).trans (Nat.floor_le hx0)
        exact le_antisymm hxn h1
      have hj : j = n - 1 := by
        dsimp only [j]
        rw [heq]
        exact min_eq_right (by omega)
      rw [hj, hxeq]
      have hnsub : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
        rw [Nat.cast_sub (Nat.succ_le_of_lt hn)]
        norm_num
      exact hnsub.ge
  have hsub : ({j, j + 1} : Finset ℕ) ⊆ Finset.range (n + 1) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rw [Finset.mem_range]
    omega
  have houtside : ∀ k ∈ Finset.range (n + 1), k ∉ ({j, j + 1} : Finset ℕ) →
      gridHat n k t = 0 := by
    intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    have hcases : k + 1 ≤ j ∨ j + 2 ≤ k := by omega
    rcases hcases with hk1 | hk2
    · apply gridHat_eq_zero_of_one_le_abs
      have hk_le_j : (k : ℝ) + 1 ≤ j := by exact_mod_cast hk1
      have hnonneg : 0 ≤ x - (k : ℝ) := by linarith
      rw [abs_of_nonneg hnonneg]
      linarith
    · apply gridHat_eq_zero_of_one_le_abs
      have hk_ge : (j : ℝ) + 2 ≤ k := by exact_mod_cast hk2
      have hnonpos : x - (k : ℝ) ≤ 0 := by linarith
      rw [abs_of_nonpos hnonpos]
      linarith
  rw [← Finset.sum_subset hsub houtside]
  rw [show ({j, j + 1} : Finset ℕ) = {j} ∪ {j + 1} by simp]
  rw [Finset.sum_union (by simp)]
  simp only [Finset.sum_singleton]
  have h1 : gridHat n j t = 1 - (x - (j : ℝ)) := by
    rw [gridHat_apply]
    have hnonneg : 0 ≤ x - (j : ℝ) := by linarith
    have hlt : x - (j : ℝ) ≤ 1 := by linarith
    have habs : |x - (j : ℝ)| = x - (j : ℝ) := abs_of_nonneg hnonneg
    rw [habs]
    have hnonneg2 : 0 ≤ 1 - (x - (j : ℝ)) := by linarith
    exact max_eq_right hnonneg2
  have h2 : gridHat n (j + 1) t = x - (j : ℝ) := by
    rw [gridHat_apply]
    simp only [x, Nat.cast_add, Nat.cast_one]
    have hnonpos : x - ((j : ℝ) + 1) ≤ 0 := by linarith
    have habs : |x - ((j : ℝ) + 1)| = (j : ℝ) + 1 - x := by
      rw [abs_of_nonpos hnonpos]
      ring
    rw [habs]
    have hnonneg2 : 0 ≤ 1 - ((j : ℝ) + 1 - x) := by linarith
    have heq : 1 - ((j : ℝ) + 1 - x) = x - (j : ℝ) := by ring
    rw [heq]
    exact max_eq_right (by linarith)
  rw [h1, h2]
  ring

private noncomputable def interpPath (N : ℕ) (hN : 0 < N) (f : C(I, ℝ)) : C(I, ℝ) :=
  ∑ k : Fin (N + 1), f (gridPt N k.1 hN (by have := k.2; omega)) • gridHat N k.1

private lemma sum_gridHat_fin (N : ℕ) (hN : 0 < N) (t : I) :
    ∑ k : Fin (N + 1), gridHat N k.1 t = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => gridHat N k t)]
  exact sum_gridHat N hN t

private lemma interpPath_mem_submodule
    (S : Submodule ℝ C(I, ℝ))
    (hcov : ∀ u : I, bridgeCov u ∈ S)
    (f : C(I, ℝ)) (h0 : f 0 = 0) (h1 : f 1 = 0)
    (N : ℕ) (hN : 0 < N) : interpPath N hN f ∈ S := by
  unfold interpPath
  apply Submodule.sum_mem
  intro k _
  by_cases hk0 : k.1 = 0
  · have hu : gridPt N k.1 hN (by have := k.2; omega) = 0 := by
      apply Subtype.ext
      rw [gridPt_coe]
      simp [hk0]
    rw [hu, h0, zero_smul]
    exact S.zero_mem
  by_cases hkn : k.1 = N
  · have hu : gridPt N k.1 hN (by have := k.2; omega) = 1 := by
      apply Subtype.ext
      rw [gridPt_coe, hkn]
      exact div_self (by exact_mod_cast hN.ne')
    rw [hu, h1, zero_smul]
    exact S.zero_mem
  have hk1 : 1 ≤ k.1 := by omega
  have hk2 : k.1 < N := by have := k.2; omega
  have hhat : gridHat N k.1 ∈ S := by
    rw [gridHat_interior_eq N k.1 hN hk1 hk2]
    refine S.smul_mem _ ?_
    have hA : bridgeCov (gridPt N (k.1 - 1) hN (by omega)) ∈ S :=
      hcov _
    have hB : bridgeCov (gridPt N k.1 hN (by omega)) ∈ S := hcov _
    have hC : bridgeCov (gridPt N (k.1 + 1) hN (by omega)) ∈ S := hcov _
    exact S.add_mem (S.sub_mem hA (S.smul_mem _ hB)) hC
  exact S.smul_mem _ hhat

private lemma abs_lt_one_of_gridHat_pos {N k : ℕ} {t : I}
    (h : 0 < gridHat N k t) : |(N : ℝ) * (t : ℝ) - (k : ℝ)| < 1 := by
  rw [gridHat_apply] at h
  by_contra hle
  have hzero : max 0 (1 - |(N : ℝ) * (t : ℝ) - (k : ℝ)|) = 0 :=
    max_eq_left (by linarith)
  rw [hzero] at h
  exact lt_irrefl 0 h

private lemma gridHat_nonneg (N k : ℕ) (t : I) : 0 ≤ gridHat N k t := by
  rw [gridHat_apply]
  exact le_max_left _ _

private lemma interpPath_close
    (f : C(I, ℝ)) (N : ℕ) (hN : 0 < N) {δ ε : ℝ} (hε : 0 < ε)
    (hunif : ∀ {s t : I}, dist s t < δ → dist (f s) (f t) < ε)
    (hNδ : 1 / (N : ℝ) < δ) :
    ‖interpPath N hN f - f‖ ≤ ε := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  refine (ContinuousMap.norm_le (f := interpPath N hN f - f) hε.le).mpr ?_
  intro t
  have hsum : (interpPath N hN f - f) t =
      ∑ k : Fin (N + 1),
        (f (gridPt N k.1 hN (by have := k.2; omega)) - f t) * gridHat N k.1 t := by
    have hpart := sum_gridHat_fin N hN t
    calc
      (interpPath N hN f - f) t
          = (interpPath N hN f) t - f t * (∑ k : Fin (N + 1), gridHat N k.1 t) := by
            simp only [ContinuousMap.coe_sub, Pi.sub_apply]
            rw [hpart, mul_one]
      _ = (∑ k : Fin (N + 1),
            f (gridPt N k.1 hN (by have := k.2; omega)) * gridHat N k.1 t) -
            ∑ k : Fin (N + 1), f t * gridHat N k.1 t := by
            rw [Finset.mul_sum]
            simp [interpPath, ContinuousMap.sum_apply, ContinuousMap.smul_apply]
      _ = ∑ k : Fin (N + 1),
            (f (gridPt N k.1 hN (by have := k.2; omega)) - f t) * gridHat N k.1 t := by
            rw [← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro k _
            ring
  rw [hsum]
  have hterm : ∀ k : Fin (N + 1),
      |(f (gridPt N k.1 hN (by have := k.2; omega)) - f t) * gridHat N k.1 t| ≤
        ε * gridHat N k.1 t := by
    intro k
    by_cases hpos : 0 < gridHat N k.1 t
    · have hhatnonneg := gridHat_nonneg N k.1 t
      have habsN : |(N : ℝ) * (t : ℝ) - (k.1 : ℝ)| < 1 :=
        abs_lt_one_of_gridHat_pos hpos
      have hfactor : (N : ℝ) * (t : ℝ) - (k.1 : ℝ) =
          (N : ℝ) * ((t : ℝ) - (k.1 : ℝ) / N) := by
        field_simp
      have hdiff : |(t : ℝ) - (k.1 : ℝ) / N| < 1 / (N : ℝ) := by
        have hmul : (N : ℝ) * |(t : ℝ) - (k.1 : ℝ) / N| < 1 := by
          calc
            (N : ℝ) * |(t : ℝ) - (k.1 : ℝ) / N|
                = |(N : ℝ) * ((t : ℝ) - (k.1 : ℝ) / N)| := by
                  rw [abs_mul, abs_of_pos hNpos]
            _ = |(N : ℝ) * (t : ℝ) - (k.1 : ℝ)| := by rw [← hfactor]
            _ < 1 := habsN
        rw [lt_div_iff₀ hNpos]
        simpa [mul_comm] using hmul
      have hdist : dist (gridPt N k.1 hN (by have := k.2; omega)) t < δ := by
        have hu : ((gridPt N k.1 hN (by have := k.2; omega) : I) : ℝ) =
            (k.1 : ℝ) / N := gridPt_coe _ _ _ _
        have hsub : |((gridPt N k.1 hN (by have := k.2; omega) : I) : ℝ) - (t : ℝ)| < δ := by
          rw [hu]
          have habs : |(k.1 : ℝ) / N - (t : ℝ)| = |(t : ℝ) - (k.1 : ℝ) / N| := abs_sub_comm _ _
          rw [habs]
          exact hdiff.trans hNδ
        have hsubdist : dist (gridPt N k.1 hN (by have := k.2; omega)) t =
            |((gridPt N k.1 hN (by have := k.2; omega) : I) : ℝ) - (t : ℝ)| := by
          rw [Subtype.dist_eq, Real.dist_eq]
        rw [hsubdist]
        exact hsub
      have hfun : |f (gridPt N k.1 hN (by have := k.2; omega)) - f t| < ε := by
        have h := hunif hdist
        simpa [Real.dist_eq] using h
      rw [abs_mul, abs_of_pos hpos]
      exact mul_le_mul_of_nonneg_right hfun.le hhatnonneg
    · have hzero : gridHat N k.1 t = 0 := le_antisymm (le_of_not_gt hpos) (gridHat_nonneg N k.1 t)
      simp [hzero]
  calc
    |∑ k : Fin (N + 1),
        (f (gridPt N k.1 hN (by have := k.2; omega)) - f t) * gridHat N k.1 t|
        ≤ ∑ k : Fin (N + 1),
          |(f (gridPt N k.1 hN (by have := k.2; omega)) - f t) * gridHat N k.1 t| :=
            Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin (N + 1), ε * gridHat N k.1 t := Finset.sum_le_sum fun k _ => hterm k
    _ = ε * ∑ k : Fin (N + 1), gridHat N k.1 t := by rw [Finset.mul_sum]
    _ = ε := by rw [sum_gridHat_fin N hN t, mul_one]

private lemma tendsto_interpPath (f : C(I, ℝ)) :
    Tendsto (fun n : ℕ => interpPath (n + 1) (Nat.succ_pos n) f) atTop (𝓝 f) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨δu, hδu, hunif⟩ := ContinuousMap.uniform_continuity f (δ / 2) (half_pos hδ)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδu
  refine ⟨N, fun n hn => ?_⟩
  have hNpos : (0 : ℝ) < (N + 1 : ℕ) := by positivity
  have hN' : 1 / ((N + 1 : ℕ) : ℝ) < δu := by simpa using hN
  have hden : (N + 1 : ℕ) ≤ n + 1 := Nat.add_le_add_right hn 1
  have hdenR : ((N + 1 : ℕ) : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast hden
  have hsmall : 1 / ((n + 1 : ℕ) : ℝ) < δu := by
    have hle : 1 / ((n + 1 : ℕ) : ℝ) ≤ 1 / ((N + 1 : ℕ) : ℝ) :=
      one_div_le_one_div_of_le hNpos hdenR
    exact hle.trans_lt hN'
  have hclose := interpPath_close f (n + 1) (Nat.succ_pos n) (half_pos hδ) hunif hsmall
  rw [dist_eq_norm]
  exact hclose.trans_lt (half_lt_self hδ)

private lemma support_brownianBridge_law_subset :
    (BrownianBridge.law : Measure C(I, ℝ)).support ⊆ {f | f 0 = 0 ∧ f 1 = 0} := by
  have hclosed : IsClosed {f : C(I, ℝ) | f 0 = 0 ∧ f 1 = 0} :=
    (isClosed_eq (continuous_eval_const 0) continuous_const).inter
      (isClosed_eq (continuous_eval_const 1) continuous_const)
  exact Measure.support_subset_of_isClosed hclosed BrownianBridge.ae_endpoints

private lemma support_brownianBridge_law_superset :
    {f : C(I, ℝ) | f 0 = 0 ∧ f 1 = 0} ⊆
      (BrownianBridge.law : Measure C(I, ℝ)).support := by
  intro f hf
  rcases hf with ⟨h0, h1⟩
  obtain ⟨S, hS⟩ := exists_submodule_coe_eq_support
    BrownianBridge.isGaussianProcess_eval BrownianBridge.integral_eval
  have hcov : ∀ u : I, bridgeCov u ∈ S := by
    intro u
    have h : bridgeCov u ∈ (S : Set C(I, ℝ)) := by
      rw [hS]
      exact bridgeCov_mem_support u
    exact h
  have hmem : ∀ n : ℕ, interpPath (n + 1) (Nat.succ_pos n) f ∈ (S : Set C(I, ℝ)) := by
    intro n
    exact interpPath_mem_submodule S hcov f h0 h1 (n + 1) (Nat.succ_pos n)
  have hSclosed : IsClosed (S : Set C(I, ℝ)) := by
    rw [hS]
    exact Measure.isClosed_support
  have hfS : f ∈ (S : Set C(I, ℝ)) :=
    hSclosed.mem_of_tendsto (tendsto_interpPath f) (Eventually.of_forall hmem)
  exact hS ▸ hfS

/-- **The support of the Brownian bridge** is the set of all continuous paths that vanish at both
ends. -/
theorem support_brownianBridge_law :
    (BrownianBridge.law : Measure C(I, ℝ)).support = {f | f 0 = 0 ∧ f 1 = 0} :=
  Set.Subset.antisymm support_brownianBridge_law_subset support_brownianBridge_law_superset

private lemma radialPath_bridgePath_of_nonneg {f : C(I, ℝ)} (hf : ∀ t, 0 ≤ f t) :
    StandardBrownianExcursion.radialPath
      (fun i : Fin 3 => if i = 0 then f else (0 : C(I, ℝ))) = f := by
  ext t
  simp only [StandardBrownianExcursion.radialPath_apply]
  simp
  rw [Real.sqrt_sq (hf t)]

private lemma support_excursion_law_subset :
    (StandardBrownianExcursion.law : Measure C(I, ℝ)).support ⊆
      {f | f 0 = 0 ∧ f 1 = 0 ∧ ∀ t, 0 ≤ f t} := by
  have hclosed : IsClosed {f : C(I, ℝ) | f 0 = 0 ∧ f 1 = 0 ∧ ∀ t, 0 ≤ f t} := by
    simp only [Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_eq (continuous_eval_const 0) continuous_const).inter
      ((isClosed_eq (continuous_eval_const 1) continuous_const).inter
        (isClosed_iInter fun t => isClosed_le continuous_const (continuous_eval_const t)))
  exact Measure.support_subset_of_isClosed hclosed StandardBrownianExcursion.ae_endpoints_nonneg

private lemma support_excursion_law_superset :
    {f : C(I, ℝ) | f 0 = 0 ∧ f 1 = 0 ∧ ∀ t, 0 ≤ f t} ⊆
      (StandardBrownianExcursion.law : Measure C(I, ℝ)).support := by
  intro f hf
  rcases hf with ⟨h0, h1, hnonneg⟩
  let bridgeLaw : Measure C(I, ℝ) := (BrownianBridge.law : Measure C(I, ℝ))
  let productLaw : Measure (Fin 3 → C(I, ℝ)) := Measure.pi (fun _ : Fin 3 => bridgeLaw)
  let b : Fin 3 → C(I, ℝ) := fun i => if i = 0 then f else 0
  have hb0 : b 0 = f := by simp [b]
  have hb1 : b 1 = 0 := by simp [b]
  have hb2 : b 2 = 0 := by simp [b]
  have hrad : StandardBrownianExcursion.radialPath b = f := by
    have h : (fun i : Fin 3 => if i = 0 then f else (0 : C(I, ℝ))) = b := rfl
    rw [← h]
    exact radialPath_bridgePath_of_nonneg hnonneg
  rw [Measure.support_eq_forall_isOpen]
  intro U hfU hUopen
  have hWopen : IsOpen (StandardBrownianExcursion.radialPath ⁻¹' U) :=
    StandardBrownianExcursion.continuous_radialPath.isOpen_preimage U hUopen
  have hbW : b ∈ StandardBrownianExcursion.radialPath ⁻¹' U := by
    change StandardBrownianExcursion.radialPath b ∈ U
    rw [hrad]
    exact hfU
  obtain ⟨u, hu, hWsub⟩ := (isOpen_pi_iff'.1 hWopen) b hbW
  have hu_pos : ∀ i : Fin 3, 0 < bridgeLaw (u i) := by
    intro i
    have hbi_end : (b i) 0 = 0 ∧ (b i) 1 = 0 := by
      fin_cases i
      · simpa [hb0] using And.intro h0 h1
      · simp [hb1]
      · simp [hb2]
    have hbi_supp : b i ∈ bridgeLaw.support := by
      change b i ∈ (BrownianBridge.law : Measure C(I, ℝ)).support
      rw [support_brownianBridge_law]
      exact hbi_end
    exact (Measure.mem_support_iff_forall (μ := bridgeLaw) (b i)).1 hbi_supp (u i)
      ((hu i).1.mem_nhds (hu i).2)
  have hprod_pos : 0 < productLaw (Set.pi Set.univ u) := by
    rw [Measure.pi_pi]
    exact CanonicallyOrderedAdd.prod_pos.2 fun i _ => hu_pos i
  have hWpos : 0 < productLaw (StandardBrownianExcursion.radialPath ⁻¹' U) :=
    lt_of_lt_of_le hprod_pos (measure_mono hWsub)
  have hmap : (StandardBrownianExcursion.law : Measure C(I, ℝ)) U =
      productLaw (StandardBrownianExcursion.radialPath ⁻¹' U) := by
    rw [show (StandardBrownianExcursion.law : Measure C(I, ℝ)) =
        productLaw.map StandardBrownianExcursion.radialPath from rfl]
    exact Measure.map_apply StandardBrownianExcursion.measurable_radialPath hUopen.measurableSet
  rw [hmap]
  exact hWpos

/-- **The support of the Brownian excursion** is the set of all nonnegative continuous paths that
vanish at both ends. -/
theorem support_excursion_law :
    (StandardBrownianExcursion.law : Measure C(I, ℝ)).support =
      {f | f 0 = 0 ∧ f 1 = 0 ∧ ∀ t, 0 ≤ f t} :=
  Set.Subset.antisymm support_excursion_law_subset support_excursion_law_superset

end BrownianMap

/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Quadrangulations.SafeWitness
public import BrownianMap.Snake.ScaledCode
public import BrownianMap.Quadrangulations.WitnessCount

/-!
# A common increase time creates many witnesses

Codes of large trees that are close to a pair of continuous functions `(e, z)` with a common
increase time, `z` being constant where `e` returns to its level, have a number of witnesses of
the order of the size of the tree.
-/

@[expose] public section

open Filter Topology Set BGW
open scoped unitInterval ENNReal

namespace BrownianMap

/-! ### Helpers for the proof -/

private noncomputable def gridPoint (n r : ℕ) (hn : 1 ≤ n) (hr : r ≤ 2 * n) : I :=
  ⟨(r : ℝ) / (2 * (n : ℝ)),
    unitInterval.div_mem (Nat.cast_nonneg r) (by positivity) (by exact_mod_cast hr)⟩

private lemma gridPoint_coe_mul {n r : ℕ} (hn : 1 ≤ n) (hr : r ≤ 2 * n) :
    ((2 * n : ℕ) : ℝ) * ((gridPoint n r hn hr : I) : ℝ) = (r : ℝ) := by
  simp only [gridPoint, Subtype.coe_mk]
  have hnR : (n : ℝ) ≠ 0 := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  push_cast
  field_simp

private lemma gridPoint_coe {n r : ℕ} (hn : 1 ≤ n) (hr : r ≤ 2 * n) :
    ((gridPoint n r hn hr : I) : ℝ) = (r : ℝ) / (2 * (n : ℝ)) := rfl

private lemma scaledContour_gridPoint {n : ℕ} (hn : 1 ≤ n) (T : IncrementTreeWithEdges n)
    {r : ℕ} (hr : r ≤ 2 * n) :
    T.scaledContour (gridPoint n r hn hr) =
      (√(2 * (n : ℝ)))⁻¹ * (T.1.contourHeights 0).getD r 0 := by
  have h := IncrementTreeWithEdges.scaledContour_apply_of_eq (T := T) (i := r) hr
    (s := gridPoint n r hn hr) (gridPoint_coe_mul hn hr)
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using h

private lemma scaledLabels_gridPoint {n : ℕ} (hn : 1 ≤ n) (T : IncrementTreeWithEdges n)
    {r : ℕ} (hr : r ≤ 2 * n) :
    T.scaledLabels (gridPoint n r hn hr) =
      (9 / (8 * (n : ℝ)) : ℝ) ^ (1 / 4 : ℝ) *
        (T.1.contourLabels 0).getD r 0 := by
  have h := IncrementTreeWithEdges.scaledLabels_apply_of_eq (T := T) (i := r) hr
    (s := gridPoint n r hn hr) (gridPoint_coe_mul hn hr)
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using h

private lemma witnessCount_mono_time (T : IncrementTree) {N N' h k m c : ℕ} (hNN' : N ≤ N') :
    T.witnessCount N h k m c ≤ T.witnessCount N' h k m c := by
  classical
  unfold IncrementTree.witnessCount
  apply ENNReal.tsum_le_tsum
  intro u
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exfalso
    exact h2 ⟨h1.1, le_trans h1.2.1 hNN', h1.2.2.1, h1.2.2.2⟩
  · exact zero_le
  · exact le_rfl

private lemma exists_strict_increase (e : C(I, ℝ)) {t u : I}
    (hne : ∃ s ∈ Icc t u, e t < e s) : ∃ s₀ ∈ Ioo t u, e t < e s₀ := by
  obtain ⟨s, hs, hes⟩ := hne
  have htslt : t < s := lt_of_le_of_ne hs.1 (fun h => by rw [h] at hes; exact lt_irrefl _ hes)
  let y : ℝ := (e t + e s) / 2
  have hy : y ∈ Ioo (e t) (e s) := by
    constructor <;> dsimp [y] <;> linarith
  have hsub := intermediate_value_Ioo (f := fun x : I => e x) htslt.le
    e.continuous.continuousOn hy
  obtain ⟨x, hx, hxy⟩ := hsub
  refine ⟨x, ⟨hx.1, lt_of_lt_of_le hx.2 hs.2⟩, ?_⟩
  change e x = y at hxy
  rw [hxy]
  dsimp [y]
  linarith

private lemma exists_plateau (e : C(I, ℝ)) {t u s₀ : I} (hts₀ : t < s₀) (hs₀u : s₀ < u)
    (hgt : e t < e s₀) :
    ∃ a b : I, t < a ∧ a < b ∧ b < u ∧ (b : ℝ) < 1 ∧
      ∀ s ∈ Icc a b, e t + 3 * ((e s₀ - e t) / 4) ≤ e s := by
  let η : ℝ := (e s₀ - e t) / 4
  have hη : 0 < η := by dsimp [η]; linarith
  obtain ⟨δe, hδe_pos, hδe⟩ := Metric.continuousAt_iff.mp e.continuous.continuousAt η hη
  let d : ℝ := min (s₀.1 - t.1) (u.1 - s₀.1)
  have hd : 0 < d := by
    apply lt_min
    · exact sub_pos.mpr (Subtype.coe_lt_coe.mpr hts₀)
    · exact sub_pos.mpr (Subtype.coe_lt_coe.mpr hs₀u)
  let δ1 : ℝ := min (δe / 2) (d / 2)
  have hδ1_pos : 0 < δ1 := lt_min (by linarith) (by linarith)
  have hδ1_le_δe : δ1 ≤ δe / 2 := min_le_left _ _
  have hδ1_le_d : δ1 ≤ d / 2 := min_le_right _ _
  have hδ1_lt_δe : δ1 < δe := by linarith
  have hδ1_lt_d : δ1 < d := by linarith
  have ht_a : (t : ℝ) < s₀.1 - δ1 := by
    have h1 : d ≤ s₀.1 - t.1 := min_le_left _ _
    linarith
  have ha_s₀ : s₀.1 - δ1 < s₀.1 := by linarith
  have hs₀_b : s₀.1 < s₀.1 + δ1 := by linarith
  have hb_u : s₀.1 + δ1 < (u : ℝ) := by
    have h1 : d ≤ u.1 - s₀.1 := min_le_right _ _
    linarith
  let a : I := ⟨s₀.1 - δ1, le_trans t.2.1 (le_of_lt ht_a), le_trans (le_of_lt ha_s₀) s₀.2.2⟩
  let b : I := ⟨s₀.1 + δ1, le_trans s₀.2.1 (le_of_lt hs₀_b),
    le_trans (le_of_lt hb_u) u.2.2⟩
  have hta : t < a := Subtype.coe_lt_coe.mp ht_a
  have hab : a < b := Subtype.coe_lt_coe.mp (by dsimp [a, b]; linarith)
  have hbu : b < u := Subtype.coe_lt_coe.mp hb_u
  have hb1 : (b : ℝ) < 1 := by
    have h1 : (u : ℝ) ≤ 1 := u.2.2
    linarith
  refine ⟨a, b, hta, hab, hbu, hb1, ?_⟩
  intro s hs
  have hdist : dist s s₀ < δe := by
    rw [Subtype.dist_eq, Real.dist_eq]
    have hlow : (a : ℝ) ≤ (s : ℝ) := Subtype.coe_le_coe.mp hs.1
    have hhigh : (s : ℝ) ≤ (b : ℝ) := Subtype.coe_le_coe.mp hs.2
    have ha_val : (a : ℝ) = s₀.1 - δ1 := rfl
    have hb_val : (b : ℝ) = s₀.1 + δ1 := rfl
    have h1 : |(s : ℝ) - s₀.1| ≤ δ1 := by
      rw [abs_le]
      constructor <;> linarith
    exact lt_of_le_of_lt h1 hδ1_lt_δe
  have hclose := hδe hdist
  rw [Real.dist_eq] at hclose
  have h2 : -η < e s - e s₀ := (abs_lt.mp hclose).1
  have hη_eq : η = (e s₀ - e t) / 4 := rfl
  linarith

private lemma exists_height_radius {e z : C(I, ℝ)} {t u : I}
    (he : ∀ s ∈ Icc t u, e t ≤ e s)
    (hfib : ∀ s ∈ Icc t u, e s = e t → z s = z t)
    {ρ₂ : ℝ} (hρ₂ : 0 < ρ₂) :
    ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ∀ s ∈ Icc t u, e s ≤ e t + ρ₁ → z s ≤ z t + ρ₂ := by
  let C : Set I := {s | s ∈ Icc t u ∧ z t + ρ₂ ≤ z s}
  have hC_closed : IsClosed C := by
    have h1 : IsClosed {s : I | s ∈ Icc t u} := isClosed_Icc
    have h2 : IsClosed {s : I | z t + ρ₂ ≤ z s} := isClosed_Ici.preimage z.continuous
    exact h1.inter h2
  have hC_compact : IsCompact C := hC_closed.isCompact
  have hgt : ∀ s ∈ C, e t < e s := by
    intro s hs
    rcases lt_or_eq_of_le (he s hs.1) with h | h
    · exact h
    · exfalso
      have hz_eq : z s = z t := hfib s hs.1 h.symm
      linarith [hs.2, hz_eq]
  obtain ⟨m, hm_gt, hm_le⟩ := hC_compact.exists_forall_le' e.continuous.continuousOn hgt
  refine ⟨(m - e t) / 2, by linarith, ?_⟩
  intro s hs hse
  by_contra hnot
  have hzle : z t + ρ₂ ≤ z s := le_of_lt (not_le.mp hnot)
  have h1 : m ≤ e s := hm_le s ⟨hs, hzle⟩
  linarith

/-! ### Main theorem -/

/-- **A common increase time creates many witnesses.** Let `e` and `z` stay above their values at
`t` during `[t, u]`, let `e` be non-constant there, and let `z s = z t` for every `s` in `[t, u]`
with `e s = e t`. Then the codes of large trees that are close to `(e, z)` have a number of
witnesses of the order of the size of the tree. -/
theorem exists_forall_div_le_witnessCount {e z : C(I, ℝ)} {t u : I}
    (he : ∀ s ∈ Icc t u, e t ≤ e s) (hz : ∀ s ∈ Icc t u, z t ≤ z s)
    (hfib : ∀ s ∈ Icc t u, e s = e t → z s = z t)
    (hne : ∃ s ∈ Icc t u, e s ≠ e t) :
    ∃ q : ℕ, 1 ≤ q ∧ ∀ ξ δ : ℝ, 0 < ξ → ξ ≤ 1 / q → 0 < δ →
      ∃ U ∈ 𝓝 (e, z), ∀ᶠ n : ℕ in atTop, ∀ T : IncrementTreeWithEdges n,
        T.scaledCode ∈ U →
      (n : ℝ≥0∞) / q ≤
        T.1.witnessCount (2 * n - n / q) ⌊q * √n⌋₊ ⌈ξ * √n⌉₊ ⌊√n / q⌋₊
          ⌈δ * (n : ℝ) ^ (1 / 4 : ℝ)⌉₊ := by
  have hne' : ∃ s ∈ Icc t u, e t < e s := by
    obtain ⟨s, hs, hne_s⟩ := hne
    refine ⟨s, hs, lt_of_le_of_ne (he s hs) ?_⟩
    intro h
    exact hne_s h.symm
  obtain ⟨s₀, hs₀_tu, hs₀_gt⟩ := exists_strict_increase e hne'
  have hts₀ : t < s₀ := hs₀_tu.1
  have hs₀u : s₀ < u := hs₀_tu.2
  let η : ℝ := (e s₀ - e t) / 4
  have hη : 0 < η := by dsimp [η]; linarith
  obtain ⟨a, b, hta, hab, hbu, hb1, hplateau⟩ := exists_plateau e hts₀ hs₀u hs₀_gt
  have hplateau' : ∀ s ∈ Icc a b, e t + 3 * η ≤ e s := hplateau
  have htaR : (t : ℝ) < (a : ℝ) := Subtype.coe_lt_coe.mpr hta
  have habR : (a : ℝ) < (b : ℝ) := Subtype.coe_lt_coe.mpr hab
  have hbuR : (b : ℝ) < (u : ℝ) := Subtype.coe_lt_coe.mpr hbu
  have hbu_le : (b : ℝ) ≤ (u : ℝ) := le_of_lt hbuR
  have hat_pos : 0 < (a : ℝ) - (t : ℝ) := by linarith
  have hba_pos : 0 < (b : ℝ) - (a : ℝ) := by linarith
  have h1mb_pos : 0 < 1 - (b : ℝ) := by linarith
  let B : ℝ := ‖e‖ + 2
  have hBpos : 0 < B := by positivity
  let q0 : ℝ := max (max (2 / η) (2 / ((b : ℝ) - (a : ℝ))))
    (max (1 / (2 * (1 - (b : ℝ)))) (max (√2 * B) 1))
  obtain ⟨q, hq⟩ := exists_nat_gt q0
  have hq1 : 1 ≤ q := by
    have hq0_ge1 : (1 : ℝ) ≤ q0 := by
      dsimp [q0]
      exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hqgt1 : (1 : ℝ) < q := lt_of_le_of_lt hq0_ge1 hq
    exact_mod_cast le_of_lt hqgt1
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hqη : 2 / η < (q : ℝ) := by
    have h1 : 2 / η ≤ q0 := by
      dsimp [q0]
      exact le_trans (le_max_left _ _) (le_max_left _ _)
    exact lt_of_le_of_lt h1 hq
  have hqba : 2 / ((b : ℝ) - (a : ℝ)) < (q : ℝ) := by
    have h1 : 2 / ((b : ℝ) - (a : ℝ)) ≤ q0 := by
      dsimp [q0]
      exact le_trans (le_max_right _ _) (le_max_left _ _)
    exact lt_of_le_of_lt h1 hq
  have hqb : 1 / (2 * (1 - (b : ℝ))) < (q : ℝ) := by
    have h1 : 1 / (2 * (1 - (b : ℝ))) ≤ q0 := by
      dsimp [q0]
      exact le_trans (le_max_left _ _) (le_max_right _ _)
    exact lt_of_le_of_lt h1 hq
  have hqB : √2 * B < (q : ℝ) := by
    have h1 : √2 * B ≤ q0 := by
      dsimp [q0]
      exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    exact lt_of_le_of_lt h1 hq
  refine ⟨q, hq1, ?_⟩
  intro ξ δ hξ0 hξq hδ0
  let ρ₂ : ℝ := δ / 6
  have hρ₂ : 0 < ρ₂ := by dsimp [ρ₂]; linarith
  obtain ⟨ρ₁₀, hρ₁₀_pos, hρ₁₀⟩ := exists_height_radius he hfib hρ₂
  let ρ₁ : ℝ := min ρ₁₀ (min η 1)
  have hρ₁_pos : 0 < ρ₁ := lt_min hρ₁₀_pos (lt_min hη zero_lt_one)
  have hρ₁_le : ρ₁ ≤ ρ₁₀ := min_le_left _ _
  have hρ₁_η : ρ₁ ≤ η := le_trans (min_le_right _ _) (min_le_left _ _)
  have hρ₁_one : ρ₁ ≤ 1 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hρ : ∀ s ∈ Icc t u, e s ≤ e t + ρ₁ → z s ≤ z t + ρ₂ := fun s hs h =>
    hρ₁₀ s hs (by linarith)
  let U : Set (C(I, ℝ) × C(I, ℝ)) := Metric.ball e (ρ₁ / 4) ×ˢ Metric.ball z ρ₂
  have hU : U ∈ 𝓝 (e, z) := by
    apply IsOpen.mem_nhds
    · exact Metric.isOpen_ball.prod Metric.isOpen_ball
    · exact ⟨Metric.mem_ball_self (by linarith), Metric.mem_ball_self hρ₂⟩
  refine ⟨U, hU, ?_⟩
  obtain ⟨δt, hδt_pos, hδt⟩ :=
    Metric.continuousAt_iff.mp e.continuous.continuousAt (ρ₁ / 4) (by linarith)
  let c3 : ℝ := (2 * (q : ℝ) + 2) / ((b : ℝ) - (a : ℝ))
  let c6 : ℝ := 1 / ((2 * √2 - 1) * η)
  have hsqrt_top : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hNat_top : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ n : ℕ in atTop,
      1 ≤ n ∧
      (1 : ℝ) / (2 * (n : ℝ)) < δt ∧
      (1 : ℝ) / ((a : ℝ) - (t : ℝ)) ≤ (n : ℝ) ∧
      (1 : ℝ) / ((b : ℝ) - (a : ℝ)) ≤ (n : ℝ) ∧
      c6 ≤ √(n : ℝ) ∧
      c3 ≤ √(n : ℝ) ∧
      1 ≤ √(n : ℝ) := by
    filter_upwards [eventually_ge_atTop 1,
      hNat_top.eventually (eventually_ge_atTop (1 / (2 * δt) + 1)),
      hNat_top.eventually (eventually_ge_atTop (1 / ((a : ℝ) - (t : ℝ)))),
      hNat_top.eventually (eventually_ge_atTop (1 / ((b : ℝ) - (a : ℝ)))),
      hsqrt_top.eventually (eventually_ge_atTop c6),
      hsqrt_top.eventually (eventually_ge_atTop c3),
      hsqrt_top.eventually (eventually_ge_atTop 1)]
      with n hn1 hnδ hn_at hn_ba hsqrt6 hsqrt3 hsqrt1
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hδt_n : (1 : ℝ) / (2 * (n : ℝ)) < δt := by
      have h2 : (1 : ℝ) / (2 * δt) < (n : ℝ) := by linarith
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ))]
      have h3 : (1 : ℝ) < (n : ℝ) * (2 * δt) := by
        have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * δt)).mp h2
        linarith
      linarith
    exact ⟨hn1, hδt_n, hn_at, hn_ba, hsqrt6, hsqrt3, hsqrt1⟩
  filter_upwards [hev] with n hn
  obtain ⟨hn1, hnδt, hn_at, hn_ba, hsqrt6, hsqrt3, hsqrt1⟩ := hn
  intro T hTU
  -- parameters
  let i : ℕ := ⌈2 * (n : ℝ) * (t : ℝ)⌉₊
  let p : ℕ := ⌈2 * (n : ℝ) * (a : ℝ)⌉₊
  let i' : ℕ := ⌊2 * (n : ℝ) * (b : ℝ)⌋₊
  let kk : ℕ := ⌈ξ * √(n : ℝ)⌉₊
  let mm : ℕ := ⌊√(n : ℝ) / (q : ℝ)⌋₊
  let hh : ℕ := ⌊(q : ℝ) * √(n : ℝ)⌋₊
  let cc : ℕ := ⌈δ * (n : ℝ) ^ (1 / 4 : ℝ)⌉₊
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := le_of_lt hnpos
  have hprod_t : (0 : ℝ) ≤ 2 * (n : ℝ) * (t : ℝ) :=
    mul_nonneg (mul_nonneg (by norm_num) hn0) t.2.1
  have hprod_a : (0 : ℝ) ≤ 2 * (n : ℝ) * (a : ℝ) :=
    mul_nonneg (mul_nonneg (by norm_num) hn0) a.2.1
  have hprod_b : (0 : ℝ) ≤ 2 * (n : ℝ) * (b : ℝ) :=
    mul_nonneg (mul_nonneg (by norm_num) hn0) b.2.1
  -- basic grid order
  have hi_le_p : i ≤ p := by
    have hi_lt : (i : ℝ) < 2 * (n : ℝ) * (t : ℝ) + 1 := by
      dsimp [i]
      exact Nat.ceil_lt_add_one hprod_t
    have hp_ge : 2 * (n : ℝ) * (a : ℝ) ≤ (p : ℝ) := by
      dsimp [p]; exact Nat.le_ceil _
    have h1 : (1 : ℝ) ≤ (n : ℝ) * ((a : ℝ) - (t : ℝ)) :=
      (div_le_iff₀ hat_pos).mp hn_at
    have h2 : 2 * (n : ℝ) * (t : ℝ) + 1 ≤ 2 * (n : ℝ) * (a : ℝ) := by
      have hnn : 0 ≤ (n : ℝ) * ((a : ℝ) - (t : ℝ)) := mul_nonneg hn0 (le_of_lt hat_pos)
      linarith
    exact Nat.cast_le.mp (le_of_lt (lt_of_lt_of_le hi_lt (le_trans h2 hp_ge)))
  have hp_le_ip : p ≤ i' := by
    have hp_lt : (p : ℝ) < 2 * (n : ℝ) * (a : ℝ) + 1 := by
      dsimp [p]; exact Nat.ceil_lt_add_one hprod_a
    have h1 : (1 : ℝ) ≤ (n : ℝ) * ((b : ℝ) - (a : ℝ)) :=
      (div_le_iff₀ hba_pos).mp hn_ba
    have h2 : 2 * (n : ℝ) * (a : ℝ) + 1 ≤ 2 * (n : ℝ) * (b : ℝ) := by
      have hnn : 0 ≤ (n : ℝ) * ((b : ℝ) - (a : ℝ)) := mul_nonneg hn0 (le_of_lt hba_pos)
      linarith
    have hp_le_floor : (p : ℝ) ≤ 2 * (n : ℝ) * (b : ℝ) :=
      le_of_lt (lt_of_lt_of_le hp_lt h2)
    dsimp [i']
    exact Nat.le_floor hp_le_floor
  have h1qb : (1 : ℝ) / (q : ℝ) < 2 * (1 - (b : ℝ)) := by
    rw [div_lt_iff₀ hq_pos]
    have h2 : (1 : ℝ) < (q : ℝ) * (2 * (1 - (b : ℝ))) :=
      (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (1 - (b : ℝ)))).mp hqb
    linarith
  have hi'_le : i' ≤ 2 * n - n / q := by
    have hi'le : (i' : ℝ) ≤ 2 * (n : ℝ) * (b : ℝ) := by
      dsimp [i']; exact Nat.floor_le hprod_b
    have h2nb : 2 * (n : ℝ) * (b : ℝ) < 2 * (n : ℝ) - (n : ℝ) / (q : ℝ) := by
      have h := mul_lt_mul_of_pos_left h1qb hnpos
      have h3 : (n : ℝ) / (q : ℝ) = (n : ℝ) * (1 / (q : ℝ)) := by ring
      linarith [h, h3]
    have hdiv : ((n / q : ℕ) : ℝ) ≤ (n : ℝ) / (q : ℝ) := Nat.cast_div_le
    have hsub : ((2 * n - n / q : ℕ) : ℝ) = 2 * (n : ℝ) - ((n / q : ℕ) : ℝ) := by
      have hle : n / q ≤ 2 * n := by
        have hle' : n / q ≤ n := Nat.div_le_self n q
        omega
      rw [Nat.cast_sub hle]
      push_cast
      rfl
    have hreal : (i' : ℝ) < ((2 * n - n / q : ℕ) : ℝ) := by linarith
    have hlt : i' < 2 * n - n / q := Nat.cast_lt.mp hreal
    omega
  have hi_le_ip : i ≤ i' := le_trans hi_le_p hp_le_ip
  have hi'_le_2n : i' ≤ 2 * n := by
    exact le_trans hi'_le (Nat.sub_le (2 * n) (n / q))
  have hi_le_2n : i ≤ 2 * n := le_trans hi_le_ip hi'_le_2n
  -- closeness to e, z
  have hTU' : dist T.scaledContour e < ρ₁ / 4 ∧ dist T.scaledLabels z < ρ₂ := by
    simpa only [U, IncrementTreeWithEdges.scaledCode, Set.mem_prod, Metric.mem_ball] using hTU
  obtain ⟨hU1, hU2⟩ := hTU'
  have hClose_e : ∀ s : I, |T.scaledContour s - e s| < ρ₁ / 4 := fun s => by
    have h := ContinuousMap.dist_apply_le_dist (f := T.scaledContour) (g := e) s
    rw [Real.dist_eq] at h
    exact lt_of_le_of_lt h hU1
  have hClose_z : ∀ s : I, |T.scaledLabels s - z s| < ρ₂ := fun s => by
    have h := ContinuousMap.dist_apply_le_dist (f := T.scaledLabels) (g := z) s
    rw [Real.dist_eq] at h
    exact lt_of_le_of_lt h hU2
  -- grid membership
  have grid_mem_tu : ∀ (r : ℕ) (hr : r ≤ 2 * n),
      i ≤ r → r ≤ i' → gridPoint n r hn1 hr ∈ Icc t u := by
    intro r hr hri hr'i
    constructor
    · rw [← Subtype.coe_le_coe, gridPoint_coe (n := n) (r := r) hn1 hr]
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ))]
      have hi_ge : 2 * (n : ℝ) * (t : ℝ) ≤ (i : ℝ) := by
        dsimp [i]; exact Nat.le_ceil _
      have h1 : (i : ℝ) ≤ (r : ℝ) := by exact_mod_cast hri
      calc (t : ℝ) * (2 * (n : ℝ)) = 2 * (n : ℝ) * (t : ℝ) := by ring
        _ ≤ (i : ℝ) := hi_ge
        _ ≤ (r : ℝ) := h1
    · rw [← Subtype.coe_le_coe, gridPoint_coe (n := n) (r := r) hn1 hr]
      have hle_b : (r : ℝ) / (2 * (n : ℝ)) ≤ (b : ℝ) := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ))]
        have hi'_le_b : (i' : ℝ) ≤ 2 * (n : ℝ) * (b : ℝ) := by
          dsimp [i']; exact Nat.floor_le hprod_b
        have h1 : (r : ℝ) ≤ (i' : ℝ) := by exact_mod_cast hr'i
        calc (r : ℝ) ≤ (i' : ℝ) := h1
          _ ≤ 2 * (n : ℝ) * (b : ℝ) := hi'_le_b
          _ = (b : ℝ) * (2 * (n : ℝ)) := by ring
      linarith
  have grid_mem_ab : ∀ (r : ℕ) (hr : r ≤ 2 * n),
      p ≤ r → r ≤ i' → gridPoint n r hn1 hr ∈ Icc a b := by
    intro r hr hpr hr'i
    constructor
    · rw [← Subtype.coe_le_coe, gridPoint_coe (n := n) (r := r) hn1 hr]
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ))]
      have hp_ge : 2 * (n : ℝ) * (a : ℝ) ≤ (p : ℝ) := by
        dsimp [p]; exact Nat.le_ceil _
      have h1 : (p : ℝ) ≤ (r : ℝ) := by exact_mod_cast hpr
      calc (a : ℝ) * (2 * (n : ℝ)) = 2 * (n : ℝ) * (a : ℝ) := by ring
        _ ≤ (p : ℝ) := hp_ge
        _ ≤ (r : ℝ) := h1
    · rw [← Subtype.coe_le_coe, gridPoint_coe (n := n) (r := r) hn1 hr]
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ))]
      have hi'_le_b : (i' : ℝ) ≤ 2 * (n : ℝ) * (b : ℝ) := by
        dsimp [i']; exact Nat.floor_le hprod_b
      have h1 : (r : ℝ) ≤ (i' : ℝ) := by exact_mod_cast hr'i
      calc (r : ℝ) ≤ (i' : ℝ) := h1
        _ ≤ 2 * (n : ℝ) * (b : ℝ) := hi'_le_b
        _ = (b : ℝ) * (2 * (n : ℝ)) := by ring
  -- height at i
  have hdist_i : dist (gridPoint n i hn1 hi_le_2n) t < δt := by
    rw [Subtype.dist_eq, Real.dist_eq]
    have hi_ge : 2 * (n : ℝ) * (t : ℝ) ≤ (i : ℝ) := by
      dsimp [i]; exact Nat.le_ceil _
    have hi_lt : (i : ℝ) < 2 * (n : ℝ) * (t : ℝ) + 1 := by
      dsimp [i]; exact Nat.ceil_lt_add_one hprod_t
    have hgi : ((gridPoint n i hn1 hi_le_2n : I) : ℝ) = (i : ℝ) / (2 * (n : ℝ)) := rfl
    have hn2pos : (0 : ℝ) < 2 * (n : ℝ) := mul_pos (by norm_num) hnpos
    have h1 : (t : ℝ) ≤ (i : ℝ) / (2 * (n : ℝ)) := by
      rw [le_div_iff₀ hn2pos]; linarith
    have h2 : (i : ℝ) / (2 * (n : ℝ)) < (t : ℝ) + 1 / (2 * (n : ℝ)) := by
      rw [div_lt_iff₀ hn2pos]
      have h3 : ((t : ℝ) + 1 / (2 * (n : ℝ))) * (2 * (n : ℝ)) =
          2 * (n : ℝ) * (t : ℝ) + 1 := by
        field_simp
      rw [h3]
      linarith
    rw [hgi, abs_of_nonneg (by linarith)]
    linarith
  have he_i_le : e (gridPoint n i hn1 hi_le_2n) ≤ e t + ρ₁ / 4 := by
    have h := hδt hdist_i
    rw [Real.dist_eq] at h
    have h2 : e (gridPoint n i hn1 hi_le_2n) - e t < ρ₁ / 4 := (abs_lt.mp h).2
    linarith
  -- label bounds
  let c_n : ℝ := (9 / (8 * (n : ℝ))) ^ (1 / 4 : ℝ)
  have hcn_pos : 0 < c_n := by
    dsimp [c_n]
    exact Real.rpow_pos_of_pos (by positivity) _
  let Y : ℤ := ⌈((z t - ρ₂) / c_n)⌉
  have hY : ∀ r, i ≤ r → r ≤ i' → Y ≤ (T.1.contourLabels 0).getD r 0 := by
    intro r hri hr'i
    have hr2n : r ≤ 2 * n := le_trans hr'i hi'_le_2n
    let s := gridPoint n r hn1 hr2n
    have hs_tu : s ∈ Icc t u := grid_mem_tu r hr2n hri hr'i
    have hz_le : z t ≤ z s := hz s hs_tu
    have hclose := hClose_z s
    have hL_eq : T.scaledLabels s = c_n * ((T.1.contourLabels 0).getD r 0 : ℝ) :=
      scaledLabels_gridPoint hn1 T hr2n
    have h1 : z t - ρ₂ < T.scaledLabels s := by
      have h2 : z s - ρ₂ < T.scaledLabels s := by
        have h3 : z s - T.scaledLabels s ≤ |T.scaledLabels s - z s| := by
          rw [abs_sub_comm]; exact le_abs_self _
        linarith
      linarith
    have h2 : (z t - ρ₂) / c_n < ((T.1.contourLabels 0).getD r 0 : ℝ) := by
      rw [hL_eq] at h1
      rw [div_lt_iff₀ hcn_pos]
      linarith
    exact Int.ceil_le.mpr (le_of_lt h2)
  have hcn_mul : c_n * (n : ℝ) ^ (1 / 4 : ℝ) = (9 / 8 : ℝ) ^ (1 / 4 : ℝ) := by
    dsimp [c_n]
    have h1 : (0 : ℝ) ≤ 9 / (8 * (n : ℝ)) := by positivity
    have h2 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    rw [← Real.mul_rpow h1 h2]
    have h3 : (9 / (8 * (n : ℝ))) * (n : ℝ) = 9 / 8 := by
      field_simp
    rw [h3]
  have hcn_n : (1 : ℝ) ≤ c_n * (n : ℝ) ^ (1 / 4 : ℝ) := by
    rw [hcn_mul]
    exact Real.one_le_rpow (by norm_num) (by norm_num)
  have h3ρ : 3 * ρ₂ / c_n ≤ δ * (n : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : 1 / c_n ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
      rw [div_le_iff₀ hcn_pos]
      linarith [hcn_n]
    have h2 : 3 * ρ₂ / c_n = (δ / 2) * (1 / c_n) := by
      dsimp [ρ₂]; ring
    have hpow_nn : 0 ≤ (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg n) _
    rw [h2]
    calc (δ / 2) * (1 / c_n) ≤ (δ / 2) * (n : ℝ) ^ (1 / 4 : ℝ) := by
          exact mul_le_mul_of_nonneg_left h1 (by linarith)
      _ ≤ δ * (n : ℝ) ^ (1 / 4 : ℝ) := by
          exact mul_le_mul_of_nonneg_right (by linarith) hpow_nn
  have hc : ∀ r, i ≤ r → r ≤ i' →
      (T.1.contourHeights 0).getD r 0 ≤ (T.1.contourHeights 0).getD i 0 →
      (T.1.contourLabels 0).getD r 0 ≤ Y + (cc : ℤ) := by
    intro r hri hr'i hHle
    have hr2n : r ≤ 2 * n := le_trans hr'i hi'_le_2n
    let s := gridPoint n r hn1 hr2n
    let si := gridPoint n i hn1 hi_le_2n
    have hs_tu : s ∈ Icc t u := grid_mem_tu r hr2n hri hr'i
    have hsr_e : e s ≤ e t + ρ₁ := by
      have hce := hClose_e s
      have hci := hClose_e si
      have hsc_r : T.scaledContour s =
          (√(2 * (n : ℝ)))⁻¹ * (T.1.contourHeights 0).getD r 0 :=
        scaledContour_gridPoint hn1 T hr2n
      have hsc_i : T.scaledContour si =
          (√(2 * (n : ℝ)))⁻¹ * (T.1.contourHeights 0).getD i 0 :=
        scaledContour_gridPoint hn1 T hi_le_2n
      have hsqrt_inv_nn : 0 ≤ (√(2 * (n : ℝ)))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
      have hHleR : ((T.1.contourHeights 0).getD r 0 : ℝ) ≤
          (T.1.contourHeights 0).getD i 0 := by exact_mod_cast hHle
      have hmono : T.scaledContour s ≤ T.scaledContour si := by
        rw [hsc_r, hsc_i]
        exact mul_le_mul_of_nonneg_left hHleR hsqrt_inv_nn
      have he_s : e s ≤ T.scaledContour s + ρ₁ / 4 := by
        have h : e s - T.scaledContour s ≤ |T.scaledContour s - e s| := by
          rw [abs_sub_comm]; exact le_abs_self _
        linarith only [h, hce]
      have he'_i : T.scaledContour si ≤ e si + ρ₁ / 4 := by
        have h : T.scaledContour si - e si < ρ₁ / 4 := (abs_lt.mp hci).2
        linarith only [h]
      linarith only [he_s, hmono, he'_i, he_i_le, hρ₁_pos]
    have hz_s : z s ≤ z t + ρ₂ := hρ s hs_tu hsr_e
    have hL_eq : T.scaledLabels s = c_n * ((T.1.contourLabels 0).getD r 0 : ℝ) :=
      scaledLabels_gridPoint hn1 T hr2n
    have hclosez := hClose_z s
    have hL_ub : c_n * ((T.1.contourLabels 0).getD r 0 : ℝ) < z t + 2 * ρ₂ := by
      have h1 : T.scaledLabels s < z s + ρ₂ := by
        have h := (abs_lt.mp hclosez).2
        linarith
      linarith
    have hY_ge : (z t - ρ₂) / c_n ≤ (Y : ℝ) := Int.le_ceil _
    have hL_lt : ((T.1.contourLabels 0).getD r 0 : ℝ) < (Y : ℝ) + 3 * ρ₂ / c_n := by
      have h2 : ((T.1.contourLabels 0).getD r 0 : ℝ) < (z t + 2 * ρ₂) / c_n := by
        rw [lt_div_iff₀ hcn_pos]
        linarith
      have h3 : (z t + 2 * ρ₂) / c_n = (z t - ρ₂) / c_n + 3 * ρ₂ / c_n := by
        field_simp; ring
      rw [h3] at h2
      linarith
    have hcc_ge : δ * (n : ℝ) ^ (1 / 4 : ℝ) ≤ (cc : ℝ) := by
      dsimp [cc]; exact Nat.le_ceil _
    have hL_le : ((T.1.contourLabels 0).getD r 0 : ℝ) ≤ (Y : ℝ) + (cc : ℝ) := by
      linarith [hL_lt, h3ρ, hcc_ge]
    have hcast : (((T.1.contourLabels 0).getD r 0 - Y : ℤ) : ℝ) ≤ (cc : ℝ) := by
      push_cast
      linarith
    have hint : (T.1.contourLabels 0).getD r 0 - Y ≤ (cc : ℤ) := by
      exact_mod_cast hcast
    omega
  -- step size bounds
  have h2q_lt_eta : 2 / (q : ℝ) < η := by
    rw [div_lt_iff₀ hq_pos]
    have h2 : (2 : ℝ) < (q : ℝ) * η := by
      have := (div_lt_iff₀ hη).mp hqη
      linarith
    linarith
  have hkm_le : (kk + mm : ℝ) ≤ 2 * √2 * η * √(n : ℝ) := by
    have hk_lt : (kk : ℝ) < ξ * √(n : ℝ) + 1 := by
      dsimp [kk]
      exact Nat.ceil_lt_add_one (mul_nonneg (le_of_lt hξ0) (Real.sqrt_nonneg _))
    have hm_le : (mm : ℝ) ≤ √(n : ℝ) / (q : ℝ) := by
      dsimp [mm]
      exact Nat.floor_le (div_nonneg (Real.sqrt_nonneg _) (le_of_lt hq_pos))
    have hsqrt_nn : 0 ≤ √(n : ℝ) := Real.sqrt_nonneg _
    have h1 : (kk : ℝ) + (mm : ℝ) < (2 / (q : ℝ)) * √(n : ℝ) + 1 := by
      have hξ : ξ * √(n : ℝ) ≤ (1 / (q : ℝ)) * √(n : ℝ) := by
        have := mul_le_mul_of_nonneg_right hξq hsqrt_nn
        linarith
      have hmul : (2 / (q : ℝ)) * √(n : ℝ) =
          (1 / (q : ℝ)) * √(n : ℝ) + √(n : ℝ) / (q : ℝ) := by ring
      linarith
    have h2 : (2 / (q : ℝ)) * √(n : ℝ) < η * √(n : ℝ) :=
      mul_lt_mul_of_pos_right h2q_lt_eta (Real.sqrt_pos.mpr hnpos)
    have h3 : 1 ≤ (2 * √2 - 1) * η * √(n : ℝ) := by
      have hpos : 0 < (2 * √2 - 1) * η := by
        have h2 : 0 < 2 * √2 - 1 := by linarith only [Real.one_lt_sqrt_two]
        exact mul_pos h2 hη
      have h := (div_le_iff₀ hpos).mp hsqrt6
      linarith
    have h4 : η * √(n : ℝ) + 1 ≤ 2 * √2 * η * √(n : ℝ) := by linarith [h3]
    linarith
  -- lower height bound
  have hlow : ∀ r, p ≤ r → r ≤ i' →
      (T.1.contourHeights 0).getD i 0 + kk + mm ≤ (T.1.contourHeights 0).getD r 0 := by
    intro r hpr hr'i
    have hr2n : r ≤ 2 * n := le_trans hr'i hi'_le_2n
    let s := gridPoint n r hn1 hr2n
    let si := gridPoint n i hn1 hi_le_2n
    have hs_ab : s ∈ Icc a b := grid_mem_ab r hr2n hpr hr'i
    have hplat := hplateau' s hs_ab
    have hc_s := hClose_e s
    have hc_i := hClose_e si
    have hHr_eq : T.scaledContour s =
        (√(2 * (n : ℝ)))⁻¹ * (T.1.contourHeights 0).getD r 0 :=
      scaledContour_gridPoint hn1 T hr2n
    have hHi_eq : T.scaledContour si =
        (√(2 * (n : ℝ)))⁻¹ * (T.1.contourHeights 0).getD i 0 :=
      scaledContour_gridPoint hn1 T hi_le_2n
    have hlow_e : e t + 3 * η - ρ₁ / 4 ≤ T.scaledContour s := by
      have h := (abs_lt.mp hc_s).1
      linarith
    have hhi_e : T.scaledContour si ≤ e t + ρ₁ / 2 := by
      have h := (abs_lt.mp hc_i).2
      linarith
    have hdiff : 2 * η ≤ T.scaledContour s - T.scaledContour si := by
      linarith [hρ₁_η]
    have hsqrt_pos : 0 < √(2 * (n : ℝ)) := Real.sqrt_pos.mpr (mul_pos (by norm_num) hnpos)
    have hmul : √(2 * (n : ℝ)) * (T.scaledContour s - T.scaledContour si) =
        ((T.1.contourHeights 0).getD r 0 : ℝ) -
          (T.1.contourHeights 0).getD i 0 := by
      rw [hHr_eq, hHi_eq]
      have hsqrt_ne : √(2 * (n : ℝ)) ≠ 0 := ne_of_gt hsqrt_pos
      field_simp
    have hsqrt2n : √(2 * (n : ℝ)) * (2 * η) = 2 * √2 * η * √(n : ℝ) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    have hdiff_H : 2 * √2 * η * √(n : ℝ) ≤
        ((T.1.contourHeights 0).getD r 0 : ℝ) -
          (T.1.contourHeights 0).getD i 0 := by
      rw [← hsqrt2n, ← hmul]
      exact mul_le_mul_of_nonneg_left hdiff (le_of_lt hsqrt_pos)
    have hcast : (((T.1.contourHeights 0).getD i 0 + kk + mm : ℕ) : ℝ) ≤
        (T.1.contourHeights 0).getD r 0 := by
      push_cast
      linarith [hdiff_H, hkm_le]
    exact Nat.cast_le.mp hcast
  -- upper height bound
  have hhigh : ∀ r, p ≤ r → r ≤ i' → (T.1.contourHeights 0).getD r 0 ≤ hh := by
    intro r hpr hr'i
    have hr2n : r ≤ 2 * n := le_trans hr'i hi'_le_2n
    let s := gridPoint n r hn1 hr2n
    have hH_eq : T.scaledContour s =
        (√(2 * (n : ℝ)))⁻¹ * (T.1.contourHeights 0).getD r 0 :=
      scaledContour_gridPoint hn1 T hr2n
    have hclose := hClose_e s
    have he_bound : e s ≤ ‖e‖ := by
      have h1 : e s ≤ |e s| := le_abs_self (e s)
      have h2 : |e s| = ‖e s‖ := (Real.norm_eq_abs (e s)).symm
      have h3 : ‖e s‖ ≤ ‖e‖ := ContinuousMap.norm_coe_le_norm e s
      linarith only [h1, h2, h3]
    have hsc_ub : T.scaledContour s ≤ B := by
      have h1 : T.scaledContour s < e s + ρ₁ / 4 := by
        have h := (abs_lt.mp hclose).2
        linarith only [h]
      have h2 : ρ₁ / 4 ≤ 1 := by linarith only [hρ₁_one]
      dsimp [B]
      linarith only [h1, he_bound, h2]
    have hsqrt_pos : 0 < √(2 * (n : ℝ)) := Real.sqrt_pos.mpr (mul_pos (by norm_num) hnpos)
    have hH_ub : ((T.1.contourHeights 0).getD r 0 : ℝ) ≤ √(2 * (n : ℝ)) * B := by
      have h1 : ((T.1.contourHeights 0).getD r 0 : ℝ) =
          √(2 * (n : ℝ)) * T.scaledContour s := by
        rw [hH_eq]
        field_simp [ne_of_gt hsqrt_pos]
      rw [h1]
      exact mul_le_mul_of_nonneg_left hsc_ub (le_of_lt hsqrt_pos)
    have hB_le : √(2 * (n : ℝ)) * B ≤ (q : ℝ) * √(n : ℝ) := by
      have hsqrt2n : √(2 * (n : ℝ)) = √2 * √(n : ℝ) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hqB' : √2 * B ≤ (q : ℝ) := le_of_lt hqB
      have hsqrt_nn : 0 ≤ √(n : ℝ) := Real.sqrt_nonneg _
      calc √(2 * (n : ℝ)) * B = (√2 * B) * √(n : ℝ) := by rw [hsqrt2n]; ring
        _ ≤ (q : ℝ) * √(n : ℝ) := mul_le_mul_of_nonneg_right hqB' hsqrt_nn
    have hH_le_q : ((T.1.contourHeights 0).getD r 0 : ℝ) ≤ (q : ℝ) * √(n : ℝ) :=
      le_trans hH_ub hB_le
    dsimp [hh]
    exact Nat.le_floor hH_le_q
  -- numerical lower bound
  have hsqrt3_use : (2 * (q : ℝ) + 2) ≤ ((b : ℝ) - (a : ℝ)) * √(n : ℝ) := by
    have h1 : (2 * (q : ℝ) + 2) / ((b : ℝ) - (a : ℝ)) ≤ √(n : ℝ) := hsqrt3
    simpa [mul_comm] using (div_le_iff₀ hba_pos).mp h1
  have hqsqrt_le : (q : ℝ) * √(n : ℝ) + 2 ≤ (n : ℝ) * ((b : ℝ) - (a : ℝ)) := by
    have hsqrt_nn : 0 ≤ √(n : ℝ) := Real.sqrt_nonneg _
    have hsq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := by
      rw [← sq]
      exact Real.sq_sqrt (le_of_lt hnpos)
    have hqge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    have hmul := mul_le_mul_of_nonneg_right hsqrt3_use hsqrt_nn
    have h2 : (q : ℝ) * √(n : ℝ) + 2 ≤ ((q : ℝ) + 2) * √(n : ℝ) := by
      have h2sqrt : (2 : ℝ) ≤ 2 * √(n : ℝ) := by linarith
      have hring : ((q : ℝ) + 2) * √(n : ℝ) = (q : ℝ) * √(n : ℝ) + 2 * √(n : ℝ) := by ring
      linarith
    have hqle : ((q : ℝ) + 2) ≤ 2 * (q : ℝ) + 2 := by linarith
    have h3 : ((q : ℝ) + 2) * √(n : ℝ) ≤ (2 * (q : ℝ) + 2) * √(n : ℝ) :=
      mul_le_mul_of_nonneg_right hqle hsqrt_nn
    have h4 : ((2 * (q : ℝ) + 2) * √(n : ℝ)) ≤ (n : ℝ) * ((b : ℝ) - (a : ℝ)) := by
      have h5 : (((b : ℝ) - (a : ℝ)) * √(n : ℝ)) * √(n : ℝ) =
          (n : ℝ) * ((b : ℝ) - (a : ℝ)) := by
        rw [mul_assoc, hsq]; ring
      exact le_trans hmul (le_of_eq h5)
    linarith only [h2, h3, h4]
  have h2nq_lt : 2 * ((n : ℝ) / (q : ℝ)) < (n : ℝ) * ((b : ℝ) - (a : ℝ)) := by
    have h1 : (2 : ℝ) < (q : ℝ) * ((b : ℝ) - (a : ℝ)) := by
      have := (div_lt_iff₀ hba_pos).mp hqba
      linarith
    have h2 : 2 * ((n : ℝ) / (q : ℝ)) < (n : ℝ) * ((b : ℝ) - (a : ℝ)) := by
      have hrew : 2 * ((n : ℝ) / (q : ℝ)) = 2 * (n : ℝ) / (q : ℝ) := by ring
      rw [hrew, div_lt_iff₀ hq_pos]
      have h3 : (n : ℝ) * ((b : ℝ) - (a : ℝ)) * (q : ℝ) =
          (n : ℝ) * ((q : ℝ) * ((b : ℝ) - (a : ℝ))) := by ring
      rw [h3]
      have h2 := mul_lt_mul_of_pos_left h1 hnpos
      simpa [mul_comm] using h2
    exact h2
  have hp_lt : (p : ℝ) < 2 * (n : ℝ) * (a : ℝ) + 1 := by
    dsimp [p]; exact Nat.ceil_lt_add_one hprod_a
  have hi'_gt : 2 * (n : ℝ) * (b : ℝ) - 1 < (i' : ℝ) := by
    dsimp [i']; exact Nat.sub_one_lt_floor _
  have hh_le : (hh : ℝ) ≤ (q : ℝ) * √(n : ℝ) := by
    dsimp [hh]
    exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg q) (Real.sqrt_nonneg _))
  have hreal_gt : 2 * ((n : ℝ) / (q : ℝ)) < (i' : ℝ) - (p : ℝ) - (hh : ℝ) := by
    have hmid : 2 * (n : ℝ) * (b : ℝ) - 1 - (2 * (n : ℝ) * (a : ℝ) + 1) - (hh : ℝ) =
        2 * (n : ℝ) * ((b : ℝ) - (a : ℝ)) - 2 - (hh : ℝ) := by ring
    have hlow1 : (n : ℝ) * ((b : ℝ) - (a : ℝ)) ≤
        2 * (n : ℝ) * ((b : ℝ) - (a : ℝ)) - 2 - (hh : ℝ) := by
      linarith only [hqsqrt_le, hh_le]
    have h1 : (n : ℝ) * ((b : ℝ) - (a : ℝ)) < (i' : ℝ) - (p : ℝ) - (hh : ℝ) := by
      have h3 : 2 * (n : ℝ) * (b : ℝ) - 1 - (2 * (n : ℝ) * (a : ℝ) + 1) - (hh : ℝ) <
          (i' : ℝ) - (p : ℝ) - (hh : ℝ) := by
        linarith only [hi'_gt, hp_lt]
      linarith only [hmid, h3, hlow1]
    linarith only [h1, h2nq_lt]
  have hlt_nat : p + hh ≤ i' := by
    have hgt : ((p + hh : ℕ) : ℝ) < (i' : ℝ) := by
      push_cast
      have hpos : 0 < 2 * ((n : ℝ) / (q : ℝ)) := by
        apply mul_pos
        · norm_num
        · exact div_pos hnpos hq_pos
      linarith only [hreal_gt, hpos]
    exact le_of_lt (Nat.cast_lt.mp hgt)
  have hcast : ((i' - p - hh : ℕ) : ℝ) = (i' : ℝ) - (p : ℝ) - (hh : ℝ) := by
    have hhle : hh ≤ i' - p := by omega
    have hple : p ≤ i' := by omega
    rw [Nat.cast_sub hhle, Nat.cast_sub hple]
  have hnum_real : 2 * ((n : ℝ) / (q : ℝ)) ≤ ((i' - p - hh : ℕ) : ℝ) := by
    rw [hcast]
    exact le_of_lt hreal_gt
  -- apply safe witness
  have hk1 : 1 ≤ kk := by
    dsimp [kk]
    apply Nat.ceil_pos.mpr
    have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hnpos
    positivity
  have hsw := IncrementTree.sub_le_tsum_safeLine_or_oscillates (T := T.1) (i := i) (i' := i')
    (p := p) (p' := i') (h := hh) (k := kk) (m := mm) (c := cc) (Y := Y)
    hk1 hi_le_p hp_le_ip le_rfl (by rw [T.2]; exact hi'_le_2n) hY hc hlow hhigh
  have hsw' : ((i' - p - hh : ℕ) : ℝ≥0∞) ≤ 2 * T.1.witnessCount i' hh kk mm cc := by
    simpa only [IncrementTree.witnessCount] using hsw
  have hmono := witnessCount_mono_time (T := T.1) (N := i') (N' := 2 * n - n / q)
    (h := hh) (k := kk) (m := mm) (c := cc) hi'_le
  have h2le_nat : 2 * ((n : ℝ) / (q : ℝ)) ≤ ((i' - p - hh : ℕ) : ℝ) := hnum_real
  have h2le : 2 * ((n : ℝ≥0∞) / (q : ℝ≥0∞)) ≤ ((i' - p - hh : ℕ) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_natCast (i' - p - hh)]
    have htwo : 2 * ((n : ℝ≥0∞) / (q : ℝ≥0∞)) =
        ENNReal.ofReal (2 * ((n : ℝ) / (q : ℝ))) := by
      rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_natCast (q : ℕ)]
      rw [← ENNReal.ofReal_div_of_pos hq_pos]
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) by norm_num]
      rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [htwo]
    exact ENNReal.ofReal_le_ofReal h2le_nat
  have hchain : 2 * ((n : ℝ≥0∞) / (q : ℝ≥0∞)) ≤
      2 * T.1.witnessCount (2 * n - n / q) hh kk mm cc := by
    exact le_trans h2le (le_trans hsw' (by gcongr))
  have h2ne : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2ne_top : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have hfinal := (ENNReal.mul_le_mul_iff_right h2ne h2ne_top).mp hchain
  simpa only [hh, kk, mm, cc] using hfinal

end BrownianMap

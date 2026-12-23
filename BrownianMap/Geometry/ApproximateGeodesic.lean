/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Identification.TwoMetrics

/-!
# Approximation of a unique geodesic

In a compact metric space where two points are joined by at most one geodesic, discrete approximate
geodesics between these two points are close to each other.
-/

@[expose] public section

open Filter Topology Set

namespace BrownianMap

/-- An **approximate discrete geodesic** from `a` to `b`: the points `x 0, …, x L`, at time
steps of length `c`, form a path that is `1`-Lipschitz up to `ε`, starts at distance at most `ε`
of `a`, ends at distance at most `ε` of `b`, and has length at most `dist a b + ε`. -/
structure IsApproxGeodesic {M : Type*} [PseudoMetricSpace M] (a b : M) (ε c : ℝ)
    (L : ℕ) (x : ℕ → M) : Prop where
  /-- The path starts near `a`. -/
  dist_zero : dist (x 0) a ≤ ε
  /-- The path ends near `b`. -/
  dist_last : dist (x L) b ≤ ε
  /-- The path is not much longer than the distance. -/
  length_le : c * L ≤ dist a b + ε
  /-- The path is `1`-Lipschitz up to `ε`. -/
  dist_le (i j : ℕ) : i ≤ j → j ≤ L → dist (x i) (x j) ≤ c * (j - i) + ε

private noncomputable def sampleIndex (c : ℝ) (L : ℕ) (t : ℝ) : ℕ :=
  min ⌊t / c⌋₊ L

private noncomputable def pathLimit {M : Type*} [TopologicalSpace M]
    (U : Ultrafilter ℕ) (c : ℕ → ℝ) (L : ℕ → ℕ) (x : ℕ → ℕ → M) (t : ℝ) : M :=
  (U.map fun k => x k (sampleIndex (c k) (L k) t)).lim

private lemma IsApproxGeodesic.dist_le_abs {M : Type*} [PseudoMetricSpace M]
    {a b : M} {ε c : ℝ} {L : ℕ} {x : ℕ → M}
    (hx : IsApproxGeodesic a b ε c L x) (hc : 0 ≤ c) {m n : ℕ}
    (hm : m ≤ L) (hn : n ≤ L) :
    dist (x m) (x n) ≤ |c * (m : ℝ) - c * (n : ℝ)| + ε := by
  rcases le_total m n with hmn | hnm
  · calc
      dist (x m) (x n) ≤ c * ((n : ℝ) - m) + ε := hx.dist_le m n hmn hn
      _ = |c * (m : ℝ) - c * (n : ℝ)| + ε := by
        have hcast : (m : ℝ) ≤ n := Nat.cast_le.2 hmn
        rw [abs_of_nonpos (by nlinarith [mul_nonneg hc (sub_nonneg.2 hcast)])]
        ring
  · rw [dist_comm, abs_sub_comm]
    calc
      dist (x n) (x m) ≤ c * ((m : ℝ) - n) + ε := hx.dist_le n m hnm hm
      _ = |c * (n : ℝ) - c * (m : ℝ)| + ε := by
        have hcast : (n : ℝ) ≤ m := Nat.cast_le.2 hnm
        rw [abs_of_nonpos (by nlinarith [mul_nonneg hc (sub_nonneg.2 hcast)])]
        ring

private lemma tendsto_approx_length {M : Type*} [PseudoMetricSpace M]
    {a b : M} {U : Filter ℕ} {ε c : ℕ → ℝ} {L : ℕ → ℕ} {x : ℕ → ℕ → M}
    (hε : Tendsto ε U (𝓝 0))
    (hx : ∀ k, IsApproxGeodesic a b (ε k) (c k) (L k) (x k)) :
    Tendsto (fun k => c k * (L k : ℝ)) U (𝓝 (dist a b)) := by
  have hlower : ∀ k, dist a b - 3 * ε k ≤ c k * (L k : ℝ) := by
    intro k
    have htri := dist_triangle4 a (x k 0) (x k (L k)) b
    have hstart : dist a (x k 0) ≤ ε k := by
      rw [dist_comm]
      exact (hx k).dist_zero
    have hmid := (hx k).dist_le 0 (L k) (Nat.zero_le _) le_rfl
    have hend := (hx k).dist_last
    norm_num at hmid
    linarith
  have hupper : ∀ k, c k * (L k : ℝ) ≤ dist a b + ε k := fun k => (hx k).length_le
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (f := fun k => c k * (L k : ℝ))
    (g := fun k => dist a b - 3 * ε k) (h := fun k => dist a b + ε k)
  · simpa using tendsto_const_nhds.sub (hε.const_mul 3)
  · simpa using tendsto_const_nhds.add hε
  · exact hlower
  · exact hupper

private lemma tendsto_sample_time {M : Type*} [PseudoMetricSpace M]
    {a b : M} {U : Filter ℕ} {ε c : ℕ → ℝ} {L : ℕ → ℕ} {x : ℕ → ℕ → M}
    (hε : Tendsto ε U (𝓝 0)) (hc : ∀ k, 0 < c k) (hcε : ∀ k, c k ≤ ε k)
    (hx : ∀ k, IsApproxGeodesic a b (ε k) (c k) (L k) (x k))
    {t : ℝ} (ht : t ∈ Icc 0 (dist a b)) :
    Tendsto (fun k => c k * (sampleIndex (c k) (L k) t : ℝ)) U (𝓝 t) := by
  have hlen := tendsto_approx_length hε hx
  have hc0 : Tendsto c U (𝓝 0) := by
    exact squeeze_zero (fun k => (hc k).le) hcε hε
  have hfloor : Tendsto (fun k => c k * (⌊t / c k⌋₊ : ℝ)) U (𝓝 t) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun k => t - c k) (h := fun _ => t)
    · simpa using tendsto_const_nhds.sub hc0
    · exact tendsto_const_nhds
    · intro k
      have h := Nat.lt_floor_add_one (t / c k)
      have h' := (div_lt_iff₀ (hc k)).1 h
      nlinarith
    · intro k
      have h := Nat.floor_le (div_nonneg ht.1 (hc k).le)
      have h' := (le_div_iff₀ (hc k)).1 h
      nlinarith
  have hmin := hfloor.min hlen
  have hmin' : Tendsto (fun k => min (c k * (⌊t / c k⌋₊ : ℝ))
      (c k * (L k : ℝ))) U (𝓝 t) := by
    simpa only [min_eq_left ht.2] using hmin
  apply hmin'.congr
  intro k
  simp only [sampleIndex, Nat.cast_min, mul_min_of_nonneg _ _ (hc k).le]

private lemma dist_min_right_real (r s t : ℝ) :
    dist (min r s) (min r t) ≤ dist s t := by
  simp only [Real.dist_eq]
  rcases le_total r s with hrs | hrs
  · rw [min_eq_left hrs]
    rcases le_total r t with hrt | hrt
    · rw [min_eq_left hrt, sub_self, abs_zero]
      exact abs_nonneg _
    · rw [min_eq_right hrt, abs_of_nonneg (by linarith : 0 ≤ r - t),
        abs_of_nonneg (by linarith : 0 ≤ s - t)]
      linarith
  · rw [min_eq_right hrs]
    rcases le_total r t with hrt | hrt
    · rw [min_eq_left hrt, abs_of_nonpos (by linarith : s - r ≤ 0),
        abs_of_nonpos (by linarith : s - t ≤ 0)]
      linarith
    · rw [min_eq_right hrt]

private lemma exists_pathLimit {M : Type*} [MetricSpace M] [CompactSpace M]
    {a b : M} (U : Ultrafilter ℕ) {ε c : ℕ → ℝ} {L : ℕ → ℕ} {x : ℕ → ℕ → M}
    (hε : Tendsto ε U (𝓝 0)) (hc : ∀ k, 0 < c k) (hcε : ∀ k, c k ≤ ε k)
    (hx : ∀ k, IsApproxGeodesic a b (ε k) (c k) (L k) (x k)) :
    ∃ γ : ℝ → M, IsGeodesicPath γ (dist a b) ∧ γ 0 = a ∧ γ (dist a b) = b ∧
      (∀ t ∈ Icc 0 (dist a b),
        Tendsto (fun k => x k (sampleIndex (c k) (L k) t)) U (𝓝 (γ t))) ∧
      (∀ m : ℕ → ℕ, (∀ k, m k ≤ L k) → ∀ {t : ℝ}, t ∈ Icc 0 (dist a b) →
        Tendsto (fun k => c k * (m k : ℝ)) U (𝓝 t) →
        Tendsto (fun k => x k (m k)) U (𝓝 (γ t))) := by
  let γ := pathLimit U c L x
  have hlen := tendsto_approx_length hε hx
  have hsample (t : ℝ) :
      Tendsto (fun k => x k (sampleIndex (c k) (L k) t)) U (𝓝 (γ t)) := by
    exact (U.map fun k => x k (sampleIndex (c k) (L k) t)).le_nhds_lim
  have htime (t : ℝ) (ht : t ∈ Icc 0 (dist a b)) :
      Tendsto (fun k => c k * (sampleIndex (c k) (L k) t : ℝ)) U (𝓝 t) :=
    tendsto_sample_time hε hc hcε hx ht
  have harbitrary (m : ℕ → ℕ) (hm : ∀ k, m k ≤ L k) {t : ℝ}
      (ht : t ∈ Icc 0 (dist a b))
      (hmt : Tendsto (fun k => c k * (m k : ℝ)) U (𝓝 t)) :
      Tendsto (fun k => x k (m k)) U (𝓝 (γ t)) := by
    have herr : Tendsto (fun k =>
        |c k * (m k : ℝ) - c k * (sampleIndex (c k) (L k) t : ℝ)| + ε k)
        U (𝓝 0) := by
      simpa using (hmt.sub (htime t ht)).abs.add hε
    have hdist : Tendsto (fun k =>
        dist (x k (m k)) (x k (sampleIndex (c k) (L k) t))) U (𝓝 0) := by
      apply squeeze_zero (fun k => dist_nonneg) _ herr
      intro k
      exact (hx k).dist_le_abs (hc k).le (hm k) (min_le_right _ _)
    have hsampleDist : Tendsto (fun k =>
        dist (x k (sampleIndex (c k) (L k) t)) (γ t)) U (𝓝 0) := by
      have hconst : Tendsto (fun _ : ℕ => γ t) U (𝓝 (γ t)) := tendsto_const_nhds
      simpa using (hsample t).dist hconst
    apply tendsto_iff_dist_tendsto_zero.2
    apply squeeze_zero (fun k => dist_nonneg) _ (by simpa using hdist.add hsampleDist)
    intro k
    exact dist_triangle _ _ _
  have hstart : Tendsto (fun k => x k 0) U (𝓝 a) := by
    apply tendsto_iff_dist_tendsto_zero.2
    exact squeeze_zero (fun k => dist_nonneg) (fun k => (hx k).dist_zero) hε
  have hlast : Tendsto (fun k => x k (L k)) U (𝓝 b) := by
    apply tendsto_iff_dist_tendsto_zero.2
    exact squeeze_zero (fun k => dist_nonneg) (fun k => (hx k).dist_last) hε
  have hγ0 : γ 0 = a := by
    apply tendsto_nhds_unique _ hstart
    apply harbitrary (fun _ => 0) (fun k => Nat.zero_le (L k))
      ⟨le_rfl, dist_nonneg⟩
    simp
  have hγlast : γ (dist a b) = b := by
    apply tendsto_nhds_unique _ hlast
    exact harbitrary L (fun _ => le_rfl) ⟨dist_nonneg, le_rfl⟩ hlen
  have hdist {s t : ℝ} (hs : s ∈ Icc 0 (dist a b))
      (ht : t ∈ Icc 0 (dist a b)) (hst : s ≤ t) : dist (γ s) (γ t) ≤ t - s := by
    have hright : Tendsto (fun k =>
        c k * ((sampleIndex (c k) (L k) t : ℝ) - sampleIndex (c k) (L k) s) + ε k)
        U (𝓝 (t - s)) := by
      simpa only [mul_sub, add_zero] using ((htime t ht).sub (htime s hs)).add hε
    apply le_of_tendsto_of_tendsto ((hsample s).dist (hsample t)) hright
    filter_upwards [] with k
    apply (hx k).dist_le
    · apply min_le_min _ le_rfl
      apply Nat.floor_mono
      exact div_le_div_of_nonneg_right hst (hc k).le
    · exact min_le_right _ _
  have hordered : ∀ s ∈ Icc 0 (dist a b), ∀ t ∈ Icc 0 (dist a b), s ≤ t →
      dist (γ s) (γ t) = |s - t| := by
    intro s hs t ht hst
    rw [abs_of_nonpos (sub_nonpos.2 hst), neg_sub]
    apply le_antisymm (hdist hs ht hst)
    have h0s : dist a (γ s) ≤ s := by
      have h := hdist (show 0 ∈ Icc 0 (dist a b) from ⟨le_rfl, dist_nonneg⟩) hs hs.1
      rwa [hγ0, sub_zero] at h
    have htb : dist (γ t) b ≤ dist a b - t := by
      have h := hdist ht (show dist a b ∈ Icc 0 (dist a b) from
        ⟨dist_nonneg, le_rfl⟩) ht.2
      rwa [hγlast] at h
    have htri := dist_triangle4 a (γ s) (γ t) b
    linarith
  have hgeo : IsGeodesicPath γ (dist a b) := by
    intro s hs t ht
    rcases le_total s t with hst | hts
    · exact hordered s hs t ht hst
    · rw [dist_comm, abs_sub_comm]
      exact hordered t ht s hs hts
  exact ⟨γ, hgeo, hγ0, hγlast, fun t _ => hsample t, harbitrary⟩

/-- If there is at most one geodesic from `a` to `b`, then two approximate discrete geodesics from
`a` to `b` with the same small time step and small errors are uniformly close at equal times. -/
theorem exists_forall_isApproxGeodesic_dist_le {M : Type*} [MetricSpace M] [CompactSpace M]
    {a b : M}
    (huniq : ∀ γ γ' : ℝ → M, IsGeodesicPath γ (dist a b) → γ 0 = a →
      γ (dist a b) = b → IsGeodesicPath γ' (dist a b) → γ' 0 = a →
      γ' (dist a b) = b → ∀ t ∈ Icc 0 (dist a b), γ t = γ' t)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (c : ℝ) (L L' : ℕ) (x x' : ℕ → M), 0 < c → c ≤ ε →
      IsApproxGeodesic a b ε c L x → IsApproxGeodesic a b ε c L' x' →
      ∀ i, dist (x (min i L)) (x' (min i L')) ≤ δ := by
  by_contra h
  push Not at h
  let ε : ℕ → ℝ := fun k => 1 / (k + 1)
  have hεpos (k : ℕ) : 0 < ε k := by dsimp [ε]; positivity
  have hfail (k : ℕ) := h (ε k) (hεpos k)
  choose c L L' x x' hc hcε hx hx' i hi using hfail
  let U : Ultrafilter ℕ := hyperfilter ℕ
  have hU : (U : Filter ℕ) ≤ atTop := by
    dsimp [U]
    exact Nat.hyperfilter_le_atTop
  have hεtop : Tendsto ε atTop (𝓝 0) := by
    simpa [ε] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hε : Tendsto ε U (𝓝 0) := hεtop.mono_left hU
  obtain ⟨γ, hγgeo, hγ0, hγlast, hγsample, hγlim⟩ :=
    exists_pathLimit U hε hc hcε hx
  obtain ⟨γ', hγ'geo, hγ'0, hγ'last, hγ'sample, hγ'lim⟩ :=
    exists_pathLimit U hε hc hcε hx'
  let q : ℕ → ℝ := fun k => min (c k * (i k : ℝ)) (dist a b)
  have hqmem : Tendsto q U (𝓟 (Icc 0 (dist a b))) := by
    rw [tendsto_principal]
    filter_upwards [] with k
    exact ⟨le_min (mul_nonneg (hc k).le (Nat.cast_nonneg _)) dist_nonneg,
      min_le_right _ _⟩
  obtain ⟨t, ht, hq⟩ := isCompact_Icc.ultrafilter_le_nhds (U.map q) hqmem
  change Tendsto q U (𝓝 t) at hq
  have hconstℓ : Tendsto (fun _ : ℕ => dist a b) U (𝓝 (dist a b)) := tendsto_const_nhds
  have hconstt : Tendsto (fun _ : ℕ => t) U (𝓝 t) := tendsto_const_nhds
  have hclip (N : ℕ → ℕ)
      (hlen : Tendsto (fun k => c k * (N k : ℝ)) U (𝓝 (dist a b))) :
      Tendsto (fun k => dist (c k * ((min (i k) (N k) : ℕ) : ℝ)) (q k)) U (𝓝 0) := by
    have hdiff : Tendsto (fun k => dist (c k * (N k : ℝ)) (dist a b)) U (𝓝 0) := by
      simpa [Real.dist_eq] using (hlen.sub hconstℓ).abs
    apply squeeze_zero (fun k => dist_nonneg) _ hdiff
    intro k
    change dist (c k * ((min (i k) (N k) : ℕ) : ℝ))
      (min (c k * (i k : ℝ)) (dist a b)) ≤ dist (c k * (N k : ℝ)) (dist a b)
    simpa only [Nat.cast_min, mul_min_of_nonneg _ _ (hc k).le] using
      dist_min_right_real (c k * (i k : ℝ)) (c k * (N k : ℝ)) (dist a b)
  have htimeOfClip (N : ℕ → ℕ)
      (hlen : Tendsto (fun k => c k * (N k : ℝ)) U (𝓝 (dist a b))) :
      Tendsto (fun k => c k * ((min (i k) (N k) : ℕ) : ℝ)) U (𝓝 t) := by
    have hqdist : Tendsto (fun k => dist (q k) t) U (𝓝 0) := by
      simpa using hq.dist hconstt
    apply tendsto_iff_dist_tendsto_zero.2
    apply squeeze_zero (fun k => dist_nonneg) _ (by
      simpa only [add_zero] using (hclip N hlen).add hqdist)
    intro k
    exact dist_triangle (c k * ((min (i k) (N k) : ℕ) : ℝ)) (q k) t
  have hbad : Tendsto (fun k => x k (min (i k) (L k))) U (𝓝 (γ t)) :=
    hγlim (fun k => min (i k) (L k)) (fun k => min_le_right _ _) ht
      (htimeOfClip L (tendsto_approx_length hε hx))
  have hbad' : Tendsto (fun k => x' k (min (i k) (L' k))) U (𝓝 (γ' t)) :=
    hγ'lim (fun k => min (i k) (L' k)) (fun k => min_le_right _ _) ht
      (htimeOfClip L' (tendsto_approx_length hε hx'))
  have heq : γ t = γ' t := huniq γ γ' hγgeo hγ0 hγlast hγ'geo hγ'0 hγ'last t ht
  rw [heq] at hbad
  have hdist0 : Tendsto (fun k =>
      dist (x k (min (i k) (L k))) (x' k (min (i k) (L' k)))) U (𝓝 0) := by
    simpa using hbad.dist hbad'
  have hδ0 : δ ≤ 0 := ge_of_tendsto hdist0 (Eventually.of_forall fun k => (hi k).le)
  linarith

end BrownianMap

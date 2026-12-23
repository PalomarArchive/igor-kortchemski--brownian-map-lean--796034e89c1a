/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Quadrangulations.SeparatedTable
public import BrownianMap.Quadrangulations.Interpolation
public import BrownianMap.Quadrangulations.DistanceTable
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Order.OrderClosed
import all BrownianMap.Limits.DistanceTable

/-!
# Separation by two corners passes to the limit

We pass to the limit in the property of separation by two corners: if the interpolations of the
heights, labels and distances of tables with this property converge uniformly, with positive scales
and numbers of corners tending to infinity, then the limits have the property of separation by two
times.
-/

@[expose] public section

open Filter Topology Set BGW.ContinuumTrees.Coding
open scoped unitInterval

namespace BrownianMap

/-- The grid point of the largest corner not exceeding `N * s`. -/
private noncomputable def gridFloor (N : ℕ) (s : I) : I :=
  IsDistanceTableLimit.gridPoint N (IsDistanceTableLimit.floorCorner N s)
    (IsDistanceTableLimit.floorCorner_le N s)

private lemma tendsto_gridFloor {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) (s : I) :
    Tendsto (fun n => gridFloor (N n) s) atTop (𝓝 s) :=
  IsDistanceTableLimit.tendsto_floorCorner hN s

private lemma lt_of_gridPoint_lt {N i j : ℕ} (hi : i ≤ N) (hj : j ≤ N)
    (h : IsDistanceTableLimit.gridPoint N i hi <
      IsDistanceTableLimit.gridPoint N j hj) : i < j := by
  by_contra hle
  have hji : j ≤ i := Nat.le_of_not_lt hle
  exact not_lt.mpr (IsDistanceTableLimit.gridPoint_mono hji hj hi) h

private lemma floorCorner_le_of_gridFloor_lt {N k : ℕ} (hk : k ≤ N) {x : I}
    (h : gridFloor N x < IsDistanceTableLimit.gridPoint N k hk) :
    IsDistanceTableLimit.floorCorner N x ≤ k :=
  le_of_lt (lt_of_gridPoint_lt (IsDistanceTableLimit.floorCorner_le N x) hk h)

private lemma le_of_gridPoint_lt_gridFloor {N k : ℕ} (hk : k ≤ N) {x : I}
    (h : IsDistanceTableLimit.gridPoint N k hk < gridFloor N x) :
    k ≤ IsDistanceTableLimit.floorCorner N x :=
  le_of_lt (lt_of_gridPoint_lt hk (IsDistanceTableLimit.floorCorner_le N x) h)

private lemma exists_subseq_of_frequently {α : Type*} [TopologicalSpace α] [CompactSpace α]
    [FirstCountableTopology α] {u : ℕ → α} {P : ℕ → Prop} (h : ∃ᶠ n in atTop, P n) :
    ∃ (x : α) (ψ : ℕ → ℕ), Tendsto ψ atTop atTop ∧ Tendsto (u ∘ ψ) atTop (𝓝 x) ∧
      ∀ᶠ m in atTop, P (ψ m) := by
  let S : Set ℕ := {n | P n}
  have hne : (atTop ⊓ 𝓟 S).NeBot := frequently_mem_iff_neBot.mp h
  have : NeBot (atTop ⊓ 𝓟 S) := hne
  have hle : Filter.map u (atTop ⊓ 𝓟 S) ≤ 𝓟 (Set.univ : Set α) := by simp
  obtain ⟨x, -, hx⟩ := (isCompact_univ (X := α)).exists_mapClusterPt
    (f := atTop ⊓ 𝓟 S) (u := u) hle
  obtain ⟨ψ, hψ_u, hψ_l⟩ := hx.exists_seq_tendsto
  refine ⟨x, ψ, (tendsto_inf.mp hψ_l).1, hψ_u, ?_⟩
  have hψ_S : Tendsto ψ atTop (𝓟 S) := (tendsto_inf.mp hψ_l).2
  exact tendsto_principal.mp hψ_S

private lemma height_le_of_eventually_between
    {N : ℕ → ℕ} {H : ℕ → ℕ → ℕ} {a : ℕ → ℝ} {e : C(I, ℝ)}
    (he : Tendsto (fun n => a n • interpolate (N n) fun i => (H n i : ℝ)) atTop (𝓝 e))
    (ha : ∀ n, 0 < a n) (hN : Tendsto N atTop atTop) {k : ℕ → ℕ} {hk_le : ∀ n, k n ≤ N n}
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {w₀ x : I} {P : ℕ → ℕ → Prop}
    (hw : Tendsto (fun m => IsDistanceTableLimit.gridPoint (N (φ m)) (k (φ m))
      (hk_le (φ m))) atTop (𝓝 w₀))
    (hP : ∀ᶠ m in atTop, P (φ m) (IsDistanceTableLimit.floorCorner (N (φ m)) x))
    (hmin : ∀ᶠ m in atTop, ∀ q, P (φ m) q → H (φ m) (k (φ m)) ≤ H (φ m) q) :
    e w₀ ≤ e x := by
  have hH_w : Tendsto (fun m => a (φ m) * (H (φ m) (k (φ m)) : ℝ)) atTop (𝓝 (e w₀)) :=
    IsDistanceTableLimit.tendsto_height_corner_comp he hφ (r := k) (hrN := hk_le) hw
  have hx : Tendsto (fun m => gridFloor (N (φ m)) x) atTop (𝓝 x) :=
    (tendsto_gridFloor hN x).comp hφ
  have hH_x : Tendsto (fun m => a (φ m) * (H (φ m)
      (IsDistanceTableLimit.floorCorner (N (φ m)) x) : ℝ)) atTop (𝓝 (e x)) :=
    IsDistanceTableLimit.tendsto_height_corner_comp he hφ
      (r := fun n => IsDistanceTableLimit.floorCorner (N n) x)
      (hrN := fun n => IsDistanceTableLimit.floorCorner_le (N n) x) hx
  refine le_of_tendsto_of_tendsto hH_w hH_x ?_
  filter_upwards [hP, hmin] with m hmP hmmin
  have hle : H (φ m) (k (φ m)) ≤ H (φ m) (IsDistanceTableLimit.floorCorner (N (φ m)) x) :=
    hmmin _ hmP
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hle) (le_of_lt (ha (φ m)))

/-- **Separation by two corners passes to the limit.** Suppose that the interpolations of the
heights, labels and distances of tables with the property of separation by two corners converge
uniformly to `e`, `z` and `D`, when the numbers of corners tend to infinity and with positive
scales. Then `e`, `z` and `D` have the property of separation by two times. -/
theorem isSeparated_of_tendsto {N : ℕ → ℕ} {H : ℕ → ℕ → ℕ} {ℓ : ℕ → ℕ → ℤ}
    {d : ℕ → ℕ → ℕ → ℕ} {a b : ℕ → ℝ}
    (h : ∀ n, IsSeparatedTable (N n) (H n) (ℓ n) (d n)) (hN : Tendsto N atTop atTop)
    (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n) {e z : C(I, ℝ)} {D : C(I × I, ℝ)}
    (he : Tendsto (fun n => a n • interpolate (N n) fun i => (H n i : ℝ)) atTop (𝓝 e))
    (hz : Tendsto (fun n => b n • interpolate (N n) fun i => (ℓ n i : ℝ)) atTop (𝓝 z))
    (hD : Tendsto (fun n => b n • interpolate₂ (N n) fun i j => (d n i j : ℝ))
      atTop (𝓝 D)) :
    IsSeparated e z D := by
  intro r₁ r₂ s t hr₁ hr₂ hrt ⟨u, hu⟩
  let p₁ : ℕ → ℕ := fun n => IsDistanceTableLimit.floorCorner (N n) r₁
  let p₂ : ℕ → ℕ := fun n => IsDistanceTableLimit.floorCorner (N n) r₂
  let i : ℕ → ℕ := fun n => IsDistanceTableLimit.floorCorner (N n) s
  let j : ℕ → ℕ := fun n => IsDistanceTableLimit.floorCorner (N n) t
  let uc : ℕ → ℕ := fun n => IsDistanceTableLimit.floorCorner (N n) u
  have hp₁i : ∀ n, p₁ n ≤ i n := fun n => IsDistanceTableLimit.floorCorner_mono (N := N n) hr₁
  have hip₂ : ∀ n, i n ≤ p₂ n := fun n => IsDistanceTableLimit.floorCorner_mono (N := N n) hr₂
  have hp₂N : ∀ n, p₂ n ≤ N n := fun n => IsDistanceTableLimit.floorCorner_le _ _
  have hjN : ∀ n, j n ≤ N n := fun n => IsDistanceTableLimit.floorCorner_le _ _
  have hucN : ∀ n, uc n ≤ N n := fun n => IsDistanceTableLimit.floorCorner_le _ _
  have hjp : ∀ n, j n ≤ p₁ n ∨ p₂ n ≤ j n := by
    cases hrt with
    | inl h => exact fun n => Or.inl (IsDistanceTableLimit.floorCorner_mono (N := N n) h)
    | inr h => exact fun n => Or.inr (IsDistanceTableLimit.floorCorner_mono (N := N n) h)
  have hxu : Tendsto (fun n => IsDistanceTableLimit.gridPoint (N n) (uc n) (hucN n))
      atTop (𝓝 u) := tendsto_gridFloor hN u
  have hxs : Tendsto (fun n => IsDistanceTableLimit.gridPoint (N n) (i n)
      (IsDistanceTableLimit.floorCorner_le _ _)) atTop (𝓝 s) := tendsto_gridFloor hN s
  have hxt : Tendsto (fun n => IsDistanceTableLimit.gridPoint (N n) (j n)
      (IsDistanceTableLimit.floorCorner_le _ _)) atTop (𝓝 t) := tendsto_gridFloor hN t
  have hℓu : Tendsto (fun n => b n * (ℓ n (uc n) : ℝ)) atTop (𝓝 (z u)) :=
    IsDistanceTableLimit.tendsto_label_corner hz (r := uc) (hrN := hucN) hxu
  have hℓi : Tendsto (fun n => b n * (ℓ n (i n) : ℝ)) atTop (𝓝 (z s)) :=
    IsDistanceTableLimit.tendsto_label_corner hz
      (r := i) (hrN := fun n => IsDistanceTableLimit.floorCorner_le _ _) hxs
  have hdij : Tendsto (fun n => b n * (d n (i n) (j n) : ℝ)) atTop (𝓝 (D (s, t))) :=
    IsDistanceTableLimit.tendsto_dist_corner hD
      (r := i) (hrN := fun n => IsDistanceTableLimit.floorCorner_le _ _)
      (r' := j) (hr'N := fun n => IsDistanceTableLimit.floorCorner_le _ _) hxs hxt
  have hlim : Tendsto (fun n => b n * ((ℓ n (uc n) : ℝ) + (d n (i n) (j n) : ℝ))
      - b n * (ℓ n (i n) : ℝ)) atTop (𝓝 (z u + D (s, t) - z s)) := by
    simpa [mul_add] using (hℓu.add hdij).sub hℓi
  have hev_int : ∀ᶠ n in atTop, ℓ n (uc n) + (d n (i n) (j n) : ℤ) < ℓ n (i n) := by
    filter_upwards [hlim.eventually (Iio_mem_nhds (by linarith : z u + D (s, t) - z s < 0))]
      with n hn
    have hlt : b n * ((ℓ n (uc n) : ℝ) + (d n (i n) (j n) : ℝ)) < b n * (ℓ n (i n) : ℝ) := by
      linarith
    have hlt' : (ℓ n (uc n) : ℝ) + (d n (i n) (j n) : ℝ) < (ℓ n (i n) : ℝ) :=
      lt_of_mul_lt_mul_left hlt (le_of_lt (hb n))
    have hlt'' : ((ℓ n (uc n) + (d n (i n) (j n) : ℤ) : ℤ) : ℝ) < (ℓ n (i n) : ℝ) := by
      push_cast
      exact hlt'
    exact Int.cast_lt.mp hlt''
  let A₁ : ℕ → ℕ → Prop := fun n k => (d n (p₁ n) k : ℤ) = ℓ n (p₁ n) - ℓ n k
  let A₂ : ℕ → ℕ → Prop := fun n k => (d n (p₂ n) k : ℤ) = ℓ n (p₂ n) - ℓ n k
  let A₃ : ℕ → ℕ → Prop := fun n k =>
    p₁ n ≤ k ∧ k ≤ p₂ n ∧ ∀ q, p₁ n ≤ q → q ≤ k → H n k ≤ H n q
  let A₄ : ℕ → ℕ → Prop := fun n k =>
    p₁ n ≤ k ∧ k ≤ p₂ n ∧ ∀ q, k ≤ q → q ≤ p₂ n → H n k ≤ H n q
  let P : ℕ → ℕ → Prop := fun n k =>
    d n (i n) k + d n k (j n) = d n (i n) (j n) ∧
      (A₁ n k ∨ A₂ n k ∨ A₃ n k ∨ A₄ n k)
  have hex : ∀ n, ∃ k : ℕ, k ≤ N n ∧
      (ℓ n (uc n) + (d n (i n) (j n) : ℤ) < ℓ n (i n) → P n k) := by
    intro n
    by_cases hn : ℓ n (uc n) + (d n (i n) (j n) : ℤ) < ℓ n (i n)
    · obtain ⟨k, hk_le', hk_dist, hk_alt⟩ := h n (p₁ n) (p₂ n) (i n) (j n)
        (hp₁i n) (hip₂ n) (hp₂N n) (hjN n) (hjp n) ⟨uc n, hucN n, hn⟩
      refine ⟨k, hk_le', fun _ => ⟨hk_dist, ?_⟩⟩
      rcases hk_alt with h1 | h2 | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · rcases h3 with ⟨h31, h32, h33 | h33⟩
        · exact Or.inr (Or.inr (Or.inl ⟨h31, h32, h33⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨h31, h32, h33⟩))
    · exact ⟨0, Nat.zero_le _, fun h' => absurd h' hn⟩
  let k : ℕ → ℕ := fun n => Classical.choose (hex n)
  have hk_le : ∀ n, k n ≤ N n := fun n => (Classical.choose_spec (hex n)).1
  have hP : ∀ᶠ n in atTop, P n (k n) := by
    filter_upwards [hev_int] with n hn
    exact (Classical.choose_spec (hex n)).2 hn
  let w : ℕ → I := fun n => IsDistanceTableLimit.gridPoint (N n) (k n) (hk_le n)
  have hfreq : (∃ᶠ n in atTop, A₁ n (k n)) ∨ (∃ᶠ n in atTop, A₂ n (k n)) ∨
      (∃ᶠ n in atTop, A₃ n (k n)) ∨ (∃ᶠ n in atTop, A₄ n (k n)) := by
    have h : ∃ᶠ n in atTop, A₁ n (k n) ∨ A₂ n (k n) ∨ A₃ n (k n) ∨ A₄ n (k n) :=
      hP.frequently.mono fun n hn => hn.2
    rw [frequently_or_distrib, frequently_or_distrib, frequently_or_distrib] at h
    exact h
  have hDtri_of : ∀ (A : ℕ → ℕ → Prop), (∃ᶠ n in atTop, A n (k n)) →
      ∃ (w₀ : I) (ψ : ℕ → ℕ),
        Tendsto ψ atTop atTop ∧ Tendsto (fun m => w (ψ m)) atTop (𝓝 w₀) ∧
        (∀ᶠ m in atTop, A (ψ m) (k (ψ m))) ∧ D (s, w₀) + D (w₀, t) = D (s, t) := by
    intro A hA
    have hPA : ∃ᶠ n in atTop, P n (k n) ∧ A n (k n) := hP.and_frequently hA
    obtain ⟨w₀, ψ, hψ_top, hw_ψ, hψ_PA⟩ := exists_subseq_of_frequently (u := w) hPA
    have hψ_dist : ∀ᶠ m in atTop, d (ψ m) (i (ψ m)) (k (ψ m)) +
        d (ψ m) (k (ψ m)) (j (ψ m)) = d (ψ m) (i (ψ m)) (j (ψ m)) := by
      filter_upwards [hψ_PA] with m hm
      exact hm.1.1
    have hψ_A : ∀ᶠ m in atTop, A (ψ m) (k (ψ m)) := by
      filter_upwards [hψ_PA] with m hm
      exact hm.2
    have hxs_ψ : Tendsto (fun m => IsDistanceTableLimit.gridPoint (N (ψ m)) (i (ψ m))
        (IsDistanceTableLimit.floorCorner_le _ _)) atTop (𝓝 s) :=
      (IsDistanceTableLimit.tendsto_floorCorner hN s).comp hψ_top
    have hxt_ψ : Tendsto (fun m => IsDistanceTableLimit.gridPoint (N (ψ m)) (j (ψ m))
        (IsDistanceTableLimit.floorCorner_le _ _)) atTop (𝓝 t) :=
      (IsDistanceTableLimit.tendsto_floorCorner hN t).comp hψ_top
    have hDsw : Tendsto (fun m => b (ψ m) * (d (ψ m) (i (ψ m)) (k (ψ m)) : ℝ)) atTop
        (𝓝 (D (s, w₀))) :=
      IsDistanceTableLimit.tendsto_dist_corner_comp hD hψ_top
        (r := i) (hrN := fun n => IsDistanceTableLimit.floorCorner_le _ _)
        (r' := k) (hr'N := hk_le) hxs_ψ hw_ψ
    have hDwt : Tendsto (fun m => b (ψ m) * (d (ψ m) (k (ψ m)) (j (ψ m)) : ℝ)) atTop
        (𝓝 (D (w₀, t))) :=
      IsDistanceTableLimit.tendsto_dist_corner_comp hD hψ_top
        (r := k) (hrN := hk_le)
        (r' := j) (hr'N := fun n => IsDistanceTableLimit.floorCorner_le _ _) hw_ψ hxt_ψ
    have hDst : Tendsto (fun m => b (ψ m) * (d (ψ m) (i (ψ m)) (j (ψ m)) : ℝ)) atTop
        (𝓝 (D (s, t))) :=
      IsDistanceTableLimit.tendsto_dist_corner_comp hD hψ_top
        (r := i) (hrN := fun n => IsDistanceTableLimit.floorCorner_le _ _)
        (r' := j) (hr'N := fun n => IsDistanceTableLimit.floorCorner_le _ _) hxs_ψ hxt_ψ
    have hsum : Tendsto (fun m => b (ψ m) * (d (ψ m) (i (ψ m)) (k (ψ m)) : ℝ) +
        b (ψ m) * (d (ψ m) (k (ψ m)) (j (ψ m)) : ℝ)) atTop
        (𝓝 (D (s, w₀) + D (w₀, t))) := hDsw.add hDwt
    have hsum_eq : (fun m => b (ψ m) * (d (ψ m) (i (ψ m)) (k (ψ m)) : ℝ) +
        b (ψ m) * (d (ψ m) (k (ψ m)) (j (ψ m)) : ℝ)) =ᶠ[atTop]
        (fun m => b (ψ m) * (d (ψ m) (i (ψ m)) (j (ψ m)) : ℝ)) := by
      filter_upwards [hψ_dist] with m hm
      rw [← hm]
      push_cast
      ring
    refine ⟨w₀, ψ, hψ_top, hw_ψ, hψ_A, ?_⟩
    exact tendsto_nhds_unique (Tendsto.congr' hsum_eq hsum) hDst
  rcases hfreq with h1 | h2 | h3 | h4
  · obtain ⟨w₀, ψ, hψ_top, hw_ψ, hψ_A, hDtri⟩ := hDtri_of A₁ h1
    have hxr₁_ψ : Tendsto (fun m => IsDistanceTableLimit.gridPoint (N (ψ m)) (p₁ (ψ m))
        (IsDistanceTableLimit.floorCorner_le _ _)) atTop (𝓝 r₁) :=
      (IsDistanceTableLimit.tendsto_floorCorner hN r₁).comp hψ_top
    have hDp₁k : Tendsto (fun m => b (ψ m) * (d (ψ m) (p₁ (ψ m)) (k (ψ m)) : ℝ)) atTop
        (𝓝 (D (r₁, w₀))) :=
      IsDistanceTableLimit.tendsto_dist_corner_comp hD hψ_top
        (r := p₁) (hrN := fun n => IsDistanceTableLimit.floorCorner_le _ _)
        (r' := k) (hr'N := hk_le) hxr₁_ψ hw_ψ
    have hℓp₁ : Tendsto (fun m => b (ψ m) * (ℓ (ψ m) (p₁ (ψ m)) : ℝ)) atTop (𝓝 (z r₁)) :=
      IsDistanceTableLimit.tendsto_label_corner_comp hz hψ_top
        (r := p₁) (hrN := fun n => IsDistanceTableLimit.floorCorner_le _ _) hxr₁_ψ
    have hℓk : Tendsto (fun m => b (ψ m) * (ℓ (ψ m) (k (ψ m)) : ℝ)) atTop (𝓝 (z w₀)) :=
      IsDistanceTableLimit.tendsto_label_corner_comp hz hψ_top (r := k) (hrN := hk_le) hw_ψ
    have heq : (fun m => b (ψ m) * (d (ψ m) (p₁ (ψ m)) (k (ψ m)) : ℝ)) =ᶠ[atTop]
        (fun m => b (ψ m) * (ℓ (ψ m) (p₁ (ψ m)) : ℝ) - b (ψ m) * (ℓ (ψ m) (k (ψ m)) : ℝ)) := by
      filter_upwards [hψ_A] with m hm
      have hm' : (d (ψ m) (p₁ (ψ m)) (k (ψ m)) : ℝ) =
          (ℓ (ψ m) (p₁ (ψ m)) : ℝ) - (ℓ (ψ m) (k (ψ m)) : ℝ) := by
        exact_mod_cast hm
      calc b (ψ m) * (d (ψ m) (p₁ (ψ m)) (k (ψ m)) : ℝ)
          = b (ψ m) * ((ℓ (ψ m) (p₁ (ψ m)) : ℝ) - (ℓ (ψ m) (k (ψ m)) : ℝ)) := by rw [hm']
        _ = b (ψ m) * (ℓ (ψ m) (p₁ (ψ m)) : ℝ) - b (ψ m) * (ℓ (ψ m) (k (ψ m)) : ℝ) := by ring
    have hDeq : D (r₁, w₀) = z r₁ - z w₀ :=
      tendsto_nhds_unique (Tendsto.congr' heq hDp₁k) (hℓp₁.sub hℓk)
    exact ⟨w₀, hDtri, Or.inl hDeq⟩
  · obtain ⟨w₀, ψ, hψ_top, hw_ψ, hψ_A, hDtri⟩ := hDtri_of A₂ h2
    have hxr₂_ψ : Tendsto (fun m => IsDistanceTableLimit.gridPoint (N (ψ m)) (p₂ (ψ m))
        (IsDistanceTableLimit.floorCorner_le _ _)) atTop (𝓝 r₂) :=
      (IsDistanceTableLimit.tendsto_floorCorner hN r₂).comp hψ_top
    have hDp₂k : Tendsto (fun m => b (ψ m) * (d (ψ m) (p₂ (ψ m)) (k (ψ m)) : ℝ)) atTop
        (𝓝 (D (r₂, w₀))) :=
      IsDistanceTableLimit.tendsto_dist_corner_comp hD hψ_top
        (r := p₂) (hrN := fun n => IsDistanceTableLimit.floorCorner_le _ _)
        (r' := k) (hr'N := hk_le) hxr₂_ψ hw_ψ
    have hℓp₂ : Tendsto (fun m => b (ψ m) * (ℓ (ψ m) (p₂ (ψ m)) : ℝ)) atTop (𝓝 (z r₂)) :=
      IsDistanceTableLimit.tendsto_label_corner_comp hz hψ_top
        (r := p₂) (hrN := fun n => IsDistanceTableLimit.floorCorner_le _ _) hxr₂_ψ
    have hℓk : Tendsto (fun m => b (ψ m) * (ℓ (ψ m) (k (ψ m)) : ℝ)) atTop (𝓝 (z w₀)) :=
      IsDistanceTableLimit.tendsto_label_corner_comp hz hψ_top (r := k) (hrN := hk_le) hw_ψ
    have heq : (fun m => b (ψ m) * (d (ψ m) (p₂ (ψ m)) (k (ψ m)) : ℝ)) =ᶠ[atTop]
        (fun m => b (ψ m) * (ℓ (ψ m) (p₂ (ψ m)) : ℝ) - b (ψ m) * (ℓ (ψ m) (k (ψ m)) : ℝ)) := by
      filter_upwards [hψ_A] with m hm
      have hm' : (d (ψ m) (p₂ (ψ m)) (k (ψ m)) : ℝ) =
          (ℓ (ψ m) (p₂ (ψ m)) : ℝ) - (ℓ (ψ m) (k (ψ m)) : ℝ) := by
        exact_mod_cast hm
      calc b (ψ m) * (d (ψ m) (p₂ (ψ m)) (k (ψ m)) : ℝ)
          = b (ψ m) * ((ℓ (ψ m) (p₂ (ψ m)) : ℝ) - (ℓ (ψ m) (k (ψ m)) : ℝ)) := by rw [hm']
        _ = b (ψ m) * (ℓ (ψ m) (p₂ (ψ m)) : ℝ) - b (ψ m) * (ℓ (ψ m) (k (ψ m)) : ℝ) := by ring
    have hDeq : D (r₂, w₀) = z r₂ - z w₀ :=
      tendsto_nhds_unique (Tendsto.congr' heq hDp₂k) (hℓp₂.sub hℓk)
    exact ⟨w₀, hDtri, Or.inr (Or.inl hDeq)⟩
  · obtain ⟨w₀, ψ, hψ_top, hw_ψ, hψ_A, hDtri⟩ := hDtri_of A₃ h3
    have hψ_p₁k : ∀ᶠ m in atTop, p₁ (ψ m) ≤ k (ψ m) := by
      filter_upwards [hψ_A] with m hm
      exact hm.1
    have hψ_kp₂ : ∀ᶠ m in atTop, k (ψ m) ≤ p₂ (ψ m) := by
      filter_upwards [hψ_A] with m hm
      exact hm.2.1
    have hψ_min : ∀ᶠ m in atTop, ∀ q, p₁ (ψ m) ≤ q → q ≤ k (ψ m) →
        H (ψ m) (k (ψ m)) ≤ H (ψ m) q := by
      filter_upwards [hψ_A] with m hm
      exact hm.2.2
    have hxr₁_ψ : Tendsto (fun m => IsDistanceTableLimit.gridPoint (N (ψ m)) (p₁ (ψ m))
        (IsDistanceTableLimit.floorCorner_le _ _)) atTop (𝓝 r₁) :=
      (IsDistanceTableLimit.tendsto_floorCorner hN r₁).comp hψ_top
    have hxr₂_ψ : Tendsto (fun m => IsDistanceTableLimit.gridPoint (N (ψ m)) (p₂ (ψ m))
        (IsDistanceTableLimit.floorCorner_le _ _)) atTop (𝓝 r₂) :=
      (IsDistanceTableLimit.tendsto_floorCorner hN r₂).comp hψ_top
    have hge_r₁ : r₁ ≤ w₀ := by
      refine le_of_tendsto_of_tendsto hxr₁_ψ hw_ψ ?_
      filter_upwards [hψ_p₁k] with m hm
      exact IsDistanceTableLimit.gridPoint_mono hm
        (IsDistanceTableLimit.floorCorner_le _ _) (hk_le _)
    have hle_r₂ : w₀ ≤ r₂ := by
      refine le_of_tendsto_of_tendsto hw_ψ hxr₂_ψ ?_
      filter_upwards [hψ_kp₂] with m hm
      exact IsDistanceTableLimit.gridPoint_mono hm (hk_le _)
        (IsDistanceTableLimit.floorCorner_le _ _)
    have hle_of_lt : ∀ x : I, r₁ ≤ x → x < w₀ → e w₀ ≤ e x := by
      intro x hr₁x hxw
      have hx_lt : ∀ᶠ m in atTop, gridFloor (N (ψ m)) x < w (ψ m) :=
        ((tendsto_gridFloor hN x).comp hψ_top).eventually_lt hw_ψ hxw
      have hx_le_k : ∀ᶠ m in atTop, IsDistanceTableLimit.floorCorner (N (ψ m)) x ≤ k (ψ m) := by
        filter_upwards [hx_lt] with m hm
        exact floorCorner_le_of_gridFloor_lt (hk_le (ψ m)) hm
      have hP₃ : ∀ᶠ m in atTop, (fun n q => p₁ n ≤ q ∧ q ≤ k n) (ψ m)
          (IsDistanceTableLimit.floorCorner (N (ψ m)) x) := by
        filter_upwards [hx_le_k] with m hmx
        exact ⟨IsDistanceTableLimit.floorCorner_mono (N := N (ψ m)) hr₁x, hmx⟩
      have hmin₃ : ∀ᶠ m in atTop, ∀ q, (fun n q => p₁ n ≤ q ∧ q ≤ k n) (ψ m) q →
          H (ψ m) (k (ψ m)) ≤ H (ψ m) q := by
        filter_upwards [hψ_min] with m hm q hq
        exact hm q hq.1 hq.2
      exact height_le_of_eventually_between he ha hN hψ_top (P := fun n q => p₁ n ≤ q ∧ q ≤ k n)
        hw_ψ hP₃ hmin₃
    have hle_min : e w₀ ≤ intervalMin e r₁ w₀ := by
      refine le_intervalMin e r₁ w₀ ?_
      intro x hx
      have hx' : x ∈ Set.Icc r₁ w₀ := by
        rwa [Set.uIcc_of_le hge_r₁] at hx
      rcases eq_or_lt_of_le hx'.2 with hxw | hxw
      · rw [← hxw]
      · exact hle_of_lt x hx'.1 hxw
    have hmin_eq : e w₀ = intervalMin e r₁ w₀ :=
      le_antisymm hle_min (intervalMin_le_right e r₁ w₀)
    exact ⟨w₀, hDtri, Or.inr (Or.inr ⟨hge_r₁, hle_r₂, Or.inl hmin_eq⟩)⟩
  · obtain ⟨w₀, ψ, hψ_top, hw_ψ, hψ_A, hDtri⟩ := hDtri_of A₄ h4
    have hψ_p₁k : ∀ᶠ m in atTop, p₁ (ψ m) ≤ k (ψ m) := by
      filter_upwards [hψ_A] with m hm
      exact hm.1
    have hψ_kp₂ : ∀ᶠ m in atTop, k (ψ m) ≤ p₂ (ψ m) := by
      filter_upwards [hψ_A] with m hm
      exact hm.2.1
    have hψ_min : ∀ᶠ m in atTop, ∀ q, k (ψ m) ≤ q → q ≤ p₂ (ψ m) →
        H (ψ m) (k (ψ m)) ≤ H (ψ m) q := by
      filter_upwards [hψ_A] with m hm
      exact hm.2.2
    have hxr₁_ψ : Tendsto (fun m => IsDistanceTableLimit.gridPoint (N (ψ m)) (p₁ (ψ m))
        (IsDistanceTableLimit.floorCorner_le _ _)) atTop (𝓝 r₁) :=
      (IsDistanceTableLimit.tendsto_floorCorner hN r₁).comp hψ_top
    have hxr₂_ψ : Tendsto (fun m => IsDistanceTableLimit.gridPoint (N (ψ m)) (p₂ (ψ m))
        (IsDistanceTableLimit.floorCorner_le _ _)) atTop (𝓝 r₂) :=
      (IsDistanceTableLimit.tendsto_floorCorner hN r₂).comp hψ_top
    have hge_r₁ : r₁ ≤ w₀ := by
      refine le_of_tendsto_of_tendsto hxr₁_ψ hw_ψ ?_
      filter_upwards [hψ_p₁k] with m hm
      exact IsDistanceTableLimit.gridPoint_mono hm
        (IsDistanceTableLimit.floorCorner_le _ _) (hk_le _)
    have hle_r₂ : w₀ ≤ r₂ := by
      refine le_of_tendsto_of_tendsto hw_ψ hxr₂_ψ ?_
      filter_upwards [hψ_kp₂] with m hm
      exact IsDistanceTableLimit.gridPoint_mono hm (hk_le _)
        (IsDistanceTableLimit.floorCorner_le _ _)
    have hle_of_lt : ∀ x : I, x ≤ r₂ → w₀ < x → e w₀ ≤ e x := by
      intro x hx_r₂ hwx
      have hk_lt : ∀ᶠ m in atTop, w (ψ m) < gridFloor (N (ψ m)) x :=
        hw_ψ.eventually_lt ((tendsto_gridFloor hN x).comp hψ_top) hwx
      have hk_le_x : ∀ᶠ m in atTop, k (ψ m) ≤ IsDistanceTableLimit.floorCorner (N (ψ m)) x := by
        filter_upwards [hk_lt] with m hm
        exact le_of_gridPoint_lt_gridFloor (hk_le (ψ m)) hm
      have hP₄ : ∀ᶠ m in atTop, (fun n q => k n ≤ q ∧ q ≤ p₂ n) (ψ m)
          (IsDistanceTableLimit.floorCorner (N (ψ m)) x) := by
        filter_upwards [hk_le_x] with m hmx
        exact ⟨hmx, IsDistanceTableLimit.floorCorner_mono (N := N (ψ m)) hx_r₂⟩
      have hmin₄ : ∀ᶠ m in atTop, ∀ q, (fun n q => k n ≤ q ∧ q ≤ p₂ n) (ψ m) q →
          H (ψ m) (k (ψ m)) ≤ H (ψ m) q := by
        filter_upwards [hψ_min] with m hm q hq
        exact hm q hq.1 hq.2
      exact height_le_of_eventually_between he ha hN hψ_top (P := fun n q => k n ≤ q ∧ q ≤ p₂ n)
        hw_ψ hP₄ hmin₄
    have hle_min : e w₀ ≤ intervalMin e w₀ r₂ := by
      refine le_intervalMin e w₀ r₂ ?_
      intro x hx
      have hx' : x ∈ Set.Icc w₀ r₂ := by
        rwa [Set.uIcc_of_le hle_r₂] at hx
      rcases eq_or_lt_of_le hx'.1 with hxw | hxw
      · rw [hxw]
      · exact hle_of_lt x hx'.2 hxw
    have hmin_eq : e w₀ = intervalMin e w₀ r₂ :=
      le_antisymm hle_min (intervalMin_le_left e w₀ r₂)
    exact ⟨w₀, hDtri, Or.inr (Or.inr ⟨hge_r₁, hle_r₂, Or.inr hmin_eq⟩)⟩

end BrownianMap

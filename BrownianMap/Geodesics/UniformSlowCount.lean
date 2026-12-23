/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Geodesics.Confluence
public import BrownianMap.Geodesics.SlowCount
public import BrownianMap.Geodesics.SlowTime
public import BrownianMap.Geometry.GeodesicQuotient
public import BrownianMap.Identification.DistanceArray
public import BrownianMap.Limits.ArrayLaw
public import BrownianMap.Limits.LimitCode
public import BrownianMap.Limits.TripleLaw
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Geodesics between two typical points of a limit

We show that, in a limit of the rescaled contour, labels and distances of uniform trees, for
almost all pairs of times the points between them on a geodesic are unique up to distance zero,
and that along this geodesic, away from its starting point, the number of dyadic levels without
a full speed step of the label is small.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped unitInterval ENNReal

namespace BrownianMap

private noncomputable def firstHit (z : C(I, ℝ)) (r : ℝ) : I :=
  sInf {t : I | z t ≤ -r}

private lemma bddBelow_I_subset (s : Set I) : BddBelow s :=
  ⟨0, fun t _ => t.property.1⟩

private lemma firstHit_isFirstTime {z : C(I, ℝ)} {r : ℝ}
    (h0 : z 0 = 0) (hr : 0 ≤ r) {m : I} (hm : z m ≤ -r) :
    IsFirstTime z (firstHit z r) ∧ z (firstHit z r) = -r := by
  let S : Set I := {t : I | z t ≤ -r}
  have hne : S.Nonempty := ⟨m, hm⟩
  have hclosed : IsClosed S :=
    isClosed_le z.continuous continuous_const
  have hmem : firstHit z r ∈ S :=
    hclosed.csInf_mem hne (bddBelow_I_subset S)
  have hgt : ∀ u < firstHit z r, -r < z u := by
    intro u hu
    by_contra hnot
    have hle : z u ≤ -r := le_of_not_gt hnot
    have huS : u ∈ S := hle
    have hleu : firstHit z r ≤ u := csInf_le (bddBelow_I_subset S) huS
    exact not_le_of_gt hu hleu
  have heq : z (firstHit z r) = -r := by
    apply le_antisymm hmem
    by_contra hnot
    have hlt : z (firstHit z r) < -r := lt_of_not_ge hnot
    have hwpos : (0 : I) < firstHit z r := by
      by_contra hw
      have hw0 : firstHit z r = 0 := le_antisymm (le_of_not_gt hw) (firstHit z r).property.1
      rw [hw0, h0] at hlt
      linarith
    have h0le : (0 : I) ≤ firstHit z r := (firstHit z r).property.1
    have hiv := intermediate_value_Icc' (f := fun t : I => z t)
      h0le z.continuous.continuousOn (show -r ∈ Icc (z (firstHit z r)) (z 0) from
        ⟨hlt.le, by rw [h0]; linarith⟩)
    obtain ⟨u, huIcc, huz⟩ := hiv
    have huS : u ∈ S := by simp [S, huz]
    have hleu : firstHit z r ≤ u := csInf_le (bddBelow_I_subset S) huS
    have hult : u < firstHit z r := lt_of_le_of_ne huIcc.2 (by
      intro h
      subst h
      linarith)
    exact not_le_of_gt hult hleu
  refine ⟨?_, heq⟩
  intro p hp
  rw [heq]
  exact hgt p hp

private lemma firstHit_zero {z : C(I, ℝ)} (h0 : z 0 = 0) : firstHit z 0 = 0 := by
  let S : Set I := {t : I | z t ≤ -0}
  have hmem0 : (0 : I) ∈ S := by simp [S, h0]
  have hle : firstHit z 0 ≤ 0 := csInf_le (bddBelow_I_subset S) hmem0
  have hge : (0 : I) ≤ firstHit z 0 := (firstHit z 0).property.1
  exact le_antisymm hle hge

private lemma IsLimitCode.D_zero_m {e z : C(I, ℝ)} {D : C(I × I, ℝ)}
    (h : IsLimitCode e z D) {m : I} (hm : ∀ s : I, z m ≤ z s) :
    D (0, m) = -z m := by
  have hzm0 : z m ≤ 0 := by simpa [h.label_zero] using hm 0
  apply le_antisymm
  · have hle := h.le_add_sub 0 m (z m) m.property.1 (Or.inl (by
      intro r _ _; exact hm r))
    simp only [h.label_zero] at hle
    linarith
  · have hlow := h.abs_sub_le 0 m
    rw [h.label_zero, zero_sub, abs_of_nonneg (by linarith : 0 ≤ -z m)] at hlow
    exact hlow

private lemma IsLimitCode.D_min_eq_sub {e z : C(I, ℝ)} {D : C(I × I, ℝ)}
    (h : IsLimitCode e z D) {m : I} (hm : ∀ s : I, z m ≤ z s) (s : I) :
    D (m, s) = z s - z m := by
  have hlow := h.abs_sub_le m s
  rw [abs_of_nonpos (by linarith [hm s])] at hlow
  apply le_antisymm
  · by_cases hle : m ≤ s
    · have hup := h.le_add_sub m s (z m) hle (Or.inl (by intro r _ _; exact hm r))
      linarith
    · have hsm : s ≤ m := le_of_not_ge hle
      have hup := h.le_add_sub s m (z m) hsm (Or.inl (by intro r _ _; exact hm r))
      have hcomm : D (m, s) = D (s, m) := h.isPseudoDist.symm m s
      rw [hcomm]
      linarith
  · linarith

private lemma ennreal_ofReal_lt_add_iff {a b c : ℝ} (hb : 0 ≤ b) (hc : 0 < c) :
    ENNReal.ofReal a < ENNReal.ofReal b + ENNReal.ofReal c ↔ a < b + c := by
  rw [← ENNReal.ofReal_add hb hc.le]
  exact ENNReal.ofReal_lt_ofReal_iff (by linarith)

private lemma dyadic_mem_Icc {u Δ : ℝ} (hΔ : 0 ≤ Δ) {k i : ℕ}
    (hi : i ∈ Finset.Ioo ⌊2 ^ k * u⌋₊ ⌊2 ^ k * Δ⌋₊) :
    (i : ℝ) / 2 ^ k ∈ Icc 0 Δ ∧
      ((i : ℝ) - 1) / 2 ^ k ∈ Icc 0 Δ ∧
      ((i : ℝ) + 1) / 2 ^ k ∈ Icc 0 Δ := by
  rw [Finset.mem_Ioo] at hi
  obtain ⟨hlo, hhi⟩ := hi
  have hdpos : (0 : ℝ) < 2 ^ k := by positivity
  have hb : ((⌊2 ^ k * Δ⌋₊ : ℕ) : ℝ) ≤ 2 ^ k * Δ :=
    Nat.floor_le (by positivity)
  have hilt : (i : ℝ) < 2 ^ k * Δ :=
    lt_of_lt_of_le (by exact_mod_cast hhi) hb
  have hile : (i : ℝ) ≤ 2 ^ k * Δ := hilt.le
  have hi_pos : (1 : ℕ) ≤ i := by omega
  have hi_nonneg : (0 : ℝ) ≤ i := by positivity
  have hi1_nonneg : (0 : ℝ) ≤ (i : ℝ) - 1 := by
    have h1 : (1 : ℝ) ≤ i := by exact_mod_cast hi_pos
    linarith
  have hi1_le : (i : ℝ) + 1 ≤ 2 ^ k * Δ := by
    have hnat : i + 1 ≤ ⌊2 ^ k * Δ⌋₊ := Nat.succ_le_of_lt hhi
    have hreal : ((i + 1 : ℕ) : ℝ) ≤ ((⌊2 ^ k * Δ⌋₊ : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hreal
    linarith
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · positivity
  · rw [div_le_iff₀ hdpos]
    linarith
  · exact div_nonneg hi1_nonneg hdpos.le
  · rw [div_le_iff₀ hdpos]
    linarith
  · exact div_nonneg (by linarith) hdpos.le
  · rw [div_le_iff₀ hdpos]
    linarith

private noncomputable def concatPathsAux {M : Type*} (γ δ : ℝ → M) (L : ℝ) : ℝ → M :=
  fun t => if t ≤ L then γ t else δ (t - L)

private lemma isGeodesicPath_concatAux {M : Type*} [PseudoMetricSpace M] {γ δ : ℝ → M}
    {L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hγ : IsGeodesicPath γ L) (hδ : IsGeodesicPath δ R) (hjoin : γ L = δ 0)
    (htotal : dist (γ 0) (δ R) = L + R) :
    IsGeodesicPath (concatPathsAux γ δ L) (L + R) := by
  have key : ∀ u ∈ Icc 0 (L + R), ∀ v ∈ Icc 0 (L + R), u ≤ v →
      dist (concatPathsAux γ δ L u) (concatPathsAux γ δ L v) = |u - v| := by
    intro u hu v hv huv
    by_cases huL : u ≤ L
    · by_cases hvL : v ≤ L
      · simpa only [concatPathsAux, huL, hvL, ite_true] using
          hγ u ⟨hu.1, huL⟩ v ⟨hv.1, hvL⟩
      · have hvL' : L ≤ v := le_of_not_ge hvL
        simp only [concatPathsAux, huL, hvL, ite_true, ite_false]
        apply le_antisymm
        · calc
            dist (γ u) (δ (v - L)) ≤ dist (γ u) (γ L) + dist (γ L) (δ (v - L)) :=
              dist_triangle _ _ _
            _ = |u - L| + |(v - L) - 0| := by
              rw [hγ u ⟨hu.1, huL⟩ L ⟨hL, le_rfl⟩, hjoin,
                dist_comm (δ 0) (δ (v - L)),
                hδ (v - L) ⟨by linarith, by linarith [hv.2]⟩ 0 ⟨le_rfl, hR⟩]
            _ = v - u := by
              rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
              ring
            _ = |u - v| := by rw [abs_of_nonpos (by linarith)]; ring
        · have htri := dist_triangle4 (γ 0) (γ u) (δ (v - L)) (δ R)
          rw [htotal, hγ 0 ⟨le_rfl, hL⟩ u ⟨hu.1, huL⟩,
            hδ (v - L) ⟨by linarith, by linarith [hv.2]⟩ R ⟨hR, le_rfl⟩] at htri
          rw [zero_sub, abs_neg, abs_of_nonneg hu.1,
            abs_of_nonpos (show v - L - R ≤ 0 by linarith [hv.2])] at htri
          rw [abs_of_nonpos (by linarith)]
          linarith
    · have hvL : ¬v ≤ L := fun hv => huL (huv.trans hv)
      have huL' : L ≤ u := le_of_not_ge huL
      have hvL' : L ≤ v := le_of_not_ge hvL
      simp only [concatPathsAux, huL, hvL, ite_false]
      rw [hδ (u - L) ⟨by linarith, by linarith [hu.2]⟩
        (v - L) ⟨by linarith, by linarith [hv.2]⟩]
      congr 1
      ring
  intro u hu v hv
  rcases le_total u v with huv | hvu
  · exact key u hu v hv huv
  · rw [dist_comm, abs_sub_comm]
    exact key v hv u hu hvu

private lemma exists_geodesic_through_aux {M : Type*} [MetricSpace M] (hM : HasGeodesics M)
    {a b y : M} {t L : ℝ} (hL : L = dist a b) (ht : t ∈ Icc 0 L)
    (hda : dist a y = t) (hdb : dist y b = L - t) :
    ∃ γ : ℝ → M, IsGeodesicPath γ L ∧ γ 0 = a ∧ γ L = b ∧ γ t = y := by
  obtain ⟨γ₁, hγ₁, hγ₁0, hγ₁t⟩ := hM a y
  obtain ⟨γ₂, hγ₂, hγ₂0, hγ₂L⟩ := hM y b
  let L0 := dist a y
  let R0 := dist y b
  have hL0 : 0 ≤ L0 := dist_nonneg
  have hR0 : 0 ≤ R0 := dist_nonneg
  have hjoin : γ₁ L0 = γ₂ 0 := hγ₁t.trans hγ₂0.symm
  have htotal : dist (γ₁ 0) (γ₂ R0) = L0 + R0 := by
    rw [hγ₁0, hγ₂L, ← hL]
    dsimp [L0, R0]
    rw [hda, hdb]
    ring
  let γ := concatPathsAux γ₁ γ₂ L0
  have hγ0 : IsGeodesicPath γ (L0 + R0) :=
    isGeodesicPath_concatAux hL0 hR0 hγ₁ hγ₂ hjoin htotal
  have hLsum : L0 + R0 = L := by
    dsimp [L0, R0]
    rw [hda, hdb]
    ring
  refine ⟨γ, hLsum ▸ hγ0, ?_, ?_, ?_⟩
  · change (if (0 : ℝ) ≤ L0 then γ₁ 0 else γ₂ (0 - L0)) = a
    rw [ite_eq_left hL0]
    exact hγ₁0
  · by_cases hle : L ≤ L0
    · have hL0le : L0 ≤ L := by
        dsimp [L0]
        rw [hda]
        exact ht.2
      have hL0eq : L0 = L := le_antisymm hL0le hle
      have hyb : y = b := by
        apply dist_eq_zero.mp
        rw [hdb]
        have hzero : L - t = 0 := by rw [← hda]; linarith
        exact hzero
      have hγL0 : γ L0 = y := by
        change (if L0 ≤ L0 then γ₁ L0 else γ₂ (L0 - L0)) = y
        rw [ite_eq_left le_rfl]
        exact hγ₁t
      rw [show L = L0 from hL0eq.symm, hγL0, hyb]
    · have hsub : L - L0 = R0 := by dsimp [L0, R0]; rw [hda, hdb]
      change (if L ≤ L0 then γ₁ L else γ₂ (L - L0)) = b
      rw [ite_eq_right hle, hsub]
      exact hγ₂L
  · change (if t ≤ L0 then γ₁ t else γ₂ (t - L0)) = y
    have htL0 : t ≤ L0 := by dsimp [L0]; rw [hda]
    rw [ite_eq_left htL0]
    rw [← hda]
    exact hγ₁t

private lemma root_geodesic_unique
    {e z : C(I, ℝ)} {D : C(I × I, ℝ)} (hL : IsLimitCode e z D)
    (hroot : ∀ s u : I, D (0, s) = -z s → (∀ r ≤ u, z u ≤ z r) →
      z u = z s → D (s, u) = 0)
    {m : I} (hm : ∀ s : I, z m ≤ z s) :
    let c : PseudometricCode := ⟨D, hL.isPseudometricCode⟩
    ∀ γ γ' : ℝ → c.Quotient,
      IsGeodesicPath γ (dist (c.proj 0) (c.proj m)) → γ 0 = c.proj 0 →
        γ (dist (c.proj 0) (c.proj m)) = c.proj m →
        IsGeodesicPath γ' (dist (c.proj 0) (c.proj m)) → γ' 0 = c.proj 0 →
        γ' (dist (c.proj 0) (c.proj m)) = c.proj m →
        EqOn γ γ' (Icc 0 (dist (c.proj 0) (c.proj m))) := by
  intro c
  let τ : ℝ → I := firstHit z
  let Δ : ℝ := -z m
  have hz0 : z 0 = 0 := hL.label_zero
  have hΔ0 : 0 ≤ Δ := by
    have hzm0 : z m ≤ 0 := by simpa [hz0] using hm 0
    dsimp [Δ]
    linarith
  have hzm : z m = -Δ := by dsimp [Δ]; ring
  have hD0m : D (0, m) = Δ := by simpa [Δ] using hL.D_zero_m hm
  have hdist0m : dist (c.proj 0) (c.proj m) = Δ := by
    rw [PseudometricCode.dist_proj]
    exact hD0m
  have hτ : ∀ r ∈ Icc 0 Δ, IsFirstTime z (τ r) ∧ z (τ r) = -r := by
    intro r hr
    apply firstHit_isFirstTime hz0 hr.1
    rw [hzm]
    linarith [hr.2]
  have hγpow : ∀ (γ : ℝ → c.Quotient),
      IsGeodesicPath γ (dist (c.proj 0) (c.proj m)) → γ 0 = c.proj 0 →
        γ (dist (c.proj 0) (c.proj m)) = c.proj m →
        ∀ r ∈ Icc 0 Δ, γ r = c.proj (τ r) := by
    intro γ hγ hγ0 hγ1 r hr
    have hrL : r ∈ Icc 0 (dist (c.proj 0) (c.proj m)) := by rwa [hdist0m]
    obtain ⟨s, hs⟩ := c.proj_surjective (γ r)
    have hD0s : D (0, s) = r := by
      have h := hγ 0 ⟨le_rfl, dist_nonneg⟩ r hrL
      rw [hγ0, zero_sub, abs_neg, abs_of_nonneg hr.1] at h
      calc
        D (0, s) = dist (c.proj 0) (c.proj s) := (PseudometricCode.dist_proj c 0 s).symm
        _ = dist (c.proj 0) (γ r) := by rw [hs]
        _ = r := h
    have hDsm : D (s, m) = Δ - r := by
      have h := hγ r hrL (dist (c.proj 0) (c.proj m)) ⟨dist_nonneg, le_rfl⟩
      rw [hγ1, hdist0m] at h
      have h' : dist (γ r) (c.proj m) = Δ - r := by
        rw [h, abs_of_nonpos (by linarith [hr.2])]
        ring
      calc
        D (s, m) = dist (c.proj s) (c.proj m) := (PseudometricCode.dist_proj c s m).symm
        _ = dist (γ r) (c.proj m) := by rw [hs]
        _ = Δ - r := h'
    have hlow : -r ≤ z s := by
      have habs := hL.abs_sub_le 0 s
      rw [hL.label_zero, zero_sub, abs_neg] at habs
      have h := (abs_le.mp habs).1
      rw [hD0s] at h
      exact h
    have hup : z s ≤ -r := by
      have habs := hL.abs_sub_le s m
      have h := (abs_le.mp habs).2
      rw [hzm, hDsm] at h
      linarith
    have hzs : z s = -r := le_antisymm hup hlow
    have hDs0 : D (0, s) = -z s := by rw [hD0s, hzs]; ring
    have hminτ : ∀ r' ≤ τ r, z (τ r) ≤ z r' := by
      intro r' hr'
      rcases lt_or_eq_of_le hr' with hlt | rfl
      · exact (hτ r hr).1 r' hlt |>.le
      · exact le_rfl
    have hzτeq : z (τ r) = z s := by rw [(hτ r hr).2, hzs]
    have hzero := hroot s (τ r) hDs0 hminτ hzτeq
    exact hs.symm.trans (c.proj_eq_proj_iff.mpr hzero)
  intro γ γ' hγ hγ0 hγ1 hγ' hγ'0 hγ'1 r hr
  have hrΔ : r ∈ Icc 0 Δ := by rwa [hdist0m] at hr
  rw [hγpow γ hγ hγ0 hγ1 r hrΔ, hγpow γ' hγ' hγ'0 hγ'1 r hrΔ]

private lemma rootArray_hasThinSlices
    {e z : C(I, ℝ)} {D : C(I × I, ℝ)} (hL : IsLimitCode e z D)
    (hroot : ∀ s u : I, D (0, s) = -z s → (∀ r ≤ u, z u ≤ z r) →
      z u = z s → D (s, u) = 0)
    {m : I} (hm : ∀ s : I, z m ≤ z s) {V : I} {w : ℕ → I}
    (hw : DenseRange w) :
    let c : PseudometricCode := ⟨D, hL.isPseudometricCode⟩
    (DistanceArray.ofPoints
      ![PseudometricCode.proj c 0, PseudometricCode.proj c m, PseudometricCode.proj c V]
      (fun k => PseudometricCode.proj c (w k))).HasThinSlices := by
  intro c
  have hM : HasGeodesics c.Quotient := hL.hasGeodesics
  have hwM : DenseRange fun k => c.proj (w k) :=
    PseudometricCode.denseRange_proj_comp c hw
  refine (DistanceArray.hasThinSlices_ofPoints_iff (M := c.Quotient)
    (x := ![c.proj 0, c.proj m, c.proj V]) (w := fun k => c.proj (w k)) hM hwM).mpr ?_
  intro γ γ' hγ hγ0 hγ1 hγ' hγ'0 hγ'1
  exact root_geodesic_unique hL hroot hm γ γ' hγ hγ0 hγ1 hγ' hγ'0 hγ'1

private lemma slowCount_eq_card_of_pathDist (A : DistanceArray) (g : ℝ → ℝ)
    {u Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hA01 : A (.inl 0) (.inl 1) = Δ)
    (hpath : ∀ r ∈ Icc 0 Δ, A.pathDist r = ENNReal.ofReal (g r))
    (hg : ∀ r, 0 ≤ g r) (k : ℕ) :
    A.slowCount u k =
      ((Finset.Ioo ⌊2 ^ k * u⌋₊ ⌊2 ^ k * Δ⌋₊).filter fun i : ℕ =>
        g ((i : ℝ) / 2 ^ k) < g (((i : ℝ) - 1) / 2 ^ k) + 1 / 2 ^ k ∧
        g ((i : ℝ) / 2 ^ k) < g (((i : ℝ) + 1) / 2 ^ k) + 1 / 2 ^ k).card := by
  classical
  have hpowpos : (0 : ℝ) < 1 / 2 ^ k := by positivity
  rw [DistanceArray.slowCount]
  have hArewrite : ⌊2 ^ k * A (.inl 0) (.inl 1)⌋₊ = ⌊2 ^ k * Δ⌋₊ := by rw [hA01]
  rw [hArewrite]
  congr 1
  apply Finset.filter_congr
  intro i hi
  have hdy := dyadic_mem_Icc hΔ hi
  have hp0 := hpath _ hdy.1
  have hpm := hpath _ hdy.2.1
  have hpp := hpath _ hdy.2.2
  rw [hp0, hpm, hpp]
  rw [ennreal_ofReal_lt_add_iff (hg _) hpowpos,
    ennreal_ofReal_lt_add_iff (hg _) hpowpos]

private lemma rootArray_slowCount
    {e z : C(I, ℝ)} {D : C(I × I, ℝ)} (hL : IsLimitCode e z D)
    (hroot : ∀ s u : I, D (0, s) = -z s → (∀ r ≤ u, z u ≤ z r) →
      z u = z s → D (s, u) = 0)
    {m : I} (hm : ∀ s : I, z m ≤ z s) {V : I} {w : ℕ → I}
    (hw : DenseRange w) {β : ℝ}
    (hcountV : ∀ (τ : ℝ → I) (Δ : ℝ), IsLeast (range z) (-Δ) →
      (∀ r ∈ Icc 0 Δ, IsFirstTime z (τ r) ∧ z (τ r) = -r) → ∀ u : ℝ, 0 < u →
      Tendsto (fun k : ℕ => (((Finset.Ioo ⌊2 ^ k * u⌋₊ ⌊2 ^ k * Δ⌋₊).filter fun i : ℕ =>
        D (V, τ ((i : ℝ) / 2 ^ k)) < D (V, τ (((i : ℝ) - 1) / 2 ^ k)) + 1 / 2 ^ k ∧
        D (V, τ ((i : ℝ) / 2 ^ k)) < D (V, τ (((i : ℝ) + 1) / 2 ^ k)) + 1 / 2 ^ k).card : ℝ) *
        (2 : ℝ) ^ (-(1 - β) * k)) atTop (𝓝 0))
    {q : ℚ} (hq : 0 < (q : ℝ)) :
    let c : PseudometricCode := ⟨D, hL.isPseudometricCode⟩
    let A := DistanceArray.ofPoints
      ![PseudometricCode.proj c 0, PseudometricCode.proj c m, PseudometricCode.proj c V]
      (fun k => PseudometricCode.proj c (w k))
    Tendsto (fun k : ℕ => (A.slowCount (q : ℝ) k : ℝ) *
      (2 : ℝ) ^ (-(1 - β) * k)) atTop (𝓝 0) := by
  intro c A
  let τ : ℝ → I := firstHit z
  let Δ : ℝ := -z m
  have hz0 : z 0 = 0 := hL.label_zero
  have hΔ0 : 0 ≤ Δ := by
    have hzm0 : z m ≤ 0 := by simpa [hz0] using hm 0
    dsimp [Δ]
    linarith
  have hzm : z m = -Δ := by dsimp [Δ]; ring
  have hD0m : D (0, m) = Δ := by simpa [Δ] using hL.D_zero_m hm
  have hdist0m : dist (c.proj 0) (c.proj m) = Δ := by
    rw [PseudometricCode.dist_proj]
    exact hD0m
  have hτ : ∀ r ∈ Icc 0 Δ, IsFirstTime z (τ r) ∧ z (τ r) = -r := by
    intro r hr
    apply firstHit_isFirstTime hz0 hr.1
    rw [hzm]
    linarith [hr.2]
  have hleast : IsLeast (range z) (-Δ) := by
    refine ⟨⟨m, ?_⟩, ?_⟩
    · simp [Δ]
    · rintro _ ⟨s, rfl⟩
      simp [Δ]
      exact hm s
  have hM : HasGeodesics c.Quotient := hL.hasGeodesics
  have hwM : DenseRange fun k => c.proj (w k) :=
    PseudometricCode.denseRange_proj_comp c hw
  have hthin : (DistanceArray.ofPoints
      ![c.proj 0, c.proj m, c.proj V] (fun k => c.proj (w k))).HasThinSlices := by
    simpa using rootArray_hasThinSlices hL hroot hm hw (V := V)
  have huniq := (DistanceArray.hasThinSlices_ofPoints_iff (M := c.Quotient)
    (x := ![c.proj 0, c.proj m, c.proj V]) (w := fun k => c.proj (w k))
    hM hwM).mp hthin
  let γ : ℝ → c.Quotient := fun r => c.proj (τ r)
  have hγΔ : IsGeodesicPath γ Δ := hL.isGeodesicPath hτ
  have hγ : IsGeodesicPath γ (dist (c.proj 0) (c.proj m)) := by
    rwa [hdist0m]
  have hγ0 : γ 0 = c.proj 0 := by
    dsimp [γ, τ]
    rw [firstHit_zero hz0]
  have hτΔ : z (τ Δ) = -Δ := (hτ Δ ⟨hΔ0, le_rfl⟩).2
  have hDmτ : D (m, τ Δ) = 0 := by
    rw [hL.D_min_eq_sub hm (τ Δ), hτΔ, hzm]
    ring
  have hγ1 : γ (dist (c.proj 0) (c.proj m)) = c.proj m := by
    rw [hdist0m]
    dsimp [γ]
    rw [c.proj_eq_proj_iff]
    rw [hL.isPseudoDist.symm (τ Δ) m]
    exact hDmτ
  have huniq' : ∀ γ' : ℝ → c.Quotient,
      IsGeodesicPath γ' (dist (c.proj 0) (c.proj m)) → γ' 0 = c.proj 0 →
        γ' (dist (c.proj 0) (c.proj m)) = c.proj m →
        EqOn γ' γ (Icc 0 (dist (c.proj 0) (c.proj m))) := by
    intro γ' hγ' hγ'0 hγ'1
    exact (huniq γ γ' hγ hγ0 hγ1 hγ' hγ'0 hγ'1).symm
  have hpath : ∀ r ∈ Icc 0 Δ, A.pathDist r = ENNReal.ofReal (D (V, τ r)) := by
    intro r hr
    have hr' : r ∈ Icc 0 (dist (c.proj 0) (c.proj m)) := by rwa [hdist0m]
    have hpd := DistanceArray.pathDist_ofPoints (M := c.Quotient)
      (x := ![c.proj 0, c.proj m, c.proj V]) (w := fun k => c.proj (w k))
      hM hwM hγ hγ0 hγ1 huniq' hr'
    have hdistV : dist (c.proj V) (γ r) = D (V, τ r) := by
      dsimp [γ]
    simpa [A, hdistV] using hpd
  have hg : ∀ r : ℝ, 0 ≤ D (V, τ r) := by
    intro r
    rw [← PseudometricCode.dist_proj c V (τ r)]
    exact dist_nonneg
  have hA01 : A (.inl 0) (.inl 1) = Δ := by
    simp [A, DistanceArray.ofPoints, hdist0m]
  have heq := fun k : ℕ => slowCount_eq_card_of_pathDist A (fun r => D (V, τ r))
    (u := (q : ℝ)) hΔ0 hA01 hpath hg k
  have hmain := hcountV τ Δ hleast hτ (q : ℝ) hq
  refine Tendsto.congr' (Eventually.of_forall fun k => ?_) hmain
  change _ = (A.slowCount (q : ℝ) k : ℝ) * (2 : ℝ) ^ (-(1 - β) * k)
  rw [heq k]

private def GoodArray (β : ℝ) (A : DistanceArray) : Prop :=
  A.HasThinSlices ∧ ∀ q : ℚ, 0 < (q : ℝ) →
    Tendsto (fun k : ℕ => (A.slowCount (q : ℝ) k : ℝ) *
      (2 : ℝ) ^ (-(1 - β) * k)) atTop (𝓝 0)

private lemma measurableSet_goodArray (β : ℝ) :
    MeasurableSet {A : DistanceArray | GoodArray β A} := by
  classical
  have htend : ∀ q : ℚ, MeasurableSet {A : DistanceArray |
      0 < (q : ℝ) → Tendsto (fun k : ℕ => (A.slowCount (q : ℝ) k : ℝ) *
        (2 : ℝ) ^ (-(1 - β) * k)) atTop (𝓝 0)} := by
    intro q
    by_cases hq : 0 < (q : ℝ)
    · have hset : {A : DistanceArray | 0 < (q : ℝ) →
          Tendsto (fun k : ℕ => (A.slowCount (q : ℝ) k : ℝ) *
            (2 : ℝ) ^ (-(1 - β) * k)) atTop (𝓝 0)} =
          {A : DistanceArray | Tendsto (fun k : ℕ => (A.slowCount (q : ℝ) k : ℝ) *
            (2 : ℝ) ^ (-(1 - β) * k)) atTop (𝓝 0)} := by
        ext A
        simp [hq]
      rw [hset]
      have hmeas : ∀ k : ℕ, Measurable fun A : DistanceArray =>
          (A.slowCount (q : ℝ) k : ℝ) * (2 : ℝ) ^ (-(1 - β) * k) := by
        intro k
        refine Measurable.mul ?_ measurable_const
        exact measurable_from_nat.comp (DistanceArray.measurable_slowCount (q : ℝ) k)
      exact measurableSet_tendsto (𝓝 (0 : ℝ)) hmeas
    · have hset : {A : DistanceArray | 0 < (q : ℝ) →
          Tendsto (fun k : ℕ => (A.slowCount (q : ℝ) k : ℝ) *
            (2 : ℝ) ^ (-(1 - β) * k)) atTop (𝓝 0)} = Set.univ := by
        ext A
        simp [hq]
      rw [hset]
      exact MeasurableSet.univ
  have hset : {A : DistanceArray | GoodArray β A} =
      {A : DistanceArray | A.HasThinSlices} ∩
        ⋂ q : ℚ, {A : DistanceArray | 0 < (q : ℝ) →
          Tendsto (fun k : ℕ => (A.slowCount (q : ℝ) k : ℝ) *
            (2 : ℝ) ^ (-(1 - β) * k)) atTop (𝓝 0)} := by
    ext A
    simp [GoodArray]
  rw [hset]
  exact DistanceArray.measurableSet_hasThinSlices.inter (MeasurableSet.iInter htend)

private abbrev TripleSpace := C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)
private abbrev SeqSpace := Fin 3 ⊕ ℕ → I

private def marksL (minTime : C(I, ℝ) → I) (q : TripleSpace × SeqSpace) :
    Fin 3 ⊕ ℕ → I :=
  Sum.elim (![ (0 : I), minTime q.1.2.1, q.2 (Sum.inl 2)] : Fin 3 → I)
    (fun k => q.2 (Sum.inr k))

private def marksR (minTime : C(I, ℝ) → I) (q : TripleSpace × SeqSpace) :
    Fin 3 ⊕ ℕ → I :=
  Sum.elim (![q.2 (Sum.inl 0), q.2 (Sum.inl 1), minTime q.1.2.1] : Fin 3 → I)
    (fun k => q.2 (Sum.inr k))

private def arrayL (minTime : C(I, ℝ) → I) (q : TripleSpace × SeqSpace) : DistanceArray :=
  fun i j => q.1.2.2 (marksL minTime q i, marksL minTime q j)

private def arrayR (minTime : C(I, ℝ) → I) (q : TripleSpace × SeqSpace) : DistanceArray :=
  fun i j => q.1.2.2 (marksR minTime q i, marksR minTime q j)

private lemma measurable_marksL {minTime : C(I, ℝ) → I} (hm : Measurable minTime) :
    Measurable (marksL minTime) := by
  have hz : Measurable fun q : TripleSpace × SeqSpace => q.1.2.1 := by fun_prop
  have hseq : ∀ i : Fin 3 ⊕ ℕ,
      Measurable fun q : TripleSpace × SeqSpace => q.2 i := fun i => by fun_prop
  apply measurable_pi_iff.mpr
  intro i
  cases i with
  | inl j =>
      fin_cases j
      · simp [marksL]
      · exact hm.comp hz
      · simpa [marksL] using hseq (Sum.inl 2)
  | inr k =>
      simpa [marksL] using hseq (Sum.inr k)

private lemma measurable_marksR {minTime : C(I, ℝ) → I} (hm : Measurable minTime) :
    Measurable (marksR minTime) := by
  have hz : Measurable fun q : TripleSpace × SeqSpace => q.1.2.1 := by fun_prop
  have hseq : ∀ i : Fin 3 ⊕ ℕ,
      Measurable fun q : TripleSpace × SeqSpace => q.2 i := fun i => by fun_prop
  apply measurable_pi_iff.mpr
  intro i
  cases i with
  | inl j =>
      fin_cases j
      · simpa [marksR] using hseq (Sum.inl 0)
      · simpa [marksR] using hseq (Sum.inl 1)
      · exact hm.comp hz
  | inr k =>
      simpa [marksR] using hseq (Sum.inr k)

private lemma measurable_arrayL {minTime : C(I, ℝ) → I} (hm : Measurable minTime) :
    Measurable (arrayL minTime) := by
  have hD : Measurable fun q : TripleSpace × SeqSpace => q.1.2.2 :=
    measurable_snd.comp (measurable_snd.comp measurable_fst)
  have hg := measurable_marksL hm
  apply measurable_pi_iff.mpr
  intro i
  apply measurable_pi_iff.mpr
  intro j
  have hgi : Measurable fun q : TripleSpace × SeqSpace => marksL minTime q i :=
    (measurable_pi_apply i).comp hg
  have hgj : Measurable fun q : TripleSpace × SeqSpace => marksL minTime q j :=
    (measurable_pi_apply j).comp hg
  exact continuous_eval.measurable.comp (hD.prodMk (hgi.prodMk hgj))

private lemma measurable_arrayR {minTime : C(I, ℝ) → I} (hm : Measurable minTime) :
    Measurable (arrayR minTime) := by
  have hD : Measurable fun q : TripleSpace × SeqSpace => q.1.2.2 :=
    measurable_snd.comp (measurable_snd.comp measurable_fst)
  have hg := measurable_marksR hm
  apply measurable_pi_iff.mpr
  intro i
  apply measurable_pi_iff.mpr
  intro j
  have hgi : Measurable fun q : TripleSpace × SeqSpace => marksR minTime q i :=
    (measurable_pi_apply i).comp hg
  have hgj : Measurable fun q : TripleSpace × SeqSpace => marksR minTime q j :=
    (measurable_pi_apply j).comp hg
  exact continuous_eval.measurable.comp (hD.prodMk (hgi.prodMk hgj))

private lemma arrayL_eq_ofPoints {e z : C(I, ℝ)} {D : C(I × I, ℝ)}
    (hL : IsLimitCode e z D) (minTime : C(I, ℝ) → I) (w : SeqSpace) :
    let c : PseudometricCode := ⟨D, hL.isPseudometricCode⟩
    arrayL minTime ((e, z, D), w) = DistanceArray.ofPoints
      ![c.proj 0, c.proj (minTime z), c.proj (w (Sum.inl 2))]
      (fun k => c.proj (w (Sum.inr k))) := by
  intro c
  have hself : ∀ s : I, D (s, s) = 0 := hL.isPseudoDist.self
  ext i j
  cases i with
  | inl i =>
      fin_cases i <;> cases j with
      | inl j => fin_cases j <;>
          simp [arrayL, marksL, DistanceArray.ofPoints, c, hself]
      | inr j => simp [arrayL, marksL, DistanceArray.ofPoints, c]
  | inr i =>
      cases j with
      | inl j => fin_cases j <;> simp [arrayL, marksL, DistanceArray.ofPoints, c]
      | inr j => simp [arrayL, marksL, DistanceArray.ofPoints, c]

private lemma arrayR_eq_ofPoints {e z : C(I, ℝ)} {D : C(I × I, ℝ)}
    (hL : IsLimitCode e z D) (minTime : C(I, ℝ) → I) (w : SeqSpace) :
    let c : PseudometricCode := ⟨D, hL.isPseudometricCode⟩
    arrayR minTime ((e, z, D), w) = DistanceArray.ofPoints
      ![c.proj (w (Sum.inl 0)), c.proj (w (Sum.inl 1)), c.proj (minTime z)]
      (fun k => c.proj (w (Sum.inr k))) := by
  intro c
  have hself : ∀ s : I, D (s, s) = 0 := hL.isPseudoDist.self
  ext i j
  cases i with
  | inl i =>
      fin_cases i <;> cases j with
      | inl j => fin_cases j <;>
          simp [arrayR, marksR, DistanceArray.ofPoints, c, hself]
      | inr j => simp [arrayR, marksR, DistanceArray.ofPoints, c]
  | inr i =>
      cases j with
      | inl j => fin_cases j <;> simp [arrayR, marksR, DistanceArray.ofPoints, c]
      | inr j => simp [arrayR, marksR, DistanceArray.ofPoints, c]

private lemma ae_exists_mem_open_infinitePi (U : Set I) (hU : IsOpen U)
    (hUne : U.Nonempty) :
    let ν : Measure SeqSpace := Measure.infinitePi (fun _ : Fin 3 ⊕ ℕ => (volume : Measure I))
    ∀ᵐ w ∂ν, ∃ k : ℕ, w (Sum.inr k) ∈ U := by
  intro ν
  let s : ℕ → Finset (Fin 3 ⊕ ℕ) := fun n => (Finset.range n).image (fun k => Sum.inr k)
  let B : ℕ → Set SeqSpace := fun n => Set.pi (↑(s n)) (fun _ => Uᶜ)
  have hmeasB : ∀ n, MeasurableSet (B n) := by
    intro n
    exact MeasurableSet.pi (Finset.countable_toSet _) (fun _ _ => hU.measurableSet.compl)
  have hBmeasure : ∀ n, ν (B n) = (volume Uᶜ) ^ n := by
    intro n
    change Measure.infinitePi (fun _ : Fin 3 ⊕ ℕ => (volume : Measure I))
      (Set.pi (s n) (fun _ : Fin 3 ⊕ ℕ => Uᶜ)) = (volume Uᶜ) ^ n
    rw [Measure.infinitePi_pi (μ := fun _ : Fin 3 ⊕ ℕ => (volume : Measure I))
      (fun _ _ => hU.measurableSet.compl)]
    have hinj : Function.Injective (fun k : ℕ => (Sum.inr k : Fin 3 ⊕ ℕ)) :=
      fun _ _ h => Sum.inr.inj h
    have hcard : (s n).card = n := by
      simp [s, Finset.card_image_of_injective _ hinj]
    simp [Finset.prod_const, hcard]
  have hBmem : ∀ (n : ℕ) (w : SeqSpace), w ∈ B n ↔ ∀ k < n, w (Sum.inr k) ∉ U := by
    intro n w
    simp [B, s, Set.mem_pi]
  have hanti : Antitone B := by
    intro n m hnm w hw
    rw [hBmem] at hw ⊢
    intro k hk
    exact hw k (lt_of_lt_of_le hk hnm)
  have htend := tendsto_measure_iInter_atTop (μ := ν) (s := B)
    (fun n => (hmeasB n).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  have hne0 : volume U ≠ 0 := isOpenPosMeasure_volume_unitInterval.open_pos U hU hUne
  have hcompl : volume Uᶜ = 1 - volume U := by
    rw [measure_compl hU.measurableSet (measure_ne_top _ _), measure_univ]
  have hlt : volume Uᶜ < 1 := by
    rw [hcompl]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hne0
  have hpow : Tendsto (fun n : ℕ => (volume Uᶜ) ^ n) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt
  have hlim : Tendsto (fun n : ℕ => ν (B n)) atTop (𝓝 (ν (⋂ n, B n))) := htend
  have hfun : (fun n : ℕ => ν (B n)) = fun n : ℕ => (volume Uᶜ) ^ n := by
    funext n
    exact hBmeasure n
  rw [hfun] at hlim
  have hzero : ν (⋂ n, B n) = 0 := tendsto_nhds_unique hlim hpow
  rw [ae_iff]
  have hset : {w : SeqSpace | ¬ ∃ k : ℕ, w (Sum.inr k) ∈ U} = ⋂ n, B n := by
    ext w
    constructor
    · intro hw
      rw [Set.mem_iInter]
      intro n
      rw [hBmem]
      intro k _
      exact fun hk => hw ⟨k, hk⟩
    · intro hw
      rintro ⟨k, hk⟩
      have hmem : w ∈ B (k + 1) := Set.mem_iInter.mp hw (k + 1)
      rw [hBmem] at hmem
      exact hmem k (Nat.lt_succ_self k) hk
  rw [hset]
  exact hzero

private lemma ae_denseRange_infinitePi :
    let ν : Measure SeqSpace := Measure.infinitePi (fun _ : Fin 3 ⊕ ℕ => (volume : Measure I))
    ∀ᵐ w ∂ν, DenseRange fun k : ℕ => w (Sum.inr k) := by
  intro ν
  obtain ⟨b, hbc, hbempty, hbasis⟩ := TopologicalSpace.exists_countable_basis I
  have hbne : b.Nonempty := by
    have h0 : (0 : I) ∈ (⋃₀ b : Set I) := by
      rw [hbasis.sUnion_eq]
      exact Set.mem_univ _
    rcases Set.mem_sUnion.mp h0 with ⟨U, hUb, -⟩
    exact ⟨U, hUb⟩
  obtain ⟨e, he⟩ := hbc.exists_eq_range hbne
  have hne : ∀ n : ℕ, (e n : Set I).Nonempty := by
    intro n
    have hen : e n ∈ b := by rw [he]; exact Set.mem_range_self n
    rw [Set.nonempty_iff_ne_empty]
    intro h
    exact hbempty (by simpa [h] using hen)
  have hall : ∀ᵐ w ∂ν, ∀ n : ℕ, ∃ k : ℕ, w (Sum.inr k) ∈ (e n : Set I) := by
    refine ae_all_iff.mpr fun n => ?_
    have hen : e n ∈ b := by rw [he]; exact Set.mem_range_self n
    exact ae_exists_mem_open_infinitePi (e n) (hbasis.isOpen hen) (hne n)
  filter_upwards [hall] with w hw
  rw [Metric.denseRange_iff]
  intro x r hr
  have hxball : x ∈ Metric.ball x r := Metric.mem_ball_self hr
  obtain ⟨U, hUb, hxU, hUsub⟩ := hbasis.exists_subset_of_mem_open hxball Metric.isOpen_ball
  have hUm : U ∈ Set.range e := by rw [← he]; exact hUb
  rcases hUm with ⟨n, rfl⟩
  obtain ⟨k, hk⟩ := hw n
  refine ⟨k, ?_⟩
  have hkball : w (Sum.inr k) ∈ Metric.ball x r := hUsub hk
  simpa [Metric.mem_ball, dist_comm] using hkball

private lemma measurePreserving_sumPiEquivProdPi_infinitePi
    (ι κ : Type*) [Countable ι] [Countable κ] :
    MeasurePreserving
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ κ => I)).symm
      ((Measure.infinitePi fun _ : ι => (volume : Measure I)).prod
        (Measure.infinitePi fun _ : κ => (volume : Measure I)))
      (Measure.infinitePi fun _ : ι ⊕ κ => (volume : Measure I)) := by
  classical
  let e := MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ κ => I)
  refine ⟨e.symm.measurable, ?_⟩
  apply Measure.eq_infinitePi
  intro s t ht
  let s₁ : Finset ι := s.preimage Sum.inl (by intro a _ b _ h; exact Sum.inl.inj h)
  let s₂ : Finset κ := s.preimage Sum.inr (by intro a _ b _ h; exact Sum.inr.inj h)
  have hset : e.symm ⁻¹' Set.pi (↑s) t =
      (Set.pi (↑s₁) (fun i => t (Sum.inl i))) ×ˢ
        (Set.pi (↑s₂) (fun j => t (Sum.inr j))) := by
    ext p
    rcases p with ⟨f, g⟩
    have hleft : ∀ a : ι, e.symm (f, g) (Sum.inl a) = f a := by
      intro a
      change Sum.rec f g (Sum.inl a) = f a
      rfl
    have hright : ∀ b : κ, e.symm (f, g) (Sum.inr b) = g b := by
      intro b
      change Sum.rec f g (Sum.inr b) = g b
      rfl
    simp [s₁, s₂, Set.mem_pi, hleft, hright]
  rw [Measure.map_apply e.symm.measurable
    (MeasurableSet.pi s.countable_toSet (fun i _ => ht i)), hset, Measure.prod_prod,
    Measure.infinitePi_pi (μ := fun _ : ι => (volume : Measure I))
      (s := s₁) (t := fun i => t (Sum.inl i)) (fun i _ => ht _),
    Measure.infinitePi_pi (μ := fun _ : κ => (volume : Measure I))
      (s := s₂) (t := fun j => t (Sum.inr j)) (fun j _ => ht _)]
  let sI : Finset (ι ⊕ κ) := s₁.image Sum.inl
  let sJ : Finset (ι ⊕ κ) := s₂.image Sum.inr
  have hunion : s = sI ∪ sJ := by
    ext x
    cases x with
    | inl a =>
        have h1 : Sum.inl a ∈ sI ↔ Sum.inl a ∈ s := by simp [sI, s₁]
        have h2 : Sum.inl a ∉ sJ := by simp [sJ]
        simp [h1, h2]
    | inr b =>
        have h1 : Sum.inr b ∈ sJ ↔ Sum.inr b ∈ s := by simp [sJ, s₂]
        have h2 : Sum.inr b ∉ sI := by simp [sI]
        simp [h1, h2]
  have hdisj : Disjoint sI sJ := by
    rw [Finset.disjoint_left]
    intro x hxI hxJ
    rcases Finset.mem_image.mp hxI with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hxJ with ⟨b, _, h⟩
    simp at h
  conv_rhs => rw [hunion]
  rw [Finset.prod_union hdisj]
  congr 1
  · rw [Finset.prod_image]
    intro a _ b _ h
    exact Sum.inl.inj h
  · rw [Finset.prod_image]
    intro a _ b _ h
    exact Sum.inr.inj h

private noncomputable def splitIdx : Fin 2 ⊕ (Fin 1 ⊕ ℕ) ≃ Fin 3 ⊕ ℕ :=
  (Equiv.sumAssoc (Fin 2) (Fin 1) ℕ).symm.trans
    (Equiv.sumCongr (finSumFinEquiv (m := 2) (n := 1)) (Equiv.refl ℕ))

private noncomputable def combineEquiv :
    (I × I) × (Fin 1 ⊕ ℕ → I) ≃ᵐ SeqSpace :=
  (MeasurableEquiv.prodCongr (MeasurableEquiv.finTwoArrow.symm)
      (MeasurableEquiv.refl (Fin 1 ⊕ ℕ → I))).trans
    (((MeasurableEquiv.sumPiEquivProdPi
        (fun _ : Fin 2 ⊕ (Fin 1 ⊕ ℕ) => I)).symm).trans
      (MeasurableEquiv.piCongrLeft (fun _ : Fin 3 ⊕ ℕ => I) splitIdx))

private lemma measurePreserving_combineEquiv :
    MeasurePreserving combineEquiv
      ((volume : Measure (I × I)).prod
        (Measure.infinitePi fun _ : Fin 1 ⊕ ℕ => (volume : Measure I)))
      (Measure.infinitePi fun _ : Fin 3 ⊕ ℕ => (volume : Measure I)) := by
  have hpair : MeasurePreserving
      (MeasurableEquiv.finTwoArrow (α := I)).symm
      (volume : Measure (I × I))
      (Measure.infinitePi fun _ : Fin 2 => (volume : Measure I)) := by
    rw [Measure.infinitePi_eq_pi, Measure.volume_eq_prod I I]
    exact (measurePreserving_finTwoArrow (volume : Measure I)).symm
  have hprod : MeasurePreserving
      (Prod.map (MeasurableEquiv.finTwoArrow (α := I)).symm id)
      ((volume : Measure (I × I)).prod
        (Measure.infinitePi fun _ : Fin 1 ⊕ ℕ => (volume : Measure I)))
      ((Measure.infinitePi fun _ : Fin 2 => (volume : Measure I)).prod
        (Measure.infinitePi fun _ : Fin 1 ⊕ ℕ => (volume : Measure I))) :=
    hpair.prod (MeasurePreserving.id _)
  have hsum := measurePreserving_sumPiEquivProdPi_infinitePi (Fin 2) (Fin 1 ⊕ ℕ)
  have hpi : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Fin 3 ⊕ ℕ => I) splitIdx)
      (Measure.infinitePi fun _ : Fin 2 ⊕ (Fin 1 ⊕ ℕ) => (volume : Measure I))
      (Measure.infinitePi fun _ : Fin 3 ⊕ ℕ => (volume : Measure I)) := by
    refine ⟨(MeasurableEquiv.piCongrLeft (fun _ : Fin 3 ⊕ ℕ => I) splitIdx).measurable, ?_⟩
    exact Measure.infinitePi_map_piCongrLeft
      (μ := fun _ : Fin 3 ⊕ ℕ => (volume : Measure I)) splitIdx
  have hfun : ((MeasurableEquiv.finTwoArrow (α := I)).symm.prodCongr
      (MeasurableEquiv.refl (Fin 1 ⊕ ℕ → I)) :
      (I × I) × (Fin 1 ⊕ ℕ → I) → (Fin 2 → I) × (Fin 1 ⊕ ℕ → I)) =
      Prod.map (MeasurableEquiv.finTwoArrow (α := I)).symm id := rfl
  have hcomp := hpi.comp (hsum.comp hprod)
  simpa only [combineEquiv, MeasurableEquiv.coe_trans, Function.comp_def, hfun] using hcomp

private lemma splitIdx_apply_inl0 : splitIdx (Sum.inl (0 : Fin 2)) = Sum.inl 0 := by
  change Sum.inl (finSumFinEquiv (Sum.inl (0 : Fin 2))) = Sum.inl 0
  rw [finSumFinEquiv_apply_left]
  rfl

private lemma splitIdx_apply_inl1 : splitIdx (Sum.inl (1 : Fin 2)) = Sum.inl 1 := by
  change Sum.inl (finSumFinEquiv (Sum.inl (1 : Fin 2))) = Sum.inl 1
  rw [finSumFinEquiv_apply_left]
  rfl

private lemma splitIdx_apply_inr_inr (k : ℕ) :
    splitIdx (Sum.inr (Sum.inr k)) = Sum.inr k := by
  simp [splitIdx]

private lemma combineEquiv_apply_inl0 (p : I × I) (rest : Fin 1 ⊕ ℕ → I) :
    combineEquiv (p, rest) (Sum.inl 0) = p.1 := by
  rw [combineEquiv, MeasurableEquiv.coe_trans, Function.comp_apply,
    MeasurableEquiv.coe_trans, Function.comp_apply, MeasurableEquiv.coe_piCongrLeft]
  rw [← splitIdx_apply_inl0, Equiv.piCongrLeft_apply_apply]
  rfl

private lemma combineEquiv_apply_inl1 (p : I × I) (rest : Fin 1 ⊕ ℕ → I) :
    combineEquiv (p, rest) (Sum.inl 1) = p.2 := by
  rw [combineEquiv, MeasurableEquiv.coe_trans, Function.comp_apply,
    MeasurableEquiv.coe_trans, Function.comp_apply, MeasurableEquiv.coe_piCongrLeft]
  rw [← splitIdx_apply_inl1, Equiv.piCongrLeft_apply_apply]
  rfl

private lemma combineEquiv_apply_inr_inr (p : I × I) (rest : Fin 1 ⊕ ℕ → I) (k : ℕ) :
    combineEquiv (p, rest) (Sum.inr k) = rest (Sum.inr k) := by
  rw [combineEquiv, MeasurableEquiv.coe_trans, Function.comp_apply,
    MeasurableEquiv.coe_trans, Function.comp_apply, MeasurableEquiv.coe_piCongrLeft]
  rw [← splitIdx_apply_inr_inr k, Equiv.piCongrLeft_apply_apply]
  rfl

private lemma exists_of_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {P : α → Prop} (h : ∀ᵐ a ∂μ, P a) : ∃ a, P a := by
  by_contra hnone
  have hzero : μ {a | ¬ P a} = 0 := (ae_iff.mp h)
  have hfull : {a | ¬ P a} = Set.univ := by
    ext a
    have hnot : ¬ P a := fun hP => hnone ⟨a, hP⟩
    simp [hnot]
  rw [hfull, measure_univ] at hzero
  exact one_ne_zero hzero

private lemma ae_forall_exists_rest
    {minTime : C(I, ℝ) → I} (hm : Measurable minTime)
    {μ0 : Measure TripleSpace} [IsProbabilityMeasure μ0]
    {S : Set DistanceArray} (hS : MeasurableSet S)
    (hlaw : (μ0.prod (Measure.infinitePi fun _ : Fin 3 ⊕ ℕ => (volume : Measure I))).map
        (arrayL minTime) =
      (μ0.prod (Measure.infinitePi fun _ : Fin 3 ⊕ ℕ => (volume : Measure I))).map
        (arrayR minTime))
    (hAL : ∀ᵐ q ∂(μ0.prod
        (Measure.infinitePi fun _ : Fin 3 ⊕ ℕ => (volume : Measure I))),
      arrayL minTime q ∈ S ∧ DenseRange fun k : ℕ => q.2 (Sum.inr k)) :
    ∀ᵐ x ∂μ0, ∀ᵐ p ∂(volume : Measure (I × I)),
      ∃ rest : Fin 1 ⊕ ℕ → I,
        arrayR minTime (x, combineEquiv (p, rest)) ∈ S ∧
        DenseRange fun k : ℕ => rest (Sum.inr k) := by
  let ν : Measure SeqSpace :=
    Measure.infinitePi fun _ : Fin 3 ⊕ ℕ => (volume : Measure I)
  let νR : Measure (Fin 1 ⊕ ℕ → I) :=
    Measure.infinitePi fun _ : Fin 1 ⊕ ℕ => (volume : Measure I)
  have hmeasL : MeasurableSet {q : TripleSpace × SeqSpace | arrayL minTime q ∈ S} :=
    hS.preimage (measurable_arrayL hm)
  have hmeasR : MeasurableSet {q : TripleSpace × SeqSpace | arrayR minTime q ∈ S} :=
    hS.preimage (measurable_arrayR hm)
  have hALset : ∀ᵐ q ∂(μ0.prod ν), arrayL minTime q ∈ S :=
    hAL.mono fun q hq => hq.1
  have hALmeas : (μ0.prod ν) {q | arrayL minTime q ∈ S} = 1 := by
    have hcomp : (μ0.prod ν) {q | arrayL minTime q ∈ S}ᶜ = 0 := by
      rw [ae_iff] at hALset
      exact hALset
    have hsum := measure_add_measure_compl (μ := μ0.prod ν) hmeasL
    rw [hcomp, add_zero, measure_univ] at hsum
    exact hsum
  have hseteq : (μ0.prod ν) {q | arrayR minTime q ∈ S} =
      (μ0.prod ν) {q | arrayL minTime q ∈ S} := by
    have h1 := congrArg (fun μ => μ S) hlaw
    rw [Measure.map_apply (measurable_arrayL hm) hS,
      Measure.map_apply (measurable_arrayR hm) hS] at h1
    exact h1.symm
  have hARmeas : (μ0.prod ν) {q | arrayR minTime q ∈ S} = 1 := hseteq.trans hALmeas
  have hAR : ∀ᵐ q ∂(μ0.prod ν), arrayR minTime q ∈ S := by
    rw [ae_iff]
    change (μ0.prod ν) {q | arrayR minTime q ∈ S}ᶜ = 0
    rw [measure_compl hmeasR (measure_ne_top _ _), measure_univ, hARmeas]
    simp
  have hDenseProd : ∀ᵐ q ∂(μ0.prod ν), DenseRange fun k : ℕ => q.2 (Sum.inr k) :=
    Measure.quasiMeasurePreserving_snd.ae ae_denseRange_infinitePi
  have hGoodR := hAR.and hDenseProd
  have hCP : MeasurePreserving (Prod.map id combineEquiv)
      (μ0.prod ((volume : Measure (I × I)).prod νR)) (μ0.prod ν) :=
    (MeasurePreserving.id μ0).prod measurePreserving_combineEquiv
  have hPull := hCP.quasiMeasurePreserving.ae hGoodR
  filter_upwards [Measure.ae_ae_of_ae_prod hPull] with x hx
  filter_upwards [Measure.ae_ae_of_ae_prod hx] with p hp
  have hrest : ∀ᵐ rest ∂νR,
      arrayR minTime (x, combineEquiv (p, rest)) ∈ S ∧
        DenseRange fun k : ℕ => combineEquiv (p, rest) (Sum.inr k) := hp
  obtain ⟨rest, hrestGood, hrestDense⟩ := exists_of_ae hrest
  refine ⟨rest, hrestGood, ?_⟩
  simpa only [combineEquiv_apply_inr_inr] using hrestDense

private lemma arrayL_good
    {e z : C(I, ℝ)} {D : C(I × I, ℝ)} (hL : IsLimitCode e z D)
    (hroot : ∀ s u : I, D (0, s) = -z s → (∀ r ≤ u, z u ≤ z r) →
      z u = z s → D (s, u) = 0)
    {minTime : C(I, ℝ) → I} (hm : ∀ s : I, z (minTime z) ≤ z s) {β : ℝ}
    {w : SeqSpace} (hw : DenseRange fun k : ℕ => w (Sum.inr k))
    (hcountV : ∀ (τ : ℝ → I) (Δ : ℝ), IsLeast (range z) (-Δ) →
      (∀ r ∈ Icc 0 Δ, IsFirstTime z (τ r) ∧ z (τ r) = -r) → ∀ u : ℝ, 0 < u →
      Tendsto (fun k : ℕ => (((Finset.Ioo ⌊2 ^ k * u⌋₊ ⌊2 ^ k * Δ⌋₊).filter fun i : ℕ =>
        D (w (Sum.inl 2), τ ((i : ℝ) / 2 ^ k)) <
          D (w (Sum.inl 2), τ (((i : ℝ) - 1) / 2 ^ k)) + 1 / 2 ^ k ∧
        D (w (Sum.inl 2), τ ((i : ℝ) / 2 ^ k)) <
          D (w (Sum.inl 2), τ (((i : ℝ) + 1) / 2 ^ k)) + 1 / 2 ^ k).card : ℝ) *
        (2 : ℝ) ^ (-(1 - β) * k)) atTop (𝓝 0)) :
    GoodArray β (arrayL minTime ((e, z, D), w)) := by
  let c : PseudometricCode := ⟨D, hL.isPseudometricCode⟩
  let V : I := w (Sum.inl 2)
  let W : ℕ → I := fun k => w (Sum.inr k)
  have hAeq := arrayL_eq_ofPoints hL minTime w
  rw [hAeq]
  refine ⟨?_, ?_⟩
  · simpa [V, W] using rootArray_hasThinSlices hL hroot hm hw (V := V) (w := W)
  · intro q hq
    simpa [V, W] using rootArray_slowCount hL hroot hm hw (V := V) (w := W)
      (β := β) hcountV hq

private lemma measurableSet_denseRange_infinitePi :
    MeasurableSet {w : SeqSpace | DenseRange fun k : ℕ => w (Sum.inr k)} := by
  obtain ⟨b, hbc, hbempty, hbasis⟩ := TopologicalSpace.exists_countable_basis I
  have hbne : b.Nonempty := by
    have h0 : (0 : I) ∈ (⋃₀ b : Set I) := by
      rw [hbasis.sUnion_eq]
      exact Set.mem_univ _
    rcases Set.mem_sUnion.mp h0 with ⟨U, hUb, -⟩
    exact ⟨U, hUb⟩
  obtain ⟨e, he⟩ := hbc.exists_eq_range hbne
  have hne : ∀ n : ℕ, (e n : Set I).Nonempty := by
    intro n
    have hen : e n ∈ b := by rw [he]; exact Set.mem_range_self n
    rw [Set.nonempty_iff_ne_empty]
    intro h
    exact hbempty (by simpa [h] using hen)
  have hset : {w : SeqSpace | DenseRange fun k : ℕ => w (Sum.inr k)} =
      ⋂ n : ℕ, ⋃ k : ℕ, {w : SeqSpace | w (Sum.inr k) ∈ (e n : Set I)} := by
    ext w
    constructor
    · intro hw
      rw [Set.mem_iInter]
      intro n
      have hen : e n ∈ b := by rw [he]; exact Set.mem_range_self n
      have hopen : IsOpen (e n : Set I) := hbasis.isOpen hen
      have hdense : DenseRange fun k : ℕ => w (Sum.inr k) := hw
      obtain ⟨x, hx⟩ := hne n
      obtain ⟨ε, hεpos, hεsub⟩ := Metric.isOpen_iff.mp hopen x hx
      obtain ⟨k, hk⟩ := Metric.denseRange_iff.mp hdense x ε hεpos
      refine Set.mem_iUnion.mpr ⟨k, ?_⟩
      exact hεsub (by simpa [Metric.mem_ball, dist_comm] using hk)
    · intro hw
      change DenseRange fun k : ℕ => w (Sum.inr k)
      rw [Metric.denseRange_iff]
      intro x r hr
      have hxball : x ∈ Metric.ball x r := Metric.mem_ball_self hr
      obtain ⟨U, hUb, hxU, hUsub⟩ := hbasis.exists_subset_of_mem_open hxball Metric.isOpen_ball
      have hUm : U ∈ Set.range e := by rw [← he]; exact hUb
      rcases hUm with ⟨n, rfl⟩
      have hn : w ∈ ⋃ k : ℕ, {w : SeqSpace | w (Sum.inr k) ∈ (e n : Set I)} :=
        Set.mem_iInter.mp hw n
      rcases Set.mem_iUnion.mp hn with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have hkball : w (Sum.inr k) ∈ Metric.ball x r := hUsub hk
      simpa [Metric.mem_ball, dist_comm] using hkball
  rw [hset]
  refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun k => ?_
  have hen : e n ∈ b := by rw [he]; exact Set.mem_range_self n
  exact (hbasis.isOpen hen).measurableSet.preimage
    ((measurable_pi_apply (Sum.inr k)).comp measurable_id)

private lemma uniqueness_of_thin_arrayR
    {e z : C(I, ℝ)} {D : C(I × I, ℝ)} (hL : IsLimitCode e z D)
    {minTime : C(I, ℝ) → I} {s t : I} {W : ℕ → I} (hW : DenseRange W)
    (hthin : (DistanceArray.ofPoints
      ![PseudometricCode.proj ⟨D, hL.isPseudometricCode⟩ s,
        PseudometricCode.proj ⟨D, hL.isPseudometricCode⟩ t,
        PseudometricCode.proj ⟨D, hL.isPseudometricCode⟩ (minTime z)]
      (fun k => PseudometricCode.proj ⟨D, hL.isPseudometricCode⟩ (W k))).HasThinSlices)
    {v w : I} (hvw : D (s, v) = D (s, w))
    (hvt : D (s, v) + D (v, t) = D (s, t))
    (hwt : D (s, w) + D (w, t) = D (s, t)) :
    D (v, w) = 0 := by
  let c : PseudometricCode := ⟨D, hL.isPseudometricCode⟩
  have hM : HasGeodesics c.Quotient := hL.hasGeodesics
  have hwM : DenseRange fun k => c.proj (W k) := PseudometricCode.denseRange_proj_comp c hW
  have huniq := (DistanceArray.hasThinSlices_ofPoints_iff (M := c.Quotient)
    (x := ![c.proj s, c.proj t, c.proj (minTime z)]) (w := fun k => c.proj (W k))
    hM hwM).mp hthin
  let L := dist (c.proj s) (c.proj t)
  have hLval : L = D (s, t) := PseudometricCode.dist_proj c s t
  have ha0 : 0 ≤ D (s, v) := by
    rw [← PseudometricCode.dist_proj c s v]
    exact dist_nonneg
  have hDt0 : 0 ≤ D (v, t) := by
    rw [← PseudometricCode.dist_proj c v t]
    exact dist_nonneg
  have hLnonneg : 0 ≤ L := dist_nonneg
  have haIcc : D (s, v) ∈ Icc 0 L := by
    refine ⟨ha0, ?_⟩
    rw [hLval]
    linarith
  have hda : dist (c.proj s) (c.proj v) = D (s, v) := PseudometricCode.dist_proj c s v
  have hdbv : dist (c.proj v) (c.proj t) = L - D (s, v) := by
    rw [PseudometricCode.dist_proj, hLval]
    linarith
  obtain ⟨γv, hγv, hγv0, hγvL, hγva⟩ :=
    exists_geodesic_through_aux hM rfl haIcc hda hdbv
  have haIccw : D (s, w) ∈ Icc 0 L := by
    rw [← hvw]
    exact haIcc
  have hdw : dist (c.proj s) (c.proj w) = D (s, w) := PseudometricCode.dist_proj c s w
  have hdbw : dist (c.proj w) (c.proj t) = L - D (s, w) := by
    rw [PseudometricCode.dist_proj, hLval]
    have : D (s, w) + D (w, t) = D (s, t) := hwt
    linarith
  obtain ⟨γw, hγw, hγw0, hγwL, hγwa⟩ :=
    exists_geodesic_through_aux hM rfl haIccw hdw hdbw
  have heq : γv (D (s, v)) = γw (D (s, v)) :=
    huniq γv γw hγv hγv0 hγvL hγw hγw0 hγwL (by simpa [L, hvw] using haIccw)
  rw [hγva] at heq
  have hwval : γw (D (s, v)) = c.proj w := by
    rw [hvw]
    exact hγwa
  have hzero : c.proj v = c.proj w := heq.trans hwval
  have hzero' := c.proj_eq_proj_iff.mp hzero
  simpa [c] using hzero'

private theorem IsScaledTripleLimit.ae_ae_eq_zero_of_add_eq_aux
    (hroot : ∀ {π : ProbabilityMeasure
        (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))} (_h : IsScaledTripleLimit π),
      ∀ᵐ x ∂(π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))),
        ∀ s u : I, x.2.2 (0, s) = -x.2.1 s → (∀ r ≤ u, x.2.1 u ≤ x.2.1 r) →
          x.2.1 u = x.2.1 s → x.2.2 (s, u) = 0)
    {π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))}
    (h : IsScaledTripleLimit π) :
    ∀ᵐ x ∂(π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))),
      ∀ᵐ p ∂(volume : Measure (I × I)), ∀ v w : I,
        x.2.2 (p.1, v) = x.2.2 (p.1, w) →
        x.2.2 (p.1, v) + x.2.2 (v, p.2) = x.2.2 p →
        x.2.2 (p.1, w) + x.2.2 (w, p.2) = x.2.2 p →
        x.2.2 (v, w) = 0 := by
  classical
  obtain ⟨minTime, hm_meas, hm_min, hlaw⟩ := exists_measurable_map_array_eq
  let μ0 : Measure TripleSpace :=
    (π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)))
  let ν : Measure SeqSpace :=
    Measure.infinitePi fun _ : Fin 3 ⊕ ℕ => (volume : Measure I)
  have hL_eq : (fun (q : TripleSpace × SeqSpace) (i j : Fin 3 ⊕ ℕ) =>
      q.1.2.2 (Sum.elim ![(0 : I), minTime q.1.2.1, q.2 (Sum.inl 2)]
          (fun k => q.2 (Sum.inr k)) i,
        Sum.elim ![(0 : I), minTime q.1.2.1, q.2 (Sum.inl 2)]
          (fun k => q.2 (Sum.inr k)) j)) = arrayL minTime := by
    funext q i j
    rfl
  have hR_eq : (fun (q : TripleSpace × SeqSpace) (i j : Fin 3 ⊕ ℕ) =>
      q.1.2.2 (Sum.elim ![q.2 (Sum.inl 0), q.2 (Sum.inl 1), minTime q.1.2.1]
          (fun k => q.2 (Sum.inr k)) i,
        Sum.elim ![q.2 (Sum.inl 0), q.2 (Sum.inl 1), minTime q.1.2.1]
          (fun k => q.2 (Sum.inr k)) j)) = arrayR minTime := by
    funext q i j
    rfl
  have hlaw' : (μ0.prod ν).map (arrayL minTime) = (μ0.prod ν).map (arrayR minTime) := by
    have h0 := hlaw π h
    rw [hL_eq, hR_eq] at h0
    simpa only [μ0, ν] using h0
  let S0 : Set DistanceArray := {A : DistanceArray | A.HasThinSlices}
  have hS0 : MeasurableSet S0 := DistanceArray.measurableSet_hasThinSlices
  have hiter : ∀ᵐ x ∂μ0, ∀ᵐ w ∂ν, arrayL minTime (x, w) ∈ S0 := by
    filter_upwards [h.ae_isLimitCode, hroot h] with x hL hrootx
    rcases x with ⟨e, z, D⟩
    have hdet : ∀ w : SeqSpace, DenseRange (fun k : ℕ => w (Sum.inr k)) →
        arrayL minTime ((e, z, D), w) ∈ S0 := by
      intro w hw
      change (arrayL minTime ((e, z, D), w)).HasThinSlices
      rw [arrayL_eq_ofPoints hL minTime w]
      exact rootArray_hasThinSlices hL hrootx (hm_min z) hw
        (V := w (Sum.inl 2)) (w := fun k => w (Sum.inr k))
    filter_upwards [ae_denseRange_infinitePi] with w hw
    exact hdet w hw
  have hmeasE : MeasurableSet
      {q : TripleSpace × SeqSpace | arrayL minTime q ∈ S0} :=
    hS0.preimage (measurable_arrayL hm_meas)
  have hALthin : ∀ᵐ q ∂(μ0.prod ν), arrayL minTime q ∈ S0 :=
    (Measure.ae_prod_mem_iff_ae_ae_mem hmeasE).mpr hiter
  have hDenseProd : ∀ᵐ q ∂(μ0.prod ν),
      DenseRange fun k : ℕ => q.2 (Sum.inr k) :=
    Measure.quasiMeasurePreserving_snd.ae ae_denseRange_infinitePi
  have hAL := hALthin.and hDenseProd
  have hRest := ae_forall_exists_rest hm_meas hS0 hlaw' hAL
  filter_upwards [h.ae_isLimitCode, hRest] with x hL hx
  rcases x with ⟨e, z, D⟩
  filter_upwards [hx] with p hp
  obtain ⟨rest, hthinR, hrestDense⟩ := hp
  let seqW : SeqSpace := combineEquiv (p, rest)
  have hthinR' : (DistanceArray.ofPoints
      ![PseudometricCode.proj ⟨D, hL.isPseudometricCode⟩ p.1,
        PseudometricCode.proj ⟨D, hL.isPseudometricCode⟩ p.2,
        PseudometricCode.proj ⟨D, hL.isPseudometricCode⟩ (minTime z)]
      (fun k => PseudometricCode.proj ⟨D, hL.isPseudometricCode⟩
        (rest (Sum.inr k)))).HasThinSlices := by
    change (arrayR minTime ((e, z, D), seqW)).HasThinSlices at hthinR
    rw [arrayR_eq_ofPoints hL minTime seqW] at hthinR
    simpa [seqW, combineEquiv_apply_inl0, combineEquiv_apply_inl1,
      combineEquiv_apply_inr_inr] using hthinR
  intro v w hv hvt hwt
  exact uniqueness_of_thin_arrayR hL hrestDense hthinR' hv hvt hwt

/-- **Two typical points are joined by one geodesic.** Almost surely, in a limit of the rescaled
contour, labels and distances of uniform trees, for almost all pairs of times `s, t`, two times
`v, w` at the same distance from `s`, both satisfying `D (s, ·) + D (·, t) = D (s, t)`, are at
distance `0` of each other. -/
theorem IsScaledTripleLimit.ae_ae_eq_zero_of_add_eq
    {π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))}
    (h : IsScaledTripleLimit π) :
    ∀ᵐ x ∂(π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))),
      ∀ᵐ p ∂(volume : Measure (I × I)), ∀ v w : I,
        x.2.2 (p.1, v) = x.2.2 (p.1, w) →
        x.2.2 (p.1, v) + x.2.2 (v, p.2) = x.2.2 p →
        x.2.2 (p.1, w) + x.2.2 (w, p.2) = x.2.2 p →
        x.2.2 (v, w) = 0 :=
  IsScaledTripleLimit.ae_ae_eq_zero_of_add_eq_aux
    (fun h => IsScaledTripleLimit.ae_forall_eq_zero_of_eq_neg h) h

private lemma slow_of_good_arrayR
    {e z : C(I, ℝ)} {D : C(I × I, ℝ)} (hL : IsLimitCode e z D)
    {minTime : C(I, ℝ) → I} (hm : ∀ s : I, z (minTime z) ≤ z s)
    {β : ℝ} {s t : I} {w : SeqSpace}
    (hs : w (Sum.inl 0) = s) (ht : w (Sum.inl 1) = t)
    (hW : DenseRange fun k : ℕ => w (Sum.inr k))
    (hgood : GoodArray β (arrayR minTime ((e, z, D), w)))
    {ω : ℝ → I} (hω0 : D (s, ω 0) = 0) (hωL : D (ω (D (s, t)), t) = 0)
    (hiso : ∀ a ∈ Icc 0 (D (s, t)), ∀ b ∈ Icc 0 (D (s, t)),
      D (ω a, ω b) = |a - b|)
    {q : ℚ} (hq : 0 < (q : ℝ)) :
    Tendsto (fun k : ℕ => (((Finset.Ioo ⌊2 ^ k * (q : ℝ)⌋₊
        ⌊2 ^ k * D (s, t)⌋₊).filter fun i : ℕ =>
          z (ω ((i : ℝ) / 2 ^ k)) < z (ω (((i : ℝ) - 1) / 2 ^ k)) + 1 / 2 ^ k ∧
          z (ω ((i : ℝ) / 2 ^ k)) <
            z (ω (((i : ℝ) + 1) / 2 ^ k)) + 1 / 2 ^ k).card : ℝ) *
        (2 : ℝ) ^ (-(1 - β) * k)) atTop (𝓝 0) := by
  let c : PseudometricCode := ⟨D, hL.isPseudometricCode⟩
  let A : DistanceArray := DistanceArray.ofPoints
    ![c.proj s, c.proj t, c.proj (minTime z)] (fun k => c.proj (w (Sum.inr k)))
  have hgoodA : GoodArray β A := by
    have h0 : arrayR minTime ((e, z, D), w) =
        DistanceArray.ofPoints
          ![c.proj (w (Sum.inl 0)), c.proj (w (Sum.inl 1)), c.proj (minTime z)]
          (fun k => c.proj (w (Sum.inr k))) :=
      arrayR_eq_ofPoints hL minTime w
    rw [h0, hs, ht] at hgood
    exact hgood
  have hM : HasGeodesics c.Quotient := hL.hasGeodesics
  have hwM : DenseRange fun k => c.proj (w (Sum.inr k)) :=
    PseudometricCode.denseRange_proj_comp c hW
  have huniq := (DistanceArray.hasThinSlices_ofPoints_iff (M := c.Quotient)
    (x := ![c.proj s, c.proj t, c.proj (minTime z)])
    (w := fun k => c.proj (w (Sum.inr k))) hM hwM).mp hgoodA.1
  let γ : ℝ → c.Quotient := fun r => c.proj (ω r)
  let L : ℝ := D (s, t)
  have hLdist : dist (c.proj s) (c.proj t) = L := PseudometricCode.dist_proj c s t
  have hγ0 : γ 0 = c.proj s := by
    dsimp [γ]
    rw [c.proj_eq_proj_iff]
    change D (ω 0, s) = 0
    rw [hL.isPseudoDist.symm]
    exact hω0
  have hγL : γ L = c.proj t := by
    dsimp [γ, L]
    rw [c.proj_eq_proj_iff]
    exact hωL
  have hγ : IsGeodesicPath γ L := by
    intro a ha b hb
    change dist (c.proj (ω a)) (c.proj (ω b)) = |a - b|
    rw [PseudometricCode.dist_proj]
    exact hiso a (by simpa [L] using ha) b (by simpa [L] using hb)
  have hγdist : IsGeodesicPath γ (dist (c.proj s) (c.proj t)) := by
    rwa [hLdist]
  have huniq' : ∀ γ' : ℝ → c.Quotient,
      IsGeodesicPath γ' (dist (c.proj s) (c.proj t)) → γ' 0 = c.proj s →
        γ' (dist (c.proj s) (c.proj t)) = c.proj t →
        EqOn γ' γ (Icc 0 (dist (c.proj s) (c.proj t))) := by
    intro γ' hγ' hγ'0 hγ'L
    have hγ'_vec : IsGeodesicPath γ' (dist (![c.proj s, c.proj t, c.proj (minTime z)] 0)
        (![c.proj s, c.proj t, c.proj (minTime z)] 1)) := by simpa using hγ'
    have hγ'_0vec : γ' 0 = ![c.proj s, c.proj t, c.proj (minTime z)] 0 := by simpa using hγ'0
    have hγ'_Lvec : γ' (dist (![c.proj s, c.proj t, c.proj (minTime z)] 0)
        (![c.proj s, c.proj t, c.proj (minTime z)] 1)) =
        ![c.proj s, c.proj t, c.proj (minTime z)] 1 := by
      simpa [hLdist] using hγ'L
    have hγ_vec : IsGeodesicPath γ (dist (![c.proj s, c.proj t, c.proj (minTime z)] 0)
        (![c.proj s, c.proj t, c.proj (minTime z)] 1)) := by simpa using hγdist
    have hγ_0vec : γ 0 = ![c.proj s, c.proj t, c.proj (minTime z)] 0 := by simpa using hγ0
    have hγ_Lvec : γ (dist (![c.proj s, c.proj t, c.proj (minTime z)] 0)
        (![c.proj s, c.proj t, c.proj (minTime z)] 1)) =
        ![c.proj s, c.proj t, c.proj (minTime z)] 1 := by
      simpa [hLdist] using hγL
    exact (huniq γ γ' hγ_vec hγ_0vec hγ_Lvec hγ'_vec hγ'_0vec hγ'_Lvec).symm
  have hpath : ∀ r ∈ Icc 0 L, A.pathDist r =
      ENNReal.ofReal (D (minTime z, ω r)) := by
    intro r hr
    have hr' : r ∈ Icc 0 (dist (c.proj s) (c.proj t)) := by rwa [hLdist]
    have hγ_vec : IsGeodesicPath γ (dist (![c.proj s, c.proj t, c.proj (minTime z)] 0)
        (![c.proj s, c.proj t, c.proj (minTime z)] 1)) := by simpa using hγdist
    have hγ_0vec : γ 0 = ![c.proj s, c.proj t, c.proj (minTime z)] 0 := by simpa using hγ0
    have hγ_Lvec : γ (dist (![c.proj s, c.proj t, c.proj (minTime z)] 0)
        (![c.proj s, c.proj t, c.proj (minTime z)] 1)) =
        ![c.proj s, c.proj t, c.proj (minTime z)] 1 := by
      simpa [hLdist] using hγL
    have huniq_vec : ∀ γ' : ℝ → c.Quotient,
        IsGeodesicPath γ' (dist (![c.proj s, c.proj t, c.proj (minTime z)] 0)
          (![c.proj s, c.proj t, c.proj (minTime z)] 1)) →
          γ' 0 = ![c.proj s, c.proj t, c.proj (minTime z)] 0 →
          γ' (dist (![c.proj s, c.proj t, c.proj (minTime z)] 0)
            (![c.proj s, c.proj t, c.proj (minTime z)] 1)) =
            ![c.proj s, c.proj t, c.proj (minTime z)] 1 →
          EqOn γ' γ (Icc 0 (dist (![c.proj s, c.proj t, c.proj (minTime z)] 0)
            (![c.proj s, c.proj t, c.proj (minTime z)] 1))) := by
      intro γ' h1 h2 h3
      have h1' : IsGeodesicPath γ' (dist (c.proj s) (c.proj t)) := by simpa using h1
      have h2' : γ' 0 = c.proj s := by simpa using h2
      have h3' : γ' (dist (c.proj s) (c.proj t)) = c.proj t := by
        simpa [hLdist] using h3
      simpa [hLdist] using huniq' γ' h1' h2' h3'
    have hpd := DistanceArray.pathDist_ofPoints (M := c.Quotient)
      (x := ![c.proj s, c.proj t, c.proj (minTime z)])
      (w := fun k => c.proj (w (Sum.inr k))) hM hwM hγ_vec hγ_0vec
      hγ_Lvec huniq_vec hr'
    have hdist : dist (c.proj (minTime z)) (γ r) = D (minTime z, ω r) :=
      PseudometricCode.dist_proj c (minTime z) (ω r)
    simpa [A, hdist] using hpd
  have hL0 : 0 ≤ L := by
    dsimp [L]
    rw [← PseudometricCode.dist_proj c s t]
    exact dist_nonneg
  have hA01 : A (.inl 0) (.inl 1) = L := by
    simp [A, DistanceArray.ofPoints, hLdist, L]
  let g : ℝ → ℝ := fun r => z (ω r) - z (minTime z)
  have hpathg : ∀ r ∈ Icc 0 L, A.pathDist r = ENNReal.ofReal (g r) := by
    intro r hr
    rw [hpath r hr, hL.D_min_eq_sub hm (ω r)]
  have hg : ∀ r, 0 ≤ g r := by
    intro r
    dsimp [g]
    linarith [hm (ω r)]
  have hsloweq : ∀ k : ℕ, A.slowCount (q : ℝ) k =
      ((Finset.Ioo ⌊2 ^ k * (q : ℝ)⌋₊ ⌊2 ^ k * L⌋₊).filter fun i : ℕ =>
        g ((i : ℝ) / 2 ^ k) < g (((i : ℝ) - 1) / 2 ^ k) + 1 / 2 ^ k ∧
        g ((i : ℝ) / 2 ^ k) <
          g (((i : ℝ) + 1) / 2 ^ k) + 1 / 2 ^ k).card := by
    intro k
    exact slowCount_eq_card_of_pathDist A g (u := (q : ℝ)) hL0 hA01 hpathg hg k
  have hcard : ∀ k : ℕ,
      ((Finset.Ioo ⌊2 ^ k * (q : ℝ)⌋₊ ⌊2 ^ k * L⌋₊).filter fun i : ℕ =>
        g ((i : ℝ) / 2 ^ k) < g (((i : ℝ) - 1) / 2 ^ k) + 1 / 2 ^ k ∧
        g ((i : ℝ) / 2 ^ k) <
          g (((i : ℝ) + 1) / 2 ^ k) + 1 / 2 ^ k).card =
      ((Finset.Ioo ⌊2 ^ k * (q : ℝ)⌋₊ ⌊2 ^ k * L⌋₊).filter fun i : ℕ =>
        z (ω ((i : ℝ) / 2 ^ k)) < z (ω (((i : ℝ) - 1) / 2 ^ k)) + 1 / 2 ^ k ∧
        z (ω ((i : ℝ) / 2 ^ k)) <
          z (ω (((i : ℝ) + 1) / 2 ^ k)) + 1 / 2 ^ k).card := by
    intro k
    congr 1
    apply Finset.filter_congr
    intro i _
    dsimp [g]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hmain : Tendsto (fun k : ℕ =>
      (((Finset.Ioo ⌊2 ^ k * (q : ℝ)⌋₊ ⌊2 ^ k * L⌋₊).filter fun i : ℕ =>
        g ((i : ℝ) / 2 ^ k) < g (((i : ℝ) - 1) / 2 ^ k) + 1 / 2 ^ k ∧
        g ((i : ℝ) / 2 ^ k) <
          g (((i : ℝ) + 1) / 2 ^ k) + 1 / 2 ^ k).card : ℝ) *
        (2 : ℝ) ^ (-(1 - β) * k)) atTop (𝓝 0) := by
    refine Tendsto.congr' (Eventually.of_forall fun k => ?_) (hgoodA.2 q hq)
    rw [hsloweq k]
  refine Tendsto.congr' (Eventually.of_forall fun k => ?_) hmain
  exact congrArg (fun n : ℕ => (n : ℝ) * (2 : ℝ) ^ (-(1 - β) * k)) (hcard k)

open scoped Classical in
private theorem exists_forall_ae_ae_tendsto_card_slow_aux
    (hroot : ∀ {π : ProbabilityMeasure
        (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))} (_h : IsScaledTripleLimit π),
      ∀ᵐ x ∂(π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))),
        ∀ s u : I, x.2.2 (0, s) = -x.2.1 s → (∀ r ≤ u, x.2.1 u ≤ x.2.1 r) →
          x.2.1 u = x.2.1 s → x.2.2 (s, u) = 0)
    (hcount : ∃ β : ℝ, 0 < β ∧ β < 1 ∧ ∀ π : ProbabilityMeasure
        (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)), IsScaledTripleLimit π →
      ∀ᵐ x ∂(π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))),
        ∀ᵐ t ∂(volume : Measure I), ∀ (τ : ℝ → I) (Δ : ℝ),
          IsLeast (range x.2.1) (-Δ) →
            (∀ r ∈ Icc 0 Δ, IsFirstTime x.2.1 (τ r) ∧ x.2.1 (τ r) = -r) →
            ∀ u : ℝ, 0 < u →
              Tendsto (fun k : ℕ =>
                (((Finset.Ioo ⌊2 ^ k * u⌋₊ ⌊2 ^ k * Δ⌋₊).filter fun i : ℕ =>
                  x.2.2 (t, τ (i / 2 ^ k)) <
                      x.2.2 (t, τ ((i - 1) / 2 ^ k)) + 1 / 2 ^ k ∧
                    x.2.2 (t, τ (i / 2 ^ k)) <
                      x.2.2 (t, τ ((i + 1) / 2 ^ k)) + 1 / 2 ^ k).card : ℝ) *
                  (2 : ℝ) ^ (-(1 - β) * k)) atTop (𝓝 0)) :
    ∃ β : ℝ, 0 < β ∧ β < 1 ∧ ∀ π : ProbabilityMeasure
        (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)), IsScaledTripleLimit π →
      ∀ᵐ x ∂(π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))),
        ∀ᵐ p ∂(volume : Measure (I × I)), ∀ ω : ℝ → I,
          x.2.2 (p.1, ω 0) = 0 → x.2.2 (ω (x.2.2 p), p.2) = 0 →
          (∀ a ∈ Icc 0 (x.2.2 p), ∀ b ∈ Icc 0 (x.2.2 p),
            x.2.2 (ω a, ω b) = |a - b|) →
          ∀ u : ℚ, 0 < u →
            Tendsto (fun k : ℕ =>
              (((Finset.Ioo ⌊2 ^ k * (u : ℝ)⌋₊ ⌊2 ^ k * x.2.2 p⌋₊).filter fun i : ℕ =>
                x.2.1 (ω (i / 2 ^ k)) <
                    x.2.1 (ω ((i - 1) / 2 ^ k)) + 1 / 2 ^ k ∧
                  x.2.1 (ω (i / 2 ^ k)) <
                    x.2.1 (ω ((i + 1) / 2 ^ k)) + 1 / 2 ^ k).card : ℝ) *
                (2 : ℝ) ^ (-(1 - β) * k)) atTop (𝓝 0) := by
  classical
  obtain ⟨β, hβ0, hβ1, hcountβ⟩ := hcount
  refine ⟨β, hβ0, hβ1, ?_⟩
  intro π h
  obtain ⟨minTime, hm_meas, hm_min, hlaw⟩ := exists_measurable_map_array_eq
  let μ0 : Measure TripleSpace :=
    (π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)))
  let ν : Measure SeqSpace :=
    Measure.infinitePi fun _ : Fin 3 ⊕ ℕ => (volume : Measure I)
  have hL_eq : (fun (q : TripleSpace × SeqSpace) (i j : Fin 3 ⊕ ℕ) =>
      q.1.2.2 (Sum.elim ![(0 : I), minTime q.1.2.1, q.2 (Sum.inl 2)]
          (fun k => q.2 (Sum.inr k)) i,
        Sum.elim ![(0 : I), minTime q.1.2.1, q.2 (Sum.inl 2)]
          (fun k => q.2 (Sum.inr k)) j)) = arrayL minTime := by
    funext q i j
    rfl
  have hR_eq : (fun (q : TripleSpace × SeqSpace) (i j : Fin 3 ⊕ ℕ) =>
      q.1.2.2 (Sum.elim ![q.2 (Sum.inl 0), q.2 (Sum.inl 1), minTime q.1.2.1]
          (fun k => q.2 (Sum.inr k)) i,
        Sum.elim ![q.2 (Sum.inl 0), q.2 (Sum.inl 1), minTime q.1.2.1]
          (fun k => q.2 (Sum.inr k)) j)) = arrayR minTime := by
    funext q i j
    rfl
  have hlaw' : (μ0.prod ν).map (arrayL minTime) = (μ0.prod ν).map (arrayR minTime) := by
    have h0 := hlaw π h
    rw [hL_eq, hR_eq] at h0
    simpa only [μ0, ν] using h0
  let Sβ : Set DistanceArray := {A : DistanceArray | GoodArray β A}
  have hSβ : MeasurableSet Sβ := measurableSet_goodArray β
  have hiter : ∀ᵐ x ∂μ0, ∀ᵐ w ∂ν, arrayL minTime (x, w) ∈ Sβ := by
    filter_upwards [h.ae_isLimitCode, hroot h, hcountβ π h] with x hL hrootx hcountx
    rcases x with ⟨e, z, D⟩
    have hcountV : ∀ᵐ w ∂ν,
        ∀ (τ : ℝ → I) (Δ : ℝ), IsLeast (range z) (-Δ) →
          (∀ r ∈ Icc 0 Δ, IsFirstTime z (τ r) ∧ z (τ r) = -r) →
          ∀ u : ℝ, 0 < u →
            Tendsto (fun k : ℕ =>
              (((Finset.Ioo ⌊2 ^ k * u⌋₊ ⌊2 ^ k * Δ⌋₊).filter fun i : ℕ =>
                D (w (Sum.inl 2), τ ((i : ℝ) / 2 ^ k)) <
                    D (w (Sum.inl 2), τ (((i : ℝ) - 1) / 2 ^ k)) + 1 / 2 ^ k ∧
                  D (w (Sum.inl 2), τ ((i : ℝ) / 2 ^ k)) <
                    D (w (Sum.inl 2), τ (((i : ℝ) + 1) / 2 ^ k)) + 1 / 2 ^ k).card :
                ℝ) * (2 : ℝ) ^ (-(1 - β) * k)) atTop (𝓝 0) := by
      have hmp : MeasurePreserving (Function.eval (Sum.inl 2 : Fin 3 ⊕ ℕ)) ν
          (volume : Measure I) :=
        measurePreserving_eval_infinitePi
          (μ := fun _ : Fin 3 ⊕ ℕ => (volume : Measure I)) (Sum.inl 2)
      exact hmp.quasiMeasurePreserving.ae hcountx
    filter_upwards [ae_denseRange_infinitePi, hcountV] with w hwDense hcountAt
    exact arrayL_good hL hrootx (hm_min z) hwDense hcountAt
  have hmeasE : MeasurableSet
      {q : TripleSpace × SeqSpace | arrayL minTime q ∈ Sβ} :=
    hSβ.preimage (measurable_arrayL hm_meas)
  have hAL : ∀ᵐ q ∂(μ0.prod ν), arrayL minTime q ∈ Sβ :=
    (Measure.ae_prod_mem_iff_ae_ae_mem hmeasE).mpr hiter
  have hDenseProd : ∀ᵐ q ∂(μ0.prod ν),
      DenseRange fun k : ℕ => q.2 (Sum.inr k) :=
    Measure.quasiMeasurePreserving_snd.ae ae_denseRange_infinitePi
  have hAL' := hAL.and hDenseProd
  have hRest := ae_forall_exists_rest hm_meas hSβ hlaw' hAL'
  filter_upwards [h.ae_isLimitCode, hRest] with x hL hx
  rcases x with ⟨e, z, D⟩
  filter_upwards [hx] with p hp
  obtain ⟨rest, hgoodR, hrestDense⟩ := hp
  let seqW : SeqSpace := combineEquiv (p, rest)
  have hs : seqW (Sum.inl 0) = p.1 := combineEquiv_apply_inl0 p rest
  have ht : seqW (Sum.inl 1) = p.2 := combineEquiv_apply_inl1 p rest
  have hW : DenseRange fun k : ℕ => seqW (Sum.inr k) := by
    simpa [seqW, combineEquiv_apply_inr_inr] using hrestDense
  have hgoodW : GoodArray β (arrayR minTime ((e, z, D), seqW)) := by
    simpa [Sβ, seqW] using hgoodR
  intro ω hω0 hωL hiso q hq
  have hq' : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  exact slow_of_good_arrayR hL (hm_min z) hs ht hW hgoodW hω0 hωL hiso hq'

open scoped Classical in
/-- **Along the geodesic between two typical points, the label varies at full speed at most
points.** There is an exponent `β ∈ (0, 1)`, the same for all limit laws, such that almost surely,
for almost all pairs of times `s, t`, the following holds for every geodesic `ω` from `s` to `t`
and every rational `u > 0`. Write `h = 2 ^ (-k)` and `Z r` for the label at `ω r`, the point at
distance `r` from `s`. Count the indices `i` with `⌊u / h⌋ < i < ⌊D (s, t) / h⌋` such that
`Z (i h) < Z ((i - 1) h) + h` and `Z (i h) < Z ((i + 1) h) + h`, that is, the label neither
increases at full speed just before `i h` nor decreases at full speed just after. This number is
`o (2 ^ ((1 - β) k))` as `k → ∞`. -/
theorem exists_forall_ae_ae_tendsto_card_slow :
    ∃ β : ℝ, 0 < β ∧ β < 1 ∧ ∀ π : ProbabilityMeasure
        (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)), IsScaledTripleLimit π →
      ∀ᵐ x ∂(π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))),
        ∀ᵐ p ∂(volume : Measure (I × I)), ∀ ω : ℝ → I,
          x.2.2 (p.1, ω 0) = 0 → x.2.2 (ω (x.2.2 p), p.2) = 0 →
          (∀ a ∈ Icc 0 (x.2.2 p), ∀ b ∈ Icc 0 (x.2.2 p),
            x.2.2 (ω a, ω b) = |a - b|) →
          ∀ u : ℚ, 0 < u →
            Tendsto (fun k : ℕ =>
              (((Finset.Ioo ⌊2 ^ k * (u : ℝ)⌋₊ ⌊2 ^ k * x.2.2 p⌋₊).filter fun i : ℕ =>
                x.2.1 (ω (i / 2 ^ k)) <
                    x.2.1 (ω ((i - 1) / 2 ^ k)) + 1 / 2 ^ k ∧
                  x.2.1 (ω (i / 2 ^ k)) <
                    x.2.1 (ω ((i + 1) / 2 ^ k)) + 1 / 2 ^ k).card : ℝ) *
                (2 : ℝ) ^ (-(1 - β) * k)) atTop (𝓝 0) :=
  exists_forall_ae_ae_tendsto_card_slow_aux
    (fun h => IsScaledTripleLimit.ae_forall_eq_zero_of_eq_neg h) exists_forall_ae_tendsto_card_slow

end BrownianMap

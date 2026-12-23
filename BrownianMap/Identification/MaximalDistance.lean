/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Geometry.PseudometricCode
public import BrownianMap.Geometry.GeodesicSpace

/-!
# Comparison with a larger pseudodistance

A larger pseudodistance with the same zeros agrees with the coded distance under volume, modulus
and arc bounds, when the label varies at full speed along geodesics at most points.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped unitInterval

namespace BrownianMap

private lemma IsPseudoDist.nonneg {M : Type*} {d : M → M → ℝ} (hd : IsPseudoDist d)
    (x y : M) : 0 ≤ d x y := by
  have h := hd.triangle x y x
  rw [hd.self, hd.symm y x] at h
  linarith

private lemma IsPseudoDist.eq_of_zero_left {M : Type*} {d d' : M → M → ℝ}
    (hd : IsPseudoDist d) (hd' : IsPseudoDist d') (hz : ∀ x y, d x y = 0 → d' x y = 0)
    {a b : M} (hab : d a b = 0) (c : M) : d' a c = d' b c := by
  apply le_antisymm
  · calc
      d' a c ≤ d' a b + d' b c := hd'.triangle _ _ _
      _ = d' b c := by rw [hz a b hab, zero_add]
  · calc
      d' b c ≤ d' b a + d' a c := hd'.triangle _ _ _
      _ = d' a c := by rw [hz b a ((hd.symm a b).symm.trans hab), zero_add]

private lemma IsPseudoDist.eq_of_zero {M : Type*} {d d' : M → M → ℝ}
    (hd : IsPseudoDist d) (hd' : IsPseudoDist d') (hz : ∀ x y, d x y = 0 → d' x y = 0)
    {a b c e : M} (hab : d a b = 0) (hce : d c e = 0) : d' a c = d' b e := by
  calc
    d' a c = d' b c := hd.eq_of_zero_left hd' hz hab c
    _ = d' c b := hd'.symm _ _
    _ = d' e b := hd.eq_of_zero_left hd' hz hce b
    _ = d' b e := hd'.symm _ _

private lemma le_holder_of_le_arc {z : C(I, ℝ)} {D : C(I × I, ℝ)}
    (hz : ∀ s t, |z s - z t| ≤ D (s, t)) {D' : I → I → ℝ}
    (harc : ∀ (s t : I) (x : ℝ), s ≤ t →
      ((∀ r, s ≤ r → r ≤ t → x ≤ z r) ∨ ∀ r, r ≤ s ∨ t ≤ r → x ≤ z r) →
        D' s t ≤ z s + z t - 2 * x)
    {α K : ℝ} (hα : 0 < α) (hK : ∀ s t : I, D (s, t) ≤ K * |(s : ℝ) - t| ^ α)
    {s t : I} (hst : s ≤ t) : D' s t ≤ 2 * max K 0 * |(s : ℝ) - t| ^ α := by
  obtain ⟨r, hr, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hst)
    z.continuous.continuousOn
  have hstR : (s : ℝ) ≤ t := hst
  have hr1 : (s : ℝ) ≤ r := hr.1
  have hr2 : (r : ℝ) ≤ t := hr.2
  have hzrs : z r ≤ z s := hmin (left_mem_Icc.mpr hst)
  have hzrt : z r ≤ z t := hmin (right_mem_Icc.mpr hst)
  have hbase : D' s t ≤ (z s - z r) + (z t - z r) := by
    have h := harc s t (z r) hst (Or.inl fun q hqs hqt => hmin ⟨hqs, hqt⟩)
    linarith
  have hsr : z s - z r ≤ max K 0 * |(s : ℝ) - t| ^ α := by
    have hlabel : z s - z r ≤ D (s, r) := by
      have h := hz s r
      rw [abs_of_nonneg (sub_nonneg.mpr hzrs)] at h
      exact h
    have hdist : |(s : ℝ) - r| ≤ |(s : ℝ) - t| := by
      rw [abs_of_nonpos (sub_nonpos.mpr hr1), abs_of_nonpos (sub_nonpos.mpr hstR),
        neg_sub, neg_sub]
      exact sub_le_sub_right hr2 _
    calc
      z s - z r ≤ D (s, r) := hlabel
      _ ≤ K * |(s : ℝ) - r| ^ α := hK s r
      _ ≤ max K 0 * |(s : ℝ) - r| ^ α :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (abs_nonneg _) _)
      _ ≤ max K 0 * |(s : ℝ) - t| ^ α :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hdist hα.le)
          (le_max_right _ _)
  have htr : z t - z r ≤ max K 0 * |(s : ℝ) - t| ^ α := by
    have hlabel : z t - z r ≤ D (t, r) := by
      have h := hz t r
      rw [abs_of_nonneg (sub_nonneg.mpr hzrt)] at h
      exact h
    have hdist : |(t : ℝ) - r| ≤ |(s : ℝ) - t| := by
      rw [abs_of_nonneg (sub_nonneg.mpr hr2), abs_of_nonpos (sub_nonpos.mpr hstR),
        neg_sub]
      exact sub_le_sub_left hr1 _
    calc
      z t - z r ≤ D (t, r) := hlabel
      _ ≤ K * |(t : ℝ) - r| ^ α := hK t r
      _ ≤ max K 0 * |(t : ℝ) - r| ^ α :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (abs_nonneg _) _)
      _ ≤ max K 0 * |(s : ℝ) - t| ^ α :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hdist hα.le)
          (le_max_right _ _)
  linarith

private lemma le_holder {z : C(I, ℝ)} {D : C(I × I, ℝ)}
    (hz : ∀ s t, |z s - z t| ≤ D (s, t)) {D' : I → I → ℝ} (hD' : IsPseudoDist D')
    (harc : ∀ (s t : I) (x : ℝ), s ≤ t →
      ((∀ r, s ≤ r → r ≤ t → x ≤ z r) ∨ ∀ r, r ≤ s ∨ t ≤ r → x ≤ z r) →
        D' s t ≤ z s + z t - 2 * x)
    {α K : ℝ} (hα : 0 < α) (hK : ∀ s t : I, D (s, t) ≤ K * |(s : ℝ) - t| ^ α)
    (s t : I) : D' s t ≤ 2 * max K 0 * |(s : ℝ) - t| ^ α := by
  rcases le_total s t with hst | hts
  · exact le_holder_of_le_arc hz harc hα hK hst
  · rw [hD'.symm, abs_sub_comm]
    exact le_holder_of_le_arc hz harc hα hK hts

private lemma continuous_pseudoDist_of_holder {M : Type*} [PseudoMetricSpace M]
    {d : M → M → ℝ} (hd : IsPseudoDist d) {C α : ℝ} (hα : 0 < α)
    (hbound : ∀ x y, d x y ≤ C * dist x y ^ α) : Continuous fun p : M × M => d p.1 p.2 := by
  rw [continuous_iff_continuousAt]
  intro p
  let F := fun q : M × M => C * dist q.1 p.1 ^ α + C * dist q.2 p.2 ^ α
  have hF : Continuous F := by
    apply Continuous.add
    · exact continuous_const.mul
        ((continuous_fst.dist continuous_const).rpow_const fun _ => Or.inr hα.le)
    · exact continuous_const.mul
        ((continuous_snd.dist continuous_const).rpow_const fun _ => Or.inr hα.le)
  change Tendsto (fun q : M × M => d q.1 q.2) (𝓝 p) (𝓝 (d p.1 p.2))
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero (fun _ => dist_nonneg) (fun q => ?_)
  · have hlim : Tendsto F (𝓝 p) (𝓝 (F p)) := hF.continuousAt
    simpa [F, hα.ne'] using hlim
  · have h1 := hd.triangle q.1 p.1 q.2
    have h2 := hd.triangle q.1 q.2 p.2
    have h3 := hd.triangle p.1 q.1 p.2
    have h4 := hd.triangle p.1 p.2 q.2
    have hq1 := hbound q.1 p.1
    have hq2 := hbound q.2 p.2
    have hp1 := hbound p.1 q.1
    have hp2 := hbound p.2 q.2
    rw [hd.symm p.1 q.1] at hp1
    rw [hd.symm p.2 q.2] at hp2
    rw [dist_comm p.1 q.1] at hp1
    rw [dist_comm p.2 q.2] at hp2
    rw [hd.symm p.1 q.1] at h3
    rw [hd.symm p.2 q.2] at h4
    rw [Real.dist_eq]
    rw [abs_le]
    constructor <;> linarith

private lemma le_of_label_sub_eq {z : C(I, ℝ)} {D : C(I × I, ℝ)}
    (hD : IsPseudoDist fun s t => D (s, t)) (hz : ∀ s t, |z s - z t| ≤ D (s, t))
    (hG : ∀ a b : I, D (a, b) = z a - z b → ∃ s t : I,
      D (a, s) = 0 ∧ D (b, t) = 0 ∧
        ((∀ r ∈ uIcc s t, z t ≤ z r) ∨
          ∀ r ∉ Ioo (min s t) (max s t), z t ≤ z r))
    {D' : I → I → ℝ} (hD' : IsPseudoDist D')
    (hzero : ∀ s t, D (s, t) = 0 → D' s t = 0)
    (harc : ∀ (s t : I) (x : ℝ), s ≤ t →
      ((∀ r, s ≤ r → r ≤ t → x ≤ z r) ∨ ∀ r, r ≤ s ∨ t ≤ r → x ≤ z r) →
        D' s t ≤ z s + z t - 2 * x)
    {a b : I} (hab : D (a, b) = z a - z b) : D' a b ≤ D (a, b) := by
  obtain ⟨u, v, hau, hbv, huv⟩ := hG a b hab
  have hza : z a = z u := by
    apply sub_eq_zero.mp
    apply abs_eq_zero.mp
    exact le_antisymm (by simpa [hau] using hz a u) (abs_nonneg _)
  have hzb : z b = z v := by
    apply sub_eq_zero.mp
    apply abs_eq_zero.mp
    exact le_antisymm (by simpa [hbv] using hz b v) (abs_nonneg _)
  have huv' : D' u v ≤ z u - z v := by
    rcases le_total u v with huvle | hvule
    · have hbound := harc u v (z v) huvle (huv.elim
        (fun h => Or.inl fun r hur hrv => h r (by simpa [uIcc_of_le huvle] using ⟨hur, hrv⟩))
        (fun h => Or.inr fun r hr => h r (by
          intro hmem
          have hmem' : r ∈ Ioo u v := by
            simpa [min_eq_left huvle, max_eq_right huvle] using hmem
          rcases hr with hru | hvr
          · exact (not_le_of_gt hmem'.1) hru
          · exact (not_lt_of_ge hvr) hmem'.2)))
      linarith
    · have hbound := harc v u (z v) hvule (huv.elim
        (fun h => Or.inl fun r hrv hru => h r (by
          rw [uIcc_comm, uIcc_of_le hvule]
          exact ⟨hrv, hru⟩))
        (fun h => Or.inr fun r hr => h r (by
          intro hmem
          have hmem' : r ∈ Ioo v u := by
            simpa [min_eq_right hvule, max_eq_left hvule] using hmem
          rcases hr with hrv | hur
          · exact (not_le_of_gt hmem'.1) hrv
          · exact (not_lt_of_ge hur) hmem'.2)))
      rw [hD'.symm v u] at hbound
      linarith
  calc
    D' a b ≤ D' a u + D' u b := hD'.triangle _ _ _
    _ ≤ D' a u + (D' u v + D' v b) := add_le_add le_rfl (hD'.triangle u v b)
    _ = D' u v := by
      rw [hzero a u hau, hzero v b ((hD.symm b v).symm.trans hbv)]
      ring
    _ ≤ z u - z v := huv'
    _ = D (a, b) := by rw [← hza, ← hzb, hab]

private lemma eq_of_abs_label_eq {z : C(I, ℝ)} {D : C(I × I, ℝ)}
    (hD : IsPseudoDist fun s t => D (s, t)) (hz : ∀ s t, |z s - z t| ≤ D (s, t))
    (hG : ∀ a b : I, D (a, b) = z a - z b → ∃ s t : I,
      D (a, s) = 0 ∧ D (b, t) = 0 ∧
        ((∀ r ∈ uIcc s t, z t ≤ z r) ∨
          ∀ r ∉ Ioo (min s t) (max s t), z t ≤ z r))
    {D' : I → I → ℝ} (hD' : IsPseudoDist D') (hle : ∀ s t, D (s, t) ≤ D' s t)
    (hzero : ∀ s t, D (s, t) = 0 → D' s t = 0)
    (harc : ∀ (s t : I) (x : ℝ), s ≤ t →
      ((∀ r, s ≤ r → r ≤ t → x ≤ z r) ∨ ∀ r, r ≤ s ∨ t ≤ r → x ≤ z r) →
        D' s t ≤ z s + z t - 2 * x)
    {a b : I} (h : |z a - z b| = D (a, b)) : D' a b = D (a, b) := by
  apply le_antisymm
  · rcases le_total 0 (z a - z b) with hsign | hsign
    · exact le_of_label_sub_eq hD hz hG hD' hzero harc (by rw [← h, abs_of_nonneg hsign])
    · have hba : D (b, a) = z b - z a := by
        rw [← hD.symm a b, ← h, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.mpr (show z a ≤ z b by linarith))]
      calc
        D' a b = D' b a := hD'.symm _ _
        _ ≤ D (b, a) := le_of_label_sub_eq hD hz hG hD' hzero harc hba
        _ = D (a, b) := (hD.symm a b).symm
  · exact hle a b

open scoped Classical in
/-- **Comparison with a larger pseudodistance.** Let `D` be a pseudodistance on the unit interval
with times at all intermediate distances, for which the labels `z` are `1`-Lipschitz, and let `D'`
be a pseudodistance, at least `D`, with the same zeros, that satisfies the upper bound given by the
least label on an arc. Suppose that the volumes of the balls and the modulus of continuity of `D`
have the expected orders, that two points whose distance is the difference of their labels are coded
by the ends of an arc on which the labels are at least the smaller of the two, and that along the
geodesics from `s` to `t` the label varies at full speed at most points.
Then `D' s t = D (s, t)`. -/
theorem eq_of_isPseudoDist_of_le {z : C(I, ℝ)} {D : C(I × I, ℝ)}
    (hD : IsPseudoDist fun s t => D (s, t)) (hz : ∀ s t, |z s - z t| ≤ D (s, t))
    (hbetween : ∀ (s t : I) (x : ℝ), 0 ≤ x → x ≤ D (s, t) →
      ∃ r, D (s, r) = x ∧ D (r, t) = D (s, t) - x)
    (hV : ∀ δ ∈ Ioo (0 : ℝ) 1, ∃ C : ℝ, ∀ s : I, ∀ r : ℝ, 0 < r →
      volume.real {t : I | D (s, t) ≤ r} ≤ C * r ^ (4 - δ))
    (hK : ∀ α ∈ Ioo (0 : ℝ) (1 / 4), ∃ K : ℝ, ∀ s t : I,
      D (s, t) ≤ K * |(s : ℝ) - t| ^ α)
    (hG : ∀ a b : I, D (a, b) = z a - z b → ∃ s t : I,
      D (a, s) = 0 ∧ D (b, t) = 0 ∧
        ((∀ r ∈ uIcc s t, z t ≤ z r) ∨
          ∀ r ∉ Ioo (min s t) (max s t), z t ≤ z r))
    {D' : I → I → ℝ} (hD' : IsPseudoDist D') (hle : ∀ s t, D (s, t) ≤ D' s t)
    (hzero : ∀ s t, D (s, t) = 0 → D' s t = 0)
    (harc : ∀ (s t : I) (x : ℝ), s ≤ t →
      ((∀ r, s ≤ r → r ≤ t → x ≤ z r) ∨ ∀ r, r ≤ s ∨ t ≤ r → x ≤ z r) →
        D' s t ≤ z s + z t - 2 * x)
    {s t : I} {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1)
    (hcount : ∀ ω : ℝ → I, D (s, ω 0) = 0 → D (ω (D (s, t)), t) = 0 →
      (∀ a ∈ Icc 0 (D (s, t)), ∀ b ∈ Icc 0 (D (s, t)), D (ω a, ω b) = |a - b|) →
      ∀ u : ℚ, 0 < u → Tendsto (fun k : ℕ =>
        (((Finset.Ioo ⌊2 ^ k * (u : ℝ)⌋₊ ⌊2 ^ k * D (s, t)⌋₊).filter fun i : ℕ =>
          z (ω (i / 2 ^ k)) < z (ω ((i - 1) / 2 ^ k)) + 1 / 2 ^ k ∧
          z (ω (i / 2 ^ k)) < z (ω ((i + 1) / 2 ^ k)) + 1 / 2 ^ k).card : ℝ) *
          (2 : ℝ) ^ (-(1 - β) * k)) atTop (𝓝 0)) :
    D' s t = D (s, t) := by
  let c : PseudometricCode := ⟨D, ⟨hD.self, hD.symm, hD.triangle⟩⟩
  have hM : HasGeodesics c.Quotient := by
    apply hasGeodesics_of_exists_between
    intro x y r hr
    obtain ⟨a, rfl⟩ := c.proj_surjective x
    obtain ⟨b, rfl⟩ := c.proj_surjective y
    have hr0 : 0 ≤ r := hr.1
    have hrD : r ≤ D (a, b) := hr.2
    obtain ⟨m, ham, hmb⟩ := hbetween a b r hr0 hrD
    exact ⟨c.proj m, ham, hmb⟩
  let sec : c.Quotient → I := fun x => Classical.choose (c.proj_surjective x)
  have hsec : ∀ x, c.proj (sec x) = x := fun x => Classical.choose_spec (c.proj_surjective x)
  let E : c.Quotient → c.Quotient → ℝ := fun x y => D' (sec x) (sec y)
  have hEproj : ∀ a b : I, E (c.proj a) (c.proj b) = D' a b := by
    intro a b
    apply hD.eq_of_zero hD' hzero
    · exact c.proj_eq_proj_iff.mp (hsec (c.proj a))
    · exact c.proj_eq_proj_iff.mp (hsec (c.proj b))
  have hE : IsPseudoDist E := by
    refine ⟨fun x => hD'.self _, fun x y => hD'.symm _ _, fun x y w => hD'.triangle _ _ _⟩
  have hEle : ∀ x y : c.Quotient, dist x y ≤ E x y := by
    intro x y
    rw [← hsec x, ← hsec y, PseudometricCode.dist_proj, hEproj]
    exact hle _ _
  obtain ⟨K0, hK0⟩ := hK (1 / 8) ⟨by norm_num, by norm_num⟩
  have hD'holder : ∀ a b : I, D' a b ≤ 2 * max K0 0 * dist a b ^ (1 / 8 : ℝ) := by
    intro a b
    simpa [Subtype.dist_eq, Real.dist_eq] using
      le_holder hz hD' harc (by norm_num : (0 : ℝ) < 1 / 8) hK0 a b
  have hD'cont : Continuous fun q : I × I => D' q.1 q.2 :=
    continuous_pseudoDist_of_holder hD' (by norm_num : (0 : ℝ) < 1 / 8) hD'holder
  have hEcont : Continuous fun q : c.Quotient × c.Quotient => E q.1 q.2 := by
    let Q := fun q : I × I => (c.proj q.1, c.proj q.2)
    have hQsurj : Function.Surjective Q := c.proj_surjective.prodMap c.proj_surjective
    have hQcont : Continuous Q := c.continuous_proj.prodMap c.continuous_proj
    have hQ : IsQuotientMap Q := IsQuotientMap.of_surjective_continuous hQsurj hQcont
    apply hQ.continuous_iff.mpr
    have heq : (fun q : c.Quotient × c.Quotient => E q.1 q.2) ∘ Q =
        fun q : I × I => D' q.1 q.2 := by
      funext q
      exact hEproj q.1 q.2
    rw [heq]
    exact hD'cont
  have hH : ∀ δ ∈ Ioo (0 : ℝ) 1, ∃ C : ℝ, ∀ x y : c.Quotient,
      E x y ≤ C * dist x y ^ (1 - δ) := by
    intro δ hδ
    let δ₀ := δ / 2
    have hδ₀ : δ₀ ∈ Ioo (0 : ℝ) 1 := ⟨by dsimp [δ₀]; linarith [hδ.1],
      by dsimp [δ₀]; linarith [hδ.2]⟩
    obtain ⟨C, hC⟩ := hV δ₀ hδ₀
    let α := 1 / (4 + δ₀)
    have hden : (0 : ℝ) < 4 + δ₀ := by dsimp [δ₀]; linarith [hδ.1]
    have hα : 0 < α := one_div_pos.mpr hden
    have hα4 : α < 1 / 4 := by
      dsimp [α]
      exact one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 4) (by linarith [hδ₀.1])
    obtain ⟨K, hK'⟩ := hK α ⟨hα, hα4⟩
    obtain ⟨c', hc', hlower'⟩ := exists_le_volume_ball α (2 * max K 0) hα
    have hmod : ∀ a b : I, D' a b ≤ 2 * max K 0 * |(a : ℝ) - b| ^ α :=
      le_holder hz hD' harc hα hK'
    have hupper : ∀ x : c.Quotient, ∀ h ∈ Ioo (0 : ℝ) 1,
        (c.mass : Measure c.Quotient) (Metric.ball x h) ≤
          ENNReal.ofReal (C * h ^ (4 - δ₀)) := by
      intro x h hh
      obtain ⟨a, rfl⟩ := c.proj_surjective x
      change (volume.map c.proj) (Metric.ball (c.proj a) h) ≤ _
      rw [Measure.map_apply c.continuous_proj.measurable measurableSet_ball]
      have hsub : c.proj ⁻¹' Metric.ball (c.proj a) h ⊆ {b : I | D (a, b) ≤ h} := by
        intro b hb
        change dist (c.proj b) (c.proj a) < h at hb
        rw [PseudometricCode.dist_proj, hD.symm b a] at hb
        exact hb.le
      calc
        volume (c.proj ⁻¹' Metric.ball (c.proj a) h) ≤ volume {b : I | D (a, b) ≤ h} :=
          measure_mono hsub
        _ = ENNReal.ofReal (volume.real {b : I | D (a, b) ≤ h}) :=
          (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
        _ ≤ ENNReal.ofReal (C * h ^ (4 - δ₀)) := ENNReal.ofReal_le_ofReal (hC a h hh.1)
    have hlower : ∀ x : c.Quotient, ∀ h ∈ Ioo (0 : ℝ) 1,
        ENNReal.ofReal (c' * h ^ (4 + δ₀)) ≤
          (c.mass : Measure c.Quotient) {y | E x y < h} := by
      intro x h hh
      obtain ⟨a, rfl⟩ := c.proj_surjective x
      change ENNReal.ofReal (c' * h ^ (4 + δ₀)) ≤
        (volume.map c.proj) {y | E (c.proj a) y < h}
      have hconta : Continuous (fun y => E (c.proj a) y) :=
        hEcont.comp (continuous_const.prodMk continuous_id)
      change ENNReal.ofReal (c' * h ^ (4 + δ₀)) ≤
        (volume.map c.proj) ((fun y => E (c.proj a) y) ⁻¹' Iio h)
      rw [Measure.map_apply c.continuous_proj.measurable (isOpen_Iio.preimage hconta).measurableSet]
      have hpre : c.proj ⁻¹' ((fun y => E (c.proj a) y) ⁻¹' Iio h) =
          {b : I | D' a b < h} := by
        ext b
        change E (c.proj a) (c.proj b) < h ↔ D' a b < h
        rw [hEproj]
      rw [hpre]
      have hαinv : 1 / α = 4 + δ₀ := by simp [α]
      rw [← hαinv]
      exact hlower' D' hmod a h hh
    obtain ⟨A, hA⟩ := exists_le_rpow_dist hM hE hEle hEcont (c.mass : Measure c.Quotient)
      hδ₀.1 (by dsimp [δ₀]; linarith [hδ.2]) hc' hupper hlower
    have hexp : 1 - 2 * δ₀ = 1 - δ := by dsimp [δ₀]; ring
    rw [hexp] at hA
    exact ⟨A, hA⟩
  let L := D (s, t)
  have hL : 0 ≤ L := hD.nonneg s t
  obtain ⟨γ, hγ, hγ0, hγL⟩ := hM (c.proj s) (c.proj t)
  change IsGeodesicPath γ L at hγ
  change γ L = c.proj t at hγL
  let ω : ℝ → I := fun r => sec (γ r)
  have hω : ∀ r, c.proj (ω r) = γ r := fun r => hsec (γ r)
  have hω0 : D (s, ω 0) = 0 := by
    apply c.proj_eq_proj_iff.mp
    rw [hω, hγ0]
  have hωL : D (ω L, t) = 0 := by
    apply c.proj_eq_proj_iff.mp
    rw [hω, hγL]
  have hgeod : ∀ a ∈ Icc 0 L, ∀ b ∈ Icc 0 L, D (ω a, ω b) = |a - b| := by
    intro a ha b hb
    change dist (c.proj (ω a)) (c.proj (ω b)) = |a - b|
    rw [hω, hω]
    exact hγ a ha b hb
  have hcount' := hcount ω hω0 (by simpa [L] using hωL) (by simpa [L] using hgeod)
  have hbad : ∀ u : ℚ, 0 < u → Tendsto (fun k : ℕ =>
      (((Finset.Ico ⌊2 ^ k * (u : ℝ)⌋₊ ⌊2 ^ k * L⌋₊).filter fun i : ℕ =>
        E (γ (i / 2 ^ k)) (γ ((i + 1) / 2 ^ k)) ≠ 1 / 2 ^ k).card : ℝ) *
        (2 : ℝ) ^ (-(1 - β) * k)) atTop (𝓝 0) := by
    intro u hu
    have hp : 0 < 1 - β := sub_pos.mpr hβ.2
    have hpow0 : Tendsto (fun k : ℕ => ((2 : ℝ) ^ k) ^ (-(1 - β))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hp).comp
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
    have hpow : Tendsto (fun k : ℕ => (2 : ℝ) ^ (-(1 - β) * k)) atTop (𝓝 0) := by
      have hqpow : ∀ k : ℕ, ((2 : ℝ) ^ k) ^ (-(1 - β)) =
          (2 : ℝ) ^ (-(1 - β) * k) := by
        intro k
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1
        ring
      convert hpow0 using 1
      funext k
      exact (hqpow k).symm
    apply squeeze_zero (fun k => mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (by norm_num) _))
      (fun k => ?_)
    · simpa only [zero_add] using (hcount' u hu).add hpow
    · let lo := ⌊2 ^ k * (u : ℝ)⌋₊
      let hi := ⌊2 ^ k * L⌋₊
      let a := fun i : ℕ => z (ω (i / 2 ^ k))
      let bad := (Finset.Ico lo hi).filter fun i : ℕ =>
        E (γ (i / 2 ^ k)) (γ ((i + 1) / 2 ^ k)) ≠ 1 / 2 ^ k
      let slow := (Finset.Ioo lo hi).filter fun i : ℕ =>
        a i < a (i - 1) + 1 / 2 ^ k ∧ a i < a (i + 1) + 1 / 2 ^ k
      have hq : (0 : ℝ) < 2 ^ k := by positivity
      have hedge : ∀ i ∈ Finset.Ico lo hi, D (ω (i / 2 ^ k), ω ((i + 1) / 2 ^ k)) =
          1 / 2 ^ k := by
        intro i hiI
        have hiB : i < hi := (Finset.mem_Ico.mp hiI).2
        have hi1B : i + 1 ≤ hi := Nat.succ_le_of_lt hiB
        have hi1cast : (i : ℝ) + 1 ≤ (hi : ℝ) := by exact_mod_cast hi1B
        have hhicast : (hi : ℝ) ≤ 2 ^ k * L := by
          dsimp [hi]
          exact Nat.floor_le (by positivity)
        have hi1L : ((i : ℝ) + 1) / 2 ^ k ≤ L := by
          apply (div_le_iff₀ hq).2
          exact hi1cast.trans (by simpa [mul_comm] using hhicast)
        have hi0 : 0 ≤ (i : ℝ) / 2 ^ k := by positivity
        have hiL : (i : ℝ) / 2 ^ k ≤ L := by
          have hile : (i : ℝ) / 2 ^ k ≤ ((i : ℝ) + 1) / 2 ^ k := by
            apply div_le_div_of_nonneg_right (by linarith) hq.le
          exact hile.trans hi1L
        rw [hgeod _ ⟨hi0, hiL⟩ _ ⟨by positivity, hi1L⟩]
        rw [show (i : ℝ) / 2 ^ k - ((i : ℝ) + 1) / 2 ^ k = -(1 / 2 ^ k) by ring]
        rw [abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2 ^ k)]
      have ha : ∀ i ∈ Finset.Ico lo hi, |a i - a (i + 1)| ≤ 1 / 2 ^ k := by
        intro i hiI
        calc
          |a i - a (i + 1)| ≤ D (ω (i / 2 ^ k), ω ((i + 1) / 2 ^ k)) := by
            dsimp [a]
            simpa only [Nat.cast_add, Nat.cast_one] using
              hz (ω (i / 2 ^ k)) (ω (((i : ℝ) + 1) / 2 ^ k))
          _ = 1 / 2 ^ k := hedge i hiI
      have hsub : bad ⊆ (Finset.Ico lo hi).filter fun i => |a i - a (i + 1)| < 1 / 2 ^ k := by
        intro i hiI
        have hiIco := (Finset.mem_filter.mp hiI).1
        have hine := (Finset.mem_filter.mp hiI).2
        apply Finset.mem_filter.mpr
        refine ⟨hiIco, ?_⟩
        by_contra! hnot
        have heq : |a i - a (i + 1)| = 1 / 2 ^ k :=
          le_antisymm (ha i hiIco) hnot
        have hgood : D' (ω (i / 2 ^ k)) (ω ((i + 1) / 2 ^ k)) =
            D (ω (i / 2 ^ k), ω ((i + 1) / 2 ^ k)) :=
          eq_of_abs_label_eq hD hz hG hD' hle hzero harc (by
            calc
              |z (ω (i / 2 ^ k)) - z (ω ((i + 1) / 2 ^ k))| = 1 / 2 ^ k := by
                simpa only [a, Nat.cast_add, Nat.cast_one] using heq
              _ = D (ω (i / 2 ^ k), ω ((i + 1) / 2 ^ k)) := (hedge i hiIco).symm)
        apply hine
        calc
          E (γ (i / 2 ^ k)) (γ ((i + 1) / 2 ^ k)) =
              E (c.proj (ω (i / 2 ^ k))) (c.proj (ω ((i + 1) / 2 ^ k))) := by rw [hω, hω]
          _ = D' (ω (i / 2 ^ k)) (ω ((i + 1) / 2 ^ k)) := hEproj _ _
          _ = D (ω (i / 2 ^ k), ω ((i + 1) / 2 ^ k)) := hgood
          _ = 1 / 2 ^ k := hedge i hiIco
      have hcardNat : bad.card ≤ slow.card + 1 :=
        (Finset.card_le_card hsub).trans (card_slowEdge_le a (1 / 2 ^ k) lo hi ha)
      have hcard : (bad.card : ℝ) ≤ (slow.card : ℝ) + 1 := by exact_mod_cast hcardNat
      change (bad.card : ℝ) * (2 : ℝ) ^ (-(1 - β) * k) ≤
        (((Finset.Ioo ⌊2 ^ k * (u : ℝ)⌋₊ ⌊2 ^ k * L⌋₊).filter fun i : ℕ =>
          z (ω (i / 2 ^ k)) < z (ω ((i - 1) / 2 ^ k)) + 1 / 2 ^ k ∧
          z (ω (i / 2 ^ k)) < z (ω ((i + 1) / 2 ^ k)) + 1 / 2 ^ k).card : ℝ) *
            (2 : ℝ) ^ (-(1 - β) * k) + (2 : ℝ) ^ (-(1 - β) * k)
      have hbound : (bad.card : ℝ) * (2 : ℝ) ^ (-(1 - β) * k) ≤
          (slow.card : ℝ) * (2 : ℝ) ^ (-(1 - β) * k) + (2 : ℝ) ^ (-(1 - β) * k) := by
        calc
          (bad.card : ℝ) * (2 : ℝ) ^ (-(1 - β) * k) ≤
              ((slow.card : ℝ) + 1) * (2 : ℝ) ^ (-(1 - β) * k) :=
            mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg (by norm_num) _)
          _ = (slow.card : ℝ) * (2 : ℝ) ^ (-(1 - β) * k) +
              (2 : ℝ) ^ (-(1 - β) * k) := by ring
      have hslow : slow = (Finset.Ioo lo hi).filter fun i : ℕ =>
          z (ω (i / 2 ^ k)) < z (ω (((i : ℝ) - 1) / 2 ^ k)) + 1 / 2 ^ k ∧
          z (ω (i / 2 ^ k)) < z (ω ((i + 1) / 2 ^ k)) + 1 / 2 ^ k := by
        ext i
        simp only [slow, Finset.mem_filter]
        by_cases hiI : i ∈ Finset.Ioo lo hi
        · have hi1 : 1 ≤ i := by
            have hi0 := (Finset.mem_Ioo.mp hiI).1
            omega
          have hc : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by
            rw [Nat.cast_sub hi1]
            norm_num
          simp only [hiI, true_and]
          dsimp [a]
          rw [hc]
          simp only [Nat.cast_add, Nat.cast_one]
        · simp [hiI]
      have htarget :
          (Finset.Ioo ⌊2 ^ k * (u : ℝ)⌋₊ ⌊2 ^ k * L⌋₊).filter (fun i : ℕ =>
          z (ω (i / 2 ^ k)) < z (ω (((i : ℝ) - 1) / 2 ^ k)) + 1 / 2 ^ k ∧
          z (ω (i / 2 ^ k)) < z (ω ((i + 1) / 2 ^ k)) + 1 / 2 ^ k) = slow := by
        simpa only [lo, hi] using hslow.symm
      rw [htarget]
      exact hbound
  have hbadRat : ∀ u : ℚ, 0 < u → Tendsto (fun k : ℕ =>
      (((Finset.Ico ⌊(2 : ℚ) ^ k * u⌋₊ ⌊2 ^ k * L⌋₊).filter fun i : ℕ =>
        E (γ (i / 2 ^ k)) (γ ((i + 1) / 2 ^ k)) ≠ 1 / 2 ^ k).card : ℝ) *
        (2 : ℝ) ^ (-(1 - β) * k)) atTop (𝓝 0) := by
    intro u hu
    apply (hbad u hu).congr'
    filter_upwards [] with k
    have hfloor : ⌊(2 : ℚ) ^ k * u⌋₊ = ⌊(2 : ℝ) ^ k * (u : ℝ)⌋₊ := by
      rw [← Int.floor_toNat, ← Int.floor_toNat]
      congr 1
      norm_cast
    rw [hfloor]
  have hend : E (γ 0) (γ L) = L := eq_of_card_badEdge hE hEle hH hL hγ hβ hbadRat
  calc
    D' s t = E (c.proj s) (c.proj t) := (hEproj s t).symm
    _ = E (γ 0) (γ L) := by rw [hγ0, hγL]
    _ = L := hend
    _ = D (s, t) := rfl

end BrownianMap

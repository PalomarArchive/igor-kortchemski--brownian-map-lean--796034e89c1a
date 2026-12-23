/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Geodesics.UniformSlowCount
public import BrownianMap.Geometry.PseudometricCode
public import BrownianMap.Identification.MaximalDistance
public import BrownianMap.Identification.TwoMetrics
public import BrownianMap.Identification.ZeroSet
public import BrownianMap.Limits.DistanceModulus
public import BrownianMap.Limits.LabelGeodesic
public import BrownianMap.Limits.LimitCode
public import BrownianMap.Limits.TripleLaw
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# The limit distance is maximal among the pseudodistances below the arc bound

Almost surely, in a limit of the rescaled contour, labels and distances of uniform trees, the limit
distance equals every pseudodistance that dominates it, vanishes on pairs coding the same tree
point, and satisfies the upper bound given by the least label on an arc.
-/

@[expose] public section

open Filter Topology
open MeasureTheory Set BGW.ContinuumTrees.Coding
open scoped unitInterval

namespace BrownianMap

private lemma nonneg {M : Type*} {d : M → M → ℝ} (hd : IsPseudoDist d)
    (x y : M) : 0 ≤ d x y := by
  have h := hd.triangle x y x
  rw [hd.self, hd.symm y x] at h
  linarith

private lemma dist_unitInterval_le_one (s t : I) :
    |(s : ℝ) - (t : ℝ)| ≤ 1 := by
  have hs0 : (0 : ℝ) ≤ (s : ℝ) := s.property.1
  have hs1 : (s : ℝ) ≤ 1 := s.property.2
  have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.property.1
  have ht1 : (t : ℝ) ≤ 1 := t.property.2
  rw [abs_le]
  constructor <;> linarith

private lemma exists_exp_gt (α : ℝ) (hα0 : 0 < α) (hα4 : α < 1 / 4) :
    ∃ j : ℕ, α < 1 / 4 - 1 / ((j : ℝ) + 5) := by
  have hδ : 0 < 1 / 4 - α := sub_pos.mpr hα4
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 / 4 - α))
  refine ⟨n, ?_⟩
  have hden : (0 : ℝ) < (n : ℝ) + 5 := by positivity
  have hlt : 1 / ((n : ℝ) + 5) < 1 / 4 - α := by
    rw [div_lt_iff₀ hden]
    have h2 : (1 / (1 / 4 - α)) < (n : ℝ) + 5 := by
      have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    have h3 := (div_lt_iff₀ hδ).mp h2
    nlinarith
  linarith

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

private lemma continuous_of_holder {M : Type*} [PseudoMetricSpace M]
    {d : M → M → ℝ} (hd : IsPseudoDist d) {C α : ℝ} (hα : 0 < α)
    (hbound : ∀ x y, d x y ≤ C * dist x y ^ α) :
    Continuous fun p : M × M => d p.1 p.2 := by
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

private lemma zero_of_D_zero {e z : C(I, ℝ)} {D : C(I × I, ℝ)}
    (hLC : IsLimitCode e z D)
    (hVhalf : ∀ s : I, ∃ C : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      volume.real {t : I | D (s, t) ≤ ε} ≤ C * ε ^ (7 / 2 : ℝ))
    {D' : I → I → ℝ} (hD' : IsPseudoDist D')
    (hzero_coding : ∀ s t : I, codingDist e s t = 0 → D' s t = 0)
    (harc' : ∀ (s t : I) (a : ℝ), s ≤ t →
      ((∀ r, s ≤ r → r ≤ t → a ≤ z r) ∨ ∀ r, r ≤ s ∨ t ≤ r → a ≤ z r) →
        D' s t ≤ z s + z t - 2 * a)
    {s t : I} (hDst : D (s, t) = 0) : D' s t = 0 := by
  by_cases hcd : codingDist e s t = 0
  · exact hzero_coding s t hcd
  · obtain ⟨-, -, harc⟩ := hLC.leaf_and_forall_le_of_eq_zero hVhalf hDst hcd
    have hzst : z s = z t := by
      have hle := hLC.abs_sub_le s t
      rw [hDst] at hle
      have h0 : |z s - z t| = 0 := le_antisymm hle (abs_nonneg _)
      exact sub_eq_zero.mp (abs_eq_zero.mp h0)
    apply le_antisymm _ (nonneg hD' s t)
    rcases le_total s t with hst | hts
    · have hcond : (∀ r, s ≤ r → r ≤ t → z s ≤ z r) ∨
          ∀ r, r ≤ s ∨ t ≤ r → z s ≤ z r := by
        rcases harc with harc | harc
        · left
          intro r hsr hrt
          exact harc r (by rw [Set.uIcc_of_le hst]; exact ⟨hsr, hrt⟩)
        · right
          intro r hr
          apply harc r
          intro hmem
          have hmem' : r ∈ Set.Ioo s t := by
            simpa [min_eq_left hst, max_eq_right hst] using hmem
          rcases hr with hrs | htr
          · exact (not_le_of_gt hmem'.1) hrs
          · exact (not_lt_of_ge htr) hmem'.2
      have hbound := harc' s t (z s) hst hcond
      have hzero_le : z s + z t - 2 * z s = 0 := by rw [hzst]; ring
      linarith
    · have hcond : (∀ r, t ≤ r → r ≤ s → z s ≤ z r) ∨
          ∀ r, r ≤ t ∨ s ≤ r → z s ≤ z r := by
        rcases harc with harc | harc
        · left
          intro r htr hrs
          have hmem : r ∈ Set.uIcc s t := by
            rw [Set.uIcc_comm, Set.uIcc_of_le hts]
            exact ⟨htr, hrs⟩
          exact harc r hmem
        · right
          intro r hr
          apply harc r
          intro hmem
          have hmem' : r ∈ Set.Ioo t s := by
            simpa [min_eq_right hts, max_eq_left hts] using hmem
          rcases hr with hrt | hsr
          · exact (not_le_of_gt hmem'.1) hrt
          · exact (not_lt_of_ge hsr) hmem'.2
      have hbound := harc' t s (z s) hts hcond
      rw [hD'.symm s t]
      have hzero_le : z t + z s - 2 * z s = 0 := by rw [hzst]; ring
      linarith

open scoped Classical in
private theorem IsScaledTripleLimit.ae_forall_eq_of_isPseudoDist_aux
    (hvolume : ∀ {π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))},
      IsScaledTripleLimit π →
      ∀ᵐ x ∂(π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))),
        ∀ δ ∈ Ioo (0 : ℝ) 1, ∃ C : ℝ, ∀ s : I, ∀ r : ℝ, 0 < r →
          volume.real {t : I | x.2.2 (s, t) ≤ r} ≤ C * r ^ (4 - δ))
    (harc : ∀ {π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))},
      IsScaledTripleLimit π →
      ∀ᵐ x ∂(π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))),
        ∀ a b : I, x.2.2 (a, b) = x.2.1 a - x.2.1 b →
          ∃ s t : I, x.2.2 (a, s) = 0 ∧ x.2.2 (b, t) = 0 ∧
            ((∀ r ∈ uIcc s t, x.2.1 t ≤ x.2.1 r) ∨
              ∀ r ∉ Ioo (min s t) (max s t), x.2.1 t ≤ x.2.1 r))
    (hcount : ∃ β : ℝ, 0 < β ∧ β < 1 ∧
      ∀ π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)),
        IsScaledTripleLimit π →
          ∀ᵐ x ∂(π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))),
            ∀ᵐ p ∂(volume : Measure (I × I)), ∀ ω : ℝ → I,
              x.2.2 (p.1, ω 0) = 0 → x.2.2 (ω (x.2.2 p), p.2) = 0 →
                (∀ a ∈ Icc 0 (x.2.2 p), ∀ b ∈ Icc 0 (x.2.2 p),
                  x.2.2 (ω a, ω b) = |a - b|) →
                ∀ u : ℚ, 0 < u →
                  Tendsto (fun k : ℕ =>
                    (((Finset.Ioo ⌊2 ^ k * (u : ℝ)⌋₊ ⌊2 ^ k * x.2.2 p⌋₊).filter
                      fun i : ℕ => x.2.1 (ω (i / 2 ^ k)) <
                          x.2.1 (ω ((i - 1) / 2 ^ k)) + 1 / 2 ^ k ∧
                        x.2.1 (ω (i / 2 ^ k)) <
                          x.2.1 (ω ((i + 1) / 2 ^ k)) + 1 / 2 ^ k).card : ℝ) *
                      (2 : ℝ) ^ (-(1 - β) * k)) atTop (𝓝 0))
    {π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))}
    (h : IsScaledTripleLimit π) :
    ∀ᵐ x ∂(π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))),
      ∀ D' : I → I → ℝ, IsPseudoDist D' → (∀ s t, x.2.2 (s, t) ≤ D' s t) →
        (∀ s t, codingDist x.1 s t = 0 → D' s t = 0) →
        (∀ (s t : I) (a : ℝ), s ≤ t →
          ((∀ r, s ≤ r → r ≤ t → a ≤ x.2.1 r) ∨
            ∀ r, r ≤ s ∨ t ≤ r → a ≤ x.2.1 r) →
          D' s t ≤ x.2.1 s + x.2.1 t - 2 * a) →
        ∀ s t, D' s t = x.2.2 (s, t) := by
  obtain ⟨β, hβ0, hβ1, hcount⟩ := hcount
  have hαseq : ∀ᵐ x ∂(π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))),
      ∀ j : ℕ, ∃ K : ℝ, ∀ s t : I, x.2.2 (s, t) ≤
        K * |(s : ℝ) - t| ^ (1 / 4 - 1 / ((j : ℝ) + 5)) := by
    rw [ae_all_iff]
    intro j
    have hα0 : 0 < 1 / 4 - 1 / ((j : ℝ) + 5) := by
      have hle : (1 : ℝ) / ((j : ℝ) + 5) ≤ 1 / 5 := by
        apply one_div_le_one_div_of_le (by norm_num)
        have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        linarith
      have hlt : (1 : ℝ) / 5 < 1 / 4 := by norm_num
      linarith
    have hαlt : 1 / 4 - 1 / ((j : ℝ) + 5) < 1 / 4 := by
      have hpos : (0 : ℝ) < 1 / ((j : ℝ) + 5) := by positivity
      linarith
    simpa using h.ae_exists_dist_le_rpow hα0 hαlt
  have hmod : ∀ᵐ x ∂(π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))),
      ∀ α ∈ Ioo (0 : ℝ) (1 / 4), ∃ K : ℝ, ∀ s t : I,
        x.2.2 (s, t) ≤ K * |(s : ℝ) - t| ^ α := by
    filter_upwards [hαseq] with x hx
    intro α hα
    obtain ⟨j, hj⟩ := exists_exp_gt α hα.1 hα.2
    obtain ⟨K, hK⟩ := hx j
    refine ⟨max K 0, fun s t => ?_⟩
    have hbase0 : 0 ≤ |(s : ℝ) - (t : ℝ)| := abs_nonneg _
    have hbase1 : |(s : ℝ) - (t : ℝ)| ≤ 1 := dist_unitInterval_le_one s t
    have hpow : |(s : ℝ) - (t : ℝ)| ^ (1 / 4 - 1 / ((j : ℝ) + 5)) ≤
        |(s : ℝ) - (t : ℝ)| ^ α :=
      Real.rpow_le_rpow_of_exponent_ge' hbase0 hbase1 hα.1.le hj.le
    calc
      x.2.2 (s, t) ≤ K * |(s : ℝ) - (t : ℝ)| ^ (1 / 4 - 1 / ((j : ℝ) + 5)) := hK s t
      _ ≤ max K 0 * |(s : ℝ) - (t : ℝ)| ^ (1 / 4 - 1 / ((j : ℝ) + 5)) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hbase0 _)
      _ ≤ max K 0 * |(s : ℝ) - (t : ℝ)| ^ α :=
        mul_le_mul_of_nonneg_left hpow (le_max_right _ _)
  filter_upwards [h.ae_isLimitCode, hvolume h, harc h, hmod, hcount π h]
    with x hLC hV hArc hK hcount_x
  intro D' hD' hle hzero_coding harcD'
  have hVhalf : ∀ s : I, ∃ C : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      volume.real {t : I | x.2.2 (s, t) ≤ ε} ≤ C * ε ^ (7 / 2 : ℝ) := by
    intro s
    have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
    obtain ⟨C, hC⟩ := hV (1 / 2) hhalf
    refine ⟨C, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hpow : ε ^ (4 - (1 / 2 : ℝ)) = ε ^ (7 / 2 : ℝ) := by norm_num
    have hle := hC s ε hε
    rwa [hpow] at hle
  have hzero_D : ∀ s t : I, x.2.2 (s, t) = 0 → D' s t = 0 := by
    intro s t hDst
    exact zero_of_D_zero hLC hVhalf hD' hzero_coding harcD' hDst
  have hae_eq : (fun p : I × I => D' p.1 p.2) =ᵐ[(volume : Measure (I × I))]
      (fun p : I × I => x.2.2 p) := by
    filter_upwards [hcount_x] with p hp
    exact eq_of_isPseudoDist_of_le (s := p.1) (t := p.2) hLC.isPseudoDist hLC.abs_sub_le
      hLC.exists_between hV hK hArc hD' hle hzero_D harcD' ⟨hβ0, hβ1⟩ hp
  obtain ⟨K0, hK0⟩ := hK (1 / 8) ⟨by norm_num, by norm_num⟩
  have hD'holder : ∀ a b : I, D' a b ≤ 2 * max K0 0 * dist a b ^ (1 / 8 : ℝ) := by
    intro a b
    simpa [Subtype.dist_eq, Real.dist_eq] using
      le_holder hLC.abs_sub_le hD' harcD' (by norm_num : (0 : ℝ) < 1 / 8) hK0 a b
  have hD'cont : Continuous fun q : I × I => D' q.1 q.2 :=
    continuous_of_holder hD' (by norm_num : (0 : ℝ) < 1 / 8) hD'holder
  let openPosI : (volume : Measure I).IsOpenPosMeasure :=
    isOpenPosMeasure_volume_unitInterval
  let openPosProd : (volume : Measure (I × I)).IsOpenPosMeasure := inferInstance
  have hfun : (fun p : I × I => D' p.1 p.2) = (fun p : I × I => x.2.2 p) :=
    (hD'cont.ae_eq_iff_eq (volume : Measure (I × I)) x.2.2.continuous).mp hae_eq
  intro s t
  exact congrFun hfun (s, t)

open scoped Classical in
/-- **The limit distance is the largest one.** Almost surely, in a limit `(e, z, D)` of the
rescaled contour, labels and distances of uniform trees, `D` is equal to every pseudodistance that
is at least `D`, vanishes for two times of the same point of the tree, and satisfies the upper bound
given by the least label on an arc. -/
theorem IsScaledTripleLimit.ae_forall_eq_of_isPseudoDist
    {π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))}
    (h : IsScaledTripleLimit π) :
    ∀ᵐ x ∂(π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))),
      ∀ D' : I → I → ℝ, IsPseudoDist D' → (∀ s t, x.2.2 (s, t) ≤ D' s t) →
        (∀ s t, codingDist x.1 s t = 0 → D' s t = 0) →
        (∀ (s t : I) (a : ℝ), s ≤ t →
          ((∀ r, s ≤ r → r ≤ t → a ≤ x.2.1 r) ∨
            ∀ r, r ≤ s ∨ t ≤ r → a ≤ x.2.1 r) →
          D' s t ≤ x.2.1 s + x.2.1 t - 2 * a) →
        ∀ s t, D' s t = x.2.2 (s, t) :=
  IsScaledTripleLimit.ae_forall_eq_of_isPseudoDist_aux
    (fun h => IsScaledTripleLimit.ae_forall_exists_volume_le h)
    (fun h => IsScaledTripleLimit.ae_forall_exists_arc_of_dist_eq_sub h)
    exists_forall_ae_ae_tendsto_card_slow h

end BrownianMap

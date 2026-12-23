/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Limits.TripleLaw
public import BrownianMap.Limits.DistanceTable
public import BrownianMap.Snake.CodeLimit
public import BrownianMap.Snake.LabelRegularity
public import BrownianMap.Snake.ExcursionRegularity

/-!
# Modulus of continuity of the limit distance
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set BGW.ContinuumTrees BGW.ContinuumTrees.Coding
open scoped unitInterval NNReal ENNReal

namespace BrownianMap

private lemma abs_sub_le_of_holderWith {z : C(I, ℝ)} {C β : ℝ≥0} (h : HolderWith C β z)
    (s t : I) :
    |z s - z t| ≤ (C : ℝ) * |(s : ℝ) - (t : ℝ)| ^ (β : ℝ) := by
  have h' := h s t
  have hdistz : dist (z s) (z t) = |z s - z t| := Real.dist_eq _ _
  have hdistst : dist s t = |(s : ℝ) - (t : ℝ)| := by rw [Subtype.dist_eq, Real.dist_eq]
  rw [edist_dist, edist_dist, hdistz, hdistst] at h'
  have hC_enn : (C : ℝ≥0∞) = ENNReal.ofReal (C : ℝ) := by
    rw [← ENNReal.ofReal_coe_nnreal]
  have hpow_enn : (ENNReal.ofReal |(s : ℝ) - (t : ℝ)|) ^ (β : ℝ) =
      ENNReal.ofReal (|(s : ℝ) - (t : ℝ)| ^ (β : ℝ)) :=
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (NNReal.coe_nonneg β)
  rw [hC_enn, hpow_enn, ← ENNReal.ofReal_mul (NNReal.coe_nonneg C)] at h'
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (NNReal.coe_nonneg C) (Real.rpow_nonneg (abs_nonneg _) _))).1 h'

private lemma exists_nat_abs_sub_le_of_holderWith {z : C(I, ℝ)} {C β : ℝ≥0}
    (h : HolderWith C β z) :
    ∃ N : ℕ, ∀ s t : I,
      |z s - z t| ≤ (N : ℝ) * |(s : ℝ) - (t : ℝ)| ^ (β : ℝ) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (C : ℝ)
  refine ⟨N, fun s t => ?_⟩
  have hpow_nonneg : 0 ≤ |(s : ℝ) - (t : ℝ)| ^ (β : ℝ) :=
    Real.rpow_nonneg (abs_nonneg _) _
  exact (abs_sub_le_of_holderWith h s t).trans
    (mul_le_mul_of_nonneg_right hN hpow_nonneg)

private lemma dist_le_rpow_of_label_bound {e z : C(I, ℝ)} {D : C(I × I, ℝ)}
    (h : IsDistanceTableLimit e z D) {α : ℝ} (hα : 0 < α) {K : ℝ} (hK : 0 ≤ K)
    (hz : ∀ s t : I, |z s - z t| ≤ K * |(s : ℝ) - (t : ℝ)| ^ α) :
    ∀ s t : I, D (s, t) ≤ (2 * K) * |(s : ℝ) - (t : ℝ)| ^ α := by
  have hP := h.isPseudoDist
  suffices hst : ∀ {s t : I}, s ≤ t →
      D (s, t) ≤ (2 * K) * |(s : ℝ) - (t : ℝ)| ^ α by
    intro s t
    rcases le_total s t with hle | hle
    · exact hst hle
    · rw [hP.symm s t]
      calc D (t, s) ≤ (2 * K) * |(t : ℝ) - (s : ℝ)| ^ α := hst hle
        _ = (2 * K) * |(s : ℝ) - (t : ℝ)| ^ α := by rw [abs_sub_comm]
  intro s t hle
  obtain ⟨r, hr, hmin⟩ := exists_intervalMin z s t
  rw [Set.uIcc_of_le hle] at hr
  have hsr : s ≤ r := hr.1
  have hrt : r ≤ t := hr.2
  have hmin' : ∀ u : I, s ≤ u → u ≤ t → z r ≤ z u := by
    intro u hsu hut
    have hu : u ∈ Set.uIcc s t := by
      rw [Set.uIcc_of_le hle]
      exact ⟨hsu, hut⟩
    rw [← hmin]
    exact intervalMin_le z s t hu
  have hleD := h.le_add_sub (m := z r) hle (Or.inl hmin')
  have hzr_s : z r ≤ z s := hmin' s le_rfl hle
  have hzr_t : z r ≤ z t := hmin' t hle le_rfl
  have hsr_abs : |(s : ℝ) - (r : ℝ)| ≤ |(s : ℝ) - (t : ℝ)| := by
    have hsle : (s : ℝ) ≤ (r : ℝ) := by exact_mod_cast hsr
    have hrt' : (r : ℝ) ≤ (t : ℝ) := by exact_mod_cast hrt
    have hst' : (s : ℝ) ≤ (t : ℝ) := by exact_mod_cast hle
    rw [abs_of_nonpos (sub_nonpos.mpr hsle), abs_of_nonpos (sub_nonpos.mpr hst')]
    linarith
  have htr_abs : |(t : ℝ) - (r : ℝ)| ≤ |(s : ℝ) - (t : ℝ)| := by
    have hsle : (s : ℝ) ≤ (r : ℝ) := by exact_mod_cast hsr
    have hrt' : (r : ℝ) ≤ (t : ℝ) := by exact_mod_cast hrt
    have hst' : (s : ℝ) ≤ (t : ℝ) := by exact_mod_cast hle
    rw [abs_of_nonneg (sub_nonneg.mpr hrt'), abs_of_nonpos (sub_nonpos.mpr hst')]
    linarith
  have hsr_pow : |(s : ℝ) - (r : ℝ)| ^ α ≤ |(s : ℝ) - (t : ℝ)| ^ α :=
    Real.rpow_le_rpow (abs_nonneg _) hsr_abs hα.le
  have htr_pow : |(t : ℝ) - (r : ℝ)| ^ α ≤ |(s : ℝ) - (t : ℝ)| ^ α :=
    Real.rpow_le_rpow (abs_nonneg _) htr_abs hα.le
  have h1 : z s - z r ≤ K * |(s : ℝ) - (t : ℝ)| ^ α := by
    have hzsr : z s - z r = |z s - z r| := by
      rw [abs_of_nonneg (sub_nonneg.mpr hzr_s)]
    rw [hzsr]
    calc |z s - z r| ≤ K * |(s : ℝ) - (r : ℝ)| ^ α := hz s r
      _ ≤ K * |(s : ℝ) - (t : ℝ)| ^ α :=
          mul_le_mul_of_nonneg_left hsr_pow hK
  have h2 : z t - z r ≤ K * |(s : ℝ) - (t : ℝ)| ^ α := by
    have hztr : z t - z r = |z t - z r| := by
      rw [abs_of_nonneg (sub_nonneg.mpr hzr_t)]
    rw [hztr]
    calc |z t - z r| ≤ K * |(t : ℝ) - (r : ℝ)| ^ α := hz t r
      _ ≤ K * |(s : ℝ) - (t : ℝ)| ^ α :=
          mul_le_mul_of_nonneg_left htr_pow hK
  calc D (s, t) ≤ z s + z t - 2 * z r := hleD
    _ = (z s - z r) + (z t - z r) := by ring
    _ ≤ K * |(s : ℝ) - (t : ℝ)| ^ α + K * |(s : ℝ) - (t : ℝ)| ^ α :=
        add_le_add h1 h2
    _ = (2 * K) * |(s : ℝ) - (t : ℝ)| ^ α := by ring

/-- **Modulus of continuity of the limit distance.** Almost surely, in a limit of the rescaled
contour, labels and distances of uniform trees, the distance of two times is at most a constant
times `|s - t| ^ α`, for each `α < 1 / 4`. -/
theorem IsScaledTripleLimit.ae_exists_dist_le_rpow
    {π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))}
    (h : IsScaledTripleLimit π) {α : ℝ} (hα : 0 < α) (hα' : α < 1 / 4) :
    ∀ᵐ x ∂(π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))),
      ∃ K : ℝ, ∀ s t : I, x.2.2 (s, t) ≤ K * |(s : ℝ) - t| ^ α := by
  let β : ℝ≥0 := ⟨α, hα.le⟩
  let γ : ℝ≥0 := ⟨α + 1 / 4, by linarith⟩
  have hγ0 : 0 < γ := by
    apply NNReal.coe_pos.mp
    change 0 < α + 1 / 4
    linarith
  have hγlt : γ < 2⁻¹ := by
    apply NNReal.coe_lt_coe.mp
    change α + 1 / 4 < ((2⁻¹ : ℝ≥0) : ℝ)
    rw [NNReal.coe_inv]
    norm_num
    linarith
  have hβ0 : 0 < β := by
    apply NNReal.coe_pos.mp
    exact hα
  have hβlt : β < γ / 2 := by
    apply NNReal.coe_lt_coe.mp
    rw [NNReal.coe_div]
    change α < (α + 1 / 4) / 2
    linarith
  let P : C(I, ℝ) → C(I, ℝ) → Prop := fun _ z =>
    ∃ N : ℕ, ∀ s t : I,
      |z s - z t| ≤ (N : ℝ) * |(s : ℝ) - (t : ℝ)| ^ α
  have hPmeas : MeasurableSet {p : C(I, ℝ) × C(I, ℝ) | P p.1 p.2} := by
    have hset : {p : C(I, ℝ) × C(I, ℝ) | P p.1 p.2} =
        ⋃ N : ℕ, {p : C(I, ℝ) × C(I, ℝ) | ∀ s t : I,
          |p.2 s - p.2 t| ≤ (N : ℝ) * |(s : ℝ) - (t : ℝ)| ^ α} := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, P]
    rw [hset]
    refine MeasurableSet.iUnion fun N => ?_
    have hclosed : IsClosed {p : C(I, ℝ) × C(I, ℝ) | ∀ s t : I,
        |p.2 s - p.2 t| ≤ (N : ℝ) * |(s : ℝ) - (t : ℝ)| ^ α} := by
      have hset' : {p : C(I, ℝ) × C(I, ℝ) | ∀ s t : I,
          |p.2 s - p.2 t| ≤ (N : ℝ) * |(s : ℝ) - (t : ℝ)| ^ α} =
          ⋂ s : I, ⋂ t : I,
            {p : C(I, ℝ) × C(I, ℝ) |
              |p.2 s - p.2 t| ≤ (N : ℝ) * |(s : ℝ) - (t : ℝ)| ^ α} := by
        ext p
        simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      rw [hset']
      refine isClosed_iInter fun s => isClosed_iInter fun t => ?_
      have hcont : Continuous (fun p : C(I, ℝ) × C(I, ℝ) => |p.2 s - p.2 t|) :=
        (((continuous_eval_const s).comp continuous_snd).sub
          ((continuous_eval_const t).comp continuous_snd)).abs
      exact isClosed_le hcont continuous_const
    exact hclosed.measurableSet
  have hgauss : ∀ᵐ e ∂(StandardBrownianExcursion.law : Measure C(I, ℝ)),
      ∀ ν : Measure C(I, ℝ),
        IsGaussianProcess (fun (t : I) (z : C(I, ℝ)) => z t) ν →
        (∀ t, ∫ z, z t ∂ν = 0) →
        (∀ s t, ∫ z, z s * z t ∂ν = intervalMin e s t) →
          ∀ᵐ z ∂ν, P e z := by
    filter_upwards [ae_holderWith_excursion hγ0 hγlt] with e he ν hg hm hc
    obtain ⟨K, hK⟩ := he
    filter_upwards [ae_exists_holderWith_of_covariance hγ0 hK hg hm hc hβ0 hβlt]
      with z hz
    obtain ⟨C, hC⟩ := hz
    exact exists_nat_abs_sub_le_of_holderWith hC
  let codeProj : C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ) → C(I, ℝ) × C(I, ℝ) :=
    fun x => (x.1, x.2.1)
  have hcode : ∀ᵐ p ∂((π.map codeProj : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))) :
      Measure (C(I, ℝ) × C(I, ℝ))), P p.1 p.2 := by
    exact IsScaledCodeLimit.ae_of_ae_gaussian h.isScaledCodeLimit hPmeas hgauss
  have hmeasProj : Measurable codeProj :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hlabel : ∀ᵐ x ∂(π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))),
      P x.1 x.2.1 := by
    rw [ProbabilityMeasure.toMeasure_map] at hcode
    exact ae_of_ae_map hmeasProj.aemeasurable hcode
  filter_upwards [hlabel, h.ae_isDistanceTableLimit] with x hx hdist
  obtain ⟨N, hN⟩ := hx
  exact ⟨2 * (N : ℝ), dist_le_rpow_of_label_bound hdist hα (Nat.cast_nonneg N) hN⟩

end BrownianMap

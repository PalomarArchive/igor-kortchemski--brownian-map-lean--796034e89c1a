/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.ContinuumTrees.CodingQuotient
public import BrownianMap.Probability.Kolmogorov
public import BrownianMotion.Gaussian.Moment
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Regularity of Gaussian labels for the distance of the tree

For a continuous coding function `e` on the unit interval which is Hölder continuous with exponent
`α`, and a centred Gaussian process `z` on the unit interval with covariance
`min_{[s,t]} e`, we prove that almost surely `z` is Hölder continuous with respect to the
pseudodistance `codingDist e`, with any exponent `β < 1 / 2`, and is Hölder continuous in time
with any exponent smaller than `α / 2`. In particular, times coding the same point of the tree
have the same label.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped unitInterval NNReal ENNReal
open BGW.ContinuumTrees.Coding

namespace BrownianMap

private lemma codingDist_le_two_mul {e : C(I, ℝ)} {K α : ℝ≥0} (hα : 0 < α)
    (he : HolderWith K α e) (s t : I) :
    codingDist e s t ≤ 2 * (K : ℝ) * |(s : ℝ) - (t : ℝ)| ^ (α : ℝ) := by
  obtain ⟨r, hr, hmin⟩ := exists_intervalMin e s t
  have hrR : (r : ℝ) ∈ Set.uIcc (s : ℝ) (t : ℝ) := by
    rw [Set.mem_uIcc] at hr ⊢
    rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    · exact Or.inr ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  have hsr : dist s r ≤ dist s t := by
    simpa only [Subtype.dist_eq] using Real.dist_left_le_of_mem_uIcc hrR
  have htr : dist t r ≤ dist s t := by
    have hrt : (r : ℝ) ∈ Set.uIcc (t : ℝ) (s : ℝ) := by
      rwa [Set.uIcc_comm]
    have h' : dist (t : ℝ) (r : ℝ) ≤ dist (t : ℝ) (s : ℝ) :=
      Real.dist_left_le_of_mem_uIcc hrt
    simpa only [Subtype.dist_eq, Real.dist_eq, dist_comm] using h'
  have hs_le : dist s r ^ (α : ℝ) ≤ dist s t ^ (α : ℝ) :=
    Real.rpow_le_rpow dist_nonneg hsr (by exact_mod_cast hα.le)
  have ht_le : dist t r ^ (α : ℝ) ≤ dist s t ^ (α : ℝ) :=
    Real.rpow_le_rpow dist_nonneg htr (by exact_mod_cast hα.le)
  have h1 := he.dist_le s r
  have h2 := he.dist_le t r
  have h1' : dist (e s) (e r) ≤ (K : ℝ) * dist s t ^ (α : ℝ) :=
    le_trans h1 (mul_le_mul_of_nonneg_left hs_le (NNReal.coe_nonneg K))
  have h2' : dist (e t) (e r) ≤ (K : ℝ) * dist s t ^ (α : ℝ) :=
    le_trans h2 (mul_le_mul_of_nonneg_left ht_le (NNReal.coe_nonneg K))
  have hds : dist (e s) (e r) = |e s - e r| := Real.dist_eq _ _
  have hdt : dist (e t) (e r) = |e t - e r| := Real.dist_eq _ _
  have hst : dist s t = |(s : ℝ) - (t : ℝ)| := by rw [Subtype.dist_eq, Real.dist_eq]
  calc codingDist e s t
      = (e s - e r) + (e t - e r) := by rw [codingDist, hmin]; ring
    _ ≤ |e s - e r| + |e t - e r| := by
        gcongr <;> exact le_abs_self _
    _ ≤ (K : ℝ) * |(s : ℝ) - (t : ℝ)| ^ (α : ℝ) +
          (K : ℝ) * |(s : ℝ) - (t : ℝ)| ^ (α : ℝ) := by
        rw [hst] at h1' h2'
        rw [← hds, ← hdt]
        exact add_le_add h1' h2'
    _ = 2 * (K : ℝ) * |(s : ℝ) - (t : ℝ)| ^ (α : ℝ) := by ring

private lemma abs_sub_le_one_of_unitInterval (s t : I) :
    |(s : ℝ) - (t : ℝ)| ≤ 1 := by
  rw [abs_le]
  have hs0 : (0 : ℝ) ≤ (s : ℝ) := s.2.1
  have hs1 : (s : ℝ) ≤ 1 := s.2.2
  have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  constructor <;> linarith

private lemma codingDist_le_two_mul_coe {e : C(I, ℝ)} {K α : ℝ≥0} (hα : 0 < α)
    (he : HolderWith K α e) (s t : I) :
    codingDist e s t ≤ 2 * (K : ℝ) := by
  have h := codingDist_le_two_mul hα he s t
  have h1 : |(s : ℝ) - (t : ℝ)| ^ (α : ℝ) ≤ 1 :=
    Real.rpow_le_one (abs_nonneg _) (abs_sub_le_one_of_unitInterval s t) (by exact_mod_cast hα.le)
  have h2 : (2 : ℝ) * (K : ℝ) * |(s : ℝ) - (t : ℝ)| ^ (α : ℝ) ≤ 2 * (K : ℝ) * 1 := by
    gcongr
  linarith

private lemma ediam_point_le {e : C(I, ℝ)} {K α : ℝ≥0} (hα : 0 < α)
    (he : HolderWith K α e) :
    Metric.ediam (Set.univ : Set (Point e)) ≤ ENNReal.ofReal (2 * (K : ℝ)) := by
  refine Metric.ediam_le fun x _ y _ => ?_
  change edist (Point.mk x.time) (Point.mk y.time) ≤ ENNReal.ofReal (2 * (K : ℝ))
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal (codingDist_le_two_mul_coe hα he x.time y.time)

private lemma coveringNumber_unitInterval_univ (ε : ℝ≥0) :
    Metric.coveringNumber ε (Set.univ : Set I) = Metric.coveringNumber ε (Set.Icc (0 : ℝ) 1) := by
  have hiso : Isometry ((↑) : I → ℝ) := isometry_subtype_coe
  have hrange : ((↑) : I → ℝ) '' (Set.univ : Set I) = Set.Icc (0 : ℝ) 1 := by
    ext x
    simp [unitInterval]
  rw [← hrange]
  exact (hiso.coveringNumber_image' (A := Set.univ) Subtype.coe_injective.injOn).symm

private lemma ennreal_one_div_rpow_eq {K0 ε d : ℝ} (hK0 : 0 < K0) (hε : 0 < ε) (hd : 0 < d) :
    (1 : ℝ≥0∞) / ENNReal.ofReal ((ε / K0) ^ d) =
      ENNReal.ofReal (K0 ^ d) * (ENNReal.ofReal ε)⁻¹ ^ d := by
  set δ : ℝ := (ε / K0) ^ d
  have hδpos : 0 < δ := Real.rpow_pos_of_pos (div_pos hε hK0) d
  have hL : (1 : ℝ≥0∞) / ENNReal.ofReal δ = ENNReal.ofReal δ⁻¹ := by
    rw [div_eq_mul_inv, one_mul]
    exact (ENNReal.ofReal_inv_of_pos hδpos).symm
  have hR : ENNReal.ofReal (K0 ^ d) * (ENNReal.ofReal ε)⁻¹ ^ d =
      ENNReal.ofReal (K0 ^ d * (ε⁻¹) ^ d) := by
    rw [show (ENNReal.ofReal ε)⁻¹ = ENNReal.ofReal ε⁻¹ from (ENNReal.ofReal_inv_of_pos hε).symm]
    rw [ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr hε.le) hd.le]
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hK0.le d)]
  rw [hL, hR]
  congr 1
  have h1 : (ε / K0)⁻¹ = K0 / ε := by field_simp
  have h2 : δ⁻¹ = ((ε / K0)⁻¹) ^ d := by
    dsimp [δ]
    rw [← Real.inv_rpow (div_nonneg hε.le hK0.le) d]
  rw [h2, h1, Real.div_rpow hK0.le hε.le d, div_eq_mul_inv, Real.inv_rpow hε.le d]

private lemma hasCoveringExponent_point {e : C(I, ℝ)} {K α : ℝ≥0} (hα : 0 < α)
    (he : HolderWith K α e) :
    ∃ c : ℝ≥0∞, c ≠ ∞ ∧ Metric.HasCoveringExponent (Set.univ : Set (Point e)) c (1 / (α : ℝ)) := by
  by_cases hK : K = 0
  · refine ⟨1, by simp, ?_⟩
    have hediam0 : Metric.ediam (Set.univ : Set (Point e)) = 0 := by
      apply le_antisymm
      · have h := ediam_point_le hα he
        rw [hK] at h
        simpa using h
      · exact zero_le
    refine ⟨by simp [hediam0], ?_⟩
    intro ε hε
    have hε0 : ε = 0 := by
      have hle : (ε : ℝ≥0∞) ≤ 0 := by simpa [hediam0] using hε
      have hz : (ε : ℝ≥0∞) = 0 := le_antisymm hle zero_le
      exact_mod_cast hz
    subst hε0
    have hd : 0 < (1 : ℝ) / (α : ℝ) := by
      have : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα
      positivity
    have hcoe0 : ((0 : ℝ≥0) : ℝ≥0∞) = 0 := by simp
    rw [hcoe0, ENNReal.inv_zero, ENNReal.top_rpow_of_pos hd]
    simp
  · have hKpos : (0 : ℝ) < (K : ℝ) := by
      exact_mod_cast by have hKpos' : (0 : ℝ≥0) < K := pos_of_ne_zero hK; exact_mod_cast hKpos'
    let K0 : ℝ := 2 * (K : ℝ)
    have hK0pos : 0 < K0 := by positivity
    let d : ℝ := 1 / (α : ℝ)
    have hdpos : 0 < d := by
      have : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα
      dsimp [d]; positivity
    let c : ℝ≥0∞ := ENNReal.ofReal (K0 ^ d)
    have hc_ne_top : c ≠ ∞ := ENNReal.ofReal_ne_top
    have hc_ne_zero : c ≠ 0 := by
      have hpos : 0 < K0 ^ d := Real.rpow_pos_of_pos hK0pos d
      exact ne_of_gt (ENNReal.ofReal_pos.mpr hpos)
    refine ⟨c, hc_ne_top, ?_⟩
    refine ⟨?_, ?_⟩
    · refine lt_of_le_of_lt (b := ENNReal.ofReal K0) ?_ ENNReal.ofReal_lt_top
      simpa [K0] using ediam_point_le hα he
    · intro ε hε
      by_cases hε0 : ε = 0
      · subst hε0
        have hd' : 0 < (1 : ℝ) / (α : ℝ) := hdpos
        have hcoe0 : ((0 : ℝ≥0) : ℝ≥0∞) = 0 := by simp
        rw [hcoe0, ENNReal.inv_zero, ENNReal.top_rpow_of_pos hd', ENNReal.mul_top hc_ne_zero]
        exact le_top
      · have hεpos : 0 < ε := lt_of_le_of_ne ε.coe_nonneg (Ne.symm hε0)
        have hε_le_real : (ε : ℝ) ≤ K0 := by
          have hle : (ε : ℝ≥0∞) ≤ ENNReal.ofReal K0 := by
            calc (ε : ℝ≥0∞) ≤ Metric.ediam (Set.univ : Set (Point e)) := hε
              _ ≤ ENNReal.ofReal (2 * (K : ℝ)) := ediam_point_le hα he
          rw [← ENNReal.ofReal_coe_nnreal] at hle
          exact (ENNReal.ofReal_le_ofReal_iff hK0pos.le).mp hle
        set δ : ℝ := ((ε : ℝ) / K0) ^ d
        have hδpos : 0 < δ := Real.rpow_pos_of_pos (div_pos (by exact_mod_cast hεpos) hK0pos) d
        have hδle : δ ≤ 1 := by
          refine Real.rpow_le_one (div_nonneg (by exact_mod_cast hεpos.le) hK0pos.le) ?_ hdpos.le
          rw [div_le_one hK0pos]
          exact hε_le_real
        let δ' : ℝ≥0 := NNReal.mk δ hδpos.le
        have hδ'le : δ' ≤ 1 := by exact_mod_cast hδle
        have hcovI : (Metric.coveringNumber δ' (Set.univ : Set I) : ℝ≥0∞) ≤
            1 / (δ' : ℝ≥0∞) := by
          calc (Metric.coveringNumber δ' (Set.univ : Set I) : ℝ≥0∞)
              = (Metric.coveringNumber δ' (Set.Icc (0 : ℝ) 1) : ℝ≥0∞) := by
                rw [coveringNumber_unitInterval_univ]
            _ ≤ 1 / (δ' : ℝ≥0∞) := coveringNumber_Icc_zero_one_le_one_div hδ'le
        have hδ'pos_enn : (0 : ℝ≥0∞) < (δ' : ℝ≥0∞) := by
          exact_mod_cast hδpos
        have hfin : (1 / (δ' : ℝ≥0∞)) ≠ ∞ := by
          simpa [ENNReal.div_eq_inv_mul] using ENNReal.inv_ne_top.mpr hδ'pos_enn.ne'
        have hne : Metric.coveringNumber δ' (Set.univ : Set I) ≠ ⊤ := by
          intro htop
          have htop' : (Metric.coveringNumber δ' (Set.univ : Set I) : ℝ≥0∞) = ⊤ := by
            rw [htop]
            simp
          have hupper : (⊤ : ℝ≥0∞) ≤ 1 / (δ' : ℝ≥0∞) := by
            simpa [htop'] using hcovI
          exact hfin (le_antisymm le_top hupper)
        obtain ⟨C0, -, -, hC0_cover, hC0_card⟩ :=
          Metric.exists_set_encard_eq_coveringNumber (ε := δ') (A := Set.univ) hne
        let f : I → Point e := fun t => ⟨t⟩
        let C : Set (Point e) := f '' C0
        have hC_cover : Metric.IsCover ε (Set.univ : Set (Point e)) C := by
          intro p _
          obtain ⟨c, hc_mem, hc_dist⟩ := hC0_cover (Set.mem_univ p.time)
          refine ⟨f c, ⟨c, hc_mem, rfl⟩, ?_⟩
          have hc_real : dist p.time c ≤ δ := by
            have h' : ENNReal.ofReal (dist p.time c) ≤ (δ' : ℝ≥0∞) := by
              simpa [edist_dist] using hc_dist
            have hδ'coe : (δ' : ℝ≥0∞) = ENNReal.ofReal δ := by
              rw [← ENNReal.ofReal_coe_nnreal]
              rfl
            rw [hδ'coe] at h'
            exact (ENNReal.ofReal_le_ofReal_iff hδpos.le).mp h'
          change edist (Point.mk p.time) (Point.mk c) ≤ (ε : ℝ≥0∞)
          rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
          refine ENNReal.ofReal_le_ofReal ?_
          have hdist : dist (Point.mk p.time) (Point.mk c) = codingDist e p.time c := rfl
          rw [hdist]
          have hαpos : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα
          calc codingDist e p.time c
              ≤ 2 * (K : ℝ) * |(p.time : ℝ) - (c : ℝ)| ^ (α : ℝ) :=
                codingDist_le_two_mul hα he p.time c
            _ = K0 * |(p.time : ℝ) - (c : ℝ)| ^ (α : ℝ) := by
                rfl
            _ ≤ K0 * δ ^ (α : ℝ) := by
                have hdc : dist p.time c = |(p.time : ℝ) - (c : ℝ)| := by
                  rw [Subtype.dist_eq, Real.dist_eq]
                have habs : |(p.time : ℝ) - (c : ℝ)| ≤ δ := by
                  rw [← hdc]; exact hc_real
                have hpow : |(p.time : ℝ) - (c : ℝ)| ^ (α : ℝ) ≤ δ ^ (α : ℝ) :=
                  Real.rpow_le_rpow (abs_nonneg _) habs (by exact_mod_cast hα.le)
                exact mul_le_mul_of_nonneg_left hpow hK0pos.le
            _ = (ε : ℝ) := by
                dsimp [δ, d]
                have hmul : (1 / (α : ℝ)) * (α : ℝ) = 1 := by field_simp
                rw [← Real.rpow_mul (div_nonneg (by exact_mod_cast hεpos.le) hK0pos.le),
                  hmul, Real.rpow_one]
                field_simp
        have hcard : Metric.coveringNumber ε (Set.univ : Set (Point e)) ≤
            Metric.coveringNumber δ' (Set.univ : Set I) := by
          have h1 : Metric.coveringNumber ε (Set.univ : Set (Point e)) ≤ C.encard :=
            Metric.IsCover.coveringNumber_le_encard (Set.subset_univ C) hC_cover
          have h2 : C.encard ≤ C0.encard := Set.encard_image_le f C0
          have h3 : C0.encard = Metric.coveringNumber δ' (Set.univ : Set I) := hC0_card
          exact h1.trans (h2.trans_eq h3)
        have hcard' : (Metric.coveringNumber ε (Set.univ : Set (Point e)) : ℝ≥0∞) ≤
            (Metric.coveringNumber δ' (Set.univ : Set I) : ℝ≥0∞) := by
          exact_mod_cast hcard
        calc (Metric.coveringNumber ε (Set.univ : Set (Point e)) : ℝ≥0∞)
            ≤ (Metric.coveringNumber δ' (Set.univ : Set I) : ℝ≥0∞) := hcard'
          _ ≤ 1 / (δ' : ℝ≥0∞) := hcovI
          _ = c * (ε : ℝ≥0∞)⁻¹ ^ d := by
              show (1 : ℝ≥0∞) / (δ' : ℝ≥0∞) = c * ((ε : ℝ≥0∞))⁻¹ ^ d
              have hδ'coe : (δ' : ℝ≥0∞) = ENNReal.ofReal δ := by
                rw [← ENNReal.ofReal_coe_nnreal]
                rfl
              have hεcoe : (ε : ℝ≥0∞) = ENNReal.ofReal (ε : ℝ) := by
                rw [← ENNReal.ofReal_coe_nnreal]
              rw [hδ'coe, hεcoe]
              dsimp [c, δ]
              exact ennreal_one_div_rpow_eq hK0pos (by exact_mod_cast hεpos) hdpos

private lemma integral_eval_sub {ν : Measure C(I, ℝ)}
    (hg : IsGaussianProcess (fun (t : I) (z : C(I, ℝ)) => z t) ν)
    (hm : ∀ t, ∫ z, z t ∂ν = 0) (s t : I) :
    ∫ z, (z s - z t) ∂ν = 0 := by
  have hs : Integrable (fun z : C(I, ℝ) => z s) ν := (hg.hasGaussianLaw_eval s).integrable
  have ht : Integrable (fun z : C(I, ℝ) => z t) ν := (hg.hasGaussianLaw_eval t).integrable
  rw [integral_sub hs ht, hm s, hm t, sub_zero]

private lemma variance_eval_sub {e : C(I, ℝ)} {ν : Measure C(I, ℝ)}
    (hg : IsGaussianProcess (fun (t : I) (z : C(I, ℝ)) => z t) ν)
    (hm : ∀ t, ∫ z, z t ∂ν = 0)
    (hc : ∀ s t, ∫ z, z s * z t ∂ν = intervalMin e s t) (s t : I) :
    Var[fun z : C(I, ℝ) => z s - z t; ν] = codingDist e s t := by
  have hsub : HasGaussianLaw (fun z : C(I, ℝ) => z s - z t) ν := by
    simpa only using hg.hasGaussianLaw_fun_sub (s := s) (t := t)
  have hmean : ∫ z, (z s - z t) ∂ν = 0 := integral_eval_sub hg hm s t
  rw [variance_eq_integral hsub.aemeasurable]
  simp only [hmean, sub_zero]
  have hgs : ∀ u : I, HasGaussianLaw (fun z : C(I, ℝ) => z u) ν :=
    fun u => hg.hasGaussianLaw_eval u
  have hss : Integrable (fun z : C(I, ℝ) => z s * z s) ν :=
    (hgs s).memLp_two.integrable_mul (hgs s).memLp_two
  have hst : Integrable (fun z : C(I, ℝ) => z s * z t) ν :=
    (hgs s).memLp_two.integrable_mul (hgs t).memLp_two
  have htt : Integrable (fun z : C(I, ℝ) => z t * z t) ν :=
    (hgs t).memLp_two.integrable_mul (hgs t).memLp_two
  have hmul2 : Integrable (fun z : C(I, ℝ) => (2 : ℝ) * (z s * z t)) ν := hst.const_mul 2
  have hsubi : Integrable (fun z : C(I, ℝ) => z s * z s - 2 * (z s * z t)) ν := hss.sub hmul2
  calc ∫ z, (z s - z t) ^ 2 ∂ν
      = ∫ z, (z s * z s - 2 * (z s * z t) + z t * z t) ∂ν := by
          congr 1
          ext z
          ring
    _ = ∫ z, (z s * z s - 2 * (z s * z t)) ∂ν + ∫ z, z t * z t ∂ν := by
          rw [integral_add hsubi htt]
    _ = (∫ z, z s * z s ∂ν - ∫ z, (2 : ℝ) * (z s * z t) ∂ν) + ∫ z, z t * z t ∂ν := by
          rw [integral_sub hss hmul2]
    _ = (∫ z, z s * z s ∂ν - 2 * ∫ z, z s * z t ∂ν) + ∫ z, z t * z t ∂ν := by
          rw [integral_const_mul]
    _ = (intervalMin e s s - 2 * intervalMin e s t) + intervalMin e t t := by
          rw [hc s s, hc s t, hc t t]
    _ = codingDist e s t := by
          simp only [intervalMin_self, codingDist]
          ring

private lemma map_eval_sub_eq_gaussianReal {e : C(I, ℝ)} {ν : Measure C(I, ℝ)}
    (hg : IsGaussianProcess (fun (t : I) (z : C(I, ℝ)) => z t) ν)
    (hm : ∀ t, ∫ z, z t ∂ν = 0)
    (hc : ∀ s t, ∫ z, z s * z t ∂ν = intervalMin e s t) (s t : I) :
    ν.map (fun z : C(I, ℝ) => z s - z t) = gaussianReal 0 (codingDist e s t).toNNReal := by
  have hsub : HasGaussianLaw (fun z : C(I, ℝ) => z s - z t) ν := by
    simpa only using hg.hasGaussianLaw_fun_sub (s := s) (t := t)
  have hmean : ∫ z, (z s - z t) ∂ν = 0 := integral_eval_sub hg hm s t
  have hvar : Var[fun z : C(I, ℝ) => z s - z t; ν] = codingDist e s t :=
    variance_eval_sub hg hm hc s t
  rw [hsub.map_eq_gaussianReal]
  simp only [hmean, hvar]

private lemma integral_abs_pow_eval_sub {e : C(I, ℝ)} {ν : Measure C(I, ℝ)}
    (hg : IsGaussianProcess (fun (t : I) (z : C(I, ℝ)) => z t) ν)
    (hm : ∀ t, ∫ z, z t ∂ν = 0)
    (hc : ∀ s t, ∫ z, z s * z t ∂ν = intervalMin e s t) (s t : I) (k : ℕ) :
    ∫ z, |z s - z t| ^ (2 * k) ∂ν =
      (Nat.doubleFactorial (2 * k - 1) : ℝ) * (codingDist e s t) ^ k := by
  have hsub : HasGaussianLaw (fun z : C(I, ℝ) => z s - z t) ν := by
    simpa only using hg.hasGaussianLaw_fun_sub (s := s) (t := t)
  have hd_nonneg : 0 ≤ codingDist e s t := codingDist_nonneg e s t
  let sdev : ℝ≥0 := (Real.sqrt (codingDist e s t)).toNNReal
  have hsdev2 : sdev ^ 2 = (codingDist e s t).toNNReal := by
    apply NNReal.coe_inj.mp
    rw [NNReal.coe_pow]
    change ((Real.sqrt (codingDist e s t)).toNNReal : ℝ) ^ 2 = ((codingDist e s t).toNNReal : ℝ)
    rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
    rw [Real.sq_sqrt hd_nonneg, Real.coe_toNNReal (codingDist e s t) hd_nonneg]
  have hsdevpow : (sdev : ℝ) ^ (2 * k) = (codingDist e s t) ^ k := by
    change ((Real.sqrt (codingDist e s t)).toNNReal : ℝ) ^ (2 * k) = (codingDist e s t) ^ k
    rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
    rw [pow_mul, Real.sq_sqrt hd_nonneg]
  have hmap := map_eval_sub_eq_gaussianReal hg hm hc s t
  have habs : ∀ x : ℝ, |x| ^ (2 * k) = x ^ (2 * k) := by
    intro x
    rw [pow_mul, sq_abs, ← pow_mul]
  have hmap_int : ∫ x, |x| ^ (2 * k) ∂(ν.map (fun z : C(I, ℝ) => z s - z t)) =
      ∫ z, |z s - z t| ^ (2 * k) ∂ν := by
    simpa only using integral_map (μ := ν) (φ := fun z : C(I, ℝ) => z s - z t)
      (f := fun x : ℝ => |x| ^ (2 * k)) hsub.aemeasurable (by fun_prop)
  calc ∫ z, |z s - z t| ^ (2 * k) ∂ν
      = ∫ x, |x| ^ (2 * k) ∂(ν.map (fun z : C(I, ℝ) => z s - z t)) := hmap_int.symm
    _ = ∫ x, |x| ^ (2 * k) ∂(gaussianReal 0 (codingDist e s t).toNNReal) := by rw [hmap]
    _ = ∫ x, x ^ (2 * k) ∂(gaussianReal 0 (codingDist e s t).toNNReal) := by
          congr 1
          ext x
          exact habs x
    _ = ∫ x, x ^ (2 * k) ∂(gaussianReal 0 (sdev ^ 2)) := by rw [hsdev2]
    _ = centralMoment id (2 * k) (gaussianReal 0 (sdev ^ 2)) := by
          simp [centralMoment, integral_id_gaussianReal]
    _ = (sdev : ℝ) ^ (2 * k) * (Nat.doubleFactorial (2 * k - 1) : ℝ) :=
          centralMoment_two_mul_gaussianReal 0 sdev k
    _ = (Nat.doubleFactorial (2 * k - 1) : ℝ) * (codingDist e s t) ^ k := by
          rw [hsdevpow, mul_comm]

private lemma exists_k_of_beta_lt_half {α : ℝ≥0} (hα : 0 < α) {β : ℝ} (hβ' : β < 1 / 2) :
    ∃ k : ℕ, 0 < k ∧ 1 / (α : ℝ) < (k : ℝ) ∧
      β < ((k : ℝ) - 1 / (α : ℝ)) / (2 * (k : ℝ)) := by
  have hαpos : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα
  have h1m2β : 0 < 1 - 2 * β := by linarith
  let k0 : ℝ := max (1 / (α : ℝ)) (1 / ((α : ℝ) * (1 - 2 * β)))
  obtain ⟨k, hk⟩ := exists_nat_gt k0
  have hk_alpha : 1 / (α : ℝ) < (k : ℝ) := lt_of_le_of_lt (le_max_left _ _) hk
  have hk_beta_thresh : 1 / ((α : ℝ) * (1 - 2 * β)) < (k : ℝ) :=
    lt_of_le_of_lt (le_max_right _ _) hk
  have hkpos : 0 < k := by
    have hkposR : (0 : ℝ) < (k : ℝ) := by
      have : 0 < 1 / (α : ℝ) := by positivity
      linarith
    exact_mod_cast hkposR
  refine ⟨k, hkpos, hk_alpha, ?_⟩
  have hkposR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkpos
  have hprod : 1 < (k : ℝ) * ((α : ℝ) * (1 - 2 * β)) := by
    calc (1 : ℝ) = (1 / ((α : ℝ) * (1 - 2 * β))) * ((α : ℝ) * (1 - 2 * β)) := by
            field_simp [ne_of_gt (mul_pos hαpos h1m2β)]
      _ < (k : ℝ) * ((α : ℝ) * (1 - 2 * β)) :=
            mul_lt_mul_of_pos_right hk_beta_thresh (mul_pos hαpos h1m2β)
  field_simp [ne_of_gt hkposR, ne_of_gt hαpos]
  nlinarith [hprod]

private lemma isKolmogorovProcess_eval_point {e : C(I, ℝ)} {ν : Measure C(I, ℝ)}
    (hg : IsGaussianProcess (fun (t : I) (z : C(I, ℝ)) => z t) ν)
    (hm : ∀ t, ∫ z, z t ∂ν = 0)
    (hc : ∀ s t, ∫ z, z s * z t ∂ν = intervalMin e s t) (k : ℕ) (hk : 0 < k) :
    ProbabilityTheory.IsKolmogorovProcess
      (fun (t : Point e) (z : C(I, ℝ)) => z t.time) ν
      (2 * (k : ℝ)) (k : ℝ) (NNReal.mk (Nat.doubleFactorial (2 * k - 1)) (Nat.cast_nonneg _)) := by
  let M : ℝ≥0 := NNReal.mk (Nat.doubleFactorial (2 * k - 1)) (Nat.cast_nonneg _)
  have hp : 0 < 2 * (k : ℝ) := by positivity
  have hq : 0 < (k : ℝ) := by exact_mod_cast hk
  refine IsKolmogorovProcess.mk_of_secondCountableTopology
    (X := fun (t : Point e) (z : C(I, ℝ)) => z t.time)
    (P := ν) (p := 2 * (k : ℝ)) (q := (k : ℝ)) (M := M) ?_ ?_ hp hq
  · intro s
    exact (continuous_eval_const s.time).measurable
  · intro s t
    let d := codingDist e s.time t.time
    have hd_nonneg : 0 ≤ d := codingDist_nonneg e s.time t.time
    have hreal := integral_abs_pow_eval_sub hg hm hc s.time t.time k
    have hXgauss : HasGaussianLaw (fun z : C(I, ℝ) => z s.time - z t.time) ν := by
      simpa only using hg.hasGaussianLaw_fun_sub (s := s.time) (t := t.time)
    have hmem : MemLp (fun z : C(I, ℝ) => z s.time - z t.time) (2 * k : ℕ) ν := by
      exact hXgauss.memLp (p := (2 * k : ℕ)) (ENNReal.natCast_ne_top (2 * k))
    have hint_pow : Integrable (fun z : C(I, ℝ) => |z s.time - z t.time| ^ (2 * k)) ν := by
      have hk0 : 2 * k ≠ 0 := Nat.mul_ne_zero (by norm_num) (Nat.ne_of_gt hk)
      have h := hmem.integrable_norm_pow hk0
      simpa [Real.norm_eq_abs] using h
    have hlhs : ∫⁻ z, edist (z s.time) (z t.time) ^ (2 * (k : ℝ)) ∂ν =
        ENNReal.ofReal (∫ z, |z s.time - z t.time| ^ (2 * k) ∂ν) := by
      have hfun : (fun z : C(I, ℝ) => edist (z s.time) (z t.time) ^ (2 * (k : ℝ))) =
          fun z => ENNReal.ofReal (|z s.time - z t.time| ^ (2 * k)) := by
        ext z
        rw [edist_dist, Real.dist_eq]
        have hp_eq : (2 * (k : ℝ)) = ((2 * k : ℕ) : ℝ) := by push_cast; ring
        rw [hp_eq, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by positivity)]
        rw [Real.rpow_natCast]
      rw [hfun]
      exact (ofReal_integral_eq_lintegral_ofReal hint_pow
        (ae_of_all ν fun z => by positivity)).symm
    have hrhs : (M : ℝ≥0∞) * edist s t ^ (k : ℝ) =
        ENNReal.ofReal ((Nat.doubleFactorial (2 * k - 1) : ℝ) * d ^ k) := by
      have hed : edist s t = ENNReal.ofReal d := by
        rw [edist_dist]
        rfl
      rw [hed]
      have hM : (M : ℝ≥0∞) = ENNReal.ofReal (Nat.doubleFactorial (2 * k - 1) : ℝ) := by
        rw [← ENNReal.ofReal_coe_nnreal]
        rfl
      rw [hM]
      rw [ENNReal.ofReal_rpow_of_nonneg hd_nonneg (by exact_mod_cast hq.le)]
      rw [Real.rpow_natCast]
      rw [← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    calc ∫⁻ z, edist (z s.time) (z t.time) ^ (2 * (k : ℝ)) ∂ν
        = ENNReal.ofReal (∫ z, |z s.time - z t.time| ^ (2 * k) ∂ν) := hlhs
      _ = ENNReal.ofReal ((Nat.doubleFactorial (2 * k - 1) : ℝ) * d ^ k) := by rw [hreal]
      _ ≤ (M : ℝ≥0∞) * edist s t ^ (k : ℝ) := le_of_eq hrhs.symm

/-- **Labels are Hölder continuous for the distance of the tree.** Let `e` be Hölder continuous
and let `z` be a centred Gaussian process with continuous paths and covariance `min_{[s,t]} e`.
Almost surely, `|z s - z t|` is at most a constant times `codingDist e s t ^ β`, for all `s` and
`t`, for each `β < 1 / 2`. -/
theorem ae_exists_abs_sub_le_codingDist_rpow {e : C(I, ℝ)} {K α : ℝ≥0} (hα : 0 < α)
    (he : HolderWith K α e) {ν : Measure C(I, ℝ)}
    (hg : IsGaussianProcess (fun (t : I) (z : C(I, ℝ)) => z t) ν)
    (hm : ∀ t, ∫ z, z t ∂ν = 0)
    (hc : ∀ s t, ∫ z, z s * z t ∂ν = intervalMin e s t) {β : ℝ}
    (hβ : 0 < β) (hβ' : β < 1 / 2) :
    ∀ᵐ z ∂ν, ∃ C : ℝ, ∀ s t, |z s - z t| ≤ C * codingDist e s t ^ β := by
  obtain ⟨k, hkpos, hk_alpha, hk_beta⟩ := exists_k_of_beta_lt_half hα hβ'
  let M : ℝ≥0 := NNReal.mk (Nat.doubleFactorial (2 * k - 1)) (Nat.cast_nonneg _)
  let p : ℝ := 2 * (k : ℝ)
  let βnn : ℝ≥0 := NNReal.mk β hβ.le
  have hkol : IsKolmogorovProcess
      (fun (t : Point e) (z : C(I, ℝ)) => z t.time) ν p (k : ℝ) M := by
    simpa [p, M] using isKolmogorovProcess_eval_point hg hm hc k hkpos
  obtain ⟨c, hc_ne_top, hcover⟩ := hasCoveringExponent_point hα he
  obtain ⟨T0, hT0_countable, hT0_dense⟩ := TopologicalSpace.exists_countable_dense I
  let T' : Set (Point e) := (fun t : I => (⟨t⟩ : Point e)) '' T0
  have hT'count : T'.Countable := hT0_countable.image _
  let X : Point e → C(I, ℝ) → ℝ := fun t z => z t.time
  have hd_pos : 0 < (1 : ℝ) / (α : ℝ) := by
    have hαpos : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα
    positivity
  have hβ_nn_pos : 0 < (βnn : ℝ) := by simpa [βnn] using hβ
  have hβ_lt : (βnn : ℝ) < (((k : ℝ) - 1 / (α : ℝ)) / p) := by
    have hp_pos : 0 < p := by dsimp [p]; positivity
    dsimp [βnn, p] at *
    simpa [mul_comm] using hk_beta
  have hae_sup : ∀ᵐ z ∂ν, (⨆ (s : T') (t : T'),
      edist (X s z) (X t z) ^ p / edist s t ^ ((βnn : ℝ) * p)) < ∞ := by
    refine IsKolmogorovProcess.ae_iSup_rpow_edist_div_lt_top
      (X := X) (P := ν) (U := Set.univ) (p := p) (q := (k : ℝ)) (M := M) (β := βnn)
      (c := c) (d := 1 / (α : ℝ)) (T' := T')
      ?_ ?_ hc_ne_top hd_pos hk_alpha hβ_nn_pos ?_ hT'count (Set.subset_univ _)
    · exact hcover
    · exact hkol
    · exact hβ_lt
  filter_upwards [hae_sup] with z hB_lt_top
  let B : ℝ≥0∞ := ⨆ (s : T') (t : T'),
    edist (X s z) (X t z) ^ p / edist s t ^ ((βnn : ℝ) * p)
  have hBfin : B < ∞ := by simpa [B] using hB_lt_top
  let C : ℝ := B.toReal ^ (1 / p)
  have hp_pos : 0 < p := by dsimp [p]; positivity
  have hβp_pos : 0 < β * p := mul_pos hβ hp_pos
  have h_bound_T0 : ∀ s0 t0 : T0,
      |z s0.1 - z t0.1| ≤ C * codingDist e s0.1 t0.1 ^ β := by
    intro s0 t0
    let sP : Point e := ⟨s0.1⟩
    let tP : Point e := ⟨t0.1⟩
    have hsP : sP ∈ T' := ⟨s0.1, s0.2, rfl⟩
    have htP : tP ∈ T' := ⟨t0.1, t0.2, rfl⟩
    let s' : T' := ⟨sP, hsP⟩
    let t' : T' := ⟨tP, htP⟩
    have hB_le : edist (X s' z) (X t' z) ^ p / edist s' t' ^ ((βnn : ℝ) * p) ≤ B :=
      le_iSup₂ (f := fun (s t : T') =>
        edist (X s z) (X t z) ^ p / edist s t ^ ((βnn : ℝ) * p)) s' t'
    let d : ℝ := codingDist e s0.1 t0.1
    have hd_nonneg : 0 ≤ d := codingDist_nonneg e s0.1 t0.1
    let Xval : ℝ := |z s0.1 - z t0.1|
    have hXval_nonneg : 0 ≤ Xval := abs_nonneg _
    have hβnn_eq : (βnn : ℝ) = β := rfl
    have hnum_eq : edist (X s' z) (X t' z) ^ p = ENNReal.ofReal (Xval ^ p) := by
      have hed : edist (X s' z) (X t' z) = ENNReal.ofReal Xval := by
        change edist (z s0.1) (z t0.1) = ENNReal.ofReal Xval
        rw [edist_dist, Real.dist_eq]
      rw [hed, ENNReal.ofReal_rpow_of_nonneg hXval_nonneg hp_pos.le]
    have hden_eq : edist s' t' ^ ((βnn : ℝ) * p) = ENNReal.ofReal (d ^ (β * p)) := by
      have hed : edist s' t' = ENNReal.ofReal d := by
        rw [edist_dist]
        rfl
      rw [hed, hβnn_eq, ENNReal.ofReal_rpow_of_nonneg hd_nonneg hβp_pos.le]
    have hB_le' : ENNReal.ofReal (Xval ^ p) / ENNReal.ofReal (d ^ (β * p)) ≤ B := by
      simpa only [hnum_eq, hden_eq] using hB_le
    by_cases hd0 : d = 0
    · have hXval0 : Xval = 0 := by
        by_contra hne
        have hXpos : 0 < Xval := lt_of_le_of_ne hXval_nonneg (Ne.symm hne)
        have hpowpos : 0 < Xval ^ (2 * k) := pow_pos hXpos _
        have hp_nat : Xval ^ p = Xval ^ (2 * k) := by
          dsimp [p]
          rw [show (2 * (k : ℝ)) = ((2 * k : ℕ) : ℝ) by push_cast; ring]
          rw [Real.rpow_natCast]
        have hXne : ENNReal.ofReal (Xval ^ p) ≠ 0 := by
          rw [hp_nat]
          exact ne_of_gt (ENNReal.ofReal_pos.mpr hpowpos)
        have hden0 : ENNReal.ofReal (d ^ (β * p)) = 0 := by
          rw [hd0, Real.zero_rpow hβp_pos.ne', ENNReal.ofReal_zero]
        have htop : (⊤ : ℝ≥0∞) ≤ B := by
          calc (⊤ : ℝ≥0∞) = ENNReal.ofReal (Xval ^ p) / 0 := by
                rw [ENNReal.div_eq_inv_mul, ENNReal.inv_zero, ENNReal.top_mul hXne]
            _ = ENNReal.ofReal (Xval ^ p) / ENNReal.ofReal (d ^ (β * p)) := by rw [hden0]
            _ ≤ B := hB_le'
        exact hBfin.ne (top_le_iff.mp htop)
      have hz_eq : z s0.1 = z t0.1 :=
        sub_eq_zero.mp (abs_eq_zero.mp hXval0)
      rw [hz_eq, sub_self, abs_zero]
      have hdz : d ^ β = 0 := by rw [hd0, Real.zero_rpow hβ.ne']
      rw [hdz, mul_zero]
    · have hdpos : 0 < d := lt_of_le_of_ne hd_nonneg (Ne.symm hd0)
      have hden_ne0 : ENNReal.ofReal (d ^ (β * p)) ≠ 0 :=
        ne_of_gt (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hdpos _))
      have hden_ne_top : ENNReal.ofReal (d ^ (β * p)) ≠ ⊤ := ENNReal.ofReal_ne_top
      have ha_le : ENNReal.ofReal (Xval ^ p) ≤ B * ENNReal.ofReal (d ^ (β * p)) := by
        calc ENNReal.ofReal (Xval ^ p)
            = (ENNReal.ofReal (Xval ^ p) / ENNReal.ofReal (d ^ (β * p))) *
                ENNReal.ofReal (d ^ (β * p)) := by
                rw [ENNReal.div_mul_cancel hden_ne0 hden_ne_top]
          _ ≤ B * ENNReal.ofReal (d ^ (β * p)) := by gcongr
      have hB_eq : B = ENNReal.ofReal B.toReal := (ENNReal.ofReal_toReal hBfin.ne).symm
      have ha_real : Xval ^ p ≤ B.toReal * d ^ (β * p) := by
        have hBden : B * ENNReal.ofReal (d ^ (β * p)) =
            ENNReal.ofReal (B.toReal * d ^ (β * p)) := by
          conv_lhs => rw [hB_eq]
          rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
        have h1 : ENNReal.ofReal (Xval ^ p) ≤ ENNReal.ofReal (B.toReal * d ^ (β * p)) := by
          calc ENNReal.ofReal (Xval ^ p)
              ≤ B * ENNReal.ofReal (d ^ (β * p)) := ha_le
            _ = ENNReal.ofReal (B.toReal * d ^ (β * p)) := hBden
        exact (ENNReal.ofReal_le_ofReal_iff
          (mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg hdpos.le _))).mp h1
      have hroot : Xval ≤ (B.toReal * d ^ (β * p)) ^ (1 / p) := by
        calc Xval = (Xval ^ p) ^ (1 / p) := by
              rw [one_div]
              exact (Real.rpow_rpow_inv hXval_nonneg (ne_of_gt hp_pos)).symm
          _ ≤ (B.toReal * d ^ (β * p)) ^ (1 / p) := by
              exact Real.rpow_le_rpow (Real.rpow_nonneg hXval_nonneg p) ha_real (by positivity)
      have hCeq : (B.toReal * d ^ (β * p)) ^ (1 / p) = C * d ^ β := by
        rw [Real.mul_rpow ENNReal.toReal_nonneg (Real.rpow_nonneg hdpos.le _)]
        rw [← Real.rpow_mul hdpos.le]
        have hβp : (β * p) * (1 / p) = β := by field_simp [ne_of_gt hp_pos]
        rw [hβp]
      calc |z s0.1 - z t0.1| = Xval := rfl
        _ ≤ C * d ^ β := by rw [← hCeq]; exact hroot
  have hcontL : Continuous (fun q : I × I => |z q.1 - z q.2|) :=
    ((z.continuous.comp continuous_fst).sub (z.continuous.comp continuous_snd)).abs
  have hcontR : Continuous (fun q : I × I => C * codingDist e q.1 q.2 ^ β) :=
    continuous_const.mul ((Real.continuous_rpow_const hβ.le).comp (continuous_codingDist e))
  have hclosed : IsClosed {q : I × I | |z q.1 - z q.2| ≤ C * codingDist e q.1 q.2 ^ β} :=
    isClosed_le hcontL hcontR
  have hdense_prod : Dense ((T0 ×ˢ T0) : Set (I × I)) := hT0_dense.prod hT0_dense
  refine ⟨C, ?_⟩
  intro s t
  have hmem : (s, t) ∈ closure ((T0 ×ˢ T0) : Set (I × I)) := by
    rw [hdense_prod.closure_eq]
    exact Set.mem_univ _
  exact hclosed.closure_subset_iff.mpr (by
    intro q hq
    exact h_bound_T0 ⟨q.1, hq.1⟩ ⟨q.2, hq.2⟩) hmem

/-- Almost surely, two times that code the same point of the tree have the same label. -/
theorem ae_forall_eq_of_codingDist_eq_zero {e : C(I, ℝ)} {K α : ℝ≥0} (hα : 0 < α)
    (he : HolderWith K α e) {ν : Measure C(I, ℝ)}
    (hg : IsGaussianProcess (fun (t : I) (z : C(I, ℝ)) => z t) ν)
    (hm : ∀ t, ∫ z, z t ∂ν = 0)
    (hc : ∀ s t, ∫ z, z s * z t ∂ν = intervalMin e s t) :
    ∀ᵐ z ∂ν, ∀ s t, codingDist e s t = 0 → z s = z t := by
  have hβ : (0 : ℝ) < 1 / 4 := by norm_num
  have hβ' : (1 : ℝ) / 4 < 1 / 2 := by norm_num
  filter_upwards [ae_exists_abs_sub_le_codingDist_rpow hα he hg hm hc hβ hβ'] with z hz
  intro s t hst
  obtain ⟨C, hC⟩ := hz
  have hle := hC s t
  rw [hst, Real.zero_rpow (by norm_num : (1 : ℝ) / 4 ≠ 0), mul_zero] at hle
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hle (abs_nonneg _)))

/-- Almost surely, the labels are Hölder continuous in time, for each exponent smaller than half
of that of `e`. -/
theorem ae_exists_holderWith_of_covariance {e : C(I, ℝ)} {K α : ℝ≥0} (hα : 0 < α)
    (he : HolderWith K α e) {ν : Measure C(I, ℝ)}
    (hg : IsGaussianProcess (fun (t : I) (z : C(I, ℝ)) => z t) ν)
    (hm : ∀ t, ∫ z, z t ∂ν = 0)
    (hc : ∀ s t, ∫ z, z s * z t ∂ν = intervalMin e s t) {β : ℝ≥0} (hβ : 0 < β)
    (hβ' : β < α / 2) :
    ∀ᵐ z : C(I, ℝ) ∂ν, ∃ C : ℝ≥0, HolderWith C β z := by
  have hαpos : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα
  have hγ_pos : 0 < (β : ℝ) / (α : ℝ) := by positivity
  have hγ_lt : (β : ℝ) / (α : ℝ) < 1 / 2 := by
    rw [div_lt_iff₀ hαpos]
    have hβ'R : (β : ℝ) < (α : ℝ) / 2 := by exact_mod_cast hβ'
    linarith
  filter_upwards [ae_exists_abs_sub_le_codingDist_rpow hα he hg hm hc hγ_pos hγ_lt] with z hz
  obtain ⟨C, hC⟩ := hz
  let C0 : ℝ := max C 0
  have hC0_nonneg : 0 ≤ C0 := le_max_right _ _
  have hC0_ge : C ≤ C0 := le_max_left _ _
  let D : ℝ := C0 * (2 * (K : ℝ)) ^ ((β : ℝ) / (α : ℝ))
  have hD_nonneg : 0 ≤ D := mul_nonneg hC0_nonneg (Real.rpow_nonneg (by positivity) _)
  let Dnn : ℝ≥0 := NNReal.mk D hD_nonneg
  refine ⟨Dnn, ?_⟩
  intro s t
  have hbound : |z s - z t| ≤ D * |(s : ℝ) - (t : ℝ)| ^ (β : ℝ) := by
    have h1 := hC s t
    have hd_nonneg : 0 ≤ codingDist e s t := codingDist_nonneg e s t
    have hcd := codingDist_le_two_mul hα he s t
    have hst_pow : 0 ≤ |(s : ℝ) - (t : ℝ)| ^ (α : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
    have hpow : codingDist e s t ^ ((β : ℝ) / (α : ℝ)) ≤
        (2 * (K : ℝ) * |(s : ℝ) - (t : ℝ)| ^ (α : ℝ)) ^ ((β : ℝ) / (α : ℝ)) :=
      Real.rpow_le_rpow hd_nonneg hcd (by positivity)
    have hmulrpow : (2 * (K : ℝ) * |(s : ℝ) - (t : ℝ)| ^ (α : ℝ)) ^ ((β : ℝ) / (α : ℝ)) =
        (2 * (K : ℝ)) ^ ((β : ℝ) / (α : ℝ)) * |(s : ℝ) - (t : ℝ)| ^ (β : ℝ) := by
      rw [Real.mul_rpow (by positivity) hst_pow]
      rw [← Real.rpow_mul (abs_nonneg _)]
      congr 1
      rw [mul_div_cancel₀ _ (ne_of_gt hαpos)]
    calc |z s - z t|
        ≤ C * codingDist e s t ^ ((β : ℝ) / (α : ℝ)) := h1
      _ ≤ C0 * codingDist e s t ^ ((β : ℝ) / (α : ℝ)) :=
            mul_le_mul_of_nonneg_right hC0_ge (Real.rpow_nonneg hd_nonneg _)
      _ ≤ C0 * (2 * (K : ℝ) * |(s : ℝ) - (t : ℝ)| ^ (α : ℝ)) ^ ((β : ℝ) / (α : ℝ)) :=
            mul_le_mul_of_nonneg_left hpow hC0_nonneg
      _ = C0 * ((2 * (K : ℝ)) ^ ((β : ℝ) / (α : ℝ)) * |(s : ℝ) - (t : ℝ)| ^ (β : ℝ)) := by
            rw [hmulrpow]
      _ = D * |(s : ℝ) - (t : ℝ)| ^ (β : ℝ) := by dsimp [D]; ring
  change edist (z s) (z t) ≤ (Dnn : ℝ≥0∞) * edist s t ^ (β : ℝ)
  simp only [edist_dist]
  have hdistz : dist (z s) (z t) = |z s - z t| := Real.dist_eq _ _
  have hdistst : dist s t = |(s : ℝ) - (t : ℝ)| := by rw [Subtype.dist_eq, Real.dist_eq]
  rw [hdistz, hdistst]
  have hDnn_enn : (Dnn : ℝ≥0∞) = ENNReal.ofReal D := by
    rw [← ENNReal.ofReal_coe_nnreal]
    rfl
  rw [hDnn_enn]
  have hpow_enn : (ENNReal.ofReal |(s : ℝ) - (t : ℝ)|) ^ (β : ℝ) =
      ENNReal.ofReal (|(s : ℝ) - (t : ℝ)| ^ (β : ℝ)) :=
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (NNReal.coe_nonneg β)
  rw [hpow_enn]
  rw [← ENNReal.ofReal_mul hD_nonneg]
  exact ENNReal.ofReal_le_ofReal hbound

end BrownianMap

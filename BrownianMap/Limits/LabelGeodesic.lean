/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Geodesics.RadialUnique
public import BrownianMap.Geometry.GeodesicQuotient
public import BrownianMap.Limits.PositiveLimit
public import BrownianMap.Probability.BallVolume
public import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Points whose distance is the difference of their labels

We prove that almost surely, in a limit of the rescaled contour, labels and distances of uniform
trees, the volumes of balls satisfy a power bound for every exponent, and two points whose
distance is the difference of their labels are coded by the ends of an arc on which the labels
are at least the smaller of the two.
-/

@[expose] public section

open Filter MeasureTheory Set Topology BGW.ContinuumTrees.Coding
open scoped unitInterval ENNReal

namespace BrownianMap

private lemma measurable_lintegral_volume_ball (a : ℝ) (p : ℕ) :
    Measurable fun D : C(I × I, ℝ) =>
      ∫⁻ s : I, volume {t : I | D (s, t) ≤ a} ^ p ∂volume := by
  have hc : Continuous fun x : (C(I × I, ℝ) × I) × I => x.1.1 (x.1.2, x.2) := by
    fun_prop
  have hS : MeasurableSet {x : (C(I × I, ℝ) × I) × I | x.1.1 (x.1.2, x.2) ≤ a} :=
    (isClosed_Iic.preimage hc).measurableSet
  have hm : Measurable fun x : C(I × I, ℝ) × I => volume {t : I | x.1 (x.2, t) ≤ a} :=
    measurable_measure_prodMk_left hS
  have hm2 : Measurable fun x : C(I × I, ℝ) × I =>
      volume {t : I | x.1 (x.2, t) ≤ a} ^ p :=
    hm.pow_const p
  exact hm2.lintegral_prod_right

private lemma isClosed_isPseudoDist :
    IsClosed {D : C(I × I, ℝ) | IsPseudoDist fun s t => D (s, t)} := by
  have hev : ∀ p : I × I, Continuous fun D : C(I × I, ℝ) => D p := fun p =>
    continuous_eval.comp (continuous_id.prodMk continuous_const)
  have h1 : IsClosed {D : C(I × I, ℝ) | ∀ x : I, D (x, x) = 0} := by
    have hset : {D : C(I × I, ℝ) | ∀ x : I, D (x, x) = 0} =
        ⋂ x : I, {D : C(I × I, ℝ) | D (x, x) = 0} := by
      ext D
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    rw [hset]
    exact isClosed_iInter fun x => isClosed_eq (hev (x, x)) continuous_const
  have h2 : IsClosed {D : C(I × I, ℝ) | ∀ x y : I, D (x, y) = D (y, x)} := by
    have hset : {D : C(I × I, ℝ) | ∀ x y : I, D (x, y) = D (y, x)} =
        ⋂ x : I, ⋂ y : I, {D : C(I × I, ℝ) | D (x, y) = D (y, x)} := by
      ext D
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    rw [hset]
    exact isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_eq (hev (x, y)) (hev (y, x))
  have h3 : IsClosed {D : C(I × I, ℝ) |
      ∀ x y z : I, D (x, z) ≤ D (x, y) + D (y, z)} := by
    have hset : {D : C(I × I, ℝ) | ∀ x y z : I, D (x, z) ≤ D (x, y) + D (y, z)} =
        ⋂ x : I, ⋂ y : I, ⋂ z : I,
          {D : C(I × I, ℝ) | D (x, z) ≤ D (x, y) + D (y, z)} := by
      ext D
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    rw [hset]
    exact isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun z =>
      isClosed_le (hev (x, z)) ((hev (x, y)).add (hev (y, z)))
  have hset : {D : C(I × I, ℝ) | IsPseudoDist fun s t => D (s, t)} =
      {D : C(I × I, ℝ) | ∀ x : I, D (x, x) = 0} ∩
        {D : C(I × I, ℝ) | ∀ x y : I, D (x, y) = D (y, x)} ∩
        {D : C(I × I, ℝ) | ∀ x y z : I, D (x, z) ≤ D (x, y) + D (y, z)} := by
    ext D
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    constructor
    · intro h
      exact ⟨⟨h.self, h.symm⟩, h.triangle⟩
    · rintro ⟨⟨hs, hsym⟩, htri⟩
      exact ⟨hs, hsym, htri⟩
  rw [hset]
  exact (h1.inter h2).inter h3

private lemma ae_exists_forall_volume_le_of_delta
    {π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))}
    (h : IsScaledTripleLimit π) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    ∀ᵐ x ∂(π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))),
      ∃ C : ℝ, ∀ s : I, ∀ r : ℝ, 0 < r →
        volume.real {t : I | x.2.2 (s, t) ≤ r} ≤ C * r ^ (4 - δ) := by
  let projD : C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ) → C(I × I, ℝ) := fun x => x.2.2
  let ν : ProbabilityMeasure (C(I × I, ℝ)) := π.map projD
  have hproj : Measurable projD :=
    (continuous_snd.comp continuous_snd).measurable
  have hν : (ν : Measure (C(I × I, ℝ))) =
      Measure.map projD (π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))) :=
    ProbabilityMeasure.toMeasure_map _
  have hDπ : ∀ᵐ x ∂(π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))),
      IsPseudoDist fun s t => x.2.2 (s, t) := by
    filter_upwards [h.ae_isLimitCode] with x hx
    exact hx.isPseudoDist
  have hD : ∀ᵐ D ∂(ν : Measure (C(I × I, ℝ))),
      IsPseudoDist fun s t => D (s, t) := by
    rw [hν, ae_map_iff hproj.aemeasurable isClosed_isPseudoDist.measurableSet]
    exact hDπ
  have hvol : ∀ p : ℕ, 1 ≤ p → ∃ C : ℝ, ∀ a : ℝ, 0 < a →
      ∫⁻ D, ∫⁻ s, volume {t : I | D (s, t) ≤ a} ^ p ∂volume
          ∂(ν : Measure (C(I × I, ℝ))) ≤
        ENNReal.ofReal (C * a ^ (4 * p - 2)) := by
    intro p hp
    obtain ⟨C, -, hC⟩ := exists_lintegral_volume_ball_le p hp
    refine ⟨C, fun a ha => ?_⟩
    rw [hν, lintegral_map (measurable_lintegral_volume_ball a p) hproj]
    simpa [projD] using hC π h a ha
  have hνae := ae_exists_forall_volume_ball_le (π := (ν : Measure (C(I × I, ℝ))))
    hD hvol hδ hδ'
  rw [hν] at hνae
  filter_upwards [ae_of_ae_map hproj.aemeasurable hνae] with x hx
  obtain ⟨C, hC⟩ := hx
  exact ⟨C, fun s r hr => hC s r hr⟩

/-- **Volumes of the balls, all exponents.** Almost surely, in a limit of the rescaled contour,
labels and distances of uniform trees, for each `δ ∈ (0, 1)`, the volume of all balls of radius `r`
is at most a constant times `r ^ (4 - δ)`. -/
theorem IsScaledTripleLimit.ae_forall_exists_volume_le
    {π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))}
    (h : IsScaledTripleLimit π) :
    ∀ᵐ x ∂(π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))),
      ∀ δ ∈ Ioo (0 : ℝ) 1, ∃ C : ℝ, ∀ s : I, ∀ r : ℝ, 0 < r →
        volume.real {t : I | x.2.2 (s, t) ≤ r} ≤ C * r ^ (4 - δ) := by
  have hseq : ∀ j : ℕ, ∀ᵐ x ∂(π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))),
      ∃ C : ℝ, ∀ s : I, ∀ r : ℝ, 0 < r →
        volume.real {t : I | x.2.2 (s, t) ≤ r} ≤
          C * r ^ (4 - (1 / ((j + 2 : ℕ) : ℝ))) := by
    intro j
    apply ae_exists_forall_volume_le_of_delta h
    · positivity
    · rw [div_lt_one (by positivity)]
      exact_mod_cast (show 1 < j + 2 by omega)
  filter_upwards [ae_all_iff.2 hseq] with x hx
  intro δ hδ
  obtain ⟨hδ0, hδ1⟩ := hδ
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (K := ℝ) hδ0
  let j : ℕ := n + 1
  let δ' : ℝ := 1 / ((j + 2 : ℕ) : ℝ)
  have hδ'le : δ' ≤ δ := by
    have hn' : 1 / ((n + 1 : ℕ) : ℝ) < δ := by
      simpa [Nat.cast_add, Nat.cast_one] using hn
    have hle : δ' ≤ 1 / ((n + 1 : ℕ) : ℝ) := by
      dsimp [δ', j]
      have h1 : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 + 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : n + 1 ≤ n + 1 + 2)
      exact one_div_le_one_div_of_le (by positivity) h1
    exact le_of_lt (lt_of_le_of_lt hle hn')
  have hδ'0 : 0 < δ' := by positivity
  have hδ'1 : δ' < 1 := by
    rw [div_lt_one (by positivity)]
    exact_mod_cast (show 1 < j + 2 by omega)
  obtain ⟨C, hC⟩ := hx j
  refine ⟨max C 1, fun s r hr => ?_⟩
  by_cases hr1 : r ≤ 1
  · have hpow : r ^ (4 - δ') ≤ r ^ (4 - δ) :=
      Real.rpow_le_rpow_of_exponent_ge hr (hr1) (by linarith)
    calc volume.real {t : I | x.2.2 (s, t) ≤ r}
        ≤ C * r ^ (4 - δ') := hC s r hr
      _ ≤ max C 1 * r ^ (4 - δ') :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hr.le _)
      _ ≤ max C 1 * r ^ (4 - δ) :=
          mul_le_mul_of_nonneg_left hpow (le_trans zero_le_one (le_max_right _ _))
  · have hr1' : 1 < r := lt_of_not_ge hr1
    have hvol_le : volume.real {t : I | x.2.2 (s, t) ≤ r} ≤ 1 := by
      calc volume.real {t : I | x.2.2 (s, t) ≤ r}
          ≤ volume.real (Set.univ : Set I) := measureReal_mono (subset_univ _)
        _ = 1 := by simp [Measure.real]
    have hrpow : 1 ≤ r ^ (4 - δ) := by
      have hpos : 0 ≤ 4 - δ := by linarith
      calc (1 : ℝ) = (1 : ℝ) ^ (4 - δ) := (Real.one_rpow _).symm
        _ ≤ r ^ (4 - δ) := Real.rpow_le_rpow (by norm_num) hr1'.le hpos
    have hmax1 : 1 ≤ max C 1 := le_max_right _ _
    calc volume.real {t : I | x.2.2 (s, t) ≤ r} ≤ 1 := hvol_le
      _ = 1 * 1 := (mul_one 1).symm
      _ ≤ max C 1 * r ^ (4 - δ) := mul_le_mul hmax1 hrpow zero_le_one (by linarith)

private lemma limitCode_e_nonneg {e z : C(I, ℝ)} {D : C(I × I, ℝ)}
    (h : IsLimitCode e z D) (u : I) : 0 ≤ e u := by
  by_cases h0 : u = 0
  · rw [h0, h.contour_zero]
  · by_cases h1 : u = 1
    · rw [h1, h.contour_one]
    · have hu0 : (0 : I) < u := lt_of_le_of_ne u.property.1 (Ne.symm h0)
      have hu1 : u < (1 : I) := lt_of_le_of_ne u.property.2 h1
      exact le_of_lt (h.contour_pos u ⟨hu0, hu1⟩)

private lemma limitCode_codingDist_zero_one {e z : C(I, ℝ)} {D : C(I × I, ℝ)}
    (h : IsLimitCode e z D) : codingDist e 0 1 = 0 := by
  have h0 : e 0 = 0 := h.contour_zero
  have h1 : e 1 = 0 := h.contour_one
  have hmin : intervalMin e 0 1 = 0 := by
    apply le_antisymm
    · rw [← h0]
      exact intervalMin_le_left e 0 1
    · exact le_intervalMin e 0 1 (fun u _ => limitCode_e_nonneg h u)
  dsimp [codingDist]
  rw [h0, h1, hmin]
  ring

private lemma limitCode_D_zero_one {e z : C(I, ℝ)} {D : C(I × I, ℝ)}
    (h : IsLimitCode e z D) : D (0, 1) = 0 :=
  h.eq_zero_of_codingDist 0 1 (limitCode_codingDist_zero_one h)

private lemma limitCode_z_one {e z : C(I, ℝ)} {D : C(I × I, ℝ)}
    (h : IsLimitCode e z D) : z 1 = 0 := by
  have hD : D (0, 1) = 0 := limitCode_D_zero_one h
  have habs := h.abs_sub_le 0 1
  rw [hD] at habs
  have hz0 : z 0 = 0 := h.label_zero
  have hzero : |z 0 - z 1| = 0 := le_antisymm habs (abs_nonneg _)
  have hz : z 0 = z 1 := by linarith [abs_eq_zero.mp hzero]
  rw [← hz, hz0]

private lemma limitCode_D_one_eq_zero {e z : C(I, ℝ)} {D : C(I × I, ℝ)}
    (h : IsLimitCode e z D) (t : I) : D (1, t) = D (0, t) := by
  have h01 : D (0, 1) = 0 := limitCode_D_zero_one h
  apply le_antisymm
  · have hh := h.isPseudoDist.triangle 1 0 t
    rw [h.isPseudoDist.symm 1 0, h01, zero_add] at hh
    exact hh
  · have hh := h.isPseudoDist.triangle 0 1 t
    rw [h01, zero_add] at hh
    exact hh

private lemma limitCode_D_eq_one {e z : C(I, ℝ)} {D : C(I × I, ℝ)}
    (h : IsLimitCode e z D) (t : I) : D (t, 1) = D (t, 0) := by
  rw [h.isPseudoDist.symm t 1, h.isPseudoDist.symm t 0]
  exact limitCode_D_one_eq_zero h t

private lemma circularShift_coe_eq_self {m u : I} (h : (m : ℝ) + (u : ℝ) < 1) :
    (circularShift m u : ℝ) = (m : ℝ) + (u : ℝ) := by
  change Int.fract ((m : ℝ) + (u : ℝ)) = (m : ℝ) + (u : ℝ)
  apply Int.fract_eq_self.mpr
  exact ⟨add_nonneg m.property.1 u.property.1, h⟩

private lemma circularShift_coe_eq_sub_one {m u : I} (hm1 : (m : ℝ) < 1)
    (h : 1 ≤ (m : ℝ) + (u : ℝ)) :
    (circularShift m u : ℝ) = (m : ℝ) + (u : ℝ) - 1 := by
  change Int.fract ((m : ℝ) + (u : ℝ)) = (m : ℝ) + (u : ℝ) - 1
  have hlt : (m : ℝ) + (u : ℝ) < 2 := by
    linarith [hm1, u.property.2]
  have hsub1 : Int.fract ((m : ℝ) + (u : ℝ)) =
      Int.fract ((m : ℝ) + (u : ℝ) - 1 + 1) := by
    congr 1
    ring
  rw [hsub1, Int.fract_add_one, Int.fract_eq_self.mpr]
  constructor <;> linarith

private lemma circularShift_eq_of_coe_eq_add {m u r : I}
    (h : (r : ℝ) = (m : ℝ) + (u : ℝ)) (hr : (r : ℝ) < 1) :
    circularShift m u = r := by
  apply Subtype.ext
  change Int.fract ((m : ℝ) + (u : ℝ)) = (r : ℝ)
  rw [← h]
  exact Int.fract_eq_self.mpr ⟨r.property.1, hr⟩

private lemma circularShift_eq_of_coe_eq_add_sub_one {m u r : I}
    (h : (r : ℝ) = (m : ℝ) + (u : ℝ) - 1) (hr : (r : ℝ) < 1) :
    circularShift m u = r := by
  apply Subtype.ext
  change Int.fract ((m : ℝ) + (u : ℝ)) = (r : ℝ)
  have h' : (m : ℝ) + (u : ℝ) = (r : ℝ) + 1 := by linarith
  rw [h', Int.fract_add_one, Int.fract_eq_self.mpr ⟨r.property.1, hr⟩]

private lemma circularShift_symm_eq_zero {m : I} :
    circularShift m (unitInterval.symm m) = 0 := by
  apply Subtype.ext
  change Int.fract ((m : ℝ) + (unitInterval.symm m : ℝ)) = (0 : ℝ)
  rw [unitInterval.coe_symm_eq]
  have h : (m : ℝ) + (1 - (m : ℝ)) = 1 := by ring
  rw [h, Int.fract_one]

private lemma exists_circularShift_eq_of_ne_one {m u : I} (hm : m ∈ Ioo (0 : I) 1)
    (hu : u ≠ 1) : ∃ s : I, circularShift m s = u := by
  have hu0 : (0 : ℝ) ≤ (u : ℝ) := u.property.1
  have hu1 : (u : ℝ) < 1 :=
    lt_of_le_of_ne u.property.2 (by intro h; exact hu (Subtype.ext h))
  have hm0 : (0 : ℝ) < (m : ℝ) := hm.1
  have hm1 : (m : ℝ) < 1 := hm.2
  by_cases h : (m : ℝ) ≤ (u : ℝ)
  · let s : I := ⟨(u : ℝ) - (m : ℝ), by constructor <;> linarith⟩
    refine ⟨s, ?_⟩
    apply circularShift_eq_of_coe_eq_add
    · change (u : ℝ) = (m : ℝ) + ((u : ℝ) - (m : ℝ))
      ring
    · exact hu1
  · have hlt : (u : ℝ) < (m : ℝ) := lt_of_not_ge h
    let s : I := ⟨(u : ℝ) - (m : ℝ) + 1, by constructor <;> linarith⟩
    refine ⟨s, ?_⟩
    apply circularShift_eq_of_coe_eq_add_sub_one
    · change (u : ℝ) = (m : ℝ) + ((u : ℝ) - (m : ℝ) + 1) - 1
      ring
    · exact hu1

private lemma label_arc_circularShift {e z : C(I, ℝ)} {D : C(I × I, ℝ)}
    (hL : IsLimitCode e z D) {m : I} (hm : m ∈ Ioo (0 : I) 1)
    {z' : C(I, ℝ)} (hz' : ∀ s, z' s = z (circularShift m s) - z m)
    {t' s' : I} (hts : t' ≤ s')
    (hlabel : ∀ r ∈ Icc t' s', z' t' ≤ z' r) :
    (∀ r ∈ uIcc (circularShift m s') (circularShift m t'),
        z (circularShift m t') ≤ z r) ∨
      ∀ r ∉ Ioo (min (circularShift m s') (circularShift m t'))
          (max (circularShift m s') (circularShift m t')),
        z (circularShift m t') ≤ z r := by
  have hm0 : 0 < (m : ℝ) := hm.1
  have hm1 : (m : ℝ) < 1 := hm.2
  have htsR : (t' : ℝ) ≤ (s' : ℝ) := hts
  have hlabel' : ∀ r ∈ Icc t' s',
      z (circularShift m t') ≤ z (circularShift m r) := by
    intro r hr
    have h := hlabel r hr
    rw [hz' t', hz' r] at h
    linarith
  by_cases hs : (s' : ℝ) < 1 - (m : ℝ)
  · left
    have hσs : ((circularShift m s' : I) : ℝ) = (m : ℝ) + (s' : ℝ) :=
      circularShift_coe_eq_self (by linarith)
    have hσt : ((circularShift m t' : I) : ℝ) = (m : ℝ) + (t' : ℝ) :=
      circularShift_coe_eq_self (by linarith [hts, hs])
    have hts' : circularShift m t' ≤ circularShift m s' := by
      change ((circularShift m t' : I) : ℝ) ≤ ((circularShift m s' : I) : ℝ)
      rw [hσs, hσt]
      linarith
    intro r hr
    rw [Set.uIcc_comm, Set.uIcc_of_le hts'] at hr
    obtain ⟨hr1, hr2⟩ := hr
    have hr_lt1 : (r : ℝ) < 1 := by
      have := show (r : ℝ) ≤ ((circularShift m s' : I) : ℝ) from hr2
      rw [hσs] at this
      linarith
    let u : I := ⟨(r : ℝ) - (m : ℝ), by
      constructor
      · have := show ((circularShift m t' : I) : ℝ) ≤ (r : ℝ) from hr1
        rw [hσt] at this
        linarith [t'.property.1]
      · linarith⟩
    have hu_mem : u ∈ Icc t' s' := by
      constructor
      · change (t' : ℝ) ≤ (r : ℝ) - (m : ℝ)
        have := show ((circularShift m t' : I) : ℝ) ≤ (r : ℝ) from hr1
        rw [hσt] at this
        linarith
      · change (r : ℝ) - (m : ℝ) ≤ (s' : ℝ)
        have := show (r : ℝ) ≤ ((circularShift m s' : I) : ℝ) from hr2
        rw [hσs] at this
        linarith
    have hσu : circularShift m u = r := by
      apply circularShift_eq_of_coe_eq_add
      · change (r : ℝ) = (m : ℝ) + ((r : ℝ) - (m : ℝ))
        ring
      · exact hr_lt1
    have := hlabel' u hu_mem
    rw [hσu] at this
    exact this
  · have hs' : 1 - (m : ℝ) ≤ (s' : ℝ) := le_of_not_gt hs
    by_cases ht : 1 ≤ (m : ℝ) + (t' : ℝ)
    · left
      have hσs : ((circularShift m s' : I) : ℝ) = (m : ℝ) + (s' : ℝ) - 1 :=
        circularShift_coe_eq_sub_one hm1 (by linarith)
      have hσt : ((circularShift m t' : I) : ℝ) = (m : ℝ) + (t' : ℝ) - 1 :=
        circularShift_coe_eq_sub_one hm1 ht
      have hts' : circularShift m t' ≤ circularShift m s' := by
        change ((circularShift m t' : I) : ℝ) ≤ ((circularShift m s' : I) : ℝ)
        rw [hσs, hσt]
        linarith
      intro r hr
      rw [Set.uIcc_comm, Set.uIcc_of_le hts'] at hr
      obtain ⟨hr1, hr2⟩ := hr
      have hr_lt1 : (r : ℝ) < 1 := by
        have hle := show (r : ℝ) ≤ ((circularShift m s' : I) : ℝ) from hr2
        rw [hσs] at hle
        have := s'.property.2
        linarith
      let u : I := ⟨(r : ℝ) - (m : ℝ) + 1, by
        constructor
        · have := show ((circularShift m t' : I) : ℝ) ≤ (r : ℝ) from hr1
          rw [hσt] at this
          linarith [t'.property.1]
        · have := show (r : ℝ) ≤ ((circularShift m s' : I) : ℝ) from hr2
          rw [hσs] at this
          linarith [s'.property.2]⟩
      have hu_mem : u ∈ Icc t' s' := by
        constructor
        · change (t' : ℝ) ≤ (r : ℝ) - (m : ℝ) + 1
          have := show ((circularShift m t' : I) : ℝ) ≤ (r : ℝ) from hr1
          rw [hσt] at this
          linarith
        · change (r : ℝ) - (m : ℝ) + 1 ≤ (s' : ℝ)
          have := show (r : ℝ) ≤ ((circularShift m s' : I) : ℝ) from hr2
          rw [hσs] at this
          linarith
      have hσu : circularShift m u = r := by
        apply circularShift_eq_of_coe_eq_add_sub_one
        · change (r : ℝ) = (m : ℝ) + ((r : ℝ) - (m : ℝ) + 1) - 1
          ring
        · exact hr_lt1
      have := hlabel' u hu_mem
      rw [hσu] at this
      exact this
    · have ht' : (m : ℝ) + (t' : ℝ) < 1 := lt_of_not_ge ht
      right
      have hσs : ((circularShift m s' : I) : ℝ) = (m : ℝ) + (s' : ℝ) - 1 :=
        circularShift_coe_eq_sub_one hm1 (by linarith)
      have hσt : ((circularShift m t' : I) : ℝ) = (m : ℝ) + (t' : ℝ) :=
        circularShift_coe_eq_self ht'
      have hst : circularShift m s' ≤ circularShift m t' := by
        change ((circularShift m s' : I) : ℝ) ≤ ((circularShift m t' : I) : ℝ)
        rw [hσs, hσt]
        have := s'.property.2
        linarith [t'.property.1]
      intro r hr
      rw [min_eq_left hst, max_eq_right hst] at hr
      have hout : r ≤ circularShift m s' ∨ circularShift m t' ≤ r := by
        by_contra hcon
        rw [not_or] at hcon
        exact hr ⟨lt_of_not_ge hcon.1, lt_of_not_ge hcon.2⟩
      rcases hout with hr_le | ht_le
      · have hr_lt1 : (r : ℝ) < 1 := by
          have := show (r : ℝ) ≤ ((circularShift m s' : I) : ℝ) from hr_le
          rw [hσs] at this
          have := s'.property.2
          linarith
        let u : I := ⟨(r : ℝ) - (m : ℝ) + 1, by
          constructor
          · linarith [r.property.1]
          · have := show (r : ℝ) ≤ ((circularShift m s' : I) : ℝ) from hr_le
            rw [hσs] at this
            linarith [s'.property.2]⟩
        have hu_mem : u ∈ Icc t' s' := by
          constructor
          · change (t' : ℝ) ≤ (r : ℝ) - (m : ℝ) + 1
            linarith [ht', r.property.1]
          · change (r : ℝ) - (m : ℝ) + 1 ≤ (s' : ℝ)
            have := show (r : ℝ) ≤ ((circularShift m s' : I) : ℝ) from hr_le
            rw [hσs] at this
            linarith
        have hσu : circularShift m u = r := by
          apply circularShift_eq_of_coe_eq_add_sub_one
          · change (r : ℝ) = (m : ℝ) + ((r : ℝ) - (m : ℝ) + 1) - 1
            ring
          · exact hr_lt1
        have := hlabel' u hu_mem
        rw [hσu] at this
        exact this
      · by_cases hr_lt1 : (r : ℝ) < 1
        · let u : I := ⟨(r : ℝ) - (m : ℝ), by
            constructor
            · have := show ((circularShift m t' : I) : ℝ) ≤ (r : ℝ) from ht_le
              rw [hσt] at this
              linarith [t'.property.1]
            · linarith⟩
          have hu_mem : u ∈ Icc t' s' := by
            constructor
            · change (t' : ℝ) ≤ (r : ℝ) - (m : ℝ)
              have := show ((circularShift m t' : I) : ℝ) ≤ (r : ℝ) from ht_le
              rw [hσt] at this
              linarith
            · change (r : ℝ) - (m : ℝ) ≤ (s' : ℝ)
              have : (r : ℝ) ≤ 1 := r.property.2
              linarith [hs']
          have hσu : circularShift m u = r := by
            apply circularShift_eq_of_coe_eq_add
            · change (r : ℝ) = (m : ℝ) + ((r : ℝ) - (m : ℝ))
              ring
            · exact hr_lt1
          have := hlabel' u hu_mem
          rw [hσu] at this
          exact this
        · have hr_eq_one : r = 1 := by
            apply Subtype.ext
            change (r : ℝ) = 1
            exact le_antisymm r.property.2 (le_of_not_gt hr_lt1)
          let u0 : I := unitInterval.symm m
          have hu0_mem : u0 ∈ Icc t' s' := by
            constructor
            · change (t' : ℝ) ≤ (u0 : ℝ)
              rw [show (u0 : ℝ) = 1 - (m : ℝ) from unitInterval.coe_symm_eq m]
              linarith
            · change (u0 : ℝ) ≤ (s' : ℝ)
              rw [show (u0 : ℝ) = 1 - (m : ℝ) from unitInterval.coe_symm_eq m]
              exact hs'
          have hσu0 : circularShift m u0 = 0 := circularShift_symm_eq_zero
          have hh := hlabel' u0 hu0_mem
          rw [hσu0, hL.label_zero] at hh
          rw [hr_eq_one, limitCode_z_one hL]
          exact hh

private lemma positiveCode_D_nonneg {e z : C(I, ℝ)} {D : I → I → ℝ}
    (h : IsPositiveCode e z D) (s t : I) : 0 ≤ D s t := by
  have h1 := h.triangle s t s
  rw [h.self s, h.symm t s] at h1
  linarith

private lemma exists_arc_main {x : C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)} {m : I}
    (hL : IsLimitCode x.1 x.2.1 x.2.2)
    (hformula : ∀ u s t : I,
      (rerootTriple u x).1 s = codingDist x.1 u (circularShift u s) ∧
      (rerootTriple u x).2.1 s = x.2.1 (circularShift u s) - x.2.1 u ∧
      (rerootTriple u x).2.2 (s, t) = x.2.2 (circularShift u s, circularShift u t))
    (hm : m ∈ Ioo (0 : I) 1)
    (hpos : IsPositiveCode (rerootTriple m x).1 (rerootTriple m x).2.1
      (fun s t => (rerootTriple m x).2.2 (s, t)))
    (hrad : ∀ (s : I) (ω : ℝ → I),
      IsRadialGeodesic (rerootTriple m x).2.1
        (fun s t => (rerootTriple m x).2.2 (s, t)) s ω →
        ∃ s', (rerootTriple m x).2.2 (s, s') = 0 ∧
          ∀ t ∈ Icc 0 ((rerootTriple m x).2.1 s),
            (rerootTriple m x).2.2 (ω t, ancestorTime (rerootTriple m x).2.1 s' t) = 0)
    {a b : I} (ha1 : a ≠ 1) (hb1 : b ≠ 1)
    (hab : x.2.2 (a, b) = x.2.1 a - x.2.1 b) :
    ∃ s t : I, x.2.2 (a, s) = 0 ∧ x.2.2 (b, t) = 0 ∧
      ((∀ r ∈ uIcc s t, x.2.1 t ≤ x.2.1 r) ∨
        ∀ r ∉ Ioo (min s t) (max s t), x.2.1 t ≤ x.2.1 r) := by
  let e := x.1
  let z := x.2.1
  let D := x.2.2
  let e' := (rerootTriple m x).1
  let z' := (rerootTriple m x).2.1
  let D' := (rerootTriple m x).2.2
  have hz' : ∀ s, z' s = z (circularShift m s) - z m := fun s => (hformula m s 0).2.1
  have hD' : ∀ s t, D' (s, t) = D (circularShift m s, circularShift m t) :=
    fun s t => (hformula m s t).2.2
  have hz0 : z 0 = 0 := hL.label_zero
  have hD01 : D (0, 1) = 0 := limitCode_D_zero_one hL
  obtain ⟨a', ha'⟩ := exists_circularShift_eq_of_ne_one hm ha1
  obtain ⟨b', hb'⟩ := exists_circularShift_eq_of_ne_one hm hb1
  have hD'ab : D' (a', b') = D (a, b) := by
    rw [hD' a' b', ha', hb']
  have hz'ab : z' a' - z' b' = z a - z b := by
    rw [hz' a', hz' b', ha', hb']
    ring
  have hD'eq : D' (a', b') = z' a' - z' b' := by
    rw [hD'ab, hz'ab]
    exact hab
  have habs' := hpos.abs_sub_le a' b'
  rw [hD'eq] at habs'
  have hdiff_nonneg : 0 ≤ z' a' - z' b' := le_trans (abs_nonneg _) habs'
  have hba_le : z' b' ≤ z' a' := by linarith
  have hpos_zero : z' 0 = 0 := by
    rw [← hpos.zero_left 0]
    exact hpos.self 0
  have hb'_nonneg : 0 ≤ z' b' := by
    have habs := hpos.abs_sub_le b' 0
    rw [hpos_zero, sub_zero, hpos.symm b' 0, hpos.zero_left b'] at habs
    exact le_trans (abs_nonneg _) habs
  set b0 : ℝ := z' b' with hb0_def
  set L : ℝ := z' a' - z' b' with hLdef
  have hza : z' a' = b0 + L := by
    dsimp [b0, L]
    ring
  have hL_nonneg : 0 ≤ L := hdiff_nonneg
  have hL_D : L = D (a, b) := by
    rw [← hD'eq, hD'ab]
  have hD'ba : D' (b', a') = L := by
    rw [hpos.symm, hD'eq]
  -- A geodesic from b' to a' lifted along the circular shift.
  let c : PseudometricCode := ⟨D, hL.isPseudometricCode⟩
  have hM : HasGeodesics c.Quotient := hL.hasGeodesics
  obtain ⟨γ, hγpath, hγ0, hγL⟩ := hM (c.proj b) (c.proj a)
  have hdist_ba : dist (c.proj b) (c.proj a) = L := by
    change D (b, a) = L
    rw [hL.isPseudoDist.symm b a, ← hL_D]
  rw [hdist_ba] at hγpath hγL
  let t0 : ℝ → I := fun r => Classical.choose (c.proj_surjective (γ r))
  have ht0 : ∀ r, c.proj (t0 r) = γ r :=
    fun r => Classical.choose_spec (c.proj_surjective (γ r))
  let τ : ℝ → I := fun r => if t0 r = 1 then 0 else t0 r
  have hτ_ne_one : ∀ r, τ r ≠ 1 := by
    intro r
    dsimp [τ]
    split_ifs with h
    · exact zero_ne_one
    · exact h
  have hprojτ : ∀ r, c.proj (τ r) = γ r := by
    intro r
    dsimp [τ]
    split_ifs with h
    · have hdc : c.proj 0 = c.proj (t0 r) := by
        rw [h]
        exact (PseudometricCode.proj_eq_proj_iff c).2 hD01
      rw [ht0 r] at hdc
      exact hdc
    · exact ht0 r
  let η : ℝ → I := fun r =>
    Classical.choose (exists_circularShift_eq_of_ne_one hm (hτ_ne_one r))
  have hησ : ∀ r, circularShift m (η r) = τ r := fun r =>
    Classical.choose_spec (exists_circularShift_eq_of_ne_one hm (hτ_ne_one r))
  have hηdist : ∀ r ∈ Icc 0 L, ∀ r' ∈ Icc 0 L, D' (η r, η r') = |r' - r| := by
    intro r hr r' hr'
    rw [hD' (η r) (η r'), hησ r, hησ r']
    have h1 : D (τ r, τ r') = dist (γ r) (γ r') := by
      rw [← PseudometricCode.dist_proj c (τ r) (τ r'), hprojτ r, hprojτ r']
    rw [h1, hγpath r hr r' hr', abs_sub_comm]
  have hη0 : D' (b', η 0) = 0 := by
    rw [hD' b' (η 0), hb', hησ 0]
    have hproj0 : c.proj (τ 0) = c.proj b := by rw [hprojτ 0, hγ0]
    have h0 : D (b, τ 0) = 0 := by
      rw [← PseudometricCode.dist_proj c b (τ 0), hproj0, dist_self]
    exact h0
  have hηL : D' (η L, a') = 0 := by
    rw [hD' (η L) a', hησ L, ha']
    have hprojL : c.proj (τ L) = c.proj a := by rw [hprojτ L, hγL]
    have h0 : D (τ L, a) = 0 := by
      rw [← PseudometricCode.dist_proj c (τ L) a, hprojL, dist_self]
    exact h0
  have hanc : IsRadialGeodesic z' (fun s t => D' (s, t)) b'
      (ancestorTime z' b') := hpos.isRadialGeodesic_ancestorTime b'
  let ω : ℝ → I := fun r => if r < b0 then ancestorTime z' b' r else η (r - b0)
  have hanc_b0 : ancestorTime z' b' b0 = b' := by
    rw [show b0 = z' b' from rfl]
    exact ancestorTime_eq_self le_rfl
  have hω_lt : ∀ r ∈ Icc 0 b0, r < b0 →
      ω r = ancestorTime z' b' r ∧ z' (ω r) = r ∧ D' (0, ω r) = r ∧
        D' (ω r, b') = b0 - r := by
    intro r hr hrb
    have hωr : ω r = ancestorTime z' b' r := by simp [ω, hrb]
    have hr_mem : r ∈ Icc 0 (z' b') := by
      rw [show z' b' = b0 from rfl]
      exact hr
    have hzr : z' (ancestorTime z' b' r) = r :=
      IsRadialGeodesic.label_eq hpos hanc hr_mem
    have h0r : D' (0, ancestorTime z' b' r) = r := by
      rw [show D' (0, ancestorTime z' b' r) = z' (ancestorTime z' b' r) from
        hpos.zero_left _]
      exact hzr
    have hb0mem : b0 ∈ Icc 0 (z' b') := ⟨hb'_nonneg, le_rfl⟩
    have hdistb := hanc.2.2 r hr_mem b0 hb0mem
    rw [hanc_b0, abs_of_nonneg (by linarith)] at hdistb
    refine ⟨hωr, ?_, ?_, ?_⟩
    · rw [hωr]; exact hzr
    · rw [hωr]; exact h0r
    · rw [hωr]; exact hdistb
  have hω_ge : ∀ t ∈ Icc b0 (z' a'),
      ω t = η (t - b0) ∧ D' (b', ω t) = t - b0 ∧ D' (ω t, a') = z' a' - t ∧
        D' (0, ω t) = t := by
    intro t ht
    have hnot : ¬ t < b0 := not_lt.mpr ht.1
    have hωt : ω t = η (t - b0) := by simp [ω, hnot]
    have hu_mem : t - b0 ∈ Icc 0 L := by
      constructor
      · linarith [ht.1]
      · rw [hLdef]; linarith [ht.2]
    have hη_b : D' (b', η (t - b0)) = t - b0 := by
      have hsym : D' (b', η (t - b0)) = D' (η 0, η (t - b0)) := by
        apply le_antisymm
        · have h1 := hpos.triangle b' (η 0) (η (t - b0))
          rw [hη0, zero_add] at h1
          exact h1
        · have h1 := hpos.triangle (η 0) b' (η (t - b0))
          rw [hpos.symm (η 0) b', hη0, zero_add] at h1
          exact h1
      rw [hsym]
      have h1 := hηdist 0 ⟨le_rfl, hL_nonneg⟩ (t - b0) hu_mem
      rw [sub_zero, abs_of_nonneg (by linarith : 0 ≤ t - b0)] at h1
      exact h1
    have hη_a : D' (η (t - b0), a') = z' a' - t := by
      have hsym : D' (η (t - b0), a') = D' (η (t - b0), η L) := by
        apply le_antisymm
        · have h1 := hpos.triangle (η (t - b0)) (η L) a'
          rw [hηL, add_zero] at h1
          exact h1
        · have h1 := hpos.triangle (η (t - b0)) a' (η L)
          rw [hpos.symm a' (η L), hηL, add_zero] at h1
          exact h1
      rw [hsym]
      have h1 := hηdist (t - b0) hu_mem L ⟨hL_nonneg, le_rfl⟩
      rw [show L - (t - b0) = z' a' - t by linarith [hza],
        abs_of_nonneg (by linarith [ht.2])] at h1
      exact h1
    have hη_0 : D' (0, η (t - b0)) = t := by
      apply le_antisymm
      · have h1 := hpos.triangle 0 b' (η (t - b0))
        rw [hpos.zero_left b', show z' b' = b0 from rfl, hη_b] at h1
        linarith
      · have h1 := hpos.triangle 0 (η (t - b0)) a'
        rw [hpos.zero_left a', hη_a] at h1
        linarith
    refine ⟨hωt, ?_, ?_, ?_⟩
    · rw [hωt]; exact hη_b
    · rw [hωt]; exact hη_a
    · rw [hωt]; exact hη_0
  have hω_rad : IsRadialGeodesic z' (fun s t => D' (s, t)) a' ω := by
    refine ⟨?_, ?_, ?_⟩
    · by_cases hb0pos : 0 < b0
      · have hlt0 := hω_lt 0 ⟨le_rfl, hb0pos.le⟩ hb0pos
        rw [hlt0.1]
        exact hanc.1
      · have hb0_zero : b0 = 0 := by linarith [hb'_nonneg, not_lt.mp hb0pos]
        have h0za : 0 ≤ z' a' := by linarith [hb'_nonneg, hba_le]
        have hge0 := hω_ge 0 (by rw [hb0_zero]; exact ⟨le_rfl, h0za⟩)
        exact hge0.2.2.2
    · have hge := hω_ge (z' a') ⟨hba_le, le_rfl⟩
      change D' (ω (z' a'), a') = 0
      rw [hge.2.2.1]
      linarith
    · intro r hr t ht
      have hmain : ∀ {r t : ℝ}, r ∈ Icc 0 (z' a') → t ∈ Icc 0 (z' a') → r ≤ t →
          D' (ω r, ω t) = |t - r| := by
        intro r t hr ht hrt
        by_cases htb : t < b0
        · have hrb : r < b0 := lt_of_le_of_lt hrt htb
          have hr_b0 : r ∈ Icc 0 (z' b') := by
            rw [show z' b' = b0 from rfl]; exact ⟨hr.1, hrb.le⟩
          have ht_b0 : t ∈ Icc 0 (z' b') := by
            rw [show z' b' = b0 from rfl]; exact ⟨ht.1, htb.le⟩
          have hlt_r := hω_lt r ⟨hr.1, hrb.le⟩ hrb
          have hlt_t := hω_lt t ⟨ht.1, htb.le⟩ htb
          rw [hlt_r.1, hlt_t.1]
          exact hanc.2.2 r hr_b0 t ht_b0
        · have hbt0 : b0 ≤ t := le_of_not_gt htb
          by_cases hrb0 : r < b0
          · have hlt_r := hω_lt r ⟨hr.1, hrb0.le⟩ hrb0
            have hge_t := hω_ge t ⟨hbt0, ht.2⟩
            have hzt : z' (ω t) = t := by
              rw [← hpos.zero_left (ω t)]
              exact hge_t.2.2.2
            have hlower : t - r ≤ D' (ω r, ω t) := by
              have h := hpos.abs_sub_le (ω r) (ω t)
              rw [hlt_r.2.1, hzt, abs_of_nonpos (by linarith : r - t ≤ 0)] at h
              linarith
            have hupper : D' (ω r, ω t) ≤ t - r := by
              have h1 := hpos.triangle (ω r) b' (ω t)
              rw [hlt_r.2.2.2, hge_t.2.1] at h1
              linarith
            rw [abs_of_nonneg (by linarith : 0 ≤ t - r)]
            apply le_antisymm hupper hlower
          · have hrb : b0 ≤ r := le_of_not_gt hrb0
            have hge_r := hω_ge r ⟨hrb, hr.2⟩
            have hge_t := hω_ge t ⟨hbt0, ht.2⟩
            rw [hge_r.1, hge_t.1]
            have hdist := hηdist (r - b0) ⟨by linarith, by rw [hLdef]; linarith [hr.2]⟩
              (t - b0) ⟨by linarith, by rw [hLdef]; linarith [ht.2]⟩
            rw [show (t - b0) - (r - b0) = t - r by ring] at hdist
            exact hdist
      rcases le_total r t with hrt | htr
      · exact hmain hr ht hrt
      · change D' (ω r, ω t) = |t - r|
        rw [hpos.symm (ω r) (ω t), abs_sub_comm]
        exact hmain ht hr htr
  obtain ⟨s', hs'a, hs'eq⟩ := hrad a' ω hω_rad
  let t' : I := ancestorTime z' s' b0
  have hb0mem_a : b0 ∈ Icc 0 (z' a') := ⟨hb'_nonneg, hba_le⟩
  have hωb0 : ω b0 = η 0 := by simp [ω]
  have hη0_t' : D' (η 0, t') = 0 := by
    have h := hs'eq b0 hb0mem_a
    rwa [hωb0] at h
  have hb't' : D' (b', t') = 0 := by
    have hsum := hpos.triangle b' (η 0) t'
    rw [hη0, hη0_t', add_zero] at hsum
    exact le_antisymm hsum (positiveCode_D_nonneg hpos b' t')
  have hz's' : z' s' = z' a' := by
    have habs := hpos.abs_sub_le a' s'
    rw [hs'a] at habs
    have h0 : |z' a' - z' s'| = 0 := le_antisymm habs (abs_nonneg _)
    linarith [abs_eq_zero.mp h0]
  have hb_le_s' : b0 ≤ z' s' := by
    rw [hz's']
    exact hba_le
  have hzt' : z' t' = b0 :=
    apply_ancestorTime (g := z') hpos_zero hb'_nonneg hb_le_s'
  have ht's' : t' ≤ s' := ancestorTime_le z' s' b0
  have hanc' : IsAncestorTime z' t' s' :=
    isAncestorTime_ancestorTime hpos_zero s' hb'_nonneg
  have hlabel_arc : ∀ r ∈ Icc t' s', z' t' ≤ z' r := by
    intro r hr
    rw [hanc'.2]
    exact intervalMin_le z' t' s' (by rw [Set.uIcc_of_le ht's']; exact hr)
  have harc := label_arc_circularShift hL hm hz' ht's' hlabel_arc
  have hDs : D (a, circularShift m s') = 0 := by
    rw [← ha', ← hD' a' s']
    exact hs'a
  have hDt : D (b, circularShift m t') = 0 := by
    rw [← hb', ← hD' b' t']
    exact hb't'
  exact ⟨circularShift m s', circularShift m t', hDs, hDt, harc⟩

set_option linter.unusedVariables false in
private theorem IsScaledTripleLimit.ae_forall_exists_arc_of_dist_eq_sub_aux
    (hunique : ∀ {π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))}
      (h : IsScaledTripleLimit π),
      ∀ᵐ x ∂(π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))), ∃ m ∈ Ioo (0 : I) 1,
        (∀ s, s ≠ m → x.2.1 m < x.2.1 s) ∧
        IsPositiveCode (rerootTriple m x).1 (rerootTriple m x).2.1
          (fun s t => (rerootTriple m x).2.2 (s, t)) ∧
        ∀ (s : I) (ω : ℝ → I),
          IsRadialGeodesic (rerootTriple m x).2.1
            (fun s t => (rerootTriple m x).2.2 (s, t)) s ω →
          ∃ s', (rerootTriple m x).2.2 (s, s') = 0 ∧
            ∀ t ∈ Icc 0 ((rerootTriple m x).2.1 s),
              (rerootTriple m x).2.2 (ω t, ancestorTime (rerootTriple m x).2.1 s' t) = 0)
    {π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))} (h : IsScaledTripleLimit π) :
    ∀ᵐ x ∂(π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))),
      ∀ a b : I, x.2.2 (a, b) = x.2.1 a - x.2.1 b →
        ∃ s t : I, x.2.2 (a, s) = 0 ∧ x.2.2 (b, t) = 0 ∧
          ((∀ r ∈ uIcc s t, x.2.1 t ≤ x.2.1 r) ∨
            ∀ r ∉ Ioo (min s t) (max s t), x.2.1 t ≤ x.2.1 r) := by
  filter_upwards [h.ae_isLimitCode, h.ae_rerootTriple_apply, hunique h] with x hL hformula hmain
  obtain ⟨m, hm, -, hpos, hrad⟩ := hmain
  have arc_main : ∀ {a b : I}, a ≠ 1 → b ≠ 1 →
      x.2.2 (a, b) = x.2.1 a - x.2.1 b →
      ∃ s t : I, x.2.2 (a, s) = 0 ∧ x.2.2 (b, t) = 0 ∧
        ((∀ r ∈ uIcc s t, x.2.1 t ≤ x.2.1 r) ∨
          ∀ r ∉ Ioo (min s t) (max s t), x.2.1 t ≤ x.2.1 r) :=
    fun {_ _} ha1 hb1 hab => exists_arc_main hL hformula hm hpos hrad ha1 hb1 hab
  intro a b hab
  by_cases ha1 : a = 1
  · subst ha1
    by_cases hb1 : b = 1
    · subst hb1
      have h00 : x.2.2 (0, 0) = x.2.1 0 - x.2.1 0 := by
        rw [hL.isPseudoDist.self, sub_self]
      obtain ⟨s, t, hs, ht, harc⟩ := arc_main (a := 0) (b := 0) (by simp) (by simp) h00
      refine ⟨s, t, ?_, ?_, harc⟩
      · rw [limitCode_D_one_eq_zero hL]
        exact hs
      · rw [limitCode_D_one_eq_zero hL]
        exact ht
    · have h0b : x.2.2 (0, b) = x.2.1 0 - x.2.1 b := by
        have hD : x.2.2 (0, b) = x.2.2 (1, b) := (limitCode_D_one_eq_zero hL b).symm
        rw [hD, hab, limitCode_z_one hL, hL.label_zero]
      obtain ⟨s, t, hs, ht, harc⟩ := arc_main (a := 0) (b := b) (by simp) hb1 h0b
      refine ⟨s, t, ?_, ht, harc⟩
      rw [limitCode_D_one_eq_zero hL]
      exact hs
  · by_cases hb1 : b = 1
    · subst hb1
      have ha0 : x.2.2 (a, 0) = x.2.1 a - x.2.1 0 := by
        have hD : x.2.2 (a, 0) = x.2.2 (a, 1) := (limitCode_D_eq_one hL a).symm
        rw [hD, hab, limitCode_z_one hL, hL.label_zero]
      obtain ⟨s, t, hs, ht, harc⟩ := arc_main (a := a) (b := 0) ha1 (by simp) ha0
      refine ⟨s, t, hs, ?_, harc⟩
      rw [limitCode_D_one_eq_zero hL]
      exact ht
    · exact arc_main ha1 hb1 hab

/-- **Points whose distance is the difference of their labels.** Almost surely, in a limit of
the rescaled contour, labels and distances of uniform trees, two points whose distance is the
difference of their labels are coded by the ends of an arc on which the labels are at least the
smaller of the two. -/
theorem IsScaledTripleLimit.ae_forall_exists_arc_of_dist_eq_sub
    {π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))} (h : IsScaledTripleLimit π) :
    ∀ᵐ x ∂(π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))),
      ∀ a b : I, x.2.2 (a, b) = x.2.1 a - x.2.1 b →
        ∃ s t : I, x.2.2 (a, s) = 0 ∧ x.2.2 (b, t) = 0 ∧
          ((∀ r ∈ uIcc s t, x.2.1 t ≤ x.2.1 r) ∨
            ∀ r ∉ Ioo (min s t) (max s t), x.2.1 t ≤ x.2.1 r) :=
  IsScaledTripleLimit.ae_forall_exists_arc_of_dist_eq_sub_aux
    (fun h => IsScaledTripleLimit.ae_forall_isRadialGeodesic_eq h) h

end BrownianMap

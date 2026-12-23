/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Limits.RerootTriple
public import BrownianMap.Geodesics.RerootedCode
public import BrownianMap.Limits.LimitCode
public import BrownianMap.Identification.ZeroSet
public import BrownianMap.Limits.VolumeBall
public import BrownianMap.Probability.BallVolume
public import BGW.ContinuumTrees.CodingReroot

/-!
# Positive codes read from the time of least label

We prove that almost every limit of the rescaled contour, labels and distances of uniform trees
has ball volumes of order at most `r ^ (7 / 2)`, and that the contour, labels and distances read
from its unique time of least label form a positive code.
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

/-- **Volumes of the balls.** Almost surely, in a limit of the rescaled contour, labels and
distances of uniform trees, the volume of all balls of radius `r` is at most a constant times
`r ^ (7 / 2)`. -/
theorem IsScaledTripleLimit.ae_exists_forall_volume_le
    {π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))}
    (h : IsScaledTripleLimit π) :
    ∀ᵐ x ∂(π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))),
      ∃ C : ℝ, ∀ s : I, ∀ r : ℝ, 0 < r →
        volume.real {t : I | x.2.2 (s, t) ≤ r} ≤ C * r ^ (7 / 2 : ℝ) := by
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
    hD hvol (δ := 1 / 2) (by norm_num) (by norm_num)
  rw [hν] at hνae
  filter_upwards [ae_of_ae_map hproj.aemeasurable hνae] with x hx
  obtain ⟨C, hC⟩ := hx
  refine ⟨C, fun s r hr => ?_⟩
  convert hC s r hr using 1
  norm_num

private lemma limitCode_e_nonneg {e z : C(I, ℝ)} {D : C(I × I, ℝ)}
    (h : IsLimitCode e z D) (u : I) : 0 ≤ e u := by
  by_cases h0 : u = 0
  · rw [h0, h.contour_zero]
  · by_cases h1 : u = 1
    · rw [h1, h.contour_one]
    · have hu0 : (0 : I) < u := lt_of_le_of_ne u.property.1 (Ne.symm h0)
      have hu1 : u < (1 : I) := lt_of_le_of_ne u.property.2 h1
      exact le_of_lt (h.contour_pos u ⟨hu0, hu1⟩)

private lemma limitCode_z_one {e z : C(I, ℝ)} {D : C(I × I, ℝ)}
    (h : IsLimitCode e z D) : z 1 = 0 := by
  have he0 : e 0 = 0 := h.contour_zero
  have he1 : e 1 = 0 := h.contour_one
  have hmin : intervalMin e 0 1 = 0 := by
    apply le_antisymm
    · rw [← he0]
      exact intervalMin_le_left e 0 1
    · exact le_intervalMin e 0 1 (fun u _ => limitCode_e_nonneg h u)
  have hcd : codingDist e 0 1 = 0 := by
    dsimp [codingDist]
    rw [he0, he1, hmin]
    ring
  have hD : D (0, 1) = 0 := h.eq_zero_of_codingDist 0 1 hcd
  have habs := h.abs_sub_le 0 1
  rw [hD] at habs
  have hz : z 0 = z 1 := by
    have hzero : |z 0 - z 1| = 0 := le_antisymm habs (abs_nonneg _)
    linarith [abs_eq_zero.mp hzero]
  rw [← hz, h.label_zero]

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

private lemma circularShift_zero' {m : I} (hm0 : 0 < (m : ℝ)) (hm1 : (m : ℝ) < 1) :
    circularShift m 0 = m := by
  apply Subtype.ext
  change Int.fract ((m : ℝ) + 0) = (m : ℝ)
  simpa using Int.fract_eq_self.mpr ⟨hm0.le, hm1⟩

private lemma circularShift_one' {m : I} (hm0 : 0 < (m : ℝ)) (hm1 : (m : ℝ) < 1) :
    circularShift m 1 = m := by
  apply Subtype.ext
  change Int.fract ((m : ℝ) + 1) = (m : ℝ)
  rw [Int.fract_add_one]
  exact Int.fract_eq_self.mpr ⟨hm0.le, hm1⟩

private lemma circularShift_ne_one' (m u : I) : circularShift m u ≠ 1 := by
  intro h
  have hlt : (circularShift m u : ℝ) < 1 := Int.fract_lt_one _
  rw [h] at hlt
  exact lt_irrefl (1 : ℝ) hlt

private lemma circularShift_symm_eq_zero {m : I} :
    circularShift m (unitInterval.symm m) = 0 := by
  apply Subtype.ext
  change Int.fract ((m : ℝ) + (unitInterval.symm m : ℝ)) = (0 : ℝ)
  rw [unitInterval.coe_symm_eq]
  have h : (m : ℝ) + (1 - (m : ℝ)) = 1 := by ring
  rw [h, Int.fract_one]

private lemma limitCode_z_min_le {z : C(I, ℝ)} {m : I}
    (hlt : ∀ s, s ≠ m → z m < z s) (r : I) : z m ≤ z r := by
  by_cases hr : r = m
  · rw [hr]
  · exact le_of_lt (hlt r hr)

private lemma le_label_circularShift {e z : C(I, ℝ)} {D : C(I × I, ℝ)}
    (hL : IsLimitCode e z D) {m : I} (hm : m ∈ Ioo (0 : I) 1)
    (hlt : ∀ s, s ≠ m → z m < z s)
    {z' : C(I, ℝ)} (hz' : ∀ s, z' s = z (circularShift m s) - z m) :
    ∀ s t : I, D (circularShift m s, circularShift m t) ≤
      z' s + z' t - 2 * intervalMin z' s t := by
  have hm0 : 0 < (m : ℝ) := unitInterval.coe_pos.mpr hm.1
  have hm1 : (m : ℝ) < 1 := unitInterval.coe_lt_one.mpr hm.2
  have hzm : ∀ r : I, z m ≤ z r := limitCode_z_min_le hlt
  have hz1 : z 1 = 0 := limitCode_z_one hL
  have hz'_nonneg : ∀ u : I, 0 ≤ z' u := by
    intro u
    rw [hz' u]
    have := hzm (circularShift m u)
    linarith
  have hI_nonneg : ∀ u v : I, 0 ≤ intervalMin z' u v := by
    intro u v
    exact le_intervalMin z' u v (fun x _ => hz'_nonneg x)
  have main : ∀ {s t : I}, s ≤ t →
      D (circularShift m s, circularShift m t) ≤
        z' s + z' t - 2 * intervalMin z' s t := by
    intro s t hst
    have hstR : (s : ℝ) ≤ (t : ℝ) := hst
    by_cases hσeq : circularShift m s = circularShift m t
    · have hD0 : D (circularShift m s, circularShift m t) = 0 := by
        rw [hσeq]
        exact hL.isPseudoDist.self (circularShift m t)
      rw [hD0]
      have hI1 := intervalMin_le_left z' s t
      have hI2 := intervalMin_le_right z' s t
      linarith
    · by_cases ht : (t : ℝ) < 1 - (m : ℝ)
      · -- Image in the increasing branch `[m, 1)`.
        have hσs_val : (circularShift m s : ℝ) = (m : ℝ) + (s : ℝ) :=
          circularShift_coe_eq_self (by linarith)
        have hσt_val : (circularShift m t : ℝ) = (m : ℝ) + (t : ℝ) :=
          circularShift_coe_eq_self (by linarith)
        have hσst : circularShift m s ≤ circularShift m t := by
          change (circularShift m s : ℝ) ≤ circularShift m t
          rw [hσs_val, hσt_val]
          linarith
        let L : ℝ := intervalMin z' s t + z m
        have hbound : ∀ r : I, circularShift m s ≤ r → r ≤ circularShift m t → L ≤ z r := by
          intro r hr1 hr2
          have hr1R : (m : ℝ) + (s : ℝ) ≤ (r : ℝ) := by
            rw [← hσs_val]
            exact hr1
          have hr2R : (r : ℝ) ≤ (m : ℝ) + (t : ℝ) := by
            rw [← hσt_val]
            exact hr2
          have hr_lt1 : (r : ℝ) < 1 := by linarith
          let u : I := ⟨(r : ℝ) - (m : ℝ), by
            constructor
            · linarith [hr1R, s.property.1]
            · linarith⟩
          have hu_s : s ≤ u := by
            change (s : ℝ) ≤ (u : ℝ)
            dsimp [u]
            linarith
          have hu_t : u ≤ t := by
            change (u : ℝ) ≤ (t : ℝ)
            dsimp [u]
            linarith
          have hσu : circularShift m u = r := by
            apply circularShift_eq_of_coe_eq_add
            · dsimp [u]
              ring
            · exact hr_lt1
          have hmin_le : intervalMin z' s t ≤ z' u :=
            intervalMin_le z' s t (by rw [Set.uIcc_of_le hst]; exact ⟨hu_s, hu_t⟩)
          have hzr : z r = z' u + z m := by
            rw [← hσu]
            linarith [hz' u]
          dsimp [L]
          linarith
        have hup := hL.le_add_sub (circularShift m s) (circularShift m t) L hσst
          (Or.inl hbound)
        have hzs : z (circularShift m s) = z' s + z m := by linarith [hz' s]
        have hzt : z (circularShift m t) = z' t + z m := by linarith [hz' t]
        dsimp [L] at hup
        linarith
      · have ht' : 1 - (m : ℝ) ≤ (t : ℝ) := le_of_not_gt ht
        by_cases hs : 1 - (m : ℝ) ≤ (s : ℝ)
        · -- Image in the increasing branch `[0, m]`.
          have hσs_val : (circularShift m s : ℝ) = (m : ℝ) + (s : ℝ) - 1 :=
            circularShift_coe_eq_sub_one hm1 (by linarith)
          have hσt_val : (circularShift m t : ℝ) = (m : ℝ) + (t : ℝ) - 1 :=
            circularShift_coe_eq_sub_one hm1 (by linarith)
          have hσst : circularShift m s ≤ circularShift m t := by
            change (circularShift m s : ℝ) ≤ circularShift m t
            rw [hσs_val, hσt_val]
            linarith
          let L : ℝ := intervalMin z' s t + z m
          have hbound : ∀ r : I, circularShift m s ≤ r → r ≤ circularShift m t → L ≤ z r := by
            intro r hr1 hr2
            have hr1R : (m : ℝ) + (s : ℝ) - 1 ≤ (r : ℝ) := by
              rw [← hσs_val]
              exact hr1
            have hr2R : (r : ℝ) ≤ (m : ℝ) + (t : ℝ) - 1 := by
              rw [← hσt_val]
              exact hr2
            have hr_lt1 : (r : ℝ) < 1 := by
              have htm : (t : ℝ) ≤ 1 := t.property.2
              linarith
            let u : I := ⟨(r : ℝ) - (m : ℝ) + 1, by
              constructor
              · linarith [r.property.1, hm0]
              · have htm : (t : ℝ) ≤ 1 := t.property.2
                linarith⟩
            have hu_s : s ≤ u := by
              change (s : ℝ) ≤ (u : ℝ)
              dsimp [u]
              linarith
            have hu_t : u ≤ t := by
              change (u : ℝ) ≤ (t : ℝ)
              dsimp [u]
              linarith
            have hσu : circularShift m u = r := by
              apply circularShift_eq_of_coe_eq_add_sub_one
              · dsimp [u]
                ring
              · exact hr_lt1
            have hmin_le : intervalMin z' s t ≤ z' u :=
              intervalMin_le z' s t (by rw [Set.uIcc_of_le hst]; exact ⟨hu_s, hu_t⟩)
            have hzr : z r = z' u + z m := by
              rw [← hσu]
              linarith [hz' u]
            dsimp [L]
            linarith
          have hup := hL.le_add_sub (circularShift m s) (circularShift m t) L hσst
            (Or.inl hbound)
          have hzs : z (circularShift m s) = z' s + z m := by linarith [hz' s]
          have hzt : z (circularShift m t) = z' t + z m := by linarith [hz' t]
          dsimp [L] at hup
          linarith
        · -- Image meets both branches, so the outside arc is the relevant one.
          have hs' : (s : ℝ) < 1 - (m : ℝ) := lt_of_not_ge hs
          have hσs_val : (circularShift m s : ℝ) = (m : ℝ) + (s : ℝ) :=
            circularShift_coe_eq_self (by linarith)
          have hσt_val : (circularShift m t : ℝ) = (m : ℝ) + (t : ℝ) - 1 :=
            circularShift_coe_eq_sub_one hm1 (by linarith)
          have hσle : circularShift m t ≤ circularShift m s := by
            change (circularShift m t : ℝ) ≤ circularShift m s
            rw [hσs_val, hσt_val]
            have htm : (t : ℝ) ≤ 1 := t.property.2
            linarith [s.property.1]
          have hσlt : circularShift m t < circularShift m s :=
            lt_of_le_of_ne hσle (Ne.symm hσeq)
          let L : ℝ := intervalMin z' s t + z m
          have hbound : ∀ r : I,
              r ≤ circularShift m t ∨ circularShift m s ≤ r → L ≤ z r := by
            intro r hr
            rcases hr with hr | hr
            · -- The branch through `1 - m` and `t`.
              have hr_lt1 : (r : ℝ) < 1 := by
                have htm : (t : ℝ) ≤ 1 := t.property.2
                have := show (r : ℝ) ≤ (circularShift m t : ℝ) from hr
                rw [hσt_val] at this
                linarith
              let u : I := ⟨(r : ℝ) - (m : ℝ) + 1, by
                constructor
                · linarith [r.property.1]
                · have htm : (t : ℝ) ≤ 1 := t.property.2
                  have := show (r : ℝ) ≤ (circularShift m t : ℝ) from hr
                  rw [hσt_val] at this
                  linarith⟩
              have hu_s : s ≤ u := by
                change (s : ℝ) ≤ (u : ℝ)
                dsimp [u]
                linarith [r.property.1, hs']
              have hu_t : u ≤ t := by
                change (u : ℝ) ≤ (t : ℝ)
                have htm : (t : ℝ) ≤ 1 := t.property.2
                have := show (r : ℝ) ≤ (circularShift m t : ℝ) from hr
                rw [hσt_val] at this
                dsimp [u]
                linarith [r.property.1]
              have hσu : circularShift m u = r := by
                apply circularShift_eq_of_coe_eq_add_sub_one
                · dsimp [u]
                  ring
                · exact hr_lt1
              have hmin_le : intervalMin z' s t ≤ z' u :=
                intervalMin_le z' s t (by rw [Set.uIcc_of_le hst]; exact ⟨hu_s, hu_t⟩)
              have hzr : z r = z' u + z m := by
                rw [← hσu]
                linarith [hz' u]
              dsimp [L]
              linarith
            · by_cases hr_lt1 : (r : ℝ) < 1
              · -- The branch through `s` and `1 - m`.
                let u : I := ⟨(r : ℝ) - (m : ℝ), by
                  constructor
                  · have hsr : (m : ℝ) + (s : ℝ) ≤ (r : ℝ) := by
                      have := show (circularShift m s : ℝ) ≤ r from hr
                      rwa [hσs_val] at this
                    linarith [s.property.1]
                  · linarith⟩
                have hu_s : s ≤ u := by
                  change (s : ℝ) ≤ (u : ℝ)
                  have hsr : (m : ℝ) + (s : ℝ) ≤ (r : ℝ) := by
                    have := show (circularShift m s : ℝ) ≤ r from hr
                    rwa [hσs_val] at this
                  dsimp [u]
                  linarith
                have hu_t : u ≤ t := by
                  change (u : ℝ) ≤ (t : ℝ)
                  have hr1 : (r : ℝ) ≤ 1 := r.property.2
                  dsimp [u]
                  linarith
                have hσu : circularShift m u = r := by
                  apply circularShift_eq_of_coe_eq_add
                  · dsimp [u]
                    ring
                  · exact hr_lt1
                have hmin_le : intervalMin z' s t ≤ z' u :=
                  intervalMin_le z' s t (by rw [Set.uIcc_of_le hst]; exact ⟨hu_s, hu_t⟩)
                have hzr : z r = z' u + z m := by
                  rw [← hσu]
                  linarith [hz' u]
                dsimp [L]
                linarith
              · -- The remaining point of the outside arc is `1`, where `z` vanishes.
                have hr_eq_one : r = 1 := by
                  apply Subtype.ext
                  change (r : ℝ) = 1
                  have hrle : (r : ℝ) ≤ 1 := r.property.2
                  have hrge : 1 ≤ (r : ℝ) := le_of_not_gt hr_lt1
                  linarith
                let u0 : I := unitInterval.symm m
                have hu0_s : s ≤ u0 := by
                  change (s : ℝ) ≤ (u0 : ℝ)
                  rw [show (u0 : ℝ) = 1 - (m : ℝ) from unitInterval.coe_symm_eq m]
                  exact le_of_lt hs'
                have hu0_t : u0 ≤ t := by
                  change (u0 : ℝ) ≤ (t : ℝ)
                  rw [show (u0 : ℝ) = 1 - (m : ℝ) from unitInterval.coe_symm_eq m]
                  exact ht'
                have hmin_le : intervalMin z' s t ≤ z' u0 :=
                  intervalMin_le z' s t (by rw [Set.uIcc_of_le hst]; exact ⟨hu0_s, hu0_t⟩)
                have hz'u0 : z' u0 = -z m := by
                  rw [hz' u0, circularShift_symm_eq_zero, hL.label_zero]
                  ring
                rw [hr_eq_one, hz1]
                dsimp [L]
                linarith
          have hup := hL.le_add_sub (circularShift m t) (circularShift m s) L
            (le_of_lt hσlt) (Or.inr hbound)
          have hzs : z (circularShift m s) = z' s + z m := by linarith [hz' s]
          have hzt : z (circularShift m t) = z' t + z m := by linarith [hz' t]
          rw [hL.isPseudoDist.symm (circularShift m s) (circularShift m t)]
          dsimp [L] at hup
          linarith
  intro s t
  rcases le_total s t with hst | hts
  · exact main hst
  · have h := main hts
    rw [hL.isPseudoDist.symm (circularShift m s) (circularShift m t),
      intervalMin_comm z' s t]
    simpa [add_comm] using h

private lemma zero_left_circularShift {e z : C(I, ℝ)} {D : C(I × I, ℝ)}
    (hL : IsLimitCode e z D) {m : I} (hm : m ∈ Ioo (0 : I) 1)
    (hlt : ∀ s, s ≠ m → z m < z s)
    {z' : C(I, ℝ)} (hz' : ∀ s, z' s = z (circularShift m s) - z m) :
    ∀ t : I, D (circularShift m 0, circularShift m t) = z' t := by
  have hm0 : 0 < (m : ℝ) := unitInterval.coe_pos.mpr hm.1
  have hm1 : (m : ℝ) < 1 := unitInterval.coe_lt_one.mpr hm.2
  have hzm : ∀ r : I, z m ≤ z r := limitCode_z_min_le hlt
  have hσ0 : circularShift m 0 = m := circularShift_zero' hm0 hm1
  intro t
  rw [hσ0, hz' t]
  apply le_antisymm
  · rcases le_total m (circularShift m t) with hmt | htm
    · have hup := hL.le_add_sub m (circularShift m t) (z m) hmt
        (Or.inl fun r _ _ => hzm r)
      linarith
    · have hup := hL.le_add_sub (circularShift m t) m (z m) htm
        (Or.inl fun r _ _ => hzm r)
      rw [hL.isPseudoDist.symm (circularShift m t) m] at hup
      linarith
  · have habs := hL.abs_sub_le m (circularShift m t)
    have hzmσ : z m ≤ z (circularShift m t) := hzm _
    rw [abs_of_nonpos (sub_nonpos.mpr hzmσ)] at habs
    linarith

private lemma codingDist_rerooted_of_limitCode {e e' : C(I, ℝ)} {z : C(I, ℝ)}
    {D : C(I × I, ℝ)} (hL : IsLimitCode e z D) {m : I}
    (he' : ∀ s, e' s = codingDist e m (circularShift m s)) :
    ∀ s t : I, codingDist e' s t =
      codingDist e (circularShift m s) (circularShift m t) := by
  have hv : ∀ t, 0 ≤ e t := limitCode_e_nonneg hL
  have heq : e' = reroot e m hv hL.contour_zero hL.contour_one := by
    ext s
    rw [he' s, reroot_apply]
  intro s t
  rw [heq, codingDist_reroot e m hv hL.contour_zero hL.contour_one s t]

private lemma eq_zero_iff_circularShift {e e' z z' : C(I, ℝ)} {D : C(I × I, ℝ)}
    (hL : IsLimitCode e z D)
    (hV : ∀ s : I, ∃ C : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      volume.real {t : I | D (s, t) ≤ ε} ≤ C * ε ^ (7 / 2 : ℝ))
    {m : I} (hm : m ∈ Ioo (0 : I) 1) (hlt : ∀ s, s ≠ m → z m < z s)
    (he' : ∀ s, e' s = codingDist e m (circularShift m s))
    (hz' : ∀ s, z' s = z (circularShift m s) - z m)
    (hle : ∀ s t : I, D (circularShift m s, circularShift m t) ≤
      z' s + z' t - 2 * intervalMin z' s t) :
    ∀ s t : I, D (circularShift m s, circularShift m t) = 0 ↔
      codingDist e' s t = 0 ∨
        (z' s = z' t ∧ z' s = intervalMin z' s t) := by
  have hcd_reroot := codingDist_rerooted_of_limitCode hL he'
  have hzm : ∀ r : I, z m ≤ z r := limitCode_z_min_le hlt
  have hDnonneg : ∀ s t : I, 0 ≤ D (circularShift m s, circularShift m t) := by
    intro s t
    have htri := hL.isPseudoDist.triangle (circularShift m s) (circularShift m t)
      (circularShift m s)
    have hself := hL.isPseudoDist.self (circularShift m s)
    have hsym := hL.isPseudoDist.symm (circularShift m t) (circularShift m s)
    rw [hself, hsym] at htri
    linarith
  have hiff_le : ∀ {s t : I}, s ≤ t →
      (D (circularShift m s, circularShift m t) = 0 ↔
        codingDist e' s t = 0 ∨
          (z' s = z' t ∧ z' s = intervalMin z' s t)) := by
    intro s t hst
    constructor
    · intro hD0
      have hz_eq : z' s = z' t := by
        have habs := hL.abs_sub_le (circularShift m s) (circularShift m t)
        rw [hD0] at habs
        have hzero : |z (circularShift m s) - z (circularShift m t)| = 0 :=
          le_antisymm habs (abs_nonneg _)
        have hz : z (circularShift m s) = z (circularShift m t) := by
          linarith [abs_eq_zero.mp hzero]
        rw [hz' s, hz' t, hz]
      by_cases hcd : codingDist e (circularShift m s) (circularShift m t) = 0
      · left
        rwa [hcd_reroot s t]
      · right
        refine ⟨hz_eq, ?_⟩
        have hσne : circularShift m s ≠ circularShift m t := by
          intro heq
          apply hcd
          rw [heq, codingDist_self]
        have hzσeq : z (circularShift m s) = z (circularShift m t) := by
          linarith [hz' s, hz' t, hz_eq]
        have hnot_le : ¬ (z (circularShift m s) ≤ z m) := by
          intro hle_m
          have hsm : z (circularShift m s) = z m :=
            le_antisymm hle_m (hzm (circularShift m s))
          have hσs_m : circularShift m s = m := by
            by_contra hne
            have := hlt (circularShift m s) hne
            linarith
          have hσt_m : circularShift m t = m := by
            by_contra hne
            have := hlt (circularShift m t) hne
            linarith
          exact hσne (hσs_m.trans hσt_m.symm)
        have harc := (hL.leaf_and_forall_le_of_eq_zero hV hD0 hcd).2.2
        have hle_all : ∀ u ∈ Set.uIcc s t, z' s ≤ z' u := by
          intro u hu
          have huIcc : u ∈ Icc s t := by
            rwa [Set.uIcc_of_le hst] at hu
          have hus : s ≤ u := huIcc.1
          have hut : u ≤ t := huIcc.2
          have huR_s : (s : ℝ) ≤ (u : ℝ) := hus
          have huR_t : (u : ℝ) ≤ (t : ℝ) := hut
          by_cases ht : (t : ℝ) < 1 - (m : ℝ)
          · have hσs_val : (circularShift m s : ℝ) = (m : ℝ) + (s : ℝ) :=
              circularShift_coe_eq_self (by linarith)
            have hσu_val : (circularShift m u : ℝ) = (m : ℝ) + (u : ℝ) :=
              circularShift_coe_eq_self (by linarith)
            have hσt_val : (circularShift m t : ℝ) = (m : ℝ) + (t : ℝ) :=
              circularShift_coe_eq_self (by linarith)
            have hσsu : circularShift m s ≤ circularShift m u := by
              change (circularShift m s : ℝ) ≤ circularShift m u
              rw [hσs_val, hσu_val]
              linarith
            have hσut : circularShift m u ≤ circularShift m t := by
              change (circularShift m u : ℝ) ≤ circularShift m t
              rw [hσu_val, hσt_val]
              linarith
            have hσst : circularShift m s ≤ circularShift m t := hσsu.trans hσut
            rcases harc with harc | harc
            · have hzu : z (circularShift m s) ≤ z (circularShift m u) :=
                harc (circularShift m u) (by
                  rw [Set.uIcc_of_le hσst]; exact ⟨hσsu, hσut⟩)
              linarith [hz' s, hz' u]
            · have hm_not : m ∉ Ioo (min (circularShift m s) (circularShift m t))
                  (max (circularShift m s) (circularShift m t)) := by
                rw [min_eq_left hσst, max_eq_right hσst]
                intro hm_mem
                have hsm : (m : ℝ) ≤ (circularShift m s : ℝ) := by
                  rw [hσs_val]
                  linarith [s.property.1]
                exact (not_lt_of_ge hsm) hm_mem.1
              exact (hnot_le (harc m hm_not)).elim
          · have ht' : 1 - (m : ℝ) ≤ (t : ℝ) := le_of_not_gt ht
            by_cases hs : 1 - (m : ℝ) ≤ (s : ℝ)
            · have hσs_val : (circularShift m s : ℝ) = (m : ℝ) + (s : ℝ) - 1 :=
                circularShift_coe_eq_sub_one hm.2 (by linarith)
              have hσu_val : (circularShift m u : ℝ) = (m : ℝ) + (u : ℝ) - 1 :=
                circularShift_coe_eq_sub_one hm.2 (by linarith)
              have hσt_val : (circularShift m t : ℝ) = (m : ℝ) + (t : ℝ) - 1 :=
                circularShift_coe_eq_sub_one hm.2 (by linarith)
              have hσsu : circularShift m s ≤ circularShift m u := by
                change (circularShift m s : ℝ) ≤ circularShift m u
                rw [hσs_val, hσu_val]
                linarith
              have hσut : circularShift m u ≤ circularShift m t := by
                change (circularShift m u : ℝ) ≤ circularShift m t
                rw [hσu_val, hσt_val]
                linarith
              have hσst : circularShift m s ≤ circularShift m t := hσsu.trans hσut
              rcases harc with harc | harc
              · have hzu : z (circularShift m s) ≤ z (circularShift m u) :=
                  harc (circularShift m u) (by
                    rw [Set.uIcc_of_le hσst]; exact ⟨hσsu, hσut⟩)
                linarith [hz' s, hz' u]
              · have hm_not : m ∉ Ioo (min (circularShift m s) (circularShift m t))
                    (max (circularShift m s) (circularShift m t)) := by
                  rw [min_eq_left hσst, max_eq_right hσst]
                  intro hm_mem
                  have htm : (t : ℝ) ≤ 1 := t.property.2
                  have htm' : (circularShift m t : ℝ) ≤ (m : ℝ) := by
                    rw [hσt_val]
                    linarith
                  exact (not_lt_of_ge htm') hm_mem.2
                exact (hnot_le (harc m hm_not)).elim
            · have hs' : (s : ℝ) < 1 - (m : ℝ) := lt_of_not_ge hs
              have hσs_val : (circularShift m s : ℝ) = (m : ℝ) + (s : ℝ) :=
                circularShift_coe_eq_self (by linarith)
              have hσt_val : (circularShift m t : ℝ) = (m : ℝ) + (t : ℝ) - 1 :=
                circularShift_coe_eq_sub_one hm.2 (by linarith)
              have hσle : circularShift m t ≤ circularShift m s := by
                change (circularShift m t : ℝ) ≤ circularShift m s
                rw [hσs_val, hσt_val]
                have htm : (t : ℝ) ≤ 1 := t.property.2
                linarith [s.property.1]
              have hσlt : circularShift m t < circularShift m s :=
                lt_of_le_of_ne hσle (Ne.symm hσne)
              rcases harc with harc | harc
              · have hm_mem : m ∈ Set.uIcc (circularShift m s) (circularShift m t) := by
                  rw [Set.uIcc_comm, Set.uIcc_of_le hσle]
                  constructor
                  · have htm : (t : ℝ) ≤ 1 := t.property.2
                    change (circularShift m t : ℝ) ≤ (m : ℝ)
                    rw [hσt_val]
                    linarith
                  · change (m : ℝ) ≤ (circularShift m s : ℝ)
                    rw [hσs_val]
                    linarith [s.property.1]
                have := harc m hm_mem
                exact (hnot_le this).elim
              · have houtside : circularShift m u ∉ Ioo (min (circularShift m s)
                    (circularShift m t)) (max (circularShift m s) (circularShift m t)) := by
                  rw [min_eq_right hσle, max_eq_left hσle]
                  intro hm_mem
                  by_cases hu_lt : (u : ℝ) < 1 - (m : ℝ)
                  · have hσu_val : (circularShift m u : ℝ) = (m : ℝ) + (u : ℝ) :=
                      circularShift_coe_eq_self (by linarith)
                    have hsu : (circularShift m s : ℝ) ≤ (circularShift m u : ℝ) := by
                      rw [hσs_val, hσu_val]
                      linarith
                    exact (not_lt_of_ge hsu) (by exact hm_mem.2)
                  · have hu_ge : 1 - (m : ℝ) ≤ (u : ℝ) := le_of_not_gt hu_lt
                    have hσu_val : (circularShift m u : ℝ) = (m : ℝ) + (u : ℝ) - 1 :=
                      circularShift_coe_eq_sub_one hm.2 (by linarith)
                    have hut' : (circularShift m u : ℝ) ≤ (circularShift m t : ℝ) := by
                      rw [hσu_val, hσt_val]
                      linarith
                    exact (not_lt_of_ge hut') hm_mem.1
                have := harc (circularShift m u) houtside
                linarith [hz' s, hz' u]
        have hI_le : intervalMin z' s t ≤ z' s := intervalMin_le_left z' s t
        have hs_le_I : z' s ≤ intervalMin z' s t :=
          le_intervalMin z' s t hle_all
        exact le_antisymm hs_le_I hI_le
    · intro h
      rcases h with hcd | hpair
      · rw [hcd_reroot s t] at hcd
        exact hL.eq_zero_of_codingDist (circularShift m s) (circularShift m t) hcd
      · rcases hpair with ⟨hzt, hmin⟩
        have hup := hle s t
        rw [hmin, ← hzt] at hup
        exact le_antisymm (by linarith) (hDnonneg s t)
  intro s t
  rcases le_total s t with hst | hts
  · exact hiff_le hst
  · have h := hiff_le (s := t) (t := s) hts
    rw [hL.isPseudoDist.symm (circularShift m s) (circularShift m t),
      codingDist_comm e' s t, intervalMin_comm z' s t]
    constructor
    · intro hD
      rcases h.mp hD with hc | ⟨h1, h2⟩
      · exact Or.inl hc
      · exact Or.inr ⟨h1.symm, h1.symm.trans h2⟩
    · intro h'
      apply h.mpr
      rcases h' with hc | ⟨h1, h2⟩
      · exact Or.inl hc
      · exact Or.inr ⟨h1.symm, h1.symm.trans h2⟩

private lemma isPositiveCode_of_limitCode {e e' z z' : C(I, ℝ)} {D : C(I × I, ℝ)}
    (hL : IsLimitCode e z D)
    (hB : ∃ C : ℝ, ∀ s : I, ∀ r : ℝ, 0 < r →
      volume.real {t : I | D (s, t) ≤ r} ≤ C * r ^ (7 / 2 : ℝ))
    {m : I} (hm : m ∈ Ioo (0 : I) 1) (hlt : ∀ s, s ≠ m → z m < z s)
    (he' : ∀ s, e' s = codingDist e m (circularShift m s))
    (hz' : ∀ s, z' s = z (circularShift m s) - z m)
    (hcode : IsPositiveTreeCode e' z') :
    IsPositiveCode e' z' (fun s t => D (circularShift m s, circularShift m t)) := by
  have hV : ∀ s : I, ∃ C : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      volume.real {t : I | D (s, t) ≤ ε} ≤ C * ε ^ (7 / 2 : ℝ) := by
    obtain ⟨C, hC⟩ := hB
    refine fun s => ⟨C, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact hC s ε hε
  have hD : IsPseudoDist (fun s t => D (circularShift m s, circularShift m t)) :=
    { self := fun x => hL.isPseudoDist.self (circularShift m x)
      symm := fun x y => hL.isPseudoDist.symm (circularShift m x) (circularShift m y)
      triangle := fun x y z =>
        hL.isPseudoDist.triangle (circularShift m x) (circularShift m y)
          (circularShift m z) }
  have h0 := zero_left_circularShift hL hm hlt hz'
  have hle := le_label_circularShift hL hm hlt hz'
  have hiff := eq_zero_iff_circularShift hL hV hm hlt he' hz' hle
  exact hcode.isPositiveCode hD h0 hle hiff

/-- **Limits of uniform trees, read from the time of least label, are positive codes.** Almost
surely, in a limit of the rescaled contour, labels and distances of uniform trees, the least label
is attained at one time `m`, and the contour, the labels and the distances read from the time `m`
form a positive code. -/
theorem IsScaledTripleLimit.ae_exists_isPositiveCode
    {π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))}
    (h : IsScaledTripleLimit π) :
    ∀ᵐ x ∂(π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))),
      ∃ m ∈ Ioo (0 : I) 1, (∀ s, s ≠ m → x.2.1 m < x.2.1 s) ∧
        IsPositiveCode (rerootTriple m x).1 (rerootTriple m x).2.1
          fun s t => (rerootTriple m x).2.2 (s, t) := by
  let proj : C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ) → C(I, ℝ) × C(I, ℝ) :=
    fun x => (x.1, x.2.1)
  let μ : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ)) := π.map proj
  have hproj : Measurable proj :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hcode_ae : ∀ᵐ p ∂(μ : Measure (C(I, ℝ) × C(I, ℝ))),
      ∃ u ∈ Ioo (0 : I) 1, (∀ s, s ≠ u → p.2 u < p.2 s) ∧ ∃ e' z' : C(I, ℝ),
        (∀ s, e' s = codingDist p.1 u (circularShift u s)) ∧
          (∀ s, z' s = p.2 (circularShift u s) - p.2 u) ∧ IsPositiveTreeCode e' z' :=
    IsScaledCodeLimit.ae_exists_isPositiveTreeCode h.isScaledCodeLimit
  have hμ : (μ : Measure (C(I, ℝ) × C(I, ℝ))) =
      Measure.map proj (π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))) :=
    ProbabilityMeasure.toMeasure_map _
  have hcode : ∀ᵐ x ∂(π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))),
      ∃ u ∈ Ioo (0 : I) 1, (∀ s, s ≠ u → x.2.1 u < x.2.1 s) ∧ ∃ e' z' : C(I, ℝ),
        (∀ s, e' s = codingDist x.1 u (circularShift u s)) ∧
          (∀ s, z' s = x.2.1 (circularShift u s) - x.2.1 u) ∧
            IsPositiveTreeCode e' z' := by
    rw [hμ] at hcode_ae
    have h := ae_of_ae_map hproj.aemeasurable hcode_ae
    simpa only [proj] using h
  filter_upwards [h.ae_isLimitCode, h.ae_exists_forall_volume_le,
    h.ae_rerootTriple_apply, hcode] with x hL hvol hreroot hc
  obtain ⟨m, hm, hlt, e', z', he', hz', hptc⟩ := hc
  let eR : C(I, ℝ) := (rerootTriple m x).1
  let zR : C(I, ℝ) := (rerootTriple m x).2.1
  have heR : ∀ s : I, eR s = codingDist x.1 m (circularShift m s) :=
    fun s => (hreroot m s 0).1
  have hzR : ∀ s : I, zR s = x.2.1 (circularShift m s) - x.2.1 m :=
    fun s => (hreroot m s 0).2.1
  have hD_reroot : ∀ s t : I,
      (rerootTriple m x).2.2 (s, t) = x.2.2 (circularShift m s, circularShift m t) :=
    fun s t => (hreroot m s t).2.2
  have hptcR : IsPositiveTreeCode eR zR := by
    have heq : e' = eR := by
      ext s
      rw [he' s, heR s]
    have hzeq : z' = zR := by
      ext s
      rw [hz' s, hzR s]
    rwa [heq, hzeq] at hptc
  have hpos_aux := isPositiveCode_of_limitCode hL hvol hm hlt heR hzR hptcR
  have hD_eq : (fun s t : I => (rerootTriple m x).2.2 (s, t)) =
      fun s t => x.2.2 (circularShift m s, circularShift m t) := by
    funext s t
    exact hD_reroot s t
  refine ⟨m, hm, hlt, ?_⟩
  rw [hD_eq]
  exact hpos_aux

end BrownianMap

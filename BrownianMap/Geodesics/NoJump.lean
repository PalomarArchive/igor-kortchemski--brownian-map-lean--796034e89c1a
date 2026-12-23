/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Limits.TripleLaw
public import BrownianMap.Geodesics.RadialJump
public import BrownianMap.Geodesics.RadialStep
public import BrownianMap.Geodesics.RadialLaw
public import BrownianMap.Geodesics.ReflectCode
public import BrownianMap.Limits.RemovalLaw
public import BrownianMap.Limits.VolumeBall
public import BrownianMap.Limits.DistanceModulus
public import BrownianMap.Limits.LimitCode
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.Probability.Kernel.Disintegration.Integral
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# No jump of the extremal geodesic over a subtree

Almost surely, in a limit of the rescaled contour, labels and distances of uniform trees, the
greatest path from the time `0` to the time of least label along which the label decreases at
unit speed does not jump over the times of a subtree. Both the contour, labels and distances and
their reflection from right to left are covered.
-/

@[expose] public section

open MeasureTheory Set
open scoped unitInterval ENNReal

namespace BrownianMap

private abbrev Triple : Type := C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)

private instance standardBorelSpaceTriple : StandardBorelSpace Triple :=
  StandardBorelSpace.prod (α := C(I, ℝ)) (β := C(I, ℝ) × C(I × I, ℝ))

private lemma continuous_reflectPath : Continuous (reflectPath : C(I, ℝ) → C(I, ℝ)) := by
  convert ContinuousMap.continuous_precomp (X := I) (Y := I) (Z := ℝ)
    (⟨unitInterval.symm, unitInterval.continuous_symm⟩ : C(I, I)) using 1
  ext g t
  rfl

private lemma continuous_reflectDist :
    Continuous (reflectDist : C(I × I, ℝ) → C(I × I, ℝ)) := by
  let f : C(I × I, I × I) := ⟨fun x => (unitInterval.symm x.1, unitInterval.symm x.2), by fun_prop⟩
  convert ContinuousMap.continuous_precomp (X := I × I) (Y := I × I) (Z := ℝ) f using 1
  ext D x
  rfl

private lemma volume_symm_preimage {s : Set I} (hs : MeasurableSet s) :
    volume (unitInterval.symm ⁻¹' s) = volume s := by
  rw [← Measure.map_apply unitInterval.measurable_symm hs,
    unitInterval.measurePreserving_symm.map_eq]

private lemma lintegral_volume_reflectDist {D : C(I × I, ℝ)} {a : ℝ} :
    ∫⁻ s : I, volume {t : I | reflectDist D (s, t) ≤ a} ^ 11 ∂volume =
      ∫⁻ s : I, volume {t : I | D (s, t) ≤ a} ^ 11 ∂volume := by
  have hset : ∀ s : I, {t : I | reflectDist D (s, t) ≤ a} =
      unitInterval.symm ⁻¹' {t : I | D (unitInterval.symm s, t) ≤ a} := by
    intro s
    ext t
    simp [reflectDist]
  have hmeas : ∀ s : I, MeasurableSet {t : I | D (unitInterval.symm s, t) ≤ a} := by
    intro s
    exact (isClosed_Iic.preimage
      (by fun_prop : Continuous fun t : I => D (unitInterval.symm s, t))).measurableSet
  have hstep : ∀ s : I, volume {t : I | reflectDist D (s, t) ≤ a} =
      volume {t : I | D (unitInterval.symm s, t) ≤ a} := by
    intro s
    rw [hset s]
    exact volume_symm_preimage (hmeas s)
  simp_rw [hstep]
  let F : I → ℝ≥0∞ := fun s' => volume {t : I | D (s', t) ≤ a} ^ 11
  have hS : MeasurableSet {p : I × I | D p ≤ a} :=
    (isClosed_Iic.preimage D.continuous).measurableSet
  have hvolmeas : Measurable fun s' : I => volume {t : I | D (s', t) ≤ a} := by
    simpa [Set.preimage] using measurable_measure_prodMk_left hS
  have hFmeas : Measurable F := hvolmeas.pow_const 11
  exact unitInterval.measurePreserving_symm.lintegral_comp hFmeas

private lemma measurable_lintegral_ballVolume (a : ℝ) (p : ℕ) :
    Measurable fun D : C(I × I, ℝ) =>
      ∫⁻ s : I, volume {t : I | D (s, t) ≤ a} ^ p ∂volume := by
  have hc : Continuous fun y : (C(I × I, ℝ) × I) × I => y.1.1 (y.1.2, y.2) := by
    fun_prop
  have hS : MeasurableSet {y : (C(I × I, ℝ) × I) × I | y.1.1 (y.1.2, y.2) ≤ a} :=
    (isClosed_Iic.preimage hc).measurableSet
  have hm : Measurable fun y : C(I × I, ℝ) × I => volume {t : I | y.1 (y.2, t) ≤ a} :=
    measurable_measure_prodMk_left hS
  have hm2 : Measurable fun y : C(I × I, ℝ) × I =>
      volume {t : I | y.1 (y.2, t) ≤ a} ^ p := hm.pow_const p
  exact hm2.lintegral_prod_right

private lemma isClosed_setOf_isPseudoDist :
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

private lemma ae_isPseudoDist_proj {π' : ProbabilityMeasure Triple}
    (hπ' : IsScaledTripleLimit π') :
    ∀ᵐ p ∂((π' : Measure Triple).map (fun x : Triple => (x.2.1, x.2.2))),
      IsPseudoDist fun s t => p.2 (s, t) := by
  have hD : ∀ᵐ x ∂(π' : Measure Triple),
      IsPseudoDist fun s t => x.2.2 (s, t) := by
    filter_upwards [hπ'.ae_isLimitCode] with x hx
    exact hx.isPseudoDist
  have hms : MeasurableSet {p : C(I, ℝ) × C(I × I, ℝ) |
      IsPseudoDist fun s t => p.2 (s, t)} :=
    (isClosed_setOf_isPseudoDist.preimage continuous_snd).measurableSet
  have hproj : Measurable fun x : Triple => (x.2.1, x.2.2) := by fun_prop
  rw [ae_map_iff hproj.aemeasurable hms]
  filter_upwards [hD] with x hx
  exact hx

private lemma prod_volume_setOf_isNearRadial_le
    {μ : Measure (C(I, ℝ) × C(I × I, ℝ))} [IsProbabilityMeasure μ]
    (hD : ∀ᵐ x ∂μ, IsPseudoDist fun s t => x.2 (s, t)) {C : ℝ} (hC : 0 ≤ C)
    (hvol : ∀ a : ℝ, 0 < a →
      ∫⁻ x, ∫⁻ s, volume {t : I | x.2 (s, t) ≤ a} ^ 11 ∂volume ∂μ ≤
        ENNReal.ofReal (C * a ^ 42))
    {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 < ε) :
    (μ.prod (volume : Measure I))
        {y : (C(I, ℝ) × C(I × I, ℝ)) × I | IsNearRadial y.1.1 y.1.2 K ε y.2} ≤
      ENNReal.ofReal ((K / ε + 1) * (C * (8 * ε) ^ 42) ^ (1 / 12 : ℝ)) := by
  let S : Set ((C(I, ℝ) × C(I × I, ℝ)) × I) :=
    {y | IsNearRadial y.1.1 y.1.2 K ε y.2}
  have hSmeas : MeasurableSet S := measurableSet_setOf_isNearRadial K ε
  have h1 : (μ.prod (volume : Measure I)) S =
      ∫⁻ y, S.indicator (fun _ => (1 : ℝ≥0∞)) y ∂(μ.prod (volume : Measure I)) := by
    rw [lintegral_indicator hSmeas, setLIntegral_const]
    simp
  have h2 : ∫⁻ y, S.indicator (fun _ => (1 : ℝ≥0∞)) y ∂(μ.prod (volume : Measure I)) =
      ∫⁻ x, ∫⁻ u, S.indicator (fun _ => (1 : ℝ≥0∞)) (x, u) ∂volume ∂μ := by
    rw [MeasureTheory.lintegral_prod _ (measurable_const.indicator hSmeas).aemeasurable]
  have h3 : ∀ x : C(I, ℝ) × C(I × I, ℝ),
      ∫⁻ u : I, S.indicator (fun _ => (1 : ℝ≥0∞)) (x, u) ∂volume =
        volume {u : I | IsNearRadial x.1 x.2 K ε u} := by
    intro x
    have hpre : MeasurableSet {u : I | IsNearRadial x.1 x.2 K ε u} :=
      hSmeas.preimage (measurable_const.prodMk measurable_id)
    have hfun : (fun u : I => S.indicator (fun _ => (1 : ℝ≥0∞)) (x, u)) =
        ({u : I | IsNearRadial x.1 x.2 K ε u}.indicator (fun _ => (1 : ℝ≥0∞))) := by
      funext u
      by_cases hu : IsNearRadial x.1 x.2 K ε u <;> simp [S, Set.indicator, hu]
    rw [hfun, lintegral_indicator hpre, setLIntegral_const]
    simp
  rw [h1, h2]
  simp_rw [h3]
  exact lintegral_volume_isNearRadial_le hD hC hvol hK hε

private lemma ae_isPseudoDist_reflectImage
    {π' : ProbabilityMeasure Triple} (hπ' : IsScaledTripleLimit π') :
    ∀ᵐ p ∂((π' : Measure Triple).map (fun x : Triple =>
      (reflectPath x.2.1, reflectDist x.2.2))),
      IsPseudoDist fun s t => p.2 (s, t) := by
  have hD : ∀ᵐ x ∂(π' : Measure Triple),
      IsPseudoDist fun s t => x.2.2 (s, t) := by
    filter_upwards [hπ'.ae_isLimitCode] with x hx
    exact hx.isPseudoDist
  have hrefl : ∀ x : Triple, IsPseudoDist (fun s t => x.2.2 (s, t)) →
      IsPseudoDist (fun s t => reflectDist x.2.2 (s, t)) := by
    intro x hx
    refine ⟨fun s => ?_, fun s t => ?_, fun s t u => ?_⟩
    · simpa [reflectDist] using hx.self (unitInterval.symm s)
    · simpa [reflectDist] using hx.symm (unitInterval.symm s) (unitInterval.symm t)
    · simpa [reflectDist] using
        hx.triangle (unitInterval.symm s) (unitInterval.symm t) (unitInterval.symm u)
  have hproj_cont : Continuous fun x : Triple => (reflectPath x.2.1, reflectDist x.2.2) := by
    refine Continuous.prodMk ?_ ?_
    · exact continuous_reflectPath.comp (by fun_prop : Continuous fun x : Triple => x.2.1)
    · exact continuous_reflectDist.comp (by fun_prop : Continuous fun x : Triple => x.2.2)
  have hms : MeasurableSet {p : C(I, ℝ) × C(I × I, ℝ) |
      IsPseudoDist fun s t => p.2 (s, t)} :=
    (isClosed_setOf_isPseudoDist.preimage continuous_snd).measurableSet
  rw [ae_map_iff hproj_cont.measurable.aemeasurable hms]
  filter_upwards [hD] with x hx
  exact hrefl x hx

private lemma prod_volume_nearRadial_le
    {π' : ProbabilityMeasure Triple}
    (hD : ∀ᵐ p ∂((π' : Measure Triple).map (fun x : Triple => (x.2.1, x.2.2))),
      IsPseudoDist fun s t => p.2 (s, t))
    {C₂ : ℝ} (hC₂ : 0 ≤ C₂)
    (hvol : ∀ a : ℝ, 0 < a →
      ∫⁻ x : Triple, ∫⁻ s, volume {t : I | x.2.2 (s, t) ≤ a} ^ 11 ∂volume
        ∂(π' : Measure Triple) ≤ ENNReal.ofReal (C₂ * a ^ 42))
    {i : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ((π' : Measure Triple).prod (volume : Measure I))
        {y : Triple × I | IsNearRadial y.1.2.1 y.1.2.2 (i : ℝ) ε y.2} ≤
      ENNReal.ofReal (((i : ℝ) / ε + 1) * (C₂ * (8 * ε) ^ 42) ^ (1 / 12 : ℝ)) := by
  let proj : Triple → C(I, ℝ) × C(I × I, ℝ) := fun x => (x.2.1, x.2.2)
  have hproj_cont : Continuous proj := by
    refine Continuous.prodMk ?_ ?_ <;> fun_prop
  let μ : ProbabilityMeasure (C(I, ℝ) × C(I × I, ℝ)) := π'.map proj
  have hmap : (μ : Measure (C(I, ℝ) × C(I × I, ℝ))) =
      (π' : Measure Triple).map proj := ProbabilityMeasure.toMeasure_map _
  have hDμ : ∀ᵐ p ∂(μ : Measure (C(I, ℝ) × C(I × I, ℝ))),
      IsPseudoDist fun s t => p.2 (s, t) := by
    rw [hmap]
    exact hD
  have hvolμ : ∀ a : ℝ, 0 < a →
      ∫⁻ p : C(I, ℝ) × C(I × I, ℝ),
          ∫⁻ s, volume {t : I | p.2 (s, t) ≤ a} ^ 11 ∂volume ∂(μ : Measure _) ≤
        ENNReal.ofReal (C₂ * a ^ 42) := by
    intro a ha
    have hF : Measurable fun p : C(I, ℝ) × C(I × I, ℝ) =>
        ∫⁻ s, volume {t : I | p.2 (s, t) ≤ a} ^ 11 ∂volume :=
      (measurable_lintegral_ballVolume a 11).comp continuous_snd.measurable
    rw [hmap, lintegral_map hF hproj_cont.measurable]
    simpa [proj] using hvol a ha
  have hmain := prod_volume_setOf_isNearRadial_le hDμ hC₂ hvolμ
    (K := (i : ℝ)) (ε := ε) (by exact_mod_cast (Nat.zero_le i)) hε
  -- relate the set
  let T : Triple × I → (C(I, ℝ) × C(I × I, ℝ)) × I := Prod.map proj id
  have hTmeas : Measurable T := hproj_cont.measurable.prodMap measurable_id
  let A : Set (Triple × I) := {y | IsNearRadial y.1.2.1 y.1.2.2 (i : ℝ) ε y.2}
  let S : Set ((C(I, ℝ) × C(I × I, ℝ)) × I) :=
    {y | IsNearRadial y.1.1 y.1.2 (i : ℝ) ε y.2}
  have hSmeas : MeasurableSet S := measurableSet_setOf_isNearRadial (i : ℝ) ε
  have hApre : A = T ⁻¹' S := by
    ext y
    simp [A, S, T, proj]
  have hmap_prod : ((π' : Measure Triple).prod (volume : Measure I)).map T =
      (μ : Measure (C(I, ℝ) × C(I × I, ℝ))).prod (volume : Measure I) := by
    rw [hmap]
    conv_rhs => rw [← Measure.map_id (μ := (volume : Measure I))]
    rw [← Measure.map_prod_map (π' : Measure Triple) (volume : Measure I)
      hproj_cont.measurable measurable_id]
  have hEq : ((π' : Measure Triple).prod (volume : Measure I)) A =
      ((μ : Measure (C(I, ℝ) × C(I × I, ℝ))).prod (volume : Measure I)) S := by
    rw [hApre, ← Measure.map_apply hTmeas hSmeas, hmap_prod]
  rw [hEq]
  exact hmain

private lemma prod_volume_nearRadial_reflect_le
    {π' : ProbabilityMeasure Triple} (hπ' : IsScaledTripleLimit π')
    {C₂ : ℝ} (hC₂ : 0 ≤ C₂)
    (hvol : ∀ a : ℝ, 0 < a →
      ∫⁻ x : Triple, ∫⁻ s, volume {t : I | x.2.2 (s, t) ≤ a} ^ 11 ∂volume
        ∂(π' : Measure Triple) ≤ ENNReal.ofReal (C₂ * a ^ 42))
    {i : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ((π' : Measure Triple).prod (volume : Measure I))
        {y : Triple × I | IsNearRadial (reflectPath y.1.2.1) (reflectDist y.1.2.2)
          (i : ℝ) ε (unitInterval.symm y.2)} ≤
      ENNReal.ofReal (((i : ℝ) / ε + 1) * (C₂ * (8 * ε) ^ 42) ^ (1 / 12 : ℝ)) := by
  let refTriple : Triple → Triple := fun x =>
    (reflectPath x.1, reflectPath x.2.1, reflectDist x.2.2)
  have href_cont : Continuous refTriple := by
    refine Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)
    · exact continuous_reflectPath.comp (by fun_prop : Continuous fun x : Triple => x.1)
    · exact continuous_reflectPath.comp (by fun_prop : Continuous fun x : Triple => x.2.1)
    · exact continuous_reflectDist.comp (by fun_prop : Continuous fun x : Triple => x.2.2)
  let π'' : ProbabilityMeasure Triple := π'.map refTriple
  have hπ''map : (π'' : Measure Triple) = (π' : Measure Triple).map refTriple :=
    ProbabilityMeasure.toMeasure_map _
  -- hD for π''
  have hD'' : ∀ᵐ p ∂((π'' : Measure Triple).map (fun x : Triple => (x.2.1, x.2.2))),
      IsPseudoDist fun s t => p.2 (s, t) := by
    have hmap2 : (π'' : Measure Triple).map (fun x : Triple => (x.2.1, x.2.2)) =
        (π' : Measure Triple).map (fun x : Triple =>
          (reflectPath x.2.1, reflectDist x.2.2)) := by
      rw [hπ''map, Measure.map_map (by fun_prop) href_cont.measurable]
      rfl
    rw [hmap2]
    exact ae_isPseudoDist_reflectImage hπ'
  -- hvol for π''
  have hvol'' : ∀ a : ℝ, 0 < a →
      ∫⁻ x : Triple, ∫⁻ s, volume {t : I | x.2.2 (s, t) ≤ a} ^ 11 ∂volume
        ∂(π'' : Measure Triple) ≤ ENNReal.ofReal (C₂ * a ^ 42) := by
    intro a ha
    have hF : Measurable fun x : Triple =>
        ∫⁻ s, volume {t : I | x.2.2 (s, t) ≤ a} ^ 11 ∂volume :=
      (measurable_lintegral_ballVolume a 11).comp
        (continuous_snd.comp continuous_snd).measurable
    rw [hπ''map, lintegral_map hF href_cont.measurable]
    have hcongr : ∀ x : Triple,
        ∫⁻ s : I, volume {t : I | (refTriple x).2.2 (s, t) ≤ a} ^ 11 ∂volume =
        ∫⁻ s : I, volume {t : I | x.2.2 (s, t) ≤ a} ^ 11 ∂volume := by
      intro x
      simpa [refTriple] using lintegral_volume_reflectDist (D := x.2.2) (a := a)
    simp_rw [hcongr]
    exact hvol a ha
  have hmain := prod_volume_nearRadial_le hD'' hC₂ hvol'' (i := i) (ε := ε) hε
  -- relate sets
  let A : Set (Triple × I) := {y | IsNearRadial y.1.2.1 y.1.2.2 (i : ℝ) ε y.2}
  let T : Triple × I → Triple × I := Prod.map refTriple unitInterval.symm
  have hTmeas : Measurable T := href_cont.measurable.prodMap unitInterval.measurable_symm
  have hAref : {y : Triple × I | IsNearRadial (reflectPath y.1.2.1) (reflectDist y.1.2.2)
      (i : ℝ) ε (unitInterval.symm y.2)} = T ⁻¹' A := by
    ext y
    simp [A, T, refTriple]
  have hAmeas : MeasurableSet A := by
    have hc : Continuous fun y : Triple × I => ((y.1.2.1, y.1.2.2), y.2) := by fun_prop
    exact (measurableSet_setOf_isNearRadial (i : ℝ) ε).preimage hc.measurable
  have hmap_prod : ((π' : Measure Triple).prod (volume : Measure I)).map T =
      (π'' : Measure Triple).prod (volume : Measure I) := by
    rw [hπ''map]
    conv_rhs => rw [← unitInterval.measurePreserving_symm.map_eq]
    rw [← Measure.map_prod_map (π' : Measure Triple) (volume : Measure I)
      href_cont.measurable unitInterval.measurable_symm]
  have hEq : ((π' : Measure Triple).prod (volume : Measure I))
        {y : Triple × I | IsNearRadial (reflectPath y.1.2.1) (reflectDist y.1.2.2)
          (i : ℝ) ε (unitInterval.symm y.2)} =
      ((π'' : Measure Triple).prod (volume : Measure I)) A := by
    rw [hAref, ← Measure.map_apply hTmeas hAmeas, hmap_prod]
  rw [hEq]
  exact hmain

private abbrev RemovalState : Type :=
  ((C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)) × I × I) ×
    ((I × I × I) × ((C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)) × I))

private instance standardBorelSpaceRemovalState :
    StandardBorelSpace ((I × I × I) × (Triple × I)) :=
  StandardBorelSpace.prod

private lemma real_bound
    {C₁ C₂ ρ η : ℝ} {i : ℕ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hρ : 0 < ρ) (hη : 0 < η) (hi : 1 ≤ i)
    (hεle : (i : ℝ) * ρ ^ (9 / 40 : ℝ) ≤ 1) :
    (ρ * η)⁻¹ * (C₁ * Real.sqrt ρ) *
      (((i : ℝ) / ((i : ℝ) * ρ ^ (9 / 40 : ℝ)) + 1) *
        (C₂ * (8 * ((i : ℝ) * ρ ^ (9 / 40 : ℝ))) ^ 42) ^ (1 / 12 : ℝ))
    ≤ C₁ * C₂ ^ (1 / 12 : ℝ) * (8 : ℝ) ^ (7 / 2 : ℝ) * ((i : ℝ) + 1) *
        (i : ℝ) ^ (5 / 2 : ℝ) * η⁻¹ * ρ ^ (1 / 16 : ℝ) := by
  set ε : ℝ := (i : ℝ) * ρ ^ (9 / 40 : ℝ)
  have hi0 : (0 : ℝ) < (i : ℝ) := by
    have h1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
    linarith
  have hεpos : 0 < ε := mul_pos hi0 (Real.rpow_pos_of_pos hρ _)
  have hεle' : ε ≤ 1 := by simpa [ε] using hεle
  have hsecond : ((8 * ε) ^ 42) ^ (1 / 12 : ℝ) =
      (8 : ℝ) ^ (7 / 2 : ℝ) * ε ^ (7 / 2 : ℝ) := by
    rw [← Real.rpow_natCast (8 * ε) 42]
    rw [← Real.rpow_mul (by positivity) ((42 : ℕ) : ℝ) (1 / 12 : ℝ)]
    rw [show ((42 : ℕ) : ℝ) * (1 / 12 : ℝ) = 7 / 2 by norm_num]
    rw [Real.mul_rpow (by norm_num) hεpos.le]
  have h1 : (C₂ * (8 * ε) ^ 42) ^ (1 / 12 : ℝ) =
      C₂ ^ (1 / 12 : ℝ) * (8 : ℝ) ^ (7 / 2 : ℝ) * ε ^ (7 / 2 : ℝ) := by
    rw [Real.mul_rpow hC₂ (by positivity), hsecond]
    ring
  have h2 : ((i : ℝ) / ε + 1) * ε ^ (7 / 2 : ℝ) =
      ((i : ℝ) + ε) * ε ^ (5 / 2 : ℝ) := by
    have hdiv : ((i : ℝ) / ε + 1) = ((i : ℝ) + ε) / ε := by
      field_simp [ne_of_gt hεpos]
    rw [hdiv]
    have hmul : ε ^ (7 / 2 : ℝ) = ε ^ (5 / 2 : ℝ) * ε := by
      conv_lhs => rw [show (7 / 2 : ℝ) = 5 / 2 + 1 by norm_num]
      rw [Real.rpow_add hεpos, Real.rpow_one]
    rw [hmul]
    field_simp [ne_of_gt hεpos]
  have hK_eq : ((i : ℝ) / ε + 1) * (C₂ * (8 * ε) ^ 42) ^ (1 / 12 : ℝ)
      = (C₂ ^ (1 / 12 : ℝ) * (8 : ℝ) ^ (7 / 2 : ℝ)) *
          (((i : ℝ) + ε) * ε ^ (5 / 2 : ℝ)) := by
    rw [h1]
    calc ((i : ℝ) / ε + 1) * (C₂ ^ (1 / 12 : ℝ) * (8 : ℝ) ^ (7 / 2 : ℝ) * ε ^ (7 / 2 : ℝ))
        = (C₂ ^ (1 / 12 : ℝ) * (8 : ℝ) ^ (7 / 2 : ℝ)) *
            (((i : ℝ) / ε + 1) * ε ^ (7 / 2 : ℝ)) := by ring
      _ = (C₂ ^ (1 / 12 : ℝ) * (8 : ℝ) ^ (7 / 2 : ℝ)) *
            (((i : ℝ) + ε) * ε ^ (5 / 2 : ℝ)) := by rw [h2]
  have h4 : ε ^ (5 / 2 : ℝ) = (i : ℝ) ^ (5 / 2 : ℝ) * ρ ^ (9 / 16 : ℝ) := by
    rw [show ε = (i : ℝ) * ρ ^ (9 / 40 : ℝ) from rfl]
    rw [Real.mul_rpow hi0.le (Real.rpow_pos_of_pos hρ _).le]
    congr 1
    rw [← Real.rpow_mul hρ.le (9 / 40 : ℝ) (5 / 2 : ℝ)]
    congr 1
    norm_num
  have hsqrt : Real.sqrt ρ * ρ⁻¹ = ρ ^ (-1 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one ρ, ← Real.rpow_add hρ]
    congr 1
    norm_num
  have hrho_pow : ρ ^ (-1 / 2 : ℝ) * ρ ^ (9 / 16 : ℝ) = ρ ^ (1 / 16 : ℝ) := by
    rw [← Real.rpow_add hρ]
    congr 1
    norm_num
  calc (ρ * η)⁻¹ * (C₁ * Real.sqrt ρ) *
        (((i : ℝ) / ε + 1) * (C₂ * (8 * ε) ^ 42) ^ (1 / 12 : ℝ))
      = C₁ * η⁻¹ * (Real.sqrt ρ * ρ⁻¹) *
          (C₂ ^ (1 / 12 : ℝ) * (8 : ℝ) ^ (7 / 2 : ℝ)) *
          (((i : ℝ) + ε) * ε ^ (5 / 2 : ℝ)) := by
        rw [hK_eq]; field_simp [ne_of_gt hρ, ne_of_gt hη]
    _ = C₁ * η⁻¹ * ρ ^ (-1 / 2 : ℝ) *
          (C₂ ^ (1 / 12 : ℝ) * (8 : ℝ) ^ (7 / 2 : ℝ)) *
          (((i : ℝ) + ε) * ε ^ (5 / 2 : ℝ)) := by
        rw [hsqrt]
    _ = C₁ * η⁻¹ * (C₂ ^ (1 / 12 : ℝ) * (8 : ℝ) ^ (7 / 2 : ℝ)) *
          ((i : ℝ) + ε) * (ρ ^ (-1 / 2 : ℝ) * ε ^ (5 / 2 : ℝ)) := by ring
    _ = C₁ * η⁻¹ * (C₂ ^ (1 / 12 : ℝ) * (8 : ℝ) ^ (7 / 2 : ℝ)) *
          ((i : ℝ) + ε) *
          ((i : ℝ) ^ (5 / 2 : ℝ) * (ρ ^ (-1 / 2 : ℝ) * ρ ^ (9 / 16 : ℝ))) := by
        rw [h4]; ring
    _ = C₁ * η⁻¹ * (C₂ ^ (1 / 12 : ℝ) * (8 : ℝ) ^ (7 / 2 : ℝ)) *
          ((i : ℝ) + ε) * ((i : ℝ) ^ (5 / 2 : ℝ) * ρ ^ (1 / 16 : ℝ)) := by
        rw [hrho_pow]
    _ ≤ C₁ * η⁻¹ * (C₂ ^ (1 / 12 : ℝ) * (8 : ℝ) ^ (7 / 2 : ℝ)) *
          ((i : ℝ) + 1) * ((i : ℝ) ^ (5 / 2 : ℝ) * ρ ^ (1 / 16 : ℝ)) := by
        gcongr
    _ = C₁ * C₂ ^ (1 / 12 : ℝ) * (8 : ℝ) ^ (7 / 2 : ℝ) * ((i : ℝ) + 1) *
          (i : ℝ) ^ (5 / 2 : ℝ) * η⁻¹ * ρ ^ (1 / 16 : ℝ) := by ring

private lemma ae_notMem_bad_of_bound
    {π : ProbabilityMeasure Triple}
    {Q : ProbabilityMeasure RemovalState}
    (hQfst : (Q : Measure RemovalState).map Prod.fst =
      (π : Measure Triple).prod (volume : Measure (I × I)))
    (hQrem : ∀ᵐ w ∂(Q : Measure RemovalState),
      IsRemoval w.1.1.1 w.1.1.2.1 w.1.1.2.2 w.1.2.1 w.1.2.2
        w.2.1.1 w.2.1.2.1 w.2.1.2.2 w.2.2.1.2.1 w.2.2.1.2.2 w.2.2.2)
    {C₁ : ℝ}
    (hC₁ : ∀ ρ : ℝ, 0 < ρ →
      ∀ g : Triple × I → ℝ≥0∞, Measurable g → ∀ B : ℝ≥0∞,
        (∀ π' : ProbabilityMeasure Triple, IsScaledTripleLimit π' →
          ∫⁻ y, g y ∂((π' : Measure Triple).prod (volume : Measure I)) ≤ B) →
        ∫⁻ x in {x : RemovalState | |(x.1.2.1 : ℝ) - (x.2.1.2.2 : ℝ)| < ρ},
          g x.2.2 ∂(Q : Measure RemovalState) ≤
          ENNReal.ofReal (C₁ * Real.sqrt ρ) * B)
    {A : ℕ → ℝ → Set (Triple × I)}
    (hAmeas : ∀ i ε, 0 < ε → MeasurableSet (A i ε))
    {C₂ : ℝ} (hC₂ : 0 ≤ C₂)
    (hAbound : ∀ (π' : ProbabilityMeasure Triple), IsScaledTripleLimit π' →
      ∀ (i : ℕ), 1 ≤ i → ∀ ε : ℝ, 0 < ε →
        ((π' : Measure Triple).prod (volume : Measure I)) (A i ε) ≤
          ENNReal.ofReal (((i : ℝ) / ε + 1) *
            (C₂ * (8 * ε) ^ 42) ^ (1 / 12 : ℝ)))
    {i : ℕ} (hi : 1 ≤ i) (j : ℕ) :
    (π : Measure Triple) {x : Triple | ∀ ρ : ℝ, 0 < ρ → ρ < 1 / ((j : ℝ) + 1) →
      ∃ S : Set (I × I), MeasurableSet S ∧
        ENNReal.ofReal (ρ * (1 / ((j : ℝ) + 1))) ≤ volume S ∧
        ∀ k v : I, (k, v) ∈ S →
          ∀ (β₁ β₂ b : I) (z₀ : C(I, ℝ)) (D₀ : C(I × I, ℝ)) (u : I) (e₀ : C(I, ℝ)),
            IsRemoval x.1 x.2.1 x.2.2 k v β₁ β₂ b z₀ D₀ u →
            |(k : ℝ) - (b : ℝ)| < ρ ∧ ((e₀, z₀, D₀), u) ∈ A i ((i : ℝ) * ρ ^ (9 / 40 : ℝ))
    } = 0 := by
  classical
  let η : ℝ := 1 / ((j : ℝ) + 1)
  have hηpos : 0 < η := by
    dsimp [η]
    positivity
  let Bad : Set Triple := {x | ∀ ρ : ℝ, 0 < ρ → ρ < η →
      ∃ S : Set (I × I), MeasurableSet S ∧
        ENNReal.ofReal (ρ * η) ≤ volume S ∧
        ∀ k v : I, (k, v) ∈ S →
          ∀ (β₁ β₂ b : I) (z₀ : C(I, ℝ)) (D₀ : C(I × I, ℝ)) (u : I) (e₀ : C(I, ℝ)),
            IsRemoval x.1 x.2.1 x.2.2 k v β₁ β₂ b z₀ D₀ u →
            |(k : ℝ) - (b : ℝ)| < ρ ∧ ((e₀, z₀, D₀), u) ∈ A i ((i : ℝ) * ρ ^ (9 / 40 : ℝ))}
  change (π : Measure Triple) Bad = 0
  let C₁' : ℝ := max C₁ 0
  have hC₁'0 : 0 ≤ C₁' := le_max_right _ _
  let C₄ : ℝ := C₁' * C₂ ^ (1 / 12 : ℝ) * (8 : ℝ) ^ (7 / 2 : ℝ) * ((i : ℝ) + 1) *
    (i : ℝ) ^ (5 / 2 : ℝ) * η⁻¹
  have hC₄0 : 0 ≤ C₄ := by
    dsimp [C₄]
    have hi0 : (0 : ℝ) ≤ (i : ℝ) := by positivity
    have hCp : 0 ≤ C₂ ^ (1 / 12 : ℝ) := Real.rpow_nonneg hC₂ _
    have h8p : 0 ≤ (8 : ℝ) ^ (7 / 2 : ℝ) := Real.rpow_nonneg (by norm_num) _
    have hip : 0 ≤ (i : ℝ) ^ (5 / 2 : ℝ) := Real.rpow_nonneg hi0 _
    have hηinv : 0 ≤ η⁻¹ := le_of_lt (inv_pos.mpr hηpos)
    positivity
  have hnull : (Q : Measure RemovalState)
      {w | ¬ IsRemoval w.1.1.1 w.1.1.2.1 w.1.1.2.2 w.1.2.1 w.1.2.2
          w.2.1.1 w.2.1.2.1 w.2.1.2.2 w.2.2.1.2.1 w.2.2.1.2.2 w.2.2.2} = 0 :=
    MeasureTheory.ae_iff.mp hQrem
  obtain ⟨N, hNsub, hNmeas, hNnull⟩ := exists_measurable_superset_of_null hnull
  have key : ∀ ρ : ℝ, 0 < ρ → ρ < η →
      (i : ℝ) * ρ ^ (9 / 40 : ℝ) ≤ 1 →
      (π : Measure Triple) Bad ≤ ENNReal.ofReal (C₄ * ρ ^ (1 / 16 : ℝ)) := by
    intro ρ hρ0 hρη hεle
    let ε : ℝ := (i : ℝ) * ρ ^ (9 / 40 : ℝ)
    have hi0 : (0 : ℝ) < (i : ℝ) := by
      have h1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
      linarith
    have hεpos : 0 < ε := by
      dsimp [ε]
      exact mul_pos hi0 (Real.rpow_pos_of_pos hρ0 _)
    have hmeas_kb : Measurable fun w : RemovalState =>
        (w.1.2.1 : ℝ) - (w.2.1.2.2 : ℝ) :=
      (measurable_subtype_coe.comp
        (measurable_fst.comp (measurable_snd.comp measurable_fst))).sub
        (measurable_subtype_coe.comp
          (measurable_snd.comp (measurable_snd.comp
            (measurable_fst.comp measurable_snd))))
    have hSmeas' : MeasurableSet
        {w : RemovalState | |(w.1.2.1 : ℝ) - (w.2.1.2.2 : ℝ)| < ρ} := by
      have hset : {w : RemovalState | |(w.1.2.1 : ℝ) - (w.2.1.2.2 : ℝ)| < ρ} =
          (fun w : RemovalState => (w.1.2.1 : ℝ) - (w.2.1.2.2 : ℝ)) ⁻¹' Ioo (-ρ) ρ := by
        ext w
        simp [abs_lt]
      rw [hset]
      exact measurableSet_Ioo.preimage hmeas_kb
    let F : Set RemovalState :=
      {w | |(w.1.2.1 : ℝ) - (w.2.1.2.2 : ℝ)| < ρ ∧ w.2.2 ∈ A i ε}
    have hFmeas : MeasurableSet F := by
      have hApre : MeasurableSet {w : RemovalState | w.2.2 ∈ A i ε} :=
        (hAmeas i ε hεpos).preimage (measurable_snd.comp measurable_snd)
      change MeasurableSet ({w : RemovalState |
        |(w.1.2.1 : ℝ) - (w.2.1.2.2 : ℝ)| < ρ} ∩ {w : RemovalState | w.2.2 ∈ A i ε})
      exact hSmeas'.inter hApre
    let g : Triple × I → ℝ≥0∞ := (A i ε).indicator (fun _ => 1)
    have hgmeas : Measurable g := measurable_const.indicator (hAmeas i ε hεpos)
    let B : ℝ≥0∞ := ENNReal.ofReal (((i : ℝ) / ε + 1) * (C₂ * (8 * ε) ^ 42) ^ (1 / 12 : ℝ))
    have hBbound : ∀ π' : ProbabilityMeasure Triple, IsScaledTripleLimit π' →
        ∫⁻ y, g y ∂((π' : Measure Triple).prod (volume : Measure I)) ≤ B := by
      intro π' hπ'
      have h1 : ∫⁻ y, g y ∂((π' : Measure Triple).prod (volume : Measure I)) =
          ((π' : Measure Triple).prod (volume : Measure I)) (A i ε) := by
        dsimp [g]
        rw [lintegral_indicator (hAmeas i ε hεpos), setLIntegral_const]
        simp
      rw [h1]
      exact hAbound π' hπ' i hi ε hεpos
    have hQbound : ∫⁻ w in {w : RemovalState | |(w.1.2.1 : ℝ) - (w.2.1.2.2 : ℝ)| < ρ},
        g w.2.2 ∂(Q : Measure RemovalState) ≤
        ENNReal.ofReal (C₁ * Real.sqrt ρ) * B :=
      hC₁ ρ hρ0 g hgmeas B hBbound
    have hInt_eq : ∫⁻ w in {w : RemovalState | |(w.1.2.1 : ℝ) - (w.2.1.2.2 : ℝ)| < ρ},
        g w.2.2 ∂(Q : Measure RemovalState) = (Q : Measure RemovalState) F := by
      have hL : ∫⁻ w in {w : RemovalState | |(w.1.2.1 : ℝ) - (w.2.1.2.2 : ℝ)| < ρ},
          g w.2.2 ∂(Q : Measure RemovalState) =
          ∫⁻ w, {w : RemovalState | |(w.1.2.1 : ℝ) - (w.2.1.2.2 : ℝ)| < ρ}.indicator
            (fun w => g w.2.2) w ∂(Q : Measure RemovalState) :=
        (lintegral_indicator hSmeas' _).symm
      have hR : (Q : Measure RemovalState) F =
          ∫⁻ w, F.indicator (fun _ => (1 : ℝ≥0∞)) w ∂(Q : Measure RemovalState) := by
        rw [lintegral_indicator hFmeas, setLIntegral_const]
        simp
      rw [hL, hR]
      apply lintegral_congr
      intro w
      by_cases h1 : |(w.1.2.1 : ℝ) - (w.2.1.2.2 : ℝ)| < ρ
      · by_cases h2 : w.2.2 ∈ A i ε
        · have hwF : w ∈ F := ⟨h1, h2⟩
          simp [Set.indicator, g, hwF, h2, h1]
        · have hwF : w ∉ F := fun h => h2 h.2
          simp [Set.indicator, g, hwF, h2, h1]
      · have hwF : w ∉ F := fun h => h1 h.1
        simp [Set.indicator, g, hwF, h1]
    have hQF : (Q : Measure RemovalState) F ≤
        ENNReal.ofReal (C₁ * Real.sqrt ρ) * B := by
      rw [← hInt_eq]
      exact hQbound
    let κ := (Q : Measure RemovalState).condKernel
    let hfun : Triple × (I × I) → ℝ≥0∞ := fun y =>
      κ y (Prod.mk y ⁻¹' (F ∪ N))
    have hFUN : MeasurableSet (F ∪ N) := hFmeas.union hNmeas
    have hhfun : Measurable hfun := by
      have h := ProbabilityTheory.Kernel.measurable_kernel_prodMk_left
        (κ := (Q : Measure RemovalState).condKernel) hFUN
      simpa [hfun] using h
    let H : Triple → ℝ≥0∞ := fun x =>
      ∫⁻ p : I × I, hfun (x, p) ∂(volume : Measure (I × I))
    have hHmeas : Measurable H := by
      have h := hhfun.lintegral_prod_right' (ν := (volume : Measure (I × I)))
      simpa [H] using h
    have hQfus : ∫⁻ y : Triple × (I × I),
        hfun y ∂((π : Measure Triple).prod (volume : Measure (I × I))) =
        (Q : Measure RemovalState) (F ∪ N) := by
      have h := Measure.lintegral_condKernel_mem (ρ := (Q : Measure RemovalState)) hFUN
      have hfst : (Q : Measure RemovalState).fst =
          (π : Measure Triple).prod (volume : Measure (I × I)) := by
        simpa [Measure.fst] using hQfst
      rw [hfst] at h
      have hcongr : ∀ y : Triple × (I × I),
          hfun y = (Q : Measure RemovalState).condKernel y {r | (y, r) ∈ F ∪ N} := by
        intro y
        rfl
      simp_rw [hcongr]
      exact h
    have hTonelli : ∫⁻ y : Triple × (I × I),
        hfun y ∂((π : Measure Triple).prod (volume : Measure (I × I))) =
        ∫⁻ x : Triple, H x ∂(π : Measure Triple) := by
      rw [MeasureTheory.lintegral_prod hfun hhfun.aemeasurable]
    have hQFN : (Q : Measure RemovalState) (F ∪ N) = (Q : Measure RemovalState) F := by
      apply le_antisymm
      · refine (measure_union_le F N).trans ?_
        rw [hNnull, add_zero]
      · exact measure_mono (Set.subset_union_left)
    have hH_eq : ∫⁻ x : Triple, H x ∂(π : Measure Triple) =
        (Q : Measure RemovalState) F := by
      rw [← hTonelli, hQfus, hQFN]
    have hBad_sub : Bad ⊆ {x : Triple | ENNReal.ofReal (ρ * η) ≤ H x} := by
      intro x hx
      obtain ⟨S, hSmeas, hSvol, hSprop⟩ := hx ρ hρ0 hρη
      have hS_one : ∫⁻ p in S, (1 : ℝ≥0∞) ∂(volume : Measure (I × I)) = volume S := by
        rw [setLIntegral_const]
        simp
      have hfun_one : ∀ p ∈ S, hfun (x, p) = 1 := by
        intro p hp
        have hset : Prod.mk (x, p) ⁻¹' (F ∪ N) = Set.univ := by
          ext r
          simp only [Set.mem_preimage, Set.mem_univ, iff_true]
          by_cases hrN : ((x, p), r) ∈ N
          · exact Or.inr hrN
          · have hRem : IsRemoval x.1 x.2.1 x.2.2 p.1 p.2
                r.1.1 r.1.2.1 r.1.2.2 r.2.1.2.1 r.2.1.2.2 r.2.2 := by
              by_contra hnot
              exact hrN (hNsub hnot)
            have hp' := hSprop p.1 p.2 hp r.1.1 r.1.2.1 r.1.2.2
              r.2.1.2.1 r.2.1.2.2 r.2.2 r.2.1.1 hRem
            exact Or.inl hp'
        have hfunval : hfun (x, p) = 1 := by
          change (Q : Measure RemovalState).condKernel (x, p)
            (Prod.mk (x, p) ⁻¹' (F ∪ N)) = 1
          rw [hset]
          exact measure_univ
        exact hfunval
      have hle_int : volume S ≤ ∫⁻ p : I × I, hfun (x, p) ∂(volume : Measure (I × I)) := by
        calc volume S = ∫⁻ p in S, (1 : ℝ≥0∞) ∂(volume : Measure (I × I)) := hS_one.symm
          _ ≤ ∫⁻ p in S, hfun (x, p) ∂(volume : Measure (I × I)) := by
              apply setLIntegral_mono' hSmeas
              intro p hp
              rw [hfun_one p hp]
          _ ≤ ∫⁻ p : I × I, hfun (x, p) ∂(volume : Measure (I × I)) :=
              setLIntegral_le_lintegral _ _
      exact hSvol.trans hle_int
    have hmarkov : ENNReal.ofReal (ρ * η) *
        (π : Measure Triple) {x : Triple | ENNReal.ofReal (ρ * η) ≤ H x} ≤
        ∫⁻ x : Triple, H x ∂(π : Measure Triple) :=
      mul_meas_ge_le_lintegral (μ := (π : Measure Triple)) hHmeas
        (ENNReal.ofReal (ρ * η))
    have hpi_sub : ENNReal.ofReal (ρ * η) * (π : Measure Triple) Bad ≤
        ENNReal.ofReal (C₁ * Real.sqrt ρ) * B := by
      calc ENNReal.ofReal (ρ * η) * (π : Measure Triple) Bad
          ≤ ENNReal.ofReal (ρ * η) *
              (π : Measure Triple) {x : Triple | ENNReal.ofReal (ρ * η) ≤ H x} := by
            gcongr
        _ ≤ ∫⁻ x : Triple, H x ∂(π : Measure Triple) := hmarkov
        _ = (Q : Measure RemovalState) F := hH_eq
        _ ≤ ENNReal.ofReal (C₁ * Real.sqrt ρ) * B := hQF
    have hρη_pos : 0 < ρ * η := mul_pos hρ0 hηpos
    have hne0 : ENNReal.ofReal (ρ * η) ≠ 0 :=
      ne_of_gt (ENNReal.ofReal_pos.mpr hρη_pos)
    have hnetop : ENNReal.ofReal (ρ * η) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hdiv : (π : Measure Triple) Bad ≤ (ENNReal.ofReal (ρ * η))⁻¹ *
        (ENNReal.ofReal (C₁ * Real.sqrt ρ) * B) := by
      refine (ENNReal.mul_le_mul_iff_right (a := ENNReal.ofReal (ρ * η)) hne0 hnetop).mp ?_
      calc ENNReal.ofReal (ρ * η) * (π : Measure Triple) Bad
          ≤ ENNReal.ofReal (C₁ * Real.sqrt ρ) * B := hpi_sub
        _ = ENNReal.ofReal (ρ * η) *
            ((ENNReal.ofReal (ρ * η))⁻¹ *
              (ENNReal.ofReal (C₁ * Real.sqrt ρ) * B)) := by
            rw [← mul_assoc, ENNReal.mul_inv_cancel hne0 hnetop, one_mul]
    have hmono : ENNReal.ofReal (C₁ * Real.sqrt ρ) ≤
        ENNReal.ofReal (C₁' * Real.sqrt ρ) := by
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg ρ)
    have hdiv' : (π : Measure Triple) Bad ≤ ENNReal.ofReal ((ρ * η)⁻¹ * (C₁' * Real.sqrt ρ) *
        (((i : ℝ) / ε + 1) * (C₂ * (8 * ε) ^ 42) ^ (1 / 12 : ℝ))) := by
      refine hdiv.trans ?_
      have h1 : (ENNReal.ofReal (ρ * η))⁻¹ *
          (ENNReal.ofReal (C₁ * Real.sqrt ρ) * B) ≤
          (ENNReal.ofReal (ρ * η))⁻¹ * (ENNReal.ofReal (C₁' * Real.sqrt ρ) * B) := by
        gcongr
      refine h1.trans (le_of_eq ?_)
      have hnonneg1 : 0 ≤ (ρ * η)⁻¹ := inv_nonneg.mpr hρη_pos.le
      have hnonneg2 : 0 ≤ C₁' * Real.sqrt ρ := mul_nonneg hC₁'0 (Real.sqrt_nonneg ρ)
      dsimp [B]
      rw [← ENNReal.ofReal_mul hnonneg2]
      rw [← ENNReal.ofReal_inv_of_pos hρη_pos]
      rw [← ENNReal.ofReal_mul hnonneg1]
      congr 1
      ring
    have hreal : (ρ * η)⁻¹ * (C₁' * Real.sqrt ρ) *
        (((i : ℝ) / ε + 1) * (C₂ * (8 * ε) ^ 42) ^ (1 / 12 : ℝ)) ≤
        C₄ * ρ ^ (1 / 16 : ℝ) := by
      have h := real_bound (C₁ := C₁') (C₂ := C₂) (ρ := ρ) (η := η) (i := i)
        hC₁'0 hC₂ hρ0 hηpos hi hεle
      simpa [ε, C₄, mul_assoc] using h
    exact hdiv'.trans (ENNReal.ofReal_le_ofReal hreal)
  have hzero : (π : Measure Triple) Bad ≤ 0 := by
    refine ENNReal.le_of_forall_pos_le_add (b := 0) fun δ hδ _ => ?_
    have hδpos : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ
    let b : ℝ := (δ : ℝ) / (C₄ + 1)
    have hbpos : 0 < b := by
      dsimp [b]
      have : (0 : ℝ) < C₄ + 1 := by linarith
      positivity
    let ρ : ℝ := min (min (η / 2) (1 / 2)) (min (b ^ 16) ((1 / (i : ℝ)) ^ 40))
    have hρpos : 0 < ρ := by
      dsimp [ρ]
      have hη2 : 0 < η / 2 := by linarith
      have h12 : (0 : ℝ) < 1 / 2 := by norm_num
      have hb16 : 0 < b ^ 16 := by positivity
      have hi40 : 0 < (1 / (i : ℝ)) ^ 40 := by
        have hi0' : (0 : ℝ) < (i : ℝ) := by
          have h1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
          linarith
        positivity
      exact lt_min (lt_min hη2 h12) (lt_min hb16 hi40)
    have hρη : ρ < η := by
      have h1 : ρ ≤ η / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
      linarith
    have hρ40 : ρ ≤ (1 / (i : ℝ)) ^ 40 :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    have hρb : ρ ≤ b ^ 16 :=
      le_trans (min_le_right _ _) (min_le_left _ _)
    have hi0 : (0 : ℝ) < (i : ℝ) := by
      have h1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
      linarith
    have hqpos : 0 < (1 : ℝ) / (i : ℝ) := by positivity
    have hqle1 : (1 : ℝ) / (i : ℝ) ≤ 1 := by
      rw [div_le_one hi0]
      exact_mod_cast hi
    have hεle : (i : ℝ) * ρ ^ (9 / 40 : ℝ) ≤ 1 := by
      have hpow : ρ ^ (9 / 40 : ℝ) ≤ (1 : ℝ) / (i : ℝ) := by
        calc ρ ^ (9 / 40 : ℝ) ≤ ((1 / (i : ℝ)) ^ 40) ^ (9 / 40 : ℝ) :=
              Real.rpow_le_rpow hρpos.le hρ40 (by norm_num)
          _ = ((1 / (i : ℝ)) ^ (9 : ℝ)) := by
              rw [← Real.rpow_natCast (1 / (i : ℝ)) 40,
                ← Real.rpow_mul hqpos.le ((40 : ℕ) : ℝ) (9 / 40 : ℝ)]
              norm_num
          _ ≤ (1 : ℝ) / (i : ℝ) := by
              have h := Real.rpow_le_rpow_of_exponent_ge hqpos hqle1
                (by norm_num : (1 : ℝ) ≤ ((9 : ℕ) : ℝ))
              simpa [Real.rpow_one] using h
      calc (i : ℝ) * ρ ^ (9 / 40 : ℝ) ≤ (i : ℝ) * (1 / (i : ℝ)) :=
            mul_le_mul_of_nonneg_left hpow hi0.le
        _ = 1 := by field_simp [ne_of_gt hi0]
    have hboundδ : C₄ * ρ ^ (1 / 16 : ℝ) ≤ (δ : ℝ) := by
      have hpow : ρ ^ (1 / 16 : ℝ) ≤ b := by
        calc ρ ^ (1 / 16 : ℝ) ≤ (b ^ 16) ^ (1 / 16 : ℝ) :=
              Real.rpow_le_rpow hρpos.le hρb (by norm_num)
          _ = b := by
              rw [← Real.rpow_natCast b 16,
                ← Real.rpow_mul hbpos.le ((16 : ℕ) : ℝ) (1 / 16 : ℝ)]
              norm_num
      calc C₄ * ρ ^ (1 / 16 : ℝ) ≤ C₄ * b := mul_le_mul_of_nonneg_left hpow hC₄0
        _ = C₄ * (δ : ℝ) / (C₄ + 1) := by dsimp [b]; ring
        _ ≤ (δ : ℝ) := by
            have hC4le : C₄ ≤ C₄ + 1 := by linarith
            rw [div_le_iff₀ (by linarith : (0 : ℝ) < C₄ + 1)]
            nlinarith [hδpos]
    have hkey := key ρ hρpos hρη hεle
    have hle : (π : Measure Triple) Bad ≤ ENNReal.ofReal (δ : ℝ) :=
      hkey.trans (ENNReal.ofReal_le_ofReal hboundδ)
    simpa using hle
  exact le_antisymm hzero zero_le

private lemma isNearRadial_succ_of_zero {z : C(I, ℝ)} {D : C(I × I, ℝ)} {u : I}
    {ε : ℝ} (h : IsNearRadial z D 0 0 u) (hε : 0 ≤ ε) :
    IsNearRadial z D 1 ε u := by
  rcases h with ⟨j, -, ⟨y, hy, hzy⟩, hdist⟩
  refine ⟨0, by norm_num, ⟨y, hy, ?_⟩, ?_⟩
  · have h0 : -((j : ℝ) * 0) = 0 := by ring
    rw [h0] at hzy
    simpa using hzy
  · have h0 : (j : ℝ) * 0 = 0 := by ring
    rw [h0] at hdist
    have hzero : ((0 : ℕ) : ℝ) * ε = 0 := by ring
    rw [hzero]
    linarith [hdist, hε]

private lemma isNearRadial_max_one {z : C(I, ℝ)} {D : C(I × I, ℝ)} {u : I}
    {ρ : ℝ} {i : ℕ} (hρ : 0 ≤ ρ)
    (h : IsNearRadial z D (i : ℝ) ((i : ℝ) * ρ ^ (9 / 40 : ℝ)) u) :
    IsNearRadial z D ((max i 1 : ℕ) : ℝ) (((max i 1 : ℕ) : ℝ) * ρ ^ (9 / 40 : ℝ)) u := by
  by_cases hi : i = 0
  · subst hi
    have h0 : IsNearRadial z D 0 0 u := by simpa using h
    have hε : 0 ≤ ρ ^ (9 / 40 : ℝ) := Real.rpow_nonneg hρ _
    have h1 := isNearRadial_succ_of_zero h0 hε
    simpa using h1
  · have hi1 : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr hi
    have hmax : max i 1 = i := max_eq_left hi1
    simpa [hmax] using h

/-- **The extremal geodesic makes no jump over a subtree.** Almost surely, in a limit of the
rescaled contour, labels and distances of uniform trees, the greatest path from the time `0` to
the time of least label along which the label decreases at unit speed does not jump over the times
of a subtree. -/
theorem IsScaledTripleLimit.ae_not_isRadialJump
    {π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))}
    (h : IsScaledTripleLimit π) :
    ∀ᵐ x ∂(π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))),
      ∀ (a₁ a₂ m : I) (ω : ℝ → I), ¬ IsRadialJump x.1 x.2.1 x.2.2 a₁ a₂ m ω := by
  obtain ⟨Q, hQfst, hQrem, C₁, hC₁⟩ := h.exists_isRemoval
  obtain ⟨C₂, hC₂pos, hC₂le⟩ := exists_lintegral_volume_ball_le 11 (by norm_num)
  have hC₂0 : 0 ≤ C₂ := hC₂pos.le
  have hhvol : ∀ (π' : ProbabilityMeasure Triple), IsScaledTripleLimit π' → ∀ a : ℝ, 0 < a →
      ∫⁻ x : Triple, ∫⁻ s, volume {t : I | x.2.2 (s, t) ≤ a} ^ 11 ∂volume
        ∂(π' : Measure Triple) ≤ ENNReal.ofReal (C₂ * a ^ 42) := by
    intro π' hπ' a ha
    simpa using hC₂le π' hπ' a ha
  let A : ℕ → ℝ → Set (Triple × I) := fun i ε =>
    {y | IsNearRadial y.1.2.1 y.1.2.2 (i : ℝ) ε y.2}
  have hAmeas : ∀ i ε, 0 < ε → MeasurableSet (A i ε) := by
    intro i ε _
    have hc : Continuous fun y : Triple × I => ((y.1.2.1, y.1.2.2), y.2) := by fun_prop
    exact (measurableSet_setOf_isNearRadial (i : ℝ) ε).preimage hc.measurable
  have hAbound : ∀ (π' : ProbabilityMeasure Triple), IsScaledTripleLimit π' →
      ∀ (i : ℕ), 1 ≤ i → ∀ ε : ℝ, 0 < ε →
        ((π' : Measure Triple).prod (volume : Measure I)) (A i ε) ≤
          ENNReal.ofReal (((i : ℝ) / ε + 1) * (C₂ * (8 * ε) ^ 42) ^ (1 / 12 : ℝ)) := by
    intro π' hπ' i hi ε hε
    have hD := ae_isPseudoDist_proj hπ'
    exact prod_volume_nearRadial_le hD hC₂0 (hhvol π' hπ') (i := i) (ε := ε) hε
  let BadSet : ℕ → ℕ → Set Triple := fun i j =>
    {x | ∀ ρ : ℝ, 0 < ρ → ρ < 1 / ((j : ℝ) + 1) →
      ∃ S : Set (I × I), MeasurableSet S ∧
        ENNReal.ofReal (ρ * (1 / ((j : ℝ) + 1))) ≤ volume S ∧
        ∀ k v : I, (k, v) ∈ S →
          ∀ (β₁ β₂ b : I) (z₀ : C(I, ℝ)) (D₀ : C(I × I, ℝ)) (u : I) (e₀ : C(I, ℝ)),
            IsRemoval x.1 x.2.1 x.2.2 k v β₁ β₂ b z₀ D₀ u →
            |(k : ℝ) - (b : ℝ)| < ρ ∧ ((e₀, z₀, D₀), u) ∈ A i ((i : ℝ) * ρ ^ (9 / 40 : ℝ))}
  have hBadNull : ∀ i j : ℕ, (π : Measure Triple) (BadSet (i + 1) j) = 0 := by
    intro i j
    exact ae_notMem_bad_of_bound hQfst hQrem hC₁ hAmeas hC₂0 hAbound
      (Nat.succ_le_succ (Nat.zero_le i)) j
  let BadAll : Set Triple := ⋃ i : ℕ, ⋃ j : ℕ, BadSet (i + 1) j
  have hBadAllNull : (π : Measure Triple) BadAll = 0 := by
    apply measure_iUnion_null
    intro i
    apply measure_iUnion_null
    intro j
    exact hBadNull i j
  have hnotBad : ∀ᵐ x ∂(π : Measure Triple), x ∉ BadAll := by
    rw [MeasureTheory.ae_iff]
    simpa using hBadAllNull
  filter_upwards [h.ae_isLimitCode,
    h.ae_exists_dist_le_rpow (α := 9 / 40) (by norm_num) (by norm_num), hnotBad]
    with x hlim hmod hxall
  intro a₁ a₂ m ω hω
  obtain ⟨K, hK⟩ := hmod
  have hα0 : (0 : ℝ) < 9 / 40 := by norm_num
  obtain ⟨i, ρ₀, hρ₀pos, hρ₀⟩ :=
    hlim.exists_forall_isNearRadial (K := K) (α := 9 / 40) hα0 hK hω
  have ha₁ne : a₁ ≠ 0 := by
    intro h0
    have hneg : x.2.1 a₁ < 0 := hω.label_neg
    rw [h0, hlim.label_zero] at hneg
    exact lt_irrefl 0 hneg
  have ha₁ne' : (a₁ : ℝ) ≠ 0 := by
    intro h0
    apply ha₁ne
    apply Subtype.ext
    simpa using h0
  have ha₁pos : 0 < (a₁ : ℝ) :=
    lt_of_le_of_ne a₁.2.1 (Ne.symm ha₁ne')
  have ha₂a₁_pos : 0 < (a₂ : ℝ) - (a₁ : ℝ) := by
    have h0 : (a₁ : ℝ) < (a₂ : ℝ) := by exact_mod_cast hω.lt
    linarith
  let δ₀ : ℝ := min ρ₀ (min (a₁ : ℝ) ((a₂ : ℝ) - (a₁ : ℝ)))
  have hδ₀pos : 0 < δ₀ := by
    dsimp [δ₀]
    exact lt_min hρ₀pos (lt_min ha₁pos ha₂a₁_pos)
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (K := ℝ) hδ₀pos
  let i' : ℕ := max i 1
  have hi' : 1 ≤ i' := Nat.le_max_right i 1
  have hxBad : x ∈ BadSet i' j := by
    intro ρ hρpos hρη
    have hη : 1 / ((j : ℝ) + 1) ≤ δ₀ := le_of_lt hj
    have hρ_lt_ρ₀ : ρ < ρ₀ :=
      hρη.trans_le (hη.trans (min_le_left _ _))
    have hρ_lt_a₁ : ρ < (a₁ : ℝ) :=
      hρη.trans_le (hη.trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hρ_lt_Δ : ρ < (a₂ : ℝ) - (a₁ : ℝ) :=
      hρη.trans_le (hη.trans ((min_le_right _ _).trans (min_le_right _ _)))
    let lo : I := ⟨(a₁ : ℝ) - ρ, ⟨by linarith, by
      have : (a₁ : ℝ) - ρ < (a₁ : ℝ) := by linarith
      exact le_of_lt (this.trans_le a₁.2.2)⟩⟩
    let S : Set (I × I) := Ioo lo a₁ ×ˢ Ioo a₁ a₂
    refine ⟨S, ?_, ?_, ?_⟩
    · exact measurableSet_Ioo.prod measurableSet_Ioo
    · have hvol1 : volume (Ioo lo a₁) = ENNReal.ofReal ρ := by
        rw [unitInterval.volume_Ioo]
        congr 1
        dsimp [lo]
        ring
      have hvol2 : volume (Ioo a₁ a₂) = ENNReal.ofReal ((a₂ : ℝ) - (a₁ : ℝ)) :=
        unitInterval.volume_Ioo a₁ a₂
      have hvol : volume S = ENNReal.ofReal (ρ * ((a₂ : ℝ) - (a₁ : ℝ))) := by
        change (volume.prod volume) (Ioo lo a₁ ×ˢ Ioo a₁ a₂) = _
        rw [Measure.prod_prod, hvol1, hvol2, ← ENNReal.ofReal_mul hρpos.le]
      rw [hvol]
      apply ENNReal.ofReal_le_ofReal
      refine mul_le_mul_of_nonneg_left ?_ hρpos.le
      exact hη.trans ((min_le_right _ _).trans (min_le_right _ _))
    · intro k v hkv β₁ β₂ b z₀ D₀ u e₀ hRem
      have hk_mem : k ∈ Ioo lo a₁ := hkv.1
      have hv_mem : v ∈ Ioo a₁ a₂ := hkv.2
      have hk_lo : (a₁ : ℝ) - ρ < (k : ℝ) := by
        have h : (lo : ℝ) < (k : ℝ) := hk_mem.1
        simpa [lo] using h
      have hk_lt : k < a₁ := hk_mem.2
      have hv_gt : a₁ < v := hv_mem.1
      have hv_lt : v < a₂ := hv_mem.2
      have hres := hρ₀ ρ hρpos hρ_lt_ρ₀ k v hk_lo hk_lt hv_gt hv_lt
        β₁ β₂ b z₀ D₀ u hRem
      refine ⟨hres.1, ?_⟩
      have hnear' := isNearRadial_max_one hρpos.le hres.2
      simpa [A, i'] using hnear'
  have hxall' : x ∈ BadAll := by
    rw [Set.mem_iUnion]
    refine ⟨i' - 1, ?_⟩
    rw [Set.mem_iUnion]
    refine ⟨j, ?_⟩
    rwa [Nat.sub_add_cancel hi']
  exact hxall hxall'

private lemma modulus_reflect {D : C(I × I, ℝ)} {K α : ℝ}
    (h : ∀ s t : I, D (s, t) ≤ K * |(s : ℝ) - t| ^ α) :
    ∀ s t : I, reflectDist D (s, t) ≤ K * |(s : ℝ) - t| ^ α := by
  intro s t
  have hst := h (unitInterval.symm s) (unitInterval.symm t)
  have hdist : |(unitInterval.symm s : ℝ) - (unitInterval.symm t : ℝ)| =
      |(s : ℝ) - (t : ℝ)| := by
    rw [unitInterval.coe_symm_eq, unitInterval.coe_symm_eq]
    rw [show (1 - (s : ℝ)) - (1 - (t : ℝ)) = (t : ℝ) - (s : ℝ) by ring, abs_sub_comm]
  calc reflectDist D (s, t) = D (unitInterval.symm s, unitInterval.symm t) := rfl
    _ ≤ K * |(unitInterval.symm s : ℝ) - (unitInterval.symm t : ℝ)| ^ α := hst
    _ = K * |(s : ℝ) - (t : ℝ)| ^ α := by rw [hdist]

private lemma abs_coe_symm_sub {k b : I} :
    |(unitInterval.symm k : ℝ) - (unitInterval.symm b : ℝ)| = |(k : ℝ) - (b : ℝ)| := by
  rw [unitInterval.coe_symm_eq, unitInterval.coe_symm_eq]
  have : (1 - (k : ℝ)) - (1 - (b : ℝ)) = -((k : ℝ) - (b : ℝ)) := by ring
  rw [this, abs_neg]

/-- The same statement for the contour, the labels and the distances read from right to left. -/
theorem IsScaledTripleLimit.ae_not_isRadialJump_reflect
    {π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))}
    (h : IsScaledTripleLimit π) :
    ∀ᵐ x ∂(π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))),
      ∀ (a₁ a₂ m : I) (ω : ℝ → I),
        ¬ IsRadialJump (reflectPath x.1) (reflectPath x.2.1) (reflectDist x.2.2) a₁ a₂ m ω := by
  obtain ⟨Q, hQfst, hQrem, C₁, hC₁⟩ := h.exists_isRemoval
  obtain ⟨C₂, hC₂pos, hC₂le⟩ := exists_lintegral_volume_ball_le 11 (by norm_num)
  have hC₂0 : 0 ≤ C₂ := hC₂pos.le
  have hhvol : ∀ (π' : ProbabilityMeasure Triple), IsScaledTripleLimit π' → ∀ a : ℝ, 0 < a →
      ∫⁻ x : Triple, ∫⁻ s, volume {t : I | x.2.2 (s, t) ≤ a} ^ 11 ∂volume
        ∂(π' : Measure Triple) ≤ ENNReal.ofReal (C₂ * a ^ 42) := by
    intro π' hπ' a ha
    simpa using hC₂le π' hπ' a ha
  let A : ℕ → ℝ → Set (Triple × I) := fun i ε =>
    {y | IsNearRadial (reflectPath y.1.2.1) (reflectDist y.1.2.2) (i : ℝ) ε
      (unitInterval.symm y.2)}
  have hAmeas : ∀ i ε, 0 < ε → MeasurableSet (A i ε) := by
    intro i ε _
    have hc : Continuous fun y : Triple × I =>
        ((reflectPath y.1.2.1, reflectDist y.1.2.2), unitInterval.symm y.2) := by
      refine Continuous.prodMk ?_ ?_
      · refine Continuous.prodMk ?_ ?_
        · exact continuous_reflectPath.comp
            (by fun_prop : Continuous fun y : Triple × I => y.1.2.1)
        · exact continuous_reflectDist.comp
            (by fun_prop : Continuous fun y : Triple × I => y.1.2.2)
      · exact unitInterval.continuous_symm.comp continuous_snd
    exact (measurableSet_setOf_isNearRadial (i : ℝ) ε).preimage hc.measurable
  have hAbound : ∀ (π' : ProbabilityMeasure Triple), IsScaledTripleLimit π' →
      ∀ (i : ℕ), 1 ≤ i → ∀ ε : ℝ, 0 < ε →
        ((π' : Measure Triple).prod (volume : Measure I)) (A i ε) ≤
          ENNReal.ofReal (((i : ℝ) / ε + 1) * (C₂ * (8 * ε) ^ 42) ^ (1 / 12 : ℝ)) := by
    intro π' hπ' i hi ε hε
    exact prod_volume_nearRadial_reflect_le hπ' hC₂0 (hhvol π' hπ') (i := i) (ε := ε) hε
  let BadSet : ℕ → ℕ → Set Triple := fun i j =>
    {x | ∀ ρ : ℝ, 0 < ρ → ρ < 1 / ((j : ℝ) + 1) →
      ∃ S : Set (I × I), MeasurableSet S ∧
        ENNReal.ofReal (ρ * (1 / ((j : ℝ) + 1))) ≤ volume S ∧
        ∀ k v : I, (k, v) ∈ S →
          ∀ (β₁ β₂ b : I) (z₀ : C(I, ℝ)) (D₀ : C(I × I, ℝ)) (u : I) (e₀ : C(I, ℝ)),
            IsRemoval x.1 x.2.1 x.2.2 k v β₁ β₂ b z₀ D₀ u →
            |(k : ℝ) - (b : ℝ)| < ρ ∧ ((e₀, z₀, D₀), u) ∈ A i ((i : ℝ) * ρ ^ (9 / 40 : ℝ))}
  have hBadNull : ∀ i j : ℕ, (π : Measure Triple) (BadSet (i + 1) j) = 0 := by
    intro i j
    exact ae_notMem_bad_of_bound hQfst hQrem hC₁ hAmeas hC₂0 hAbound
      (Nat.succ_le_succ (Nat.zero_le i)) j
  let BadAll : Set Triple := ⋃ i : ℕ, ⋃ j : ℕ, BadSet (i + 1) j
  have hBadAllNull : (π : Measure Triple) BadAll = 0 := by
    apply measure_iUnion_null
    intro i
    apply measure_iUnion_null
    intro j
    exact hBadNull i j
  have hnotBad : ∀ᵐ x ∂(π : Measure Triple), x ∉ BadAll := by
    rw [MeasureTheory.ae_iff]
    simpa using hBadAllNull
  filter_upwards [h.ae_isLimitCode,
    h.ae_exists_dist_le_rpow (α := 9 / 40) (by norm_num) (by norm_num), hnotBad]
    with x hlim hmod hxall
  intro a₁ a₂ m ω hω
  have hlim_ref := hlim.reflect
  obtain ⟨K, hK⟩ := hmod
  have hK_ref := modulus_reflect hK
  have hα0 : (0 : ℝ) < 9 / 40 := by norm_num
  obtain ⟨i, ρ₀, hρ₀pos, hρ₀⟩ :=
    hlim_ref.exists_forall_isNearRadial (K := K) (α := 9 / 40) hα0 hK_ref hω
  have ha₁ne : a₁ ≠ 0 := by
    intro h0
    have hneg : (reflectPath x.2.1) a₁ < 0 := hω.label_neg
    rw [h0, hlim_ref.label_zero] at hneg
    exact lt_irrefl 0 hneg
  have ha₁ne' : (a₁ : ℝ) ≠ 0 := by
    intro h0
    apply ha₁ne
    apply Subtype.ext
    simpa using h0
  have ha₁pos : 0 < (a₁ : ℝ) :=
    lt_of_le_of_ne a₁.2.1 (Ne.symm ha₁ne')
  have ha₂a₁_pos : 0 < (a₂ : ℝ) - (a₁ : ℝ) := by
    have h0 : (a₁ : ℝ) < (a₂ : ℝ) := by exact_mod_cast hω.lt
    linarith
  let δ₀ : ℝ := min ρ₀ (min (a₁ : ℝ) ((a₂ : ℝ) - (a₁ : ℝ)))
  have hδ₀pos : 0 < δ₀ := by
    dsimp [δ₀]
    exact lt_min hρ₀pos (lt_min ha₁pos ha₂a₁_pos)
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (K := ℝ) hδ₀pos
  let i' : ℕ := max i 1
  have hi' : 1 ≤ i' := Nat.le_max_right i 1
  have hxBad : x ∈ BadSet i' j := by
    intro ρ hρpos hρη
    have hη : 1 / ((j : ℝ) + 1) ≤ δ₀ := le_of_lt hj
    have hρ_lt_ρ₀ : ρ < ρ₀ :=
      hρη.trans_le (hη.trans (min_le_left _ _))
    have hρ_lt_a₁ : ρ < (a₁ : ℝ) :=
      hρη.trans_le (hη.trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hρ_lt_Δ : ρ < (a₂ : ℝ) - (a₁ : ℝ) :=
      hρη.trans_le (hη.trans ((min_le_right _ _).trans (min_le_right _ _)))
    -- S in the original times whose reflection is (a₁ - ρ, a₁) × (a₁, a₂)
    let lo₁ : I := ⟨1 - (a₁ : ℝ), ⟨by linarith [a₁.2.2], by linarith [ha₁pos]⟩⟩
    let hi₁ : I := ⟨1 - (a₁ : ℝ) + ρ, ⟨by
      have h1 : (0 : ℝ) ≤ 1 - (a₁ : ℝ) := by linarith [a₁.2.2]
      linarith, by linarith [hρ_lt_a₁]⟩⟩
    let lo₂ : I := ⟨1 - (a₂ : ℝ), ⟨by linarith [a₂.2.2], by
      have h1 : (a₁ : ℝ) < (a₂ : ℝ) := by exact_mod_cast hω.lt
      linarith⟩⟩
    let hi₂ : I := ⟨1 - (a₁ : ℝ), ⟨by linarith [a₁.2.2], by linarith [ha₁pos]⟩⟩
    let S : Set (I × I) := Ioo lo₁ hi₁ ×ˢ Ioo lo₂ hi₂
    refine ⟨S, ?_, ?_, ?_⟩
    · exact measurableSet_Ioo.prod measurableSet_Ioo
    · have hvol1 : volume (Ioo lo₁ hi₁) = ENNReal.ofReal ρ := by
        rw [unitInterval.volume_Ioo]
        congr 1
        dsimp [lo₁, hi₁]
        ring
      have hvol2 : volume (Ioo lo₂ hi₂) = ENNReal.ofReal ((a₂ : ℝ) - (a₁ : ℝ)) := by
        rw [unitInterval.volume_Ioo]
        congr 1
        dsimp [lo₂, hi₂]
        ring
      have hvol : volume S = ENNReal.ofReal (ρ * ((a₂ : ℝ) - (a₁ : ℝ))) := by
        change (volume.prod volume) (Ioo lo₁ hi₁ ×ˢ Ioo lo₂ hi₂) = _
        rw [Measure.prod_prod, hvol1, hvol2, ← ENNReal.ofReal_mul hρpos.le]
      rw [hvol]
      apply ENNReal.ofReal_le_ofReal
      refine mul_le_mul_of_nonneg_left ?_ hρpos.le
      exact hη.trans ((min_le_right _ _).trans (min_le_right _ _))
    · intro k v hkv β₁ β₂ b z₀ D₀ u e₀ hRem
      have hk_mem : k ∈ Ioo lo₁ hi₁ := hkv.1
      have hv_mem : v ∈ Ioo lo₂ hi₂ := hkv.2
      have hk_lo : (a₁ : ℝ) - ρ < (unitInterval.symm k : ℝ) := by
        have h : (k : ℝ) < (hi₁ : ℝ) := hk_mem.2
        dsimp [hi₁] at h
        rw [unitInterval.coe_symm_eq]
        linarith
      have hlo₁_eq : lo₁ = unitInterval.symm a₁ := by
        apply Subtype.ext
        rw [unitInterval.coe_symm_eq]
      have hi₂_eq : hi₂ = unitInterval.symm a₁ := by
        apply Subtype.ext
        rw [unitInterval.coe_symm_eq]
      have hlo₂_eq : lo₂ = unitInterval.symm a₂ := by
        apply Subtype.ext
        rw [unitInterval.coe_symm_eq]
      have hk_gt : unitInterval.symm a₁ < k := by
        rw [← hlo₁_eq]
        exact hk_mem.1
      have hk_lt : unitInterval.symm k < a₁ := by
        rw [← unitInterval.symm_symm a₁, unitInterval.symm_lt_symm]
        exact hk_gt
      have hv_lt_syma₁ : v < unitInterval.symm a₁ := by
        rw [← hi₂_eq]
        exact hv_mem.2
      have hv_gt : a₁ < unitInterval.symm v := by
        rw [← unitInterval.symm_symm a₁, unitInterval.symm_lt_symm]
        exact hv_lt_syma₁
      have hv_gt_lo₂ : unitInterval.symm a₂ < v := by
        rw [← hlo₂_eq]
        exact hv_mem.1
      have hv_lt : unitInterval.symm v < a₂ := by
        rw [← unitInterval.symm_symm a₂, unitInterval.symm_lt_symm]
        exact hv_gt_lo₂
      have hRem_ref := hRem.reflect
      have hres := hρ₀ ρ hρpos hρ_lt_ρ₀ (unitInterval.symm k) (unitInterval.symm v)
        hk_lo hk_lt hv_gt hv_lt (unitInterval.symm β₂) (unitInterval.symm β₁)
        (unitInterval.symm b) (reflectPath z₀) (reflectDist D₀)
        (unitInterval.symm u) hRem_ref
      refine ⟨?_, ?_⟩
      · have h1 : |(unitInterval.symm k : ℝ) - (unitInterval.symm b : ℝ)| < ρ := by
          simpa [unitInterval.coe_symm_eq, abs_sub_comm] using hres.1
        rwa [abs_coe_symm_sub] at h1
      · have hnear' := isNearRadial_max_one hρpos.le hres.2
        simpa [A, i'] using hnear'
  have hxall' : x ∈ BadAll := by
    rw [Set.mem_iUnion]
    refine ⟨i' - 1, ?_⟩
    rw [Set.mem_iUnion]
    refine ⟨j, ?_⟩
    rwa [Nat.sub_add_cancel hi']
  exact hxall hxall'

end BrownianMap

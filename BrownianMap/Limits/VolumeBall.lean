/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Limits.SampledPoint
public import BrownianMap.Snake.VolumeNearMinimum
public import BrownianMap.Limits.TripleLaw
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Volume of the balls around a uniform time

For a limit of the rescaled contour, labels and distances of uniform trees, the volume of the
ball of radius `a` around a uniform time has a moment of order `p` bounded by a constant
depending on `p` only times `a ^ (4 * p - 2)`.
-/

@[expose] public section

open MeasureTheory
open scoped unitInterval ENNReal

namespace BrownianMap

private abbrev VBTriple := C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)
private abbrev VBConfig (p : ℕ) := (Fin p → ℝ) × (Fin p → Fin p → ℝ)

private lemma volume_forall_mem_eq_pow (p : ℕ) (A : Set I) :
    volume {t : Fin p → I | ∀ i, t i ∈ A} = (volume A) ^ p := by
  have h : {t : Fin p → I | ∀ i, t i ∈ A} = Set.univ.pi (fun _ : Fin p => A) := by
    ext t
    simp
  rw [h, volume_pi_pi]
  simp

private lemma continuous_iInf_eval :
    Continuous fun z : C(I, ℝ) => ⨅ r : I, z r := by
  have heval : Continuous fun p : C(I, ℝ) × I => p.1 p.2 := continuous_eval
  have h := isCompact_univ.continuous_sInf (f := fun (z : C(I, ℝ)) (r : I) => z r) heval
  have hfun : (fun z : C(I, ℝ) => sInf (z '' Set.univ)) =
      fun z : C(I, ℝ) => ⨅ r : I, z r := by
    funext z
    congr 1
    exact Set.image_univ
  rwa [hfun] at h

private noncomputable def leftMap {p : ℕ}
    (x : VBTriple × (I × (Fin p → I))) : VBConfig p :=
  ((fun i => x.1.2.2 (x.2.1, x.2.2 i)),
    (fun i j => x.1.2.2 (x.2.2 i, x.2.2 j)))

private noncomputable def rightMap {p : ℕ}
    (x : VBTriple × (Fin p → I)) : VBConfig p :=
  ((fun i => x.1.2.1 (x.2 i) - ⨅ r : I, x.1.2.1 r),
    (fun i j => x.1.2.2 (x.2 i, x.2 j)))

private lemma continuous_leftMap {p : ℕ} : Continuous (@leftMap p) := by
  unfold leftMap
  have hD : Continuous fun x : VBTriple × (I × (Fin p → I)) => x.1.2.2 :=
    continuous_snd.comp (continuous_snd.comp continuous_fst)
  have hs : Continuous fun x : VBTriple × (I × (Fin p → I)) => x.2.1 :=
    continuous_fst.comp continuous_snd
  have ht : Continuous fun x : VBTriple × (I × (Fin p → I)) => x.2.2 :=
    continuous_snd.comp continuous_snd
  have hti : ∀ i : Fin p, Continuous fun x : VBTriple × (I × (Fin p → I)) => x.2.2 i :=
    fun i => (continuous_apply i).comp ht
  refine Continuous.prodMk ?_ ?_
  · refine continuous_pi fun i => ?_
    exact continuous_eval.comp (hD.prodMk (hs.prodMk (hti i)))
  · refine continuous_pi fun i => continuous_pi fun j => ?_
    exact continuous_eval.comp (hD.prodMk ((hti i).prodMk (hti j)))

private lemma continuous_rightMap {p : ℕ} : Continuous (@rightMap p) := by
  unfold rightMap
  have hD : Continuous fun x : VBTriple × (Fin p → I) => x.1.2.2 :=
    continuous_snd.comp (continuous_snd.comp continuous_fst)
  have hL : Continuous fun x : VBTriple × (Fin p → I) => x.1.2.1 :=
    continuous_fst.comp (continuous_snd.comp continuous_fst)
  have ht : Continuous fun x : VBTriple × (Fin p → I) => x.2 := continuous_snd
  have hti : ∀ i : Fin p, Continuous fun x : VBTriple × (Fin p → I) => x.2 i :=
    fun i => (continuous_apply i).comp ht
  refine Continuous.prodMk ?_ ?_
  · refine continuous_pi fun i => ?_
    exact (continuous_eval.comp (hL.prodMk (hti i))).sub (continuous_iInf_eval.comp hL)
  · refine continuous_pi fun i => continuous_pi fun j => ?_
    exact continuous_eval.comp (hD.prodMk ((hti i).prodMk (hti j)))

private lemma isClosed_ballConfig_le {p : ℕ} (a : ℝ) :
    IsClosed {y : VBConfig p | ∀ i, y.1 i ≤ a} := by
  have h : {y : VBConfig p | ∀ i, y.1 i ≤ a} =
      ⋂ i : Fin p, {y : VBConfig p | y.1 i ≤ a} := by
    ext y
    simp
  rw [h]
  exact isClosed_iInter fun i =>
    isClosed_le ((continuous_apply i).comp continuous_fst) continuous_const

private lemma le_iInf_iff_forall_le_add (z : C(I, ℝ)) (a : ℝ) (t : I) :
    z t - (⨅ r : I, z r) ≤ a ↔ ∀ s : I, z t ≤ z s + a := by
  constructor
  · intro h s
    have hb : BddBelow (Set.range z) := (isCompact_range z.continuous).bddBelow
    have hinf : (⨅ r : I, z r) ≤ z s := ciInf_le hb s
    linarith
  · intro h
    have hle : z t - a ≤ ⨅ s : I, z s := le_ciInf fun s => by linarith [h s]
    linarith

private lemma lintegral_volume_ball_eq_prod
    (μ : Measure VBTriple) (p : ℕ) (a : ℝ) :
    ∫⁻ x : VBTriple, ∫⁻ s : I, volume {t : I | x.2.2 (s, t) ≤ a} ^ p ∂volume ∂μ =
      (μ.prod (volume : Measure (I × (Fin p → I))))
        {z : VBTriple × (I × (Fin p → I)) | ∀ i, z.1.2.2 (z.2.1, z.2.2 i) ≤ a} := by
  classical
  let U : Set (VBTriple × (I × (Fin p → I))) :=
    {z | ∀ i, z.1.2.2 (z.2.1, z.2.2 i) ≤ a}
  have hU : MeasurableSet U := by
    have hpre : U = leftMap ⁻¹' {y : VBConfig p | ∀ i, y.1 i ≤ a} := rfl
    rw [hpre]
    exact ((isClosed_ballConfig_le a).preimage continuous_leftMap).measurableSet
  have hsec (x : VBTriple) :
      ∫⁻ s : I, volume {t : I | x.2.2 (s, t) ≤ a} ^ p ∂volume =
        (volume : Measure (I × (Fin p → I))) (Prod.mk x ⁻¹' U) := by
    have hS : MeasurableSet (Prod.mk x ⁻¹' U) :=
      hU.preimage (continuous_const.prodMk continuous_id).measurable
    rw [Measure.volume_eq_prod I (Fin p → I)]
    rw [Measure.prod_apply hS]
    apply lintegral_congr
    intro s
    have hset : Prod.mk s ⁻¹' (Prod.mk x ⁻¹' U) =
        {t : Fin p → I | ∀ i, t i ∈ {t : I | x.2.2 (s, t) ≤ a}} := by
      ext t
      simp [U]
    rw [hset]
    exact (volume_forall_mem_eq_pow p {t : I | x.2.2 (s, t) ≤ a}).symm
  calc
    ∫⁻ x : VBTriple, ∫⁻ s : I, volume {t : I | x.2.2 (s, t) ≤ a} ^ p ∂volume ∂μ
        = ∫⁻ x : VBTriple, (volume : Measure (I × (Fin p → I)))
            (Prod.mk x ⁻¹' U) ∂μ := lintegral_congr hsec
    _ = (μ.prod (volume : Measure (I × (Fin p → I)))) U :=
        (Measure.prod_apply hU).symm

private lemma prod_right_preimage_eq_lintegral
    (μ : Measure VBTriple) (p : ℕ) (a : ℝ) :
    (μ.prod (volume : Measure (Fin p → I)))
        (rightMap ⁻¹' {y : VBConfig p | ∀ i, y.1 i ≤ a}) =
      ∫⁻ x : VBTriple, volume {t : I | ∀ s, x.2.1 t ≤ x.2.1 s + a} ^ p ∂μ := by
  classical
  let F : Set (VBConfig p) := {y | ∀ i, y.1 i ≤ a}
  have hF : MeasurableSet F := (isClosed_ballConfig_le a).measurableSet
  have hpre : MeasurableSet (rightMap ⁻¹' F) :=
    hF.preimage continuous_rightMap.measurable
  rw [Measure.prod_apply hpre]
  apply lintegral_congr
  intro x
  have hset : Prod.mk x ⁻¹' (rightMap ⁻¹' F) =
      {t : Fin p → I | ∀ i, t i ∈
        {t : I | x.2.1 t - (⨅ r : I, x.2.1 r) ≤ a}} := rfl
  rw [hset, volume_forall_mem_eq_pow]
  have hA : {t : I | x.2.1 t - (⨅ r : I, x.2.1 r) ≤ a} =
      {t : I | ∀ s : I, x.2.1 t ≤ x.2.1 s + a} := by
    ext t
    exact le_iInf_iff_forall_le_add x.2.1 a t
  rw [hA]

private noncomputable def codeBallVolume (a : ℝ) (q : C(I, ℝ) × C(I, ℝ)) : ℝ≥0∞ :=
  volume {t : I | ∀ s : I, q.2 t ≤ q.2 s + a}

private lemma measurable_codeBallVolume (a : ℝ) : Measurable (codeBallVolume a) := by
  let G : Set ((C(I, ℝ) × C(I, ℝ)) × I) :=
    {z | ∀ s : I, z.1.2 z.2 ≤ z.1.2 s + a}
  have hG : IsClosed G := by
    have hGset : G = ⋂ s : I, {z : ((C(I, ℝ) × C(I, ℝ)) × I) |
        z.1.2 z.2 ≤ z.1.2 s + a} := by
      ext z
      simp [G]
    rw [hGset]
    refine isClosed_iInter fun s => ?_
    have hsel1 : Continuous fun z : ((C(I, ℝ) × C(I, ℝ)) × I) => z.1.2 :=
      continuous_snd.comp continuous_fst
    have hsel2 : Continuous fun z : ((C(I, ℝ) × C(I, ℝ)) × I) => z.2 := continuous_snd
    have hleft : Continuous fun z : ((C(I, ℝ) × C(I, ℝ)) × I) => z.1.2 z.2 :=
      continuous_eval.comp (hsel1.prodMk hsel2)
    have hright : Continuous fun z : ((C(I, ℝ) × C(I, ℝ)) × I) =>
        z.1.2 s + a :=
      (continuous_eval.comp (hsel1.prodMk continuous_const)).add continuous_const
    exact isClosed_le hleft hright
  have hmeas : Measurable fun q => volume (Prod.mk q ⁻¹' G) :=
    measurable_measure_prodMk_left hG.measurableSet
  unfold codeBallVolume
  have hfun : (fun q : C(I, ℝ) × C(I, ℝ) =>
      volume {t : I | ∀ s : I, q.2 t ≤ q.2 s + a}) =
      fun q => volume (Prod.mk q ⁻¹' G) := rfl
  rw [hfun]
  exact hmeas

/-- **Volume of the balls around a uniform time.** In a limit of the rescaled contour, labels and
distances of uniform trees, the volume of the ball of radius `a` around a uniform time has a moment
of order `p` at most a constant depending only on `p` times `a ^ (4 * p - 2)`. -/
theorem exists_lintegral_volume_ball_le (p : ℕ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧
      ∀ π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)),
        IsScaledTripleLimit π → ∀ a : ℝ, 0 < a →
          ∫⁻ x, ∫⁻ s, volume {t : I | x.2.2 (s, t) ≤ a} ^ p ∂volume
              ∂(π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))) ≤
            ENNReal.ofReal (C * a ^ (4 * p - 2)) := by
  obtain ⟨C, hCpos, hC⟩ := IsScaledCodeLimit.exists_lintegral_volume_le p hp
  refine ⟨C, hCpos, ?_⟩
  intro π hπ a ha
  let μ : Measure VBTriple := (π : Measure VBTriple)
  let ν₁ : Measure (I × (Fin p → I)) := volume
  let ν₂ : Measure (Fin p → I) := volume
  let F : Set (VBConfig p) := {y | ∀ i, y.1 i ≤ a}
  have hFmeas : MeasurableSet F := (isClosed_ballConfig_le a).measurableSet
  have hL :
      ∫⁻ x : VBTriple, ∫⁻ s : I, volume {t : I | x.2.2 (s, t) ≤ a} ^ p ∂volume ∂μ =
        (μ.prod ν₁) (leftMap ⁻¹' F) := by
    simpa [F, leftMap, μ, ν₁] using lintegral_volume_ball_eq_prod μ p a
  have hR : (μ.prod ν₁) (leftMap ⁻¹' F) = (μ.prod ν₂) (rightMap ⁻¹' F) := by
    have hmap : (μ.prod ν₁).map leftMap = (μ.prod ν₂).map rightMap := by
      unfold leftMap rightMap
      simpa [μ, ν₁, ν₂] using hπ.map_dist_eq_map_label p
    calc
      (μ.prod ν₁) (leftMap ⁻¹' F) = (μ.prod ν₁).map leftMap F :=
        (Measure.map_apply continuous_leftMap.measurable hFmeas).symm
      _ = (μ.prod ν₂).map rightMap F := by rw [hmap]
      _ = (μ.prod ν₂) (rightMap ⁻¹' F) :=
        Measure.map_apply continuous_rightMap.measurable hFmeas
  have hRint : (μ.prod ν₂) (rightMap ⁻¹' F) =
      ∫⁻ x : VBTriple, volume {t : I | ∀ s, x.2.1 t ≤ x.2.1 s + a} ^ p ∂μ := by
    simpa [F, μ, ν₂] using prod_right_preimage_eq_lintegral μ p a
  have hcode_meas : Measurable (fun x : VBTriple => (x.1, x.2.1)) :=
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).measurable
  have hcodeInt :
      ∫⁻ x : VBTriple, volume {t : I | ∀ s, x.2.1 t ≤ x.2.1 s + a} ^ p ∂μ =
        ∫⁻ q : C(I, ℝ) × C(I, ℝ),
            volume {t : I | ∀ s, q.2 t ≤ q.2 s + a} ^ p
              ∂(π.map fun x : VBTriple => (x.1, x.2.1)) := by
    rw [ProbabilityMeasure.toMeasure_map]
    exact (lintegral_map ((measurable_codeBallVolume a).pow_const p) hcode_meas).symm
  have hbound := hC (π.map fun x : VBTriple => (x.1, x.2.1)) hπ.isScaledCodeLimit a ha
  calc
    ∫⁻ x : VBTriple, ∫⁻ s : I, volume {t : I | x.2.2 (s, t) ≤ a} ^ p ∂volume
        ∂(π : Measure VBTriple) = (μ.prod ν₁) (leftMap ⁻¹' F) := hL
    _ = (μ.prod ν₂) (rightMap ⁻¹' F) := hR
    _ = ∫⁻ x : VBTriple, volume {t : I | ∀ s, x.2.1 t ≤ x.2.1 s + a} ^ p ∂μ := hRint
    _ = ∫⁻ q : C(I, ℝ) × C(I, ℝ),
          volume {t : I | ∀ s, q.2 t ≤ q.2 s + a} ^ p
            ∂(π.map fun x : VBTriple => (x.1, x.2.1)) := hcodeInt
    _ ≤ ENNReal.ofReal (C * a ^ (4 * p - 2)) := hbound

end BrownianMap

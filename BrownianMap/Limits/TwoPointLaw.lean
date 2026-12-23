/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Limits.SampledPoint
public import BrownianMap.Limits.RerootTriple
public import BrownianMap.Limits.LimitCode
public import BGW.ContinuumTrees.CodingReroot
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Constructions.UnitInterval

/-!
# The law of the distance between two uniform points

In a limit of the rescaled contour, labels and distances of uniform trees, the distance between
two independent uniform times has the law of the label of a uniform time minus the least label,
and this has the law of the opposite of the least label.
-/

@[expose] public section

open MeasureTheory
open scoped unitInterval
open BGW.ContinuumTrees.Coding

namespace BrownianMap

private abbrev Triple := C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)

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

private lemma circularShift_surj_lt_one {v t : I} (ht : (t : ℝ) < 1) :
    ∃ s : I, circularShift v s = t := by
  refine ⟨⟨Int.fract ((t : ℝ) - (v : ℝ)), unitInterval.fract_mem _⟩, ?_⟩
  apply Subtype.ext
  change Int.fract ((v : ℝ) + Int.fract ((t : ℝ) - (v : ℝ))) = (t : ℝ)
  rw [Int.fract_add_fract]
  have hsum : (v : ℝ) + ((t : ℝ) - (v : ℝ)) = (t : ℝ) := by linarith
  rw [hsum]
  exact Int.fract_eq_self.mpr ⟨t.property.1, ht⟩

private lemma ciInf_sub_const {f : I → ℝ} (c : ℝ) (hbdd : BddBelow (Set.range f))
    (hbdd' : BddBelow (Set.range fun s : I => f s - c)) :
    ⨅ s : I, (f s - c) = (⨅ s : I, f s) - c := by
  have h1 : (⨅ s : I, f s) - c ≤ ⨅ s : I, (f s - c) := by
    apply le_ciInf
    intro s
    have hs : (⨅ s : I, f s) ≤ f s := ciInf_le hbdd s
    linarith
  have h2 : ⨅ s : I, (f s - c) ≤ (⨅ s : I, f s) - c := by
    have h3 : (⨅ s : I, (f s - c)) + c ≤ ⨅ s : I, f s := by
      apply le_ciInf
      intro s
      have hs : ⨅ s : I, (f s - c) ≤ f s - c := ciInf_le hbdd' s
      linarith
    linarith
  exact le_antisymm h2 h1

private lemma label_zero_one_eq {e z : C(I, ℝ)} {D : C(I × I, ℝ)}
    (h : IsLimitCode e z D) : z 0 = z 1 := by
  have he0 : e 0 = 0 := h.contour_zero
  have he1 : e 1 = 0 := h.contour_one
  have hnn : ∀ u : I, 0 ≤ e u := by
    intro u
    rcases eq_or_ne u 0 with hu | hu
    · subst hu; rw [he0]
    · rcases eq_or_ne u 1 with hu1 | hu1
      · subst hu1; rw [he1]
      · exact le_of_lt (h.contour_pos u ⟨lt_of_le_of_ne u.property.1 (Ne.symm hu),
          lt_of_le_of_ne u.property.2 hu1⟩)
  have hmin : intervalMin e 0 1 = 0 := by
    apply le_antisymm
    · rw [← he0]
      exact intervalMin_le_left e 0 1
    · exact le_intervalMin e 0 1 (fun u _ => hnn u)
  have hcd : codingDist e 0 1 = 0 := by
    dsimp [codingDist]
    rw [he0, he1, hmin]
    norm_num
  have hD : D (0, 1) = 0 := h.eq_zero_of_codingDist 0 1 hcd
  have habs := h.abs_sub_le 0 1
  rw [hD] at habs
  have hzero : |z 0 - z 1| = 0 := le_antisymm habs (abs_nonneg _)
  exact sub_eq_zero.mp (abs_eq_zero.mp hzero)

private lemma iInf_comp_circularShift {z : C(I, ℝ)} (hz01 : z 0 = z 1) (u : I) :
    ⨅ s : I, z (circularShift u s) = ⨅ t : I, z t := by
  have hbdd : BddBelow (Set.range fun t : I => z t) :=
    (isCompact_range z.continuous).bddBelow
  have hbdd' : BddBelow (Set.range fun s : I => z (circularShift u s)) :=
    hbdd.mono (by rintro _ ⟨s, rfl⟩; exact ⟨circularShift u s, rfl⟩)
  apply le_antisymm
  · apply le_ciInf
    intro t
    rcases lt_or_eq_of_le t.property.2 with ht | ht1
    · obtain ⟨s, hs⟩ := circularShift_surj_lt_one (v := u) (t := t) ht
      calc (⨅ s : I, z (circularShift u s)) ≤ z (circularShift u s) := ciInf_le hbdd' s
        _ = z t := by rw [hs]
    · have ht : t = 1 := Subtype.ext ht1
      subst ht
      have h0 : ((0 : I) : ℝ) < 1 := by norm_num
      obtain ⟨s, hs⟩ := circularShift_surj_lt_one (v := u) (t := 0) h0
      calc (⨅ s : I, z (circularShift u s)) ≤ z (circularShift u s) := ciInf_le hbdd' s
        _ = z 0 := by rw [hs]
        _ = z 1 := hz01
  · apply le_ciInf
    intro s
    exact ciInf_le hbdd (circularShift u s)

private noncomputable def leftLawMap (p : ℕ)
    (x : Triple × (I × (Fin p → I))) : (Fin p → ℝ) × (Fin p → Fin p → ℝ) :=
  ((fun i => x.1.2.2 (x.2.1, x.2.2 i)), (fun i j => x.1.2.2 (x.2.2 i, x.2.2 j)))

private noncomputable def rightLawMap (p : ℕ)
    (x : Triple × (Fin p → I)) : (Fin p → ℝ) × (Fin p → Fin p → ℝ) :=
  ((fun i => x.1.2.1 (x.2 i) - ⨅ r, x.1.2.1 r), (fun i j => x.1.2.2 (x.2 i, x.2 j)))

private lemma continuous_leftLawMap (p : ℕ) : Continuous (@leftLawMap p) := by
  unfold leftLawMap
  have hD : Continuous fun x : Triple × (I × (Fin p → I)) => x.1.2.2 :=
    continuous_snd.comp (continuous_snd.comp continuous_fst)
  have hs : Continuous fun x : Triple × (I × (Fin p → I)) => x.2.1 :=
    continuous_fst.comp continuous_snd
  have ht : Continuous fun x : Triple × (I × (Fin p → I)) => x.2.2 :=
    continuous_snd.comp continuous_snd
  have hti : ∀ i : Fin p, Continuous fun x : Triple × (I × (Fin p → I)) => x.2.2 i :=
    fun i => (continuous_apply i).comp ht
  refine Continuous.prodMk ?_ ?_
  · refine continuous_pi fun i => ?_
    exact continuous_eval.comp (hD.prodMk (hs.prodMk (hti i)))
  · refine continuous_pi fun i => continuous_pi fun j => ?_
    exact continuous_eval.comp (hD.prodMk ((hti i).prodMk (hti j)))

private lemma continuous_rightLawMap (p : ℕ) : Continuous (@rightLawMap p) := by
  unfold rightLawMap
  have hD : Continuous fun x : Triple × (Fin p → I) => x.1.2.2 :=
    continuous_snd.comp (continuous_snd.comp continuous_fst)
  have hL : Continuous fun x : Triple × (Fin p → I) => x.1.2.1 :=
    continuous_fst.comp (continuous_snd.comp continuous_fst)
  have ht : Continuous fun x : Triple × (Fin p → I) => x.2 := continuous_snd
  have hti : ∀ i : Fin p, Continuous fun x : Triple × (Fin p → I) => x.2 i :=
    fun i => (continuous_apply i).comp ht
  refine Continuous.prodMk ?_ ?_
  · refine continuous_pi fun i => ?_
    exact (continuous_eval.comp (hL.prodMk (hti i))).sub
      (continuous_iInf_eval.comp hL)
  · refine continuous_pi fun i => continuous_pi fun j => ?_
    exact continuous_eval.comp (hD.prodMk ((hti i).prodMk (hti j)))

private lemma continuous_evalD : Continuous fun x : Triple × (I × I) =>
    x.1.2.2 (x.2.1, x.2.2) := by
  have hD : Continuous fun x : Triple × (I × I) => x.1.2.2 :=
    continuous_snd.comp (continuous_snd.comp continuous_fst)
  have hs : Continuous fun x : Triple × (I × I) => x.2.1 :=
    continuous_fst.comp continuous_snd
  have ht : Continuous fun x : Triple × (I × I) => x.2.2 :=
    continuous_snd.comp continuous_snd
  exact continuous_eval.comp (hD.prodMk (hs.prodMk ht))

private lemma continuous_label_sub_iInf : Continuous fun x : Triple × I =>
    x.1.2.1 x.2 - ⨅ r, x.1.2.1 r := by
  have hL : Continuous fun x : Triple × I => x.1.2.1 :=
    continuous_fst.comp (continuous_snd.comp continuous_fst)
  have hu : Continuous fun x : Triple × I => x.2 := continuous_snd
  exact (continuous_eval.comp (hL.prodMk hu)).sub (continuous_iInf_eval.comp hL)

private lemma map_dist_eq_aux {π : ProbabilityMeasure Triple} (h : IsScaledTripleLimit π) :
    ((π : Measure Triple).prod (volume : Measure (I × I))).map
        (fun x => x.1.2.2 (x.2.1, x.2.2)) =
      ((π : Measure Triple).prod (volume : Measure (I × I))).map
        (fun x => x.1.2.1 x.2.1 - ⨅ r, x.1.2.1 r) := by
  classical
  set μ : Measure Triple := (π : Measure Triple)
  have hbase : (μ.prod (volume : Measure (I × (Fin 1 → I)))).map (@leftLawMap 1) =
      (μ.prod (volume : Measure (Fin 1 → I))).map (@rightLawMap 1) :=
    h.map_dist_eq_map_label 1
  have hev : Continuous (fun y : (Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ) => y.1 0) :=
    (continuous_apply 0).comp continuous_fst
  have hLR : (μ.prod (volume : Measure (I × (Fin 1 → I)))).map
        (fun x => x.1.2.2 (x.2.1, x.2.2 0)) =
      (μ.prod (volume : Measure (Fin 1 → I))).map
        (fun x => x.1.2.1 (x.2 0) - ⨅ r, x.1.2.1 r) := by
    have h' := congrArg (fun ν : Measure ((Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ)) =>
        ν.map (fun y => y.1 0)) hbase
    rw [Measure.map_map hev.measurable (continuous_leftLawMap 1).measurable,
      Measure.map_map hev.measurable (continuous_rightLawMap 1).measurable] at h'
    have hcompL : (fun y : (Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ) => y.1 0) ∘
        (@leftLawMap 1) = fun x => x.1.2.2 (x.2.1, x.2.2 0) := by
      funext x
      rfl
    have hcompR : (fun y : (Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ) => y.1 0) ∘
        (@rightLawMap 1) = fun x => x.1.2.1 (x.2 0) - ⨅ r, x.1.2.1 r := by
      funext x
      rfl
    rw [hcompL, hcompR] at h'
    exact h'
  have hL : (μ.prod (volume : Measure (I × (Fin 1 → I)))).map
        (fun x => x.1.2.2 (x.2.1, x.2.2 0)) =
      (μ.prod (volume : Measure (I × I))).map
        (fun x => x.1.2.2 (x.2.1, x.2.2)) := by
    let eL : Triple × (I × (Fin 1 → I)) → Triple × (I × I) :=
      Prod.map id (Prod.map id (MeasurableEquiv.funUnique (Fin 1) I))
    have hInner : MeasurePreserving (Prod.map id (MeasurableEquiv.funUnique (Fin 1) I))
        (volume : Measure (I × (Fin 1 → I))) (volume : Measure (I × I)) := by
      rw [Measure.volume_eq_prod I (Fin 1 → I), Measure.volume_eq_prod I I]
      exact (MeasurePreserving.id (volume : Measure I)).prod
        (volume_preserving_funUnique (Fin 1) I)
    have hMP : MeasurePreserving eL
        (μ.prod (volume : Measure (I × (Fin 1 → I))))
        (μ.prod (volume : Measure (I × I))) :=
      (MeasurePreserving.id μ).prod hInner
    have hcomp : (fun x : Triple × (I × (Fin 1 → I)) =>
        x.1.2.2 (x.2.1, x.2.2 0)) =
        (fun y : Triple × (I × I) => y.1.2.2 (y.2.1, y.2.2)) ∘ eL := by
      funext x
      simp [eL, Prod.map]
    rw [hcomp, ← Measure.map_map continuous_evalD.measurable hMP.measurable, hMP.map_eq]
  have hR1 : (μ.prod (volume : Measure (Fin 1 → I))).map
        (fun x => x.1.2.1 (x.2 0) - ⨅ r, x.1.2.1 r) =
      (μ.prod (volume : Measure I)).map
        (fun x => x.1.2.1 x.2 - ⨅ r, x.1.2.1 r) := by
    let eR : Triple × (Fin 1 → I) → Triple × I :=
      Prod.map id (MeasurableEquiv.funUnique (Fin 1) I)
    have hMP : MeasurePreserving eR
        (μ.prod (volume : Measure (Fin 1 → I)))
        (μ.prod (volume : Measure I)) :=
      (MeasurePreserving.id μ).prod (volume_preserving_funUnique (Fin 1) I)
    have hcomp : (fun x : Triple × (Fin 1 → I) =>
        x.1.2.1 (x.2 0) - ⨅ r, x.1.2.1 r) =
        (fun y : Triple × I => y.1.2.1 y.2 - ⨅ r, y.1.2.1 r) ∘ eR := by
      funext x
      simp [eR, Prod.map]
    rw [hcomp, ← Measure.map_map continuous_label_sub_iInf.measurable hMP.measurable,
      hMP.map_eq]
  have hR2 : (μ.prod (volume : Measure (I × I))).map
        (fun x => x.1.2.1 x.2.1 - ⨅ r, x.1.2.1 r) =
      (μ.prod (volume : Measure I)).map
        (fun x => x.1.2.1 x.2 - ⨅ r, x.1.2.1 r) := by
    let eP : Triple × (I × I) → Triple × I := Prod.map id Prod.fst
    have hInner : MeasurePreserving (Prod.fst : I × I → I)
        (volume : Measure (I × I)) (volume : Measure I) := by
      rw [Measure.volume_eq_prod I I]
      exact measurePreserving_fst
    have hMP : MeasurePreserving eP
        (μ.prod (volume : Measure (I × I)))
        (μ.prod (volume : Measure I)) :=
      (MeasurePreserving.id μ).prod hInner
    have hcomp : (fun x : Triple × (I × I) =>
        x.1.2.1 x.2.1 - ⨅ r, x.1.2.1 r) =
        (fun y : Triple × I => y.1.2.1 y.2 - ⨅ r, y.1.2.1 r) ∘ eP := by
      funext x
      simp [eP, Prod.map]
    rw [hcomp, ← Measure.map_map continuous_label_sub_iInf.measurable hMP.measurable,
      hMP.map_eq]
  exact (hR2.trans (hR1.symm.trans (hLR.symm.trans hL))).symm

private lemma map_label_sub_iInf_aux {π : ProbabilityMeasure Triple}
    (h : IsScaledTripleLimit π) :
    ((π : Measure Triple).prod (volume : Measure (I × I))).map
        (fun x => x.1.2.1 x.2.1 - ⨅ r, x.1.2.1 r) =
      (π : Measure Triple).map (fun x => -⨅ r, x.2.1 r) := by
  classical
  set μ : Measure Triple := (π : Measure Triple)
  have hgood : ∀ᵐ x ∂μ,
      IsLimitCode x.1 x.2.1 x.2.2 ∧
        ∀ u s t : I,
          (rerootTriple u x).1 s = codingDist x.1 u (circularShift u s) ∧
          (rerootTriple u x).2.1 s = x.2.1 (circularShift u s) - x.2.1 u ∧
          (rerootTriple u x).2.2 (s, t) =
            x.2.2 (circularShift u s, circularShift u t) := by
    filter_upwards [h.ae_isLimitCode, h.ae_rerootTriple_apply] with x hL hR
    exact ⟨hL, hR⟩
  have hshift_eq (u : I) :
      (fun x : Triple => - ⨅ r, (rerootTriple u x).2.1 r)
        =ᵐ[μ] (fun x => x.2.1 u - ⨅ r, x.2.1 r) := by
    filter_upwards [hgood] with x hx
    obtain ⟨hcode, hR⟩ := hx
    have hz01 : x.2.1 0 = x.2.1 1 := label_zero_one_eq hcode
    have hfun : (fun s : I => (rerootTriple u x).2.1 s) =
        fun s : I => x.2.1 (circularShift u s) - x.2.1 u := by
      funext s
      exact (hR u s 0).2.1
    set z : C(I, ℝ) := x.2.1
    have hbdd : BddBelow (Set.range fun t : I => z t) :=
      (isCompact_range z.continuous).bddBelow
    have hbdd' : BddBelow (Set.range fun s : I => z (circularShift u s)) :=
      hbdd.mono (by rintro _ ⟨s, rfl⟩; exact ⟨circularShift u s, rfl⟩)
    have hbdd'' : BddBelow (Set.range fun s : I => z (circularShift u s) - z u) := by
      obtain ⟨M, hM⟩ := hbdd'
      exact ⟨M - z u, by rintro y ⟨s, rfl⟩; exact sub_le_sub_right (hM ⟨s, rfl⟩) _⟩
    have hci : ⨅ s : I, (z (circularShift u s) - z u) =
        (⨅ s : I, z (circularShift u s)) - z u :=
      ciInf_sub_const (z u) hbdd' hbdd''
    have hz_u : ⨅ r, (rerootTriple u x).2.1 r = (⨅ t : I, z t) - z u := by
      rw [hfun, hci, iInf_comp_circularShift hz01 u]
    change - ⨅ r, (rerootTriple u x).2.1 r = z u - ⨅ t : I, z t
    rw [hz_u]
    ring
  have hmap_u (u : I) :
      μ.map (fun x => x.2.1 u - ⨅ r, x.2.1 r) =
        μ.map (fun x => -⨅ r, x.2.1 r) := by
    have hcont_neg : Continuous fun y : Triple => - ⨅ r, y.2.1 r :=
      (continuous_iInf_eval.comp (continuous_fst.comp continuous_snd)).neg
    have hcont_reroot : Continuous (rerootTriple u) :=
      continuous_rerootTriple.comp (continuous_const.prodMk continuous_id)
    have hmapv : μ.map (rerootTriple u) = μ := by
      simpa only [ProbabilityMeasure.toMeasure_map] using
        congrArg (fun ν : ProbabilityMeasure Triple => (ν : Measure Triple))
          (h.map_rerootTriple u)
    calc μ.map (fun x => x.2.1 u - ⨅ r, x.2.1 r)
        = μ.map (fun x => - ⨅ r, (rerootTriple u x).2.1 r) :=
            (Measure.map_congr (hshift_eq u)).symm
      _ = (μ.map (rerootTriple u)).map (fun y : Triple => - ⨅ r, y.2.1 r) :=
            (Measure.map_map hcont_neg.measurable hcont_reroot.measurable).symm
      _ = μ.map (fun x => -⨅ r, x.2.1 r) := by rw [hmapv]
  have hcont_fib (u : I) : Continuous fun x : Triple => x.2.1 u - ⨅ r, x.2.1 r := by
    have hL : Continuous fun x : Triple => x.2.1 := continuous_fst.comp continuous_snd
    exact (continuous_eval.comp (hL.prodMk continuous_const)).sub
      (continuous_iInf_eval.comp hL)
  have hcontG : Continuous fun x : Triple => - ⨅ r, x.2.1 r :=
    (continuous_iInf_eval.comp (continuous_fst.comp continuous_snd)).neg
  have hmid : (μ.prod (volume : Measure I)).map
        (fun y : Triple × I => y.1.2.1 y.2 - ⨅ r, y.1.2.1 r) =
      μ.map (fun x => -⨅ r, x.2.1 r) := by
    apply Measure.ext
    intro B hB
    rw [Measure.map_apply continuous_label_sub_iInf.measurable hB,
      Measure.map_apply hcontG.measurable hB]
    rw [Measure.prod_apply_symm (continuous_label_sub_iInf.measurable hB)]
    have hfib (u : I) : μ ((fun x : Triple => (x, u)) ⁻¹'
        ((fun y : Triple × I => y.1.2.1 y.2 - ⨅ r, y.1.2.1 r) ⁻¹' B)) =
        μ ((fun x : Triple => - ⨅ r, x.2.1 r) ⁻¹' B) := by
      have hpre : (fun x : Triple => (x, u)) ⁻¹'
          ((fun y : Triple × I => y.1.2.1 y.2 - ⨅ r, y.1.2.1 r) ⁻¹' B) =
          (fun x : Triple => x.2.1 u - ⨅ r, x.2.1 r) ⁻¹' B := rfl
      rw [hpre, ← Measure.map_apply (hcont_fib u).measurable hB, hmap_u u,
        Measure.map_apply hcontG.measurable hB]
    simp_rw [hfib]
    rw [lintegral_const, measure_univ, mul_one]
  let eP : Triple × (I × I) → Triple × I := Prod.map id Prod.fst
  have hInner : MeasurePreserving (Prod.fst : I × I → I)
      (volume : Measure (I × I)) (volume : Measure I) := by
    rw [Measure.volume_eq_prod I I]
    exact measurePreserving_fst
  have hMP : MeasurePreserving eP
      (μ.prod (volume : Measure (I × I))) (μ.prod (volume : Measure I)) :=
    (MeasurePreserving.id μ).prod hInner
  have hcomp : (fun x : Triple × (I × I) =>
      x.1.2.1 x.2.1 - ⨅ r, x.1.2.1 r) =
      (fun y : Triple × I => y.1.2.1 y.2 - ⨅ r, y.1.2.1 r) ∘ eP := by
    funext x
    simp [eP, Prod.map]
  rw [hcomp, ← Measure.map_map continuous_label_sub_iInf.measurable hMP.measurable,
    hMP.map_eq]
  exact hmid

/-- **Two-point law.** In a limit of the rescaled contour, labels and distances of uniform trees,
the distance between two independent uniform times has the law of the label of a uniform time
minus the least label. -/
theorem IsScaledTripleLimit.map_dist_eq
    {π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))}
    (h : IsScaledTripleLimit π) :
    ((π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))).prod
        (volume : Measure (I × I))).map
        (fun x => x.1.2.2 (x.2.1, x.2.2)) =
      ((π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))).prod
        (volume : Measure (I × I))).map
        (fun x => x.1.2.1 x.2.1 - ⨅ r, x.1.2.1 r) :=
  map_dist_eq_aux h

/-- The label of a uniform time minus the least label has the law of the opposite of the least
label. -/
theorem IsScaledTripleLimit.map_label_sub_iInf_eq
    {π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))}
    (h : IsScaledTripleLimit π) :
    ((π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))).prod
        (volume : Measure (I × I))).map
        (fun x => x.1.2.1 x.2.1 - ⨅ r, x.1.2.1 r) =
      (π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))).map
        (fun x => -⨅ r, x.2.1 r) :=
  map_label_sub_iInf_aux h

end BrownianMap

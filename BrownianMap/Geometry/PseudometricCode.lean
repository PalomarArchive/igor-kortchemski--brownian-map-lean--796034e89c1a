/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.MetricMeasure.MeasuredGHMetric
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.ContinuousMap.Compact
import BGW.MetricMeasure.RootedCommonSource

/-!
# Compact measured spaces coded by a pseudometric on the unit interval

A `PseudometricCode` is a continuous function on `[0,1]²` that is a pseudometric on `[0,1]`. It
codes the metric quotient of `[0,1]` by its zero set, with the image of Lebesgue measure. The coded
space, as a measured isometry class, is a `1`-Lipschitz function of the code for the
Gromov--Hausdorff--Prokhorov distance.
-/

@[expose] public section

open Set MeasureTheory BGW.MetricMeasure
open scoped unitInterval

namespace BrownianMap

/-- Lebesgue measure on the unit interval charges every nonempty relatively open set. -/
theorem isOpenPosMeasure_volume_unitInterval : (volume : Measure I).IsOpenPosMeasure where
  open_pos U hU := by
    rintro ⟨t, ht⟩
    rw [unitInterval.volume_apply]
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
    rw [image_preimage_eq_inter_range, Subtype.range_coe]
    have hc : (t : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo zero_ne_one]
      exact t.property
    exact ((hV.inter isOpen_Ioo).measure_pos volume (mem_closure_iff.mp hc V hV ht) |>.trans_le
      (measure_mono (inter_subset_inter_right _ Ioo_subset_Icc_self))).ne'

/-- A continuous function on the square that is a pseudometric on the unit interval. -/
structure IsPseudometricCode (c : C(I × I, ℝ)) : Prop where
  self : ∀ s, c (s, s) = 0
  comm : ∀ s t, c (s, t) = c (t, s)
  triangle : ∀ s t u, c (s, u) ≤ c (s, t) + c (t, u)

/-- The continuous pseudometrics on the unit interval, with the supremum distance. -/
abbrev PseudometricCode := {c : C(I × I, ℝ) // IsPseudometricCode c}

namespace PseudometricCode

/-- The unit interval, carrying the pseudometric `c` instead of its usual distance. -/
@[ext]
structure Point (c : PseudometricCode) where
  /-- The time represented by the point. -/
  time : I

noncomputable instance Point.instPseudoMetricSpace (c : PseudometricCode) :
    PseudoMetricSpace (Point c) where
  dist p q := c.1 (p.time, q.time)
  dist_self p := c.2.self p.time
  dist_comm p q := c.2.comm p.time q.time
  dist_triangle p q r := c.2.triangle p.time q.time r.time

/-- The metric space obtained from the unit interval by identifying times at zero distance. -/
abbrev Quotient (c : PseudometricCode) := SeparationQuotient (Point c)

/-- The projection of times to the coded metric space. -/
noncomputable def proj (c : PseudometricCode) (s : I) : c.Quotient := SeparationQuotient.mk ⟨s⟩

@[simp] theorem dist_proj (c : PseudometricCode) (s t : I) :
    dist (c.proj s) (c.proj t) = c.1 (s, t) := rfl

theorem proj_eq_proj_iff (c : PseudometricCode) {s t : I} :
    c.proj s = c.proj t ↔ c.1 (s, t) = 0 := by
  rw [← dist_eq_zero, dist_proj]

theorem proj_surjective (c : PseudometricCode) : Function.Surjective c.proj := by
  intro x
  obtain ⟨p, rfl⟩ := SeparationQuotient.surjective_mk x
  exact ⟨p.time, rfl⟩

theorem continuous_proj (c : PseudometricCode) : Continuous c.proj :=
  continuous_iff_continuous_dist.2 c.1.continuous

instance Quotient.instCompactSpace (c : PseudometricCode) : CompactSpace c.Quotient :=
  c.proj_surjective.compactSpace c.continuous_proj

instance Quotient.instNonempty (c : PseudometricCode) : Nonempty c.Quotient := ⟨c.proj 0⟩

noncomputable instance Quotient.instMeasurableSpace (c : PseudometricCode) :
    MeasurableSpace c.Quotient := borel _

instance Quotient.instBorelSpace (c : PseudometricCode) : BorelSpace c.Quotient := ⟨rfl⟩

/-- The image of Lebesgue measure on the coded metric space. -/
noncomputable def mass (c : PseudometricCode) : ProbabilityMeasure c.Quotient :=
  ⟨(volume : Measure I).map c.proj,
    (Measure.isProbabilityMeasure_map_iff c.continuous_proj.aemeasurable).2 inferInstance⟩

/-- The compact measured metric space coded by a pseudometric on the unit interval. -/
noncomputable def compactMeasuredSpace (c : PseudometricCode) : CompactMeasuredSpace.{0} :=
  CompactMeasuredSpace.of c.Quotient c.mass

/-- The measured isometry class of the space coded by a pseudometric on the unit interval. -/
noncomputable def space (c : PseudometricCode) : MeasuredGHSpace.{0} :=
  toMeasuredGHSpace c.compactMeasuredSpace

/-- The mass measure charges every nonempty open set. -/
instance mass.instIsOpenPosMeasure (c : PseudometricCode) :
    (c.mass : Measure c.Quotient).IsOpenPosMeasure where
  open_pos U hU hne := by
    change (volume : Measure I).map c.proj U ≠ 0
    rw [Measure.map_apply c.continuous_proj.measurable hU.measurableSet]
    have := isOpenPosMeasure_volume_unitInterval
    exact (hU.preimage c.continuous_proj).measure_ne_zero _ (hne.preimage c.proj_surjective)

/-- The coded space is a `1`-Lipschitz function of the code. -/
theorem dist_space_le (c c' : PseudometricCode) : dist c.space c'.space ≤ dist c c' := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hdis : ∀ s t : I, |dist (c.proj s) (c.proj t) - dist (c'.proj s) (c'.proj t)| ≤
      2 * ((dist c c' + ε) / 2) := fun s t => by
    have h := ContinuousMap.dist_apply_le_dist (f := c.1) (g := c'.1) (s, t)
    rw [Real.dist_eq, ← Subtype.dist_eq] at h
    rw [dist_proj, dist_proj]
    linarith
  have h := ghpDistance_map_le_of_distortion (volume : Measure I) c.proj c'.proj
    c.continuous_proj.measurable c'.continuous_proj.measurable c.proj_surjective c'.proj_surjective
    (ε := (dist c c' + ε) / 2) (by have := dist_nonneg (x := c) (y := c'); linarith) hdis
  calc dist c.space c'.space
      = ghpDistance ((volume : Measure I).map c.proj) ((volume : Measure I).map c'.proj) := rfl
    _ ≤ dist c c' + ε := by linarith

theorem lipschitzWith_space : LipschitzWith 1 space :=
  LipschitzWith.of_dist_le_mul fun c c' => by simpa using dist_space_le c c'

theorem measurable_space : Measurable space := lipschitzWith_space.continuous.measurable

end PseudometricCode

/-- The pseudometrics form a closed set of continuous functions on the square. -/
theorem isClosed_isPseudometricCode : IsClosed {c : C(I × I, ℝ) | IsPseudometricCode c} := by
  have h : {c : C(I × I, ℝ) | IsPseudometricCode c} =
      (⋂ s, {c | c (s, s) = 0}) ∩ (⋂ s, ⋂ t, {c | c (s, t) = c (t, s)}) ∩
        ⋂ s, ⋂ t, ⋂ u, {c | c (s, u) ≤ c (s, t) + c (t, u)} := by
    ext c
    simp only [mem_inter_iff, mem_iInter]
    exact ⟨fun h => ⟨⟨h.self, h.comm⟩, h.triangle⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
  rw [h]
  have ev : ∀ p : I × I, Continuous fun c : C(I × I, ℝ) => c p := fun p => continuous_eval_const p
  exact ((isClosed_iInter fun s => isClosed_eq (ev _) continuous_const).inter
    (isClosed_iInter fun s => isClosed_iInter fun t => isClosed_eq (ev _) (ev _))).inter
    (isClosed_iInter fun s => isClosed_iInter fun t => isClosed_iInter fun u =>
      isClosed_le (ev _) ((ev _).add (ev _)))

end BrownianMap

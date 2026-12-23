/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Geodesics.LowBlock
public import BrownianMap.Limits.TripleLaw
public import BrownianMap.Snake.CodeSupport
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Low blocks of all depths with positive probability

We construct a continuous template `(e₀, z₀)` in the support of every limit of rescaled codes of
uniform trees, and an open ball around it on which every interval around `1/4` above a level
between `1 + ε` and `1 + 2ε`, ending at a level in the same range, is a low block of depth close to
`d`. The ball has probability bounded below along the sequence of uniform trees.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped unitInterval ENNReal

namespace BrownianMap

open BGW.ContinuumTrees

private noncomputable def q14 : I := ⟨1 / 4, by constructor <;> norm_num⟩
private noncomputable def q38 : I := ⟨3 / 8, by constructor <;> norm_num⟩
private noncomputable def q58 : I := ⟨5 / 8, by constructor <;> norm_num⟩

private lemma q14_val : (q14 : ℝ) = 1 / 4 := rfl
private lemma q38_val : (q38 : ℝ) = 3 / 8 := rfl
private lemma q58_val : (q58 : ℝ) = 5 / 8 := rfl

private noncomputable def templateE : C(I, ℝ) where
  toFun t := max (min (8 * (t : ℝ)) (4 - 8 * (t : ℝ)))
    (min (4 * (t : ℝ) - 1 / 2) ((16 / 3) * (1 - (t : ℝ))))
  continuous_toFun := by fun_prop

private lemma templateE_of_le_quarter (t : I) (ht : (t : ℝ) ≤ 1 / 4) :
    templateE t = 8 * (t : ℝ) := by
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  have hmin1 : min (8 * (t : ℝ)) (4 - 8 * (t : ℝ)) = 8 * (t : ℝ) := by
    apply min_eq_left; linarith
  have hmin2 : min (4 * (t : ℝ) - 1 / 2) ((16 / 3) * (1 - (t : ℝ))) ≤ 4 * (t : ℝ) - 1 / 2 :=
    min_le_left _ _
  have hle : 4 * (t : ℝ) - 1 / 2 ≤ 8 * (t : ℝ) := by linarith
  change max (min (8 * (t : ℝ)) (4 - 8 * (t : ℝ)))
    (min (4 * (t : ℝ) - 1 / 2) ((16 / 3) * (1 - (t : ℝ)))) = 8 * (t : ℝ)
  rw [hmin1, max_eq_left (le_trans hmin2 hle)]

private lemma templateE_of_quarter_le_eighth (t : I) (h1 : 1 / 4 ≤ (t : ℝ))
    (h2 : (t : ℝ) ≤ 3 / 8) : templateE t = 4 - 8 * (t : ℝ) := by
  have hmin1 : min (8 * (t : ℝ)) (4 - 8 * (t : ℝ)) = 4 - 8 * (t : ℝ) := by
    apply min_eq_right; linarith
  have hmin2 : min (4 * (t : ℝ) - 1 / 2) ((16 / 3) * (1 - (t : ℝ))) = 4 * (t : ℝ) - 1 / 2 := by
    apply min_eq_left
    linarith
  have hmax : 4 * (t : ℝ) - 1 / 2 ≤ 4 - 8 * (t : ℝ) := by linarith
  change max (min (8 * (t : ℝ)) (4 - 8 * (t : ℝ)))
    (min (4 * (t : ℝ) - 1 / 2) ((16 / 3) * (1 - (t : ℝ)))) = 4 - 8 * (t : ℝ)
  rw [hmin1, hmin2, max_eq_left hmax]

private lemma templateE_of_three_eighths_le_five_eighths (t : I) (h1 : 3 / 8 ≤ (t : ℝ))
    (h2 : (t : ℝ) ≤ 5 / 8) : templateE t = 4 * (t : ℝ) - 1 / 2 := by
  have hmin1 : min (8 * (t : ℝ)) (4 - 8 * (t : ℝ)) = 4 - 8 * (t : ℝ) := by
    apply min_eq_right; linarith
  have hmin2 : min (4 * (t : ℝ) - 1 / 2) ((16 / 3) * (1 - (t : ℝ))) = 4 * (t : ℝ) - 1 / 2 := by
    apply min_eq_left
    linarith
  have hmax : 4 - 8 * (t : ℝ) ≤ 4 * (t : ℝ) - 1 / 2 := by linarith
  change max (min (8 * (t : ℝ)) (4 - 8 * (t : ℝ)))
    (min (4 * (t : ℝ) - 1 / 2) ((16 / 3) * (1 - (t : ℝ)))) = 4 * (t : ℝ) - 1 / 2
  rw [hmin1, hmin2, max_eq_right hmax]

private lemma templateE_of_five_eighths_le (t : I) (h1 : 5 / 8 ≤ (t : ℝ)) :
    templateE t = (16 / 3) * (1 - (t : ℝ)) := by
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  have hmin1 : min (8 * (t : ℝ)) (4 - 8 * (t : ℝ)) = 4 - 8 * (t : ℝ) := by
    apply min_eq_right; linarith
  have hmin2 : min (4 * (t : ℝ) - 1 / 2) ((16 / 3) * (1 - (t : ℝ))) =
      (16 / 3) * (1 - (t : ℝ)) := by
    apply min_eq_right; linarith
  have h1le : 4 - 8 * (t : ℝ) ≤ (16 / 3) * (1 - (t : ℝ)) := by linarith
  change max (min (8 * (t : ℝ)) (4 - 8 * (t : ℝ)))
    (min (4 * (t : ℝ) - 1 / 2) ((16 / 3) * (1 - (t : ℝ)))) = (16 / 3) * (1 - (t : ℝ))
  rw [hmin1, hmin2, max_eq_right h1le]

private lemma templateE_q14 : templateE q14 = 2 := by
  rw [templateE_of_le_quarter q14 (by norm_num [q14])]; norm_num [q14]

private lemma templateE_q38 : templateE q38 = 1 := by
  rw [templateE_of_quarter_le_eighth q38 (by norm_num [q38]) (by norm_num [q38])]; norm_num [q38]

private lemma templateE_q58 : templateE q58 = 2 := by
  rw [templateE_of_three_eighths_le_five_eighths q58 (by norm_num [q58]) (by norm_num [q58])]
  norm_num [q58]

private lemma templateE_zero : templateE 0 = 0 := by
  rw [templateE_of_le_quarter 0 (by norm_num)]; norm_num

private lemma templateE_one : templateE 1 = 0 := by
  rw [templateE_of_five_eighths_le 1 (by norm_num)]; norm_num

private lemma templateE_nonneg (t : I) : 0 ≤ templateE t := by
  rcases le_or_gt (t : ℝ) (1 / 4) with h | h
  · rw [templateE_of_le_quarter t h]; linarith [t.2.1]
  · rcases le_or_gt (t : ℝ) (3 / 8) with h2 | h2
    · rw [templateE_of_quarter_le_eighth t h.le h2]; linarith
    · rcases le_or_gt (t : ℝ) (5 / 8) with h3 | h3
      · rw [templateE_of_three_eighths_le_five_eighths t h2.le h3]; linarith
      · rw [templateE_of_five_eighths_le t h3.le]; linarith [t.2.2]

private lemma templateE_le_two (t : I) : templateE t ≤ 2 := by
  rcases le_or_gt (t : ℝ) (1 / 4) with h | h
  · rw [templateE_of_le_quarter t h]; linarith
  · rcases le_or_gt (t : ℝ) (3 / 8) with h2 | h2
    · rw [templateE_of_quarter_le_eighth t h.le h2]; linarith
    · rcases le_or_gt (t : ℝ) (5 / 8) with h3 | h3
      · rw [templateE_of_three_eighths_le_five_eighths t h2.le h3]; linarith
      · rw [templateE_of_five_eighths_le t h3.le]; linarith [t.2.1]

private lemma intervalMin_eq_of_le {g : C(I, ℝ)} {s t : I} (hst : s ≤ t) {a : ℝ}
    (hle : ∀ r ∈ Icc s t, a ≤ g r) (hex : ∃ r ∈ Icc s t, g r = a) :
    Coding.intervalMin g s t = a := by
  obtain ⟨r0, hr0, hgr0⟩ := hex
  refine le_antisymm ?_ (Coding.le_intervalMin g s t ?_)
  · rw [← hgr0]
    exact Coding.intervalMin_le g s t (by rwa [Set.uIcc_of_le hst])
  · intro r hr
    rw [Set.uIcc_of_le hst] at hr
    exact hle r hr

private lemma intervalMin_eq_of_ge {g : C(I, ℝ)} {s t : I} (hts : t ≤ s) {a : ℝ}
    (hle : ∀ r ∈ Icc t s, a ≤ g r) (hex : ∃ r ∈ Icc t s, g r = a) :
    Coding.intervalMin g s t = a := by
  rw [Coding.intervalMin_comm]
  exact intervalMin_eq_of_le hts hle hex

private lemma intervalMin_q14_of_le_eighth {t : I} (ht : (t : ℝ) ≤ 1 / 8) :
    Coding.intervalMin templateE q14 t = templateE t := by
  have hle : t ≤ q14 := Subtype.coe_le_coe.mp (show (t : ℝ) ≤ (q14 : ℝ) by rw [q14_val]; linarith)
  refine intervalMin_eq_of_ge (s := q14) (t := t) hle ?_ ⟨t, ⟨le_rfl, hle⟩, rfl⟩
  intro r hr
  have htr : (t : ℝ) ≤ (r : ℝ) := Subtype.coe_le_coe.mpr hr.1
  have hr1 : (r : ℝ) ≤ 1 / 4 := by
    have := Subtype.coe_le_coe.mpr hr.2
    simpa [q14_val] using this
  rw [templateE_of_le_quarter r hr1, templateE_of_le_quarter t (by linarith)]
  linarith

private lemma intervalMin_q38_of_le_eighth {t : I} (ht : (t : ℝ) ≤ 1 / 8) :
    Coding.intervalMin templateE q38 t = templateE t := by
  have hle : t ≤ q38 := Subtype.coe_le_coe.mp (show (t : ℝ) ≤ (q38 : ℝ) by rw [q38_val]; linarith)
  refine intervalMin_eq_of_ge (s := q38) (t := t) hle ?_ ⟨t, ⟨le_rfl, hle⟩, rfl⟩
  intro r hr
  have htr : (t : ℝ) ≤ (r : ℝ) := Subtype.coe_le_coe.mpr hr.1
  have hrs : (r : ℝ) ≤ 3 / 8 := by
    have := Subtype.coe_le_coe.mpr hr.2
    simpa [q38_val] using this
  rw [templateE_of_le_quarter t (by linarith)]
  rcases le_or_gt (r : ℝ) (1 / 4) with hr1 | hr1
  · rw [templateE_of_le_quarter r hr1]; linarith
  · rw [templateE_of_quarter_le_eighth r hr1.le hrs]; linarith

private lemma intervalMin_q58_of_le_eighth {t : I} (ht : (t : ℝ) ≤ 1 / 8) :
    Coding.intervalMin templateE q58 t = templateE t := by
  have hle : t ≤ q58 := Subtype.coe_le_coe.mp (show (t : ℝ) ≤ (q58 : ℝ) by rw [q58_val]; linarith)
  refine intervalMin_eq_of_ge (s := q58) (t := t) hle ?_ ⟨t, ⟨le_rfl, hle⟩, rfl⟩
  intro r hr
  have htr : (t : ℝ) ≤ (r : ℝ) := Subtype.coe_le_coe.mpr hr.1
  have hrs : (r : ℝ) ≤ 5 / 8 := by
    have := Subtype.coe_le_coe.mpr hr.2
    simpa [q58_val] using this
  rw [templateE_of_le_quarter t (by linarith)]
  rcases le_or_gt (r : ℝ) (1 / 4) with hr1 | hr1
  · rw [templateE_of_le_quarter r hr1]; linarith
  · rcases le_or_gt (r : ℝ) (3 / 8) with hr2 | hr2
    · rw [templateE_of_quarter_le_eighth r hr1.le hr2]; linarith
    · rw [templateE_of_three_eighths_le_five_eighths r hr2.le hrs]; linarith

private lemma intervalMin_q38_of_eighth_le_three_eighths {t : I}
    (ht1 : 1 / 8 ≤ (t : ℝ)) (ht2 : (t : ℝ) ≤ 3 / 8) :
    Coding.intervalMin templateE q38 t = 1 := by
  have hle : t ≤ q38 := Subtype.coe_le_coe.mp (show (t : ℝ) ≤ (q38 : ℝ) by rw [q38_val]; exact ht2)
  refine intervalMin_eq_of_ge (s := q38) (t := t) hle ?_
    ⟨q38, ⟨hle, le_rfl⟩, templateE_q38⟩
  intro r hr
  have htr : (t : ℝ) ≤ (r : ℝ) := Subtype.coe_le_coe.mpr hr.1
  have hr1 : (1 : ℝ) / 8 ≤ (r : ℝ) := by linarith
  have hr2 : (r : ℝ) ≤ 3 / 8 := by
    have := Subtype.coe_le_coe.mpr hr.2
    simpa [q38_val] using this
  rcases le_or_gt (r : ℝ) (1 / 4) with h | h
  · rw [templateE_of_le_quarter r h]; linarith
  · rw [templateE_of_quarter_le_eighth r h.le hr2]; linarith

private lemma intervalMin_q14_of_eighth_le_three_eighths {t : I}
    (ht2 : (t : ℝ) ≤ 3 / 8) :
    Coding.intervalMin templateE q14 t = templateE t := by
  rcases le_or_gt (t : ℝ) (1 / 4) with ht | ht
  · have hle : t ≤ q14 := Subtype.coe_le_coe.mp (show (t : ℝ) ≤ (q14 : ℝ) by rw [q14_val]; exact ht)
    refine intervalMin_eq_of_ge (s := q14) (t := t) hle ?_
      ⟨t, ⟨le_rfl, hle⟩, rfl⟩
    intro r hr
    have htr : (t : ℝ) ≤ (r : ℝ) := Subtype.coe_le_coe.mpr hr.1
    have hr1 : (r : ℝ) ≤ 1 / 4 := by
      have := Subtype.coe_le_coe.mpr hr.2
      simpa [q14_val] using this
    rw [templateE_of_le_quarter r hr1, templateE_of_le_quarter t ht]
    linarith
  · have hle : q14 ≤ t :=
      Subtype.coe_le_coe.mp (show (q14 : ℝ) ≤ (t : ℝ) by rw [q14_val]; exact ht.le)
    refine intervalMin_eq_of_le (s := q14) (t := t) hle ?_ ⟨t, ⟨hle, le_rfl⟩, rfl⟩
    intro r hr
    have hru : (r : ℝ) ≤ (t : ℝ) := Subtype.coe_le_coe.mpr hr.2
    have hr1 : (1 : ℝ) / 4 ≤ (r : ℝ) := by
      have := Subtype.coe_le_coe.mpr hr.1
      simpa [q14_val] using this
    rw [templateE_of_quarter_le_eighth r hr1 (by linarith),
      templateE_of_quarter_le_eighth t ht.le ht2]
    linarith

private lemma intervalMin_q58_of_eighth_le_three_eighths {t : I}
    (ht1 : 1 / 8 ≤ (t : ℝ)) (ht2 : (t : ℝ) ≤ 3 / 8) :
    Coding.intervalMin templateE q58 t = 1 := by
  have hle : t ≤ q58 := Subtype.coe_le_coe.mp (show (t : ℝ) ≤ (q58 : ℝ) by rw [q58_val]; linarith)
  refine intervalMin_eq_of_ge (s := q58) (t := t) hle ?_
    ⟨q38, ⟨Subtype.coe_le_coe.mp (show (t : ℝ) ≤ (q38 : ℝ) by rw [q38_val]; exact ht2),
      Subtype.coe_le_coe.mp
        (show (q38 : ℝ) ≤ (q58 : ℝ) by rw [q38_val, q58_val]; norm_num)⟩,
      templateE_q38⟩
  intro r hr
  have htr : (t : ℝ) ≤ (r : ℝ) := Subtype.coe_le_coe.mpr hr.1
  have hr1 : (1 : ℝ) / 8 ≤ (r : ℝ) := by linarith
  have hr2 : (r : ℝ) ≤ 5 / 8 := by
    have := Subtype.coe_le_coe.mpr hr.2
    simpa [q58_val] using this
  rcases le_or_gt (r : ℝ) (1 / 4) with h | h
  · rw [templateE_of_le_quarter r h]; linarith
  · rcases le_or_gt (r : ℝ) (3 / 8) with h2 | h2
    · rw [templateE_of_quarter_le_eighth r h.le h2]; linarith
    · rw [templateE_of_three_eighths_le_five_eighths r h2.le hr2]; linarith

private lemma intervalMin_q38_of_three_eighths_le_five_eighths {t : I}
    (ht1 : 3 / 8 ≤ (t : ℝ)) (ht2 : (t : ℝ) ≤ 5 / 8) :
    Coding.intervalMin templateE q38 t = 1 := by
  have hle : q38 ≤ t := Subtype.coe_le_coe.mp (show (q38 : ℝ) ≤ (t : ℝ) by rw [q38_val]; exact ht1)
  refine intervalMin_eq_of_le (s := q38) (t := t) hle ?_
    ⟨q38, ⟨le_rfl, hle⟩, templateE_q38⟩
  intro r hr
  have hru : (r : ℝ) ≤ (t : ℝ) := Subtype.coe_le_coe.mpr hr.2
  have hr1 : (3 : ℝ) / 8 ≤ (r : ℝ) := by
    have := Subtype.coe_le_coe.mpr hr.1
    simpa [q38_val] using this
  have hr2 : (r : ℝ) ≤ 5 / 8 := by linarith
  rw [templateE_of_three_eighths_le_five_eighths r hr1 hr2]; linarith

private lemma intervalMin_q14_of_three_eighths_le_five_eighths {t : I}
    (ht1 : 3 / 8 ≤ (t : ℝ)) (ht2 : (t : ℝ) ≤ 5 / 8) :
    Coding.intervalMin templateE q14 t = 1 := by
  have hle : q14 ≤ t := Subtype.coe_le_coe.mp (show (q14 : ℝ) ≤ (t : ℝ) by rw [q14_val]; linarith)
  refine intervalMin_eq_of_le (s := q14) (t := t) hle ?_
    ⟨q38, ⟨Subtype.coe_le_coe.mp (show (q14 : ℝ) ≤ (q38 : ℝ) by rw [q14_val, q38_val]; norm_num),
      Subtype.coe_le_coe.mp (show (q38 : ℝ) ≤ (t : ℝ) by rw [q38_val]; exact ht1)⟩, templateE_q38⟩
  intro r hr
  have hru : (r : ℝ) ≤ (t : ℝ) := Subtype.coe_le_coe.mpr hr.2
  have hr1 : (1 : ℝ) / 4 ≤ (r : ℝ) := by
    have := Subtype.coe_le_coe.mpr hr.1
    simpa [q14_val] using this
  have hr2 : (r : ℝ) ≤ 5 / 8 := by linarith
  rcases le_or_gt (r : ℝ) (3 / 8) with h | h
  · rw [templateE_of_quarter_le_eighth r hr1 h]; linarith
  · rw [templateE_of_three_eighths_le_five_eighths r h.le hr2]; linarith

private lemma intervalMin_q58_of_three_eighths_le_five_eighths {t : I}
    (ht1 : 3 / 8 ≤ (t : ℝ)) (ht2 : (t : ℝ) ≤ 5 / 8) :
    Coding.intervalMin templateE q58 t = templateE t := by
  have hle : t ≤ q58 := Subtype.coe_le_coe.mp (show (t : ℝ) ≤ (q58 : ℝ) by rw [q58_val]; exact ht2)
  refine intervalMin_eq_of_ge (s := q58) (t := t) hle ?_ ⟨t, ⟨le_rfl, hle⟩, rfl⟩
  intro r hr
  have htr : (t : ℝ) ≤ (r : ℝ) := Subtype.coe_le_coe.mpr hr.1
  have hr1 : (3 : ℝ) / 8 ≤ (r : ℝ) := by linarith
  have hr2 : (r : ℝ) ≤ 5 / 8 := by
    have := Subtype.coe_le_coe.mpr hr.2
    simpa [q58_val] using this
  rw [templateE_of_three_eighths_le_five_eighths r hr1 hr2,
    templateE_of_three_eighths_le_five_eighths t ht1 ht2]
  linarith

private lemma continuous_intervalMin_templateE_left (u : I) :
    Continuous (fun t : I => Coding.intervalMin templateE u t) := by
  have h : Continuous ((fun p : I × I => Coding.intervalMin templateE p.1 p.2) ∘
      (fun t : I => (u, t))) :=
    (Coding.continuous_intervalMin templateE).comp (by continuity)
  exact h

private noncomputable def templateZ (d : ℝ) : C(I, ℝ) where
  toFun t := d * (4 * Coding.intervalMin templateE q38 t -
    Coding.intervalMin templateE q14 t - 3 * Coding.intervalMin templateE q58 t)
  continuous_toFun := by
    have h38 := continuous_intervalMin_templateE_left q38
    have h14 := continuous_intervalMin_templateE_left q14
    have h58 := continuous_intervalMin_templateE_left q58
    exact continuous_const.mul
      (((continuous_const.mul h38).sub h14).sub (continuous_const.mul h58))

private lemma templateZ_of_le_eighth (d : ℝ) {t : I} (ht : (t : ℝ) ≤ 1 / 8) :
    templateZ d t = 0 := by
  change d * (4 * Coding.intervalMin templateE q38 t -
    Coding.intervalMin templateE q14 t - 3 * Coding.intervalMin templateE q58 t) = 0
  rw [intervalMin_q38_of_le_eighth ht, intervalMin_q14_of_le_eighth ht,
    intervalMin_q58_of_le_eighth ht]
  ring

private lemma templateZ_of_eighth_le_three_eighths (d : ℝ) {t : I}
    (ht1 : 1 / 8 ≤ (t : ℝ)) (ht2 : (t : ℝ) ≤ 3 / 8) :
    templateZ d t = -d * (templateE t - 1) := by
  change d * (4 * Coding.intervalMin templateE q38 t -
    Coding.intervalMin templateE q14 t - 3 * Coding.intervalMin templateE q58 t) = _
  rw [intervalMin_q38_of_eighth_le_three_eighths ht1 ht2,
    intervalMin_q14_of_eighth_le_three_eighths ht2,
    intervalMin_q58_of_eighth_le_three_eighths ht1 ht2]
  ring

private lemma templateZ_of_three_eighths_le_five_eighths (d : ℝ) {t : I}
    (ht1 : 3 / 8 ≤ (t : ℝ)) (ht2 : (t : ℝ) ≤ 5 / 8) :
    templateZ d t = -3 * d * (templateE t - 1) := by
  change d * (4 * Coding.intervalMin templateE q38 t -
    Coding.intervalMin templateE q14 t - 3 * Coding.intervalMin templateE q58 t) = _
  rw [intervalMin_q38_of_three_eighths_le_five_eighths ht1 ht2,
    intervalMin_q14_of_three_eighths_le_five_eighths ht1 ht2,
    intervalMin_q58_of_three_eighths_le_five_eighths ht1 ht2]
  ring

private lemma templateZ_q14 (d : ℝ) : templateZ d q14 = -d := by
  rw [templateZ_of_eighth_le_three_eighths d (by norm_num [q14]) (by norm_num [q14]),
    templateE_q14]
  ring

private lemma templateZ_q58 (d : ℝ) : templateZ d q58 = -3 * d := by
  rw [templateZ_of_three_eighths_le_five_eighths d (by norm_num [q58]) (by norm_num [q58]),
    templateE_q58]
  ring

private lemma templateZ_ge_neg_d (d : ℝ) (hd : 0 ≤ d) {t : I}
    (ht1 : 1 / 8 ≤ (t : ℝ)) (ht2 : (t : ℝ) ≤ 3 / 8) :
    -d ≤ templateZ d t := by
  rw [templateZ_of_eighth_le_three_eighths d ht1 ht2]
  have hE : templateE t ≤ 2 := templateE_le_two t
  have h : 0 ≤ d * (2 - templateE t) := mul_nonneg hd (by linarith)
  linarith

private lemma templateZ_ge_of_le_eighth_and_le (d s : ℝ) (hd : 0 ≤ d) (hs : 0 ≤ s)
    {t a : I} (hta : t ≤ a) (ha : (a : ℝ) ≤ 1 / 4) (hEa : templateE a ≤ 1 + s) :
    -d * s ≤ templateZ d t := by
  have hta' : (t : ℝ) ≤ (a : ℝ) := Subtype.coe_le_coe.mpr hta
  have htq : (t : ℝ) ≤ 1 / 4 := by linarith
  rcases le_or_gt (t : ℝ) (1 / 8) with ht8 | ht8
  · rw [templateZ_of_le_eighth d ht8]
    have : 0 ≤ d * s := mul_nonneg hd hs
    linarith
  · rw [templateZ_of_eighth_le_three_eighths d ht8.le (by linarith)]
    have hEt : templateE t ≤ 1 + s := by
      rw [templateE_of_le_quarter t htq]
      rw [templateE_of_le_quarter a ha] at hEa
      linarith
    have h : 0 ≤ d * (s - (templateE t - 1)) := mul_nonneg hd (by linarith)
    linarith

private lemma templateZ_ge_of_quarter_le_three_eighths (d s : ℝ) (hd : 0 ≤ d)
    {t b : I} (hbt : b ≤ t) (hb : 1 / 4 ≤ (b : ℝ)) (ht : (t : ℝ) ≤ 3 / 8)
    (hEb : templateE b ≤ 1 + s) :
    -d * s ≤ templateZ d t := by
  have hbt' : (b : ℝ) ≤ (t : ℝ) := Subtype.coe_le_coe.mpr hbt
  have ht1 : 1 / 8 ≤ (t : ℝ) := by linarith
  rw [templateZ_of_eighth_le_three_eighths d ht1 ht]
  have hEt : templateE t ≤ 1 + s := by
    have hb3 : (b : ℝ) ≤ 3 / 8 := by linarith
    rw [templateE_of_quarter_le_eighth t (by linarith) ht]
    rw [templateE_of_quarter_le_eighth b hb hb3] at hEb
    linarith
  have h : 0 ≤ d * (s - (templateE t - 1)) := mul_nonneg hd (by linarith)
  linarith

private lemma templateZ_ge_of_three_eighths_le_tau (d ε ρ : ℝ) (hd : 0 ≤ d)
    (hερ : 3 * ε / 4 ≤ 2 * ε + ρ) (hε1 : ε ≤ 1)
    {t : I} (ht1 : 3 / 8 ≤ (t : ℝ)) (ht2 : (t : ℝ) ≤ 3 / 8 + ε / 16) :
    -d * (2 * ε + ρ) ≤ templateZ d t := by
  have ht3 : (t : ℝ) ≤ 5 / 8 := by linarith
  rw [templateZ_of_three_eighths_le_five_eighths d ht1 ht3]
  have hEt : templateE t ≤ 1 + ε / 4 := by
    rw [templateE_of_three_eighths_le_five_eighths t ht1 ht3]
    linarith
  have hE1 : templateE t - 1 ≤ ε / 4 := by linarith
  have h1 : 3 * d * (templateE t - 1) ≤ 3 * d * (ε / 4) :=
    mul_le_mul_of_nonneg_left hE1 (by linarith)
  have h2 : 3 * d * (ε / 4) ≤ d * (2 * ε + ρ) := by
    have := mul_le_mul_of_nonneg_left hερ hd
    linarith
  linarith

private lemma abs_sub_lt_of_dist_lt {f g : C(I, ℝ)} {ρ : ℝ} (h : dist f g < ρ) (t : I) :
    |f t - g t| < ρ := by
  have h1 := ContinuousMap.dist_apply_le_dist (f := f) (g := g) t
  rw [Real.dist_eq] at h1
  exact lt_of_le_of_lt h1 h

private lemma lt_add_of_abs_sub_lt {a b ρ : ℝ} (h : |a - b| < ρ) : a < b + ρ := by
  have := (abs_lt.mp h).2
  linarith

private lemma sub_lt_of_abs_sub_lt {a b ρ : ℝ} (h : |a - b| < ρ) : b - ρ < a := by
  have := (abs_lt.mp h).1
  linarith

private lemma scaledTripleLaw_map_code' (n : ℕ) :
    (scaledTripleLaw n).map
      (fun x : C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ) => (x.1, x.2.1)) =
      scaledCodeLaw n := by
  have hmeas : Measurable
      (fun x : C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ) => (x.1, x.2.1)) := by
    exact measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hdiscrete : Measurable (fun T : IncrementTreeWithEdges n => T.scaledTriple) :=
    .of_discrete
  rw [scaledTripleLaw, scaledCodeLaw]
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map hmeas hdiscrete]
  rfl

private lemma q14_ne_q38 : q14 ≠ q38 := by
  intro h; have := congrArg Subtype.val h; rw [q14_val, q38_val] at this; norm_num at this
private lemma q38_ne_q58 : q38 ≠ q58 := by
  intro h; have := congrArg Subtype.val h; rw [q38_val, q58_val] at this; norm_num at this
private lemma q14_ne_q58 : q14 ≠ q58 := by
  intro h; have := congrArg Subtype.val h; rw [q14_val, q58_val] at this; norm_num at this

private lemma template_mem_support {d : ℝ} {μ : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))}
    (hμ : IsScaledCodeLimit μ) :
    (templateE, templateZ d) ∈ (μ : Measure (C(I, ℝ) × C(I, ℝ))).support := by
  classical
  let s : Finset I := {q14, q38, q58}
  let a : I → ℝ := fun u =>
    if u = q38 then 4 * d else if u = q14 then -d else if u = q58 then -3 * d else 0
  refine hμ.mk_mem_support templateE_zero templateE_one templateE_nonneg s a ?_
  intro t
  change d * (4 * Coding.intervalMin templateE q38 t -
    Coding.intervalMin templateE q14 t - 3 * Coding.intervalMin templateE q58 t) = _
  have hsum : ∑ u ∈ s, a u * Coding.intervalMin templateE u t =
      (-d) * Coding.intervalMin templateE q14 t +
        4 * d * Coding.intervalMin templateE q38 t +
          (-3 * d) * Coding.intervalMin templateE q58 t := by
    simp only [s]
    rw [Finset.sum_insert (by simp [q14_ne_q38, q14_ne_q58]),
      Finset.sum_insert (by simp [q38_ne_q58]), Finset.sum_singleton]
    simp [a, q14_ne_q38, Ne.symm q38_ne_q58, Ne.symm q14_ne_q58]
    ring
  rw [hsum]
  ring

private lemma exists_strictMono_forall_of_frequently_atTop
    {P : ℕ → ℕ → Prop} (hP : ∀ m, ∃ᶠ k in atTop, P m k) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ m, P m (k m) := by
  have hge : ∀ m N, ∃ k, N ≤ k ∧ P m k := fun m N =>
    (Filter.frequently_atTop.1 (hP m)) N
  let k : ℕ → ℕ := fun m => Nat.rec (motive := fun _ => ℕ)
    (Classical.choose (hge 0 0))
    (fun m prev => Classical.choose (hge (m + 1) (prev + 1))) m
  have hk_succ (m : ℕ) :
      k (m + 1) = Classical.choose (hge (m + 1) (k m + 1)) := rfl
  have hk_lt (m : ℕ) : k m < k (m + 1) := by
    rw [hk_succ]
    exact Nat.lt_of_succ_le (Classical.choose_spec (hge (m + 1) (k m + 1))).1
  have hk_spec (m : ℕ) : P m (k m) := by
    cases m with
    | zero => exact (Classical.choose_spec (hge 0 0)).2
    | succ m => rw [hk_succ]; exact (Classical.choose_spec (hge (m + 1) (k m + 1))).2
  exact ⟨k, strictMono_nat_of_lt_succ hk_lt, hk_spec⟩

private lemma exists_pos_lower_measure (d : ℝ) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ p : ℝ≥0∞, 0 < p ∧ ∀ᶠ n in atTop,
      p ≤ (scaledCodeLaw n : Measure (C(I, ℝ) × C(I, ℝ)))
        (Metric.ball (templateE, templateZ d) ρ) := by
  classical
  let U : Set (C(I, ℝ) × C(I, ℝ)) := Metric.ball (templateE, templateZ d) ρ
  have hUopen : IsOpen U := Metric.isOpen_ball
  have hmemU : (templateE, templateZ d) ∈ U := Metric.mem_ball.mpr (by simpa using hρ)
  by_contra hneg
  have hfreq : ∀ k : ℕ, ∃ᶠ n in atTop,
      (scaledCodeLaw n : Measure (C(I, ℝ) × C(I, ℝ))) U <
        ((k : ℝ≥0∞) + 1)⁻¹ := by
    intro k
    have hk : (0 : ℝ≥0∞) < ((k : ℝ≥0∞) + 1)⁻¹ := by simp
    have hnot : ¬ ∀ᶠ n in atTop,
        ((k : ℝ≥0∞) + 1)⁻¹ ≤
          (scaledCodeLaw n : Measure (C(I, ℝ) × C(I, ℝ))) U := by
      intro hev
      exact hneg ⟨((k : ℝ≥0∞) + 1)⁻¹, hk, hev⟩
    simpa only [not_le] using Filter.not_eventually.mp hnot
  let P : ℕ → ℕ → Prop := fun m n =>
    (scaledCodeLaw n : Measure (C(I, ℝ) × C(I, ℝ))) U < ((m : ℝ≥0∞) + 1)⁻¹
  obtain ⟨φ, hφmono, hφP⟩ :=
    exists_strictMono_forall_of_frequently_atTop (P := P) (by simpa [P] using hfreq)
  have hφtop : Tendsto φ atTop atTop := hφmono.tendsto_atTop
  obtain ⟨ψ, hψ, π, hπ, hlim⟩ := exists_isScaledTripleLimit hφtop
  let proj : C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ) → C(I, ℝ) × C(I, ℝ) :=
    fun x => (x.1, x.2.1)
  have hproj_cont : Continuous proj :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have hproj_meas : Measurable proj :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hpre_open : IsOpen (proj ⁻¹' U) := hUopen.preimage hproj_cont
  let μ : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ)) := π.map proj
  have hμ : IsScaledCodeLimit μ := by
    change IsScaledCodeLimit (π.map fun x => (x.1, x.2.1))
    exact hπ.isScaledCodeLimit
  have hsupp : (templateE, templateZ d) ∈ (μ : Measure (C(I, ℝ) × C(I, ℝ))).support :=
    template_mem_support hμ
  have hμU_pos : (0 : ℝ≥0∞) < (μ : Measure (C(I, ℝ) × C(I, ℝ))) U :=
    (Measure.mem_support_iff_forall (μ := (μ : Measure _)) (templateE, templateZ d)).1 hsupp U
      (hUopen.mem_nhds hmemU)
  have hμU_eq : (μ : Measure (C(I, ℝ) × C(I, ℝ))) U =
      (π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))) (proj ⁻¹' U) := by
    change ((π.map proj : ProbabilityMeasure _) : Measure _) U = _
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hproj_meas hUopen.measurableSet]
  have hport := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim hpre_open
  have hterm (k : ℕ) :
      (scaledCodeLaw (φ (ψ k)) : Measure (C(I, ℝ) × C(I, ℝ))) U =
        (scaledTripleLaw (φ (ψ k)) : Measure _) (proj ⁻¹' U) := by
    conv_lhs => rw [← scaledTripleLaw_map_code' (φ (ψ k))]
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hproj_meas hUopen.measurableSet]
  have hlim0 : Tendsto (fun m : ℕ => ((m : ℝ≥0∞) + 1)⁻¹) atTop (nhds 0) := by
    have h := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    have h' : (fun m : ℕ => ((m : ℝ≥0∞) + 1)⁻¹) =
        ((fun n : ℕ => ((n : ℝ≥0∞))⁻¹) ∘ fun a : ℕ => a + 1) := by
      funext m
      simp only [Function.comp_apply]
      congr 1
      push_cast
      rfl
    rw [h']
    exact h
  have hbound_tend : Tendsto (fun k : ℕ => ((ψ k : ℝ≥0∞) + 1)⁻¹) atTop (nhds 0) :=
    hlim0.comp hψ.tendsto_atTop
  have hg_le : ∀ k : ℕ,
      (scaledTripleLaw (φ (ψ k)) : Measure _) (proj ⁻¹' U) ≤
        ((ψ k : ℝ≥0∞) + 1)⁻¹ := by
    intro k
    rw [← hterm k]
    exact (hφP (ψ k)).le
  have hlim_le : atTop.liminf (fun k : ℕ =>
      (scaledTripleLaw (φ (ψ k)) : Measure _) (proj ⁻¹' U)) ≤ 0 := by
    have h1 := liminf_le_liminf (f := atTop)
      (u := fun k : ℕ => ((ψ k : ℝ≥0∞) + 1)⁻¹)
      (v := fun k : ℕ => (scaledTripleLaw (φ (ψ k)) : Measure _) (proj ⁻¹' U))
      (Eventually.of_forall hg_le)
    rw [hbound_tend.liminf_eq] at h1
    exact h1
  have hle0 : (π : Measure _) (proj ⁻¹' U) ≤ 0 := hport.trans hlim_le
  rw [← hμU_eq] at hle0
  exact (not_lt_of_ge hle0) hμU_pos

/-- **Low blocks of all depths appear with a positive probability.** There is an event `U` for the
rescaled code of a uniform tree, of probability bounded below, on which all intervals around a
fixed time `c` that end at a level between `h₁` and `h₂`, and are above it, are low blocks of a
given depth `d`, up to `w`, and of a macroscopic size. -/
theorem exists_lowBlock_template {d w lam : ℝ} (hw : 0 < w) (hlam : 0 < lam) (hd : lam < d) :
    ∃ (τ c : I) (h₁ h₂ κ : ℝ) (p : ℝ≥0∞) (U : Set (C(I, ℝ) × C(I, ℝ))),
      0 < h₁ ∧ h₁ < h₂ ∧ 0 < κ ∧ 0 < p ∧
      (∀ᶠ n in atTop, p ≤ (uniformLaw (IncrementTreeWithEdges n) :
        Measure (IncrementTreeWithEdges n)) {T | T.scaledCode ∈ U}) ∧
      ∀ e z : C(I, ℝ), (e, z) ∈ U → e 0 < h₁ ∧ h₂ < e c ∧ e 1 < h₁ ∧ (∀ s, e s ≤ 3) ∧
        ∀ a b : I, a ≤ c → c ≤ b → e a = e b → h₁ ≤ e a → e a ≤ h₂ →
          (∀ r ∈ Icc a b, e a ≤ e r) →
          κ ≤ (b : ℝ) - a ∧ (b : ℝ) - a ≤ 1 - κ ∧
            ∃ o m : I, IsLowBlock τ lam e z a b o m ∧ |z a - z o - d| ≤ w := by
  classical
  let ε : ℝ := min (1 / 100) (min ((d - lam) / (20 * (d + 1))) (w / (20 * (d + 1))))
  let ρ : ℝ := ε / 16
  have hdpos : 0 < d := by linarith
  have hd1 : 0 < d + 1 := by linarith
  have hε100 : ε ≤ 1 / 100 := min_le_left _ _
  have hεdl : ε ≤ (d - lam) / (20 * (d + 1)) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hεw : ε ≤ w / (20 * (d + 1)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hεpos : 0 < ε := by
    dsimp [ε]
    refine lt_min (by norm_num) (lt_min ?_ ?_)
    · exact div_pos (by linarith) (by positivity)
    · exact div_pos hw (by positivity)
  have hρeq : ρ = ε / 16 := rfl
  have hρpos : 0 < ρ := by rw [hρeq]; positivity
  have hρ_lt_ε : ρ < ε := by rw [hρeq]; linarith
  have hρ_le_ε : ρ ≤ ε := hρ_lt_ε.le
  have hρ_le_one : ρ ≤ 1 := by
    rw [hρeq]; linarith [hε100]
  have hε_dl_mul : ε * (20 * (d + 1)) ≤ d - lam :=
    (le_div_iff₀ (by positivity : 0 < 20 * (d + 1))).1 hεdl
  have hε_w_mul : ε * (20 * (d + 1)) ≤ w :=
    (le_div_iff₀ (by positivity : 0 < 20 * (d + 1))).1 hεw
  have h2ερ : 2 * ε + ρ ≤ 1 / 2 := by
    rw [hρeq]; linarith [hε100]
  have hcoef : (33 : ℝ) / 16 * d + 1 / 8 ≤ 20 * d + 20 := by linarith
  have hkey1 : d * (2 * ε + ρ) + 2 * ρ ≤ d - lam := by
    have hgoal : d * (2 * ε + ρ) + 2 * ρ = ε * ((33 : ℝ) / 16 * d + 1 / 8) := by
      rw [hρeq]; ring
    have hmul : ε * ((33 : ℝ) / 16 * d + 1 / 8) ≤ ε * (20 * d + 20) :=
      mul_le_mul_of_nonneg_left hcoef hεpos.le
    have h1' : ε * (20 * d + 20) ≤ d - lam := by linarith [hε_dl_mul]
    linarith
  have hkey_w : d * (2 * ε + ρ) + 2 * ρ ≤ w := by
    have hgoal : d * (2 * ε + ρ) + 2 * ρ = ε * ((33 : ℝ) / 16 * d + 1 / 8) := by
      rw [hρeq]; ring
    have hmul : ε * ((33 : ℝ) / 16 * d + 1 / 8) ≤ ε * (20 * d + 20) :=
      mul_le_mul_of_nonneg_left hcoef hεpos.le
    have h1' : ε * (20 * d + 20) ≤ w := by linarith [hε_w_mul]
    linarith
  have hkey2 : lam + 2 * ρ ≤ 2 * d := by
    have h2 : 2 * ρ ≤ ε := by rw [hρeq]; linarith
    have h3 : ε ≤ d - lam := by
      have h4 : ε ≤ ε * (20 * (d + 1)) := by
        have h5 : (1 : ℝ) ≤ 20 * (d + 1) := by linarith
        exact le_mul_of_one_le_right hεpos.le h5
      linarith
    linarith
  let c : I := q14
  let τ : I := ⟨3 / 8 + ε / 16, by constructor <;> nlinarith [hεpos, hε100]⟩
  let h₁ : ℝ := 1 + ε
  let h₂ : ℝ := 1 + 2 * ε
  let κ : ℝ := 1 / 16
  let U : Set (C(I, ℝ) × C(I, ℝ)) := Metric.ball (templateE, templateZ d) ρ
  have hUopen : IsOpen U := Metric.isOpen_ball
  obtain ⟨p, hp0, hp⟩ := exists_pos_lower_measure d ρ hρpos
  refine ⟨τ, c, h₁, h₂, κ, p, U, ?_, ?_, ?_, hp0, ?_, ?_⟩
  · dsimp [h₁]; linarith
  · dsimp [h₁, h₂]; linarith
  · dsimp [κ]; norm_num
  · have hconv (n : ℕ) :
        (scaledCodeLaw n : Measure (C(I, ℝ) × C(I, ℝ))) U =
          (uniformLaw (IncrementTreeWithEdges n) : Measure (IncrementTreeWithEdges n))
            {T | T.scaledCode ∈ U} := by
      rw [scaledCodeLaw, ProbabilityMeasure.toMeasure_map,
        Measure.map_apply (Measurable.of_discrete) hUopen.measurableSet]
      rfl
    filter_upwards [hp] with n hn
    rwa [hconv n] at hn
  · intro e z hez
    have hez' : dist (e, z) (templateE, templateZ d) < ρ := Metric.mem_ball.mp hez
    rw [Prod.dist_eq] at hez'
    have hde : dist e templateE < ρ := lt_of_le_of_lt (le_max_left _ _) hez'
    have hdz : dist z (templateZ d) < ρ := lt_of_le_of_lt (le_max_right _ _) hez'
    have hτ_val : (τ : ℝ) = 3 / 8 + ε / 16 := rfl
    have hc_val : c = q14 := rfl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have h := lt_add_of_abs_sub_lt (abs_sub_lt_of_dist_lt hde 0)
      rw [templateE_zero] at h
      dsimp [h₁]
      linarith
    · have h := sub_lt_of_abs_sub_lt (abs_sub_lt_of_dist_lt hde c)
      have hEc : templateE c = 2 := by rw [hc_val]; exact templateE_q14
      rw [hEc] at h
      dsimp [h₂]
      linarith [h2ερ, h]
    · have h := lt_add_of_abs_sub_lt (abs_sub_lt_of_dist_lt hde 1)
      rw [templateE_one] at h
      dsimp [h₁]
      linarith
    · intro s
      have h := lt_add_of_abs_sub_lt (abs_sub_lt_of_dist_lt hde s)
      have hE2 : templateE s ≤ 2 := templateE_le_two s
      linarith [h, hE2, hρ_le_one]
    · intro a b ha hb heq hha hha2 hcont
      have ha' : (a : ℝ) ≤ 1 / 4 := by
        have h := Subtype.coe_le_coe.mpr ha
        rw [hc_val, q14_val] at h
        exact h
      have hb' : (1 / 4 : ℝ) ≤ (b : ℝ) := by
        have h := Subtype.coe_le_coe.mpr hb
        rw [hc_val, q14_val] at h
        exact h
      have hab : a ≤ b := le_trans ha hb
      have hha' : 1 + ε ≤ e a := by simpa [h₁] using hha
      have hha2' : e a ≤ 1 + 2 * ε := by simpa [h₂] using hha2
      have hEa_lo : 1 + ε - ρ < templateE a := by
        have h := lt_add_of_abs_sub_lt (abs_sub_lt_of_dist_lt hde a)
        linarith
      have hEa_hi : templateE a ≤ 1 + (2 * ε + ρ) := by
        have h := sub_lt_of_abs_sub_lt (abs_sub_lt_of_dist_lt hde a)
        linarith
      have hEb_lo : 1 + ε - ρ < templateE b := by
        have h := lt_add_of_abs_sub_lt (abs_sub_lt_of_dist_lt hde b)
        have heb : 1 + ε ≤ e b := by rw [← heq]; exact hha'
        linarith
      have hEb_hi : templateE b ≤ 1 + (2 * ε + ρ) := by
        have h := sub_lt_of_abs_sub_lt (abs_sub_lt_of_dist_lt hde b)
        have heb : e b ≤ 1 + 2 * ε := by rw [← heq]; exact hha2'
        linarith
      have hEa_eq : templateE a = 8 * (a : ℝ) := templateE_of_le_quarter a ha'
      have ha_ge : (1 / 8 : ℝ) ≤ (a : ℝ) := by
        have h8 : 1 ≤ 8 * (a : ℝ) := by linarith
        linarith
      have ha_le : (a : ℝ) ≤ 1 / 8 + (2 * ε + ρ) / 8 := by
        linarith
      have hb_lt : (b : ℝ) < 3 / 8 := by
        by_contra hnot
        have hb38 : (3 / 8 : ℝ) ≤ (b : ℝ) := by linarith
        have ha38 : a ≤ q38 :=
          Subtype.coe_le_coe.mp (show (a : ℝ) ≤ (q38 : ℝ) by rw [q38_val]; linarith)
        have h38b : q38 ≤ b :=
          Subtype.coe_le_coe.mp (show (q38 : ℝ) ≤ (b : ℝ) by rw [q38_val]; linarith)
        have hle : e a ≤ e q38 := hcont q38 ⟨ha38, h38b⟩
        have hq38 : e q38 < 1 + ρ := by
          have h := lt_add_of_abs_sub_lt (abs_sub_lt_of_dist_lt hde q38)
          rw [templateE_q38] at h
          linarith
        linarith
      have hEb_eq : templateE b = 4 - 8 * (b : ℝ) :=
        templateE_of_quarter_le_eighth b hb' hb_lt.le
      have hb_ge : 3 / 8 - (2 * ε + ρ) / 8 ≤ (b : ℝ) := by linarith
      have hsize_lo : κ ≤ (b : ℝ) - a := by
        dsimp [κ]
        linarith [ha_le, hb_ge, h2ερ]
      have hsize_hi : (b : ℝ) - a ≤ 1 - κ := by
        dsimp [κ]
        linarith [ha_ge, hb_lt.le]
      have hbτ : b ≤ τ :=
        Subtype.coe_le_coe.mp (show (b : ℝ) ≤ (τ : ℝ) by rw [hτ_val]; linarith)
      obtain ⟨o, ho_mem, ho_min⟩ :=
        (isCompact_Icc : IsCompact (Icc a b)).exists_isMinOn ⟨a, ⟨le_rfl, hab⟩⟩
          z.continuous.continuousOn
      obtain ⟨m, -, hm_min⟩ :=
        (isCompact_univ : IsCompact (Set.univ : Set I)).exists_isMinOn ⟨(0 : I), Set.mem_univ _⟩
          z.continuous.continuousOn
      have hzc_abs : |z c - templateZ d c| < ρ := abs_sub_lt_of_dist_lt hdz c
      have hzo_abs : |z o - templateZ d o| < ρ := abs_sub_lt_of_dist_lt hdz o
      have hzo_le : z o < -d + ρ := by
        have h1 : z o ≤ z c := ho_min ⟨ha, hb⟩
        have h2 : z c < templateZ d c + ρ := lt_add_of_abs_sub_lt hzc_abs
        have h3 : templateZ d c = -d := by rw [hc_val]; exact templateZ_q14 d
        linarith
      have hzo_ge : -d - ρ < z o := by
        have hZo : -d ≤ templateZ d o := by
          refine templateZ_ge_neg_d d (by linarith) ?_ ?_
          · have ho1 := Subtype.coe_le_coe.mpr ho_mem.1
            linarith
          · have ho2 := Subtype.coe_le_coe.mpr ho_mem.2
            linarith
        have h := sub_lt_of_abs_sub_lt hzo_abs
        linarith
      have hzo_abs_d : |z o + d| ≤ ρ := by
        rw [abs_le]
        constructor <;> linarith
      refine ⟨hsize_lo, hsize_hi, o, m, ?_, ?_⟩
      · refine ⟨hab, hbτ, heq, hcont, ho_mem, fun r hr => ho_min hr, ?_, ?_,
          fun r => hm_min (Set.mem_univ r), ?_⟩
        · intro r hr
          have hzr_abs : |z r - templateZ d r| < ρ := abs_sub_lt_of_dist_lt hdz r
          have hZr : -d * (2 * ε + ρ) ≤ templateZ d r :=
            templateZ_ge_of_le_eighth_and_le d (2 * ε + ρ) (by linarith) (by positivity)
              hr ha' hEa_hi
          have hzr_lo : templateZ d r - ρ < z r := sub_lt_of_abs_sub_lt hzr_abs
          linarith
        · intro r hr
          have hzr_abs : |z r - templateZ d r| < ρ := abs_sub_lt_of_dist_lt hdz r
          have hr_ge_b : (b : ℝ) ≤ (r : ℝ) := Subtype.coe_le_coe.mpr hr.1
          have hr_le_tau : (r : ℝ) ≤ 3 / 8 + ε / 16 := by
            have h := Subtype.coe_le_coe.mpr hr.2
            rw [hτ_val] at h
            exact h
          have hZr : -d * (2 * ε + ρ) ≤ templateZ d r := by
            rcases le_or_gt (r : ℝ) (3 / 8) with hr38 | hr38
            · exact templateZ_ge_of_quarter_le_three_eighths d (2 * ε + ρ) (by linarith)
                hr.1 hb' hr38 hEb_hi
            · exact templateZ_ge_of_three_eighths_le_tau d ε ρ (by linarith)
                (by linarith [hεpos, hρpos]) (by linarith [hε100]) hr38.le hr_le_tau
          have hzr_lo : templateZ d r - ρ < z r := sub_lt_of_abs_sub_lt hzr_abs
          linarith
        · have hZm : z m ≤ z q58 := hm_min (Set.mem_univ q58)
          have hzq_abs : |z q58 - templateZ d q58| < ρ := abs_sub_lt_of_dist_lt hdz q58
          have hzq_hi : z q58 < -3 * d + ρ := by
            have h := lt_add_of_abs_sub_lt hzq_abs
            rw [templateZ_q58] at h
            linarith
          linarith
      · have hZa_eq : templateZ d a = -d * (templateE a - 1) :=
          templateZ_of_eighth_le_three_eighths d ha_ge (by linarith)
        have hEa_ge_1 : 0 ≤ templateE a - 1 := by linarith
        have hZa_abs : |templateZ d a| ≤ d * (2 * ε + ρ) := by
          rw [hZa_eq, abs_mul, abs_neg, abs_of_nonneg hdpos.le, abs_of_nonneg hEa_ge_1]
          have hE1 : templateE a - 1 ≤ 2 * ε + ρ := by linarith [hEa_eq, hEa_hi]
          exact mul_le_mul_of_nonneg_left hE1 hdpos.le
        have hza_abs : |z a| ≤ ρ + d * (2 * ε + ρ) := by
          have h := abs_sub_lt_of_dist_lt hdz a
          have h1 : |z a| = |(z a - templateZ d a) + templateZ d a| := by
            congr 1; ring
          rw [h1]
          calc
            |(z a - templateZ d a) + templateZ d a|
                ≤ |z a - templateZ d a| + |templateZ d a| := abs_add_le _ _
            _ ≤ ρ + d * (2 * ε + ρ) := by linarith [h.le, hZa_abs]
        calc
          |z a - z o - d| = |z a + (-z o - d)| := by congr 1; ring
          _ ≤ |z a| + |-z o - d| := abs_add_le _ _
          _ = |z a| + |z o + d| := by
            rw [show -z o - d = -(z o + d) by ring, abs_neg]
          _ ≤ (ρ + d * (2 * ε + ρ)) + ρ := add_le_add hza_abs hzo_abs_d
          _ ≤ w := by linarith [hkey_w]

end BrownianMap

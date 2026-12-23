/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Limits.TripleLaw
import all BrownianMap.Limits.TripleLaw
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Limits of uniform trees with a uniform corner

The laws of the rescaled contour, labels and distances of uniform trees, together with the time
of an independent uniform corner, form a tight family. Every cluster point is a scaled triple
limit with an independent uniform time, and the same identification holds for two independent
uniform corner times along sizes for which both laws converge.
-/

@[expose] public section
open Filter MeasureTheory Topology
open scoped unitInterval ENNReal NNReal

namespace BrownianMap

/-- The time `k / (2 m)` of the corner `k` of a tree with `m` edges, clamped to `[0, 1]`. -/
noncomputable def cornerTime (m k : ℕ) : I :=
  Set.projIcc 0 1 zero_le_one ((k : ℝ) / (2 * m : ℕ))

/-- The uniform corner of a tree with `m` edges. -/
private noncomputable def cornerUniform (m : ℕ) : ProbabilityMeasure I :=
  (uniformLaw (Fin (2 * m + 1))).map fun k : Fin (2 * m + 1) => cornerTime m k

/-- Lebesgue measure on the unit interval as a probability measure. -/
private noncomputable def volumeI : ProbabilityMeasure I :=
  ⟨(volume : Measure I), inferInstance⟩

/-- The grid index of a time `s` in the unit interval. -/
private noncomputable def cornerGrid (m : ℕ) (s : I) : Fin (2 * m + 1) :=
  ⟨min ⌊((2 * m + 1 : ℕ) : ℝ) * (s : ℝ)⌋₊ (2 * m),
    lt_of_le_of_lt (min_le_right _ _) (Nat.lt_succ_self (2 * m))⟩

private lemma projIcc_coe_of_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ) = x := by
  rw [Set.projIcc_of_mem _ ⟨h0, h1⟩]

private lemma cornerGrid_preimage (m : ℕ) (k : Fin (2 * m + 1)) :
    cornerGrid m ⁻¹' {k} =
      if (k : ℕ) < 2 * m then
        Set.Ico (Set.projIcc 0 1 zero_le_one ((k : ℝ) / ((2 * m + 1 : ℕ) : ℝ)))
          (Set.projIcc 0 1 zero_le_one (((k + 1 : ℕ) : ℝ) / ((2 * m + 1 : ℕ) : ℝ)))
      else
        Set.Ici (Set.projIcc 0 1 zero_le_one ((k : ℝ) / ((2 * m + 1 : ℕ) : ℝ))) := by
  have hNpos : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by positivity
  have hklt : (k : ℕ) < 2 * m + 1 := k.isLt
  have hq01 : (k : ℝ) / ((2 * m + 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one hNpos]; exact_mod_cast hklt.le
  have hq10 : 0 ≤ (k : ℝ) / ((2 * m + 1 : ℕ) : ℝ) := by positivity
  have hq2 : (((k + 1 : ℕ) : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) ≤ 1 := by
    rw [div_le_one hNpos]; exact_mod_cast hklt
  have hq20 : 0 ≤ (((k + 1 : ℕ) : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) := by positivity
  have hproj1 : (Set.projIcc (0 : ℝ) 1 zero_le_one
      ((k : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) : ℝ) =
      (k : ℝ) / ((2 * m + 1 : ℕ) : ℝ) := projIcc_coe_of_mem hq10 hq01
  have hproj2 : (Set.projIcc (0 : ℝ) 1 zero_le_one
      (((k + 1 : ℕ) : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) : ℝ) =
      (((k + 1 : ℕ) : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) := projIcc_coe_of_mem hq20 hq2
  ext s
  have hs0 : (0 : ℝ) ≤ (s : ℝ) := s.2.1
  have hs1 : (s : ℝ) ≤ 1 := s.2.2
  have hNq0 : 0 ≤ ((2 * m + 1 : ℕ) : ℝ) * (s : ℝ) := mul_nonneg hNpos.le hs0
  by_cases hk : (k : ℕ) < 2 * m
  · rw [ite_eq_left hk]
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ico, cornerGrid]
    constructor
    · intro h
      have hmin : min ⌊((2 * m + 1 : ℕ) : ℝ) * (s : ℝ)⌋₊ (2 * m) = (k : ℕ) := by
        simpa using congrArg Fin.val h
      have hfl : ⌊((2 * m + 1 : ℕ) : ℝ) * (s : ℝ)⌋₊ = (k : ℕ) := by
        rcases le_total ⌊((2 * m + 1 : ℕ) : ℝ) * (s : ℝ)⌋₊ (2 * m) with hle | hge
        · have hmin' : min ⌊((2 * m + 1 : ℕ) : ℝ) * (s : ℝ)⌋₊ (2 * m) =
              ⌊((2 * m + 1 : ℕ) : ℝ) * (s : ℝ)⌋₊ := min_eq_left hle
          omega
        · have hmin' : min ⌊((2 * m + 1 : ℕ) : ℝ) * (s : ℝ)⌋₊ (2 * m) = (2 * m) :=
            min_eq_right hge
          omega
      have hfr := (Nat.floor_eq_iff hNq0).1 hfl
      constructor
      · rw [← Subtype.coe_le_coe]
        change (Set.projIcc (0 : ℝ) 1 zero_le_one
          ((k : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) : ℝ) ≤ (s : ℝ)
        rw [hproj1]
        exact (div_le_iff₀ hNpos).2 (by simpa [mul_comm] using hfr.1)
      · rw [← Subtype.coe_lt_coe]
        change (s : ℝ) < (Set.projIcc (0 : ℝ) 1 zero_le_one
          (((k + 1 : ℕ) : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) : ℝ)
        rw [hproj2]
        exact (lt_div_iff₀ hNpos).2 (by simpa [mul_comm, Nat.cast_add] using hfr.2)
    · intro h
      have hle : (k : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) * (s : ℝ) := by
        have h' : (Set.projIcc (0 : ℝ) 1 zero_le_one
            ((k : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) : ℝ) ≤ (s : ℝ) := h.1
        rw [hproj1] at h'
        have h'' := (div_le_iff₀ hNpos).1 h'
        calc (k : ℝ) ≤ (s : ℝ) * ((2 * m + 1 : ℕ) : ℝ) := h''
          _ = ((2 * m + 1 : ℕ) : ℝ) * (s : ℝ) := by rw [mul_comm]
      have hlt : ((2 * m + 1 : ℕ) : ℝ) * (s : ℝ) < (k : ℝ) + 1 := by
        have h' : (s : ℝ) < (Set.projIcc (0 : ℝ) 1 zero_le_one
            (((k + 1 : ℕ) : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) : ℝ) := h.2
        rw [hproj2] at h'
        have h'' : (s : ℝ) * ((2 * m + 1 : ℕ) : ℝ) < ((k : ℝ) + 1) := by
          have h1 := (lt_div_iff₀ hNpos).1 h'
          have hkplus : (((k + 1 : ℕ) : ℝ)) = (k : ℝ) + 1 := by
            rw [Nat.cast_add, Nat.cast_one]
          simpa [hkplus] using h1
        rw [mul_comm ((s : ℝ))] at h''
        exact h''
      have hfl : ⌊((2 * m + 1 : ℕ) : ℝ) * (s : ℝ)⌋₊ = (k : ℕ) :=
        (Nat.floor_eq_iff hNq0).2 ⟨hle, hlt⟩
      have hmin : min ⌊((2 * m + 1 : ℕ) : ℝ) * (s : ℝ)⌋₊ (2 * m) = (k : ℕ) := by
        rw [hfl]
        exact min_eq_left hk.le
      exact Fin.ext (by simpa [cornerGrid] using hmin)
  · rw [ite_eq_right hk]
    have hkeq : (k : ℕ) = 2 * m := by omega
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ici, cornerGrid]
    constructor
    · intro h
      have hmin : min ⌊((2 * m + 1 : ℕ) : ℝ) * (s : ℝ)⌋₊ (2 * m) = (k : ℕ) := by
        simpa using congrArg Fin.val h
      rw [hkeq] at hmin
      have hge : 2 * m ≤ ⌊((2 * m + 1 : ℕ) : ℝ) * (s : ℝ)⌋₊ := by
        by_contra hnot
        have hlt : ⌊((2 * m + 1 : ℕ) : ℝ) * (s : ℝ)⌋₊ < 2 * m := Nat.lt_of_not_le hnot
        have hmin' : min ⌊((2 * m + 1 : ℕ) : ℝ) * (s : ℝ)⌋₊ (2 * m) =
            ⌊((2 * m + 1 : ℕ) : ℝ) * (s : ℝ)⌋₊ := min_eq_left hlt.le
        omega
      have hle : ((2 * m : ℕ) : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) * (s : ℝ) :=
        (Nat.le_floor_iff hNq0).1 hge
      rw [← Subtype.coe_le_coe]
      change (Set.projIcc (0 : ℝ) 1 zero_le_one
        ((k : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) : ℝ) ≤ (s : ℝ)
      rw [hproj1]
      rw [hkeq]
      exact (div_le_iff₀ hNpos).2 (by simpa [mul_comm] using hle)
    · intro h
      have h' : (Set.projIcc (0 : ℝ) 1 zero_le_one
          ((k : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) : ℝ) ≤ (s : ℝ) := h
      rw [hproj1] at h'
      rw [hkeq] at h'
      have hle : ((2 * m : ℕ) : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) * (s : ℝ) := by
        have := (div_le_iff₀ hNpos).1 h'
        simpa [mul_comm] using this
      have hge : 2 * m ≤ ⌊((2 * m + 1 : ℕ) : ℝ) * (s : ℝ)⌋₊ :=
        (Nat.le_floor_iff hNq0).2 hle
      have hmin : min ⌊((2 * m + 1 : ℕ) : ℝ) * (s : ℝ)⌋₊ (2 * m) = (2 * m) :=
        min_eq_right hge
      exact Fin.ext (by rw [hkeq]; simpa [cornerGrid] using hmin)

private lemma cornerGrid_measurable (m : ℕ) : Measurable (cornerGrid m) := by
  apply measurable_to_countable'
  intro k
  rw [cornerGrid_preimage]
  split_ifs <;> simp

private lemma uniformLaw_apply_singleton {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (a : α) :
    (uniformLaw α : Measure α) {a} = (Fintype.card α : ℝ≥0∞)⁻¹ := by
  have hF : Fintype.ofFinite α = ‹Fintype α› := Subsingleton.elim _ _
  change @Measure.uniformOfFinset α _ (@Finset.univ α (Fintype.ofFinite α)) {a} = _
  rw [hF, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ a), Finset.card_univ]

private lemma uniformLaw_apply_singleton_nat {α : Type*} [Finite α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (a : α) :
    (uniformLaw α : Measure α) {a} = (Nat.card α : ℝ≥0∞)⁻¹ := by
  rw [@uniformLaw_apply_singleton α (Fintype.ofFinite α) _ _ _ a]
  rw [@Nat.card_eq_fintype_card α (Fintype.ofFinite α)]

private lemma cornerGrid_map_eq_uniformLaw (m : ℕ) :
    (volume : Measure I).map (cornerGrid m) = (uniformLaw (Fin (2 * m + 1)) : Measure _) := by
  apply Measure.ext_iff_singleton.mpr
  intro k
  rw [Measure.map_apply (cornerGrid_measurable m) (measurableSet_singleton k)]
  rw [cornerGrid_preimage]
  rw [uniformLaw_apply_singleton_nat, Nat.card_fin]
  have hNpos : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by positivity
  have hklt : (k : ℕ) < 2 * m + 1 := k.isLt
  have hq01 : (k : ℝ) / ((2 * m + 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one hNpos]; exact_mod_cast hklt.le
  have hq10 : 0 ≤ (k : ℝ) / ((2 * m + 1 : ℕ) : ℝ) := by positivity
  have hq2 : (((k + 1 : ℕ) : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) ≤ 1 := by
    rw [div_le_one hNpos]; exact_mod_cast hklt
  have hq20 : 0 ≤ (((k + 1 : ℕ) : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) := by positivity
  by_cases hk : (k : ℕ) < 2 * m
  · rw [ite_eq_left hk]
    rw [unitInterval.volume_Ico]
    rw [projIcc_coe_of_mem hq20 hq2, projIcc_coe_of_mem hq10 hq01]
    have hdiff : ((((k + 1 : ℕ) : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) -
        ((k : ℝ) / ((2 * m + 1 : ℕ) : ℝ))) = 1 / ((2 * m + 1 : ℕ) : ℝ) := by
      rw [← sub_div]
      congr 1
      rw [Nat.cast_add, Nat.cast_one]
      ring
    rw [hdiff, one_div, ENNReal.ofReal_inv_of_pos hNpos, ENNReal.ofReal_natCast]
  · rw [ite_eq_right hk]
    rw [unitInterval.volume_Ici]
    rw [projIcc_coe_of_mem hq10 hq01]
    have hkeq : (k : ℕ) = 2 * m := by omega
    rw [hkeq]
    have hsub : (1 : ℝ) - ((2 * m : ℕ) : ℝ) / ((2 * m + 1 : ℕ) : ℝ) =
        1 / ((2 * m + 1 : ℕ) : ℝ) := by
      rw [one_sub_div hNpos.ne']
      congr 1
      push_cast
      ring
    rw [hsub, one_div, ENNReal.ofReal_inv_of_pos hNpos, ENNReal.ofReal_natCast]

private lemma cornerUniform_eq_map (m : ℕ) :
    (cornerUniform m : Measure I) =
      (volume : Measure I).map (fun s => cornerTime m (cornerGrid m s)) := by
  rw [cornerUniform, ProbabilityMeasure.toMeasure_map]
  change (uniformLaw (Fin (2 * m + 1)) : Measure _).map
      (fun k : Fin (2 * m + 1) => cornerTime m k) =
    (volume : Measure I).map
      ((fun k : Fin (2 * m + 1) => cornerTime m k) ∘ cornerGrid m)
  rw [← Measure.map_map (measurable_of_countable _) (cornerGrid_measurable m)]
  rw [cornerGrid_map_eq_uniformLaw m]

private lemma cornerTime_coe {m k : ℕ} (hm : 1 ≤ m) (hk : k ≤ 2 * m) :
    (cornerTime m k : ℝ) = (k : ℝ) / ((2 * m : ℕ) : ℝ) := by
  have hmpos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < 2 * m)
  have h0 : 0 ≤ (k : ℝ) / ((2 * m : ℕ) : ℝ) := by positivity
  have h1 : (k : ℝ) / ((2 * m : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one hmpos]
    exact_mod_cast hk
  rw [cornerTime, Set.projIcc_of_mem _ ⟨h0, h1⟩]

private lemma dist_cornerTime_cornerGrid_le {m : ℕ} (hm : 1 ≤ m) (s : I) :
    dist (cornerTime m (cornerGrid m s)) s ≤ (1 : ℝ) / m := by
  let k : ℕ := cornerGrid m s
  have hk_le : k ≤ 2 * m := min_le_right _ _
  have hs0 : (0 : ℝ) ≤ (s : ℝ) := s.2.1
  have hs1 : (s : ℝ) ≤ 1 := s.2.2
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hNpos : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < 2 * m + 1)
  have hNq0 : 0 ≤ ((2 * m + 1 : ℕ) : ℝ) * (s : ℝ) := mul_nonneg hNpos.le hs0
  have hNcast : ((2 * m + 1 : ℕ) : ℝ) = 2 * (m : ℝ) + 1 := by
    push_cast
    ring
  have hk_val : k = min ⌊((2 * m + 1 : ℕ) : ℝ) * (s : ℝ)⌋₊ (2 * m) := rfl
  have h_abs : |((k : ℝ) - 2 * (m : ℝ) * (s : ℝ))| ≤ 1 := by
    by_cases hlt : ⌊((2 * m + 1 : ℕ) : ℝ) * (s : ℝ)⌋₊ < 2 * m
    · have hfl : ⌊((2 * m + 1 : ℕ) : ℝ) * (s : ℝ)⌋₊ = k := by
        rw [hk_val, min_eq_left hlt.le]
      have h1 : (k : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) * (s : ℝ) := by
        rw [← hfl]
        exact Nat.floor_le hNq0
      have h2 : ((2 * m + 1 : ℕ) : ℝ) * (s : ℝ) < (k : ℝ) + 1 := by
        rw [← hfl, Nat.cast_add, Nat.cast_one]
        exact Nat.lt_floor_add_one _
      rw [abs_le]
      constructor <;> nlinarith [h1, h2, hs0, hs1, hNcast]
    · have hge : 2 * m ≤ ⌊((2 * m + 1 : ℕ) : ℝ) * (s : ℝ)⌋₊ := Nat.le_of_not_lt hlt
      have hk_eq : k = 2 * m := by
        rw [hk_val]
        exact min_eq_right hge
      have h1 : ((2 * m : ℕ) : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) * (s : ℝ) :=
        (Nat.le_floor_iff hNq0).1 hge
      rw [hk_eq]
      push_cast at h1 ⊢
      have hprod : 2 * (m : ℝ) * (s : ℝ) ≤ 2 * (m : ℝ) := by
        simpa using mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ 2 * (m : ℝ))
      rw [abs_le]
      constructor <;> nlinarith [h1, hs0, hs1, hNcast, hprod]
  have hdist_eq : dist (cornerTime m (cornerGrid m s)) s =
      |((k : ℝ) - 2 * (m : ℝ) * (s : ℝ))| / (2 * (m : ℝ)) := by
    rw [Subtype.dist_eq, Real.dist_eq]
    have hct : (cornerTime m (cornerGrid m s) : ℝ) = (k : ℝ) / ((2 * m : ℕ) : ℝ) := by
      have hk' : (cornerGrid m s : ℕ) ≤ 2 * m := hk_le
      simpa [k] using cornerTime_coe hm hk'
    rw [hct]
    have h2m : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
    rw [h2m]
    have h2mpos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
    have hfrac : (k : ℝ) / (2 * (m : ℝ)) - (s : ℝ) =
        ((k : ℝ) - 2 * (m : ℝ) * (s : ℝ)) / (2 * (m : ℝ)) := by
      field_simp [h2mpos.ne']
    rw [hfrac, abs_div, abs_of_pos h2mpos]
  rw [hdist_eq]
  have h1 : |((k : ℝ) - 2 * (m : ℝ) * (s : ℝ))| / (2 * (m : ℝ)) ≤ 1 / (2 * (m : ℝ)) :=
    div_le_div_of_nonneg_right h_abs (by positivity)
  have h2 : (1 : ℝ) / (2 * (m : ℝ)) ≤ 1 / (m : ℝ) :=
    one_div_le_one_div_of_le hmpos (by nlinarith)
  exact h1.trans h2

private lemma integrable_of_lipschitz_I {g : I → ℝ} {L : ℝ≥0} (hg : LipschitzWith L g)
    (μ : Measure I) [IsFiniteMeasure μ] : Integrable g μ := by
  refine Integrable.of_bound hg.continuous.measurable.aestronglyMeasurable
    (|g 0| + (L : ℝ)) ?_
  filter_upwards with s
  have hdist : dist (g s) (g 0) ≤ (L : ℝ) * dist s 0 := hg.dist_le_mul s 0
  have hs0 : dist s 0 ≤ 1 := by
    rw [Subtype.dist_eq, Real.dist_eq]
    rw [show ((0 : I) : ℝ) = 0 from rfl, sub_zero]
    have h0 : (0 : ℝ) ≤ (s : ℝ) := s.2.1
    have h1 : (s : ℝ) ≤ 1 := s.2.2
    rw [abs_le]
    constructor <;> linarith
  have hreal : |g s - g 0| ≤ (L : ℝ) := by
    rw [← Real.dist_eq]
    calc dist (g s) (g 0) ≤ (L : ℝ) * dist s 0 := hdist
      _ ≤ (L : ℝ) * 1 := mul_le_mul_of_nonneg_left hs0 (by positivity : (0 : ℝ) ≤ (L : ℝ))
      _ = (L : ℝ) := mul_one _
  have htri : |g s| ≤ |g 0| + (L : ℝ) := by
    calc |g s| = |(g s - g 0) + g 0| := by ring_nf
      _ ≤ |g s - g 0| + |g 0| := abs_add_le _ _
      _ ≤ (L : ℝ) + |g 0| := by linarith
      _ = |g 0| + (L : ℝ) := by ring
  simpa [Real.norm_eq_abs] using htri

private lemma bounded_of_lipschitz_I {g : I → ℝ} {L : ℝ≥0} (hg : LipschitzWith L g) (s : I) :
    |g s| ≤ |g 0| + (L : ℝ) := by
  have hdist : dist (g s) (g 0) ≤ (L : ℝ) * dist s 0 := hg.dist_le_mul s 0
  have hs0 : dist s 0 ≤ 1 := by
    rw [Subtype.dist_eq, Real.dist_eq]
    rw [show ((0 : I) : ℝ) = 0 from rfl, sub_zero]
    have h0 : (0 : ℝ) ≤ (s : ℝ) := s.2.1
    have h1 : (s : ℝ) ≤ 1 := s.2.2
    rw [abs_le]
    constructor <;> linarith
  have hreal : |g s - g 0| ≤ (L : ℝ) := by
    rw [← Real.dist_eq]
    calc dist (g s) (g 0) ≤ (L : ℝ) * dist s 0 := hdist
      _ ≤ (L : ℝ) * 1 := mul_le_mul_of_nonneg_left hs0 (by positivity : (0 : ℝ) ≤ (L : ℝ))
      _ = (L : ℝ) := mul_one _
  calc |g s| = |(g s - g 0) + g 0| := by ring_nf
    _ ≤ |g s - g 0| + |g 0| := abs_add_le _ _
    _ ≤ (L : ℝ) + |g 0| := by linarith
    _ = |g 0| + (L : ℝ) := by ring

private lemma measurable_cornerTime_grid (m : ℕ) :
    Measurable (fun s : I => cornerTime m (cornerGrid m s)) :=
  (measurable_of_countable (fun k : Fin (2 * m + 1) => cornerTime m (k : ℕ))).comp
    (cornerGrid_measurable m)

private lemma integral_cornerUniform_eq {m : ℕ} {g : I → ℝ} (hg : Continuous g) :
    ∫ s, g s ∂(cornerUniform m : Measure I) =
      ∫ s, g (cornerTime m (cornerGrid m s)) ∂(volume : Measure I) := by
  rw [cornerUniform_eq_map m]
  exact integral_map (measurable_cornerTime_grid m).aemeasurable
    hg.measurable.aestronglyMeasurable

private lemma abs_integral_cornerUniform_sub_integral_volume_le {m : ℕ} (hm : 1 ≤ m)
    {g : I → ℝ} {L : ℝ≥0} (hg : LipschitzWith L g) :
    |(∫ s, g s ∂(cornerUniform m : Measure I)) - ∫ s, g s ∂(volume : Measure I)| ≤
      (L : ℝ) / m := by
  rw [integral_cornerUniform_eq hg.continuous]
  have hmeas : Measurable (fun s : I => g (cornerTime m (cornerGrid m s))) :=
    hg.continuous.measurable.comp (measurable_cornerTime_grid m)
  have hbd : ∀ s : I, |g (cornerTime m (cornerGrid m s))| ≤ |g 0| + (L : ℝ) :=
    fun s => bounded_of_lipschitz_I hg _
  have hint1 : Integrable (fun s : I => g (cornerTime m (cornerGrid m s)))
      (volume : Measure I) := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable (|g 0| + (L : ℝ)) ?_
    filter_upwards with s
    simpa [Real.norm_eq_abs] using hbd s
  have hint2 : Integrable g (volume : Measure I) := integrable_of_lipschitz_I hg _
  have hint : Integrable (fun s : I => g (cornerTime m (cornerGrid m s)) - g s)
      (volume : Measure I) := hint1.sub hint2
  calc
    |∫ s, g (cornerTime m (cornerGrid m s)) ∂(volume : Measure I) -
        ∫ s, g s ∂(volume : Measure I)|
        = |∫ s, (g (cornerTime m (cornerGrid m s)) - g s) ∂(volume : Measure I)| := by
          rw [integral_sub hint1 hint2]
    _ ≤ ∫ s, |g (cornerTime m (cornerGrid m s)) - g s| ∂(volume : Measure I) :=
          abs_integral_le_integral_abs
    _ ≤ ∫ s, ((L : ℝ) * (1 / (m : ℝ))) ∂(volume : Measure I) := by
          refine integral_mono hint.abs (integrable_const _) ?_
          intro s
          have hdiff : |g (cornerTime m (cornerGrid m s)) - g s| ≤
              (L : ℝ) * dist (cornerTime m (cornerGrid m s)) s := by
            rw [← Real.dist_eq]
            exact hg.dist_le_mul _ _
          exact hdiff.trans (mul_le_mul_of_nonneg_left
            (dist_cornerTime_cornerGrid_le hm s) (by positivity : (0 : ℝ) ≤ (L : ℝ)))
    _ = (L : ℝ) / (m : ℝ) := by
          simp [integral_const, div_eq_mul_inv]

private lemma tendsto_cornerUniform :
    Tendsto (fun m => cornerUniform m) atTop (𝓝 volumeI) := by
  suffices h : ∀ g : I → ℝ, (∃ C : ℝ, ∀ x y, dist (g x) (g y) ≤ C) →
      (∃ L : ℝ≥0, LipschitzWith L g) →
      Tendsto (fun m => ∫ s, g s ∂(cornerUniform m : Measure I)) atTop
        (𝓝 (∫ s, g s ∂(volume : Measure I))) by
    exact tendsto_iff_forall_lipschitz_integral_tendsto.mpr h
  intro g _ hlip
  obtain ⟨L, hL⟩ := hlip
  have hbound : ∀ᶠ m : ℕ in atTop,
      dist (∫ s, g s ∂(cornerUniform m : Measure I))
        (∫ s, g s ∂(volume : Measure I)) ≤ (L : ℝ) / m := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    rw [Real.dist_eq]
    exact abs_integral_cornerUniform_sub_integral_volume_le hm hL
  have hlim : Tendsto (fun m : ℕ => (L : ℝ) / m) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (L : ℝ)
  have hdist : Tendsto (fun m : ℕ => dist (∫ s, g s ∂(cornerUniform m : Measure I))
      (∫ s, g s ∂(volume : Measure I))) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) hbound hlim
  exact tendsto_iff_dist_tendsto_zero.mpr hdist

private lemma uniformLaw_prod_eq {α β : Type*} [Finite α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Finite β] [Nonempty β] [MeasurableSpace β]
    [MeasurableSingletonClass β] :
    (uniformLaw (α × β) : Measure (α × β)) =
      ((uniformLaw α).prod (uniformLaw β) : Measure (α × β)) := by
  apply Measure.ext_iff_singleton.mpr
  intro p
  rcases p with ⟨a, b⟩
  rw [uniformLaw_apply_singleton_nat, ← Set.singleton_prod_singleton]
  change _ = ((uniformLaw α : Measure α).prod (uniformLaw β : Measure β)) ({a} ×ˢ {b})
  rw [Measure.prod_prod]
  rw [uniformLaw_apply_singleton_nat, uniformLaw_apply_singleton_nat]
  rw [Nat.card_prod]
  rw [Nat.cast_mul]
  have ha0 : (Nat.card α : ℝ≥0∞) ≠ 0 := by
    rw [Nat.cast_ne_zero]; exact Nat.card_ne_zero.mpr ⟨‹Nonempty α›, ‹Finite α›⟩
  have hat : (Nat.card α : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have hb0 : (Nat.card β : ℝ≥0∞) ≠ 0 := by
    rw [Nat.cast_ne_zero]; exact Nat.card_ne_zero.mpr ⟨‹Nonempty β›, ‹Finite β›⟩
  have hbt : (Nat.card β : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  rw [ENNReal.mul_inv (Or.inl ha0) (Or.inl hat)]

private lemma uniformLaw_prod_eq_pm {α β : Type*} [Finite α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Finite β] [Nonempty β] [MeasurableSpace β]
    [MeasurableSingletonClass β] :
    uniformLaw (α × β) = (uniformLaw α).prod (uniformLaw β) := by
  apply ProbabilityMeasure.toMeasure_injective
  exact uniformLaw_prod_eq

/-- The law of the rescaled contour, labels and distances of a uniform tree with `m` edges, with
the time of an independent uniform corner. -/
noncomputable def cornerTripleLaw (m : ℕ) :
    ProbabilityMeasure ((C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)) × I) :=
  (uniformLaw (IncrementTreeWithEdges m × Fin (2 * m + 1))).map
    fun y => (y.1.scaledTriple, cornerTime m y.2)

private lemma cornerTripleLaw_eq_prod (m : ℕ) :
    cornerTripleLaw m = (scaledTripleLaw m).prod (cornerUniform m) := by
  rw [cornerTripleLaw, uniformLaw_prod_eq_pm]
  change (((uniformLaw (IncrementTreeWithEdges m)).prod (uniformLaw (Fin (2 * m + 1)))).map
    (Prod.map IncrementTreeWithEdges.scaledTriple
      (fun k : Fin (2 * m + 1) => cornerTime m k))) = _
  rw [← ProbabilityMeasure.map_prod_map (μ := uniformLaw (IncrementTreeWithEdges m))
    (ν := uniformLaw (Fin (2 * m + 1)))
    (f := IncrementTreeWithEdges.scaledTriple)
    (g := fun k : Fin (2 * m + 1) => cornerTime m k)
    (Measurable.of_discrete) (measurable_of_countable _)]
  rfl

private lemma cornerPairLaw_eq_prod (m : ℕ) :
    (uniformLaw (IncrementTreeWithEdges m × Fin (2 * m + 1) × Fin (2 * m + 1))).map
      (fun y : IncrementTreeWithEdges m × Fin (2 * m + 1) × Fin (2 * m + 1) =>
        (y.1.scaledTriple, cornerTime m y.2.1, cornerTime m y.2.2)) =
      (scaledTripleLaw m).prod ((cornerUniform m).prod (cornerUniform m)) := by
  have hprod : uniformLaw (IncrementTreeWithEdges m × (Fin (2 * m + 1) × Fin (2 * m + 1))) =
      (uniformLaw (IncrementTreeWithEdges m)).prod
        ((uniformLaw (Fin (2 * m + 1))).prod (uniformLaw (Fin (2 * m + 1)))) := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [uniformLaw_prod_eq, uniformLaw_prod_eq_pm]
  rw [hprod]
  change (((uniformLaw (IncrementTreeWithEdges m)).prod
      ((uniformLaw (Fin (2 * m + 1))).prod (uniformLaw (Fin (2 * m + 1))))).map
    (Prod.map IncrementTreeWithEdges.scaledTriple
      (Prod.map (fun k : Fin (2 * m + 1) => cornerTime m k)
        (fun k : Fin (2 * m + 1) => cornerTime m k)))) = _
  rw [← ProbabilityMeasure.map_prod_map (μ := uniformLaw (IncrementTreeWithEdges m))
    (ν := (uniformLaw (Fin (2 * m + 1))).prod (uniformLaw (Fin (2 * m + 1))))
    (f := IncrementTreeWithEdges.scaledTriple)
    (g := Prod.map (fun k : Fin (2 * m + 1) => cornerTime m k)
      (fun k : Fin (2 * m + 1) => cornerTime m k))
    (Measurable.of_discrete)
    ((measurable_of_countable _).prodMap (measurable_of_countable _))]
  congr 1
  rw [← ProbabilityMeasure.map_prod_map (μ := uniformLaw (Fin (2 * m + 1)))
    (ν := uniformLaw (Fin (2 * m + 1)))
    (f := fun k : Fin (2 * m + 1) => cornerTime m k)
    (g := fun k : Fin (2 * m + 1) => cornerTime m k)
    (measurable_of_countable _) (measurable_of_countable _)]
  rfl

/-- The laws of the uniform trees with a uniform corner form a tight family. -/
theorem isTightMeasureSet_range_cornerTripleLaw :
    IsTightMeasureSet (Set.range fun m =>
      (cornerTripleLaw m : Measure ((C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)) × I))) := by
  let μ : Set (Measure ((C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)) × I)) :=
    Set.range fun m => (cornerTripleLaw m : Measure _)
  change IsTightMeasureSet μ
  refine IsTightMeasureSet.prodMk ?_ ?_
  · refine isTightMeasureSet_range_scaledTripleLaw.subset ?_
    rintro ν ⟨ρ, ⟨m, rfl⟩, rfl⟩
    refine ⟨m, ?_⟩
    have hpm : (cornerTripleLaw m).map Prod.fst = scaledTripleLaw m := by
      rw [cornerTripleLaw_eq_prod, ProbabilityMeasure.map_fst_prod]
    exact (congrArg Subtype.val hpm).symm
  · exact IsTightMeasureSet.of_compactSpace

/-- **Limits of uniform trees with a uniform corner.** Every cluster point of the laws of the
uniform trees with a uniform corner is the law of a limit of uniform trees with an independent
uniform time. -/
theorem exists_isScaledTripleLimit_of_mapClusterPt
    {q : ProbabilityMeasure ((C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)) × I)}
    (hq : MapClusterPt q atTop cornerTripleLaw) :
    ∃ π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)), IsScaledTripleLimit π ∧
      (q : Measure ((C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)) × I)) =
        (π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))).prod (volume : Measure I) := by
  obtain ⟨ψ, hψ, hlim⟩ := hq.tendsto_subseq
  have hlim' : Tendsto (fun j => cornerTripleLaw (ψ j)) atTop (𝓝 q) := by
    simpa [Function.comp_def] using hlim
  let π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)) := q.map Prod.fst
  have hfst : Tendsto (fun j => (cornerTripleLaw (ψ j)).map Prod.fst) atTop (𝓝 π) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
      (fun j => cornerTripleLaw (ψ j)) q hlim' continuous_fst
  have hπ_tendsto : Tendsto (fun j => scaledTripleLaw (ψ j)) atTop (𝓝 π) := by
    refine hfst.congr fun j => ?_
    rw [cornerTripleLaw_eq_prod, ProbabilityMeasure.map_fst_prod]
  have hπ : IsScaledTripleLimit π := ⟨ψ, hψ, hπ_tendsto⟩
  have hcorner : Tendsto (fun j => cornerUniform (ψ j)) atTop (𝓝 volumeI) :=
    tendsto_cornerUniform.comp hψ.tendsto_atTop
  have hprod : Tendsto (fun j => (scaledTripleLaw (ψ j)).prod (cornerUniform (ψ j))) atTop
      (𝓝 (π.prod volumeI)) := by
    have hpair : Tendsto (fun j => (scaledTripleLaw (ψ j), cornerUniform (ψ j))) atTop
        (𝓝 (π, volumeI)) := by
      simpa [nhds_prod_eq] using hπ_tendsto.prodMk hcorner
    exact (ProbabilityMeasure.continuous_prod.tendsto (π, volumeI)).comp hpair
  have hcorner_tendsto : Tendsto (fun j => cornerTripleLaw (ψ j)) atTop
      (𝓝 (π.prod volumeI)) := by
    refine hprod.congr fun j => ?_
    rw [cornerTripleLaw_eq_prod]
  have heq : q = π.prod volumeI := tendsto_nhds_unique hlim' hcorner_tendsto
  refine ⟨π, hπ, ?_⟩
  rw [heq]
  rw [ProbabilityMeasure.toMeasure_prod]
  rfl

/-- **Limits of uniform trees with two uniform corners.** Suppose that along sizes that tend to
infinity the laws of the rescaled contour, labels and distances of uniform trees converge to `π`,
and the joint laws with the times of two independent uniform corners converge to `q`. Then `q` is
the product of `π` and of the Lebesgue measure on the square. -/
theorem eq_prod_volume_of_tendsto_map_cornerTime {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))}
    (hπ : Tendsto (fun j => scaledTripleLaw (φ j)) atTop (𝓝 π))
    {q : ProbabilityMeasure ((C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)) × I × I)}
    (hq : Tendsto (fun j =>
      (uniformLaw (IncrementTreeWithEdges (φ j) × Fin (2 * φ j + 1) × Fin (2 * φ j + 1))).map
        fun y => (y.1.scaledTriple, cornerTime (φ j) y.2.1, cornerTime (φ j) y.2.2))
      atTop (𝓝 q)) :
    (q : Measure ((C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)) × I × I)) =
      (π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))).prod (volume : Measure (I × I)) := by
  have hcorner : Tendsto (fun j => cornerUniform (φ j)) atTop (𝓝 volumeI) :=
    tendsto_cornerUniform.comp hφ
  have hcorner2 : Tendsto (fun j => (cornerUniform (φ j)).prod (cornerUniform (φ j))) atTop
      (𝓝 (volumeI.prod volumeI)) := by
    have hpair : Tendsto (fun j => (cornerUniform (φ j), cornerUniform (φ j))) atTop
        (𝓝 (volumeI, volumeI)) := by
      simpa [nhds_prod_eq] using hcorner.prodMk hcorner
    exact (ProbabilityMeasure.continuous_prod.tendsto (volumeI, volumeI)).comp hpair
  have hprod : Tendsto (fun j => (scaledTripleLaw (φ j)).prod
      ((cornerUniform (φ j)).prod (cornerUniform (φ j)))) atTop
      (𝓝 (π.prod (volumeI.prod volumeI))) := by
    have hpair : Tendsto (fun j => (scaledTripleLaw (φ j),
        (cornerUniform (φ j)).prod (cornerUniform (φ j)))) atTop
        (𝓝 (π, volumeI.prod volumeI)) := by
      simpa [nhds_prod_eq] using hπ.prodMk hcorner2
    exact (ProbabilityMeasure.continuous_prod.tendsto (π, volumeI.prod volumeI)).comp hpair
  have hq' : Tendsto (fun j => (scaledTripleLaw (φ j)).prod
      ((cornerUniform (φ j)).prod (cornerUniform (φ j)))) atTop (𝓝 q) :=
    hq.congr fun j => cornerPairLaw_eq_prod (φ j)
  have heq : q = π.prod (volumeI.prod volumeI) := tendsto_nhds_unique hq' hprod
  rw [heq]
  rw [ProbabilityMeasure.toMeasure_prod]
  congr 1

end BrownianMap

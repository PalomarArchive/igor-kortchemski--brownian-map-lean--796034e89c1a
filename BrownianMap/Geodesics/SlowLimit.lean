/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Geodesics.SlowTime
public import BrownianMap.Identification.LimitCode
public import BrownianMap.Limits.LimitCode
public import BrownianMap.Limits.TripleLaw
public import BrownianMap.Quadrangulations.CornerTable
public import BrownianMap.Quadrangulations.Interpolation
public import BrownianMap.Quadrangulations.SlowTree
public import BrownianMap.Quadrangulations.SlowTrees
public import BrownianMap.Snake.ScaledCode
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Order.Filter.AtTopBot.Finite
public import Mathlib.Topology.Order.LeftRightLim

/-!
# The probability of a slow point of the geodesic, in the limits

We transfer from uniform trees to the limits of their rescaled contour, labels and distances a bound
on the probability that, at a given point of the geodesic to the least label, the distance from some
far time decreases at full speed towards neither neighbouring point.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open BGW.ContinuumTrees.Coding
open scoped unitInterval ENNReal

namespace BrownianMap

/-! ### Rescaling and grid points -/

private lemma tendsto_distanceScale_zero : Tendsto distanceScale atTop (𝓝 0) := by
  have h8 : Tendsto (fun n : ℕ => (8 : ℝ) * (n : ℝ)) atTop atTop := by
    have hnat : Tendsto (fun n : ℕ => ((n : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      hnat.const_mul_atTop (by norm_num : (0 : ℝ) < 8)
  have hinv : Tendsto (fun n : ℕ => ((8 : ℝ) * (n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp h8
  have hzero : Tendsto (fun n : ℕ => (9 : ℝ) / (8 * (n : ℝ))) atTop (𝓝 0) := by
    have := hinv.const_mul (9 : ℝ)
    simpa [div_eq_mul_inv, mul_zero] using this
  have hrpow : Tendsto (fun n : ℕ => (9 / (8 * (n : ℝ))) ^ (1 / 4 : ℝ)) atTop
      (𝓝 ((0 : ℝ) ^ (1 / 4 : ℝ))) :=
    (Real.continuous_rpow_const (q := (1 / 4 : ℝ)) (by norm_num)).continuousAt.tendsto.comp hzero
  have h0pow : (0 : ℝ) ^ (1 / 4 : ℝ) = 0 := Real.zero_rpow (by norm_num)
  change Tendsto (fun n : ℕ => (9 / (8 * (n : ℝ))) ^ (1 / 4 : ℝ)) atTop (𝓝 0)
  simpa [h0pow] using hrpow

private noncomputable def gridPoint (N i : ℕ) (hi : i ≤ N) : I :=
  ⟨(i : ℝ) / (N : ℝ), by
    constructor
    · positivity
    · rcases eq_or_ne N 0 with hN | hN
      · subst hN
        simp
      · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN))]
        exact_mod_cast hi⟩

private lemma gridPoint_coe (N i : ℕ) (hi : i ≤ N) :
    (gridPoint N i hi : ℝ) = (i : ℝ) / (N : ℝ) := rfl

private lemma mul_gridPoint (N i : ℕ) (hi : i ≤ N) :
    (N : ℝ) * (gridPoint N i hi : ℝ) = i := by
  rcases eq_or_ne N 0 with rfl | hN
  · have hi0 : i = 0 := Nat.le_zero.mp hi
    subst hi0
    simp [gridPoint]
  · rw [gridPoint_coe]
    exact mul_div_cancel₀ (i : ℝ) (Nat.cast_ne_zero.mpr hN)

private lemma gridPoint_mono {N i j : ℕ} (hij : i ≤ j) (hi : i ≤ N) (hj : j ≤ N) :
    gridPoint N i hi ≤ gridPoint N j hj := by
  show (gridPoint N i hi : ℝ) ≤ (gridPoint N j hj : ℝ)
  rw [gridPoint_coe, gridPoint_coe]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hij) (Nat.cast_nonneg N)

private lemma tendsto_gridPoint_of_div {N r : ℕ → ℕ} {hr : ∀ k, r k ≤ N k} {s : I}
    (h : Tendsto (fun k => (r k : ℝ) / (N k : ℝ)) atTop (𝓝 (s : ℝ))) :
    Tendsto (fun k => gridPoint (N k) (r k) (hr k)) atTop (𝓝 s) := by
  rw [tendsto_subtype_rng]
  simpa [gridPoint_coe] using h

private noncomputable def gridFloor (N : ℕ) (s : I) : ℕ := ⌊(N : ℝ) * (s : ℝ)⌋₊

private lemma gridFloor_le (N : ℕ) (s : I) : gridFloor N s ≤ N := by
  have h1 : (gridFloor N s : ℝ) ≤ (N : ℝ) * (s : ℝ) :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) s.property.1)
  have h2 : (N : ℝ) * (s : ℝ) ≤ (N : ℝ) := by
    have hs : (s : ℝ) ≤ 1 := s.property.2
    nlinarith [show (0 : ℝ) ≤ (N : ℝ) from Nat.cast_nonneg N]
  have h3 : (gridFloor N s : ℝ) ≤ (N : ℝ) := h1.trans h2
  exact_mod_cast h3

private lemma gridFloor_approx (N : ℕ) (s : I) :
    |(gridFloor N s : ℝ) - (N : ℝ) * (s : ℝ)| ≤ 1 := by
  have h1 : (gridFloor N s : ℝ) ≤ (N : ℝ) * (s : ℝ) :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) s.property.1)
  have h2 : (N : ℝ) * (s : ℝ) < (gridFloor N s : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [abs_le]
  constructor <;> linarith

private lemma tendsto_gridFloor_div (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (s : I) :
    Tendsto (fun k => (gridFloor (N k) s : ℝ) / (N k : ℝ)) atTop (𝓝 (s : ℝ)) := by
  have hNreal : Tendsto (fun k => (N k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hN
  have hNpos : ∀ᶠ k in atTop, (0 : ℝ) < (N k : ℝ) :=
    hNreal.eventually (eventually_gt_atTop (0 : ℝ))
  have hinv : Tendsto (fun k => ((N k : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hNreal
  have hsub : Tendsto (fun k => (gridFloor (N k) s : ℝ) / (N k : ℝ) - (s : ℝ))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun k => norm_nonneg _) ?_ hinv
    filter_upwards [hNpos] with k hk
    rw [Real.norm_eq_abs]
    have heq : (gridFloor (N k) s : ℝ) / (N k : ℝ) - (s : ℝ) =
        ((gridFloor (N k) s : ℝ) - (N k : ℝ) * (s : ℝ)) / (N k : ℝ) := by
      field_simp [hk.ne']
    rw [heq, abs_div, abs_of_pos hk]
    simpa [one_div] using div_le_div_of_nonneg_right (gridFloor_approx (N k) s) hk.le
  have h := hsub.add_const (s : ℝ)
  simpa using h

/-! ### First and last times of a level in a limit code -/

private lemma continuous_intervalMin_eval (a b : I) :
    Continuous (fun z : C(I, ℝ) => intervalMin z a b) := by
  rw [Metric.continuous_iff]
  intro z ε hε
  refine ⟨ε, hε, fun z' hz' => ?_⟩
  have h := abs_intervalMin_sub_le_norm z' z a b
  have hdist : dist z' z < ε := hz'
  rw [Real.dist_eq]
  rw [dist_eq_norm] at hdist
  exact h.trans_lt hdist

private noncomputable def firstTimeLe (z : C(I, ℝ)) (r : ℝ) : I :=
  @dite I (∃ t : I, z t ≤ -r) (Classical.dec (∃ t : I, z t ≤ -r))
    (fun _ => sInf {t : I | z t ≤ -r}) (fun _ => 1)

private noncomputable def lastTimeLe (z : C(I, ℝ)) (r : ℝ) : I :=
  @dite I (∃ t : I, z t ≤ -r) (Classical.dec (∃ t : I, z t ≤ -r))
    (fun _ => sSup {t : I | z t ≤ -r}) (fun _ => 0)

private lemma isClosed_le_ray (z : C(I, ℝ)) (r : ℝ) :
    IsClosed {t : I | z t ≤ -r} :=
  isClosed_le z.continuous continuous_const

private lemma firstTimeLe_mem {z : C(I, ℝ)} {r : ℝ} (h : ∃ t : I, z t ≤ -r) :
    z (firstTimeLe z r) ≤ -r := by
  unfold firstTimeLe
  rw [dite_eq_left h]
  exact IsClosed.sInf_mem h (isClosed_le_ray z r)

private lemma firstTimeLe_le {z : C(I, ℝ)} {r : ℝ} {t : I} (ht : z t ≤ -r) :
    firstTimeLe z r ≤ t := by
  have h : ∃ t : I, z t ≤ -r := ⟨t, ht⟩
  unfold firstTimeLe
  rw [dite_eq_left h]
  exact csInf_le ⟨⊥, fun _ _ => bot_le⟩ ht

private lemma firstTimeLe_eq_one_of_not_mem {z : C(I, ℝ)} {r : ℝ}
    (h : ¬ ∃ t : I, z t ≤ -r) : firstTimeLe z r = 1 := by
  unfold firstTimeLe
  rw [dite_eq_right h]

private lemma firstTimeLe_mono (z : C(I, ℝ)) : Monotone (firstTimeLe z) := by
  intro r r' hrr
  by_cases h' : ∃ t : I, z t ≤ -r'
  · have h : ∃ t : I, z t ≤ -r := by
      obtain ⟨t, ht⟩ := h'
      exact ⟨t, ht.trans (neg_le_neg hrr)⟩
    unfold firstTimeLe
    rw [dite_eq_left h, dite_eq_left h']
    refine csInf_le_csInf ⟨⊥, fun _ _ => bot_le⟩ ?_ ?_
    · obtain ⟨t, ht⟩ := h'
      exact ⟨t, ht⟩
    · intro t ht
      exact ht.trans (neg_le_neg hrr)
  · have h1 : firstTimeLe z r' = 1 := firstTimeLe_eq_one_of_not_mem h'
    rw [h1]
    exact le_top

private lemma firstTimeLe_label {z : C(I, ℝ)} {r : ℝ} (hr : 0 < r) (hz0 : z 0 = 0)
    (h : ∃ t : I, z t ≤ -r) : z (firstTimeLe z r) = -r := by
  set s : I := firstTimeLe z r
  have hmem : z s ≤ -r := firstTimeLe_mem h
  refine le_antisymm hmem ?_
  by_contra hlt
  push Not at hlt
  have hs_pos : (0 : I) < s := by
    by_contra hle
    have hs0 : s = 0 := le_antisymm (not_lt.mp hle) bot_le
    have hz := hmem
    rw [hs0, hz0] at hz
    linarith
  have hs_pos_real : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
  have hcont : ContinuousAt z s := z.continuous.continuousAt
  have hgap : 0 < (-r) - z s := sub_pos.mpr hlt
  obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp hcont ((-r) - z s) hgap
  set ε : ℝ := min ((s : ℝ) / 2) (δ / 2)
  have hεpos : 0 < ε := lt_min (by linarith) (by linarith)
  have hεs : ε ≤ (s : ℝ) := by
    have hle : ε ≤ (s : ℝ) / 2 := min_le_left _ _
    linarith
  have hεδ : ε < δ := by
    have hle : ε ≤ δ / 2 := min_le_right _ _
    linarith
  let u : I := ⟨(s : ℝ) - ε, by
    constructor
    · linarith
    · have := s.property.2
      linarith [hεpos.le]⟩
  have hus : u < s := by
    show (u : ℝ) < (s : ℝ)
    dsimp [u]
    linarith
  have hudist : dist u s < δ := by
    rw [Subtype.dist_eq, Real.dist_eq]
    have hu : (u : ℝ) = (s : ℝ) - ε := rfl
    rw [hu, show (s : ℝ) - ε - (s : ℝ) = -ε by ring, abs_neg, abs_of_pos hεpos]
    exact hεδ
  have hzu : z u < -r := by
    have hd := hδ hudist
    rw [Real.dist_eq] at hd
    have h2 : z u - z s < (-r) - z s := (abs_lt.mp hd).2
    linarith
  have hle : s ≤ u := firstTimeLe_le hzu.le
  exact not_lt_of_ge hle hus

private lemma isFirstTime_firstTimeLe {z : C(I, ℝ)} {r : ℝ} (hr : 0 < r) (hz0 : z 0 = 0)
    (h : ∃ t : I, z t ≤ -r) :
    IsFirstTime z (firstTimeLe z r) ∧ z (firstTimeLe z r) = -r := by
  have hlabel := firstTimeLe_label hr hz0 h
  refine ⟨?_, hlabel⟩
  intro p hp
  by_contra hle
  push Not at hle
  have hle' : z p ≤ -r := by rw [← hlabel]; exact hle
  exact absurd (firstTimeLe_le hle') (not_le.mpr hp)

private lemma firstTimeLe_eq_of_isFirstTime {z : C(I, ℝ)} {s : I} {r : ℝ}
    (h : IsFirstTime z s) (hs : z s = -r) : firstTimeLe z r = s := by
  have hex : ∃ t : I, z t ≤ -r := ⟨s, by rw [hs]⟩
  refine le_antisymm (firstTimeLe_le (by rw [hs])) ?_
  by_contra hlt
  push Not at hlt
  have hgt : z s < z (firstTimeLe z r) := h (firstTimeLe z r) hlt
  have hmem := firstTimeLe_mem hex
  rw [hs] at hgt
  linarith

private lemma lastTimeLe_mem {z : C(I, ℝ)} {r : ℝ} (h : ∃ t : I, z t ≤ -r) :
    z (lastTimeLe z r) ≤ -r := by
  unfold lastTimeLe
  rw [dite_eq_left h]
  exact (isClosed_le_ray z r).csSup_mem h ⟨⊤, fun _ _ => le_top⟩

private lemma lastTimeLe_ge {z : C(I, ℝ)} {r : ℝ} {t : I} (ht : z t ≤ -r) :
    t ≤ lastTimeLe z r := by
  have h : ∃ t : I, z t ≤ -r := ⟨t, ht⟩
  unfold lastTimeLe
  rw [dite_eq_left h]
  exact le_csSup ⟨⊤, fun _ _ => le_top⟩ ht

private lemma lastTimeLe_eq_zero_of_not_mem {z : C(I, ℝ)} {r : ℝ}
    (h : ¬ ∃ t : I, z t ≤ -r) : lastTimeLe z r = 0 := by
  unfold lastTimeLe
  rw [dite_eq_right h]

private lemma lastTimeLe_anti (z : C(I, ℝ)) : Antitone (lastTimeLe z) := by
  intro r r' hrr
  by_cases h' : ∃ t : I, z t ≤ -r'
  · have h : ∃ t : I, z t ≤ -r := by
      obtain ⟨t, ht⟩ := h'
      exact ⟨t, ht.trans (neg_le_neg hrr)⟩
    unfold lastTimeLe
    rw [dite_eq_left h, dite_eq_left h']
    refine csSup_le_csSup ⟨⊤, fun _ _ => le_top⟩ ?_ ?_
    · exact h'
    · intro t ht
      exact ht.trans (neg_le_neg hrr)
  · have h'0 : lastTimeLe z r' = 0 := lastTimeLe_eq_zero_of_not_mem h'
    rw [h'0]
    exact bot_le

private lemma lastTimeLe_label {z : C(I, ℝ)} {r : ℝ} (hr : 0 < r) (hz1 : z 1 = 0)
    (h : ∃ t : I, z t ≤ -r) : z (lastTimeLe z r) = -r := by
  set s : I := lastTimeLe z r
  have hmem : z s ≤ -r := lastTimeLe_mem h
  refine le_antisymm hmem ?_
  by_contra hlt
  push Not at hlt
  have hslt1 : s < (1 : I) := by
    by_contra hge
    have hs1 : s = 1 := le_antisymm le_top (not_lt.mp hge)
    have hz := hmem
    rw [hs1, hz1] at hz
    linarith
  have hslt1' : (s : ℝ) < 1 := by exact_mod_cast hslt1
  have hcont : ContinuousAt z s := z.continuous.continuousAt
  have hgap : 0 < (-r) - z s := sub_pos.mpr hlt
  obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp hcont ((-r) - z s) hgap
  set ε : ℝ := min ((1 - (s : ℝ)) / 2) (δ / 2)
  have hεpos : 0 < ε := lt_min (by linarith) (by linarith)
  have hε1 : (s : ℝ) + ε ≤ 1 := by
    have hle : ε ≤ (1 - (s : ℝ)) / 2 := min_le_left _ _
    linarith
  have hεδ : ε < δ := by
    have hle : ε ≤ δ / 2 := min_le_right _ _
    linarith
  let u : I := ⟨(s : ℝ) + ε, by
    constructor
    · have := s.property.1
      linarith
    · exact hε1⟩
  have hsu : s < u := by
    show (s : ℝ) < (u : ℝ)
    dsimp [u]
    linarith
  have hudist : dist u s < δ := by
    rw [Subtype.dist_eq, Real.dist_eq]
    have hu : (u : ℝ) = (s : ℝ) + ε := rfl
    rw [hu, show (s : ℝ) + ε - (s : ℝ) = ε by ring, abs_of_pos hεpos]
    exact hεδ
  have hzu : z u < -r := by
    have hd := hδ hudist
    rw [Real.dist_eq] at hd
    have h2 : z u - z s < (-r) - z s := (abs_lt.mp hd).2
    linarith
  have hle : u ≤ lastTimeLe z r := lastTimeLe_ge hzu.le
  exact not_lt_of_ge hle (by simpa [s] using hsu)

private lemma isLastTime_lastTimeLe {z : C(I, ℝ)} {r : ℝ} (hr : 0 < r) (hz1 : z 1 = 0)
    (h : ∃ t : I, z t ≤ -r) :
    IsLastTime z (lastTimeLe z r) ∧ z (lastTimeLe z r) = -r := by
  have hlabel := lastTimeLe_label hr hz1 h
  refine ⟨?_, hlabel⟩
  intro p hp
  by_contra hle
  push Not at hle
  have hle' : z p ≤ -r := by rw [← hlabel]; exact hle
  exact absurd (lastTimeLe_ge hle') (not_le.mpr hp)

private lemma lastTimeLe_eq_of_isLastTime {z : C(I, ℝ)} {s : I} {r : ℝ}
    (h : IsLastTime z s) (hs : z s = -r) : lastTimeLe z r = s := by
  have hex : ∃ t : I, z t ≤ -r := ⟨s, by rw [hs]⟩
  refine le_antisymm ?_ (lastTimeLe_ge (by rw [hs]))
  by_contra hlt
  push Not at hlt
  have hmem : z (lastTimeLe z r) ≤ -r := lastTimeLe_mem hex
  have hgt : z s < z (lastTimeLe z r) := h (lastTimeLe z r) hlt
  rw [hs] at hgt
  linarith

private lemma firstTimeLe_le_iff {z : C(I, ℝ)} {r : ℝ} {q : I} (hq : q < 1) :
    firstTimeLe z r ≤ q ↔ intervalMin z 0 q ≤ -r := by
  constructor
  · intro hle
    have hex : ∃ t : I, z t ≤ -r := by
      by_contra hne
      have h1 : firstTimeLe z r = 1 := firstTimeLe_eq_one_of_not_mem hne
      rw [h1] at hle
      exact absurd hle (not_le.mpr hq)
    have hmem : firstTimeLe z r ∈ Set.uIcc (0 : I) q := by
      rw [uIcc_of_le (show (0 : I) ≤ q from bot_le)]
      exact ⟨bot_le, hle⟩
    exact (intervalMin_le z 0 q hmem).trans (firstTimeLe_mem hex)
  · intro hmin
    obtain ⟨t, ht, hzt⟩ := exists_intervalMin z 0 q
    have hzt' : z t ≤ -r := hzt ▸ hmin
    have htq : t ≤ q := by
      rw [uIcc_of_le (show (0 : I) ≤ q from bot_le)] at ht
      exact ht.2
    exact (firstTimeLe_le hzt').trans htq

private lemma lastTimeLe_lt_iff {z : C(I, ℝ)} {r : ℝ} {q : I} (hq : (0 : I) < q) :
    lastTimeLe z r < q ↔ -r < intervalMin z q 1 := by
  constructor
  · intro hlt
    by_cases hex : ∃ t : I, z t ≤ -r
    · obtain ⟨t, ht, hzt⟩ := exists_intervalMin z q 1
      have hqt : q ≤ t := by
        rw [uIcc_of_le (show q ≤ (1 : I) from le_top)] at ht
        exact ht.1
      have hgt : lastTimeLe z r < t := lt_of_lt_of_le hlt hqt
      by_contra hle
      push Not at hle
      have hle' : z t ≤ -r := hzt.symm.le.trans hle
      have hge : t ≤ lastTimeLe z r := lastTimeLe_ge hle'
      exact not_le_of_gt hgt hge
    · obtain ⟨t, ht, hzt⟩ := exists_intervalMin z q 1
      by_contra hle
      push Not at hle
      have hzt' : z t ≤ -r := hzt.symm.le.trans hle
      exact hex ⟨t, hzt'⟩
  · intro hmin
    by_cases hex : ∃ t : I, z t ≤ -r
    · by_contra hlt
      push Not at hlt
      have hmem : lastTimeLe z r ∈ Set.uIcc q 1 := by
        rw [uIcc_of_le (show q ≤ (1 : I) from le_top)]
        exact ⟨hlt, le_top⟩
      have hle : intervalMin z q 1 ≤ z (lastTimeLe z r) := intervalMin_le z q 1 hmem
      have hz := lastTimeLe_mem hex
      linarith
    · have h0 : lastTimeLe z r = 0 := lastTimeLe_eq_zero_of_not_mem hex
      rw [h0]
      exact hq

private lemma measurable_firstTimeLe (r : ℝ) :
    Measurable (fun z : C(I, ℝ) => firstTimeLe z r) := by
  refine measurable_of_Iic fun q => ?_
  by_cases hq : q = 1
  · subst hq
    have hset : (fun z : C(I, ℝ) => firstTimeLe z r) ⁻¹' Iic (1 : I) = Set.univ := by
      ext z
      simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
      exact le_top
    rw [hset]
    exact MeasurableSet.univ
  · have hqlt : q < 1 := lt_of_le_of_ne q.2.2 hq
    have hset : {z : C(I, ℝ) | firstTimeLe z r ≤ q} =
        {z : C(I, ℝ) | intervalMin z 0 q ≤ -r} := by
      ext z
      exact firstTimeLe_le_iff hqlt
    rw [show (fun z : C(I, ℝ) => firstTimeLe z r) ⁻¹' Iic q =
        {z : C(I, ℝ) | firstTimeLe z r ≤ q} from rfl, hset]
    exact (isClosed_le (continuous_intervalMin_eval 0 q) continuous_const).measurableSet

private lemma measurable_lastTimeLe (r : ℝ) :
    Measurable (fun z : C(I, ℝ) => lastTimeLe z r) := by
  refine measurable_of_Iio fun q => ?_
  by_cases hq0 : q = 0
  · subst hq0
    have hset : {z : C(I, ℝ) | lastTimeLe z r < (0 : I)} = ∅ := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact bot_le
    rw [show (fun z : C(I, ℝ) => lastTimeLe z r) ⁻¹' Iio 0 =
        {z : C(I, ℝ) | lastTimeLe z r < (0 : I)} from rfl, hset]
    exact MeasurableSet.empty
  · have hqpos : (0 : I) < q := lt_of_le_of_ne bot_le (Ne.symm hq0)
    have hset : {z : C(I, ℝ) | lastTimeLe z r < q} =
        {z : C(I, ℝ) | -r < intervalMin z q 1} := by
      ext z
      exact lastTimeLe_lt_iff hqpos
    rw [show (fun z : C(I, ℝ) => lastTimeLe z r) ⁻¹' Iio q =
        {z : C(I, ℝ) | lastTimeLe z r < q} from rfl, hset]
    exact (isOpen_lt continuous_const (continuous_intervalMin_eval q 1)).measurableSet

/-! ### Countable sets of generic levels -/

private lemma rightLim_eq_iInf_seq {f : ℝ → ℝ} (hf : Monotone f) (r : ℝ) :
    Function.rightLim f r = ⨅ n : ℕ, f (r + 1 / ((n : ℝ) + 1)) := by
  rw [hf.rightLim_eq_sInf]
  have hbdd : BddBelow (Set.range fun n : ℕ => f (r + 1 / ((n : ℝ) + 1))) := by
    refine ⟨f r, ?_⟩
    rintro _ ⟨n, rfl⟩
    apply hf
    have hpos : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
    show r ≤ r + 1 / ((n : ℝ) + 1)
    linarith
  apply le_antisymm
  · refine le_ciInf fun n => ?_
    have hmem : f (r + 1 / ((n : ℝ) + 1)) ∈ f '' Set.Ioi r := by
      refine ⟨r + 1 / ((n : ℝ) + 1), ?_, rfl⟩
      have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
      show r < r + 1 / ((n : ℝ) + 1)
      linarith
    apply csInf_le
    · refine ⟨f r, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      exact hf hy.le
    · exact hmem
  · refine le_csInf ?_ ?_
    · refine ⟨f (r + 1), ?_⟩
      refine ⟨r + 1, ?_, rfl⟩
      exact lt_add_one r
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hy)
      have hle : r + 1 / ((n : ℝ) + 1) ≤ y := by linarith
      exact (ciInf_le hbdd n).trans (hf hle)

private lemma leftLim_eq_iSup_seq {f : ℝ → ℝ} (hf : Monotone f) (r : ℝ) :
    Function.leftLim f r = ⨆ n : ℕ, f (r - 1 / ((n : ℝ) + 1)) := by
  rw [hf.leftLim_eq_sSup]
  have hbdd : BddAbove (Set.range fun n : ℕ => f (r - 1 / ((n : ℝ) + 1))) := by
    refine ⟨f r, ?_⟩
    rintro _ ⟨n, rfl⟩
    apply hf
    have hpos : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
    show r - 1 / ((n : ℝ) + 1) ≤ r
    linarith
  apply le_antisymm
  · refine csSup_le ?_ ?_
    · refine ⟨f (r - 1), ?_⟩
      refine ⟨r - 1, ?_, rfl⟩
      exact sub_one_lt r
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hy)
      have hle : y ≤ r - 1 / ((n : ℝ) + 1) := by linarith
      exact (hf hle).trans (le_ciSup hbdd n)
  · refine ciSup_le fun n => ?_
    have hmem : f (r - 1 / ((n : ℝ) + 1)) ∈ f '' Set.Iio r := by
      refine ⟨r - 1 / ((n : ℝ) + 1), ?_, rfl⟩
      have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
      show r - 1 / ((n : ℝ) + 1) < r
      linarith
    apply le_csSup
    · refine ⟨f r, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      exact hf hy.le
    · exact hmem

private lemma ofReal_finset_sum {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ S, 0 ≤ f i) :
    ∑ i ∈ S, ENNReal.ofReal (f i) = ENNReal.ofReal (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      ENNReal.ofReal_add (hf a (Finset.mem_insert_self a s)) ?_]
    · rw [ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]
    · exact Finset.sum_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)

private lemma sum_jump_le_one {f : ℝ → ℝ} (hf : Monotone f)
    (h0 : ∀ r, 0 ≤ f r) (h1 : ∀ r, f r ≤ 1) (S : Finset ℝ) :
    ∑ r ∈ S, (Function.rightLim f r - Function.leftLim f r) ≤ 1 := by
  classical
  have hleft_nonneg : ∀ r, 0 ≤ Function.leftLim f r := by
    intro r
    have hle : f (r - 1) ≤ Function.leftLim f r := hf.le_leftLim (by linarith)
    exact (h0 (r - 1)).trans hle
  have hright_le_one : ∀ r, Function.rightLim f r ≤ 1 := by
    intro r
    have hle : Function.rightLim f r ≤ f (r + 1) := hf.rightLim_le (by linarith)
    exact hle.trans (h1 (r + 1))
  have hmain : ∀ S : Finset ℝ, ∀ h : S.Nonempty,
      ∑ r ∈ S, (Function.rightLim f r - Function.leftLim f r) ≤
        1 - Function.leftLim f (S.min' h) := by
    intro S
    induction S using Finset.induction_on_min with
    | empty => intro h; exact absurd h Finset.not_nonempty_empty
    | insert a s ha ih =>
      intro hs
      have hmin : (insert a s).min' hs = a := by
        apply le_antisymm
        · exact Finset.min'_le (insert a s) a (Finset.mem_insert_self a s)
        · refine Finset.le_min' (insert a s) hs a ?_
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxs
          · exact le_rfl
          · exact (ha x hxs).le
      have ha_sum : a ∉ s := by
        intro ha'
        exact (ha a ha').false
      rw [hmin, Finset.sum_insert ha_sum]
      by_cases hs0 : s.Nonempty
      · have hih := ih hs0
        have hamin : a < s.min' hs0 := ha _ (Finset.min'_mem s hs0)
        have hle : Function.rightLim f a ≤ Function.leftLim f (s.min' hs0) :=
          hf.rightLim_le_leftLim hamin
        have hsum := hih
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hs0]
        simp only [Finset.sum_empty, add_zero]
        have := hright_le_one a
        linarith
  by_cases hS : S.Nonempty
  · have h := hmain S hS
    have hnn := hleft_nonneg (S.min' hS)
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    simp

private lemma exists_countable_continuousAt_of_monotone
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (g : ℝ → Ω → ℝ)
    (hmeas : ∀ r, Measurable (g r))
    (hmono : ∀ ω, Monotone (fun r => g r ω))
    (h0 : ∀ r ω, 0 ≤ g r ω) (h1 : ∀ r ω, g r ω ≤ 1) :
    ∃ N : Set ℝ, N.Countable ∧ ∀ r ∉ N, ∀ᵐ ω ∂μ,
      ContinuousAt (fun s => g s ω) r := by
  classical
  let JT : ℝ → Ω → ℝ≥0∞ := fun r ω =>
    ENNReal.ofReal (Function.rightLim (fun s => g s ω) r -
      Function.leftLim (fun s => g s ω) r)
  have hJT_meas : ∀ r, Measurable (JT r) := by
    intro r
    have hR : Measurable (fun ω => Function.rightLim (fun s => g s ω) r) := by
      have heq : (fun ω => Function.rightLim (fun s => g s ω) r) =
          fun ω => ⨅ n : ℕ, g (r + 1 / ((n : ℝ) + 1)) ω := by
        funext ω
        exact rightLim_eq_iInf_seq (hmono ω) r
      rw [heq]
      exact Measurable.iInf fun n => hmeas _
    have hL : Measurable (fun ω => Function.leftLim (fun s => g s ω) r) := by
      have heq : (fun ω => Function.leftLim (fun s => g s ω) r) =
          fun ω => ⨆ n : ℕ, g (r - 1 / ((n : ℝ) + 1)) ω := by
        funext ω
        exact leftLim_eq_iSup_seq (hmono ω) r
      rw [heq]
      exact Measurable.iSup fun n => hmeas _
    exact ENNReal.measurable_ofReal.comp (hR.sub hL)
  have hJT_le_one : ∀ r ω, JT r ω ≤ 1 := by
    intro r ω
    have hR1 : Function.rightLim (fun s => g s ω) r ≤ 1 := by
      have hle : Function.rightLim (fun s => g s ω) r ≤ g (r + 1) ω :=
        (hmono ω).rightLim_le (by linarith)
      exact hle.trans (h1 (r + 1) ω)
    have hL0 : 0 ≤ Function.leftLim (fun s => g s ω) r := by
      have hle : g (r - 1) ω ≤ Function.leftLim (fun s => g s ω) r :=
        (hmono ω).le_leftLim (by linarith)
      exact (h0 (r - 1) ω).trans hle
    have hdiff : Function.rightLim (fun s => g s ω) r -
        Function.leftLim (fun s => g s ω) r ≤ 1 := by linarith
    dsimp [JT]
    exact (ENNReal.ofReal_le_ofReal hdiff).trans (by rw [ENNReal.ofReal_one])
  have hInt_le_one : ∀ r, ∫⁻ ω, JT r ω ∂μ ≤ 1 := by
    intro r
    calc ∫⁻ ω, JT r ω ∂μ ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂μ :=
          MeasureTheory.lintegral_mono (hJT_le_one r)
      _ = 1 := by rw [MeasureTheory.lintegral_const]; simp
  let c : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal (1 / (((k + 1 : ℕ) : ℝ)))
  have hc_pos : ∀ k, 0 < c k := by
    intro k
    exact ENNReal.ofReal_pos.mpr (by positivity)
  have hc_ne_zero : ∀ k, c k ≠ 0 := fun k => (hc_pos k).ne'
  have hc_ne_top : ∀ k, c k ≠ ⊤ := fun k => ENNReal.ofReal_ne_top
  have hc_inv : ∀ k, c k = (((k + 1 : ℕ) : ℝ≥0∞))⁻¹ := by
    intro k
    have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    dsimp [c]
    rw [one_div, ENNReal.ofReal_inv_of_pos hpos, ENNReal.ofReal_natCast]
  have hc_tendsto : Tendsto c atTop (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa [c, Nat.cast_add, Nat.cast_one, ENNReal.ofReal_zero] using h
  let Bk : ℕ → Set ℝ := fun k =>
    {r | c k < μ {ω | c k < JT r ω}}
  have hBk_finite : ∀ k, (Bk k).Finite := by
    intro k
    by_contra hfin
    have hinf : (Bk k).Infinite := hfin
    obtain ⟨S, hS_sub, hS_card⟩ := hinf.exists_subset_card_eq ((k + 1) ^ 2)
    have hS_sub : ∀ r ∈ S, r ∈ Bk k := by
      intro r hr
      exact hS_sub (by simpa using hr)
    have hS_nonempty : S.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hS0
      have := hS_card
      rw [hS0] at this
      simp at this
      have hk : k + 1 ≠ 0 := Nat.succ_ne_zero k
      exact pow_ne_zero 2 hk (by simpa using this.symm)
    have hterm : ∀ r ∈ S, c k * c k < ∫⁻ ω, JT r ω ∂μ := by
      intro r hr
      have hBr : c k < μ {ω | c k < JT r ω} := hS_sub r hr
      have hAmeas : MeasurableSet {ω | c k < JT r ω} :=
        (isOpen_Ioi).measurableSet.preimage (hJT_meas r)
      have hle : c k * μ {ω | c k < JT r ω} ≤ ∫⁻ ω, JT r ω ∂μ := by
        have hmono' : (fun ω => {ω | c k < JT r ω}.indicator (fun _ => c k) ω) ≤ JT r := by
          intro ω
          by_cases hω : ω ∈ {ω | c k < JT r ω}
          · have hω' : c k < JT r ω := hω
            simp [Set.indicator_of_mem hω, le_of_lt hω']
          · simp [Set.indicator_of_notMem hω]
        calc c k * μ {ω | c k < JT r ω}
            = ∫⁻ ω, {ω | c k < JT r ω}.indicator (fun _ => c k) ω ∂μ := by
              rw [MeasureTheory.lintegral_indicator_const hAmeas, mul_comm]
          _ ≤ ∫⁻ ω, JT r ω ∂μ := MeasureTheory.lintegral_mono hmono'
      have hlt_mul : c k * c k < c k * μ {ω | c k < JT r ω} :=
        ENNReal.mul_lt_mul_right (hc_ne_zero k) (hc_ne_top k) hBr
      exact hlt_mul.trans_le hle
    have hsum_c : ∑ r ∈ S, c k * c k = S.card * (c k * c k) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have hsum_lt : S.card * (c k * c k) < ∑ r ∈ S, ∫⁻ ω, JT r ω ∂μ := by
      obtain ⟨r0, hr0⟩ := hS_nonempty
      have hfin_rest : ∑ r ∈ S.erase r0, ∫⁻ ω, JT r ω ∂μ ≠ ⊤ := by
        refine ne_of_lt ?_
        rw [ENNReal.sum_lt_top]
        exact fun r _ => lt_of_le_of_lt (hInt_le_one r) ENNReal.one_lt_top
      have hrest : ∑ r ∈ S.erase r0, c k * c k ≤
          ∑ r ∈ S.erase r0, ∫⁻ ω, JT r ω ∂μ :=
        Finset.sum_le_sum fun r hr => (hterm r (Finset.mem_of_mem_erase hr)).le
      have hsplit_c : ∑ r ∈ S, c k * c k =
          c k * c k + ∑ r ∈ S.erase r0, c k * c k :=
        (Finset.add_sum_erase S (fun _ => c k * c k) hr0).symm
      have hsplit_i : ∑ r ∈ S, ∫⁻ ω, JT r ω ∂μ =
          ∫⁻ ω, JT r0 ω ∂μ + ∑ r ∈ S.erase r0, ∫⁻ ω, JT r ω ∂μ :=
        (Finset.add_sum_erase S (fun r => ∫⁻ ω, JT r ω ∂μ) hr0).symm
      rw [← hsum_c, hsplit_c, hsplit_i]
      calc c k * c k + ∑ r ∈ S.erase r0, c k * c k
          ≤ c k * c k + ∑ r ∈ S.erase r0, ∫⁻ ω, JT r ω ∂μ :=
            add_le_add (le_refl _) hrest
        _ < ∫⁻ ω, JT r0 ω ∂μ + ∑ r ∈ S.erase r0, ∫⁻ ω, JT r ω ∂μ :=
            ENNReal.add_lt_add_right hfin_rest (hterm r0 hr0)
    have hpoint : ∀ ω, ∑ r ∈ S, JT r ω ≤ 1 := by
      intro ω
      have hsum_real : ∑ r ∈ S, (Function.rightLim (fun s => g s ω) r -
          Function.leftLim (fun s => g s ω) r) ≤ 1 :=
        sum_jump_le_one (hmono ω) (fun r => h0 r ω) (fun r => h1 r ω) S
      have hnn : ∀ r ∈ S, 0 ≤ Function.rightLim (fun s => g s ω) r -
          Function.leftLim (fun s => g s ω) r := by
        intro r _
        exact sub_nonneg.mpr ((hmono ω).leftLim_le_rightLim le_rfl)
      have hsum_enn : ∑ r ∈ S, JT r ω =
          ENNReal.ofReal (∑ r ∈ S, (Function.rightLim (fun s => g s ω) r -
            Function.leftLim (fun s => g s ω) r)) := by
        dsimp [JT]
        exact ofReal_finset_sum S _ hnn
      rw [hsum_enn]
      exact (ENNReal.ofReal_le_ofReal hsum_real).trans (by rw [ENNReal.ofReal_one])
    have hlin : ∑ r ∈ S, ∫⁻ ω, JT r ω ∂μ ≤ 1 := by
      have hsum_meas : ∀ r ∈ S, Measurable (JT r) := fun r _ => hJT_meas r
      rw [← MeasureTheory.lintegral_finsetSum S hsum_meas]
      calc ∫⁻ ω, ∑ r ∈ S, JT r ω ∂μ
          ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂μ := MeasureTheory.lintegral_mono hpoint
        _ = 1 * μ Set.univ := MeasureTheory.lintegral_const 1
        _ = 1 := by simp
    have hcard_mul : S.card * (c k * c k) = 1 := by
      rw [hS_card]
      have hN : (((k + 1 : ℕ) : ℝ≥0∞)) * c k = 1 := by
        rw [hc_inv k, ENNReal.mul_inv_cancel]
        · exact_mod_cast Nat.succ_ne_zero k
        · exact ENNReal.natCast_ne_top (k + 1)
      have hN2 : (((k + 1 : ℕ) ^ 2 : ℕ) : ℝ≥0∞) =
          (((k + 1 : ℕ) : ℝ≥0∞)) * (((k + 1 : ℕ) : ℝ≥0∞)) := by
        rw [pow_two, Nat.cast_mul]
      rw [hN2]
      calc (((k + 1 : ℕ) : ℝ≥0∞) * ((k + 1 : ℕ) : ℝ≥0∞)) * (c k * c k)
          = ((((k + 1 : ℕ) : ℝ≥0∞) * c k) * (((k + 1 : ℕ) : ℝ≥0∞) * c k)) := by
            ring
        _ = 1 := by rw [hN, one_mul]
    have hle1 : S.card * (c k * c k) < 1 := hsum_lt.trans_le hlin
    rw [hcard_mul] at hle1
    exact lt_irrefl 1 hle1
  let N : Set ℝ := ⋃ k, Bk k
  have hN_count : N.Countable := by
    have hfin : ∀ k, (Bk k).Countable := fun k => (hBk_finite k).countable
    exact Set.countable_iUnion hfin
  refine ⟨N, hN_count, ?_⟩
  intro r hr
  have hr_not : ∀ k, r ∉ Bk k := by
    intro k hk
    exact hr (Set.mem_iUnion.mpr ⟨k, hk⟩)
  have hmeas_le : ∀ k, μ {ω | c k < JT r ω} ≤ c k := by
    intro k
    have hnot := hr_not k
    exact le_of_not_gt hnot
  have hzero_j : ∀ j, μ {ω | c j < JT r ω} = 0 := by
    intro j
    have hbound : ∀ᶠ k in atTop, μ {ω | c j < JT r ω} ≤ c k := by
      filter_upwards [Filter.eventually_ge_atTop j] with k hk
      have hsub : {ω | c j < JT r ω} ⊆ {ω | c k < JT r ω} := by
        intro ω hω
        have hle_c : c k ≤ c j := by
          dsimp [c]
          apply ENNReal.ofReal_le_ofReal
          have hjk : ((j + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
            exact_mod_cast (Nat.add_le_add_right hk 1)
          exact one_div_le_one_div_of_le (by positivity) hjk
        exact lt_of_le_of_lt hle_c hω
      exact (measure_mono hsub).trans (hmeas_le k)
    have hconst : Tendsto (fun _ : ℕ => μ {ω | c j < JT r ω}) atTop
        (𝓝 (μ {ω | c j < JT r ω})) := tendsto_const_nhds
    have hle0 : μ {ω | c j < JT r ω} ≤ 0 := le_of_tendsto_of_tendsto hconst hc_tendsto hbound
    exact le_antisymm hle0 bot_le
  have hzero : μ {ω | JT r ω ≠ 0} = 0 := by
    have hset : {ω | JT r ω ≠ 0} = ⋃ j, {ω | c j < JT r ω} := by
      ext ω
      constructor
      · intro hne
        have hpos : 0 < JT r ω := lt_of_le_of_ne (bot_le) (Ne.symm hne)
        have hev : ∀ᶠ j in atTop, c j < JT r ω :=
          hc_tendsto.eventually (Iio_mem_nhds hpos)
        obtain ⟨j, hj⟩ := hev.exists
        exact Set.mem_iUnion.mpr ⟨j, hj⟩
      · intro hmem
        rw [Set.mem_iUnion] at hmem
        obtain ⟨j, hj⟩ := hmem
        have hpos : 0 < c j := hc_pos j
        exact ne_of_gt (hpos.trans hj)
    rw [hset]
    exact MeasureTheory.measure_iUnion_null hzero_j
  filter_upwards [MeasureTheory.ae_iff.mpr hzero] with ω hω
  have hJT0 : JT r ω = 0 := hω
  have hsub : Function.rightLim (fun s => g s ω) r -
      Function.leftLim (fun s => g s ω) r ≤ 0 := by
    have := hJT0
    dsimp [JT] at this
    exact ENNReal.ofReal_eq_zero.mp this
  have hle : Function.leftLim (fun s => g s ω) r ≤
      Function.rightLim (fun s => g s ω) r :=
    (hmono ω).leftLim_le_rightLim le_rfl
  have heq : Function.leftLim (fun s => g s ω) r =
      Function.rightLim (fun s => g s ω) r := le_antisymm hle (by linarith)
  exact (hmono ω).continuousAt_iff_leftLim_eq_rightLim.mpr heq

/-! ### Measurable levels and generic levels -/

private abbrev TripleSpace := C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)

private lemma continuousAt_one_sub_iff {f : ℝ → ℝ} {r : ℝ} :
    ContinuousAt (fun s => 1 - f s) r ↔ ContinuousAt f r := by
  rw [ContinuousAt, ContinuousAt]
  constructor
  · intro h
    have h2 : Tendsto (fun s => 1 - (1 - f s)) (𝓝 r) (𝓝 (1 - (1 - f r))) :=
      tendsto_const_nhds.sub h
    simpa using h2
  · intro h
    exact tendsto_const_nhds.sub h

private lemma exists_countable_good_levels
    (π : ProbabilityMeasure TripleSpace) (x : ℝ) :
    ∃ N : Set ℝ, N.Countable ∧ ∀ r ∉ N,
      ∀ᵐ w ∂(π : Measure TripleSpace),
        ContinuousAt (fun s => firstTimeLe w.2.1 s) r ∧
        ContinuousAt (fun s => firstTimeLe w.2.1 s) (r - x) ∧
        ContinuousAt (fun s => firstTimeLe w.2.1 s) (r + x) ∧
        ContinuousAt (fun s => lastTimeLe w.2.1 s) r := by
  classical
  have hm1 : ∀ r, Measurable (fun w : TripleSpace => (firstTimeLe w.2.1 r : ℝ)) := by
    intro r
    exact (continuous_subtype_val.measurable.comp (measurable_firstTimeLe r)).comp
      (continuous_fst.comp continuous_snd).measurable
  have hm2 : ∀ r, Measurable (fun w : TripleSpace => 1 - (lastTimeLe w.2.1 r : ℝ)) := by
    intro r
    exact measurable_const.sub
      ((continuous_subtype_val.measurable.comp (measurable_lastTimeLe r)).comp
        (continuous_fst.comp continuous_snd).measurable)
  have hmono1 : ∀ w : TripleSpace, Monotone (fun r => (firstTimeLe w.2.1 r : ℝ)) := by
    intro w r r' hrr
    exact Subtype.coe_le_coe.mpr (firstTimeLe_mono w.2.1 hrr)
  have hmono2 : ∀ w : TripleSpace, Monotone (fun r => 1 - (lastTimeLe w.2.1 r : ℝ)) := by
    intro w r r' hrr
    have h := lastTimeLe_anti w.2.1 hrr
    have h' : (lastTimeLe w.2.1 r' : ℝ) ≤ (lastTimeLe w.2.1 r : ℝ) := Subtype.coe_le_coe.mpr h
    linarith
  have h01 : ∀ r (w : TripleSpace), 0 ≤ (firstTimeLe w.2.1 r : ℝ) :=
    fun r w => (firstTimeLe w.2.1 r).property.1
  have h11 : ∀ r (w : TripleSpace), (firstTimeLe w.2.1 r : ℝ) ≤ 1 :=
    fun r w => (firstTimeLe w.2.1 r).property.2
  have h02 : ∀ r (w : TripleSpace), 0 ≤ 1 - (lastTimeLe w.2.1 r : ℝ) := by
    intro r w
    have := (lastTimeLe w.2.1 r).property.2
    linarith
  have h12 : ∀ r (w : TripleSpace), 1 - (lastTimeLe w.2.1 r : ℝ) ≤ 1 := by
    intro r w
    have := (lastTimeLe w.2.1 r).property.1
    linarith
  obtain ⟨N1, hN1c, hN1⟩ := exists_countable_continuousAt_of_monotone
    (π : Measure TripleSpace) (fun r w => (firstTimeLe w.2.1 r : ℝ)) hm1 hmono1 h01 h11
  obtain ⟨N2, hN2c, hN2⟩ := exists_countable_continuousAt_of_monotone
    (π : Measure TripleSpace) (fun r w => 1 - (lastTimeLe w.2.1 r : ℝ)) hm2 hmono2 h02 h12
  let N : Set ℝ := N1 ∪ N2 ∪ N1.image (· + x) ∪ N1.image (· - x)
  have hNc : N.Countable := by
    exact (hN1c.union hN2c).union (hN1c.image _) |>.union (hN1c.image _)
  refine ⟨N, hNc, ?_⟩
  intro r hr
  have hr1 : r ∉ N1 := fun h => hr (Or.inl (Or.inl (Or.inl h)))
  have hr2 : r ∉ N2 := fun h => hr (Or.inl (Or.inl (Or.inr h)))
  have hrm : r - x ∉ N1 := by
    intro h
    have hmem : r ∈ N1.image (· + x) := by
      have := Set.mem_image_of_mem (· + x) h
      simpa using this
    exact hr (Or.inl (Or.inr hmem))
  have hrp : r + x ∉ N1 := by
    intro h
    have hmem : r ∈ N1.image (· - x) := by
      have := Set.mem_image_of_mem (· - x) h
      simpa using this
    exact hr (Or.inr hmem)
  filter_upwards [hN1 r hr1, hN1 (r - x) hrm, hN1 (r + x) hrp, hN2 r hr2] with w hw1 hw2 hw3 hw4
  have h1 : ContinuousAt (fun s => firstTimeLe w.2.1 s) r := tendsto_subtype_rng.mpr hw1
  have h2 : ContinuousAt (fun s => firstTimeLe w.2.1 s) (r - x) := tendsto_subtype_rng.mpr hw2
  have h3 : ContinuousAt (fun s => firstTimeLe w.2.1 s) (r + x) := tendsto_subtype_rng.mpr hw3
  have h4real : ContinuousAt (fun s => (lastTimeLe w.2.1 s : ℝ)) r :=
    continuousAt_one_sub_iff.mp hw4
  have h4 : ContinuousAt (fun s => lastTimeLe w.2.1 s) r := tendsto_subtype_rng.mpr h4real
  exact ⟨h1, h2, h3, h4⟩

private lemma measure_le_liminf_of_eventually_mem {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {A : Set α} {B : ℕ → Set α}
    (h : ∀ x ∈ A, ∀ᶠ n in atTop, x ∈ B n) :
    μ A ≤ liminf (fun n => μ (B n)) atTop := by
  let C : ℕ → Set α := fun j => ⋂ k ∈ {k : ℕ | j ≤ k}, B k
  have hCmono : Monotone C := by
    intro j j' hjj x hx
    simp only [C, Set.mem_iInter, Set.mem_ofPred_eq] at hx ⊢
    intro k hk
    exact hx k (hjj.trans hk)
  have hsub : A ⊆ ⋃ j, C j := by
    intro x hx
    obtain ⟨j, hj⟩ := eventually_atTop.mp (h x hx)
    exact Set.mem_iUnion.mpr ⟨j, by
      simp only [C, Set.mem_iInter, Set.mem_ofPred_eq]
      intro k hk
      exact hj k hk⟩
  calc μ A ≤ μ (⋃ j, C j) := measure_mono hsub
    _ = ⨆ j, μ (C j) := hCmono.measure_iUnion
    _ ≤ liminf (fun n => μ (B n)) atTop := by
      rw [Filter.liminf_eq_iSup_iInf]
      refine iSup_le fun j => ?_
      have hle : μ (C j) ≤ ⨅ k ∈ {k : ℕ | j ≤ k}, μ (B k) := by
        refine le_iInf fun k => le_iInf fun hk => ?_
        exact measure_mono (fun x hx => (Set.mem_iInter₂.mp hx) k hk)
      exact hle.trans (le_iSup₂
        (f := fun (s : Set ℕ) (_ : s ∈ atTop) => ⨅ k ∈ s, μ (B k))
        {k : ℕ | j ≤ k} (Filter.mem_atTop j))

/-! ### Contour labels -/

private lemma contourLabels_getD_zero (T : IncrementTree) (x : ℤ) :
    (T.contourLabels x).getD 0 0 = x := by
  cases T with
  | nil => simp [IncrementTree.contourLabels]
  | node ε t s => simp [IncrementTree.contourLabels]

private lemma contourLabels_ne_nil (T : IncrementTree) (x : ℤ) : T.contourLabels x ≠ [] := by
  cases T with
  | nil => simp [IncrementTree.contourLabels]
  | node ε t s => simp [IncrementTree.contourLabels]

private lemma getLast?_cons_of_ne_nil {α : Type*} (a : α) {l : List α} (h : l ≠ []) :
    (a :: l).getLast? = l.getLast? := by
  cases l with
  | nil => exact absurd rfl h
  | cons b bs => rfl

private lemma getLast?_contourLabels (T : IncrementTree) (x : ℤ) :
    (T.contourLabels x).getLast? = some x := by
  induction T generalizing x with
  | nil => simp [IncrementTree.contourLabels]
  | node ε t s iht ihs =>
    change (x :: (IncrementTree.contourLabels t (x + ε) ++
      IncrementTree.contourLabels s x)).getLast? = some x
    have hs : IncrementTree.contourLabels s x ≠ [] := contourLabels_ne_nil s x
    have htail : IncrementTree.contourLabels t (x + ε) ++ IncrementTree.contourLabels s x ≠ [] :=
      List.append_ne_nil_of_right_ne_nil _ hs
    rw [getLast?_cons_of_ne_nil x htail, List.getLast?_append]
    simp [ihs]

private lemma contourLabels_getD_last (T : IncrementTree) (x : ℤ) :
    (T.contourLabels x).getD (2 * T.numNodes) 0 = x := by
  have hlen : (T.contourLabels x).length = 2 * T.numNodes + 1 :=
    IncrementTree.length_contourLabels T x
  have hlast : (T.contourLabels x).getLast? = some x := getLast?_contourLabels T x
  have hidx : 2 * T.numNodes = (T.contourLabels x).length - 1 := by omega
  rw [List.getD_eq_getElem?_getD, hidx, ← List.getLast?_eq_getElem?, hlast]
  rfl

/-! ### Evaluation of scaled functions at grid points -/

private lemma tendsto_eval_of_tendsto {z : ℕ → C(I, ℝ)} {z₀ : C(I, ℝ)}
    {u : ℕ → I} {u₀ : I}
    (hz : Tendsto z atTop (𝓝 z₀)) (hu : Tendsto u atTop (𝓝 u₀)) :
    Tendsto (fun k => z k (u k)) atTop (𝓝 (z₀ u₀)) := by
  rw [tendsto_iff_dist_tendsto_zero] at hz ⊢
  have h2 : Tendsto (fun k => z₀ (u k)) atTop (𝓝 (z₀ u₀)) :=
    (z₀.continuous.tendsto u₀).comp hu
  have hdist2 : Tendsto (fun k => dist (z₀ (u k)) (z₀ u₀)) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp h2
  have hsum : Tendsto (fun k => dist (z k) z₀ + dist (z₀ (u k)) (z₀ u₀)) atTop (𝓝 0) := by
    simpa using hz.add hdist2
  refine squeeze_zero (fun k => dist_nonneg) (fun k => ?_) hsum
  calc dist (z k (u k)) (z₀ u₀)
      ≤ dist (z k (u k)) (z₀ (u k)) + dist (z₀ (u k)) (z₀ u₀) := dist_triangle _ _ _
    _ ≤ dist (z k) z₀ + dist (z₀ (u k)) (z₀ u₀) := by
        gcongr
        exact ContinuousMap.dist_apply_le_dist (u k)

private lemma tendsto_eval₂_of_tendsto {D : ℕ → C(I × I, ℝ)} {D₀ : C(I × I, ℝ)}
    {p : ℕ → I × I} {p₀ : I × I}
    (hD : Tendsto D atTop (𝓝 D₀)) (hp : Tendsto p atTop (𝓝 p₀)) :
    Tendsto (fun k => D k (p k)) atTop (𝓝 (D₀ p₀)) := by
  rw [tendsto_iff_dist_tendsto_zero] at hD ⊢
  have h2 : Tendsto (fun k => D₀ (p k)) atTop (𝓝 (D₀ p₀)) :=
    (D₀.continuous.tendsto p₀).comp hp
  have hdist2 : Tendsto (fun k => dist (D₀ (p k)) (D₀ p₀)) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp h2
  have hsum : Tendsto (fun k => dist (D k) D₀ + dist (D₀ (p k)) (D₀ p₀)) atTop (𝓝 0) := by
    simpa using hD.add hdist2
  refine squeeze_zero (fun k => dist_nonneg) (fun k => ?_) hsum
  calc dist (D k (p k)) (D₀ p₀)
      ≤ dist (D k (p k)) (D₀ (p k)) + dist (D₀ (p k)) (D₀ p₀) := dist_triangle _ _ _
    _ ≤ dist (D k) D₀ + dist (D₀ (p k)) (D₀ p₀) := by
        gcongr
        exact ContinuousMap.dist_apply_le_dist (p k)

private lemma scaledLabels_apply_grid {n : ℕ} (T : IncrementTreeWithEdges n) {i : ℕ}
    (hi : i ≤ 2 * n) :
    T.scaledLabels (gridPoint (2 * n) i hi) =
      distanceScale n * ((T.1.contourLabels 0).getD i 0 : ℝ) := by
  rw [IncrementTreeWithEdges.scaledLabels_apply_of_eq T hi (mul_gridPoint _ _ _)]
  rfl

private lemma scaledDist_apply_grid {n : ℕ} (T : IncrementTreeWithEdges n) {i j : ℕ}
    (hi : i ≤ 2 * n) (hj : j ≤ 2 * n) :
    T.scaledDist (gridPoint (2 * n) i hi, gridPoint (2 * n) j hj) =
      distanceScale n * (T.1.mapDist i j : ℝ) := by
  rw [IncrementTreeWithEdges.scaledDist, ContinuousMap.smul_apply, smul_eq_mul,
    interpolate₂_apply_of_eq _ hi hj (mul_gridPoint _ _ _) (mul_gridPoint _ _ _)]

private lemma tendsto_scaledLabels_of_div {φ : ℕ → ℕ}
    {T : ∀ k, IncrementTreeWithEdges (φ k)} {z : C(I, ℝ)}
    (hz : Tendsto (fun k => (T k).scaledLabels) atTop (𝓝 z))
    {r : ℕ → ℕ} (hr : ∀ k, r k ≤ 2 * φ k) {s : I}
    (hdiv : Tendsto (fun k => (r k : ℝ) / (2 * φ k : ℕ)) atTop (𝓝 (s : ℝ))) :
    Tendsto (fun k => distanceScale (φ k) *
      (((T k).1.contourLabels 0).getD (r k) 0 : ℝ)) atTop (𝓝 (z s)) := by
  have hgrid : Tendsto (fun k => gridPoint (2 * φ k) (r k) (hr k)) atTop (𝓝 s) :=
    tendsto_gridPoint_of_div hdiv
  have h := tendsto_eval_of_tendsto hz hgrid
  refine h.congr' (Eventually.of_forall fun k => ?_)
  exact scaledLabels_apply_grid (T k) (hr k)

private lemma tendsto_scaledDist_of_div {φ : ℕ → ℕ}
    {T : ∀ k, IncrementTreeWithEdges (φ k)} {D : C(I × I, ℝ)}
    (hD : Tendsto (fun k => (T k).scaledDist) atTop (𝓝 D))
    {r r' : ℕ → ℕ} (hr : ∀ k, r k ≤ 2 * φ k) (hr' : ∀ k, r' k ≤ 2 * φ k)
    {s t : I}
    (hdiv : Tendsto (fun k => (r k : ℝ) / (2 * φ k : ℕ)) atTop (𝓝 (s : ℝ)))
    (hdiv' : Tendsto (fun k => (r' k : ℝ) / (2 * φ k : ℕ)) atTop (𝓝 (t : ℝ))) :
    Tendsto (fun k => distanceScale (φ k) *
      ((T k).1.mapDist (r k) (r' k) : ℝ)) atTop (𝓝 (D (s, t))) := by
  have hgrid : Tendsto (fun k => gridPoint (2 * φ k) (r k) (hr k)) atTop (𝓝 s) :=
    tendsto_gridPoint_of_div hdiv
  have hgrid' : Tendsto (fun k => gridPoint (2 * φ k) (r' k) (hr' k)) atTop (𝓝 t) :=
    tendsto_gridPoint_of_div hdiv'
  have hpair : Tendsto (fun k => (gridPoint (2 * φ k) (r k) (hr k),
      gridPoint (2 * φ k) (r' k) (hr' k))) atTop (𝓝 (s, t)) :=
    hgrid.prodMk_nhds hgrid'
  have h := tendsto_eval₂_of_tendsto hD hpair
  refine h.congr' (Eventually.of_forall fun k => ?_)
  exact scaledDist_apply_grid (T k) (hr k) (hr' k)

private lemma tendsto_scaledContour_of_div {φ : ℕ → ℕ}
    {T : ∀ k, IncrementTreeWithEdges (φ k)} {e : C(I, ℝ)}
    (he : Tendsto (fun k => (T k).scaledContour) atTop (𝓝 e))
    {r : ℕ → ℕ} (hr : ∀ k, r k ≤ 2 * φ k) {s : I}
    (hdiv : Tendsto (fun k => (r k : ℝ) / (2 * φ k : ℕ)) atTop (𝓝 (s : ℝ))) :
    Tendsto (fun k => (√(2 * φ k))⁻¹ *
      (((T k).1.contourHeights 0).getD (r k) 0 : ℝ)) atTop (𝓝 (e s)) := by
  have hgrid : Tendsto (fun k => gridPoint (2 * φ k) (r k) (hr k)) atTop (𝓝 s) :=
    tendsto_gridPoint_of_div hdiv
  have h := tendsto_eval_of_tendsto he hgrid
  refine h.congr' (Eventually.of_forall fun k => ?_)
  exact IncrementTreeWithEdges.scaledContour_apply_of_eq (T k) (hr k) (mul_gridPoint _ _ _)

/-! ### First and last positions in finite trees -/

private lemma tendsto_two_mul_atTop {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    Tendsto (fun k => 2 * φ k) atTop atTop := by
  rw [tendsto_atTop] at hφ ⊢
  intro N
  filter_upwards [hφ N] with k hk
  omega

private lemma exists_isFirstPosition_of_step_le_one {L : ℕ → ℤ} {N : ℕ}
    (hstep : ∀ i < N, |L (i + 1) - L i| ≤ 1)
    {y : ℤ} (h0 : y < L 0) (hex : ∃ p, p ≤ N ∧ L p ≤ y) :
    ∃ s ≤ N, IsFirstPosition L y s := by
  classical
  let s := Nat.find hex
  have hs_spec : s ≤ N ∧ L s ≤ y := Nat.find_spec hex
  have hs_min : ∀ p < s, ¬ (p ≤ N ∧ L p ≤ y) := fun p hp => Nat.find_min hex hp
  have hs_pos : 0 < s := by
    by_contra h
    have hs0 : s = 0 := Nat.eq_zero_of_not_pos h
    rw [hs0] at hs_spec
    omega
  let p := s - 1
  have hp_lt : p < s := by omega
  have hp_N : p < N := by omega
  have hpL : y < L p := by
    have hnot := hs_min p hp_lt
    have hpN : p ≤ N := by omega
    have : ¬ L p ≤ y := fun h => hnot ⟨hpN, h⟩
    omega
  have hstep_p := hstep p hp_N
  have hLs_ge : y ≤ L s := by
    have h1 : y + 1 ≤ L p := by omega
    have h2 : L p - L (p + 1) ≤ 1 := by
      have := (abs_le.mp hstep_p).1
      linarith
    have hps : p + 1 = s := by omega
    rw [hps] at h2
    linarith
  have hLs_eq : L s = y := le_antisymm hs_spec.2 hLs_ge
  refine ⟨s, hs_spec.1, hLs_eq, fun q hq => ?_⟩
  have hnot := hs_min q hq
  have hqN : q ≤ N := by omega
  have : ¬ L q ≤ y := fun h => hnot ⟨hqN, h⟩
  omega

private lemma exists_isLastPosition_of_step_le_one {L : ℕ → ℤ} {N : ℕ}
    (hstep : ∀ i < N, |L (i + 1) - L i| ≤ 1)
    {y : ℤ} (hN : y < L N) (hex : ∃ p, p ≤ N ∧ L p ≤ y) :
    ∃ s ≤ N, IsLastPosition L N y s := by
  classical
  let S : Finset ℕ := (Finset.range (N + 1)).filter (fun p => L p ≤ y)
  have hSne : S.Nonempty := by
    obtain ⟨p, hpN, hpy⟩ := hex
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hpN), hpy⟩⟩
  let s := S.max' hSne
  have hs_mem : s ∈ S := S.max'_mem hSne
  have hs_le : s ≤ N := by
    have h := (Finset.mem_filter.mp hs_mem).1
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp h)
  have hLs : L s ≤ y := (Finset.mem_filter.mp hs_mem).2
  have hs_max : ∀ p, p ∈ S → p ≤ s := fun p hp => S.le_max' p hp
  have hlt : s < N := by
    by_contra h
    have hsN : s = N := le_antisymm hs_le (not_lt.mp h)
    rw [hsN] at hLs
    omega
  have hnext : y < L (s + 1) := by
    by_contra hle
    push Not at hle
    have hmem : s + 1 ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (by omega)), hle⟩
    have := hs_max (s + 1) hmem
    omega
  have hstep_s := hstep s hlt
  have hLs_ge : y ≤ L s := by
    have h1 : y + 1 ≤ L (s + 1) := by omega
    have h2 : L (s + 1) - L s ≤ 1 := (abs_le.mp hstep_s).2
    linarith
  have hLs_eq : L s = y := le_antisymm hLs hLs_ge
  refine ⟨s, hs_le, ?_⟩
  exact ⟨hs_le, hLs_eq, fun q hsq hqN => by
    by_contra hle
    push Not at hle
    have hmem : q ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hqN), hle⟩
    have := hs_max q hmem
    omega⟩

private lemma tendsto_firstPosition_le {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {T : ∀ k, IncrementTreeWithEdges (φ k)} {z : C(I, ℝ)}
    (hz : Tendsto (fun k => (T k).scaledLabels) atTop (𝓝 z))
    (hz0 : z 0 = 0)
    {y : ℕ → ℤ} {y₀ : ℝ} {s : ℕ → ℕ}
    (hy : Tendsto (fun k => (y k : ℝ) * distanceScale (φ k)) atTop (𝓝 y₀))
    (hy_pos : 0 < y₀) (hmin : ∃ p : I, z p < -y₀)
    (hycont : ContinuousAt (fun r => firstTimeLe z r) y₀)
    (hsN : ∀ᶠ k in atTop, s k ≤ 2 * φ k)
    (hfirst : ∀ᶠ k in atTop,
      IsFirstPosition (fun p => ((T k).1.contourLabels 0).getD p 0) (-y k) (s k)) :
    Tendsto (fun k => (s k : ℝ) / (2 * φ k : ℕ)) atTop
      (𝓝 (firstTimeLe z y₀ : ℝ)) := by
  classical
  have hφ2 : Tendsto (fun k => 2 * φ k) atTop atTop := tendsto_two_mul_atTop hφ
  have hσ_zero : Tendsto (fun k => distanceScale (φ k)) atTop (𝓝 0) :=
    tendsto_distanceScale_zero.comp hφ
  have hpos_ev : ∀ᶠ k in atTop, 0 < φ k := hφ.eventually (eventually_gt_atTop 0)
  have hσ_pos : ∀ᶠ k in atTop, 0 < distanceScale (φ k) :=
    hpos_ev.mono fun k hk =>
      (haveI : NeZero (φ k) := ⟨Nat.pos_iff_ne_zero.mp hk⟩; distanceScale_pos (φ k))
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε2 : 0 < ε / 2 := by positivity
  obtain ⟨pmin, hpmin⟩ := hmin
  obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp hycont (ε / 2) hε2
  have hgap : 0 < -y₀ - z pmin := by linarith
  set h : ℝ := min (min (y₀ / 2) (δ / 2)) ((-y₀ - z pmin) / 2)
  have hhpos : 0 < h := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hh_y : h ≤ y₀ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hh_δ : h ≤ δ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hh_gap : h ≤ (-y₀ - z pmin) / 2 := min_le_right _ _
  have hy_lo_pos : 0 < y₀ - h := by linarith
  have hy_hi_pos : 0 < y₀ + h := by linarith
  have hmin_lo : ∃ p : I, z p ≤ -(y₀ - h) := ⟨pmin, by linarith⟩
  have hmin_hi : ∃ p : I, z p ≤ -(y₀ + h) := ⟨pmin, by linarith⟩
  let qlo := firstTimeLe z (y₀ - h)
  let qhi := firstTimeLe z (y₀ + h)
  let S0 := firstTimeLe z y₀
  have hqlo_lab : z qlo = -(y₀ - h) := firstTimeLe_label hy_lo_pos hz0 hmin_lo
  have hqhi_lab : z qhi = -(y₀ + h) := firstTimeLe_label hy_hi_pos hz0 hmin_hi
  have hqlo_first : IsFirstTime z qlo :=
    (isFirstTime_firstTimeLe hy_lo_pos hz0 hmin_lo).1
  have hqlo_close : |(qlo : ℝ) - (S0 : ℝ)| < ε / 2 := by
    have hd : dist (y₀ - h) y₀ < δ := by
      rw [Real.dist_eq]
      have : |y₀ - h - y₀| = h := by
        rw [show y₀ - h - y₀ = -h by ring, abs_neg, abs_of_pos hhpos]
      rw [this]
      linarith
    have := hδ (x := y₀ - h) hd
    rwa [Subtype.dist_eq, Real.dist_eq] at this
  have hqhi_close : |(qhi : ℝ) - (S0 : ℝ)| < ε / 2 := by
    have hd : dist (y₀ + h) y₀ < δ := by
      rw [Real.dist_eq]
      have : |y₀ + h - y₀| = h := by
        rw [show y₀ + h - y₀ = h by ring, abs_of_pos hhpos]
      rw [this]
      linarith
    have := hδ (x := y₀ + h) hd
    rwa [Subtype.dist_eq, Real.dist_eq] at this
  let n : ℕ → ℕ := fun k => 2 * φ k
  let Flo : ℕ → ℕ := fun k => gridFloor (n k) qlo
  let Fhi : ℕ → ℕ := fun k => gridFloor (n k) qhi
  have hFlo_div : Tendsto (fun k => (Flo k : ℝ) / (n k : ℝ)) atTop (𝓝 (qlo : ℝ)) :=
    tendsto_gridFloor_div n hφ2 qlo
  have hFhi_div : Tendsto (fun k => (Fhi k : ℝ) / (n k : ℝ)) atTop (𝓝 (qhi : ℝ)) :=
    tendsto_gridFloor_div n hφ2 qhi
  have hFhi_conv : Tendsto (fun k => distanceScale (φ k) *
      (((T k).1.contourLabels 0).getD (Fhi k) 0 : ℝ)) atTop (𝓝 (z qhi)) :=
    tendsto_scaledLabels_of_div hz (fun k => gridFloor_le (n k) qhi) hFhi_div
  have hy_close : ∀ᶠ k in atTop, |(y k : ℝ) * distanceScale (φ k) - y₀| < h / 2 := by
    have hpos2 : 0 < h / 2 := by positivity
    exact (Metric.tendsto_nhds.mp hy) (h / 2) hpos2 |>.mono fun k hk => by
      rw [Real.dist_eq] at hk
      exact hk
  have hz_close : ∀ᶠ k in atTop, dist ((T k).scaledLabels) z < h / 2 := by
    have hpos2 : 0 < h / 2 := by positivity
    exact (Metric.tendsto_nhds.mp hz) (h / 2) hpos2
  have hFlo_close : ∀ᶠ k in atTop, |(Flo k : ℝ) / (n k : ℝ) - (qlo : ℝ)| < ε / 4 := by
    have hpos4 : 0 < ε / 4 := by positivity
    exact (Metric.tendsto_nhds.mp hFlo_div) (ε / 4) hpos4 |>.mono fun k hk => by
      rw [Real.dist_eq] at hk
      exact hk
  have hFhi_lt : ∀ᶠ k in atTop,
      distanceScale (φ k) * (((T k).1.contourLabels 0).getD (Fhi k) 0 : ℝ) < -y₀ - 3 * h / 4 := by
    have hqhi_eq : z qhi = -y₀ - h := by linarith [hqhi_lab]
    have hlt : z qhi < -y₀ - 3 * h / 4 := by
      rw [hqhi_eq]
      have h3 : 3 * h / 4 = h - h / 4 := by ring
      have hquarter : 0 < h / 4 := by positivity
      linarith
    exact hFhi_conv.eventually (Iio_mem_nhds hlt)
  filter_upwards [hpos_ev, hσ_pos, hy_close, hz_close, hFlo_close, hFhi_lt, hsN, hfirst]
    with k hφk hσk hyk hzk hFlok hFhik hskN hfirstk
  have hn_pos : (0 : ℝ) < (n k : ℝ) := by
    have : 0 < n k := by dsimp [n]; omega
    exact_mod_cast this
  have hlower : (S0 : ℝ) - ε < (s k : ℝ) / (n k : ℝ) := by
    have hs_ge : Flo k ≤ s k := by
      by_contra hlt
      have hlt' : Flo k > s k := lt_of_not_ge hlt
      have hs_le_n : s k ≤ n k := hskN
      have hp_lt : s k < Flo k := hlt'
      have hp_le_n : s k ≤ n k := hs_le_n
      have hgrid_lt : gridPoint (n k) (s k) hp_le_n < qlo := by
        apply lt_of_le_of_ne
        · show ((s k : ℝ) / (n k : ℝ)) ≤ (qlo : ℝ)
          have hfloor_le : (Flo k : ℝ) ≤ (n k : ℝ) * (qlo : ℝ) :=
            Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (qlo : I).property.1)
          have hsk_real : (s k : ℝ) < (Flo k : ℝ) := by exact_mod_cast hp_lt
          rw [div_le_iff₀ hn_pos]
          linarith
        · intro heq
          have hiff : ((s k : ℝ) / (n k : ℝ)) = (qlo : ℝ) := by
            rw [← heq]; rfl
          have hflo_le : (Flo k : ℝ) ≤ (n k : ℝ) * ((s k : ℝ) / (n k : ℝ)) := by
            have h1 : (Flo k : ℝ) ≤ (n k : ℝ) * (qlo : ℝ) :=
              Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (qlo : I).property.1)
            rw [← hiff] at h1
            exact h1
          have : (Flo k : ℝ) ≤ (s k : ℝ) := by
            have : (n k : ℝ) * ((s k : ℝ) / (n k : ℝ)) = (s k : ℝ) := by field_simp [hn_pos.ne']
            linarith
          have : Flo k ≤ s k := by exact_mod_cast this
          omega
      have hz_gt : -y₀ + h < z (gridPoint (n k) (s k) hp_le_n) := by
        have := hqlo_first (gridPoint (n k) (s k) hp_le_n) hgrid_lt
        rw [hqlo_lab] at this
        linarith
      have hscaled_gt : -y₀ + h / 2 <
          distanceScale (φ k) * (((T k).1.contourLabels 0).getD (s k) 0 : ℝ) := by
        have hd : |distanceScale (φ k) * (((T k).1.contourLabels 0).getD (s k) 0 : ℝ) -
            z (gridPoint (n k) (s k) hp_le_n)| < h / 2 := by
          have hdist : dist ((T k).scaledLabels (gridPoint (n k) (s k) hp_le_n))
              (z (gridPoint (n k) (s k) hp_le_n)) < h / 2 :=
            lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist (f := (T k).scaledLabels)
              (g := z) (x := gridPoint (n k) (s k) hp_le_n)) hzk
          have hsc := scaledLabels_apply_grid (T k) hp_le_n
          rw [hsc] at hdist
          simpa [Real.dist_eq] using hdist
        have := (abs_lt.mp hd).1
        linarith
      have hy_gt : (y k : ℝ) * distanceScale (φ k) > y₀ - h / 2 := by
        have := (abs_lt.mp hyk).1
        linarith
      have hneg_lt : -(y k : ℝ) * distanceScale (φ k) < -y₀ + h / 2 := by linarith
      have hσgt : distanceScale (φ k) * (-(y k : ℝ)) <
          distanceScale (φ k) * (((T k).1.contourLabels 0).getD (s k) 0 : ℝ) := by
        have h1 : -(y k : ℝ) * distanceScale (φ k) = distanceScale (φ k) * (-(y k : ℝ)) := by ring
        rw [← h1]
        linarith
      have hL_gt : ((T k).1.contourLabels 0).getD (s k) 0 > -y k := by
        have h1 : (-(y k : ℝ)) <
            (((T k).1.contourLabels 0).getD (s k) 0 : ℝ) :=
          lt_of_mul_lt_mul_left (by simpa [mul_comm] using hσgt) (le_of_lt hσk)
        exact_mod_cast h1
      have hLsk : ((T k).1.contourLabels 0).getD (s k) 0 = -y k := hfirstk.1
      omega
    have hflo_ge : (S0 : ℝ) - ε < (Flo k : ℝ) / (n k : ℝ) := by
      have := (abs_lt.mp hFlok).1
      have := (abs_lt.mp hqlo_close).1
      linarith
    have hdiv_le : (Flo k : ℝ) / (n k : ℝ) ≤ (s k : ℝ) / (n k : ℝ) := by
      apply div_le_div_of_nonneg_right _ hn_pos.le
      exact_mod_cast hs_ge
    linarith
  have hupper : (s k : ℝ) / (n k : ℝ) < (S0 : ℝ) + ε := by
    have hs_le : s k ≤ Fhi k := by
      by_contra hgt
      have hgt' : Fhi k < s k := lt_of_not_ge hgt
      have hL_hi : distanceScale (φ k) * (((T k).1.contourLabels 0).getD (Fhi k) 0 : ℝ) <
          -y₀ - 3 * h / 4 := hFhik
      have hy_hi : (y k : ℝ) * distanceScale (φ k) < y₀ + h / 2 := by
        have := (abs_lt.mp hyk).2
        linarith
      have hneg_hi : -(y k : ℝ) * distanceScale (φ k) > -y₀ - h / 2 := by linarith
      have hlt_scaled : distanceScale (φ k) * (((T k).1.contourLabels 0).getD (Fhi k) 0 : ℝ) <
          distanceScale (φ k) * (-(y k : ℝ)) := by
        have h1 : -(y k : ℝ) * distanceScale (φ k) = distanceScale (φ k) * (-(y k : ℝ)) := by ring
        rw [← h1]
        linarith
      have hL_lt : ((T k).1.contourLabels 0).getD (Fhi k) 0 < -y k := by
        have h1 : (((T k).1.contourLabels 0).getD (Fhi k) 0 : ℝ) < (-(y k : ℝ)) :=
          lt_of_mul_lt_mul_left (by simpa [mul_comm] using hlt_scaled) (le_of_lt hσk)
        exact_mod_cast h1
      have hfirst_gt : -y k < ((T k).1.contourLabels 0).getD (Fhi k) 0 :=
        hfirstk.2 (Fhi k) hgt'
      omega
    have hFhi_le_qhi : (Fhi k : ℝ) / (n k : ℝ) ≤ (qhi : ℝ) := by
      have hfloor_le : (Fhi k : ℝ) ≤ (n k : ℝ) * (qhi : ℝ) :=
        Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (qhi : I).property.1)
      rw [div_le_iff₀ hn_pos]
      simpa [mul_comm] using hfloor_le
    have hqhi_lt : (qhi : ℝ) < (S0 : ℝ) + ε / 2 := by
      have := (abs_lt.mp hqhi_close).2
      linarith
    have hdiv_le : (s k : ℝ) / (n k : ℝ) ≤ (Fhi k : ℝ) / (n k : ℝ) := by
      apply div_le_div_of_nonneg_right _ hn_pos.le
      exact_mod_cast hs_le
    linarith
  rw [Real.dist_eq]
  rw [abs_lt]
  constructor <;> linarith

private lemma tendsto_lastPosition_le {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {T : ∀ k, IncrementTreeWithEdges (φ k)} {z : C(I, ℝ)}
    (hz : Tendsto (fun k => (T k).scaledLabels) atTop (𝓝 z))
    (hz1 : z 1 = 0)
    {y : ℕ → ℤ} {y₀ : ℝ} {s : ℕ → ℕ}
    (hy : Tendsto (fun k => (y k : ℝ) * distanceScale (φ k)) atTop (𝓝 y₀))
    (hy_pos : 0 < y₀) (hmin : ∃ p : I, z p < -y₀)
    (hycont : ContinuousAt (fun r => lastTimeLe z r) y₀)
    (hsN : ∀ᶠ k in atTop, s k ≤ 2 * φ k)
    (hlast : ∀ᶠ k in atTop,
      IsLastPosition (fun p => ((T k).1.contourLabels 0).getD p 0) (2 * φ k) (-y k) (s k)) :
    Tendsto (fun k => (s k : ℝ) / (2 * φ k : ℕ)) atTop
      (𝓝 (lastTimeLe z y₀ : ℝ)) := by
  classical
  have hφ2 : Tendsto (fun k => 2 * φ k) atTop atTop := tendsto_two_mul_atTop hφ
  have hpos_ev : ∀ᶠ k in atTop, 0 < φ k := hφ.eventually (eventually_gt_atTop 0)
  have hσ_pos : ∀ᶠ k in atTop, 0 < distanceScale (φ k) :=
    hpos_ev.mono fun k hk =>
      (haveI : NeZero (φ k) := ⟨Nat.pos_iff_ne_zero.mp hk⟩; distanceScale_pos (φ k))
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε2 : 0 < ε / 2 := by positivity
  obtain ⟨pmin, hpmin⟩ := hmin
  obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp hycont (ε / 2) hε2
  have hgap : 0 < -y₀ - z pmin := by linarith
  set h : ℝ := min (min (y₀ / 2) (δ / 2)) ((-y₀ - z pmin) / 2)
  have hhpos : 0 < h := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hh_y : h ≤ y₀ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hh_δ : h ≤ δ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hh_gap : h ≤ (-y₀ - z pmin) / 2 := min_le_right _ _
  have hy_lo_pos : 0 < y₀ - h := by linarith
  have hy_hi_pos : 0 < y₀ + h := by linarith
  have hmin_lo : ∃ p : I, z p ≤ -(y₀ - h) := ⟨pmin, by linarith⟩
  have hmin_hi : ∃ p : I, z p ≤ -(y₀ + h) := ⟨pmin, by linarith⟩
  let qlo := lastTimeLe z (y₀ - h)
  let qhi := lastTimeLe z (y₀ + h)
  let S0 := lastTimeLe z y₀
  have hqlo_lab : z qlo = -(y₀ - h) := lastTimeLe_label hy_lo_pos hz1 hmin_lo
  have hqhi_lab : z qhi = -(y₀ + h) := lastTimeLe_label hy_hi_pos hz1 hmin_hi
  have hqlo_last : IsLastTime z qlo :=
    (isLastTime_lastTimeLe hy_lo_pos hz1 hmin_lo).1
  have hqlo_close : |(qlo : ℝ) - (S0 : ℝ)| < ε / 2 := by
    have hd : dist (y₀ - h) y₀ < δ := by
      rw [Real.dist_eq]
      have : |y₀ - h - y₀| = h := by
        rw [show y₀ - h - y₀ = -h by ring, abs_neg, abs_of_pos hhpos]
      rw [this]
      linarith
    have := hδ (x := y₀ - h) hd
    rwa [Subtype.dist_eq, Real.dist_eq] at this
  have hqhi_close : |(qhi : ℝ) - (S0 : ℝ)| < ε / 2 := by
    have hd : dist (y₀ + h) y₀ < δ := by
      rw [Real.dist_eq]
      have : |y₀ + h - y₀| = h := by
        rw [show y₀ + h - y₀ = h by ring, abs_of_pos hhpos]
      rw [this]
      linarith
    have := hδ (x := y₀ + h) hd
    rwa [Subtype.dist_eq, Real.dist_eq] at this
  let n : ℕ → ℕ := fun k => 2 * φ k
  let Flo : ℕ → ℕ := fun k => gridFloor (n k) qlo
  let Fhi : ℕ → ℕ := fun k => gridFloor (n k) qhi
  have hFlo_div : Tendsto (fun k => (Flo k : ℝ) / (n k : ℝ)) atTop (𝓝 (qlo : ℝ)) :=
    tendsto_gridFloor_div n hφ2 qlo
  have hFhi_div : Tendsto (fun k => (Fhi k : ℝ) / (n k : ℝ)) atTop (𝓝 (qhi : ℝ)) :=
    tendsto_gridFloor_div n hφ2 qhi
  have hFhi_conv : Tendsto (fun k => distanceScale (φ k) *
      (((T k).1.contourLabels 0).getD (Fhi k) 0 : ℝ)) atTop (𝓝 (z qhi)) :=
    tendsto_scaledLabels_of_div hz (fun k => gridFloor_le (n k) qhi) hFhi_div
  have hy_close : ∀ᶠ k in atTop, |(y k : ℝ) * distanceScale (φ k) - y₀| < h / 2 := by
    have hpos2 : 0 < h / 2 := by positivity
    exact Metric.tendsto_nhds.mp hy (h / 2) hpos2 |>.mono fun k hk => by
      rwa [Real.dist_eq] at hk
  have hz_close : ∀ᶠ k in atTop, dist ((T k).scaledLabels) z < h / 2 := by
    have hpos2 : 0 < h / 2 := by positivity
    exact Metric.tendsto_nhds.mp hz (h / 2) hpos2
  have hFlo_close : ∀ᶠ k in atTop, |(Flo k : ℝ) / (n k : ℝ) - (qlo : ℝ)| < ε / 4 := by
    have hpos4 : 0 < ε / 4 := by positivity
    exact Metric.tendsto_nhds.mp hFlo_div (ε / 4) hpos4 |>.mono fun k hk => by
      rwa [Real.dist_eq] at hk
  have hInv : ∀ᶠ k in atTop, (1 : ℝ) / (n k : ℝ) < ε / 4 := by
    have hpos4 : 0 < ε / 4 := by positivity
    have hN : Tendsto (fun k => (n k : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hφ2
    have hinv : Tendsto (fun k => ((n k : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hN
    exact hinv.eventually (Iio_mem_nhds hpos4) |>.mono fun k hk => by
      simpa [one_div] using hk
  have hFhi_lt : ∀ᶠ k in atTop,
      distanceScale (φ k) * (((T k).1.contourLabels 0).getD (Fhi k) 0 : ℝ) < -y₀ - 3 * h / 4 := by
    have hqhi_eq : z qhi = -y₀ - h := by linarith [hqhi_lab]
    have hlt : z qhi < -y₀ - 3 * h / 4 := by
      rw [hqhi_eq]
      have h3 : 3 * h / 4 = h - h / 4 := by ring
      have hquarter : 0 < h / 4 := by positivity
      linarith
    exact hFhi_conv.eventually (Iio_mem_nhds hlt)
  filter_upwards [hpos_ev, hσ_pos, hy_close, hz_close, hFlo_close, hFhi_lt, hInv, hsN, hlast]
    with k hφk hσk hyk hzk hFlok hFhik hInvk hskN hlastk
  have hn_pos : (0 : ℝ) < (n k : ℝ) := by
    have : 0 < n k := by dsimp [n]; omega
    exact_mod_cast this
  have hlower : (S0 : ℝ) - ε < (s k : ℝ) / (n k : ℝ) := by
    have hs_ge : Fhi k ≤ s k := by
      by_contra hlt
      have hlt' : s k < Fhi k := lt_of_not_ge hlt
      have hFhi_le_n : Fhi k ≤ n k := gridFloor_le (n k) qhi
      have hy_hi : (y k : ℝ) * distanceScale (φ k) < y₀ + h / 2 := by
        have := (abs_lt.mp hyk).2
        linarith
      have hneg_hi : -(y k : ℝ) * distanceScale (φ k) > -y₀ - h / 2 := by linarith
      have hlt_scaled : distanceScale (φ k) * (((T k).1.contourLabels 0).getD (Fhi k) 0 : ℝ) <
          distanceScale (φ k) * (-(y k : ℝ)) := by
        have h1 : -(y k : ℝ) * distanceScale (φ k) = distanceScale (φ k) * (-(y k : ℝ)) := by ring
        rw [← h1]
        linarith
      have hL_lt : ((T k).1.contourLabels 0).getD (Fhi k) 0 < -y k := by
        have h1 : (((T k).1.contourLabels 0).getD (Fhi k) 0 : ℝ) < (-(y k : ℝ)) :=
          lt_of_mul_lt_mul_left (by simpa [mul_comm] using hlt_scaled) (le_of_lt hσk)
        exact_mod_cast h1
      have hlast_lt : -y k < ((T k).1.contourLabels 0).getD (Fhi k) 0 :=
        hlastk.2.2 (Fhi k) hlt' hFhi_le_n
      omega
    have hqhi_gt : (S0 : ℝ) - ε / 2 < (qhi : ℝ) := by
      have := (abs_lt.mp hqhi_close).1
      linarith
    have hFhi_gt : (qhi : ℝ) - ε / 4 < (Fhi k : ℝ) / (n k : ℝ) := by
      have hdiff : (n k : ℝ) * (qhi : ℝ) - (Fhi k : ℝ) ≤ 1 := by
        have h1 : (n k : ℝ) * (qhi : ℝ) < (Fhi k : ℝ) + 1 := by
          dsimp [Fhi, gridFloor]
          exact Nat.lt_floor_add_one _
        linarith
      have hdiv : ((n k : ℝ) * (qhi : ℝ) - (Fhi k : ℝ)) / (n k : ℝ) ≤ 1 / (n k : ℝ) :=
        div_le_div_of_nonneg_right hdiff hn_pos.le
      have heq : (Fhi k : ℝ) / (n k : ℝ) =
          (qhi : ℝ) - ((n k : ℝ) * (qhi : ℝ) - (Fhi k : ℝ)) / (n k : ℝ) := by
        field_simp [hn_pos.ne']
        ring
      rw [heq]
      linarith
    have hdiv_le : (Fhi k : ℝ) / (n k : ℝ) ≤ (s k : ℝ) / (n k : ℝ) := by
      apply div_le_div_of_nonneg_right _ hn_pos.le
      exact_mod_cast hs_ge
    linarith
  have hupper : (s k : ℝ) / (n k : ℝ) < (S0 : ℝ) + ε := by
    have hs_le : s k ≤ Flo k := by
      by_contra hgt
      have hgt' : Flo k < s k := lt_of_not_ge hgt
      have hFlo_le_n : Flo k ≤ n k := gridFloor_le (n k) qlo
      -- s k > Flo k and s k ≤ n k, so s k is in (Flo k, n k]
      have hsk_le_n : s k ≤ n k := hskN
      have hgrid_gt : qlo < gridPoint (n k) (s k) hsk_le_n := by
        show (qlo : ℝ) < (s k : ℝ) / (n k : ℝ)
        have hfloor_lt : (n k : ℝ) * (qlo : ℝ) < (Flo k : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        have hsk_ge : (Flo k : ℝ) + 1 ≤ (s k : ℝ) := by
          exact_mod_cast (Nat.succ_le_of_lt hgt')
        rw [lt_div_iff₀ hn_pos]
        linarith
      have hz_gt : -y₀ + h < z (gridPoint (n k) (s k) hsk_le_n) := by
        have := hqlo_last (gridPoint (n k) (s k) hsk_le_n) hgrid_gt
        rw [hqlo_lab] at this
        linarith
      have hscaled_gt : -y₀ + h / 2 <
          distanceScale (φ k) * (((T k).1.contourLabels 0).getD (s k) 0 : ℝ) := by
        have hdist : dist ((T k).scaledLabels (gridPoint (n k) (s k) hsk_le_n))
            (z (gridPoint (n k) (s k) hsk_le_n)) < h / 2 :=
          lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist (f := (T k).scaledLabels)
            (g := z) (x := gridPoint (n k) (s k) hsk_le_n)) hzk
        have hsc := scaledLabels_apply_grid (T k) hsk_le_n
        rw [hsc] at hdist
        have hdist' : |distanceScale (φ k) *
            (((T k).1.contourLabels 0).getD (s k) 0 : ℝ) -
            z (gridPoint (n k) (s k) hsk_le_n)| < h / 2 := by
          simpa [Real.dist_eq] using hdist
        have := (abs_lt.mp hdist').1
        linarith
      have hy_gt : (y k : ℝ) * distanceScale (φ k) > y₀ - h / 2 := by
        have := (abs_lt.mp hyk).1
        linarith
      have hneg_lt : -(y k : ℝ) * distanceScale (φ k) < -y₀ + h / 2 := by linarith
      have hσgt : distanceScale (φ k) * (-(y k : ℝ)) <
          distanceScale (φ k) * (((T k).1.contourLabels 0).getD (s k) 0 : ℝ) := by
        have h1 : -(y k : ℝ) * distanceScale (φ k) = distanceScale (φ k) * (-(y k : ℝ)) := by ring
        rw [← h1]
        linarith
      have hL_gt : ((T k).1.contourLabels 0).getD (s k) 0 > -y k := by
        have h1 : (-(y k : ℝ)) <
            (((T k).1.contourLabels 0).getD (s k) 0 : ℝ) :=
          lt_of_mul_lt_mul_left (by simpa [mul_comm] using hσgt) (le_of_lt hσk)
        exact_mod_cast h1
      have hLsk : ((T k).1.contourLabels 0).getD (s k) 0 = -y k := hlastk.2.1
      omega
    have hFlo_lt : (Flo k : ℝ) / (n k : ℝ) < (S0 : ℝ) + ε := by
      have h1 := (abs_lt.mp hFlok).2
      have h2 := (abs_lt.mp hqlo_close).2
      linarith
    have hdiv_le : (s k : ℝ) / (n k : ℝ) ≤ (Flo k : ℝ) / (n k : ℝ) := by
      apply div_le_div_of_nonneg_right _ hn_pos.le
      exact_mod_cast hs_le
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-! ### Subsequences and clamping -/

private lemma tendsto_comp_of_subseq {X : ℕ → I} {a : I} {f : I → ℝ}
    (hf : Continuous f)
    (h : ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ q' : I,
      Tendsto (fun k => X (ψ k)) atTop (𝓝 q') → f q' = f a) :
    Tendsto (fun k => f (X k)) atTop (𝓝 (f a)) := by
  by_contra hnot
  rw [Metric.tendsto_nhds] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hfreq' : ∃ᶠ k in atTop, ε ≤ |f (X k) - f a| := by
    exact hfreq.mono fun k hk => by rwa [Real.dist_eq] at hk
  obtain ⟨ψ, hψ, hψprop⟩ := extraction_of_frequently_atTop hfreq'
  obtain ⟨q', χ, hχ, hXlim⟩ := CompactSpace.tendsto_subseq (fun k => X (ψ k))
  have hψχ : StrictMono (ψ ∘ χ) := hψ.comp hχ
  have hlimit : Tendsto (fun k => X (ψ (χ k))) atTop (𝓝 q') := by
    simpa [Function.comp_def] using hXlim
  have hfq := h (ψ ∘ χ) hψχ q' hlimit
  have hlim : Tendsto (fun k => f (X (ψ (χ k)))) atTop (𝓝 (f q')) :=
    (hf.tendsto q').comp hlimit
  have habslim : Tendsto (fun k => |f (X (ψ (χ k))) - f a|) atTop (𝓝 (|f q' - f a|)) :=
    hlim.sub tendsto_const_nhds |>.abs
  have hle : ∀ᶠ k in atTop, ε ≤ |f (X (ψ (χ k))) - f a| :=
    Eventually.of_forall fun k => hψprop (χ k)
  have hconst : Tendsto (fun _ : ℕ => ε) atTop (𝓝 ε) := tendsto_const_nhds
  have hεle : ε ≤ |f q' - f a| := le_of_tendsto_of_tendsto hconst habslim hle
  rw [hfq, sub_self, abs_zero] at hεle
  linarith

private noncomputable def clampI (a b x : I) : I := max (min a b) (min (max a b) x)

private lemma clampI_mem_uIcc (a b x : I) : clampI a b x ∈ Set.uIcc a b := by
  rcases le_total a b with hab | hba
  · rw [Set.uIcc_of_le hab]
    dsimp [clampI]
    rw [min_eq_left hab, max_eq_right hab]
    exact ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  · rw [Set.uIcc_comm, Set.uIcc_of_le hba]
    dsimp [clampI]
    rw [min_eq_right hba, max_eq_left hba]
    exact ⟨le_max_left _ _, max_le hba (min_le_left _ _)⟩

private lemma clampI_eq_of_mem_uIcc {a b x : I} (hx : x ∈ Set.uIcc a b) :
    clampI a b x = x := by
  rcases le_total a b with hab | hba
  · rw [Set.uIcc_of_le hab] at hx
    dsimp [clampI]
    rw [min_eq_left hab, max_eq_right hab, min_eq_right hx.2, max_eq_right hx.1]
  · rw [Set.uIcc_comm, Set.uIcc_of_le hba] at hx
    dsimp [clampI]
    rw [min_eq_right hba, max_eq_left hba, min_eq_right hx.2, max_eq_right hx.1]

private lemma tendsto_clampI {a b x : ℕ → I} {a₀ b₀ x₀ : I}
    (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀))
    (hx : Tendsto x atTop (𝓝 x₀)) (hx₀ : x₀ ∈ Set.uIcc a₀ b₀) :
    Tendsto (fun k => clampI (a k) (b k) (x k)) atTop (𝓝 x₀) := by
  have hcont : Continuous (fun p : I × I × I => clampI p.1 p.2.1 p.2.2) := by
    have hmin : Continuous (fun p : I × (I × I) => min p.1 p.2.1) :=
      continuous_fst.min (continuous_fst.comp continuous_snd)
    have hmax : Continuous (fun p : I × (I × I) => max p.1 p.2.1) :=
      continuous_fst.max (continuous_fst.comp continuous_snd)
    exact hmin.max (hmax.min (continuous_snd.comp continuous_snd))
  have h := hcont.tendsto (a₀, b₀, x₀)
  have hpair : Tendsto (fun k => (a k, b k, x k)) atTop (𝓝 (a₀, b₀, x₀)) :=
    ha.prodMk_nhds (hb.prodMk_nhds hx)
  have hlim := h.comp hpair
  rw [clampI_eq_of_mem_uIcc hx₀] at hlim
  exact hlim

private noncomputable def clampNat (a b x : ℕ) : ℕ := max (min a b) (min (max a b) x)

private lemma clampNat_le {a b x N : ℕ} (ha : a ≤ N) (_hb : b ≤ N) (hx : x ≤ N) :
    clampNat a b x ≤ N := by
  unfold clampNat
  apply max_le
  · exact (min_le_left _ _).trans ha
  · exact (min_le_right _ _).trans hx

private lemma clampNat_mem_uIcc (a b x : ℕ) : clampNat a b x ∈ Set.uIcc a b := by
  rcases le_total a b with hab | hba
  · rw [Set.uIcc_of_le hab]
    unfold clampNat
    rw [min_eq_left hab, max_eq_right hab]
    exact ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  · rw [Set.uIcc_comm, Set.uIcc_of_le hba]
    unfold clampNat
    rw [min_eq_right hba, max_eq_left hba]
    exact ⟨le_max_left _ _, max_le hba (min_le_left _ _)⟩

private lemma gridPoint_clampNat {N a b x : ℕ} (ha : a ≤ N) (hb : b ≤ N) (hx : x ≤ N) :
    gridPoint N (clampNat a b x) (clampNat_le ha hb hx) =
      clampI (gridPoint N a ha) (gridPoint N b hb) (gridPoint N x hx) := by
  apply Subtype.ext
  dsimp [clampNat, clampI, gridPoint]
  rcases eq_or_ne N 0 with rfl | hN0
  · simp
  · have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    simp only [Nat.cast_max, Nat.cast_min, min_div_div_right hN, max_div_div_right hN]

private lemma gridPoint_mem_uIcc {N a b i : ℕ} (ha : a ≤ N) (hb : b ≤ N) (hi : i ≤ N)
    (hmem : i ∈ Set.uIcc a b) :
    gridPoint N i hi ∈ Set.uIcc (gridPoint N a ha) (gridPoint N b hb) := by
  rcases Set.mem_uIcc.mp hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Set.mem_uIcc.mpr (Or.inl ⟨gridPoint_mono h1 ha hi, gridPoint_mono h2 hi hb⟩)
  · exact Set.mem_uIcc.mpr (Or.inr ⟨gridPoint_mono h1 hb hi, gridPoint_mono h2 hi ha⟩)

private lemma tendsto_gridPoint_clampNat {N a b x : ℕ → ℕ}
    (haN : ∀ k, a k ≤ N k) (hbN : ∀ k, b k ≤ N k) (hxN : ∀ k, x k ≤ N k)
    {a₀ b₀ x₀ : I}
    (ha : Tendsto (fun k => gridPoint (N k) (a k) (haN k)) atTop (𝓝 a₀))
    (hb : Tendsto (fun k => gridPoint (N k) (b k) (hbN k)) atTop (𝓝 b₀))
    (hx : Tendsto (fun k => gridPoint (N k) (x k) (hxN k)) atTop (𝓝 x₀))
    (hx₀ : x₀ ∈ Set.uIcc a₀ b₀) :
    Tendsto (fun k => gridPoint (N k) (clampNat (a k) (b k) (x k))
      (clampNat_le (haN k) (hbN k) (hxN k)))
      atTop (𝓝 x₀) := by
  have heq : (fun k => gridPoint (N k) (clampNat (a k) (b k) (x k))
      (clampNat_le (haN k) (hbN k) (hxN k))) =
      (fun k => clampI (gridPoint (N k) (a k) (haN k)) (gridPoint (N k) (b k) (hbN k))
        (gridPoint (N k) (x k) (hxN k))) := by
    funext k
    exact gridPoint_clampNat (haN k) (hbN k) (hxN k)
  rw [heq]
  exact tendsto_clampI ha hb hx hx₀

private lemma mem_uIcc_of_tendsto_uIcc {P S Q : ℕ → I} {p s q : I}
    (hP : Tendsto P atTop (𝓝 p)) (hS : Tendsto S atTop (𝓝 s))
    (hQ : Tendsto Q atTop (𝓝 q)) (hmem : ∀ k, Q k ∈ Set.uIcc (P k) (S k)) :
    q ∈ Set.uIcc p s := by
  have hmin : Tendsto (fun k => min (P k) (S k)) atTop (𝓝 (min p s)) :=
    (continuous_min.tendsto (p, s)).comp (hP.prodMk_nhds hS)
  have hmax : Tendsto (fun k => max (P k) (S k)) atTop (𝓝 (max p s)) :=
    (continuous_max.tendsto (p, s)).comp (hP.prodMk_nhds hS)
  have hminmem : ∀ k, min (P k) (S k) ≤ Q k := by
    intro k
    rcases Set.mem_uIcc.mp (hmem k) with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact min_le_iff.mpr (Or.inl h1)
    · exact min_le_iff.mpr (Or.inr h1)
  have hmaxmem : ∀ k, Q k ≤ max (P k) (S k) := by
    intro k
    rcases Set.mem_uIcc.mp (hmem k) with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact le_max_iff.mpr (Or.inr h2)
    · exact le_max_iff.mpr (Or.inl h2)
  have hle1 : min p s ≤ q := le_of_tendsto_of_tendsto hmin hQ (Eventually.of_forall hminmem)
  have hle2 : q ≤ max p s := le_of_tendsto_of_tendsto hQ hmax (Eventually.of_forall hmaxmem)
  rcases le_total p s with hps | hsp
  · rw [min_eq_left hps] at hle1
    rw [max_eq_right hps] at hle2
    exact Set.mem_uIcc.mpr (Or.inl ⟨hle1, hle2⟩)
  · rw [min_eq_right hsp] at hle1
    rw [max_eq_left hsp] at hle2
    exact Set.mem_uIcc.mpr (Or.inr ⟨hle1, hle2⟩)

private lemma scaledContour_apply_grid {n : ℕ} (T : IncrementTreeWithEdges n) {i : ℕ}
    (hi : i ≤ 2 * n) :
    T.scaledContour (gridPoint (2 * n) i hi) =
      (√(2 * n))⁻¹ * ((T.1.contourHeights 0).getD i 0 : ℝ) := by
  rw [IncrementTreeWithEdges.scaledContour_apply_of_eq T hi (mul_gridPoint _ _ _)]

private lemma subseq_limit_z_eq_of_finite_minimizer
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {T : ∀ k, IncrementTreeWithEdges (φ k)} {e z : C(I, ℝ)} {D : C(I × I, ℝ)}
    (hT : Tendsto (fun k => (T k).scaledTriple) atTop (𝓝 (e, z, D)))
    (hcode : IsLimitCode e z D)
    {t s q0 : I} (_hq0 : q0 ∈ Set.uIcc t s)
    (hmin : ∀ p ∈ Set.uIcc q0 s, e q0 ≤ e p)
    {pk sk qk : ℕ → ℕ}
    (hpk : ∀ k, pk k ≤ 2 * φ k) (hsk : ∀ k, sk k ≤ 2 * φ k)
    (hqk : ∀ k, qk k ≤ 2 * φ k)
    (hp_lim : Tendsto (fun k => gridPoint (2 * φ k) (pk k) (hpk k)) atTop (𝓝 q0))
    (hs_lim : Tendsto (fun k => gridPoint (2 * φ k) (sk k) (hsk k)) atTop (𝓝 s))
    (hqk_mem : ∀ k, qk k ∈ Set.uIcc (pk k) (sk k))
    (hqk_min : ∀ k, ∀ p ∈ Set.uIcc (pk k) (sk k),
      ((T k).1.contourHeights 0).getD (qk k) 0 ≤ ((T k).1.contourHeights 0).getD p 0)
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) {q' : I}
    (hq'_lim : Tendsto (fun j => gridPoint (2 * φ (ψ j)) (qk (ψ j)) (hqk (ψ j))) atTop (𝓝 q')) :
    z q' = z q0 := by
  rw [Prod.tendsto_iff] at hT
  obtain ⟨he, hT2⟩ := hT
  rw [Prod.tendsto_iff] at hT2
  obtain ⟨hz, _⟩ := hT2
  have hφψ : Tendsto (fun j => φ (ψ j)) atTop atTop := hφ.comp hψ.tendsto_atTop
  let Q : ℕ → I := fun j => gridPoint (2 * φ (ψ j)) (qk (ψ j)) (hqk (ψ j))
  let P : ℕ → I := fun j => gridPoint (2 * φ (ψ j)) (pk (ψ j)) (hpk (ψ j))
  let S : ℕ → I := fun j => gridPoint (2 * φ (ψ j)) (sk (ψ j)) (hsk (ψ j))
  have hP_lim : Tendsto P atTop (𝓝 q0) := hp_lim.comp hψ.tendsto_atTop
  have hS_lim : Tendsto S atTop (𝓝 s) := hs_lim.comp hψ.tendsto_atTop
  have hQ_lim : Tendsto Q atTop (𝓝 q') := by simpa [Q] using hq'_lim
  have hQ_mem : ∀ j, Q j ∈ Set.uIcc (P j) (S j) := by
    intro j
    exact gridPoint_mem_uIcc (hpk (ψ j)) (hsk (ψ j)) (hqk (ψ j)) (hqk_mem (ψ j))
  have hq'_mem : q' ∈ Set.uIcc q0 s := mem_uIcc_of_tendsto_uIcc hP_lim hS_lim hQ_lim hQ_mem
  have hcont_lim : Tendsto (fun j => (T (ψ j)).scaledContour (Q j)) atTop (𝓝 (e q')) :=
    tendsto_eval_of_tendsto (he.comp hψ.tendsto_atTop) hQ_lim
  have hp_cont_lim : Tendsto (fun j => (T (ψ j)).scaledContour (P j)) atTop (𝓝 (e q0)) :=
    tendsto_eval_of_tendsto (he.comp hψ.tendsto_atTop) hP_lim
  have he_le : e q' ≤ e q0 := by
    refine le_of_tendsto_of_tendsto hcont_lim hp_cont_lim ?_
    have hpos : ∀ᶠ j in atTop, 0 < φ (ψ j) :=
      hφψ.eventually (eventually_gt_atTop 0)
    filter_upwards [hpos] with j hj
    have hminj := hqk_min (ψ j) (pk (ψ j)) (Set.left_mem_uIcc)
    rw [scaledContour_apply_grid (T (ψ j)) (hqk (ψ j)),
      scaledContour_apply_grid (T (ψ j)) (hpk (ψ j))]
    have hcoef : 0 < (√(2 * φ (ψ j)))⁻¹ := by
      have : (0 : ℝ) < (2 * φ (ψ j) : ℕ) := by exact_mod_cast (show 0 < 2 * φ (ψ j) by omega)
      positivity
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hminj) hcoef.le
  have hle_r : ∀ r ∈ Set.uIcc q' s, e q' ≤ e r := by
    intro r hr
    let ri : ℕ → ℕ := fun j => clampNat (qk (ψ j)) (sk (ψ j))
      (gridFloor (2 * φ (ψ j)) r)
    have hriN : ∀ j, ri j ≤ 2 * φ (ψ j) := fun j =>
      clampNat_le (hqk (ψ j)) (hsk (ψ j)) (gridFloor_le _ _)
    have hQlim' : Tendsto (fun j => gridPoint (2 * φ (ψ j)) (qk (ψ j)) (hqk (ψ j)))
        atTop (𝓝 q') := by simpa [Q] using hQ_lim
    have hSlim' : Tendsto (fun j => gridPoint (2 * φ (ψ j)) (sk (ψ j)) (hsk (ψ j)))
        atTop (𝓝 s) := by simpa [S] using hS_lim
    have hgridfloor : Tendsto (fun j =>
        gridPoint (2 * φ (ψ j)) (gridFloor (2 * φ (ψ j)) r) (gridFloor_le _ _))
        atTop (𝓝 r) := by
      apply tendsto_gridPoint_of_div
      exact tendsto_gridFloor_div (fun j => 2 * φ (ψ j)) (tendsto_two_mul_atTop hφψ) r
    have hri_lim : Tendsto (fun j => gridPoint (2 * φ (ψ j)) (ri j) (hriN j)) atTop (𝓝 r) :=
      tendsto_gridPoint_clampNat (fun j => hqk (ψ j)) (fun j => hsk (ψ j))
        (fun j => gridFloor_le _ _) hQlim' hSlim' hgridfloor hr
    have hri_mem : ∀ j, ri j ∈ Set.uIcc (pk (ψ j)) (sk (ψ j)) := by
      intro j
      have h1 : ri j ∈ Set.uIcc (qk (ψ j)) (sk (ψ j)) := clampNat_mem_uIcc _ _ _
      exact Set.uIcc_subset_uIcc_right (hqk_mem (ψ j)) h1
    have hcont_ri : Tendsto (fun j => (T (ψ j)).scaledContour
        (gridPoint (2 * φ (ψ j)) (ri j) (hriN j))) atTop (𝓝 (e r)) :=
      tendsto_eval_of_tendsto (he.comp hψ.tendsto_atTop) hri_lim
    refine le_of_tendsto_of_tendsto hcont_lim hcont_ri ?_
    have hpos : ∀ᶠ j in atTop, 0 < φ (ψ j) :=
      hφψ.eventually (eventually_gt_atTop 0)
    filter_upwards [hpos] with j hj
    have hminj := hqk_min (ψ j) (ri j) (hri_mem j)
    rw [scaledContour_apply_grid (T (ψ j)) (hqk (ψ j)),
      scaledContour_apply_grid (T (ψ j)) (hriN j)]
    have hcoef : 0 < (√(2 * φ (ψ j)))⁻¹ := by
      have : (0 : ℝ) < (2 * φ (ψ j) : ℕ) := by exact_mod_cast (show 0 < 2 * φ (ψ j) by omega)
      positivity
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hminj) hcoef.le
  have hq0_le_q' : e q0 ≤ e q' := hmin q' hq'_mem
  have he_eq : e q' = e q0 := le_antisymm he_le hq0_le_q'
  have hcdn : codingDist e q0 q' = 0 := by
    have hmin_eq : intervalMin e q0 q' = e q0 := by
      apply le_antisymm (intervalMin_le_left e q0 q')
      refine le_intervalMin e q0 q' ?_
      intro p hp
      have hp_mem : p ∈ Set.uIcc q0 s :=
        Set.uIcc_subset_uIcc_left hq'_mem hp
      exact hmin p hp_mem
    dsimp [codingDist]
    rw [hmin_eq, he_eq]
    ring
  have hD0 : D (q0, q') = 0 := hcode.eq_zero_of_codingDist q0 q' hcdn
  have habs := hcode.abs_sub_le q0 q'
  rw [hD0] at habs
  have : |z q0 - z q'| ≤ 0 := habs
  have hz_eq : z q0 = z q' := by
    have := abs_nonpos_iff.mp this
    linarith
  exact hz_eq.symm

private lemma tendsto_scaledLabels_of_finite_minimizer
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {T : ∀ k, IncrementTreeWithEdges (φ k)} {e z : C(I, ℝ)} {D : C(I × I, ℝ)}
    (hT : Tendsto (fun k => (T k).scaledTriple) atTop (𝓝 (e, z, D)))
    (hcode : IsLimitCode e z D)
    {t s q0 : I} (hq0 : q0 ∈ Set.uIcc t s)
    (hmin : ∀ p ∈ Set.uIcc q0 s, e q0 ≤ e p)
    {pk sk qk : ℕ → ℕ}
    (hpk : ∀ k, pk k ≤ 2 * φ k) (hsk : ∀ k, sk k ≤ 2 * φ k)
    (hqk : ∀ k, qk k ≤ 2 * φ k)
    (hp_lim : Tendsto (fun k => gridPoint (2 * φ k) (pk k) (hpk k)) atTop (𝓝 q0))
    (hs_lim : Tendsto (fun k => gridPoint (2 * φ k) (sk k) (hsk k)) atTop (𝓝 s))
    (hqk_mem : ∀ k, qk k ∈ Set.uIcc (pk k) (sk k))
    (hqk_min : ∀ k, ∀ p ∈ Set.uIcc (pk k) (sk k),
      ((T k).1.contourHeights 0).getD (qk k) 0 ≤ ((T k).1.contourHeights 0).getD p 0) :
    Tendsto (fun k => (T k).scaledLabels (gridPoint (2 * φ k) (qk k) (hqk k)))
      atTop (𝓝 (z q0)) := by
  have hT' := hT
  rw [Prod.tendsto_iff] at hT'
  obtain ⟨he, hT2⟩ := hT'
  rw [Prod.tendsto_iff] at hT2
  obtain ⟨hz, _⟩ := hT2
  let X : ℕ → I := fun k => gridPoint (2 * φ k) (qk k) (hqk k)
  have hzX : Tendsto (fun k => z (X k)) atTop (𝓝 (z q0)) := by
    refine tendsto_comp_of_subseq z.continuous ?_
    intro ψ hψ q' hq'
    exact subseq_limit_z_eq_of_finite_minimizer hφ hT hcode hq0 hmin hpk hsk hqk
      hp_lim hs_lim hqk_mem hqk_min hψ (by simpa [X] using hq')
  have hdist0 : Tendsto (fun k => dist ((T k).scaledLabels (X k)) (z (X k))) atTop (𝓝 0) := by
    have hd : Tendsto (fun k => dist ((T k).scaledLabels) z) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp hz
    refine squeeze_zero (fun k => dist_nonneg) (fun k => ?_) hd
    exact ContinuousMap.dist_apply_le_dist (x := X k)
  have hdiff : Tendsto (fun k => (T k).scaledLabels (X k) - z (X k)) atTop (𝓝 0) := by
    rw [tendsto_iff_dist_tendsto_zero] at hdist0 ⊢
    simpa [Real.dist_eq, dist_eq_norm, sub_sub_cancel] using hdist0
  have hsum := hdiff.add hzX
  simpa [sub_add_cancel] using hsum

private lemma tendsto_floor_mul {a : ℝ} (ha : 0 ≤ a) {sc : ℕ → ℝ}
    (hscpos : ∀ᶠ k in atTop, 0 < sc k) (hsc0 : Tendsto sc atTop (𝓝 0)) :
    Tendsto (fun k => ((⌊a / sc k⌋₊ : ℕ) : ℝ) * sc k) atTop (𝓝 a) := by
  have hlow : Tendsto (fun k => a - sc k) atTop (𝓝 a) := by
    simpa using (tendsto_const_nhds.sub hsc0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [hscpos] with k hk
    have h1 : a / sc k - 1 < (⌊a / sc k⌋₊ : ℝ) := by
      have := Nat.lt_floor_add_one (a / sc k)
      linarith
    have h2 : (a / sc k - 1) * sc k < (⌊a / sc k⌋₊ : ℝ) * sc k :=
      mul_lt_mul_of_pos_right h1 hk
    have h3 : (a / sc k - 1) * sc k = a - sc k := by
      field_simp [hk.ne']
    linarith
  · filter_upwards [hscpos] with k hk
    have h1 : (⌊a / sc k⌋₊ : ℝ) * sc k ≤ (a / sc k) * sc k :=
      mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg ha hk.le)) hk.le
    have h2 : (a / sc k) * sc k = a := by
      field_simp [hk.ne']
    linarith

private lemma tendsto_ceil_mul {a : ℝ} (ha : 0 ≤ a) {sc : ℕ → ℝ}
    (hscpos : ∀ᶠ k in atTop, 0 < sc k) (hsc0 : Tendsto sc atTop (𝓝 0)) :
    Tendsto (fun k => ((⌈a / sc k⌉₊ : ℕ) : ℝ) * sc k) atTop (𝓝 a) := by
  have hhigh : Tendsto (fun k => a + sc k) atTop (𝓝 a) := by
    simpa using (tendsto_const_nhds.add hsc0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhigh ?_ ?_
  · filter_upwards [hscpos] with k hk
    have hle : a / sc k ≤ (⌈a / sc k⌉₊ : ℝ) := Nat.le_ceil _
    have h2 := mul_le_mul_of_nonneg_right hle hk.le
    have h3 : (a / sc k) * sc k = a := by
      field_simp [hk.ne']
    linarith
  · filter_upwards [hscpos] with k hk
    have hlt : (⌈a / sc k⌉₊ : ℝ) < a / sc k + 1 :=
      Nat.ceil_lt_add_one (div_nonneg ha hk.le)
    have h2 := mul_lt_mul_of_pos_right hlt hk
    have h3 : (a / sc k + 1) * sc k = a + sc k := by
      field_simp [hk.ne']
    linarith

private lemma exists_seq_of_not_nhds {w : TripleSpace} {B : ∀ n, Set (IncrementTreeWithEdges n)}
    (hfail : ¬ ∃ U ∈ 𝓝 w, ∀ᶠ n in atTop, ∀ T : IncrementTreeWithEdges n,
      T.scaledTriple ∈ U → T ∈ B n) :
    ∃ n : ℕ → ℕ, StrictMono n ∧ ∃ T : ∀ k, IncrementTreeWithEdges (n k),
      (∀ k, T k ∉ B (n k)) ∧ Tendsto (fun k => (T k).scaledTriple) atTop (𝓝 w) := by
  classical
  have hfreq : ∀ k : ℕ, ∃ᶠ n in atTop, ∃ T : IncrementTreeWithEdges n,
      T.scaledTriple ∈ Metric.ball w (1 / ((k : ℝ) + 1)) ∧ T ∉ B n := by
    intro k
    have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    have hball : Metric.ball w (1 / ((k : ℝ) + 1)) ∈ 𝓝 w :=
      Metric.ball_mem_nhds w (one_div_pos.mpr hkpos)
    have hnot : ¬ ∀ᶠ n in atTop, ∀ T : IncrementTreeWithEdges n,
        T.scaledTriple ∈ Metric.ball w (1 / ((k : ℝ) + 1)) → T ∈ B n :=
      fun h => hfail ⟨Metric.ball w _, hball, h⟩
    rw [Filter.not_eventually] at hnot
    exact hnot.mono fun n hn => by
      push Not at hn
      obtain ⟨T, hmem, hnotmem⟩ := hn
      exact ⟨T, hmem, hnotmem⟩
  have hnext_exists : ∀ k prev : ℕ, ∃ n > prev, ∃ T : IncrementTreeWithEdges n,
      T.scaledTriple ∈ Metric.ball w (1 / ((k : ℝ) + 1)) ∧ T ∉ B n := by
    intro k prev
    obtain ⟨m, hm, T, hT⟩ := Filter.frequently_atTop.mp (hfreq k) (prev + 1)
    exact ⟨m, Nat.lt_of_succ_le hm, T, hT⟩
  let next : ℕ → ℕ → ℕ := fun k prev => Classical.choose (hnext_exists k prev)
  have hnext_spec : ∀ k prev, prev < next k prev ∧
      ∃ T : IncrementTreeWithEdges (next k prev),
        T.scaledTriple ∈ Metric.ball w (1 / ((k : ℝ) + 1)) ∧ T ∉ B (next k prev) :=
    fun k prev => Classical.choose_spec (hnext_exists k prev)
  let n : ℕ → ℕ := fun k => Nat.rec (next 0 0) (fun k prev => next (k + 1) prev) k
  have hn_strict : StrictMono n := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    have h := (hnext_spec (k + 1) (n k)).1
    simpa [n] using h
  let prev : ℕ → ℕ := fun k => if k = 0 then 0 else n (k - 1)
  have hnk : ∀ k, n k = next k (prev k) := by
    intro k
    cases k with
    | zero => rfl
    | succ k => rfl
  have hT_exists (k : ℕ) : ∃ T : IncrementTreeWithEdges (n k),
      T.scaledTriple ∈ Metric.ball w (1 / ((k : ℝ) + 1)) ∧ T ∉ B (n k) := by
    have h := (hnext_spec k (prev k)).2
    rw [← hnk k] at h
    exact h
  let T : ∀ k, IncrementTreeWithEdges (n k) := fun k => Classical.choose (hT_exists k)
  have hT_mem (k : ℕ) : (T k).scaledTriple ∈ Metric.ball w (1 / ((k : ℝ) + 1)) :=
    (Classical.choose_spec (hT_exists k)).1
  have hT_not (k : ℕ) : T k ∉ B (n k) :=
    (Classical.choose_spec (hT_exists k)).2
  refine ⟨n, hn_strict, T, hT_not, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun k => dist_nonneg) (fun k => ?_)
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact (Metric.mem_ball.mp (hT_mem k)).le

private def slowMargin (κ μ r x η : ℝ) : Set TripleSpace :=
  {w | ∃ s s₀ s₁ s' t : I, IsFirstTime w.2.1 s ∧ w.2.1 s = -r ∧
    IsFirstTime w.2.1 s₀ ∧ w.2.1 s₀ = -r + x ∧ IsFirstTime w.2.1 s₁ ∧ w.2.1 s₁ = -r - x ∧
    IsLastTime w.2.1 s' ∧ w.2.1 s' = -r ∧ (s : ℝ) < 1 - κ ∧ κ < (s' : ℝ) ∧
    (∃ p, w.2.1 p < -r - μ) ∧ IsFarTime w.1 w.2.1 (-r + μ) t s ∧
    IsFarTime w.1 w.2.1 (-r + μ) t s' ∧ w.2.2 (t, s) < w.2.2 (t, s₀) + x ∧
    w.2.2 (t, s) + η < w.2.2 (t, s₁) + x}

private lemma slowMargin_subset_slowTriples (κ μ r x η : ℝ) (hη : 0 < η) :
    slowMargin κ μ r x η ⊆ slowTriples κ μ r x := by
  rintro w ⟨s, s₀, s₁, s', t, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
  refine ⟨s, s₀, s₁, s', t, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, ?_⟩
  linarith

private lemma slowTriples_eq_iUnion_slowMargin (κ μ r x : ℝ) :
    slowTriples κ μ r x = ⋃ j : ℕ, slowMargin κ μ r x (1 / ((j : ℝ) + 1)) := by
  ext w
  constructor
  · rintro ⟨s, s₀, s₁, s', t, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
    have hgap : 0 < w.2.2 (t, s₁) + x - w.2.2 (t, s) := by linarith
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hgap
    refine Set.mem_iUnion.mpr ⟨j, s, s₀, s₁, s', t, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
      h11, h12, h13, h14, ?_⟩
    linarith
  · intro hmem
    rw [Set.mem_iUnion] at hmem
    obtain ⟨j, hj⟩ := hmem
    exact slowMargin_subset_slowTriples κ μ r x _ (by positivity) hj

private lemma finite_far_limit
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {T : ∀ k, IncrementTreeWithEdges (φ k)} {e z : C(I, ℝ)} {D : C(I × I, ℝ)}
    (hT : Tendsto (fun k => (T k).scaledTriple) atTop (𝓝 (e, z, D)))
    (hcode : IsLimitCode e z D)
    {t s q0 : I} (hq0 : q0 ∈ Set.uIcc t s)
    (hmin : ∀ p ∈ Set.uIcc q0 s, e q0 ≤ e p)
    {tN sN rN bN : ℕ → ℕ}
    (htN : ∀ k, tN k ≤ 2 * φ k) (hsN : ∀ k, sN k ≤ 2 * φ k)
    (ht_lim : Tendsto (fun k => gridPoint (2 * φ k) (tN k) (htN k)) atTop (𝓝 t))
    (hs_lim : Tendsto (fun k => gridPoint (2 * φ k) (sN k) (hsN k)) atTop (𝓝 s))
    {r a : ℝ} (hrN : Tendsto (fun k => (rN k : ℝ) * distanceScale (φ k)) atTop (𝓝 r))
    (hbN : Tendsto (fun k => (bN k : ℝ) * distanceScale (φ k)) atTop (𝓝 a))
    (hgap : -r + a < z q0) :
    ∃ pk qk : ℕ → ℕ,
      (∀ k, pk k ≤ 2 * φ k) ∧ (∀ k, qk k ≤ 2 * φ k) ∧
      (∀ k, qk k ∈ Set.uIcc (pk k) (sN k)) ∧
      (∀ k, ∀ p ∈ Set.uIcc (pk k) (sN k),
        ((T k).1.contourHeights 0).getD (qk k) 0 ≤ ((T k).1.contourHeights 0).getD p 0) ∧
      (∀ᶠ k in atTop, IsFarPosition
        (fun p => ((T k).1.contourHeights 0).getD p 0)
        (fun p => ((T k).1.contourLabels 0).getD p 0)
        (-(rN k : ℤ) + (bN k : ℤ)) (tN k) (sN k)) := by
  classical
  have hφ2 : Tendsto (fun k => 2 * φ k) atTop atTop := tendsto_two_mul_atTop hφ
  have hσpos : ∀ᶠ k in atTop, 0 < distanceScale (φ k) :=
    hφ.eventually (eventually_gt_atTop 0) |>.mono fun k hk =>
      (haveI : NeZero (φ k) := ⟨Nat.pos_iff_ne_zero.mp hk⟩; distanceScale_pos (φ k))
  let H : ℕ → ℕ → ℕ := fun k i => ((T k).1.contourHeights 0).getD i 0
  let L : ℕ → ℕ → ℤ := fun k i => ((T k).1.contourLabels 0).getD i 0
  let pk : ℕ → ℕ := fun k =>
    clampNat (tN k) (sN k) (gridFloor (2 * φ k) q0)
  have hpk : ∀ k, pk k ≤ 2 * φ k := fun k =>
    clampNat_le (htN k) (hsN k) (gridFloor_le (2 * φ k) q0)
  let Sk : ℕ → Finset ℕ := fun k =>
    (Finset.range (max (pk k) (sN k) + 1)).filter (fun p => min (pk k) (sN k) ≤ p)
  have hSkne : ∀ k, (Sk k).Nonempty := by
    intro k
    refine ⟨min (pk k) (sN k), Finset.mem_filter.mpr ⟨?_, le_rfl⟩⟩
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (min_le_max))
  let qk : ℕ → ℕ := fun k => Classical.choose (Finset.exists_mem_eq_inf' (hSkne k) (H k))
  have hqk_spec : ∀ k, qk k ∈ Sk k ∧ (Sk k).inf' (hSkne k) (H k) = H k (qk k) :=
    fun k => Classical.choose_spec (Finset.exists_mem_eq_inf' (hSkne k) (H k))
  have hqk_mem : ∀ k, qk k ∈ Set.uIcc (pk k) (sN k) := by
    intro k
    have h := (hqk_spec k).1
    have h1 := (Finset.mem_filter.mp h).1
    have h2 := (Finset.mem_filter.mp h).2
    have hle : qk k ≤ max (pk k) (sN k) := Nat.lt_succ_iff.mp (Finset.mem_range.mp h1)
    rcases le_total (pk k) (sN k) with hps | hsp
    · rw [Set.uIcc_of_le hps]
      rw [min_eq_left hps] at h2
      rw [max_eq_right hps] at hle
      exact ⟨h2, hle⟩
    · rw [Set.uIcc_comm, Set.uIcc_of_le hsp]
      rw [min_eq_right hsp] at h2
      rw [max_eq_left hsp] at hle
      exact ⟨h2, hle⟩
  have hqk_bound : ∀ k, qk k ≤ 2 * φ k := by
    intro k
    have hmem := hqk_mem k
    have hle : qk k ≤ max (pk k) (sN k) := by
      rcases Set.mem_uIcc.mp hmem with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact le_max_iff.mpr (Or.inr h2)
      · exact le_max_iff.mpr (Or.inl h2)
    exact hle.trans (max_le (hpk k) (hsN k))
  have hqk_min : ∀ k, ∀ p ∈ Set.uIcc (pk k) (sN k), H k (qk k) ≤ H k p := by
    intro k p hp
    have hpmem : p ∈ Sk k := by
      rcases Set.mem_uIcc.mp hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hps : pk k ≤ sN k := h1.trans h2
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (h2.trans (le_max_right _ _))),
            by rw [min_eq_left hps]; exact h1⟩
      · have hsp : sN k ≤ pk k := h1.trans h2
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (h2.trans (le_max_left _ _))),
            by rw [min_eq_right hsp]; exact h1⟩
    rw [← (hqk_spec k).2]
    exact Finset.inf'_le (H k) hpmem
  have hp_lim : Tendsto (fun k => gridPoint (2 * φ k) (pk k) (hpk k)) atTop (𝓝 q0) := by
    have hgrid_floor : Tendsto (fun k =>
        gridPoint (2 * φ k) (gridFloor (2 * φ k) q0) (gridFloor_le _ _))
        atTop (𝓝 q0) := by
      apply tendsto_gridPoint_of_div
      exact tendsto_gridFloor_div (fun k => 2 * φ k) hφ2 q0
    exact tendsto_gridPoint_clampNat htN hsN (fun k => gridFloor_le _ _) ht_lim hs_lim
      hgrid_floor hq0
  have hq_conv : Tendsto (fun k => distanceScale (φ k) * (L k (qk k) : ℝ)) atTop (𝓝 (z q0)) := by
    have h := tendsto_scaledLabels_of_finite_minimizer hφ hT hcode hq0 hmin hpk hsN hqk_bound
      hp_lim hs_lim hqk_mem hqk_min
    refine h.congr' (Eventually.of_forall fun k => ?_)
    exact scaledLabels_apply_grid (T k) (hqk_bound k)
  have hlabel_far : ∀ᶠ k in atTop, -(rN k : ℤ) + (bN k : ℤ) ≤ L k (qk k) := by
    have hg : Tendsto (fun k => -(rN k : ℝ) * distanceScale (φ k) +
        (bN k : ℝ) * distanceScale (φ k)) atTop (𝓝 (-r + a)) := by
      simpa [neg_mul] using (hrN.neg.add hbN)
    have hlt : ∀ᶠ k in atTop, -(rN k : ℝ) * distanceScale (φ k) +
        (bN k : ℝ) * distanceScale (φ k) <
        distanceScale (φ k) * (L k (qk k) : ℝ) :=
      hg.eventually_lt hq_conv hgap
    filter_upwards [hlt, hσpos] with k hk hkpos
    have h1 : distanceScale (φ k) * (-(rN k : ℝ) + (bN k : ℝ)) <
        distanceScale (φ k) * (L k (qk k) : ℝ) := by
      convert hk using 1; ring
    have h2 : (-(rN k : ℝ) + (bN k : ℝ)) < (L k (qk k) : ℝ) :=
      lt_of_mul_lt_mul_left h1 (le_of_lt hkpos)
    have h3 : -(rN k : ℤ) + (bN k : ℤ) < L k (qk k) := by exact_mod_cast h2
    exact le_of_lt h3
  refine ⟨pk, qk, hpk, hqk_bound, hqk_mem, hqk_min, ?_⟩
  filter_upwards [hlabel_far] with k hlab
  have hpk_mem : pk k ∈ Set.uIcc (tN k) (sN k) := clampNat_mem_uIcc _ _ _
  have hq_mem : qk k ∈ Set.uIcc (tN k) (sN k) :=
    Set.uIcc_subset_uIcc_right hpk_mem (hqk_mem k)
  refine ⟨qk k, hq_mem, ?_, hlab⟩
  intro p hp
  exact hqk_min k p (Set.uIcc_subset_uIcc_right (hqk_mem k) hp)

private lemma isLimitCode_z_one {e z : C(I, ℝ)} {D : C(I × I, ℝ)} (h : IsLimitCode e z D) :
    z 1 = 0 := by
  have hnonneg : ∀ t : I, 0 ≤ e t := by
    intro t
    by_cases h0 : t = 0
    · rw [h0, h.contour_zero]
    · by_cases h1 : t = 1
      · rw [h1, h.contour_one]
      · exact (h.contour_pos t ⟨lt_of_le_of_ne t.2.1 (Ne.symm h0),
          lt_of_le_of_ne t.2.2 h1⟩).le
  have hmin : intervalMin e 0 1 = 0 := by
    apply le_antisymm
    · simpa [h.contour_zero] using intervalMin_le_left e 0 1
    · exact le_intervalMin e 0 1 fun t _ => hnonneg t
  have hcd : codingDist e 0 1 = 0 := by
    dsimp [codingDist]
    rw [h.contour_zero, h.contour_one, hmin]
    ring
  have hD0 := h.eq_zero_of_codingDist 0 1 hcd
  have habs := h.abs_sub_le 0 1
  rw [hD0] at habs
  have hz := abs_nonpos_iff.mp habs
  linarith [h.label_zero]

private lemma exists_firstSequence_of_eventually {L : ℕ → ℕ → ℤ} {N : ℕ → ℕ} {y : ℕ → ℤ}
    (hstep : ∀ k, ∀ i < N k, |L k (i + 1) - L k i| ≤ 1)
    (hL0 : ∀ k, L k 0 = 0)
    (hy_pos : ∀ᶠ k in atTop, 0 < y k)
    (hex : ∀ᶠ k in atTop, ∃ p, p ≤ N k ∧ L k p ≤ -y k) :
    ∃ s : ℕ → ℕ, (∀ k, s k ≤ N k) ∧
      ∀ᶠ k in atTop, IsFirstPosition (L k) (-y k) (s k) := by
  classical
  let sraw : ℕ → ℕ := fun k =>
    if h : 0 < y k ∧ ∃ p, p ≤ N k ∧ L k p ≤ -y k then
      Classical.choose (exists_isFirstPosition_of_step_le_one (hstep k)
        (by rw [hL0 k]; exact neg_lt_zero.mpr h.1) h.2)
    else 0
  refine ⟨fun k => min (sraw k) (N k), fun k => min_le_right _ _, ?_⟩
  filter_upwards [hy_pos, hex] with k hpos hexk
  have hcond : 0 < y k ∧ ∃ p, p ≤ N k ∧ L k p ≤ -y k := ⟨hpos, hexk⟩
  have hspec := Classical.choose_spec (exists_isFirstPosition_of_step_le_one (hstep k)
    (by rw [hL0 k]; exact neg_lt_zero.mpr hpos) hexk)
  have hsraw : sraw k = Classical.choose (exists_isFirstPosition_of_step_le_one (hstep k)
      (by rw [hL0 k]; exact neg_lt_zero.mpr hpos) hexk) := by
    simp [sraw, hcond]
  have hle : sraw k ≤ N k := hsraw ▸ hspec.1
  have hmin : min (sraw k) (N k) = sraw k := min_eq_left hle
  rw [hmin, hsraw]
  exact hspec.2

private lemma exists_lastSequence_of_eventually {L : ℕ → ℕ → ℤ} {N : ℕ → ℕ} {y : ℕ → ℤ}
    (hstep : ∀ k, ∀ i < N k, |L k (i + 1) - L k i| ≤ 1)
    (hLN : ∀ k, L k (N k) = 0)
    (hy_pos : ∀ᶠ k in atTop, 0 < y k)
    (hex : ∀ᶠ k in atTop, ∃ p, p ≤ N k ∧ L k p ≤ -y k) :
    ∃ s : ℕ → ℕ, (∀ k, s k ≤ N k) ∧
      ∀ᶠ k in atTop, IsLastPosition (L k) (N k) (-y k) (s k) := by
  classical
  let sraw : ℕ → ℕ := fun k =>
    if h : 0 < y k ∧ ∃ p, p ≤ N k ∧ L k p ≤ -y k then
      Classical.choose (exists_isLastPosition_of_step_le_one (hstep k)
        (by rw [hLN k]; exact neg_lt_zero.mpr h.1) h.2)
    else 0
  refine ⟨fun k => min (sraw k) (N k), fun k => min_le_right _ _, ?_⟩
  filter_upwards [hy_pos, hex] with k hpos hexk
  have hcond : 0 < y k ∧ ∃ p, p ≤ N k ∧ L k p ≤ -y k := ⟨hpos, hexk⟩
  have hspec := Classical.choose_spec (exists_isLastPosition_of_step_le_one (hstep k)
    (by rw [hLN k]; exact neg_lt_zero.mpr hpos) hexk)
  have hsraw : sraw k = Classical.choose (exists_isLastPosition_of_step_le_one (hstep k)
      (by rw [hLN k]; exact neg_lt_zero.mpr hpos) hexk) := by
    simp [sraw, hcond]
  have hle : sraw k ≤ N k := hsraw ▸ hspec.1
  have hmin : min (sraw k) (N k) = sraw k := min_eq_left hle
  rw [hmin, hsraw]
  exact hspec.2

private lemma measure_slowMargin_le_of_generic
    (π : ProbabilityMeasure TripleSpace) (hπ : IsScaledTripleLimit π)
    {u κ r x η β C : ℝ}
    (_hu : 0 < u) (_hκ0 : 0 < κ) (_hκ1 : κ < 1)
    (hx0 : 0 < x) (hx1 : x ≤ 1) (hxr : x < r) (hr : 3 * u / 4 ≤ r)
    (hη : 0 < η) (_hβ0 : 0 < β) (_hβ1 : β < 1) (_hC : 0 < C)
    (hgeneric : ∀ᵐ w ∂(π : Measure TripleSpace),
      ContinuousAt (fun s => firstTimeLe w.2.1 s) r ∧
      ContinuousAt (fun s => firstTimeLe w.2.1 s) (r - x) ∧
      ContinuousAt (fun s => firstTimeLe w.2.1 s) (r + x) ∧
      ContinuousAt (fun s => lastTimeLe w.2.1 s) r)
    (hbound : ∀ᶠ n in atTop, ∀ r' ε : ℕ, u / 2 ≤ r' * distanceScale n → 1 ≤ ε →
      ε ≤ r' → ε * distanceScale n ≤ x →
      (uniformLaw (IncrementTreeWithEdges n) : Measure (IncrementTreeWithEdges n))
        (slowTrees n r' ε ⌈x ^ (1 / 4 : ℝ) / distanceScale n⌉₊ κ (η / 2 / distanceScale n)) ≤
        ENNReal.ofReal (C * x ^ β)) :
    (π : Measure TripleSpace) (slowMargin κ (2 * x ^ (1 / 4 : ℝ)) r x η) ≤
      ENNReal.ofReal (C * x ^ β) := by
  classical
  let μ : ℝ := 2 * x ^ (1 / 4 : ℝ)
  have hxrpow_pos : 0 < x ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have hx_le_rpow : x ≤ x ^ (1 / 4 : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (by norm_num : (1 / 4 : ℝ) ≤ 1)
    simpa [Real.rpow_one] using this
  have hmu_gt_x : x < μ := by dsimp [μ]; linarith
  have hσ0 : Tendsto distanceScale atTop (𝓝 0) := tendsto_distanceScale_zero
  have hσpos : ∀ᶠ n in atTop, 0 < distanceScale n :=
    (eventually_gt_atTop 0 : ∀ᶠ n : ℕ in atTop, 0 < n).mono fun n hn =>
      (haveI : NeZero n := ⟨Nat.pos_iff_ne_zero.mp hn⟩; distanceScale_pos n)
  have hσ_nonneg : ∀ n : ℕ, 0 ≤ distanceScale n := fun n =>
    Real.rpow_nonneg (div_nonneg (by norm_num) (mul_nonneg (by norm_num) (Nat.cast_nonneg n))) _
  let B : ∀ n, Set (IncrementTreeWithEdges n) := fun n =>
    slowTrees n (⌊r / distanceScale n⌋₊) (⌊x / distanceScale n⌋₊)
      (⌈x ^ (1 / 4 : ℝ) / distanceScale n⌉₊) κ (η / 2 / distanceScale n)
  have hB : ∀ᶠ n in atTop,
      (uniformLaw (IncrementTreeWithEdges n) : Measure (IncrementTreeWithEdges n)) (B n) ≤
        ENNReal.ofReal (C * x ^ β) := by
    have hr_floor : Tendsto (fun n => ((⌊r / distanceScale n⌋₊ : ℕ) : ℝ) * distanceScale n)
        atTop (𝓝 r) := by
      have hrn : 0 ≤ r := by linarith
      simpa using tendsto_floor_mul hrn hσpos hσ0
    have hx_floor : Tendsto (fun n => ((⌊x / distanceScale n⌋₊ : ℕ) : ℝ) * distanceScale n)
        atTop (𝓝 x) := by
      simpa using tendsto_floor_mul (le_of_lt hx0) hσpos hσ0
    have hσlt : ∀ᶠ n in atTop, distanceScale n < min (x / 2) (r - x) := by
      have hpos : 0 < min (x / 2) (r - x) := lt_min (by linarith) (by linarith)
      exact hσ0.eventually (Iio_mem_nhds hpos)
    have hε_ge_one : ∀ᶠ n in atTop, 1 ≤ (⌊x / distanceScale n⌋₊ : ℕ) := by
      filter_upwards [hσpos, hσlt] with n hspos hslt
      have hxlt : distanceScale n < x / 2 := by
        have := hslt.trans_le (min_le_left _ _); linarith
      by_contra hlt
      have hε0 : (⌊x / distanceScale n⌋₊ : ℕ) = 0 := by omega
      have hfloor_pos : (0 : ℝ) < (⌊x / distanceScale n⌋₊ : ℝ) := by
        have h1 : x / distanceScale n - 1 < (⌊x / distanceScale n⌋₊ : ℝ) := by
          have := Nat.lt_floor_add_one (x / distanceScale n); linarith
        have h2 : 1 < x / distanceScale n := by
          rw [lt_div_iff₀ hspos]
          linarith
        linarith
      rw [hε0] at hfloor_pos
      norm_num at hfloor_pos
    have hε_le_r : ∀ᶠ n in atTop, (⌊x / distanceScale n⌋₊ : ℕ) ≤ ⌊r / distanceScale n⌋₊ := by
      filter_upwards [hσpos, hσlt, hr_floor.eventually (Ioi_mem_nhds (by linarith : x < r)),
        hx_floor.eventually (Iio_mem_nhds (by linarith : x < r))] with n hspos hslt hrg hxg
      have hε_le_x : ((⌊x / distanceScale n⌋₊ : ℕ) : ℝ) * distanceScale n ≤ x := by
        have := Nat.floor_le (div_nonneg hx0.le hspos.le)
        have hmul := mul_le_mul_of_nonneg_right this hspos.le
        have heq : (x / distanceScale n) * distanceScale n = x := by field_simp [hspos.ne']
        linarith
      have hlt : ((⌊x / distanceScale n⌋₊ : ℕ) : ℝ) * distanceScale n <
          ((⌊r / distanceScale n⌋₊ : ℕ) : ℝ) * distanceScale n := by
        have hxlt : distanceScale n < r - x := hslt.trans_le (min_le_right _ _)
        linarith
      have hlt' : distanceScale n * ((⌊x / distanceScale n⌋₊ : ℕ) : ℝ) <
          distanceScale n * ((⌊r / distanceScale n⌋₊ : ℕ) : ℝ) := by
        simpa [mul_comm] using hlt
      exact le_of_lt (by exact_mod_cast lt_of_mul_lt_mul_left hlt' hspos.le)
    have hε_mul_le : ∀ᶠ n in atTop,
        ((⌊x / distanceScale n⌋₊ : ℕ) : ℝ) * distanceScale n ≤ x := by
      filter_upwards [hσpos] with n hspos
      have := Nat.floor_le (div_nonneg hx0.le hspos.le)
      have hmul := mul_le_mul_of_nonneg_right this hspos.le
      have heq : (x / distanceScale n) * distanceScale n = x := by field_simp [hspos.ne']
      linarith
    have hu_le_r : ∀ᶠ n in atTop, u / 2 ≤ (⌊r / distanceScale n⌋₊ : ℝ) * distanceScale n := by
      have hlt : ∀ᶠ n in atTop, u / 2 < (⌊r / distanceScale n⌋₊ : ℝ) * distanceScale n :=
        hr_floor.eventually (Ioi_mem_nhds (by linarith : u / 2 < r))
      filter_upwards [hlt] with n hn
      linarith
    filter_upwards [hu_le_r, hε_ge_one, hε_le_r, hε_mul_le, hbound] with n hur heps1 hepsr hepsx hbn
    exact hbn (⌊r / distanceScale n⌋₊) (⌊x / distanceScale n⌋₊) hur heps1 hepsr hepsx
  let A : Set TripleSpace :=
    {w | IsLimitCode w.1 w.2.1 w.2.2 ∧ w ∈ slowMargin κ μ r x η ∧
      ContinuousAt (fun s => firstTimeLe w.2.1 s) r ∧
      ContinuousAt (fun s => firstTimeLe w.2.1 s) (r - x) ∧
      ContinuousAt (fun s => firstTimeLe w.2.1 s) (r + x) ∧
      ContinuousAt (fun s => lastTimeLe w.2.1 s) r}
  have hA : ∀ w ∈ A, ∃ U ∈ 𝓝 w, ∀ᶠ n in atTop, ∀ T : IncrementTreeWithEdges n,
      T.scaledTriple ∈ U → T ∈ B n := by
    rintro w ⟨hcode, hmargin, hcontR, hcontM, hcontP, hcontL⟩
    by_contra hfail
    obtain ⟨nseq, hnmono, T, hTnot, hTlim⟩ := exists_seq_of_not_nhds hfail
    have hφ : Tendsto nseq atTop atTop := hnmono.tendsto_atTop
    have hφ2 : Tendsto (fun k => 2 * nseq k) atTop atTop := tendsto_two_mul_atTop hφ
    have hpos_ev : ∀ᶠ k in atTop, 0 < nseq k := hφ.eventually (eventually_gt_atTop 0)
    have hσposk : ∀ᶠ k in atTop, 0 < distanceScale (nseq k) :=
      hpos_ev.mono fun k hk =>
        (haveI : NeZero (nseq k) := ⟨Nat.pos_iff_ne_zero.mp hk⟩; distanceScale_pos (nseq k))
    obtain ⟨e, z, D⟩ := w
    obtain ⟨s, s0, s1, sp, t, hs_first, hs_lab, hs0_first, hs0_lab, hs1_first, hs1_lab,
      hsp_last, hsp_lab, hs_bound, hsp_bound, hmin_lim, hfarS, hfarSp, hdist1, hdist2⟩ := hmargin
    have hs_eq : firstTimeLe z r = s := firstTimeLe_eq_of_isFirstTime hs_first hs_lab
    have hs0_eq : firstTimeLe z (r - x) = s0 := by
      apply firstTimeLe_eq_of_isFirstTime hs0_first
      rw [hs0_lab]; ring
    have hs1_eq : firstTimeLe z (r + x) = s1 := by
      apply firstTimeLe_eq_of_isFirstTime hs1_first
      rw [hs1_lab]; ring
    have hsp_eq : lastTimeLe z r = sp := lastTimeLe_eq_of_isLastTime hsp_last hsp_lab
    have hσ0k : Tendsto (fun k => distanceScale (nseq k)) atTop (𝓝 0) :=
      tendsto_distanceScale_zero.comp hφ
    let rN : ℕ → ℕ := fun k => ⌊r / distanceScale (nseq k)⌋₊
    let epsN : ℕ → ℕ := fun k => ⌊x / distanceScale (nseq k)⌋₊
    let bN : ℕ → ℕ := fun k => ⌈x ^ (1 / 4 : ℝ) / distanceScale (nseq k)⌉₊
    have hrN_conv : Tendsto (fun k => (rN k : ℝ) * distanceScale (nseq k)) atTop (𝓝 r) := by
      simpa [rN] using tendsto_floor_mul (by linarith : 0 ≤ r) hσposk hσ0k
    have hepsN_conv : Tendsto (fun k => (epsN k : ℝ) * distanceScale (nseq k)) atTop (𝓝 x) := by
      simpa [epsN] using tendsto_floor_mul (le_of_lt hx0) hσposk hσ0k
    have hbN_conv : Tendsto (fun k => (bN k : ℝ) * distanceScale (nseq k)) atTop
        (𝓝 (x ^ (1 / 4 : ℝ))) := by
      simpa [bN] using tendsto_ceil_mul (le_of_lt hxrpow_pos) hσposk hσ0k
    let H : ℕ → ℕ → ℕ := fun k i => ((T k).1.contourHeights 0).getD i 0
    let L : ℕ → ℕ → ℤ := fun k i => ((T k).1.contourLabels 0).getD i 0
    have hnum : ∀ k, (T k).1.numNodes = nseq k := fun k => (T k).2
    have hDT : ∀ k, IsDistanceTable (2 * nseq k) (H k) (L k)
        (fun i j => (T k).1.mapDist i j) := by
      intro k
      have h := IncrementTree.isDistanceTable (T k).1
      simpa [H, L, hnum k] using h
    have hstepL : ∀ k, ∀ i < 2 * nseq k, |L k (i + 1) - L k i| ≤ 1 :=
      fun k => (hDT k).label_step
    have hL0 : ∀ k, L k 0 = 0 := by
      intro k
      simpa [L] using contourLabels_getD_zero (T k).1 0
    have hLN : ∀ k, L k (2 * nseq k) = 0 := by
      intro k
      have h := contourLabels_getD_last (T k).1 0
      rw [hnum k] at h
      simpa [L] using h
    have hrN_pos : ∀ᶠ k in atTop, 0 < rN k := by
      have h := hrN_conv.eventually (Ioi_mem_nhds (by linarith : (0 : ℝ) < r))
      filter_upwards [h, hσposk] with k hk hspos
      by_contra hlt
      have hr0 : rN k = 0 := Nat.eq_zero_of_not_pos hlt
      rw [hr0] at hk
      norm_num at hk
    have hepsN_nonneg : ∀ k, 0 ≤ epsN k := fun k => Nat.zero_le _
    have hrN_gt_eps : ∀ᶠ k in atTop, epsN k < rN k := by
      have hσlt : ∀ᶠ k in atTop, distanceScale (nseq k) < (r - x) / 2 :=
        hσ0k.eventually (Iio_mem_nhds (by linarith))
      filter_upwards [hσposk, hσlt, hrN_conv.eventually (Ioi_mem_nhds (by linarith : x < r)),
        hepsN_conv.eventually (Iio_mem_nhds (by linarith : x < r))] with k hspos hslt hrg hxg
      have hε_le_x : (epsN k : ℝ) * distanceScale (nseq k) ≤ x := by
        have := Nat.floor_le (div_nonneg hx0.le hspos.le)
        have hmul := mul_le_mul_of_nonneg_right this hspos.le
        have heq : (x / distanceScale (nseq k)) * distanceScale (nseq k) = x := by
          field_simp [hspos.ne']
        linarith
      have hlt : (epsN k : ℝ) * distanceScale (nseq k) < (rN k : ℝ) * distanceScale (nseq k) := by
        linarith
      have hlt' : distanceScale (nseq k) * (epsN k : ℝ) <
          distanceScale (nseq k) * (rN k : ℝ) := by
        simpa [mul_comm] using hlt
      have hreal : (epsN k : ℝ) < (rN k : ℝ) :=
        lt_of_mul_lt_mul_left hlt' hspos.le
      exact_mod_cast hreal
    have hbN_ge_eps : ∀ k, epsN k ≤ bN k := by
      intro k
      have h1 : (epsN k : ℝ) ≤ x / distanceScale (nseq k) :=
        Nat.floor_le (div_nonneg hx0.le (hσ_nonneg (nseq k)))
      have h2 : x / distanceScale (nseq k) ≤ x ^ (1 / 4 : ℝ) / distanceScale (nseq k) :=
        div_le_div_of_nonneg_right hx_le_rpow (hσ_nonneg (nseq k))
      have h3 : x ^ (1 / 4 : ℝ) / distanceScale (nseq k) ≤ (bN k : ℝ) := Nat.le_ceil _
      exact_mod_cast (h1.trans (h2.trans h3))
    obtain ⟨pmin, hpmin⟩ := hmin_lim
    let pminN : ℕ → ℕ := fun k => gridFloor (2 * nseq k) pmin
    have hpminN_bound : ∀ k, pminN k ≤ 2 * nseq k := fun k => gridFloor_le _ _
    have hpmin_conv : Tendsto (fun k => distanceScale (nseq k) * (L k (pminN k) : ℝ))
        atTop (𝓝 (z pmin)) := by
      have hdiv := tendsto_gridFloor_div (fun k => 2 * nseq k) hφ2 pmin
      have h := tendsto_scaledLabels_of_div (φ := nseq) (T := T)
        (by simpa [IncrementTreeWithEdges.scaledTriple] using (by
          -- the rescaled labels converge
          have h' := hTlim
          rw [Prod.tendsto_iff] at h'
          obtain ⟨_, h2⟩ := h'
          rw [Prod.tendsto_iff] at h2
          exact h2.1))
        (fun k => hpminN_bound k) hdiv
      simpa [L, pminN] using h
    have hmin_seq : ∀ᶠ k in atTop,
        ∃ p, p ≤ 2 * nseq k ∧ L k p ≤ -(rN k : ℤ) - (bN k : ℤ) := by
      have hrhs_lim : Tendsto (fun k => -((rN k : ℝ) * distanceScale (nseq k)) -
          (bN k : ℝ) * distanceScale (nseq k)) atTop (𝓝 (-r - x ^ (1 / 4 : ℝ))) := by
        have h := (hrN_conv.neg).sub hbN_conv
        simpa using h
      have hgap_lim : z pmin < -r - x ^ (1 / 4 : ℝ) := by
        have hm := hpmin
        dsimp [μ] at hm
        linarith
      have hlt := hpmin_conv.eventually_lt hrhs_lim hgap_lim
      filter_upwards [hlt, hσposk] with k hk hspos
      refine ⟨pminN k, hpminN_bound k, ?_⟩
      have h1 : distanceScale (nseq k) * (L k (pminN k) : ℝ) <
          distanceScale (nseq k) * (-(rN k : ℝ) - (bN k : ℝ)) := by
        convert hk using 1; ring
      have h2 : (L k (pminN k) : ℝ) < -(rN k : ℝ) - (bN k : ℝ) :=
        lt_of_mul_lt_mul_left h1 (le_of_lt hspos)
      have h3 : L k (pminN k) < -(rN k : ℤ) - (bN k : ℤ) := by exact_mod_cast h2
      exact le_of_lt h3
    let yR : ℕ → ℤ := fun k => (rN k : ℤ)
    let y0 : ℕ → ℤ := fun k => (rN k : ℤ) - (epsN k : ℤ)
    let y1 : ℕ → ℤ := fun k => (rN k : ℤ) + (epsN k : ℤ)
    have hexR : ∀ᶠ k in atTop, ∃ p, p ≤ 2 * nseq k ∧ L k p ≤ -yR k := by
      filter_upwards [hmin_seq] with k hk
      obtain ⟨p, hpN, hpl⟩ := hk
      by_cases hb : (bN k : ℤ) ≤ 0
      · exact ⟨p, hpN, by dsimp [yR]; linarith⟩
      · exact ⟨p, hpN, by dsimp [yR]; linarith⟩
    have hex0 : ∀ᶠ k in atTop, ∃ p, p ≤ 2 * nseq k ∧ L k p ≤ -y0 k := by
      filter_upwards [hmin_seq] with k hk
      obtain ⟨p, hpN, hpl⟩ := hk
      refine ⟨p, hpN, ?_⟩
      dsimp [y0]
      have hb0 : (0 : ℤ) ≤ (bN k : ℤ) := by exact_mod_cast Nat.zero_le (bN k)
      have he0 : (0 : ℤ) ≤ (epsN k : ℤ) := by exact_mod_cast Nat.zero_le (epsN k)
      linarith
    have hex1 : ∀ᶠ k in atTop, ∃ p, p ≤ 2 * nseq k ∧ L k p ≤ -y1 k := by
      filter_upwards [hmin_seq] with k hk
      obtain ⟨p, hpN, hpl⟩ := hk
      refine ⟨p, hpN, ?_⟩
      dsimp [y1]
      have hbeZ : (epsN k : ℤ) ≤ (bN k : ℤ) := by exact_mod_cast hbN_ge_eps k
      linarith
    have hyR_pos : ∀ᶠ k in atTop, 0 < yR k := by
      filter_upwards [hrN_pos] with k hk
      dsimp [yR]
      exact_mod_cast hk
    have hy0_pos : ∀ᶠ k in atTop, 0 < y0 k := by
      filter_upwards [hrN_gt_eps] with k hk
      have hk' : (epsN k : ℤ) < (rN k : ℤ) := by exact_mod_cast hk
      dsimp [y0]; linarith
    have hy1_pos : ∀ᶠ k in atTop, 0 < y1 k := by
      filter_upwards [hrN_pos] with k hk
      have hk' : (0 : ℤ) < (rN k : ℤ) := by exact_mod_cast hk
      have he0 : (0 : ℤ) ≤ (epsN k : ℤ) := by exact_mod_cast Nat.zero_le (epsN k)
      dsimp [y1]; linarith
    obtain ⟨sN, hsN_bound, hsN_first⟩ :=
      exists_firstSequence_of_eventually (L := L) (N := fun k => 2 * nseq k) (y := yR)
        hstepL hL0 hyR_pos hexR
    obtain ⟨s0N, hs0N_bound, hs0N_first⟩ :=
      exists_firstSequence_of_eventually (L := L) (N := fun k => 2 * nseq k) (y := y0)
        hstepL hL0 hy0_pos hex0
    obtain ⟨s1N, hs1N_bound, hs1N_first⟩ :=
      exists_firstSequence_of_eventually (L := L) (N := fun k => 2 * nseq k) (y := y1)
        hstepL hL0 hy1_pos hex1
    obtain ⟨spN, hspN_bound, hspN_last⟩ :=
      exists_lastSequence_of_eventually (L := L) (N := fun k => 2 * nseq k) (y := yR)
        hstepL hLN hyR_pos hexR
    let tN : ℕ → ℕ := fun k => gridFloor (2 * nseq k) t
    have htN_bound : ∀ k, tN k ≤ 2 * nseq k := fun k => gridFloor_le _ _
    have htN_conv_div : Tendsto (fun k => (tN k : ℝ) / (2 * nseq k : ℕ)) atTop (𝓝 (t : ℝ)) :=
      tendsto_gridFloor_div (fun k => 2 * nseq k) hφ2 t
    have hz_lim : Tendsto (fun k => (T k).scaledLabels) atTop (𝓝 z) := by
      have h' := hTlim
      rw [Prod.tendsto_iff] at h'
      obtain ⟨_, h2⟩ := h'
      rw [Prod.tendsto_iff] at h2
      exact h2.1
    have hD_lim : Tendsto (fun k => (T k).scaledDist) atTop (𝓝 D) := by
      have h' := hTlim
      rw [Prod.tendsto_iff] at h'
      obtain ⟨_, h2⟩ := h'
      rw [Prod.tendsto_iff] at h2
      exact h2.2
    have hsN_div : Tendsto (fun k => (sN k : ℝ) / (2 * nseq k : ℕ)) atTop (𝓝 (s : ℝ)) := by
      have hyconv : Tendsto (fun k => (yR k : ℝ) * distanceScale (nseq k)) atTop (𝓝 r) := by
        simpa [yR] using hrN_conv
      have h := tendsto_firstPosition_le hφ (T := T) (z := z) hz_lim hcode.label_zero hyconv
        (by linarith [hr]) ⟨pmin, by dsimp [μ] at hpmin; linarith [hpmin, hxrpow_pos]⟩
        (by simpa [hs_eq] using hcontR) (Eventually.of_forall hsN_bound) hsN_first
      simpa [hs_eq] using h
    have hs0N_div : Tendsto (fun k => (s0N k : ℝ) / (2 * nseq k : ℕ)) atTop (𝓝 (s0 : ℝ)) := by
      have hyconv : Tendsto (fun k => (y0 k : ℝ) * distanceScale (nseq k)) atTop (𝓝 (r - x)) := by
        have h := hrN_conv.sub hepsN_conv
        simpa [y0, sub_mul] using h
      have h := tendsto_firstPosition_le hφ (T := T) (z := z) hz_lim hcode.label_zero hyconv
        (by linarith) ⟨pmin, by dsimp [μ] at hpmin; linarith [hpmin, hxrpow_pos]⟩
        (by simpa [hs0_eq] using hcontM) (Eventually.of_forall hs0N_bound) hs0N_first
      simpa [hs0_eq] using h
    have hs1N_div : Tendsto (fun k => (s1N k : ℝ) / (2 * nseq k : ℕ)) atTop (𝓝 (s1 : ℝ)) := by
      have hyconv : Tendsto (fun k => (y1 k : ℝ) * distanceScale (nseq k)) atTop (𝓝 (r + x)) := by
        have h := hrN_conv.add hepsN_conv
        simpa [y1, add_mul] using h
      have h := tendsto_firstPosition_le hφ (T := T) (z := z) hz_lim hcode.label_zero hyconv
        (by linarith) ⟨pmin, by dsimp [μ] at hpmin; linarith [hpmin, hxrpow_pos, hxrpow_pos]⟩
        (by simpa [hs1_eq] using hcontP) (Eventually.of_forall hs1N_bound) hs1N_first
      simpa [hs1_eq] using h
    have hspN_div : Tendsto (fun k => (spN k : ℝ) / (2 * nseq k : ℕ)) atTop (𝓝 (sp : ℝ)) := by
      have hyconv : Tendsto (fun k => (yR k : ℝ) * distanceScale (nseq k)) atTop (𝓝 r) := by
        simpa [yR] using hrN_conv
      have hmin_sp : ∃ p : I, z p < -r :=
        ⟨pmin, by dsimp [μ] at hpmin; linarith [hpmin, hxrpow_pos]⟩
      have h := tendsto_lastPosition_le hφ (T := T) (z := z) hz_lim (isLimitCode_z_one hcode) hyconv
        (by linarith [hr]) hmin_sp (by simpa [hsp_eq] using hcontL)
        (Eventually.of_forall hspN_bound) hspN_last
      simpa [hsp_eq] using h
    -- distance convergence
    have htN_grid : Tendsto (fun k => gridPoint (2 * nseq k) (tN k) (htN_bound k))
        atTop (𝓝 t) := tendsto_gridPoint_of_div htN_conv_div
    have hsN_grid : Tendsto (fun k => gridPoint (2 * nseq k) (sN k) (hsN_bound k))
        atTop (𝓝 s) := tendsto_gridPoint_of_div hsN_div
    have hspN_grid : Tendsto (fun k => gridPoint (2 * nseq k) (spN k) (hspN_bound k))
        atTop (𝓝 sp) := tendsto_gridPoint_of_div hspN_div
    have hDist_ts : Tendsto (fun k => distanceScale (nseq k) * ((T k).1.mapDist (tN k) (sN k) : ℝ))
        atTop (𝓝 (D (t, s))) :=
      tendsto_scaledDist_of_div hD_lim htN_bound hsN_bound htN_conv_div hsN_div
    have hDist_ts0 : Tendsto (fun k =>
        distanceScale (nseq k) * ((T k).1.mapDist (tN k) (s0N k) : ℝ)) atTop (𝓝 (D (t, s0))) :=
      tendsto_scaledDist_of_div hD_lim htN_bound hs0N_bound htN_conv_div hs0N_div
    have hDist_ts1 : Tendsto (fun k =>
        distanceScale (nseq k) * ((T k).1.mapDist (tN k) (s1N k) : ℝ)) atTop (𝓝 (D (t, s1))) :=
      tendsto_scaledDist_of_div hD_lim htN_bound hs1N_bound htN_conv_div hs1N_div
    have hDist_ts_add_eps : Tendsto (fun k =>
        distanceScale (nseq k) * ((T k).1.mapDist (tN k) (s0N k) : ℝ) +
          distanceScale (nseq k) * (epsN k : ℝ)) atTop (𝓝 (D (t, s0) + x)) :=
      hDist_ts0.add (by simpa [mul_comm] using hepsN_conv)
    have hdist1_ev : ∀ᶠ k in atTop, (T k).1.mapDist (tN k) (sN k) <
        (T k).1.mapDist (tN k) (s0N k) + epsN k := by
      have hlt := hDist_ts.eventually_lt hDist_ts_add_eps hdist1
      filter_upwards [hlt, hσposk] with k hk hkpos
      have hreal : distanceScale (nseq k) * ((T k).1.mapDist (tN k) (sN k) : ℝ) <
          distanceScale (nseq k) * (((T k).1.mapDist (tN k) (s0N k) : ℝ) + (epsN k : ℝ)) := by
        convert hk using 1; ring
      have hreal' : ((T k).1.mapDist (tN k) (sN k) : ℝ) <
          ((T k).1.mapDist (tN k) (s0N k) : ℝ) + (epsN k : ℝ) :=
        lt_of_mul_lt_mul_left hreal (le_of_lt hkpos)
      exact_mod_cast hreal'
    have hDist_ts_add_eta : Tendsto (fun k =>
        distanceScale (nseq k) * ((T k).1.mapDist (tN k) (sN k) : ℝ) + η / 2) atTop
        (𝓝 (D (t, s) + η / 2)) :=
      hDist_ts.add_const (η / 2)
    have hDist_ts1_add_eps : Tendsto (fun k =>
        distanceScale (nseq k) * ((T k).1.mapDist (tN k) (s1N k) : ℝ) +
          distanceScale (nseq k) * (epsN k : ℝ)) atTop (𝓝 (D (t, s1) + x)) :=
      hDist_ts1.add (by simpa [mul_comm] using hepsN_conv)
    have hdist2_ev : ∀ᶠ k in atTop, ((T k).1.mapDist (tN k) (sN k) : ℝ) +
        η / 2 / distanceScale (nseq k) <
        ((T k).1.mapDist (tN k) (s1N k) : ℝ) + (epsN k : ℝ) := by
      have hltarg : D (t, s) + η / 2 < D (t, s1) + x := by linarith
      have hlt := hDist_ts_add_eta.eventually_lt hDist_ts1_add_eps hltarg
      filter_upwards [hlt, hσposk] with k hk hkpos
      have hreal : distanceScale (nseq k) * (((T k).1.mapDist (tN k) (sN k) : ℝ) +
          η / 2 / distanceScale (nseq k)) <
          distanceScale (nseq k) * (((T k).1.mapDist (tN k) (s1N k) : ℝ) + (epsN k : ℝ)) := by
        have hσ : distanceScale (nseq k) * (η / 2 / distanceScale (nseq k)) = η / 2 := by
          field_simp [hkpos.ne']
        rw [mul_add, mul_add, hσ]
        exact hk
      exact lt_of_mul_lt_mul_left hreal (le_of_lt hkpos)
    -- slow boundaries
    have hs_slow : ∀ᶠ k in atTop,
        (sN k : ℝ) ≤ (1 - κ) * (2 * nseq k : ℕ) := by
      have hlt : ∀ᶠ k in atTop, (sN k : ℝ) / (2 * nseq k : ℕ) < 1 - κ :=
        hsN_div.eventually (Iio_mem_nhds (by linarith [hs_bound]))
      have hpos2 : ∀ᶠ k in atTop, (0 : ℝ) < (2 * nseq k : ℕ) := by
        filter_upwards [hpos_ev] with k hk
        exact_mod_cast (show 0 < 2 * nseq k by omega)
      filter_upwards [hlt, hpos2] with k hk hpos
      have hmul := (div_lt_iff₀ hpos).mp hk
      linarith
    have hsp_slow : ∀ᶠ k in atTop, κ * (2 * nseq k : ℕ) ≤ (spN k : ℝ) := by
      have hlt : ∀ᶠ k in atTop, κ < (spN k : ℝ) / (2 * nseq k : ℕ) :=
        hspN_div.eventually (Ioi_mem_nhds (by linarith [hsp_bound]))
      have hpos2 : ∀ᶠ k in atTop, (0 : ℝ) < (2 * nseq k : ℕ) := by
        filter_upwards [hpos_ev] with k hk
        exact_mod_cast (show 0 < 2 * nseq k by omega)
      filter_upwards [hlt, hpos2] with k hk hpos
      have hmul := (lt_div_iff₀ hpos).mp hk
      linarith
    -- far conditions
    obtain ⟨qS, hqS_mem, hqS_min, hqS_z⟩ := hfarS
    obtain ⟨qSp, hqSp_mem, hqSp_min, hqSp_z⟩ := hfarSp
    have hgapS : -r + x ^ (1 / 4 : ℝ) < z qS := by
      dsimp [μ] at hqS_z
      linarith [hxrpow_pos, hqS_z]
    have hgapSp : -r + x ^ (1 / 4 : ℝ) < z qSp := by
      dsimp [μ] at hqSp_z
      linarith [hxrpow_pos, hqSp_z]
    obtain ⟨pkS, qkS, hpkS_bound, hqkS_bound, hqkS_mem, hqkS_min, hfarS_ev⟩ :=
      finite_far_limit hφ hTlim hcode hqS_mem hqS_min htN_bound hsN_bound
        htN_grid hsN_grid hrN_conv hbN_conv hgapS
    obtain ⟨pkSp, qkSp, hpkSp_bound, hqkSp_bound, hqkSp_mem, hqkSp_min, hfarSp_ev⟩ :=
      finite_far_limit hφ hTlim hcode hqSp_mem hqSp_min htN_bound hspN_bound
        htN_grid hspN_grid hrN_conv hbN_conv hgapSp
    have hall : ∀ᶠ k in atTop,
        IsFirstPosition (fun p => ((T k).1.contourLabels 0).getD p 0) (-yR k) (sN k) ∧
        IsFirstPosition (fun p => ((T k).1.contourLabels 0).getD p 0) (-y0 k) (s0N k) ∧
        IsFirstPosition (fun p => ((T k).1.contourLabels 0).getD p 0) (-y1 k) (s1N k) ∧
        IsLastPosition (fun p => ((T k).1.contourLabels 0).getD p 0) (2 * nseq k) (-yR k) (spN k) ∧
        (∃ p, p ≤ 2 * nseq k ∧ L k p ≤ -(rN k : ℤ) - (bN k : ℤ)) ∧
        (sN k : ℝ) ≤ (1 - κ) * (2 * nseq k : ℕ) ∧
        κ * (2 * nseq k : ℕ) ≤ (spN k : ℝ) ∧
        (T k).1.mapDist (tN k) (sN k) < (T k).1.mapDist (tN k) (s0N k) + epsN k ∧
        ((T k).1.mapDist (tN k) (sN k) : ℝ) + η / 2 / distanceScale (nseq k) <
          ((T k).1.mapDist (tN k) (s1N k) : ℝ) + (epsN k : ℝ) ∧
        IsFarPosition (fun p => ((T k).1.contourHeights 0).getD p 0)
          (fun p => ((T k).1.contourLabels 0).getD p 0)
          (-(rN k : ℤ) + (bN k : ℤ)) (tN k) (sN k) ∧
        IsFarPosition (fun p => ((T k).1.contourHeights 0).getD p 0)
          (fun p => ((T k).1.contourLabels 0).getD p 0)
          (-(rN k : ℤ) + (bN k : ℤ)) (tN k) (spN k) := by
      filter_upwards [hsN_first, hs0N_first, hs1N_first, hspN_last, hmin_seq, hs_slow,
        hsp_slow, hdist1_ev, hdist2_ev, hfarS_ev, hfarSp_ev] with k hfirstR hfirst0 hfirst1
        hlastP hminK hsSlow hspSlow hd1 hd2 hfarSk hfarSpk
      exact ⟨hfirstR, hfirst0, hfirst1, hlastP, hminK, hsSlow, hspSlow, hd1, hd2, hfarSk, hfarSpk⟩
    obtain ⟨k, hallk⟩ := hall.exists
    rcases hallk with ⟨hfirstR, hfirst0, hfirst1, hlastP, hminK, hsSlow, hspSlow, hd1, hd2,
      hfarSk, hfarSpk⟩
    have hTmem : T k ∈ B (nseq k) := by
      change T k ∈ slowTrees (nseq k) (rN k) (epsN k) (bN k) κ
        (η / 2 / distanceScale (nseq k))
      refine ⟨sN k, s0N k, s1N k, spN k, tN k,
        by simpa [yR] using hfirstR,
        by simpa [y0, sub_eq_add_neg, add_comm, add_left_comm] using hfirst0,
        by simpa [y1, sub_eq_add_neg, add_comm] using hfirst1,
        by simpa [yR] using hlastP,
        by simpa [Nat.cast_mul] using hsSlow,
        by simpa [Nat.cast_mul] using hspSlow,
        ?_,
        htN_bound k,
        hfarSk,
        hfarSpk,
        hd1,
        hd2⟩
      obtain ⟨p, _, hpl⟩ := hminK
      exact ⟨p, hpl⟩
    exact hTnot k hTmem
  have hmeasureA : (π : Measure TripleSpace) A ≤ ENNReal.ofReal (C * x ^ β) :=
    IsScaledTripleLimit.measure_le hπ hB hA
  have hZ_null : (π : Measure TripleSpace)
      ({w : TripleSpace | ¬ IsLimitCode w.1 w.2.1 w.2.2} ∪
        {w : TripleSpace | ¬ (ContinuousAt (fun s => firstTimeLe w.2.1 s) r ∧
          ContinuousAt (fun s => firstTimeLe w.2.1 s) (r - x) ∧
          ContinuousAt (fun s => firstTimeLe w.2.1 s) (r + x) ∧
          ContinuousAt (fun s => lastTimeLe w.2.1 s) r)}) = 0 := by
    have h1 : (π : Measure TripleSpace) {w : TripleSpace | ¬ IsLimitCode w.1 w.2.1 w.2.2} = 0 :=
      MeasureTheory.ae_iff.mp hπ.ae_isLimitCode
    have h2 : (π : Measure TripleSpace)
        {w : TripleSpace | ¬ (ContinuousAt (fun s => firstTimeLe w.2.1 s) r ∧
        ContinuousAt (fun s => firstTimeLe w.2.1 s) (r - x) ∧
        ContinuousAt (fun s => firstTimeLe w.2.1 s) (r + x) ∧
        ContinuousAt (fun s => lastTimeLe w.2.1 s) r)} = 0 :=
      MeasureTheory.ae_iff.mp hgeneric
    rw [MeasureTheory.measure_union_null_iff]
    exact ⟨h1, h2⟩
  have hsub : slowMargin κ μ r x η ⊆ A ∪
      ({w : TripleSpace | ¬ IsLimitCode w.1 w.2.1 w.2.2} ∪
        {w : TripleSpace | ¬ (ContinuousAt (fun s => firstTimeLe w.2.1 s) r ∧
          ContinuousAt (fun s => firstTimeLe w.2.1 s) (r - x) ∧
          ContinuousAt (fun s => firstTimeLe w.2.1 s) (r + x) ∧
          ContinuousAt (fun s => lastTimeLe w.2.1 s) r)}) := by
    intro w hw
    by_cases h1 : IsLimitCode w.1 w.2.1 w.2.2
    · by_cases h2 : ContinuousAt (fun s => firstTimeLe w.2.1 s) r ∧
          ContinuousAt (fun s => firstTimeLe w.2.1 s) (r - x) ∧
          ContinuousAt (fun s => firstTimeLe w.2.1 s) (r + x) ∧
          ContinuousAt (fun s => lastTimeLe w.2.1 s) r
      · exact Or.inl ⟨h1, hw, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2⟩
      · exact Or.inr (Or.inr h2)
    · exact Or.inr (Or.inl h1)
  calc (π : Measure TripleSpace) (slowMargin κ μ r x η)
      ≤ (π : Measure TripleSpace) (A ∪ _) := measure_mono hsub
    _ ≤ (π : Measure TripleSpace) A + (π : Measure TripleSpace) _ := measure_union_le _ _
    _ = (π : Measure TripleSpace) A + 0 := by rw [hZ_null]
    _ = (π : Measure TripleSpace) A := add_zero _
    _ ≤ ENNReal.ofReal (C * x ^ β) := hmeasureA

private lemma tendsto_firstTimeLe_of_tendsto_le {z : C(I, ℝ)} {r : ℝ} {f : ℕ → ℝ}
    (hf : Tendsto f atTop (𝓝 r)) (hf_le : ∀ᶠ j in atTop, f j ≤ r)
    (hr : 0 < r) (hz0 : z 0 = 0) (hmin : ∃ p : I, z p < -r) :
    Tendsto (fun j => firstTimeLe z (f j)) atTop (𝓝 (firstTimeLe z r)) := by
  classical
  have hmin_le : ∃ p : I, z p ≤ -r := by
    obtain ⟨p, hp⟩ := hmin
    exact ⟨p, hp.le⟩
  have hlabel := firstTimeLe_label hr hz0 hmin_le
  have hfirst := (isFirstTime_firstTimeLe hr hz0 hmin_le).1
  have hs_pos : 0 < (firstTimeLe z r : ℝ) := by
    by_contra hle
    have hs0 : firstTimeLe z r = 0 := le_antisymm (not_lt.mp hle) bot_le
    have hz := hlabel
    rw [hs0, hz0] at hz
    linarith
  rw [Metric.tendsto_nhds]
  intro ε hε
  let q : I := ⟨max 0 ((firstTimeLe z r : ℝ) - ε), by
    constructor
    · exact le_max_left _ _
    · apply max_le (by norm_num) (by linarith [(firstTimeLe z r).property.2])⟩
  have hq_lt : q < firstTimeLe z r := by
    show (q : ℝ) < (firstTimeLe z r : ℝ)
    dsimp [q]
    have h1 : (firstTimeLe z r : ℝ) - ε < (firstTimeLe z r : ℝ) := by linarith
    exact max_lt hs_pos h1
  have hq_lt_one : q < (1 : I) := lt_of_lt_of_le hq_lt (by
    show firstTimeLe z r ≤ (1 : I)
    exact le_top)
  have hmin_q : -r < intervalMin z 0 q := by
    by_contra hle
    push Not at hle
    obtain ⟨p, hp, hzp⟩ := exists_intervalMin z 0 q
    have hp_le_q : p ≤ q := by
      rw [uIcc_of_le (show (0 : I) ≤ q from bot_le)] at hp
      exact hp.2
    have hps : p < firstTimeLe z r := lt_of_le_of_lt hp_le_q hq_lt
    have hz_gt : -r < z p := by
      have := hfirst p hps
      rw [hlabel] at this
      exact this
    linarith
  let δ : ℝ := intervalMin z 0 q + r
  have hδpos : 0 < δ := by linarith
  have hf_gt : ∀ᶠ j in atTop, r - δ < f j :=
    hf.eventually (Ioi_mem_nhds (by linarith : r - δ < r))
  have hf_pos : ∀ᶠ j in atTop, 0 < f j := by
    filter_upwards [hf.eventually (Ioi_mem_nhds (by linarith : (0 : ℝ) < r))] with j hj
    exact hj
  filter_upwards [hf_le, hf_gt, hf_pos] with j hfj_le hfj_gt hfj_pos
  have hlow : (firstTimeLe z r : ℝ) - ε < (firstTimeLe z (f j) : ℝ) := by
    have hq_lt_time : q < firstTimeLe z (f j) := by
      by_contra hle
      have hle_q : firstTimeLe z (f j) ≤ q := le_of_not_gt hle
      have hmin_le_f : intervalMin z 0 q ≤ -f j :=
        (firstTimeLe_le_iff hq_lt_one).mp hle_q
      have hnegf : -f j < -r + δ := by dsimp [δ]; linarith
      have hδeq : -r + δ = intervalMin z 0 q := by dsimp [δ]; ring
      rw [hδeq] at hnegf
      linarith
    have hq_ge : (firstTimeLe z r : ℝ) - ε ≤ (q : ℝ) := by
      have hq_le : (q : ℝ) = max 0 ((firstTimeLe z r : ℝ) - ε) := rfl
      rw [hq_le]; exact le_max_right _ _
    have hq_lt_real : (q : ℝ) < (firstTimeLe z (f j) : ℝ) := hq_lt_time
    linarith
  have hup : (firstTimeLe z (f j) : ℝ) ≤ (firstTimeLe z r : ℝ) := by
    apply Subtype.coe_le_coe.mpr
    apply firstTimeLe_le
    have : -f j ≥ -r := by linarith
    rw [← hlabel] at this
    exact this
  rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
  constructor <;> linarith

private lemma tendsto_lastTimeLe_of_tendsto_le {z : C(I, ℝ)} {r : ℝ} {f : ℕ → ℝ}
    (hf : Tendsto f atTop (𝓝 r)) (hf_le : ∀ᶠ j in atTop, f j ≤ r)
    (hr : 0 < r) (hz1 : z 1 = 0) (hmin : ∃ p : I, z p < -r) :
    Tendsto (fun j => lastTimeLe z (f j)) atTop (𝓝 (lastTimeLe z r)) := by
  classical
  have hmin_le : ∃ p : I, z p ≤ -r := by
    obtain ⟨p, hp⟩ := hmin
    exact ⟨p, hp.le⟩
  have hlabel := lastTimeLe_label hr hz1 hmin_le
  have hlast := (isLastTime_lastTimeLe hr hz1 hmin_le).1
  rw [Metric.tendsto_nhds]
  intro ε hε
  let q : I := ⟨min 1 ((lastTimeLe z r : ℝ) + ε), by
    constructor
    · exact le_min (by norm_num) (by linarith [(lastTimeLe z r).property.1])
    · exact min_le_left _ _⟩
  have hq_gt : lastTimeLe z r < q := by
    show (lastTimeLe z r : ℝ) < (q : ℝ)
    dsimp [q]
    have h1 : (lastTimeLe z r : ℝ) < 1 := by
      by_contra hge
      have hs1 : lastTimeLe z r = 1 := le_antisymm le_top (not_lt.mp hge)
      have hz := lastTimeLe_mem hmin_le
      rw [hs1, hz1] at hz
      linarith [hz, hr]
    have h2 : (lastTimeLe z r : ℝ) < (lastTimeLe z r : ℝ) + ε := by linarith
    exact lt_min h1 h2
  have hq_gt_zero : (0 : I) < q := by
    rcases eq_or_lt_of_le (bot_le : (0 : I) ≤ q) with h0 | hpos
    · exfalso
      have hq0 : q = 0 := h0.symm
      rw [hq0] at hq_gt
      exact not_lt_of_ge (bot_le : (0 : I) ≤ lastTimeLe z r) hq_gt
    · exact hpos
  have hmin_q : -r < intervalMin z q 1 := by
    by_contra hle
    push Not at hle
    obtain ⟨p, hp, hzp⟩ := exists_intervalMin z q 1
    have hp_ge_q : q ≤ p := by
      rw [uIcc_of_le (show q ≤ (1 : I) from le_top)] at hp
      exact hp.1
    have hps : lastTimeLe z r < p := lt_of_lt_of_le hq_gt hp_ge_q
    have hz_gt : -r < z p := by
      have := hlast p hps
      rw [hlabel] at this
      exact this
    linarith
  let δ : ℝ := intervalMin z q 1 + r
  have hδpos : 0 < δ := by linarith
  have hf_gt : ∀ᶠ j in atTop, r - δ < f j :=
    hf.eventually (Ioi_mem_nhds (by linarith : r - δ < r))
  have hf_pos : ∀ᶠ j in atTop, 0 < f j := by
    filter_upwards [hf.eventually (Ioi_mem_nhds (by linarith : (0 : ℝ) < r))] with j hj
    exact hj
  filter_upwards [hf_le, hf_gt, hf_pos] with j hfj_le hfj_gt hfj_pos
  have hlow : (lastTimeLe z r : ℝ) ≤ (lastTimeLe z (f j) : ℝ) := by
    apply Subtype.coe_le_coe.mpr
    apply lastTimeLe_ge
    have : -f j ≥ -r := by linarith
    rw [← hlabel] at this
    exact this
  have hup : (lastTimeLe z (f j) : ℝ) < (lastTimeLe z r : ℝ) + ε := by
    have hq_le : (q : ℝ) = min 1 ((lastTimeLe z r : ℝ) + ε) := rfl
    have hq_small : (q : ℝ) ≤ (lastTimeLe z r : ℝ) + ε := by
      rw [hq_le]; exact min_le_right _ _
    have hlt_q : lastTimeLe z (f j) < q := by
      rw [lastTimeLe_lt_iff hq_gt_zero]
      have hnegf : -f j < -r + δ := by dsimp [δ]; linarith
      have hδeq : -r + δ = intervalMin z q 1 := by dsimp [δ]; ring
      rwa [hδeq] at hnegf
    have hlt_q_real : (lastTimeLe z (f j) : ℝ) < (q : ℝ) := hlt_q
    linarith
  rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
  constructor <;> linarith

private lemma finite_limit_far {e z : C(I, ℝ)} {D : C(I × I, ℝ)} (hcode : IsLimitCode e z D)
    {t s q0 : I} (hq0 : q0 ∈ Set.uIcc t s)
    (hmin : ∀ p ∈ Set.uIcc q0 s, e q0 ≤ e p)
    {sseq : ℕ → I} (hsseq : Tendsto sseq atTop (𝓝 s))
    {rseq : ℕ → ℝ} {r μ : ℝ} (hrseq : Tendsto rseq atTop (𝓝 r))
    (_hμpos : 0 < μ) (hz0 : -r + μ < z q0) :
    ∀ᶠ j in atTop, IsFarTime e z (-rseq j + μ) t (sseq j) := by
  classical
  let p : ℕ → I := fun j => clampI t (sseq j) q0
  have hp_lim : Tendsto p atTop (𝓝 q0) := by
    have h := tendsto_clampI (a := fun _ : ℕ => t) (b := sseq) (x := fun _ : ℕ => q0)
      tendsto_const_nhds hsseq tendsto_const_nhds hq0
    simpa [p] using h
  have hp_mem : ∀ j, p j ∈ Set.uIcc t (sseq j) := fun j => clampI_mem_uIcc _ _ _
  have hmin_exists : ∀ j, ∃ x ∈ Set.uIcc (p j) (sseq j),
      ∀ y ∈ Set.uIcc (p j) (sseq j), e x ≤ e y := by
    intro j
    exact (isCompact_uIcc : IsCompact (Set.uIcc (p j) (sseq j))).exists_isMinOn
      Set.nonempty_uIcc e.continuous.continuousOn
  let q : ℕ → I := fun j => Classical.choose (hmin_exists j)
  have hq_spec : ∀ j, q j ∈ Set.uIcc (p j) (sseq j) ∧
      ∀ x ∈ Set.uIcc (p j) (sseq j), e (q j) ≤ e x := by
    intro j
    exact Classical.choose_spec (hmin_exists j)
  have hq_lim_z : Tendsto (fun j => z (q j)) atTop (𝓝 (z q0)) := by
    refine tendsto_comp_of_subseq z.continuous ?_
    intro ψ hψ q' hq'
    have hP : Tendsto (fun k => p (ψ k)) atTop (𝓝 q0) := hp_lim.comp hψ.tendsto_atTop
    have hS : Tendsto (fun k => sseq (ψ k)) atTop (𝓝 s) := hsseq.comp hψ.tendsto_atTop
    have hQ : Tendsto (fun k => q (ψ k)) atTop (𝓝 q') := hq'
    have hQmem : ∀ k, q (ψ k) ∈ Set.uIcc (p (ψ k)) (sseq (ψ k)) := fun k => (hq_spec (ψ k)).1
    have hq'_mem : q' ∈ Set.uIcc q0 s := mem_uIcc_of_tendsto_uIcc hP hS hQ hQmem
    have he_le : e q' ≤ e q0 := by
      have h1 : Tendsto (fun k => e (q (ψ k))) atTop (𝓝 (e q')) :=
        (e.continuous.tendsto q').comp hQ
      have h2 : Tendsto (fun k => e (p (ψ k))) atTop (𝓝 (e q0)) :=
        (e.continuous.tendsto q0).comp hP
      refine le_of_tendsto_of_tendsto h1 h2 ?_
      exact Eventually.of_forall fun k => (hq_spec (ψ k)).2 (p (ψ k)) Set.left_mem_uIcc
    have hle_r : ∀ r ∈ Set.uIcc q' s, e q' ≤ e r := by
      intro r hr
      let R : ℕ → I := fun k => clampI (q (ψ k)) (sseq (ψ k)) r
      have hR_lim : Tendsto R atTop (𝓝 r) :=
        tendsto_clampI hQ hS tendsto_const_nhds hr
      have hR_mem : ∀ k, R k ∈ Set.uIcc (q (ψ k)) (sseq (ψ k)) :=
        fun k => clampI_mem_uIcc _ _ _
      have h1 : Tendsto (fun k => e (q (ψ k))) atTop (𝓝 (e q')) :=
        (e.continuous.tendsto q').comp hQ
      have h2 : Tendsto (fun k => e (R k)) atTop (𝓝 (e r)) :=
        (e.continuous.tendsto r).comp hR_lim
      refine le_of_tendsto_of_tendsto h1 h2 ?_
      refine Eventually.of_forall fun k => ?_
      have hR_sub : R k ∈ Set.uIcc (p (ψ k)) (sseq (ψ k)) :=
        Set.uIcc_subset_uIcc_right (hq_spec (ψ k)).1 (hR_mem k)
      exact (hq_spec (ψ k)).2 (R k) hR_sub
    have hq0_le : e q0 ≤ e q' := hmin q' hq'_mem
    have heq : e q' = e q0 := le_antisymm he_le hq0_le
    have hcdn : codingDist e q0 q' = 0 := by
      have hmin_eq : intervalMin e q0 q' = e q0 := by
        apply le_antisymm (intervalMin_le_left e q0 q')
        refine le_intervalMin e q0 q' ?_
        intro p hp
        exact hmin p (Set.uIcc_subset_uIcc_left hq'_mem hp)
      dsimp [codingDist]
      rw [hmin_eq, heq]
      ring
    have hD0 : D (q0, q') = 0 := hcode.eq_zero_of_codingDist q0 q' hcdn
    have habs := hcode.abs_sub_le q0 q'
    rw [hD0] at habs
    have hle0 : |z q0 - z q'| ≤ 0 := habs
    have hzeq : z q0 = z q' := by linarith [abs_nonpos_iff.mp hle0]
    exact hzeq.symm
  have hlt : ∀ᶠ j in atTop, -rseq j + μ < z (q j) :=
    (hrseq.neg.add_const μ).eventually_lt hq_lim_z hz0
  filter_upwards [hlt] with j hj
  have hq_mem : q j ∈ Set.uIcc t (sseq j) :=
    Set.uIcc_subset_uIcc_right (hp_mem j) (hq_spec j).1
  refine ⟨q j, hq_mem, ?_, hj⟩
  intro r hr
  have hr_sub : r ∈ Set.uIcc (p j) (sseq j) :=
    Set.uIcc_subset_uIcc_right (hq_spec j).1 hr
  exact (hq_spec j).2 r hr_sub

private lemma exists_not_mem_countable_Ioo {N : Set ℝ} (hN : N.Countable) {a b : ℝ} (hab : a < b) :
    ∃ r ∈ Set.Ioo a b, r ∉ N := by
  by_contra h
  push Not at h
  have hsub : Set.Ioo a b ⊆ N := fun r hr => h r hr
  have hvol0 : volume (Set.Ioo a b) = 0 :=
    measure_mono_null hsub (hN.measure_zero volume)
  have hvolpos : volume (Set.Ioo a b) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr hab)
  exact hvolpos hvol0

private lemma exists_generic_seq {N : Set ℝ} (hN : N.Countable) {a b : ℝ} (hab : a < b) :
    ∃ rseq : ℕ → ℝ, Tendsto rseq atTop (𝓝 b) ∧ ∀ j, rseq j ∈ Set.Ioo a b ∧ rseq j ∉ N := by
  have hgt_exists : ∀ j : ℕ, ∃ r ∈ Set.Ioo (max a (b - 1 / ((j : ℝ) + 1))) b, r ∉ N := by
    intro j
    apply exists_not_mem_countable_Ioo hN
    apply max_lt hab
    have hpos : 0 < 1 / ((j : ℝ) + 1) := by positivity
    linarith
  let rseq : ℕ → ℝ := fun j => Classical.choose (hgt_exists j)
  have hr_spec : ∀ j : ℕ, rseq j ∈ Set.Ioo (max a (b - 1 / ((j : ℝ) + 1))) b ∧ rseq j ∉ N :=
    fun j => Classical.choose_spec (hgt_exists j)
  refine ⟨rseq, ?_, fun j => ?_⟩
  · have hlow : Tendsto (fun j : ℕ => b - 1 / ((j : ℝ) + 1)) atTop (𝓝 b) := by
      have hzero : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have hconst : Tendsto (fun _ : ℕ => b) atTop (𝓝 b) := tendsto_const_nhds
      have hsub := hconst.sub hzero
      simpa using hsub
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards with j
      have h := (hr_spec j).1
      exact (le_max_right _ _).trans h.1.le
    · filter_upwards with j
      exact (hr_spec j).1.2.le
  · have h := (hr_spec j).1
    exact ⟨⟨(le_max_left _ _).trans_lt h.1, h.2⟩, (hr_spec j).2⟩

private lemma slowMargin_step4_mem {u κ r x η : ℝ} {rseq : ℕ → ℝ}
    (_hu : 0 < u) (_hκ0 : 0 < κ) (_hκ1 : κ < 1)
    (hx0 : 0 < x) (hx1 : x ≤ 1) (hxr : x < r) (hη : 0 < η)
    (hrseq_lim : Tendsto rseq atTop (𝓝 r))
    (hrseq_le : ∀ j, rseq j ≤ r) (hrseq_gt : ∀ j, x < rseq j)
    {w : TripleSpace} (hcode : IsLimitCode w.1 w.2.1 w.2.2)
    (hmargin : w ∈ slowMargin κ (2 * x ^ (1 / 4 : ℝ)) r x η) :
    ∀ᶠ j in atTop, w ∈ slowMargin κ (2 * x ^ (1 / 4 : ℝ)) (rseq j) x (η / 2) := by
  classical
  obtain ⟨e, z, D⟩ := w
  have hx_le_rpow : x ≤ x ^ (1 / 4 : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (by norm_num : (1 / 4 : ℝ) ≤ 1)
    simpa [Real.rpow_one] using this
  have hxrpow_pos : 0 < x ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have hμpos : 0 < 2 * x ^ (1 / 4 : ℝ) := by positivity
  have hμ_gt_x : x < 2 * x ^ (1 / 4 : ℝ) := by linarith
  obtain ⟨s, s0, s1, sp, t, hs_first, hs_lab, hs0_first, hs0_lab, hs1_first, hs1_lab,
    hsp_last, hsp_lab, hs_bound, hsp_bound, hmin_lim, hfarS, hfarSp, hdist1, hdist2⟩ := hmargin
  have hdist1' : D (t, s) < D (t, s0) + x := by simpa using hdist1
  have hdist2' : D (t, s) + η < D (t, s1) + x := by simpa using hdist2
  obtain ⟨pmin, hpmin⟩ := hmin_lim
  have hpmin_lt : z pmin < -r - 2 * x ^ (1 / 4 : ℝ) := hpmin
  have hr_pos : 0 < r := by linarith
  have hmin_r : ∃ p : I, z p < -r := ⟨pmin, by linarith⟩
  have hs_eq : firstTimeLe z r = s := firstTimeLe_eq_of_isFirstTime hs_first hs_lab
  have hs0_eq : firstTimeLe z (r - x) = s0 := by
    apply firstTimeLe_eq_of_isFirstTime hs0_first
    rw [hs0_lab]; ring
  have hs1_eq : firstTimeLe z (r + x) = s1 := by
    apply firstTimeLe_eq_of_isFirstTime hs1_first
    rw [hs1_lab]; ring
  have hsp_eq : lastTimeLe z r = sp := lastTimeLe_eq_of_isLastTime hsp_last hsp_lab
  let sj : ℕ → I := fun j => firstTimeLe z (rseq j)
  let s0j : ℕ → I := fun j => firstTimeLe z (rseq j - x)
  let s1j : ℕ → I := fun j => firstTimeLe z (rseq j + x)
  let spj : ℕ → I := fun j => lastTimeLe z (rseq j)
  have hrseq_le_ev : ∀ᶠ j in atTop, rseq j ≤ r := Eventually.of_forall hrseq_le
  have hsj_lim : Tendsto sj atTop (𝓝 s) := by
    have h := tendsto_firstTimeLe_of_tendsto_le (z := z) (r := r) (f := rseq)
      hrseq_lim hrseq_le_ev hr_pos hcode.label_zero hmin_r
    simpa [sj, hs_eq] using h
  have hs0j_lim : Tendsto s0j atTop (𝓝 s0) := by
    have hf : Tendsto (fun j => rseq j - x) atTop (𝓝 (r - x)) := hrseq_lim.sub_const x
    have hfle : ∀ᶠ j in atTop, rseq j - x ≤ r - x :=
      hrseq_le_ev.mono fun j hj => by linarith
    have hmin_rx : ∃ p : I, z p < -(r - x) := ⟨pmin, by linarith⟩
    have h := tendsto_firstTimeLe_of_tendsto_le (z := z) (r := r - x) (f := fun j => rseq j - x)
      hf hfle (by linarith) hcode.label_zero hmin_rx
    simpa [s0j, hs0_eq] using h
  have hs1j_lim : Tendsto s1j atTop (𝓝 s1) := by
    have hf : Tendsto (fun j => rseq j + x) atTop (𝓝 (r + x)) := hrseq_lim.add_const x
    have hfle : ∀ᶠ j in atTop, rseq j + x ≤ r + x :=
      hrseq_le_ev.mono fun j hj => by linarith
    have hmin_rx : ∃ p : I, z p < -(r + x) := ⟨pmin, by linarith⟩
    have h := tendsto_firstTimeLe_of_tendsto_le (z := z) (r := r + x) (f := fun j => rseq j + x)
      hf hfle (by linarith) hcode.label_zero hmin_rx
    simpa [s1j, hs1_eq] using h
  have hspj_lim : Tendsto spj atTop (𝓝 sp) := by
    have h := tendsto_lastTimeLe_of_tendsto_le (z := z) (r := r) (f := rseq)
      hrseq_lim hrseq_le_ev hr_pos (isLimitCode_z_one hcode) hmin_r
    simpa [spj, hsp_eq] using h
  have hrseq_pos : ∀ᶠ j in atTop, 0 < rseq j := by
    filter_upwards [hrseq_lim.eventually (Ioi_mem_nhds (by linarith : (0 : ℝ) < r))] with j hj
    exact hj
  have hmin_rseq : ∀ j, ∃ p : I, z p < -rseq j - 2 * x ^ (1 / 4 : ℝ) := by
    intro j
    exact ⟨pmin, by linarith [hrseq_le j, hpmin_lt]⟩
  have hmin_rseq_le : ∀ j, ∃ p : I, z p ≤ -rseq j := by
    intro j
    obtain ⟨p, hp⟩ := hmin_rseq j
    exact ⟨p, by linarith [hμpos]⟩
  have hmin_r0 : ∀ j, ∃ p : I, z p < -(rseq j - x) := by
    intro j
    refine ⟨pmin, ?_⟩
    linarith [hrseq_le j, hpmin_lt]
  have hmin_r1 : ∀ᶠ j in atTop, ∃ p : I, z p < -(rseq j + x) := by
    have hμx : 0 < (2 * x ^ (1 / 4 : ℝ) - x) / 2 := by linarith
    have hlt : ∀ᶠ j in atTop, rseq j < r + (2 * x ^ (1 / 4 : ℝ) - x) / 2 :=
      hrseq_lim.eventually (Iio_mem_nhds (by linarith : r < r + (2 * x ^ (1 / 4 : ℝ) - x) / 2))
    filter_upwards [hlt] with j hj
    refine ⟨pmin, ?_⟩
    linarith [hpmin_lt, hj, hμ_gt_x]
  have hD_ts : Tendsto (fun j => D (t, sj j)) atTop (𝓝 (D (t, s))) :=
    (D.continuous.tendsto (t, s)).comp (tendsto_const_nhds.prodMk_nhds hsj_lim)
  have hD_ts0 : Tendsto (fun j => D (t, s0j j)) atTop (𝓝 (D (t, s0))) :=
    (D.continuous.tendsto (t, s0)).comp (tendsto_const_nhds.prodMk_nhds hs0j_lim)
  have hD_ts1 : Tendsto (fun j => D (t, s1j j)) atTop (𝓝 (D (t, s1))) :=
    (D.continuous.tendsto (t, s1)).comp (tendsto_const_nhds.prodMk_nhds hs1j_lim)
  have hdist1_j : ∀ᶠ j in atTop, D (t, sj j) < D (t, s0j j) + x :=
    hD_ts.eventually_lt (hD_ts0.add_const x) hdist1'
  have hdist2_j : ∀ᶠ j in atTop, D (t, sj j) + η / 2 < D (t, s1j j) + x :=
    (hD_ts.add_const (η / 2)).eventually_lt (hD_ts1.add_const x) (by linarith [hdist2'])
  obtain ⟨qS, hqS_mem, hqS_min, hqS_z⟩ := hfarS
  obtain ⟨qSp, hqSp_mem, hqSp_min, hqSp_z⟩ := hfarSp
  have hfarS_j : ∀ᶠ j in atTop, IsFarTime e z (-rseq j + 2 * x ^ (1 / 4 : ℝ)) t (sj j) :=
    finite_limit_far hcode hqS_mem hqS_min hsj_lim hrseq_lim hμpos hqS_z
  have hfarSp_j : ∀ᶠ j in atTop, IsFarTime e z (-rseq j + 2 * x ^ (1 / 4 : ℝ)) t (spj j) :=
    finite_limit_far hcode hqSp_mem hqSp_min hspj_lim hrseq_lim hμpos hqSp_z
  filter_upwards [hrseq_pos, hmin_r1, hdist1_j, hdist2_j, hfarS_j, hfarSp_j] with j hposj
    hmin_r1j hd1j hd2j hfarSj hfarSpj
  have hfirst_j : IsFirstTime z (sj j) ∧ z (sj j) = -rseq j :=
    isFirstTime_firstTimeLe hposj hcode.label_zero (hmin_rseq_le j)
  have hfirst0_j : IsFirstTime z (s0j j) ∧ z (s0j j) = -(rseq j - x) :=
    isFirstTime_firstTimeLe (by linarith [hrseq_gt j, hx0]) hcode.label_zero
      (let ⟨p, hp⟩ := hmin_r0 j; ⟨p, hp.le⟩)
  have hfirst1_j : IsFirstTime z (s1j j) ∧ z (s1j j) = -(rseq j + x) :=
    isFirstTime_firstTimeLe (by linarith [hposj, hx0]) hcode.label_zero
      (let ⟨p, hp⟩ := hmin_r1j; ⟨p, hp.le⟩)
  have hlast_j : IsLastTime z (spj j) ∧ z (spj j) = -rseq j :=
    isLastTime_lastTimeLe hposj (isLimitCode_z_one hcode) (hmin_rseq_le j)
  have hsj_slow : (sj j : ℝ) < 1 - κ := by
    have hle : sj j ≤ s := by
      simpa [sj, hs_eq] using firstTimeLe_mono z (hrseq_le j)
    exact lt_of_le_of_lt (by exact_mod_cast hle) hs_bound
  have hspj_slow : κ < (spj j : ℝ) := by
    have hle : sp ≤ spj j := by
      simpa [spj, hsp_eq] using lastTimeLe_anti z (hrseq_le j)
    exact lt_of_lt_of_le hsp_bound (by exact_mod_cast hle)
  refine ⟨sj j, s0j j, s1j j, spj j, t,
    hfirst_j.1, hfirst_j.2,
    hfirst0_j.1, by rw [hfirst0_j.2]; ring,
    hfirst1_j.1, by rw [hfirst1_j.2]; ring,
    hlast_j.1, hlast_j.2,
    hsj_slow, hspj_slow,
    let ⟨p, hp⟩ := hmin_rseq j; ⟨p, hp⟩,
    hfarSj, hfarSpj,
    hd1j, hd2j⟩

private lemma slowMargin_anti {κ μ r x η₁ η₂ : ℝ} (h : η₂ ≤ η₁) :
    slowMargin κ μ r x η₁ ⊆ slowMargin κ μ r x η₂ := by
  rintro w ⟨s, s0, s1, sp, t, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
  exact ⟨s, s0, s1, sp, t, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, by linarith⟩

private lemma measure_slowMargin_le
    (π : ProbabilityMeasure TripleSpace) (hπ : IsScaledTripleLimit π)
    {u κ r x η β C : ℝ}
    (_hu : 0 < u) (_hκ0 : 0 < κ) (_hκ1 : κ < 1)
    (hx0 : 0 < x) (hx1 : x ≤ 1) (hxr : x < r) (hur : u ≤ r)
    (hη : 0 < η) (_hβ0 : 0 < β) (_hβ1 : β < 1) (_hC : 0 < C)
    (N : Set ℝ) (hNc : N.Countable)
    (hgood : ∀ r' ∉ N, ∀ᵐ w ∂(π : Measure TripleSpace),
      ContinuousAt (fun s => firstTimeLe w.2.1 s) r' ∧
      ContinuousAt (fun s => firstTimeLe w.2.1 s) (r' - x) ∧
      ContinuousAt (fun s => firstTimeLe w.2.1 s) (r' + x) ∧
      ContinuousAt (fun s => lastTimeLe w.2.1 s) r')
    (hgeneric : ∀ r' η' : ℝ, 3 * u / 4 ≤ r' → x < r' → 0 < η' →
      (∀ᵐ w ∂(π : Measure TripleSpace),
        ContinuousAt (fun s => firstTimeLe w.2.1 s) r' ∧
        ContinuousAt (fun s => firstTimeLe w.2.1 s) (r' - x) ∧
        ContinuousAt (fun s => firstTimeLe w.2.1 s) (r' + x) ∧
        ContinuousAt (fun s => lastTimeLe w.2.1 s) r') →
      (π : Measure TripleSpace) (slowMargin κ (2 * x ^ (1 / 4 : ℝ)) r' x η') ≤
        ENNReal.ofReal (C * x ^ β)) :
    (π : Measure TripleSpace) (slowMargin κ (2 * x ^ (1 / 4 : ℝ)) r x η) ≤
      ENNReal.ofReal (C * x ^ β) := by
  classical
  let μ : ℝ := 2 * x ^ (1 / 4 : ℝ)
  have ha_lt_r : max (3 * u / 4) x < r := max_lt (by linarith) hxr
  obtain ⟨rseq, hrseq_lim, hrseq_spec⟩ := exists_generic_seq hNc ha_lt_r
  have hrseq_le : ∀ j, rseq j ≤ r := fun j => (hrseq_spec j).1.2.le
  have hrseq_gt : ∀ j, x < rseq j := fun j =>
    (le_max_right _ _).trans_lt (hrseq_spec j).1.1
  have hrseq_3u : ∀ j, 3 * u / 4 ≤ rseq j := fun j =>
    (le_max_left _ _).trans (hrseq_spec j).1.1.le
  have hrseq_notN : ∀ j, rseq j ∉ N := fun j => (hrseq_spec j).2
  have hbound_j : ∀ j, (π : Measure TripleSpace)
      (slowMargin κ μ (rseq j) x (η / 2)) ≤ ENNReal.ofReal (C * x ^ β) := by
    intro j
    exact hgeneric (rseq j) (η / 2) (hrseq_3u j) (hrseq_gt j) (by linarith)
      (hgood (rseq j) (hrseq_notN j))
  let Cset : Set TripleSpace :=
    {w | IsLimitCode w.1 w.2.1 w.2.2 ∧ w ∈ slowMargin κ μ r x η}
  have hC_le : (π : Measure TripleSpace) Cset ≤ ENNReal.ofReal (C * x ^ β) := by
    refine (measure_le_liminf_of_eventually_mem (μ := (π : Measure TripleSpace)) (A := Cset)
      (B := fun j => slowMargin κ μ (rseq j) x (η / 2)) ?_).trans ?_
    · rintro w ⟨hcode, hmargin⟩
      exact slowMargin_step4_mem _hu _hκ0 _hκ1 hx0 hx1 hxr hη hrseq_lim hrseq_le hrseq_gt
        hcode hmargin
    · rw [Filter.liminf_eq_iSup_iInf]
      refine iSup_le fun s => iSup_le fun hs => ?_
      have hs' : ∀ᶠ k in atTop, k ∈ s := hs
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hs'
      have hle : (⨅ k ∈ s, (π : Measure TripleSpace)
          (slowMargin κ μ (rseq k) x (η / 2))) ≤
          (π : Measure TripleSpace) (slowMargin κ μ (rseq N) x (η / 2)) := by
        refine (iInf_le (fun k : ℕ => ⨅ (_ : k ∈ s),
          (π : Measure TripleSpace) (slowMargin κ μ (rseq k) x (η / 2))) N).trans ?_
        exact iInf_le (fun _ : N ∈ s =>
          (π : Measure TripleSpace) (slowMargin κ μ (rseq N) x (η / 2))) (hN N le_rfl)
      exact hle.trans (hbound_j N)
  have hsub : slowMargin κ μ r x η ⊆ Cset ∪ {w : TripleSpace | ¬ IsLimitCode w.1 w.2.1 w.2.2} := by
    intro w hw
    by_cases h : IsLimitCode w.1 w.2.1 w.2.2
    · exact Or.inl ⟨h, hw⟩
    · exact Or.inr h
  have hnull : (π : Measure TripleSpace) {w : TripleSpace | ¬ IsLimitCode w.1 w.2.1 w.2.2} = 0 :=
    MeasureTheory.ae_iff.mp hπ.ae_isLimitCode
  calc (π : Measure TripleSpace) (slowMargin κ μ r x η)
      ≤ (π : Measure TripleSpace) (Cset ∪ {w : TripleSpace | ¬ IsLimitCode w.1 w.2.1 w.2.2}) :=
        measure_mono hsub
    _ ≤ (π : Measure TripleSpace) Cset +
        (π : Measure TripleSpace) {w : TripleSpace | ¬ IsLimitCode w.1 w.2.1 w.2.2} :=
        measure_union_le _ _
    _ = (π : Measure TripleSpace) Cset + 0 := by rw [hnull]
    _ = (π : Measure TripleSpace) Cset := add_zero _
    _ ≤ ENNReal.ofReal (C * x ^ β) := hC_le

private theorem exists_forall_measure_slowTriples_le_aux
    (hslow : ∃ β : ℝ, 0 < β ∧ β < 1 ∧
      ∀ u κ : ℝ, 0 < u → 0 < κ → κ < 1 →
        ∃ C : ℝ, 0 < C ∧
          ∀ x η : ℝ, 0 < x → x ≤ 1 → 0 < η → ∀ᶠ n in atTop,
            ∀ r ε : ℕ, u ≤ r * distanceScale n → 1 ≤ ε → ε ≤ r →
              ε * distanceScale n ≤ x →
              (uniformLaw (IncrementTreeWithEdges n) :
                  Measure (IncrementTreeWithEdges n))
                (slowTrees n r ε ⌈x ^ (1 / 4 : ℝ) / distanceScale n⌉₊ κ
                  (η / distanceScale n)) ≤
                ENNReal.ofReal (C * x ^ β))
    : ∃ β : ℝ, 0 < β ∧ β < 1 ∧
      ∀ u κ : ℝ, 0 < u → 0 < κ → κ < 1 →
        ∃ C : ℝ, 0 < C ∧
          ∀ π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)),
            IsScaledTripleLimit π → ∀ r x : ℝ, u ≤ r → 0 < x → x ≤ 1 → x < r →
              (π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)))
                (slowTriples κ (2 * x ^ (1 / 4 : ℝ)) r x) ≤
                ENNReal.ofReal (C * x ^ β) := by
  obtain ⟨β, hβ0, hβ1, hslowβ⟩ := hslow
  refine ⟨β, hβ0, hβ1, ?_⟩
  intro u κ hu hκ0 hκ1
  obtain ⟨C, hC0, hCbound⟩ := hslowβ (u / 2) κ (by linarith) hκ0 hκ1
  refine ⟨C, hC0, ?_⟩
  intro π hπ r x hur hx0 hx1 hxr
  let μ : ℝ := 2 * x ^ (1 / 4 : ℝ)
  obtain ⟨N, hNc, hgood⟩ := exists_countable_good_levels π x
  have hgeneric : ∀ r' η' : ℝ, 3 * u / 4 ≤ r' → x < r' → 0 < η' →
      (∀ᵐ w ∂(π : Measure TripleSpace),
        ContinuousAt (fun s => firstTimeLe w.2.1 s) r' ∧
        ContinuousAt (fun s => firstTimeLe w.2.1 s) (r' - x) ∧
        ContinuousAt (fun s => firstTimeLe w.2.1 s) (r' + x) ∧
        ContinuousAt (fun s => lastTimeLe w.2.1 s) r') →
      (π : Measure TripleSpace) (slowMargin κ (2 * x ^ (1 / 4 : ℝ)) r' x η') ≤
        ENNReal.ofReal (C * x ^ β) := by
    intro r' η' hr' hxr' hη' hgen
    exact measure_slowMargin_le_of_generic π hπ hu hκ0 hκ1 hx0 hx1 hxr' hr' hη' hβ0 hβ1 hC0 hgen
      (hCbound x (η' / 2) hx0 hx1 (by linarith))
  have hmargin : ∀ η' : ℝ, 0 < η' →
      (π : Measure TripleSpace) (slowMargin κ μ r x η') ≤ ENNReal.ofReal (C * x ^ β) := by
    intro η' hη'
    exact measure_slowMargin_le π hπ hu hκ0 hκ1 hx0 hx1 hxr hur hη' hβ0 hβ1 hC0 N hNc hgood hgeneric
  have hunion : slowTriples κ μ r x = ⋃ j : ℕ, slowMargin κ μ r x (1 / ((j : ℝ) + 1)) :=
    slowTriples_eq_iUnion_slowMargin κ μ r x
  have hmono : Monotone (fun j : ℕ => slowMargin κ μ r x (1 / ((j : ℝ) + 1))) := by
    intro i j hij
    apply slowMargin_anti
    apply one_div_le_one_div_of_le
    · positivity
    · have : (i : ℝ) + 1 ≤ (j : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hij 1
      linarith
  rw [hunion, hmono.measure_iUnion]
  refine iSup_le fun j => ?_
  exact hmargin (1 / ((j : ℝ) + 1)) (by positivity)

/-- **In the limits, with a large probability the distance to a far point decreases at full speed on
at least one side of a given point of the geodesic.** There is an exponent `β ∈ (0, 1)` such that
for all `u > 0` and `κ ∈ (0, 1)` there is a constant `C` such that, for all limit laws, all `r ≥ u`
and all `x ∈ (0, 1]` with `x < r`, the probability of `slowTriples κ (2 * x ^ (1 / 4)) r x` is at
most `C * x ^ β`. This set is the event that some time, far from the point of label `-r` of the
geodesic, is at a distance that decreases at full speed from this point towards neither of the
points of labels `-r + x` and `-r - x`. -/
theorem exists_forall_measure_slowTriples_le :
    ∃ β : ℝ, 0 < β ∧ β < 1 ∧
      ∀ u κ : ℝ, 0 < u → 0 < κ → κ < 1 →
        ∃ C : ℝ, 0 < C ∧
          ∀ π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)),
            IsScaledTripleLimit π → ∀ r x : ℝ, u ≤ r → 0 < x → x ≤ 1 → x < r →
              (π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)))
                (slowTriples κ (2 * x ^ (1 / 4 : ℝ)) r x) ≤
                ENNReal.ofReal (C * x ^ β) :=
  exists_forall_measure_slowTriples_le_aux exists_eventually_uniformLaw_slowTrees_le

end BrownianMap

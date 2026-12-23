/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Geodesics.Confluence
public import BrownianMap.Geodesics.LowBlockBoundary
public import BrownianMap.Limits.EventLimit
public import BrownianMap.Limits.LimitCode
public import BrownianMap.Limits.PositiveLimit
public import BrownianMap.Limits.RerootTriple
import all BrownianMap.Geodesics.LowBlockBoundary

/-!
# Uniform properties of low blocks

We transfer the properties of low blocks along rerooting, and derive uniform bounds on the
probability of failures of the confluence, of the avoidance of the line, and of the gap between
the boundaries, uniformly in the limit law of the rescaled contour, labels and distances of
uniform trees.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped unitInterval ENNReal
open BGW.ContinuumTrees.Coding

namespace BrownianMap

private abbrev TripleSpace := C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)
private abbrev Time4 := I × I × I × I
private abbrev Time3 := I × I × I
private abbrev Time2 := I × I

variable {e z : C(I, ℝ)} {D : C(I × I, ℝ)}
  {π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))}

/-- The time just before `u` when the root is shifted by `τ`. -/
private noncomputable def shiftBack (τ u : I) : I :=
  if h : (τ : ℝ) ≤ (u : ℝ) then
    ⟨(u : ℝ) - (τ : ℝ), by
      constructor
      · linarith [h, u.2.1]
      · linarith [u.2.2, τ.2.1]⟩
  else
    ⟨1 - (τ : ℝ) + (u : ℝ), by
      have h' : (u : ℝ) ≤ (τ : ℝ) := le_of_not_ge h
      constructor
      · linarith [u.2.1, τ.2.2]
      · linarith⟩

private lemma shiftBack_coe_of_le {τ u : I} (h : τ ≤ u) :
    ((shiftBack τ u : I) : ℝ) = (u : ℝ) - (τ : ℝ) := by
  have h' : (τ : ℝ) ≤ (u : ℝ) := h
  simp [shiftBack, h']

private lemma shiftBack_coe_of_not_le {τ u : I} (h : ¬ τ ≤ u) :
    ((shiftBack τ u : I) : ℝ) = 1 - (τ : ℝ) + (u : ℝ) := by
  have h' : ¬ (τ : ℝ) ≤ (u : ℝ) := fun hreal => h hreal
  simp [shiftBack, h']

private lemma circularShift_eq_coe_of_add_lt_one {τ r : I}
    (h : (τ : ℝ) + (r : ℝ) < 1) :
    ((circularShift τ r : I) : ℝ) = (τ : ℝ) + (r : ℝ) := by
  change Int.fract ((τ : ℝ) + (r : ℝ)) = (τ : ℝ) + (r : ℝ)
  exact Int.fract_eq_self.mpr ⟨add_nonneg τ.2.1 r.2.1, h⟩

private lemma circularShift_shiftBack_eq_coe_of_lt_one {τ u : I} (hτu : τ ≤ u)
    (hu : (u : ℝ) < 1) :
    ((circularShift τ (shiftBack τ u) : I) : ℝ) = (u : ℝ) := by
  have hsum : (τ : ℝ) + (shiftBack τ u : ℝ) = (u : ℝ) := by
    rw [shiftBack_coe_of_le hτu]
    ring
  change Int.fract ((τ : ℝ) + (shiftBack τ u : ℝ)) = (u : ℝ)
  rw [hsum]
  exact Int.fract_eq_self.mpr ⟨u.2.1, hu⟩

private lemma circularShift_shiftBack_eq_of_lt_one {τ u : I} (hτu : τ ≤ u)
    (hu : (u : ℝ) < 1) :
    circularShift τ (shiftBack τ u) = u := by
  apply Subtype.ext
  exact circularShift_shiftBack_eq_coe_of_lt_one hτu hu

private lemma circularShift_shiftBack_one {τ : I} :
    circularShift τ (shiftBack τ (1 : I)) = 0 := by
  have hsum : (τ : ℝ) + (shiftBack τ (1 : I) : ℝ) = 1 := by
    rw [shiftBack_coe_of_le (τ := τ) (u := (1 : I)) (le_top : τ ≤ (1 : I))]
    norm_num
  apply Subtype.ext
  change Int.fract ((τ : ℝ) + (shiftBack τ (1 : I) : ℝ)) = ((0 : I) : ℝ)
  rw [hsum]
  exact Int.fract_one

private lemma circularShift_shiftBack_of_not_le_eq {τ u : I} (h : ¬ τ ≤ u) :
    circularShift τ (shiftBack τ u) = u := by
  have huτ : u < τ := lt_of_not_ge h
  have huτ' : (u : ℝ) < (τ : ℝ) := huτ
  have hu1 : (u : ℝ) < 1 := lt_of_lt_of_le huτ' τ.2.2
  apply Subtype.ext
  change Int.fract ((τ : ℝ) + (shiftBack τ u : ℝ)) = (u : ℝ)
  rw [shiftBack_coe_of_not_le h]
  have hsum : (τ : ℝ) + (1 - (τ : ℝ) + (u : ℝ)) = (u : ℝ) + 1 := by ring
  rw [hsum, Int.fract_add_one]
  exact Int.fract_eq_self.mpr ⟨u.2.1, hu1⟩

private lemma IsLimitCode.codingDist_zero_one (h : IsLimitCode e z D) :
    codingDist e 0 1 = 0 := by
  have hcontour : e 0 = e 1 := h.contour_zero.trans h.contour_one.symm
  have hge : e 0 ≤ intervalMin e 0 1 := by
    apply le_intervalMin
    intro r hr
    rw [Set.uIcc_of_le (by exact zero_le_one)] at hr
    rcases eq_or_lt_of_le hr.1 with h0 | h0
    · rw [← h0, h.contour_zero]
    · by_cases h1 : r = 1
      · rw [h1, h.contour_one, h.contour_zero]
      · have hr0 : (0 : I) < r := h0
        have hr1 : r < (1 : I) := lt_of_le_of_ne r.2.2 h1
        have hpos := h.contour_pos r ⟨hr0, hr1⟩
        rw [h.contour_zero]
        exact hpos.le
  have hle : intervalMin e 0 1 ≤ e 0 := intervalMin_le_left e 0 1
  have hmin : intervalMin e 0 1 = e 0 := le_antisymm hle hge
  rw [codingDist, hmin, hcontour]
  ring

private lemma IsLimitCode.z_one (h : IsLimitCode e z D) : z 1 = 0 := by
  have hD : D (0, 1) = 0 := h.eq_zero_of_codingDist 0 1 h.codingDist_zero_one
  have hz : z 0 = z 1 := h.z_eq_of_dist_eq_zero hD
  rw [← hz, h.label_zero]

private lemma IsLimitCode.D_zero_one (h : IsLimitCode e z D) : D (0, 1) = 0 :=
  h.eq_zero_of_codingDist 0 1 h.codingDist_zero_one

private lemma IsLimitCode.D_one_eq_zero (h : IsLimitCode e z D) (t : I) :
    D (1, t) = D (0, t) := by
  have h01 : D (0, 1) = 0 := h.D_zero_one
  apply le_antisymm
  · have htri := h.isPseudoDist.triangle 1 0 t
    have hsym : D (1, 0) = 0 := by rw [h.isPseudoDist.symm 1 0, h01]
    linarith
  · have htri := h.isPseudoDist.triangle 0 1 t
    rw [h01] at htri
    linarith

private lemma IsLimitCode.D_zero_eq_one (h : IsLimitCode e z D) (t : I) :
    D (t, 1) = D (t, 0) := by
  rw [h.isPseudoDist.symm t 1, h.isPseudoDist.symm t 0, h.D_one_eq_zero]

private lemma z_circularShift_shiftBack (h : IsLimitCode e z D) (τ u : I) :
    z (circularShift τ (shiftBack τ u)) = z u := by
  by_cases hτu : τ ≤ u
  · by_cases hu : u = 1
    · subst hu
      rw [circularShift_shiftBack_one, h.label_zero, h.z_one]
    · have hu1 : (u : ℝ) < 1 :=
        lt_of_le_of_ne u.2.2 (fun h => hu (Subtype.ext h))
      rw [circularShift_shiftBack_eq_of_lt_one hτu hu1]
  · rw [circularShift_shiftBack_of_not_le_eq hτu]

private lemma D_circularShift_shiftBack_left (h : IsLimitCode e z D) (τ u v : I) :
    D (circularShift τ (shiftBack τ u), v) = D (u, v) := by
  by_cases hτu : τ ≤ u
  · by_cases hu : u = 1
    · subst hu
      rw [circularShift_shiftBack_one, h.D_one_eq_zero]
    · have hu1 : (u : ℝ) < 1 :=
        lt_of_le_of_ne u.2.2 (fun h => hu (Subtype.ext h))
      rw [circularShift_shiftBack_eq_of_lt_one hτu hu1]
  · rw [circularShift_shiftBack_of_not_le_eq hτu]

private lemma D_circularShift_shiftBack_right (h : IsLimitCode e z D) (τ u v : I) :
    D (v, circularShift τ (shiftBack τ u)) = D (v, u) := by
  rw [h.isPseudoDist.symm v, h.isPseudoDist.symm v u,
    D_circularShift_shiftBack_left h τ u v]

private lemma D_circularShift_shiftBack_both (h : IsLimitCode e z D) (τ u v : I) :
    D (circularShift τ (shiftBack τ u), circularShift τ (shiftBack τ v)) = D (u, v) := by
  rw [D_circularShift_shiftBack_left h τ u (circularShift τ (shiftBack τ v)),
    D_circularShift_shiftBack_right h τ v u]

private lemma circularShift_zero_eq (τ : I) :
    circularShift τ 0 = if τ = 1 then 0 else τ := by
  split_ifs with hτ
  · subst hτ
    apply Subtype.ext
    change Int.fract ((1 : ℝ) + 0) = (0 : ℝ)
    rw [add_zero]
    exact Int.fract_one
  · have hτ1 : (τ : ℝ) < 1 := by
      rw [lt_iff_le_and_ne]
      exact ⟨τ.2.2, fun h => hτ (Subtype.ext h)⟩
    apply Subtype.ext
    change Int.fract ((τ : ℝ) + 0) = (τ : ℝ)
    rw [add_zero]
    exact Int.fract_eq_self.mpr ⟨τ.2.1, hτ1⟩

private lemma D_circularShift_zero (h : IsLimitCode e z D) (τ v : I) :
    D (circularShift τ 0, v) = D (τ, v) := by
  rw [circularShift_zero_eq]
  split_ifs with hτ
  · subst hτ
    exact (h.D_one_eq_zero v).symm
  · rfl

private lemma z_circularShift_zero (h : IsLimitCode e z D) (τ : I) :
    z (circularShift τ 0) = z τ := by
  rw [circularShift_zero_eq]
  split_ifs with hτ
  · subst hτ
    rw [h.label_zero, h.z_one]
  · rfl

private lemma IsFirstHitFrom.shift_reroot (hL : IsLimitCode e z D) {X : TripleSpace}
    (τ : I)
    (hR : ∀ s t : I,
      (rerootTriple τ X).1 s = codingDist e τ (circularShift τ s) ∧
      (rerootTriple τ X).2.1 s = z (circularShift τ s) - z τ ∧
      (rerootTriple τ X).2.2 (s, t) = D (circularShift τ s, circularShift τ t))
    {u : I} (hfirst : IsFirstHitFrom z τ u) :
    IsFirstHitFrom (rerootTriple τ X).2.1 (0 : I) (shiftBack τ u) := by
  have hτu : τ ≤ u := hfirst.1
  have hu' : shiftBack τ u = (⟨(u : ℝ) - (τ : ℝ), by
      have h' : (τ : ℝ) ≤ (u : ℝ) := hτu
      constructor
      · linarith [h', u.2.1]
      · linarith [u.2.2, τ.2.1]⟩ : I) := by
    apply Subtype.ext
    rw [shiftBack_coe_of_le hτu]
  constructor
  · exact (shiftBack τ u).2.1
  · intro r hr
    by_cases hrx : r = shiftBack τ u
    · subst hrx
      rfl
    · have hrlt : r < shiftBack τ u := lt_of_le_of_ne hr.2 hrx
      have hsum_u : (τ : ℝ) + (shiftBack τ u : ℝ) = (u : ℝ) := by
        rw [shiftBack_coe_of_le hτu]
        ring
      have hτr : (τ : ℝ) + (r : ℝ) < 1 := by
        have hrr : (r : ℝ) < (shiftBack τ u : ℝ) := hrlt
        by_cases hu1 : u = (1 : I)
        · subst hu1
          norm_num at hsum_u
          linarith [hsum_u, hrr]
        · have hu_lt : (u : ℝ) < 1 := by
            rw [lt_iff_le_and_ne]
            exact ⟨u.2.2, fun h => hu1 (Subtype.ext h)⟩
          linarith [hsum_u, hrr, hu_lt]
      have hcirc_mem : circularShift τ r ∈ Icc τ u := by
        have hrval : ((circularShift τ r : I) : ℝ) = (τ : ℝ) + (r : ℝ) :=
          circularShift_eq_coe_of_add_lt_one hτr
        constructor
        · change (τ : ℝ) ≤ ((circularShift τ r : I) : ℝ)
          rw [hrval]
          linarith [r.2.1]
        · change ((circularShift τ r : I) : ℝ) ≤ (u : ℝ)
          rw [hrval]
          have hrr : (r : ℝ) < (shiftBack τ u : ℝ) := hrlt
          linarith [hsum_u, hrr]
      have hzle := hfirst.2 (circularShift τ r) hcirc_mem
      have hzu : z u = z (circularShift τ (shiftBack τ u)) :=
        (z_circularShift_shiftBack hL τ u).symm
      have h1 : (rerootTriple τ X).2.1 (shiftBack τ u) =
          z (circularShift τ (shiftBack τ u)) - z τ := (hR (shiftBack τ u) 0).2.1
      have h2 : (rerootTriple τ X).2.1 r =
          z (circularShift τ r) - z τ := (hR r 0).2.1
      rw [h1, h2, ← hzu]
      linarith

private abbrev rootUniqueAtZero (x : TripleSpace) : Prop :=
  ∀ s u : I, x.2.2 (0, s) = -x.2.1 s → (∀ r ≤ u, x.2.1 u ≤ x.2.1 r) →
    x.2.1 u = x.2.1 s → x.2.2 (s, u) = 0

private lemma D_eq_zero_of_shifted_root_uniqueness (hL : IsLimitCode e z D)
    {X : TripleSpace} (τ : I)
    (hR : ∀ s t : I,
      (rerootTriple τ X).1 s = codingDist e τ (circularShift τ s) ∧
      (rerootTriple τ X).2.1 s = z (circularShift τ s) - z τ ∧
      (rerootTriple τ X).2.2 (s, t) = D (circularShift τ s, circularShift τ t))
    (hU0' : rootUniqueAtZero (rerootTriple τ X))
    {s u : I} (hDs : D (τ, s) = z τ - z s)
    (hfirst : IsFirstHitFrom z τ u) (hzu : z u = z s) :
    D (s, u) = 0 := by
  let s' : I := shiftBack τ s
  let u' : I := shiftBack τ u
  have hD0 : (rerootTriple τ X).2.2 (0, s') = -(rerootTriple τ X).2.1 s' := by
    have hD' : (rerootTriple τ X).2.2 (0, s') =
        D (circularShift τ (0 : I), circularShift τ s') := (hR 0 s').2.2
    have hz' : (rerootTriple τ X).2.1 s' = z s - z τ := by
      dsimp [s']
      rw [(hR (shiftBack τ s) 0).2.1, z_circularShift_shiftBack hL τ s]
    rw [hD', hz', D_circularShift_zero hL τ (circularShift τ s'),
      D_circularShift_shiftBack_right hL τ s τ, hDs]
    ring
  have hfirst' : IsFirstHitFrom (rerootTriple τ X).2.1 (0 : I) u' := by
    dsimp [u']
    exact hfirst.shift_reroot hL τ hR
  have hz' : (rerootTriple τ X).2.1 u' = (rerootTriple τ X).2.1 s' := by
    dsimp [u', s']
    rw [(hR (shiftBack τ u) 0).2.1, (hR (shiftBack τ s) 0).2.1,
      z_circularShift_shiftBack hL τ u, z_circularShift_shiftBack hL τ s, hzu]
  have hfirst'_all : ∀ r ≤ u', (rerootTriple τ X).2.1 u' ≤
      (rerootTriple τ X).2.1 r := fun r hr => hfirst'.2 r ⟨r.2.1, hr⟩
  have hzero' := hU0' s' u' hD0 hfirst'_all hz'
  have hD' : (rerootTriple τ X).2.2 (s', u') =
      D (circularShift τ s', circularShift τ u') := (hR s' u').2.2
  rw [hD'] at hzero'
  have hback := D_circularShift_shiftBack_both hL τ s u
  simpa only [s', u'] using hback.symm.trans hzero'

private lemma ae_root_unique_at_tau (h : IsScaledTripleLimit π) (τ : I)
    (hroot : ∀ {π : ProbabilityMeasure TripleSpace} (_h : IsScaledTripleLimit π),
      ∀ᵐ x ∂(π : Measure TripleSpace), rootUniqueAtZero x) :
    ∀ᵐ x ∂(π : Measure TripleSpace),
      ∀ s u : I, x.2.2 (τ, s) = x.2.1 τ - x.2.1 s →
        IsFirstHitFrom x.2.1 τ u → x.2.1 u = x.2.1 s → x.2.2 (s, u) = 0 := by
  have hU0' : ∀ᵐ x ∂(π : Measure TripleSpace),
      rootUniqueAtZero (rerootTriple τ x) := by
    have hmap : (π : Measure TripleSpace).map (rerootTriple τ) =
        (π : Measure TripleSpace) := congrArg ProbabilityMeasure.toMeasure
      (h.map_rerootTriple τ)
    have hP : ∀ᵐ y ∂(π : Measure TripleSpace).map (rerootTriple τ),
        rootUniqueAtZero y := by
      rw [hmap]
      exact hroot h
    have hcont : Continuous (rerootTriple τ) :=
      continuous_rerootTriple.comp (continuous_const.prodMk continuous_id)
    exact ae_of_ae_map hcont.measurable.aemeasurable hP
  filter_upwards [h.ae_isLimitCode, h.ae_rerootTriple_apply, hU0'] with x hL hR hU
  intro s u hDs hfirst hzu
  exact D_eq_zero_of_shifted_root_uniqueness hL τ (fun s t => hR τ s t) hU hDs hfirst hzu

private lemma volumeBound_eventually {D : C(I × I, ℝ)} (hvol : ∃ C : ℝ, ∀ s : I, ∀ r : ℝ, 0 < r →
    volume.real {t : I | D (s, t) ≤ r} ≤ C * r ^ (7 / 2 : ℝ)) :
    ∀ s : I, ∃ C : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      volume.real {t : I | D (s, t) ≤ ε} ≤ C * ε ^ (7 / 2 : ℝ) := by
  obtain ⟨C, hC⟩ := hvol
  intro s
  refine ⟨C, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact hC s ε hε

private lemma measure_reroot_preimage_le (h : IsScaledTripleLimit π) (τ : I)
    (A : Set TripleSpace) :
    (π : Measure TripleSpace) (rerootTriple τ ⁻¹' A) ≤ (π : Measure TripleSpace) A := by
  have hmap : (π : Measure TripleSpace).map (rerootTriple τ) =
      (π : Measure TripleSpace) := congrArg ProbabilityMeasure.toMeasure
    (h.map_rerootTriple τ)
  have hcont : Continuous (rerootTriple τ) :=
    continuous_rerootTriple.comp (continuous_const.prodMk continuous_id)
  calc
    (π : Measure TripleSpace) (rerootTriple τ ⁻¹' A)
        ≤ (π : Measure TripleSpace).map (rerootTriple τ) A :=
          Measure.le_map_apply hcont.measurable.aemeasurable A
    _ = (π : Measure TripleSpace) A := by rw [hmap]

private lemma isFirstHitFrom_iff (z : C(I, ℝ)) (a s : I) :
    IsFirstHitFrom z a s ↔
      a ≤ s ∧ ∀ r : I, z s ≤ z (max a (min r s)) := by
  constructor
  · rintro ⟨has, h⟩
    refine ⟨has, fun r => h (max a (min r s)) ⟨le_max_left _ _, ?_⟩⟩
    exact max_le has (min_le_right _ _)
  · rintro ⟨has, h⟩
    refine ⟨has, fun r hr => ?_⟩
    have h' := h r
    rwa [min_eq_left hr.2, max_eq_right hr.1] at h'

private lemma isLineTime_iff (e : C(I, ℝ)) (b m v : I) :
    IsLineTime e b m v ↔
      b ≤ v ∧ v ≤ m ∧
        ((∀ r : I, e v ≤ e (max b (min r v))) ∨
          (∀ r : I, e v ≤ e (max v (min r m)))) := by
  constructor
  · rintro ⟨⟨hbv, hvm⟩, hside | hside⟩
    · refine ⟨hbv, hvm, Or.inl fun r => ?_⟩
      exact hside (max b (min r v)) ⟨le_max_left _ _, max_le hbv (min_le_right _ _)⟩
    · refine ⟨hbv, hvm, Or.inr fun r => ?_⟩
      exact hside (max v (min r m)) ⟨le_max_left _ _, max_le hvm (min_le_right _ _)⟩
  · rintro ⟨hbv, hvm, hside⟩
    refine ⟨⟨hbv, hvm⟩, ?_⟩
    rcases hside with hleft | hright
    · left
      intro r hr
      have h' := hleft r
      rwa [min_eq_left hr.2, max_eq_right hr.1] at h'
    · right
      intro r hr
      have h' := hright r
      rwa [min_eq_left hr.2, max_eq_right hr.1] at h'

private lemma isClosed_setOf_isFirstHitFrom :
    IsClosed {p : C(I, ℝ) × I × I | IsFirstHitFrom p.1 p.2.1 p.2.2} := by
  have hset : {p : C(I, ℝ) × I × I | IsFirstHitFrom p.1 p.2.1 p.2.2} =
      {p | p.2.1 ≤ p.2.2 ∧
        ∀ r : I, p.1 p.2.2 ≤ p.1 (max p.2.1 (min r p.2.2))} := by
    ext p
    exact isFirstHitFrom_iff _ _ _
  rw [hset]
  have h1 : IsClosed {p : C(I, ℝ) × I × I | p.2.1 ≤ p.2.2} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have h2 : IsClosed {p : C(I, ℝ) × I × I |
      ∀ r : I, p.1 p.2.2 ≤ p.1 (max p.2.1 (min r p.2.2))} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun r => isClosed_le (by fun_prop) (by fun_prop)
  simp only [Set.ofPred_and]
  exact h1.inter h2

private lemma isClosed_setOf_isLineTime :
    IsClosed {p : C(I, ℝ) × I × I × I |
      IsLineTime p.1 p.2.1 p.2.2.1 p.2.2.2} := by
  have hset : {p : C(I, ℝ) × I × I × I |
      IsLineTime p.1 p.2.1 p.2.2.1 p.2.2.2} =
      {p | p.2.1 ≤ p.2.2.2 ∧ p.2.2.2 ≤ p.2.2.1 ∧
        ((∀ r : I, p.1 p.2.2.2 ≤ p.1 (max p.2.1 (min r p.2.2.2))) ∨
          (∀ r : I, p.1 p.2.2.2 ≤ p.1 (max p.2.2.2 (min r p.2.2.1))))} := by
    ext p
    exact isLineTime_iff _ _ _ _
  rw [hset]
  have h1 : IsClosed {p : C(I, ℝ) × I × I × I | p.2.1 ≤ p.2.2.2} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have h2 : IsClosed {p : C(I, ℝ) × I × I × I | p.2.2.2 ≤ p.2.2.1} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have h3 : IsClosed {p : C(I, ℝ) × I × I × I |
      (∀ r : I, p.1 p.2.2.2 ≤ p.1 (max p.2.1 (min r p.2.2.2))) ∨
        (∀ r : I, p.1 p.2.2.2 ≤ p.1 (max p.2.2.2 (min r p.2.2.1)))} := by
    have hleft : IsClosed {p : C(I, ℝ) × I × I × I |
        ∀ r : I, p.1 p.2.2.2 ≤ p.1 (max p.2.1 (min r p.2.2.2))} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun r => isClosed_le (by fun_prop) (by fun_prop)
    have hright : IsClosed {p : C(I, ℝ) × I × I × I |
        ∀ r : I, p.1 p.2.2.2 ≤ p.1 (max p.2.2.2 (min r p.2.2.1))} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun r => isClosed_le (by fun_prop) (by fun_prop)
    simp only [Set.ofPred_or]
    exact hleft.union hright
  simp only [Set.ofPred_and]
  exact h1.inter (h2.inter h3)

private def lowBlockLineWitness (τ : I) (lam q h r : ℝ) :
    Set (TripleSpace × Time4 × Time3) :=
  {p | IsLowBlock τ lam p.1.1 p.1.2.1
      p.2.1.1 p.2.1.2.1 p.2.1.2.2.1 p.2.1.2.2.2 ∧
    p.1.2.2 (p.2.2.1, p.2.1.2.2.1) ≤ r ∧
    ((p.2.2.2.1 ∈ Icc p.2.1.1 p.2.1.2.1 ∧
        IsFirstHitFrom p.1.2.1 p.2.1.1 p.2.2.2.1) ∨
      (p.2.2.2.1 ∈ Icc p.2.1.2.1 p.2.1.2.2.2 ∧
        IsFirstHitFrom p.1.2.1 p.2.1.2.1 p.2.2.2.1)) ∧
    p.1.2.1 p.2.1.2.2.1 + q ≤ p.1.2.1 p.2.2.2.1 ∧
    p.1.2.1 p.2.2.2.1 ≤ p.1.2.1 p.2.1.2.2.1 + h ∧
    IsLineTime p.1.1 p.2.1.2.1 p.2.1.2.2.2 p.2.2.2.2 ∧
    p.1.2.2 (p.2.2.1, p.2.2.2.2) + p.1.2.2 (p.2.2.2.2, p.2.2.2.1) ≤
      p.1.2.2 (p.2.2.1, p.2.2.2.1)}

private lemma isClosed_lowBlockLineWitness (τ : I) (lam q h r : ℝ) :
    IsClosed (lowBlockLineWitness τ lam q h r) := by
  unfold lowBlockLineWitness
  have hblock : IsClosed {p : TripleSpace × Time4 × Time3 |
      IsLowBlock τ lam p.1.1 p.1.2.1
        p.2.1.1 p.2.1.2.1 p.2.1.2.2.1 p.2.1.2.2.2} := by
    let f : TripleSpace × Time4 × Time3 → (C(I, ℝ) × C(I, ℝ)) × Time4 :=
      fun p => ((p.1.1, p.1.2.1), p.2.1)
    have hf : Continuous f := by fun_prop
    exact (isClosed_setOf_isLowBlock τ lam).preimage hf
  have hD : IsClosed {p : TripleSpace × Time4 × Time3 |
      p.1.2.2 (p.2.2.1, p.2.1.2.2.1) ≤ r} :=
    isClosed_le (by fun_prop) continuous_const
  have hleft : IsClosed {p : TripleSpace × Time4 × Time3 |
      p.2.2.2.1 ∈ Icc p.2.1.1 p.2.1.2.1 ∧
        IsFirstHitFrom p.1.2.1 p.2.1.1 p.2.2.2.1} := by
    have hm : IsClosed {p : TripleSpace × Time4 × Time3 |
        p.2.2.2.1 ∈ Icc p.2.1.1 p.2.1.2.1} := by
      have hset : {p : TripleSpace × Time4 × Time3 |
          p.2.2.2.1 ∈ Icc p.2.1.1 p.2.1.2.1} =
          {p | p.2.1.1 ≤ p.2.2.2.1 ∧ p.2.2.2.1 ≤ p.2.1.2.1} := by
        ext p; simp [Set.mem_Icc]
      rw [hset]
      exact (isClosed_le (by fun_prop) (by fun_prop)).inter
        (isClosed_le (by fun_prop) (by fun_prop))
    have hfh : IsClosed {p : TripleSpace × Time4 × Time3 |
        IsFirstHitFrom p.1.2.1 p.2.1.1 p.2.2.2.1} := by
      let f : TripleSpace × Time4 × Time3 → C(I, ℝ) × I × I :=
        fun p => (p.1.2.1, p.2.1.1, p.2.2.2.1)
      have hf : Continuous f := by fun_prop
      exact isClosed_setOf_isFirstHitFrom.preimage hf
    simp only [Set.ofPred_and]
    exact hm.inter hfh
  have hright : IsClosed {p : TripleSpace × Time4 × Time3 |
      p.2.2.2.1 ∈ Icc p.2.1.2.1 p.2.1.2.2.2 ∧
        IsFirstHitFrom p.1.2.1 p.2.1.2.1 p.2.2.2.1} := by
    have hm : IsClosed {p : TripleSpace × Time4 × Time3 |
        p.2.2.2.1 ∈ Icc p.2.1.2.1 p.2.1.2.2.2} := by
      have hset : {p : TripleSpace × Time4 × Time3 |
          p.2.2.2.1 ∈ Icc p.2.1.2.1 p.2.1.2.2.2} =
          {p | p.2.1.2.1 ≤ p.2.2.2.1 ∧ p.2.2.2.1 ≤ p.2.1.2.2.2} := by
        ext p; simp [Set.mem_Icc]
      rw [hset]
      exact (isClosed_le (by fun_prop) (by fun_prop)).inter
        (isClosed_le (by fun_prop) (by fun_prop))
    have hfh : IsClosed {p : TripleSpace × Time4 × Time3 |
        IsFirstHitFrom p.1.2.1 p.2.1.2.1 p.2.2.2.1} := by
      let f : TripleSpace × Time4 × Time3 → C(I, ℝ) × I × I :=
        fun p => (p.1.2.1, p.2.1.2.1, p.2.2.2.1)
      have hf : Continuous f := by fun_prop
      exact isClosed_setOf_isFirstHitFrom.preimage hf
    simp only [Set.ofPred_and]
    exact hm.inter hfh
  have hside : IsClosed {p : TripleSpace × Time4 × Time3 |
      (p.2.2.2.1 ∈ Icc p.2.1.1 p.2.1.2.1 ∧
        IsFirstHitFrom p.1.2.1 p.2.1.1 p.2.2.2.1) ∨
      (p.2.2.2.1 ∈ Icc p.2.1.2.1 p.2.1.2.2.2 ∧
        IsFirstHitFrom p.1.2.1 p.2.1.2.1 p.2.2.2.1)} := by
    simp only [Set.ofPred_or]
    exact hleft.union hright
  have hq1 : IsClosed {p : TripleSpace × Time4 × Time3 |
      p.1.2.1 p.2.1.2.2.1 + q ≤ p.1.2.1 p.2.2.2.1} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have hq2 : IsClosed {p : TripleSpace × Time4 × Time3 |
      p.1.2.1 p.2.2.2.1 ≤ p.1.2.1 p.2.1.2.2.1 + h} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have hline : IsClosed {p : TripleSpace × Time4 × Time3 |
      IsLineTime p.1.1 p.2.1.2.1 p.2.1.2.2.2 p.2.2.2.2} := by
    let f : TripleSpace × Time4 × Time3 → C(I, ℝ) × I × I × I :=
      fun p => (p.1.1, p.2.1.2.1, p.2.1.2.2.2, p.2.2.2.2)
    have hf : Continuous f := by fun_prop
    exact isClosed_setOf_isLineTime.preimage hf
  have hineq : IsClosed {p : TripleSpace × Time4 × Time3 |
      p.1.2.2 (p.2.2.1, p.2.2.2.2) + p.1.2.2 (p.2.2.2.2, p.2.2.2.1) ≤
        p.1.2.2 (p.2.2.1, p.2.2.2.1)} :=
    isClosed_le (by fun_prop) (by fun_prop)
  simp only [Set.ofPred_and]
  exact hblock.inter (hD.inter (hside.inter (hq1.inter (hq2.inter (hline.inter hineq)))))

private def lowBlockGapWitness (τ : I) (lam η h r : ℝ) :
    Set (TripleSpace × Time4 × Time2) :=
  {p | IsLowBlock τ lam p.1.1 p.1.2.1
      p.2.1.1 p.2.1.2.1 p.2.1.2.2.1 p.2.1.2.2.2 ∧
    IsFirstHitFrom p.1.2.1 p.2.1.1 p.2.2.1 ∧
    IsFirstHitFrom p.1.2.1 p.2.1.2.1 p.2.2.2 ∧
    p.2.2.1 ∈ Icc p.2.1.1 p.2.1.2.1 ∧
    p.2.2.2 ∈ Icc p.2.1.2.1 p.2.1.2.2.2 ∧
    p.1.2.1 p.2.2.1 ≤ p.1.2.1 p.2.1.2.2.1 + h ∧
    p.1.2.1 p.2.2.2 ≤ p.1.2.1 p.2.1.2.2.1 + h ∧
    ((p.1.2.1 p.2.1.2.2.1 + η ≤ p.1.2.1 p.2.2.2 ∧
        p.1.2.1 p.2.2.2 + p.1.2.2 (p.2.2.1, p.2.2.2) ≤
          p.1.2.1 p.2.2.1 + r) ∨
      (p.1.2.1 p.2.1.2.2.1 + η ≤ p.1.2.1 p.2.2.1 ∧
        p.1.2.1 p.2.2.1 + p.1.2.2 (p.2.2.1, p.2.2.2) ≤
          p.1.2.1 p.2.2.2 + r))}

private lemma isClosed_lowBlockGapWitness (τ : I) (lam η h r : ℝ) :
    IsClosed (lowBlockGapWitness τ lam η h r) := by
  unfold lowBlockGapWitness
  have hblock : IsClosed {p : TripleSpace × Time4 × Time2 |
      IsLowBlock τ lam p.1.1 p.1.2.1
        p.2.1.1 p.2.1.2.1 p.2.1.2.2.1 p.2.1.2.2.2} := by
    let f : TripleSpace × Time4 × Time2 → (C(I, ℝ) × C(I, ℝ)) × Time4 :=
      fun p => ((p.1.1, p.1.2.1), p.2.1)
    have hf : Continuous f := by fun_prop
    exact (isClosed_setOf_isLowBlock τ lam).preimage hf
  have hfh1 : IsClosed {p : TripleSpace × Time4 × Time2 |
      IsFirstHitFrom p.1.2.1 p.2.1.1 p.2.2.1} := by
    let f : TripleSpace × Time4 × Time2 → C(I, ℝ) × I × I :=
      fun p => (p.1.2.1, p.2.1.1, p.2.2.1)
    have hf : Continuous f := by fun_prop
    exact isClosed_setOf_isFirstHitFrom.preimage hf
  have hfh2 : IsClosed {p : TripleSpace × Time4 × Time2 |
      IsFirstHitFrom p.1.2.1 p.2.1.2.1 p.2.2.2} := by
    let f : TripleSpace × Time4 × Time2 → C(I, ℝ) × I × I :=
      fun p => (p.1.2.1, p.2.1.2.1, p.2.2.2)
    have hf : Continuous f := by fun_prop
    exact isClosed_setOf_isFirstHitFrom.preimage hf
  have hm1 : IsClosed {p : TripleSpace × Time4 × Time2 |
      p.2.2.1 ∈ Icc p.2.1.1 p.2.1.2.1} := by
    have hset : {p : TripleSpace × Time4 × Time2 |
        p.2.2.1 ∈ Icc p.2.1.1 p.2.1.2.1} =
        {p | p.2.1.1 ≤ p.2.2.1 ∧ p.2.2.1 ≤ p.2.1.2.1} := by
      ext p; simp [Set.mem_Icc]
    rw [hset]
    exact (isClosed_le (by fun_prop) (by fun_prop)).inter
      (isClosed_le (by fun_prop) (by fun_prop))
  have hm2 : IsClosed {p : TripleSpace × Time4 × Time2 |
      p.2.2.2 ∈ Icc p.2.1.2.1 p.2.1.2.2.2} := by
    have hset : {p : TripleSpace × Time4 × Time2 |
        p.2.2.2 ∈ Icc p.2.1.2.1 p.2.1.2.2.2} =
        {p | p.2.1.2.1 ≤ p.2.2.2 ∧ p.2.2.2 ≤ p.2.1.2.2.2} := by
      ext p; simp [Set.mem_Icc]
    rw [hset]
    exact (isClosed_le (by fun_prop) (by fun_prop)).inter
      (isClosed_le (by fun_prop) (by fun_prop))
  have hl1 : IsClosed {p : TripleSpace × Time4 × Time2 |
      p.1.2.1 p.2.2.1 ≤ p.1.2.1 p.2.1.2.2.1 + h} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have hl2 : IsClosed {p : TripleSpace × Time4 × Time2 |
      p.1.2.1 p.2.2.2 ≤ p.1.2.1 p.2.1.2.2.1 + h} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have hcase1 : IsClosed {p : TripleSpace × Time4 × Time2 |
      p.1.2.1 p.2.1.2.2.1 + η ≤ p.1.2.1 p.2.2.2 ∧
        p.1.2.1 p.2.2.2 + p.1.2.2 (p.2.2.1, p.2.2.2) ≤
          p.1.2.1 p.2.2.1 + r} := by
    simp only [Set.ofPred_and]
    exact (isClosed_le (by fun_prop) (by fun_prop)).inter
      (isClosed_le (by fun_prop) (by fun_prop))
  have hcase2 : IsClosed {p : TripleSpace × Time4 × Time2 |
      p.1.2.1 p.2.1.2.2.1 + η ≤ p.1.2.1 p.2.2.1 ∧
        p.1.2.1 p.2.2.1 + p.1.2.2 (p.2.2.1, p.2.2.2) ≤
          p.1.2.1 p.2.2.2 + r} := by
    simp only [Set.ofPred_and]
    exact (isClosed_le (by fun_prop) (by fun_prop)).inter
      (isClosed_le (by fun_prop) (by fun_prop))
  have hcases : IsClosed {p : TripleSpace × Time4 × Time2 |
      ((p.1.2.1 p.2.1.2.2.1 + η ≤ p.1.2.1 p.2.2.2 ∧
        p.1.2.1 p.2.2.2 + p.1.2.2 (p.2.2.1, p.2.2.2) ≤
          p.1.2.1 p.2.2.1 + r) ∨
      (p.1.2.1 p.2.1.2.2.1 + η ≤ p.1.2.1 p.2.2.1 ∧
        p.1.2.1 p.2.2.1 + p.1.2.2 (p.2.2.1, p.2.2.2) ≤
          p.1.2.1 p.2.2.2 + r))} := by
    simp only [Set.ofPred_or]
    exact hcase1.union hcase2
  simp only [Set.ofPred_and]
  exact hblock.inter (hfh1.inter (hfh2.inter (hm1.inter (hm2.inter
    (hl1.inter (hl2.inter hcases))))))

private lemma isClosed_lowBlockLineFailures (τ : I) (lam q h r : ℝ) :
    IsClosed (lowBlockLineFailures τ lam q h r) := by
  have hset : lowBlockLineFailures τ lam q h r =
      Prod.fst '' lowBlockLineWitness τ lam q h r := by
    ext x
    constructor
    · rintro ⟨a, b, o, m, hb, y, s, v, hyo, hside, hqs, hst, hline, hineq⟩
      refine ⟨(x, ((a, b, o, m), (y, s, v))), ?_, rfl⟩
      simp only [lowBlockLineWitness, Set.mem_ofPred_eq]
      exact ⟨hb, hyo, hside, hqs, hst, hline, hineq⟩
    · rintro ⟨p, hp, rfl⟩
      simp only [lowBlockLineWitness, Set.mem_ofPred_eq] at hp
      rcases hp with ⟨hb, hyo, hside, hqs, hst, hline, hineq⟩
      exact ⟨p.2.1.1, p.2.1.2.1, p.2.1.2.2.1, p.2.1.2.2.2, hb,
        p.2.2.1, p.2.2.2.1, p.2.2.2.2, hyo, hside, hqs, hst, hline, hineq⟩
  rw [hset]
  exact isClosedMap_fst_of_compactSpace _ (isClosed_lowBlockLineWitness τ lam q h r)

private lemma isClosed_lowBlockGapFailures (τ : I) (lam η h r : ℝ) :
    IsClosed (lowBlockGapFailures τ lam η h r) := by
  have hset : lowBlockGapFailures τ lam η h r =
      Prod.fst '' lowBlockGapWitness τ lam η h r := by
    ext x
    constructor
    · rintro ⟨a, b, o, m, hb, s, hs, t, ht, hf1, hf2, hsl, htl, hcases⟩
      refine ⟨(x, ((a, b, o, m), (s, t))), ?_, rfl⟩
      simp only [lowBlockGapWitness, Set.mem_ofPred_eq]
      exact ⟨hb, hf1, hf2, hs, ht, hsl, htl, hcases⟩
    · rintro ⟨p, hp, rfl⟩
      simp only [lowBlockGapWitness, Set.mem_ofPred_eq] at hp
      rcases hp with ⟨hb, hf1, hf2, hs, ht, hsl, htl, hcases⟩
      exact ⟨p.2.1.1, p.2.1.2.1, p.2.1.2.2.1, p.2.1.2.2.2, hb,
        p.2.2.1, hs, p.2.2.2, ht, hf1, hf2, hsl, htl, hcases⟩
  rw [hset]
  exact isClosedMap_fst_of_compactSpace _ (isClosed_lowBlockGapWitness τ lam η h r)

private lemma lowBlockLineWitness_mono {τ : I} {lam q h r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    lowBlockLineWitness τ lam q h r₁ ⊆ lowBlockLineWitness τ lam q h r₂ := by
  intro p hp
  simp only [lowBlockLineWitness, Set.mem_ofPred_eq] at hp ⊢
  rcases hp with ⟨hb, hbound, hside, hqs, hst, hline, hineq⟩
  exact ⟨hb, hbound.trans hr, hside, hqs, hst, hline, hineq⟩

private lemma lowBlockGapWitness_mono {τ : I} {lam η h r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    lowBlockGapWitness τ lam η h r₁ ⊆ lowBlockGapWitness τ lam η h r₂ := by
  intro p hp
  simp only [lowBlockGapWitness, Set.mem_ofPred_eq] at hp ⊢
  rcases hp with ⟨hb, hf1, hf2, hs, ht, hsl, htl, hcases⟩
  refine ⟨hb, hf1, hf2, hs, ht, hsl, htl, ?_⟩
  rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, h2.trans (by linarith)⟩
  · exact Or.inr ⟨h1, h2.trans (by linarith)⟩

private lemma le_zero_of_forall_pos_le {a : ℝ} (h : ∀ ε : ℝ, 0 < ε → a ≤ ε) : a ≤ 0 := by
  by_contra hnot
  have hpos : 0 < a := lt_of_not_ge hnot
  have hle := h (a / 2) (by positivity)
  linarith

private lemma or_le_of_forall_pos_or_le_add {a b x y : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → a ≤ x + ε ∨ b ≤ y + ε) : a ≤ x ∨ b ≤ y := by
  by_contra hnot
  push Not at hnot
  have hδ : 0 < min (a - x) (b - y) := lt_min (by linarith) (by linarith)
  rcases h (min (a - x) (b - y) / 2) (by positivity) with h1 | h2
  · have hleft := min_le_left (a - x) (b - y)
    linarith
  · have hright := min_le_right (a - x) (b - y)
    linarith

private lemma gap_or_limit {zo zs zt D η : ℝ}
    (h : ∀ ε : ℝ, 0 < ε →
      (zo + η ≤ zt ∧ zt + D ≤ zs + ε) ∨
        (zo + η ≤ zs ∧ zs + D ≤ zt + ε)) :
    (zo + η ≤ zt ∧ zt + D ≤ zs) ∨ (zo + η ≤ zs ∧ zs + D ≤ zt) := by
  by_cases hlt : zo + η ≤ zt
  · by_cases hls : zo + η ≤ zs
    · have hbound : ∀ ε : ℝ, 0 < ε →
          zt + D ≤ zs + ε ∨ zs + D ≤ zt + ε := by
        intro ε hε
        rcases h ε hε with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact Or.inl h2
        · exact Or.inr h2
      rcases or_le_of_forall_pos_or_le_add hbound with h1 | h2
      · exact Or.inl ⟨hlt, h1⟩
      · exact Or.inr ⟨hls, h2⟩
    · left
      refine ⟨hlt, le_of_forall_pos_le_add fun ε hε => ?_⟩
      rcases h ε hε with ⟨_, h2⟩ | ⟨hls', _⟩
      · exact h2
      · exact absurd hls' hls
  · right
    have hls : zo + η ≤ zs := by
      rcases h 1 one_pos with ⟨hlt', _⟩ | hright
      · exact absurd hlt' hlt
      · exact hright.1
    refine ⟨hls, le_of_forall_pos_le_add fun ε hε => ?_⟩
    rcases h ε hε with ⟨hlt', _⟩ | ⟨_, h2⟩
    · exact absurd hlt' hlt
    · exact h2

private lemma exists_lineWitness_of_mem_iInter (τ : I) {lam q h : ℝ} {x : TripleSpace}
    (hx : x ∈ ⋂ k : ℕ, lowBlockLineFailures τ lam q h (1 / ((k : ℝ) + 1))) :
    ∃ p : Time4 × Time3, (x, p) ∈ lowBlockLineWitness τ lam q h 0 := by
  have hex : ∀ k : ℕ, ∃ p : Time4 × Time3,
      (x, p) ∈ lowBlockLineWitness τ lam q h (1 / ((k : ℝ) + 1)) := by
    intro k
    have hxk : x ∈ lowBlockLineFailures τ lam q h (1 / ((k : ℝ) + 1)) :=
      Set.mem_iInter.mp hx k
    rcases hxk with ⟨a, b, o, m, hb, y, s, v, hyo, hside, hqs, hst, hline, hineq⟩
    refine ⟨((a, b, o, m), (y, s, v)), ?_⟩
    simp only [lowBlockLineWitness, Set.mem_ofPred_eq]
    exact ⟨hb, hyo, hside, hqs, hst, hline, hineq⟩
  choose p hp using hex
  obtain ⟨p0, φ, hφmono, hφlim⟩ := CompactSpace.tendsto_subseq p
  have hpairlim : Tendsto (fun j => (x, p (φ j))) atTop (𝓝 (x, p0)) := by
    simpa only [Function.comp_def, nhds_prod_eq] using tendsto_const_nhds.prodMk hφlim
  have hrlim : Tendsto (fun j : ℕ => 1 / (((φ j : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφmono.tendsto_atTop
  have hDle : ∀ ε : ℝ, 0 < ε → x.2.2 (p0.2.1, p0.1.2.2.1) ≤ ε := by
    intro ε hε
    have hεev : ∀ᶠ j : ℕ in atTop, 1 / (((φ j : ℕ) : ℝ) + 1) < ε :=
      hrlim.eventually (Iio_mem_nhds hε)
    have hmem : ∀ᶠ j : ℕ in atTop,
        (x, p (φ j)) ∈ lowBlockLineWitness τ lam q h ε := by
      filter_upwards [hεev] with j hj
      exact lowBlockLineWitness_mono hj.le (hp (φ j))
    have hclosed : (x, p0) ∈ lowBlockLineWitness τ lam q h ε :=
      (isClosed_lowBlockLineWitness τ lam q h ε).mem_of_tendsto hpairlim hmem
    simp only [lowBlockLineWitness, Set.mem_ofPred_eq] at hclosed
    exact hclosed.2.1
  have hD0 : x.2.2 (p0.2.1, p0.1.2.2.1) ≤ 0 := le_zero_of_forall_pos_le hDle
  have hclosed1 : (x, p0) ∈ lowBlockLineWitness τ lam q h 1 := by
    simp only [lowBlockLineWitness, Set.mem_ofPred_eq]
    -- use hmem1 via closedness at epsilon 1
    have hεev : ∀ᶠ j : ℕ in atTop, 1 / (((φ j : ℕ) : ℝ) + 1) < 1 :=
      hrlim.eventually (Iio_mem_nhds one_pos)
    have hmem : ∀ᶠ j : ℕ in atTop,
        (x, p (φ j)) ∈ lowBlockLineWitness τ lam q h 1 := by
      filter_upwards [hεev] with j hj
      exact lowBlockLineWitness_mono hj.le (hp (φ j))
    exact (isClosed_lowBlockLineWitness τ lam q h 1).mem_of_tendsto hpairlim hmem
  simp only [lowBlockLineWitness, Set.mem_ofPred_eq] at hclosed1
  rcases hclosed1 with ⟨hb, _, hside, hqs, hst, hline, hineq⟩
  refine ⟨p0, ?_⟩
  simp only [lowBlockLineWitness, Set.mem_ofPred_eq]
  exact ⟨hb, hD0, hside, hqs, hst, hline, hineq⟩

private lemma exists_gapWitness_of_mem_iInter (τ : I) {lam η h : ℝ} {x : TripleSpace}
    (hx : x ∈ ⋂ k : ℕ, lowBlockGapFailures τ lam η h (1 / ((k : ℝ) + 1))) :
    ∃ p : Time4 × Time2, (x, p) ∈ lowBlockGapWitness τ lam η h 0 := by
  have hex : ∀ k : ℕ, ∃ p : Time4 × Time2,
      (x, p) ∈ lowBlockGapWitness τ lam η h (1 / ((k : ℝ) + 1)) := by
    intro k
    have hxk : x ∈ lowBlockGapFailures τ lam η h (1 / ((k : ℝ) + 1)) :=
      Set.mem_iInter.mp hx k
    rcases hxk with ⟨a, b, o, m, hb, s, hs, t, ht, hf1, hf2, hsl, htl, hcases⟩
    refine ⟨((a, b, o, m), (s, t)), ?_⟩
    simp only [lowBlockGapWitness, Set.mem_ofPred_eq]
    exact ⟨hb, hf1, hf2, hs, ht, hsl, htl, hcases⟩
  choose p hp using hex
  obtain ⟨p0, φ, hφmono, hφlim⟩ := CompactSpace.tendsto_subseq p
  have hpairlim : Tendsto (fun j => (x, p (φ j))) atTop (𝓝 (x, p0)) := by
    simpa only [Function.comp_def, nhds_prod_eq] using tendsto_const_nhds.prodMk hφlim
  have hrlim : Tendsto (fun j : ℕ => 1 / (((φ j : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφmono.tendsto_atTop
  have hmemε : ∀ ε : ℝ, 0 < ε →
      (x, p0) ∈ lowBlockGapWitness τ lam η h ε := by
    intro ε hε
    have hεev : ∀ᶠ j : ℕ in atTop, 1 / (((φ j : ℕ) : ℝ) + 1) < ε :=
      hrlim.eventually (Iio_mem_nhds hε)
    have hmem : ∀ᶠ j : ℕ in atTop,
        (x, p (φ j)) ∈ lowBlockGapWitness τ lam η h ε := by
      filter_upwards [hεev] with j hj
      exact lowBlockGapWitness_mono hj.le (hp (φ j))
    exact (isClosed_lowBlockGapWitness τ lam η h ε).mem_of_tendsto hpairlim hmem
  have hbase : (x, p0) ∈ lowBlockGapWitness τ lam η h 1 := hmemε 1 one_pos
  simp only [lowBlockGapWitness, Set.mem_ofPred_eq] at hbase
  rcases hbase with ⟨hb, hf1, hf2, hs, ht, hsl, htl, hcases1⟩
  have hcases0 : (x.2.1 p0.1.2.2.1 + η ≤ x.2.1 p0.2.2 ∧
        x.2.1 p0.2.2 + x.2.2 (p0.2.1, p0.2.2) ≤ x.2.1 p0.2.1) ∨
      (x.2.1 p0.1.2.2.1 + η ≤ x.2.1 p0.2.1 ∧
        x.2.1 p0.2.1 + x.2.2 (p0.2.1, p0.2.2) ≤ x.2.1 p0.2.2) := by
    apply gap_or_limit
    intro ε hε
    have hm := hmemε ε hε
    simp only [lowBlockGapWitness, Set.mem_ofPred_eq] at hm
    rcases hm with ⟨_, _, _, _, _, _, _, hcasesε⟩
    exact hcasesε
  refine ⟨p0, ?_⟩
  simp only [lowBlockGapWitness, Set.mem_ofPred_eq]
  exact ⟨hb, hf1, hf2, hs, ht, hsl, htl, by simpa using hcases0⟩

private lemma rootUniqueAtZero.to_firstHit {x : TripleSpace} (h : rootUniqueAtZero x) :
    ∀ s u : I, x.2.2 (0, s) = -x.2.1 s → IsFirstHitFrom x.2.1 0 u →
      x.2.1 u = x.2.1 s → x.2.2 (s, u) = 0 := by
  intro s u hDs hfirst hzu
  exact h s u hDs (fun r hr => hfirst.2 r ⟨r.2.1, hr⟩) hzu

private lemma not_mem_iInter_lowBlockLineFailures {τ : I} {lam q h : ℝ} {x : TripleSpace}
    (hL : IsLimitCode x.1 x.2.1 x.2.2)
    (hV : ∀ s : I, ∃ C : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      volume.real {t : I | x.2.2 (s, t) ≤ ε} ≤ C * ε ^ (7 / 2 : ℝ))
    (hU0 : rootUniqueAtZero x)
    (hUτ : ∀ s u : I, x.2.2 (τ, s) = x.2.1 τ - x.2.1 s →
      IsFirstHitFrom x.2.1 τ u → x.2.1 u = x.2.1 s → x.2.2 (s, u) = 0)
    (hlam : 0 < lam) (hq : 0 < q) (hh : h < lam) :
    x ∉ ⋂ k : ℕ, lowBlockLineFailures τ lam q h (1 / ((k : ℝ) + 1)) := by
  intro hx
  obtain ⟨p0, hp0⟩ := exists_lineWitness_of_mem_iInter τ hx
  simp only [lowBlockLineWitness, Set.mem_ofPred_eq] at hp0
  rcases hp0 with ⟨hb, hyo, hside, hqs, hst, hline, hineq⟩
  let a : I := p0.1.1
  let b : I := p0.1.2.1
  let o : I := p0.1.2.2.1
  let m : I := p0.1.2.2.2
  let y : I := p0.2.1
  let s : I := p0.2.2.1
  let v : I := p0.2.2.2
  change x.2.2 (y, o) ≤ 0 at hyo
  change ((s ∈ Icc a b ∧ IsFirstHitFrom x.2.1 a s) ∨
    (s ∈ Icc b m ∧ IsFirstHitFrom x.2.1 b s)) at hside
  change x.2.1 o + q ≤ x.2.1 s at hqs
  change x.2.1 s ≤ x.2.1 o + h at hst
  change IsLineTime x.1 b m v at hline
  change x.2.2 (y, v) + x.2.2 (v, s) ≤ x.2.2 (y, s) at hineq
  have hDyo_ge : 0 ≤ x.2.2 (y, o) := hL.D_nonneg y o
  have hDyo : x.2.2 (y, o) = 0 := le_antisymm hyo hDyo_ge
  have hDys : x.2.2 (y, s) = x.2.2 (o, s) := by
    apply le_antisymm
    · have htri := hL.isPseudoDist.triangle y o s
      rwa [hDyo, zero_add] at htri
    · have htri := hL.isPseudoDist.triangle o y s
      have hoy : x.2.2 (o, y) = 0 := by rw [hL.isPseudoDist.symm o y, hDyo]
      rw [hoy, zero_add] at htri
      exact htri
  have hDyv : x.2.2 (y, v) = x.2.2 (o, v) := by
    apply le_antisymm
    · have htri := hL.isPseudoDist.triangle y o v
      rwa [hDyo, zero_add] at htri
    · have htri := hL.isPseudoDist.triangle o y v
      have hoy : x.2.2 (o, y) = 0 := by rw [hL.isPseudoDist.symm o y, hDyo]
      rw [hoy, zero_add] at htri
      exact htri
  have hsum : x.2.2 (o, v) + x.2.2 (v, s) ≤ x.2.2 (o, s) := by
    rw [← hDyv, ← hDys]
    exact hineq
  have hsl : x.2.1 s < x.2.1 o + lam := by linarith
  rcases hside with ⟨hs_mem, hs_first⟩ | ⟨hs_mem, hs_first⟩
  · have hlt := hb.dist_lt_dist_add_dist_of_left hlam hL hV
      (hU0.to_firstHit) hs_mem hs_first hsl hline
    linarith
  · have hos : x.2.1 o < x.2.1 s := by linarith
    have hlt := hb.dist_lt_dist_add_dist_of_right hlam hL hV hUτ
      hs_mem hs_first hos.le hsl hline
    linarith

private lemma measure_iInter_lowBlockLineFailures_eq_zero (hlim : IsScaledTripleLimit π) (τ : I)
    (hroot : ∀ {π : ProbabilityMeasure TripleSpace} (_h : IsScaledTripleLimit π),
      ∀ᵐ x ∂(π : Measure TripleSpace), rootUniqueAtZero x)
    {lam q h : ℝ} (hlam : 0 < lam) (hq : 0 < q) (hh : h < lam) :
    (π : Measure TripleSpace)
      (⋂ k : ℕ, lowBlockLineFailures τ lam q h (1 / ((k : ℝ) + 1))) = 0 := by
  have hUτ := ae_root_unique_at_tau hlim τ hroot
  have hae : ∀ᵐ x ∂(π : Measure TripleSpace),
      x ∉ ⋂ k : ℕ, lowBlockLineFailures τ lam q h (1 / ((k : ℝ) + 1)) := by
    filter_upwards [hlim.ae_isLimitCode, hlim.ae_exists_forall_volume_le, hroot hlim, hUτ] with
      x hL hvol hU0 hUτx
    exact not_mem_iInter_lowBlockLineFailures hL (volumeBound_eventually hvol) hU0 hUτx
      hlam hq hh
  have hzero := ae_iff.mp hae
  have hset : {x : TripleSpace | ¬ x ∉
      (⋂ k : ℕ, lowBlockLineFailures τ lam q h (1 / ((k : ℝ) + 1)))} =
      (⋂ k : ℕ, lowBlockLineFailures τ lam q h (1 / ((k : ℝ) + 1))) := by
    ext x
    simp only [Set.mem_ofPred_eq, not_not]
  rw [hset] at hzero
  exact hzero

private lemma not_mem_iInter_lowBlockGapFailures {τ : I} {lam η h : ℝ} {x : TripleSpace}
    (hL : IsLimitCode x.1 x.2.1 x.2.2)
    (hV : ∀ s : I, ∃ C : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      volume.real {t : I | x.2.2 (s, t) ≤ ε} ≤ C * ε ^ (7 / 2 : ℝ))
    (hU0 : rootUniqueAtZero x)
    (hUτ : ∀ s u : I, x.2.2 (τ, s) = x.2.1 τ - x.2.1 s →
      IsFirstHitFrom x.2.1 τ u → x.2.1 u = x.2.1 s → x.2.2 (s, u) = 0)
    (hη : 0 < η) (hlam : 0 < lam) (hh : h < lam) :
    x ∉ ⋂ k : ℕ, lowBlockGapFailures τ lam η h (1 / ((k : ℝ) + 1)) := by
  intro hx
  obtain ⟨p0, hp0⟩ := exists_gapWitness_of_mem_iInter τ hx
  simp only [lowBlockGapWitness, Set.mem_ofPred_eq] at hp0
  rcases hp0 with ⟨hb, hf1, hf2, hs, ht, hsl, htl, hcases⟩
  let a : I := p0.1.1
  let b : I := p0.1.2.1
  let o : I := p0.1.2.2.1
  let m : I := p0.1.2.2.2
  let s : I := p0.2.1
  let t : I := p0.2.2
  change IsFirstHitFrom x.2.1 a s at hf1
  change IsFirstHitFrom x.2.1 b t at hf2
  change s ∈ Icc a b at hs
  change t ∈ Icc b m at ht
  change x.2.1 s ≤ x.2.1 o + h at hsl
  change x.2.1 t ≤ x.2.1 o + h at htl
  change ((x.2.1 o + η ≤ x.2.1 t ∧
      x.2.1 t + x.2.2 (s, t) ≤ x.2.1 s + 0) ∨
    (x.2.1 o + η ≤ x.2.1 s ∧
      x.2.1 s + x.2.2 (s, t) ≤ x.2.1 t + 0)) at hcases
  have hsl' : x.2.1 s < x.2.1 o + lam := by linarith
  have htl' : x.2.1 t < x.2.1 o + lam := by linarith
  rcases hcases with ⟨hzt_ge, hineq⟩ | ⟨hzs_ge, hineq⟩
  · have hzo_lt_zt : x.2.1 o < x.2.1 t := by linarith
    have hlt := hb.label_lt_add_dist_of_left hlam hL hV
      (hU0.to_firstHit) hf1 ht hsl' htl' hzo_lt_zt
    linarith
  · have hzo_lt_zs : x.2.1 o < x.2.1 s := by linarith
    have hlt := hb.label_lt_add_dist_of_right hlam hL hV hUτ
      hs hf1 ht hf2 hsl' htl' hzo_lt_zs
    linarith

private lemma measure_iInter_lowBlockGapFailures_eq_zero (hlim : IsScaledTripleLimit π) (τ : I)
    (hroot : ∀ {π : ProbabilityMeasure TripleSpace} (_h : IsScaledTripleLimit π),
      ∀ᵐ x ∂(π : Measure TripleSpace), rootUniqueAtZero x)
    {lam η h : ℝ} (hη : 0 < η) (hlam : 0 < lam) (hh : h < lam) :
    (π : Measure TripleSpace)
      (⋂ k : ℕ, lowBlockGapFailures τ lam η h (1 / ((k : ℝ) + 1))) = 0 := by
  have hUτ := ae_root_unique_at_tau hlim τ hroot
  have hae : ∀ᵐ x ∂(π : Measure TripleSpace),
      x ∉ ⋂ k : ℕ, lowBlockGapFailures τ lam η h (1 / ((k : ℝ) + 1)) := by
    filter_upwards [hlim.ae_isLimitCode, hlim.ae_exists_forall_volume_le, hroot hlim, hUτ] with
      x hL hvol hU0 hUτx
    exact not_mem_iInter_lowBlockGapFailures hL (volumeBound_eventually hvol) hU0 hUτx
      hη hlam hh
  have hzero := ae_iff.mp hae
  have hset : {x : TripleSpace | ¬ x ∉
      (⋂ k : ℕ, lowBlockGapFailures τ lam η h (1 / ((k : ℝ) + 1)))} =
      (⋂ k : ℕ, lowBlockGapFailures τ lam η h (1 / ((k : ℝ) + 1))) := by
    ext x
    simp only [Set.mem_ofPred_eq, not_not]
  rw [hset] at hzero
  exact hzero

private abbrev confluenceEvent (q r : ℝ) : Set TripleSpace :=
  {x | ∃ u v w y : I, (∀ s ≤ u, x.2.1 u ≤ x.2.1 s) ∧
    (∀ s ≤ v, x.2.1 v ≤ x.2.1 s) ∧ (∀ s ≤ w, x.2.1 w ≤ x.2.1 s) ∧
    x.2.1 u + q ≤ x.2.1 v ∧ x.2.1 v ≤ x.2.1 w ∧
    x.2.2 (y, u) ≤ r ∧
    x.2.2 (y, w) ≠ x.2.2 (y, v) + (x.2.1 w - x.2.1 v)}

private lemma mem_confluenceEvent_of_leftFailure {x : TripleSpace} {τ : I}
    {lam q h r : ℝ} (hlam : 0 < lam) (hh : h < lam) {a b o m y s t : I}
    (hb : IsLowBlock τ lam x.1 x.2.1 a b o m)
    (hy : x.2.2 (y, o) ≤ r)
    (_hs : s ∈ Icc a b) (_ht : t ∈ Icc a b)
    (hs' : IsFirstHitFrom x.2.1 a s) (ht' : IsFirstHitFrom x.2.1 a t)
    (hqs : x.2.1 o + q ≤ x.2.1 s) (hst : x.2.1 s ≤ x.2.1 t)
    (hth : x.2.1 t ≤ x.2.1 o + h)
    (hneq : x.2.2 (y, t) ≠ x.2.2 (y, s) + (x.2.1 t - x.2.1 s)) :
    x ∈ confluenceEvent q r := by
  refine ⟨o, s, t, y, ?_, ?_, ?_, hqs, hst, hy, hneq⟩
  · intro r' hr'
    rcases le_total r' a with hra | har
    · have := hb.add_le_of_le r' hra
      linarith [hlam]
    · exact hb.label_le r' ⟨har, le_trans hr' hb.mem.2⟩
  · intro r' hr'
    have hsl : x.2.1 s < x.2.1 o + lam := by linarith
    rcases le_total r' a with hra | har
    · have := hb.add_le_of_le r' hra
      linarith [hlam]
    · exact hs'.2 r' ⟨har, hr'⟩
  · intro r' hr'
    have htl : x.2.1 t < x.2.1 o + lam := by linarith
    rcases le_total r' a with hra | har
    · have := hb.add_le_of_le r' hra
      linarith [hlam]
    · exact ht'.2 r' ⟨har, hr'⟩

private lemma mem_confluenceEvent_reroot_of_rightFailure {x : TripleSpace} {τ : I}
    {lam q h r : ℝ}
    (hL : IsLimitCode x.1 x.2.1 x.2.2)
    (hR : ∀ s t : I,
      (rerootTriple τ x).1 s = codingDist x.1 τ (circularShift τ s) ∧
      (rerootTriple τ x).2.1 s = x.2.1 (circularShift τ s) - x.2.1 τ ∧
      (rerootTriple τ x).2.2 (s, t) =
        x.2.2 (circularShift τ s, circularShift τ t))
    (hq : 0 < q) (hlam : 0 < lam) (hh : h < lam) {a b o m y s t : I}
    (hb : IsLowBlock τ lam x.1 x.2.1 a b o m)
    (hy : x.2.2 (y, o) ≤ r)
    (hs : s ∈ Icc b m) (ht : t ∈ Icc b m)
    (hs' : IsFirstHitFrom x.2.1 b s) (ht' : IsFirstHitFrom x.2.1 b t)
    (hqs : x.2.1 o + q ≤ x.2.1 s) (hst : x.2.1 s ≤ x.2.1 t)
    (hth : x.2.1 t ≤ x.2.1 o + h)
    (hneq : x.2.2 (y, t) ≠ x.2.2 (y, s) + (x.2.1 t - x.2.1 s)) :
    rerootTriple τ x ∈ confluenceEvent q r := by
  have hbm : b ≤ m := le_trans hb.right_le (hb.lt_and_lt hlam).2.le
  have hzm_le : x.2.1 m ≤ x.2.1 o := by linarith [hb.min_add_le, hlam]
  have hzo_le_zb : x.2.1 o ≤ x.2.1 b := by
    have := hb.add_le_of_mem b ⟨le_rfl, hb.right_le⟩
    linarith [hlam]
  obtain ⟨u, hu_mem, hzu_eq, hu_first⟩ :=
    exists_first_hit_between hbm hzm_le hzo_le_zb
  have hτu : τ < u := by
    by_contra hle
    have huτ : u ≤ τ := le_of_not_gt hle
    have := hb.add_le_of_mem u ⟨hu_mem.1, huτ⟩
    linarith
  have hzm_lt_zo : x.2.1 m < x.2.1 o := by linarith [hb.min_add_le, hlam]
  have hu_m : u < m := by
    refine lt_of_le_of_ne hu_mem.2 ?_
    intro hum
    have : x.2.1 u = x.2.1 m := by rw [hum]
    linarith
  have hu_lt1 : (u : ℝ) < 1 := by
    have hum : (u : ℝ) < (m : ℝ) := hu_m
    exact lt_of_lt_of_le hum m.2.2
  have hu_first_τ : IsFirstHitFrom x.2.1 τ u := by
    refine ⟨hτu.le, fun r hr => ?_⟩
    have := hu_first r ⟨le_trans hb.right_le hr.1, hr.2⟩
    linarith [hzu_eq]
  have hzo_le_all : ∀ r ∈ Icc o u, x.2.1 o ≤ x.2.1 r := by
    intro r hr
    rcases le_total r b with hrb | hbr
    · exact hb.label_le r ⟨le_trans hb.mem.1 hr.1, hrb⟩
    · exact hu_first r ⟨hbr, hr.2⟩
  have hDou_le : x.2.2 (o, u) ≤ 0 := by
    have hle := hL.le_add_sub o u (x.2.1 o) (le_trans hb.mem.2 hu_mem.1)
      (Or.inl fun r hor hru => hzo_le_all r ⟨hor, hru⟩)
    linarith [hzu_eq]
  have hDou : x.2.2 (o, u) = 0 := le_antisymm hDou_le (hL.D_nonneg o u)
  have hDyu : x.2.2 (y, u) ≤ r := by
    have htri := hL.isPseudoDist.triangle y o u
    rw [hDou, add_zero] at htri
    exact htri.trans hy
  have hsl_lt : x.2.1 s < x.2.1 o + lam := by linarith
  have htl_lt : x.2.1 t < x.2.1 o + lam := by linarith
  have hτs : τ < s := by
    by_contra hle
    have hsat : s ≤ τ := le_of_not_gt hle
    have := hb.add_le_of_mem s ⟨hs.1, hsat⟩
    linarith
  have hτt : τ < t := by
    by_contra hle
    have htat : t ≤ τ := le_of_not_gt hle
    have := hb.add_le_of_mem t ⟨ht.1, htat⟩
    linarith
  have hs_first_τ : IsFirstHitFrom x.2.1 τ s := by
    refine ⟨hτs.le, fun r hr => hs'.2 r ⟨?_, hr.2⟩⟩
    exact le_trans hb.right_le hr.1
  have ht_first_τ : IsFirstHitFrom x.2.1 τ t := by
    refine ⟨hτt.le, fun r hr => ht'.2 r ⟨?_, hr.2⟩⟩
    exact le_trans hb.right_le hr.1
  have hzm_lt_zo' : x.2.1 m < x.2.1 o := hzm_lt_zo
  have hsm : s < m := by
    refine lt_of_le_of_ne hs.2 ?_
    intro hsm'
    have hzs_m : x.2.1 s = x.2.1 m := by rw [hsm']
    linarith
  have htm : t < m := by
    refine lt_of_le_of_ne ht.2 ?_
    intro htm'
    have hzt_m : x.2.1 t = x.2.1 m := by rw [htm']
    linarith
  have hs_lt1 : (s : ℝ) < 1 := lt_of_lt_of_le hsm m.2.2
  have ht_lt1 : (t : ℝ) < 1 := lt_of_lt_of_le htm m.2.2
  let u' : I := shiftBack τ u
  let s' : I := shiftBack τ s
  let t' : I := shiftBack τ t
  let y' : I := shiftBack τ y
  have hcu : circularShift τ u' = u :=
    circularShift_shiftBack_eq_of_lt_one hτu.le hu_lt1
  have hcs : circularShift τ s' = s :=
    circularShift_shiftBack_eq_of_lt_one hτs.le hs_lt1
  have hct : circularShift τ t' = t :=
    circularShift_shiftBack_eq_of_lt_one hτt.le ht_lt1
  have hzu' : (rerootTriple τ x).2.1 u' = x.2.1 u - x.2.1 τ := by
    rw [(hR u' 0).2.1, hcu]
  have hzs' : (rerootTriple τ x).2.1 s' = x.2.1 s - x.2.1 τ := by
    rw [(hR s' 0).2.1, hcs]
  have hzt' : (rerootTriple τ x).2.1 t' = x.2.1 t - x.2.1 τ := by
    rw [(hR t' 0).2.1, hct]
  have hDyu' : (rerootTriple τ x).2.2 (y', u') = x.2.2 (y, u) := by
    rw [(hR y' u').2.2, hcu]
    exact D_circularShift_shiftBack_left hL τ y u
  have hDys' : (rerootTriple τ x).2.2 (y', s') = x.2.2 (y, s) := by
    rw [(hR y' s').2.2, hcs]
    exact D_circularShift_shiftBack_left hL τ y s
  have hDyt' : (rerootTriple τ x).2.2 (y', t') = x.2.2 (y, t) := by
    rw [(hR y' t').2.2, hct]
    exact D_circularShift_shiftBack_left hL τ y t
  have hu0 : IsFirstHitFrom (rerootTriple τ x).2.1 0 u' := by
    dsimp [u']
    exact hu_first_τ.shift_reroot hL τ hR
  have hs0 : IsFirstHitFrom (rerootTriple τ x).2.1 0 s' := by
    dsimp [s']
    exact hs_first_τ.shift_reroot hL τ hR
  have ht0 : IsFirstHitFrom (rerootTriple τ x).2.1 0 t' := by
    dsimp [t']
    exact ht_first_τ.shift_reroot hL τ hR
  have hneq' : (rerootTriple τ x).2.2 (y', t') ≠
      (rerootTriple τ x).2.2 (y', s') +
        ((rerootTriple τ x).2.1 t' - (rerootTriple τ x).2.1 s') := by
    rw [hDyt', hDys', hzt', hzs']
    intro heq
    apply hneq
    linarith
  refine ⟨u', s', t', y', ?_, ?_, ?_, ?_, ?_, ?_, hneq'⟩
  · intro r' hr'
    exact hu0.2 r' ⟨r'.2.1, hr'⟩
  · intro r' hr'
    exact hs0.2 r' ⟨r'.2.1, hr'⟩
  · intro r' hr'
    exact ht0.2 r' ⟨r'.2.1, hr'⟩
  · rw [hzu', hzs']
    linarith
  · rw [hzs', hzt']
    linarith
  · rw [hDyu']
    exact hDyu

private lemma lowBlockConfluenceFailures_mono {τ : I} {lam q h r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    lowBlockConfluenceFailures τ lam q h r₁ ⊆
      lowBlockConfluenceFailures τ lam q h r₂ := by
  rintro x ⟨a, b, o, m, hb, y, s, t, hyo, hside, hqs, hst, hth, hneq⟩
  exact ⟨a, b, o, m, hb, y, s, t, hyo.trans hr, hside, hqs, hst, hth, hneq⟩

private lemma lowBlockLineFailures_mono {τ : I} {lam q h r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    lowBlockLineFailures τ lam q h r₁ ⊆ lowBlockLineFailures τ lam q h r₂ := by
  rintro x ⟨a, b, o, m, hb, y, s, v, hyo, hside, hqs, hst, hline, hineq⟩
  exact ⟨a, b, o, m, hb, y, s, v, hyo.trans hr, hside, hqs, hst, hline, hineq⟩

private lemma lowBlockGapFailures_mono {τ : I} {lam η h r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    lowBlockGapFailures τ lam η h r₁ ⊆ lowBlockGapFailures τ lam η h r₂ := by
  rintro x ⟨a, b, o, m, hb, s, hs, t, ht, hf1, hf2, hsl, htl, hcases⟩
  refine ⟨a, b, o, m, hb, s, hs, t, ht, hf1, hf2, hsl, htl, ?_⟩
  rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, h2.trans (by linarith)⟩
  · exact Or.inr ⟨h1, h2.trans (by linarith)⟩

private lemma measure_lowBlockConfluenceFailures_le (hlim : IsScaledTripleLimit π) (τ : I)
    {lam q h r : ℝ} {p : ℝ≥0∞} (hq : 0 < q) (hlam : 0 < lam) (hh : h < lam)
    (hE : (π : Measure TripleSpace) (confluenceEvent q r) ≤ p) :
    (π : Measure TripleSpace) (lowBlockConfluenceFailures τ lam q h r) ≤ p + p := by
  have hR := hlim.ae_rerootTriple_apply
  have hsub : lowBlockConfluenceFailures τ lam q h r ≤ᵐ[(π : Measure TripleSpace)]
      (confluenceEvent q r ∪ rerootTriple τ ⁻¹' confluenceEvent q r) := by
    filter_upwards [hlim.ae_isLimitCode, hR] with x hLx hRx
    intro hxF
    rcases hxF with ⟨a, b, o, m, hb, y, s, t, hyo, hside, hqs, hst, hth, hneq⟩
    rcases hside with ⟨hsA, htA, hsA', htA'⟩ | ⟨hsB, htB, hsB', htB'⟩
    · left
      exact mem_confluenceEvent_of_leftFailure hlam hh hb hyo hsA htA hsA' htA'
        hqs hst hth hneq
    · right
      exact mem_confluenceEvent_reroot_of_rightFailure hLx (fun s t => hRx τ s t)
        hq hlam hh hb hyo hsB htB hsB' htB' hqs hst hth hneq
  have hmono : (π : Measure TripleSpace) (lowBlockConfluenceFailures τ lam q h r) ≤
      (π : Measure TripleSpace)
        (confluenceEvent q r ∪ rerootTriple τ ⁻¹' confluenceEvent q r) :=
    measure_mono_ae hsub
  have hunion := measure_union_le (μ := (π : Measure TripleSpace))
    (confluenceEvent q r) (rerootTriple τ ⁻¹' confluenceEvent q r)
  have hpre := measure_reroot_preimage_le hlim τ (confluenceEvent q r)
  calc
    (π : Measure TripleSpace) (lowBlockConfluenceFailures τ lam q h r)
        ≤ (π : Measure TripleSpace) (confluenceEvent q r) +
          (π : Measure TripleSpace) (rerootTriple τ ⁻¹' confluenceEvent q r) :=
          hmono.trans hunion
    _ ≤ p + p := add_le_add hE (hpre.trans hE)

private theorem exists_forall_measure_lowBlockConfluenceFailures_le_aux
    (hroot : ∀ {π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))}
      (_h : IsScaledTripleLimit π),
      ∀ᵐ x ∂(π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))),
        ∀ s u : I, x.2.2 (0, s) = -x.2.1 s → (∀ r ≤ u, x.2.1 u ≤ x.2.1 r) →
          x.2.1 u = x.2.1 s → x.2.2 (s, u) = 0)
    (hconfluence : ∀ {q : ℝ} (_hq : 0 < q) {p : ℝ≥0∞} (_hp : 0 < p),
      ∃ r : ℝ, 0 < r ∧ ∀ π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)),
        IsScaledTripleLimit π → (π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)))
          {x | ∃ u v w y : I, (∀ s ≤ u, x.2.1 u ≤ x.2.1 s) ∧
            (∀ s ≤ v, x.2.1 v ≤ x.2.1 s) ∧ (∀ s ≤ w, x.2.1 w ≤ x.2.1 s) ∧
            x.2.1 u + q ≤ x.2.1 v ∧ x.2.1 v ≤ x.2.1 w ∧ x.2.2 (y, u) ≤ r ∧
            x.2.2 (y, w) ≠ x.2.2 (y, v) + (x.2.1 w - x.2.1 v)} ≤ p)
    (τ : I) {lam q h : ℝ} (hq : 0 < q) (hlam : 0 < lam) (hh : h < lam)
    {p : ℝ≥0∞} (hp : 0 < p) :
    ∃ r : ℝ, 0 < r ∧ ∀ π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)),
      IsScaledTripleLimit π → (π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)))
        (lowBlockConfluenceFailures τ lam q h r ∪ lowBlockLineFailures τ lam q h r) ≤ p := by
  by_cases hp_top : p = ∞
  · subst hp_top
    exact ⟨1, by norm_num, fun _ _ => le_top⟩
  · have hp2 : 0 < p / 2 := ENNReal.div_pos hp.ne' (by norm_num)
    have hp4 : 0 < (p / 2) / 2 := ENNReal.div_pos hp2.ne' (by norm_num)
    obtain ⟨r₁, hr₁, hE⟩ := hconfluence hq hp4
    let F : ℕ → Set TripleSpace := fun k =>
      lowBlockLineFailures τ lam q h (1 / ((k : ℝ) + 1))
    have hF : ∀ k : ℕ, IsClosed (F k) := fun k =>
      isClosed_lowBlockLineFailures τ lam q h _
    have hanti : Antitone F := by
      intro k l hkl
      apply lowBlockLineFailures_mono
      have hklR : (k : ℝ) ≤ (l : ℝ) := by exact_mod_cast hkl
      have hden : (k : ℝ) + 1 ≤ (l : ℝ) + 1 := by linarith
      exact one_div_le_one_div_of_le (by positivity) hden
    have hzero : ∀ π : ProbabilityMeasure TripleSpace, IsScaledTripleLimit π →
        (π : Measure TripleSpace) (⋂ k, F k) ≤ 0 := by
      intro π hπ
      exact (measure_iInter_lowBlockLineFailures_eq_zero hπ τ hroot hlam hq hh).le
    obtain ⟨k, hk⟩ := exists_forall_measure_le (F := F) hF hanti hp2 hzero
    let r : ℝ := min r₁ (1 / ((k : ℝ) + 1))
    have hr : 0 < r := lt_min hr₁ (by positivity)
    refine ⟨r, hr, fun π hπ => ?_⟩
    let μ : Measure TripleSpace := π
    have hr1 : r ≤ r₁ := min_le_left _ _
    have hrk : r ≤ 1 / ((k : ℝ) + 1) := min_le_right _ _
    have hsub : lowBlockConfluenceFailures τ lam q h r ∪
        lowBlockLineFailures τ lam q h r ⊆
        lowBlockConfluenceFailures τ lam q h r₁ ∪ F k :=
      union_subset_union (lowBlockConfluenceFailures_mono hr1)
        (lowBlockLineFailures_mono hrk)
    have hconf : μ (lowBlockConfluenceFailures τ lam q h r₁) ≤ p / 2 := by
      have hmeas := measure_lowBlockConfluenceFailures_le hπ τ hq hlam hh (hE π hπ)
      calc
        μ (lowBlockConfluenceFailures τ lam q h r₁) ≤ (p / 2) / 2 + (p / 2) / 2 := hmeas
        _ = p / 2 := ENNReal.add_halves (p / 2)
    calc
      μ (lowBlockConfluenceFailures τ lam q h r ∪ lowBlockLineFailures τ lam q h r)
          ≤ μ (lowBlockConfluenceFailures τ lam q h r₁ ∪ F k) := measure_mono hsub
      _ ≤ μ (lowBlockConfluenceFailures τ lam q h r₁) + μ (F k) := measure_union_le _ _
      _ ≤ p / 2 + p / 2 := add_le_add hconf (hk π hπ)
      _ = p := ENNReal.add_halves p

/-- **Confluence near a low block, uniformly.** With a probability close to `1`, uniformly in
the limit law, no low block fails the confluence at its boundaries, nor the avoidance of the path
of the tree to the least label, for the times near its least label. -/
theorem exists_forall_measure_lowBlockConfluenceFailures_le
    (τ : I) {lam q h : ℝ} (hq : 0 < q) (hlam : 0 < lam) (hh : h < lam)
    {p : ℝ≥0∞} (hp : 0 < p) :
    ∃ r : ℝ, 0 < r ∧ ∀ π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)),
      IsScaledTripleLimit π → (π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)))
        (lowBlockConfluenceFailures τ lam q h r ∪ lowBlockLineFailures τ lam q h r) ≤ p :=
  exists_forall_measure_lowBlockConfluenceFailures_le_aux
    (fun h => IsScaledTripleLimit.ae_forall_eq_zero_of_eq_neg h) exists_forall_measure_ne_add_le τ
    hq hlam hh hp

private theorem exists_forall_measure_lowBlockGapFailures_le_aux
    (hroot : ∀ {π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))}
      (_h : IsScaledTripleLimit π),
      ∀ᵐ x ∂(π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))),
        ∀ s u : I, x.2.2 (0, s) = -x.2.1 s → (∀ r ≤ u, x.2.1 u ≤ x.2.1 r) →
          x.2.1 u = x.2.1 s → x.2.2 (s, u) = 0)
    (τ : I) {lam η h : ℝ} (hη : 0 < η) (hlam : 0 < lam) (hh : h < lam)
    {p : ℝ≥0∞} (hp : 0 < p) :
    ∃ r : ℝ, 0 < r ∧ ∀ π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)),
      IsScaledTripleLimit π → (π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)))
        (lowBlockGapFailures τ lam η h r) ≤ p := by
  by_cases hp_top : p = ∞
  · subst hp_top
    exact ⟨1, by norm_num, fun _ _ => le_top⟩
  · let F : ℕ → Set TripleSpace := fun k =>
      lowBlockGapFailures τ lam η h (1 / ((k : ℝ) + 1))
    have hF : ∀ k : ℕ, IsClosed (F k) := fun k =>
      isClosed_lowBlockGapFailures τ lam η h _
    have hanti : Antitone F := by
      intro k l hkl
      apply lowBlockGapFailures_mono
      have hklR : (k : ℝ) ≤ (l : ℝ) := by exact_mod_cast hkl
      have hden : (k : ℝ) + 1 ≤ (l : ℝ) + 1 := by linarith
      exact one_div_le_one_div_of_le (by positivity) hden
    have hzero : ∀ π : ProbabilityMeasure TripleSpace, IsScaledTripleLimit π →
        (π : Measure TripleSpace) (⋂ k, F k) ≤ 0 := by
      intro π hπ
      exact (measure_iInter_lowBlockGapFailures_eq_zero hπ τ hroot hη hlam hh).le
    obtain ⟨k, hk⟩ := exists_forall_measure_le (F := F) hF hanti hp hzero
    refine ⟨1 / ((k : ℝ) + 1), by positivity, fun π hπ => ?_⟩
    simpa only [F] using hk π hπ

/-- **The gap between the boundaries of a low block, uniformly.** With a probability close to `1`,
uniformly in the limit law, the two boundaries of the low blocks are far from each other away from
their least labels. -/
theorem exists_forall_measure_lowBlockGapFailures_le
    (τ : I) {lam η h : ℝ} (hη : 0 < η) (hlam : 0 < lam) (hh : h < lam)
    {p : ℝ≥0∞} (hp : 0 < p) :
    ∃ r : ℝ, 0 < r ∧ ∀ π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)),
      IsScaledTripleLimit π → (π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)))
        (lowBlockGapFailures τ lam η h r) ≤ p :=
  exists_forall_measure_lowBlockGapFailures_le_aux
    (fun h => IsScaledTripleLimit.ae_forall_eq_zero_of_eq_neg h) τ hη hlam hh hp

end BrownianMap

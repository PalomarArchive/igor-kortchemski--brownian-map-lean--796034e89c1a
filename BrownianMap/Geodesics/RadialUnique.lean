/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Limits.PositiveLimit
public import BrownianMap.Limits.RerootTriple
public import BrownianMap.Geodesics.NoJump
public import BrownianMap.Geodesics.SimpleOfNoJump
public import BrownianMap.Geodesics.Classification
public import BrownianMap.Geodesics.PositiveCode
public import BGW.ContinuumTrees.CodingReroot

/-!
# Radial geodesics in limits of uniform trees are simple

Almost surely, in a limit of the rescaled contour, labels and distances of uniform trees, the
least label is attained at one time `m`, and in the positive code read from the time `m`, every
radial geodesic is one of the simple geodesics to the times that code its end.
-/

@[expose] public section

open MeasureTheory Set BGW.ContinuumTrees.Coding
open scoped unitInterval

namespace BrownianMap

private abbrev Triple : Type := C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)

/-! ## Rational times -/

private def rationalInterior : Set I :=
  {u : I | ∃ q : ℚ, 0 < q ∧ q < 1 ∧ (u : ℝ) = (q : ℝ)}

private lemma rationalInterior_subset_Ioo {u : I} (hu : u ∈ rationalInterior) :
    u ∈ Ioo (0 : I) 1 := by
  obtain ⟨q, hq0, hq1, hqu⟩ := hu
  constructor
  · change (0 : ℝ) < (u : ℝ)
    rw [hqu]
    exact_mod_cast hq0
  · change (u : ℝ) < (1 : ℝ)
    rw [hqu]
    exact_mod_cast hq1

private lemma countable_rationalInterior : rationalInterior.Countable := by
  let f : {q : ℚ // 0 < q ∧ q < 1} → I := fun q =>
    ⟨(q.1 : ℝ), by
      constructor
      · exact le_of_lt (by exact_mod_cast q.2.1)
      · exact le_of_lt (by exact_mod_cast q.2.2)⟩
  refine (Set.countable_range f).mono ?_
  rintro u ⟨q, hq0, hq1, hqu⟩
  refine ⟨⟨q, hq0, hq1⟩, ?_⟩
  apply Subtype.ext
  exact hqu.symm

/-! ## Circular shift arithmetic -/

private lemma circularShift_eq_of_int_diff {a b c d : I} {k : ℤ}
    (h : ((a : ℝ) + (b : ℝ)) - ((c : ℝ) + (d : ℝ)) = (k : ℝ)) :
    circularShift a b = circularShift c d := by
  apply Subtype.ext
  change Int.fract ((a : ℝ) + (b : ℝ)) = Int.fract ((c : ℝ) + (d : ℝ))
  exact Int.fract_eq_fract.mpr ⟨k, h⟩

private lemma circularShift_eq_of_add {u v m : I} (hm : m ∈ Ioo (0 : I) 1)
    (h : (u : ℝ) + (v : ℝ) = (m : ℝ) ∨ (u : ℝ) + (v : ℝ) = (m : ℝ) + 1) :
    circularShift u v = m := by
  have hfract : Int.fract (m : ℝ) = (m : ℝ) :=
    Int.fract_eq_self.mpr ⟨hm.1.le, hm.2⟩
  apply Subtype.ext
  change Int.fract ((u : ℝ) + (v : ℝ)) = (m : ℝ)
  rcases h with h | h
  · rw [h, hfract]
  · rw [h, show (m : ℝ) + 1 = (m : ℝ) + ((1 : ℤ) : ℝ) by norm_num, Int.fract_add_intCast,
      hfract]

private lemma add_eq_or_add_eq_of_circularShift_eq {u v m : I}
    (hu : u ∈ Ioo (0 : I) 1) (hm : m ∈ Ioo (0 : I) 1) (hv : v ∈ Ioo (0 : I) 1)
    (h : circularShift u v = m) :
    (u : ℝ) + (v : ℝ) = (m : ℝ) ∨ (u : ℝ) + (v : ℝ) = (m : ℝ) + 1 := by
  have hfe : Int.fract ((u : ℝ) + (v : ℝ)) = Int.fract (m : ℝ) := by
    rw [Int.fract_eq_self.mpr ⟨hm.1.le, hm.2⟩]
    have := congrArg Subtype.val h
    simp only [circularShift] at this
    exact this
  obtain ⟨z, hz⟩ := Int.fract_eq_fract.mp hfe
  have hz_gt : (-1 : ℝ) < (z : ℝ) := by
    have h1 : (0 : ℝ) ≤ (u : ℝ) := hu.1.le
    have h2 : (0 : ℝ) ≤ (v : ℝ) := hv.1.le
    have h3 : (m : ℝ) < 1 := hm.2
    linarith
  have hz_lt : (z : ℝ) < 2 := by
    have h1 : (u : ℝ) < 1 := hu.2
    have h2 : (v : ℝ) < 1 := hv.2
    have h3 : (0 : ℝ) < (m : ℝ) := hm.1
    linarith
  have hz_gt' : (-1 : ℤ) < z := by exact_mod_cast hz_gt
  have hz_lt' : z < (2 : ℤ) := by exact_mod_cast hz_lt
  have hz01 : z = 0 ∨ z = 1 := by omega
  rcases hz01 with rfl | rfl
  · left; norm_num at hz ⊢; linarith
  · right; norm_num at hz ⊢; linarith

private lemma exists_circularShift_eq {u m : I} (hm : m ∈ Ioo (0 : I) 1) :
    ∃ s : I, circularShift u s = m := by
  have hu0 : (0 : ℝ) ≤ (u : ℝ) := u.2.1
  have hu1 : (u : ℝ) ≤ 1 := u.2.2
  have hm0 : (0 : ℝ) < (m : ℝ) := hm.1
  have hm1 : (m : ℝ) < 1 := hm.2
  by_cases h : 0 ≤ (m : ℝ) - (u : ℝ)
  · let s : I := ⟨(m : ℝ) - (u : ℝ), h, by linarith⟩
    refine ⟨s, ?_⟩
    apply circularShift_eq_of_add hm
    left
    change (u : ℝ) + ((m : ℝ) - (u : ℝ)) = (m : ℝ)
    ring
  · have hlt : (m : ℝ) - (u : ℝ) < 0 := not_le.mp h
    let s : I := ⟨(m : ℝ) - (u : ℝ) + 1, by linarith, by linarith⟩
    refine ⟨s, ?_⟩
    apply circularShift_eq_of_add hm
    right
    change (u : ℝ) + ((m : ℝ) - (u : ℝ) + 1) = (m : ℝ) + 1
    ring

/-! ## Reflection and limit codes -/

private lemma symm_mem_Ioo_iff (t : I) :
    unitInterval.symm t ∈ Ioo (0 : I) 1 ↔ t ∈ Ioo (0 : I) 1 := by
  constructor
  · intro ht
    constructor
    · change (0 : ℝ) < (t : ℝ)
      have h2 : ((unitInterval.symm t : I) : ℝ) < 1 := ht.2
      rw [unitInterval.coe_symm_eq] at h2
      linarith
    · change (t : ℝ) < 1
      have h1 : (0 : ℝ) < ((unitInterval.symm t : I) : ℝ) := ht.1
      rw [unitInterval.coe_symm_eq] at h1
      linarith
  · intro ht
    constructor
    · change (0 : ℝ) < ((unitInterval.symm t : I) : ℝ)
      rw [unitInterval.coe_symm_eq]
      have h2 : (t : ℝ) < 1 := ht.2
      linarith
    · change ((unitInterval.symm t : I) : ℝ) < 1
      rw [unitInterval.coe_symm_eq]
      have h1 : (0 : ℝ) < (t : ℝ) := ht.1
      linarith

private lemma symm_image_uIcc (s t : I) :
    unitInterval.symm '' Set.uIcc s t =
      Set.uIcc (unitInterval.symm s) (unitInterval.symm t) := by
  apply Set.Subset.antisymm
  · rintro x ⟨u, hu, rfl⟩
    rw [Set.mem_uIcc] at hu ⊢
    rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · right
      exact ⟨unitInterval.symm_le_symm.2 h2, unitInterval.symm_le_symm.2 h1⟩
    · left
      exact ⟨unitInterval.symm_le_symm.2 h2, unitInterval.symm_le_symm.2 h1⟩
  · intro x hx
    refine ⟨unitInterval.symm x, ?_, by simp⟩
    rw [Set.mem_uIcc] at hx ⊢
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · right
      have h1' : unitInterval.symm x ≤ s :=
        (unitInterval.symm_le_symm (i := s) (j := unitInterval.symm x)).1 (by simpa using h1)
      have h2' : t ≤ unitInterval.symm x :=
        (unitInterval.symm_le_symm (i := unitInterval.symm x) (j := t)).1 (by simpa using h2)
      exact ⟨h2', h1'⟩
    · left
      have h1' : unitInterval.symm x ≤ t :=
        (unitInterval.symm_le_symm (i := t) (j := unitInterval.symm x)).1 (by simpa using h1)
      have h2' : s ≤ unitInterval.symm x :=
        (unitInterval.symm_le_symm (i := unitInterval.symm x) (j := s)).1 (by simpa using h2)
      exact ⟨h2', h1'⟩

private lemma codingDist_reflect' (g : C(I, ℝ)) (s t : I) :
    codingDist (reflectPath g) s t =
      codingDist g (unitInterval.symm s) (unitInterval.symm t) := by
  have h : reflectPath g '' Set.uIcc s t =
      g '' Set.uIcc (unitInterval.symm s) (unitInterval.symm t) := by
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨unitInterval.symm u, ?_, rfl⟩
      have hmem : unitInterval.symm u ∈ unitInterval.symm '' Set.uIcc s t := ⟨u, hu, rfl⟩
      rwa [symm_image_uIcc] at hmem
    · rintro ⟨v, hv, rfl⟩
      have hmem : v ∈ unitInterval.symm '' Set.uIcc s t := by
        rw [symm_image_uIcc]
        exact hv
      obtain ⟨u, hu, rfl⟩ := hmem
      exact ⟨u, hu, rfl⟩
  dsimp only [codingDist, intervalMin]
  rw [h]
  rfl

private lemma contour_nonneg_isLimitCode {e z : C(I, ℝ)} {D : C(I × I, ℝ)}
    (h : IsLimitCode e z D) (t : I) : 0 ≤ e t := by
  by_cases ht0 : t = 0
  · rw [ht0, h.contour_zero]
  · by_cases ht1 : t = 1
    · rw [ht1, h.contour_one]
    · exact (h.contour_pos t ⟨lt_of_le_of_ne t.2.1 (Ne.symm ht0),
        lt_of_le_of_ne t.2.2 ht1⟩).le

private lemma label_one_isLimitCode {e z : C(I, ℝ)} {D : C(I × I, ℝ)}
    (h : IsLimitCode e z D) : z 1 = 0 := by
  have he0 : e 0 = 0 := h.contour_zero
  have he1 : e 1 = 0 := h.contour_one
  have hmin : intervalMin e 0 1 = 0 := by
    apply le_antisymm
    · rw [← he0]
      exact intervalMin_le_left e 0 1
    · exact le_intervalMin e 0 1 (fun u _ => contour_nonneg_isLimitCode h u)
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

/-! ## The coding distance of a rerooted contour -/

private lemma codingDist_rerootTriple_fst {x : Triple}
    (hcont : IsLimitCode x.1 x.2.1 x.2.2)
    (hformula : ∀ u s : I, (rerootTriple u x).1 s = codingDist x.1 u (circularShift u s))
    (u s t : I) :
    codingDist (rerootTriple u x).1 s t =
      codingDist x.1 (circularShift u s) (circularShift u t) := by
  let g : C(I, ℝ) := x.1
  have hg : ∀ v : I, 0 ≤ g v := fun v => contour_nonneg_isLimitCode hcont v
  have h0 : g 0 = 0 := hcont.contour_zero
  have h1 : g 1 = 0 := hcont.contour_one
  have heq : (rerootTriple u x).1 = reroot g u hg h0 h1 := by
    ext v
    rw [hformula u v, reroot_apply]
  rw [heq]
  exact codingDist_reroot g u hg h0 h1 s t

/-! ## Good triples -/

private def GoodTriple (y : Triple) : Prop :=
  IsLimitCode y.1 y.2.1 y.2.2 ∧
  (∃ m ∈ Ioo (0 : I) 1, (∀ s, s ≠ m → y.2.1 m < y.2.1 s) ∧
    IsPositiveCode (rerootTriple m y).1 (rerootTriple m y).2.1
      (fun s t => (rerootTriple m y).2.2 (s, t))) ∧
  (∀ u s t : I,
    (rerootTriple u y).1 s = codingDist y.1 u (circularShift u s) ∧
    (rerootTriple u y).2.1 s = y.2.1 (circularShift u s) - y.2.1 u ∧
    (rerootTriple u y).2.2 (s, t) = y.2.2 (circularShift u s, circularShift u t)) ∧
  (∀ (a₁ a₂ m : I) (ω : ℝ → I), ¬ IsRadialJump y.1 y.2.1 y.2.2 a₁ a₂ m ω) ∧
  (∀ (a₁ a₂ m : I) (ω : ℝ → I),
    ¬ IsRadialJump (reflectPath y.1) (reflectPath y.2.1) (reflectDist y.2.2) a₁ a₂ m ω)

private lemma GoodTriple.isLimit {y : Triple} (h : GoodTriple y) :
    IsLimitCode y.1 y.2.1 y.2.2 := h.1

private lemma GoodTriple.exists_min {y : Triple} (h : GoodTriple y) :
    ∃ m ∈ Ioo (0 : I) 1, (∀ s, s ≠ m → y.2.1 m < y.2.1 s) ∧
      IsPositiveCode (rerootTriple m y).1 (rerootTriple m y).2.1
        (fun s t => (rerootTriple m y).2.2 (s, t)) := h.2.1

private lemma GoodTriple.rerootFst {y : Triple} (h : GoodTriple y) (u s : I) :
    (rerootTriple u y).1 s = codingDist y.1 u (circularShift u s) := (h.2.2.1 u s 0).1

private lemma GoodTriple.rerootSnd {y : Triple} (h : GoodTriple y) (u s : I) :
    (rerootTriple u y).2.1 s = y.2.1 (circularShift u s) - y.2.1 u := (h.2.2.1 u s 0).2.1

private lemma GoodTriple.rerootDist {y : Triple} (h : GoodTriple y) (u s t : I) :
    (rerootTriple u y).2.2 (s, t) = y.2.2 (circularShift u s, circularShift u t) :=
  (h.2.2.1 u s t).2.2

private lemma GoodTriple.noJump {y : Triple} (h : GoodTriple y) :
    ∀ (a₁ a₂ m : I) (ω : ℝ → I), ¬ IsRadialJump y.1 y.2.1 y.2.2 a₁ a₂ m ω := h.2.2.2.1

private lemma GoodTriple.noJumpReflect {y : Triple} (h : GoodTriple y) :
    ∀ (a₁ a₂ m : I) (ω : ℝ → I),
      ¬ IsRadialJump (reflectPath y.1) (reflectPath y.2.1) (reflectDist y.2.2) a₁ a₂ m ω :=
  h.2.2.2.2

private lemma ae_goodTriple {π : ProbabilityMeasure Triple} (h : IsScaledTripleLimit π) :
    ∀ᵐ y ∂(π : Measure Triple), GoodTriple y := by
  filter_upwards [h.ae_isLimitCode, h.ae_exists_isPositiveCode, h.ae_rerootTriple_apply,
    h.ae_not_isRadialJump, h.ae_not_isRadialJump_reflect] with y h1 h2 h3 h4 h5
  exact ⟨h1, h2, h3, h4, h5⟩

private lemma ae_goodTriple_reroot {π : ProbabilityMeasure Triple}
    (h : IsScaledTripleLimit π) (u : I)
    {P : Triple → Prop} (hP : ∀ᵐ y ∂(π : Measure Triple), P y) :
    ∀ᵐ x ∂(π : Measure Triple), P (rerootTriple u x) := by
  have hmap : (π : Measure Triple).map (rerootTriple u) = (π : Measure Triple) := by
    have h1 := congrArg ProbabilityMeasure.toMeasure (h.map_rerootTriple u)
    simpa only [ProbabilityMeasure.toMeasure_map] using h1
  have hcont : Continuous (fun x : Triple => rerootTriple u x) :=
    continuous_rerootTriple.comp (continuous_const.prodMk continuous_id)
  rw [← hmap] at hP
  exact ae_of_ae_map hcont.aemeasurable hP

/-! ## Reading a positive code backwards -/

private lemma circShift_symm_eq_of_add {u my m s t : I}
    (hadd : (u : ℝ) + (my : ℝ) = (m : ℝ) ∨ (u : ℝ) + (my : ℝ) = (m : ℝ) + 1)
    (hst : (t : ℝ) = (my : ℝ) - (s : ℝ)) :
    circularShift m (unitInterval.symm s) = circularShift u t := by
  rcases hadd with h | h
  · have hval : ((m : ℝ) + ((unitInterval.symm s : I) : ℝ)) -
        ((u : ℝ) + (t : ℝ)) = 1 := by
      simp only [unitInterval.coe_symm_eq]
      rw [hst]
      linarith
    exact circularShift_eq_of_int_diff (k := 1) (by simpa using hval)
  · have hval : ((m : ℝ) + ((unitInterval.symm s : I) : ℝ)) -
        ((u : ℝ) + (t : ℝ)) = 0 := by
      simp only [unitInterval.coe_symm_eq]
      rw [hst]
      linarith
    exact circularShift_eq_of_int_diff (k := 0) (by simpa using hval)

private lemma circShift_eq_symm_of_add {u my m s t : I}
    (hadd : (u : ℝ) + (my : ℝ) = (m : ℝ) ∨ (u : ℝ) + (my : ℝ) = (m : ℝ) + 1)
    (hst : (t : ℝ) = ((unitInterval.symm my : I) : ℝ) - (s : ℝ)) :
    circularShift m s = circularShift u (unitInterval.symm t) := by
  rcases hadd with h | h
  · have hval : ((m : ℝ) + (s : ℝ)) -
        ((u : ℝ) + ((unitInterval.symm t : I) : ℝ)) = 0 := by
      simp only [unitInterval.coe_symm_eq]
      rw [hst]
      simp only [unitInterval.coe_symm_eq]
      linarith
    exact circularShift_eq_of_int_diff (k := 0) (by simpa using hval)
  · have hval : ((m : ℝ) + (s : ℝ)) -
        ((u : ℝ) + ((unitInterval.symm t : I) : ℝ)) = -1 := by
      simp only [unitInterval.coe_symm_eq]
      rw [hst]
      simp only [unitInterval.coe_symm_eq]
      linarith
    exact circularShift_eq_of_int_diff (k := -1) (by simpa using hval)

private lemma step4_z {x : Triple} {u my m s t : I}
    (hformula : ∀ u v : I, (rerootTriple u x).2.1 v = x.2.1 (circularShift u v) - x.2.1 u)
    (hcirc : circularShift u my = m)
    (hadd : (u : ℝ) + (my : ℝ) = (m : ℝ) ∨ (u : ℝ) + (my : ℝ) = (m : ℝ) + 1)
    (hst : (t : ℝ) = (my : ℝ) - (s : ℝ)) :
    reflectPath (rerootTriple m x).2.1 s =
      (rerootTriple u x).2.1 t - (rerootTriple u x).2.1 my := by
  simp only [reflectPath, ContinuousMap.coe_mk]
  rw [hformula m (unitInterval.symm s), hformula u t, hformula u my, hcirc]
  have hc : circularShift m (unitInterval.symm s) = circularShift u t :=
    circShift_symm_eq_of_add hadd hst
  rw [hc]
  ring

private lemma step4_code {x : Triple} {u my m s s' t t' : I}
    (hcont : IsLimitCode x.1 x.2.1 x.2.2)
    (hformula1 : ∀ u v : I, (rerootTriple u x).1 v = codingDist x.1 u (circularShift u v))
    (hadd : (u : ℝ) + (my : ℝ) = (m : ℝ) ∨ (u : ℝ) + (my : ℝ) = (m : ℝ) + 1)
    (hst : (t : ℝ) = (my : ℝ) - (s : ℝ))
    (hst' : (t' : ℝ) = (my : ℝ) - (s' : ℝ)) :
    codingDist (reflectPath (rerootTriple m x).1) s s' =
      codingDist (rerootTriple u x).1 t t' := by
  rw [codingDist_reflect']
  rw [codingDist_rerootTriple_fst hcont hformula1 m (unitInterval.symm s)
    (unitInterval.symm s')]
  rw [codingDist_rerootTriple_fst hcont hformula1 u t t']
  have hc : circularShift m (unitInterval.symm s) = circularShift u t :=
    circShift_symm_eq_of_add hadd hst
  have hc' : circularShift m (unitInterval.symm s') = circularShift u t' :=
    circShift_symm_eq_of_add hadd hst'
  rw [hc, hc']

private lemma step4_D {x : Triple} {u my m s s' t t' : I}
    (hD : ∀ u v w : I,
      (rerootTriple u x).2.2 (v, w) = x.2.2 (circularShift u v, circularShift u w))
    (hadd : (u : ℝ) + (my : ℝ) = (m : ℝ) ∨ (u : ℝ) + (my : ℝ) = (m : ℝ) + 1)
    (hst : (t : ℝ) = (my : ℝ) - (s : ℝ))
    (hst' : (t' : ℝ) = (my : ℝ) - (s' : ℝ)) :
    (fun a b : I =>
        (rerootTriple m x).2.2 (unitInterval.symm a, unitInterval.symm b)) s s' =
      (rerootTriple u x).2.2 (t, t') := by
  simp only
  rw [hD m (unitInterval.symm s) (unitInterval.symm s'), hD u t t']
  have hc : circularShift m (unitInterval.symm s) = circularShift u t :=
    circShift_symm_eq_of_add hadd hst
  have hc' : circularShift m (unitInterval.symm s') = circularShift u t' :=
    circShift_symm_eq_of_add hadd hst'
  rw [hc, hc']

private lemma step5_z {x : Triple} {u my m s t : I}
    (hformula : ∀ u v : I, (rerootTriple u x).2.1 v = x.2.1 (circularShift u v) - x.2.1 u)
    (hcirc : circularShift u my = m)
    (hadd : (u : ℝ) + (my : ℝ) = (m : ℝ) ∨ (u : ℝ) + (my : ℝ) = (m : ℝ) + 1)
    (hst : (t : ℝ) = ((unitInterval.symm my : I) : ℝ) - (s : ℝ)) :
    (rerootTriple m x).2.1 s =
      reflectPath (rerootTriple u x).2.1 t -
        reflectPath (rerootTriple u x).2.1 (unitInterval.symm my) := by
  simp only [reflectPath, ContinuousMap.coe_mk]
  rw [hformula m s, hformula u (unitInterval.symm t), unitInterval.symm_symm,
    hformula u my, hcirc]
  have hc : circularShift m s = circularShift u (unitInterval.symm t) :=
    circShift_eq_symm_of_add hadd hst
  rw [hc]
  ring

private lemma step5_code {x : Triple} {u my m s s' t t' : I}
    (hcont : IsLimitCode x.1 x.2.1 x.2.2)
    (hformula1 : ∀ u v : I, (rerootTriple u x).1 v = codingDist x.1 u (circularShift u v))
    (hadd : (u : ℝ) + (my : ℝ) = (m : ℝ) ∨ (u : ℝ) + (my : ℝ) = (m : ℝ) + 1)
    (hst : (t : ℝ) = ((unitInterval.symm my : I) : ℝ) - (s : ℝ))
    (hst' : (t' : ℝ) = ((unitInterval.symm my : I) : ℝ) - (s' : ℝ)) :
    codingDist (rerootTriple m x).1 s s' =
      codingDist (reflectPath (rerootTriple u x).1) t t' := by
  rw [codingDist_reflect']
  rw [codingDist_rerootTriple_fst hcont hformula1 m s s']
  rw [codingDist_rerootTriple_fst hcont hformula1 u (unitInterval.symm t)
    (unitInterval.symm t')]
  have hc : circularShift m s = circularShift u (unitInterval.symm t) :=
    circShift_eq_symm_of_add hadd hst
  have hc' : circularShift m s' = circularShift u (unitInterval.symm t') :=
    circShift_eq_symm_of_add hadd hst'
  rw [hc, hc']

private lemma step5_D {x : Triple} {u my m s s' t t' : I}
    (hD : ∀ u v w : I,
      (rerootTriple u x).2.2 (v, w) = x.2.2 (circularShift u v, circularShift u w))
    (hadd : (u : ℝ) + (my : ℝ) = (m : ℝ) ∨ (u : ℝ) + (my : ℝ) = (m : ℝ) + 1)
    (hst : (t : ℝ) = ((unitInterval.symm my : I) : ℝ) - (s : ℝ))
    (hst' : (t' : ℝ) = ((unitInterval.symm my : I) : ℝ) - (s' : ℝ)) :
    (rerootTriple m x).2.2 (s, s') = reflectDist (rerootTriple u x).2.2 (t, t') := by
  simp only [reflectDist, ContinuousMap.coe_mk]
  rw [hD m s s', hD u (unitInterval.symm t) (unitInterval.symm t')]
  have hc : circularShift m s = circularShift u (unitInterval.symm t) :=
    circShift_eq_symm_of_add hadd hst
  have hc' : circularShift m s' = circularShift u (unitInterval.symm t') :=
    circShift_eq_symm_of_add hadd hst'
  rw [hc, hc']

/-! ## Density of the simple times -/

private lemma dense_qs_image {m : I} (hm : m ∈ Ioo (0 : I) 1)
    (my : I → I)
    (hmy_mem : ∀ u ∈ rationalInterior, my u ∈ Ioo (0 : I) 1)
    (hcirc : ∀ u ∈ rationalInterior, circularShift u (my u) = m) :
    Dense {q : I | ∃ u ∈ rationalInterior, q = unitInterval.symm (my u)} := by
  rw [dense_iff_exists_between]
  intro a b hab
  have habR : (a : ℝ) < (b : ℝ) := hab
  have hqs_gt : ∀ u ∈ rationalInterior, (m : ℝ) < (u : ℝ) →
      ((unitInterval.symm (my u) : I) : ℝ) = (u : ℝ) - (m : ℝ) := by
    intro u hu hu_gt
    have hadd := add_eq_or_add_eq_of_circularShift_eq (rationalInterior_subset_Ioo hu) hm
      (hmy_mem u hu) (hcirc u hu)
    have hmy := hmy_mem u hu
    have hmy0 : (0 : ℝ) < (my u : ℝ) := hmy.1
    have hmy1 : (my u : ℝ) < 1 := hmy.2
    rw [unitInterval.coe_symm_eq]
    rcases hadd with h | h
    · have : (my u : ℝ) < 0 := by linarith
      linarith
    · linarith
  have hqs_lt : ∀ u ∈ rationalInterior, (u : ℝ) < (m : ℝ) →
      ((unitInterval.symm (my u) : I) : ℝ) = (u : ℝ) - (m : ℝ) + 1 := by
    intro u hu hu_lt
    have hadd := add_eq_or_add_eq_of_circularShift_eq (rationalInterior_subset_Ioo hu) hm
      (hmy_mem u hu) (hcirc u hu)
    have hmy := hmy_mem u hu
    have hmy0 : (0 : ℝ) < (my u : ℝ) := hmy.1
    have hmy1 : (my u : ℝ) < 1 := hmy.2
    rw [unitInterval.coe_symm_eq]
    rcases hadd with h | h
    · linarith
    · have : (1 : ℝ) < (my u : ℝ) := by linarith
      linarith
  by_cases hcase : (a : ℝ) < 1 - (m : ℝ)
  · set hi : ℝ := min (b : ℝ) (1 - (m : ℝ))
    have hhi_gt : (a : ℝ) + (m : ℝ) < hi + (m : ℝ) := by
      have : (a : ℝ) < hi := lt_min habR hcase
      linarith
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hhi_gt
    have hq_gt_m : (m : ℝ) < (q : ℝ) := by
      have ha0 : (0 : ℝ) ≤ (a : ℝ) := a.2.1
      linarith
    have hq_lt_one : (q : ℝ) < 1 := by
      have hhi : hi ≤ 1 - (m : ℝ) := min_le_right _ _
      linarith
    have hq_pos : (0 : ℝ) < (q : ℝ) := lt_trans hm.1 hq_gt_m
    let u : I := ⟨(q : ℝ), hq_pos.le, hq_lt_one.le⟩
    have hu_mem : u ∈ rationalInterior :=
      ⟨q, by exact_mod_cast hq_pos, by exact_mod_cast hq_lt_one, rfl⟩
    refine ⟨unitInterval.symm (my u), ⟨u, hu_mem, rfl⟩, ?_, ?_⟩
    · have hval := hqs_gt u hu_mem (by exact hq_gt_m)
      have : (a : ℝ) < ((unitInterval.symm (my u) : I) : ℝ) := by
        rw [hval]
        linarith
      exact this
    · have hval := hqs_gt u hu_mem (by exact hq_gt_m)
      have hhi_b : hi ≤ (b : ℝ) := min_le_left _ _
      have : ((unitInterval.symm (my u) : I) : ℝ) < (b : ℝ) := by
        rw [hval]
        linarith
      exact this
  · have ha_ge : 1 - (m : ℝ) ≤ (a : ℝ) := le_of_not_gt hcase
    have hlt : (a : ℝ) + (m : ℝ) - 1 < (b : ℝ) + (m : ℝ) - 1 := by linarith
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
    have hq_pos : (0 : ℝ) < (q : ℝ) := by
      have ha0 : (0 : ℝ) ≤ (a : ℝ) := a.2.1
      linarith
    have hq_lt_m : (q : ℝ) < (m : ℝ) := by
      have hb1 : (b : ℝ) ≤ 1 := b.2.2
      linarith
    have hq_lt_one : (q : ℝ) < 1 := lt_trans hq_lt_m hm.2
    let u : I := ⟨(q : ℝ), hq_pos.le, hq_lt_one.le⟩
    have hu_mem : u ∈ rationalInterior :=
      ⟨q, by exact_mod_cast hq_pos, by exact_mod_cast hq_lt_one, rfl⟩
    refine ⟨unitInterval.symm (my u), ⟨u, hu_mem, rfl⟩, ?_, ?_⟩
    · have hval := hqs_lt u hu_mem (by exact hq_lt_m)
      have : (a : ℝ) < ((unitInterval.symm (my u) : I) : ℝ) := by
        rw [hval]
        linarith
      exact this
    · have hval := hqs_lt u hu_mem (by exact hq_lt_m)
      have : ((unitInterval.symm (my u) : I) : ℝ) < (b : ℝ) := by
        rw [hval]
        linarith
      exact this

/-! ## Main result -/

/-- **All geodesics to the point of least label are simple.** Almost surely, in a limit of the
rescaled contour, labels and distances of uniform trees, the least label is attained at one time
`m`, and in the positive code read from the time `m`, every geodesic from the point of least label
to a point is one of the simple geodesics to the times that code this point. -/
theorem IsScaledTripleLimit.ae_forall_isRadialGeodesic_eq
    {π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))}
    (h : IsScaledTripleLimit π) :
    ∀ᵐ x ∂(π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))),
      ∃ m ∈ Ioo (0 : I) 1, (∀ s, s ≠ m → x.2.1 m < x.2.1 s) ∧
        IsPositiveCode (rerootTriple m x).1 (rerootTriple m x).2.1
          (fun s t => (rerootTriple m x).2.2 (s, t)) ∧
        ∀ (s : I) (ω : ℝ → I), IsRadialGeodesic (rerootTriple m x).2.1
            (fun s t => (rerootTriple m x).2.2 (s, t)) s ω →
          ∃ s', (rerootTriple m x).2.2 (s, s') = 0 ∧
            ∀ t ∈ Icc 0 ((rerootTriple m x).2.1 s),
              (rerootTriple m x).2.2 (ω t, ancestorTime (rerootTriple m x).2.1 s' t) = 0 := by
  classical
  have hpull : ∀ᵐ x ∂(π : Measure Triple),
      ∀ u ∈ rationalInterior, GoodTriple (rerootTriple u x) :=
    (eventually_countable_ball countable_rationalInterior).2
      (fun u _ => ae_goodTriple_reroot h u (ae_goodTriple h))
  filter_upwards [ae_goodTriple h, hpull] with x hx hxAll
  obtain ⟨m, hm, hmlt, hxPos⟩ := hx.exists_min
  let e' : C(I, ℝ) := (rerootTriple m x).1
  let z' : C(I, ℝ) := (rerootTriple m x).2.1
  let D' : I → I → ℝ := fun s t => (rerootTriple m x).2.2 (s, t)
  refine ⟨m, hm, hmlt, hxPos, ?_⟩
  let my : I → I := fun u =>
    if hu : u ∈ rationalInterior then Classical.choose (hxAll u hu).exists_min else 0
  have hmy_spec : ∀ u ∈ rationalInterior,
      my u ∈ Ioo (0 : I) 1 ∧
        (∀ s, s ≠ my u → (rerootTriple u x).2.1 (my u) < (rerootTriple u x).2.1 s) ∧
        IsPositiveCode (rerootTriple (my u) (rerootTriple u x)).1
          (rerootTriple (my u) (rerootTriple u x)).2.1
          (fun s t => (rerootTriple (my u) (rerootTriple u x)).2.2 (s, t)) := by
    intro u hu
    have hmy_val : my u = Classical.choose (hxAll u hu).exists_min := by
      simp only [my]
      rw [dite_eq_left hu]
    rw [hmy_val]
    exact Classical.choose_spec (hxAll u hu).exists_min
  have hmy_mem : ∀ u ∈ rationalInterior, my u ∈ Ioo (0 : I) 1 :=
    fun u hu => (hmy_spec u hu).1
  have hmy_lt : ∀ u ∈ rationalInterior, ∀ s, s ≠ my u →
      (rerootTriple u x).2.1 (my u) < (rerootTriple u x).2.1 s :=
    fun u hu => (hmy_spec u hu).2.1
  have hcirc : ∀ u ∈ rationalInterior, circularShift u (my u) = m := by
    intro u hu
    obtain ⟨s0, hs0⟩ := exists_circularShift_eq (u := u) hm
    have hle : (rerootTriple u x).2.1 (my u) ≤ (rerootTriple u x).2.1 s0 := by
      by_cases h : s0 = my u
      · rw [h]
      · exact (hmy_lt u hu s0 h).le
    rw [hx.rerootSnd u (my u), hx.rerootSnd u s0, hs0] at hle
    have hle' : x.2.1 (circularShift u (my u)) ≤ x.2.1 m := by linarith
    by_contra hne
    have hlt := hmlt (circularShift u (my u)) hne
    linarith
  have hadd : ∀ u ∈ rationalInterior,
      (u : ℝ) + (my u : ℝ) = (m : ℝ) ∨ (u : ℝ) + (my u : ℝ) = (m : ℝ) + 1 := by
    intro u hu
    exact add_eq_or_add_eq_of_circularShift_eq (rationalInterior_subset_Ioo hu) hm
      (hmy_mem u hu) (hcirc u hu)
  let qs : I → I := fun u => unitInterval.symm (my u)
  let S : Set I := {q | ∃ u ∈ rationalInterior, q = qs u}
  have hS_dense : Dense S := dense_qs_image hm my hmy_mem hcirc
  have hleft : ∀ q ∈ S, IsLeftSimple z' D' q := by
    rintro q ⟨u, hu, rfl⟩
    have hlim : IsLimitCode (rerootTriple u x).1 (rerootTriple u x).2.1
        (rerootTriple u x).2.2 :=
      (hxAll u hu).isLimit
    have hnoRef := (hxAll u hu).noJumpReflect
    have hleft' : IsLeftSimple z' D' (unitInterval.symm (my u)) := by
      refine IsPositiveCode.isLeftSimple_of_forall_not_isRadialJump hxPos
        (m := unitInterval.symm (my u)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        (fun a₁ a₂ ω => hnoRef a₁ a₂ (unitInterval.symm (my u)) ω)
      · constructor
        · change (0 : ℝ) < 1 - (my u : ℝ)
          have hmy : (my u : ℝ) < 1 := (hmy_mem u hu).2
          linarith
        · change 1 - (my u : ℝ) < 1
          have hmy : (0 : ℝ) < (my u : ℝ) := (hmy_mem u hu).1
          linarith
      · intro s hs
        have hne : unitInterval.symm s ≠ my u := by
          intro h
          apply hs
          have := congrArg unitInterval.symm h
          simpa [unitInterval.symm_symm] using this
        have hlt := hmy_lt u hu (unitInterval.symm s) hne
        simpa [reflectPath, ContinuousMap.coe_mk, unitInterval.symm_symm] using hlt
      · simpa [reflectPath, ContinuousMap.coe_mk] using label_one_isLimitCode hlim
      · simpa [reflectPath, ContinuousMap.coe_mk] using hlim.contour_one
      · intro t ht
        have hts : unitInterval.symm t ∈ Ioo (0 : I) 1 := (symm_mem_Ioo_iff t).2 ht
        have hpos := hlim.contour_pos (unitInterval.symm t) hts
        simpa [reflectPath, ContinuousMap.coe_mk] using hpos
      · intro s t hst
        have hst' : (t : ℝ) = ((unitInterval.symm (my u) : I) : ℝ) - (s : ℝ) := by
          simpa using hst
        exact step5_z hx.rerootSnd (hcirc u hu) (hadd u hu) hst'
      · intro s t s' t' hst hst'
        have hst_t : (t : ℝ) = ((unitInterval.symm (my u) : I) : ℝ) - (s : ℝ) := by
          simpa using hst
        have hst_t' : (t' : ℝ) = ((unitInterval.symm (my u) : I) : ℝ) - (s' : ℝ) := by
          simpa using hst'
        exact step5_code hx.isLimit hx.rerootFst (hadd u hu) hst_t hst_t'
      · intro s t s' t' hst hst'
        have hst_t : (t : ℝ) = ((unitInterval.symm (my u) : I) : ℝ) - (s : ℝ) := by
          simpa using hst
        have hst_t' : (t' : ℝ) = ((unitInterval.symm (my u) : I) : ℝ) - (s' : ℝ) := by
          simpa using hst'
        exact step5_D hx.rerootDist (hadd u hu) hst_t hst_t'
    exact hleft'
  have hright : ∀ q ∈ S, IsRightSimple z' D' q := by
    rintro q ⟨u, hu, rfl⟩
    have hlim : IsLimitCode (rerootTriple u x).1 (rerootTriple u x).2.1
        (rerootTriple u x).2.2 :=
      (hxAll u hu).isLimit
    have hno := (hxAll u hu).noJump
    have hleftRef : IsLeftSimple (reflectPath z')
        (fun s t => D' (unitInterval.symm s) (unitInterval.symm t)) (my u) := by
      refine IsPositiveCode.isLeftSimple_of_forall_not_isRadialJump
        (IsPositiveCode.reflect hxPos) (m := my u) (hmy_mem u hu) (hmy_lt u hu) ?_ ?_ ?_
        ?_ ?_ ?_ (fun a₁ a₂ ω => hno a₁ a₂ (my u) ω)
      · exact hlim.label_zero
      · exact hlim.contour_zero
      · exact fun t ht => hlim.contour_pos t ht
      · intro s t hst
        exact step4_z hx.rerootSnd (hcirc u hu) (hadd u hu) hst
      · intro s t s' t' hst hst'
        exact step4_code hx.isLimit hx.rerootFst (hadd u hu) hst hst'
      · intro s t s' t' hst hst'
        exact step4_D hx.rerootDist (hadd u hu) hst hst'
    have hright' := (IsPositiveCode.isRightSimple_iff hxPos
      (unitInterval.symm (my u))).mpr ?_
    · simpa [qs] using hright'
    · simpa [unitInterval.symm_symm] using hleftRef
  intro s ω hω
  exact IsPositiveCode.exists_eq_ancestorTime hxPos hS_dense hleft hright hω

end BrownianMap

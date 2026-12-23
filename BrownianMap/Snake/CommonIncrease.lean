/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Snake.IncreaseTime
public import BrownianMap.Snake.LimitTransfer
public import BrownianMap.Snake.IncreaseWitness
public import BrownianMap.Quadrangulations.WitnessMean
public import BrownianMap.Snake.CodeLimit
public import BrownianMap.Snake.Mirror
public import BrownianMap.Snake.RerootLimit
public import BrownianMap.Snake.ExcursionRegularity
public import BGW.ContinuumTrees.Coding
public import BGW.ContinuumTrees.CodingReroot

/-!
# No common increase time in the limits of rescaled codes

We prove that almost surely, for a limit of the rescaled codes of uniform trees with increments,
the contour and the labels have no common increase time: there is no time at which both stay
above their value just after or just before that time. The proof uses the witness count of
`IncreaseWitness`, the mean bound of `WitnessMean` through `LimitTransfer`, the time reversal and
rerooting invariance of the limit law, and the absence of constant intervals in the contour.
-/

@[expose] public section

open MeasureTheory Set BGW BGW.ContinuumTrees Filter Topology
open scoped unitInterval ENNReal

namespace BrownianMap

namespace IsScaledCodeLimit

variable {μ : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))}

private noncomputable def witnessBound (n q : ℕ) (ξ δ : ℝ)
    (T : IncrementTreeWithEdges n) : ℝ≥0∞ :=
  T.1.witnessCount (2 * n - n / q) ⌊q * √n⌋₊ ⌈ξ * √n⌉₊
    ⌊√n / q⌋₊ ⌈δ * (n : ℝ) ^ (1 / 4 : ℝ)⌉₊

private def BadWitnessSet (q : ℕ) : Set (C(I, ℝ) × C(I, ℝ)) :=
  {p | ∀ ξ δ : ℝ, 0 < ξ → ξ ≤ 1 / (q : ℝ) → 0 < δ →
    ∃ U ∈ 𝓝 p, ∀ᶠ n : ℕ in atTop, ∀ T : IncrementTreeWithEdges n,
      T.scaledCode ∈ U → (n : ℝ≥0∞) / (q : ℝ≥0∞) ≤ witnessBound n q ξ δ T}

private lemma eq_zero_of_forall_ofReal_le {a : ℝ≥0∞}
    (h : ∀ ε : ℝ, 0 < ε → a ≤ ENNReal.ofReal ε) : a = 0 := by
  by_contra ha
  have hne_top : a ≠ ⊤ := by
    intro ht
    have h1 := h 1 zero_lt_one
    rw [ht] at h1
    exact absurd h1 (by simp)
  have hpos : 0 < a.toReal := ENNReal.toReal_pos ha hne_top
  have h2 := h (a.toReal / 2) (by positivity)
  have h3 : a.toReal ≤ (ENNReal.ofReal (a.toReal / 2)).toReal :=
    ENNReal.toReal_mono ENNReal.ofReal_ne_top h2
  rw [ENNReal.toReal_ofReal (by positivity)] at h3
  linarith

private lemma measure_badWitnessSet_eq_zero (hμ : IsScaledCodeLimit μ) {q : ℕ} (hq : 1 ≤ q) :
    (μ : Measure (C(I, ℝ) × C(I, ℝ))) (BadWitnessSet q) = 0 := by
  refine eq_zero_of_forall_ofReal_le fun ε hε => ?_
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hεq : 0 < ε / (q : ℝ) := by positivity
  obtain ⟨ξ, δ, hξ0, hξq, hδ0, hlin⟩ :=
    IncrementTree.exists_eventually_lintegral_witnessCount_le q hq hεq
  let B : (n : ℕ) → Set (IncrementTreeWithEdges n) := fun n =>
    {T | (n : ℝ≥0∞) / (q : ℝ≥0∞) ≤ witnessBound n q ξ δ T}
  have hB : ∀ᶠ n : ℕ in atTop,
      (uniformLaw (IncrementTreeWithEdges n) : Measure (IncrementTreeWithEdges n)) (B n) ≤
        ENNReal.ofReal ε := by
    filter_upwards [hlin, eventually_ge_atTop 1] with n hlin_n hn1
    let a : ℝ≥0∞ := (n : ℝ≥0∞) / (q : ℝ≥0∞)
    have ha_eq : a = ENNReal.ofReal ((n : ℝ) / (q : ℝ)) := by
      dsimp [a]
      rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_natCast q,
        ← ENNReal.ofReal_div_of_pos hqpos]
    have hnp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have ha_ne : a ≠ 0 := by
      rw [ha_eq]
      exact ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
    have ha_top : a ≠ ⊤ := by
      rw [ha_eq]
      exact ENNReal.ofReal_ne_top
    have hWmeas : Measurable (fun T : IncrementTreeWithEdges n => witnessBound n q ξ δ T) :=
      Measurable.of_discrete
    have hmarkov := mul_meas_ge_le_lintegral
      (μ := (uniformLaw (IncrementTreeWithEdges n) : Measure (IncrementTreeWithEdges n)))
      hWmeas a
    have hlin' : ∫⁻ T : IncrementTreeWithEdges n, witnessBound n q ξ δ T
        ∂(uniformLaw (IncrementTreeWithEdges n) : Measure (IncrementTreeWithEdges n)) ≤
        a * ENNReal.ofReal ε := by
      calc ∫⁻ T : IncrementTreeWithEdges n, witnessBound n q ξ δ T
            ∂(uniformLaw (IncrementTreeWithEdges n) : Measure (IncrementTreeWithEdges n))
          ≤ ENNReal.ofReal (ε / (q : ℝ) * (n : ℝ)) := hlin_n
        _ = a * ENNReal.ofReal ε := by
            rw [ha_eq]
            rw [show ε / (q : ℝ) * (n : ℝ) = (n : ℝ) / (q : ℝ) * ε by ring]
            rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (n : ℝ) / (q : ℝ))]
    have hle : a * (uniformLaw (IncrementTreeWithEdges n) : Measure
        (IncrementTreeWithEdges n)) (B n) ≤ a * ENNReal.ofReal ε :=
      hmarkov.trans hlin'
    exact (ENNReal.mul_le_mul_iff_right ha_ne ha_top).mp hle
  have hA : ∀ p ∈ BadWitnessSet q, ∃ U ∈ 𝓝 p, ∀ᶠ n : ℕ in atTop,
      ∀ T : IncrementTreeWithEdges n, T.scaledCode ∈ U → T ∈ B n := by
    intro p hp
    exact hp ξ δ hξ0 hξq hδ0
  exact hμ.measure_le (A := BadWitnessSet q) (B := B) (c := ENNReal.ofReal ε) hB hA

private lemma ae_not_const_on_Icc (hμ : IsScaledCodeLimit μ) :
    ∀ᵐ p ∂(μ : Measure (C(I, ℝ) × C(I, ℝ))),
      ∀ t u : I, t < u → ∃ s ∈ Icc t u, p.1 s ≠ p.1 t := by
  have hfst : (μ : Measure (C(I, ℝ) × C(I, ℝ))).map Prod.fst =
      (StandardBrownianExcursion.law : Measure C(I, ℝ)) :=
    congrArg ProbabilityMeasure.toMeasure hμ.map_fst
  have hloc : ∀ᵐ p ∂(μ : Measure (C(I, ℝ) × C(I, ℝ))),
      ∀ s ∈ Ioo (0 : I) 1, ∀ t ∈ Ioo (0 : I) 1,
        IsLocalMin p.1 s → IsLocalMin p.1 t → p.1 s = p.1 t → s = t := by
    have h := ae_excursion_localMin_injective
    rw [← hfst] at h
    exact ae_of_ae_map measurable_fst.aemeasurable h
  filter_upwards [hloc] with p hp t u htu
  by_contra hcontra
  have hconst : ∀ s ∈ Icc t u, p.1 s = p.1 t := by
    intro s hs
    by_contra hne
    exact hcontra ⟨s, hs, hne⟩
  have htR : (t : ℝ) < (u : ℝ) := Subtype.coe_lt_coe.mpr htu
  have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.property.1
  have hu1 : (u : ℝ) ≤ 1 := u.property.2
  let s₁ : I := ⟨(2 * (t : ℝ) + (u : ℝ)) / 3, by constructor <;> linarith⟩
  let s₂ : I := ⟨((t : ℝ) + 2 * (u : ℝ)) / 3, by constructor <;> linarith⟩
  have hts₁ : t < s₁ := Subtype.coe_lt_coe.mp (by dsimp [s₁]; linarith)
  have hs₁s₂ : s₁ < s₂ := Subtype.coe_lt_coe.mp (by dsimp [s₁, s₂]; linarith)
  have hs₂u : s₂ < u := Subtype.coe_lt_coe.mp (by dsimp [s₂]; linarith)
  have hs₁_tu : s₁ ∈ Icc t u := ⟨le_of_lt hts₁, le_of_lt (lt_trans hs₁s₂ hs₂u)⟩
  have hs₂_tu : s₂ ∈ Icc t u := ⟨le_of_lt (lt_trans hts₁ hs₁s₂), le_of_lt hs₂u⟩
  have hs₁0 : (0 : I) < s₁ := lt_of_le_of_lt t.property.1 hts₁
  have hs₁1 : s₁ < 1 := lt_of_lt_of_le (lt_trans hs₁s₂ hs₂u) u.property.2
  have hs₂0 : (0 : I) < s₂ := lt_trans hs₁0 hs₁s₂
  have hs₂1 : s₂ < 1 := lt_of_lt_of_le hs₂u u.property.2
  have hloc1 : IsLocalMin p.1 s₁ := by
    filter_upwards [Icc_mem_nhds hts₁ (lt_trans hs₁s₂ hs₂u)] with x hx
    rw [hconst s₁ hs₁_tu, hconst x hx]
  have hloc2 : IsLocalMin p.1 s₂ := by
    filter_upwards [Icc_mem_nhds (lt_trans hts₁ hs₁s₂) hs₂u] with x hx
    rw [hconst s₂ hs₂_tu, hconst x hx]
  have heq : p.1 s₁ = p.1 s₂ := by
    rw [hconst s₁ hs₁_tu, hconst s₂ hs₂_tu]
  have hseq : s₁ = s₂ := hp s₁ ⟨hs₁0, hs₁1⟩ s₂ ⟨hs₂0, hs₂1⟩ hloc1 hloc2 heq
  exact (ne_of_lt hs₁s₂) hseq

private lemma intervalMin_eq_left_of_le {e : C(I, ℝ)} {t s : I} (hts : t ≤ s)
    (h : ∀ r ∈ Icc t s, e t ≤ e r) :
    Coding.intervalMin e t s = e t := by
  apply le_antisymm
  · exact Coding.intervalMin_le_left e t s
  · refine Coding.le_intervalMin e t s ?_
    intro r hr
    rw [Set.uIcc_of_le hts] at hr
    exact h r hr

/-- Almost surely, the contour and the labels do not both stay above their values at a time `t` just
after `t`. -/
theorem ae_forall_not_forall_le (hμ : IsScaledCodeLimit μ) :
    ∀ᵐ p ∂(μ : Measure (C(I, ℝ) × C(I, ℝ))), ∀ t u, t < u →
      ¬ ((∀ s ∈ Icc t u, p.1 t ≤ p.1 s) ∧ ∀ s ∈ Icc t u, p.2 t ≤ p.2 s) := by
  have hbad : ∀ᵐ p ∂(μ : Measure (C(I, ℝ) × C(I, ℝ))),
      ∀ q : ℕ, 1 ≤ q → p ∉ BadWitnessSet q := by
    rw [ae_all_iff]
    intro q
    by_cases hq : 1 ≤ q
    · have h1 : ∀ᵐ p ∂(μ : Measure (C(I, ℝ) × C(I, ℝ))), p ∉ BadWitnessSet q := by
        rw [ae_iff]
        simpa using measure_badWitnessSet_eq_zero hμ hq
      filter_upwards [h1] with p hp
      exact fun _ => hp
    · exact Filter.Eventually.of_forall fun p => by simp [hq]
  have hfib := hμ.ae_forall_eq_of_codingDist_eq_zero
  have hnc := ae_not_const_on_Icc hμ
  filter_upwards [hbad, hfib, hnc] with p hbad_p hfib_p hnc_p t u htu hboth
  rcases hboth with ⟨he, hz⟩
  have hfib_tu : ∀ s ∈ Icc t u, p.1 s = p.1 t → p.2 s = p.2 t := by
    intro s hs hse
    have hts : t ≤ s := hs.1
    have hmin : Coding.intervalMin p.1 t s = p.1 t := by
      refine intervalMin_eq_left_of_le hts ?_
      intro r hr
      exact he r (Icc_subset_Icc le_rfl hs.2 hr)
    have hcd : Coding.codingDist p.1 t s = 0 := by
      rw [Coding.codingDist, hmin, hse]
      ring
    exact (hfib_p t s hcd).symm
  have hne : ∃ s ∈ Icc t u, p.1 s ≠ p.1 t := hnc_p t u htu
  obtain ⟨q, hq, hwit⟩ := exists_forall_div_le_witnessCount he hz hfib_tu hne
  exact hbad_p q hq hwit

private def RightIncrease (f : C(I, ℝ)) (t : I) : Prop :=
  ∃ u, t < u ∧ ∀ s ∈ Icc t u, f t ≤ f s

private def LeftIncrease (f : C(I, ℝ)) (t : I) : Prop :=
  ∃ u, u < t ∧ ∀ s ∈ Icc u t, f t ≤ f s

private noncomputable def symmCode (p : C(I, ℝ) × C(I, ℝ)) : C(I, ℝ) × C(I, ℝ) :=
  (p.1.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩,
   p.2.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩)

private lemma continuous_symmCode : Continuous symmCode := by
  have h : Continuous (fun g : C(I, ℝ) =>
      g.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩) :=
    ContinuousMap.continuous_precomp _
  exact (h.comp continuous_fst).prodMk (h.comp continuous_snd)

private lemma rightIncrease_comp_symm_iff_leftIncrease (f : C(I, ℝ)) (t : I) :
    RightIncrease (f.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩) t ↔
      LeftIncrease f (unitInterval.symm t) := by
  constructor
  · rintro ⟨u, htu, h⟩
    refine ⟨unitInterval.symm u, unitInterval.symm_lt_symm.mpr htu, ?_⟩
    intro x hx
    have hs : unitInterval.symm x ∈ Icc t u := by
      constructor
      · exact unitInterval.le_symm_comm.mp hx.2
      · simpa [unitInterval.symm_symm] using
          (unitInterval.symm_le_symm (i := x) (j := unitInterval.symm u)).mpr hx.1
    have hle := h (unitInterval.symm x) hs
    simpa [ContinuousMap.comp_apply, unitInterval.symm_symm] using hle
  · rintro ⟨v, hvt, h⟩
    refine ⟨unitInterval.symm v, ?_, ?_⟩
    · simpa [unitInterval.symm_symm] using
        (unitInterval.symm_lt_symm (i := unitInterval.symm t) (j := v)).mpr hvt
    · intro s hs
      have hx : unitInterval.symm s ∈ Icc v (unitInterval.symm t) := by
        constructor
        · exact unitInterval.le_symm_comm.mp hs.2
        · simpa [unitInterval.symm_symm] using
            (unitInterval.symm_le_symm (i := s) (j := t)).mpr hs.1
      have hle := h (unitInterval.symm s) hx
      simpa [ContinuousMap.comp_apply, unitInterval.symm_symm] using hle

private lemma leftIncrease_comp_symm_iff_rightIncrease (f : C(I, ℝ)) (t : I) :
    LeftIncrease (f.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩) t ↔
      RightIncrease f (unitInterval.symm t) := by
  constructor
  · rintro ⟨v, hvt, h⟩
    refine ⟨unitInterval.symm v, ?_, ?_⟩
    · exact unitInterval.symm_lt_symm.mpr hvt
    · intro x hx
      have hs : unitInterval.symm x ∈ Icc v t := by
        constructor
        · exact unitInterval.le_symm_comm.mp hx.2
        · simpa [unitInterval.symm_symm] using
            (unitInterval.symm_le_symm (i := x) (j := unitInterval.symm t)).mpr hx.1
      have hle := h (unitInterval.symm x) hs
      simpa [ContinuousMap.comp_apply, unitInterval.symm_symm] using hle
  · rintro ⟨u, hu, h⟩
    refine ⟨unitInterval.symm u, ?_, ?_⟩
    · have h' : unitInterval.symm t < unitInterval.symm (unitInterval.symm u) := by
        simpa using hu
      simpa [unitInterval.symm_symm] using unitInterval.lt_symm_comm.mp h'
    · intro s hs
      have hx : unitInterval.symm s ∈ Icc (unitInterval.symm t) u := by
        constructor
        · exact (unitInterval.symm_le_symm (i := t) (j := s)).mpr hs.2
        · simpa [unitInterval.symm_symm] using
            (unitInterval.symm_le_symm (i := s) (j := unitInterval.symm u)).mpr hs.1
      have hle := h (unitInterval.symm s) hx
      simpa [ContinuousMap.comp_apply, unitInterval.symm_symm] using hle

private def NoRightLeft (p : C(I, ℝ) × C(I, ℝ)) : Prop :=
  ∀ t : I, ¬ (RightIncrease p.1 t ∧ LeftIncrease p.2 t)

private def NoLeftRight (p : C(I, ℝ) × C(I, ℝ)) : Prop :=
  ∀ t : I, ¬ (LeftIncrease p.1 t ∧ RightIncrease p.2 t)

private lemma noRightLeft_symmCode_iff (p : C(I, ℝ) × C(I, ℝ)) :
    NoRightLeft (symmCode p) ↔ NoLeftRight p := by
  constructor
  · intro h t hLR
    apply h (unitInterval.symm t)
    constructor
    · rw [show (symmCode p).1 =
          p.1.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩ from rfl]
      rw [rightIncrease_comp_symm_iff_leftIncrease p.1 (unitInterval.symm t)]
      simpa [unitInterval.symm_symm] using hLR.1
    · rw [show (symmCode p).2 =
          p.2.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩ from rfl]
      rw [leftIncrease_comp_symm_iff_rightIncrease p.2 (unitInterval.symm t)]
      simpa [unitInterval.symm_symm] using hLR.2
  · intro h t hRL
    apply h (unitInterval.symm t)
    exact ⟨(rightIncrease_comp_symm_iff_leftIncrease p.1 t).mp hRL.1,
      (leftIncrease_comp_symm_iff_rightIncrease p.2 t).mp hRL.2⟩

private lemma ae_forall_not_left_left (hμ : IsScaledCodeLimit μ) :
    ∀ᵐ p ∂(μ : Measure (C(I, ℝ) × C(I, ℝ))),
      ∀ t : I, ¬ (LeftIncrease p.1 t ∧ LeftIncrease p.2 t) := by
  have hmain := ae_forall_not_forall_le hμ
  have hcomp : ∀ᵐ p ∂(μ : Measure (C(I, ℝ) × C(I, ℝ))),
      ∀ t u, t < u →
        ¬ ((∀ s ∈ Icc t u, (symmCode p).1 t ≤ (symmCode p).1 s) ∧
           ∀ s ∈ Icc t u, (symmCode p).2 t ≤ (symmCode p).2 s) := by
    have hmap : (μ : Measure (C(I, ℝ) × C(I, ℝ))).map symmCode =
        (μ : Measure (C(I, ℝ) × C(I, ℝ))) :=
      congrArg ProbabilityMeasure.toMeasure hμ.map_symm
    have h' : ∀ᵐ q ∂((μ : Measure (C(I, ℝ) × C(I, ℝ))).map symmCode),
        ∀ t u, t < u →
          ¬ ((∀ s ∈ Icc t u, q.1 t ≤ q.1 s) ∧
             ∀ s ∈ Icc t u, q.2 t ≤ q.2 s) := by
      rw [hmap]
      exact hmain
    exact ae_of_ae_map continuous_symmCode.measurable.aemeasurable h'
  filter_upwards [hcomp] with p hp t hboth
  rcases hboth with ⟨⟨v₁, hv₁, h₁⟩, ⟨v₂, hv₂, h₂⟩⟩
  let v : I := max v₁ v₂
  have hvt : v < t := max_lt hv₁ hv₂
  have hv₁_le : v₁ ≤ v := le_max_left _ _
  have hv₂_le : v₂ ≤ v := le_max_right _ _
  have hcontra := hp (unitInterval.symm t) (unitInterval.symm v)
    (unitInterval.symm_lt_symm.mpr hvt)
  apply hcontra
  constructor
  · intro s' hs'
    have hs : unitInterval.symm s' ∈ Icc v t := by
      constructor
      · exact unitInterval.le_symm_comm.mpr hs'.2
      · simpa [unitInterval.symm_symm] using
          (unitInterval.symm_le_symm (i := s') (j := unitInterval.symm t)).mpr hs'.1
    have hle := h₁ (unitInterval.symm s') ⟨le_trans hv₁_le hs.1, hs.2⟩
    simpa [symmCode, ContinuousMap.comp_apply, unitInterval.symm_symm] using hle
  · intro s' hs'
    have hs : unitInterval.symm s' ∈ Icc v t := by
      constructor
      · exact unitInterval.le_symm_comm.mpr hs'.2
      · simpa [unitInterval.symm_symm] using
          (unitInterval.symm_le_symm (i := s') (j := unitInterval.symm t)).mpr hs'.1
    have hle := h₂ (unitInterval.symm s') ⟨le_trans hv₂_le hs.1, hs.2⟩
    simpa [symmCode, ContinuousMap.comp_apply, unitInterval.symm_symm] using hle

private lemma ae_noLeftRight_of_ae_noRightLeft (hμ : IsScaledCodeLimit μ)
    (h : ∀ᵐ p ∂(μ : Measure (C(I, ℝ) × C(I, ℝ))), NoRightLeft p) :
    ∀ᵐ p ∂(μ : Measure (C(I, ℝ) × C(I, ℝ))), NoLeftRight p := by
  have hmap : (μ : Measure (C(I, ℝ) × C(I, ℝ))).map symmCode =
      (μ : Measure (C(I, ℝ) × C(I, ℝ))) :=
    congrArg ProbabilityMeasure.toMeasure hμ.map_symm
  have h' : ∀ᵐ p ∂((μ : Measure (C(I, ℝ) × C(I, ℝ))).map symmCode), NoRightLeft p := by
    rw [hmap]
    exact h
  have h'' : ∀ᵐ p ∂(μ : Measure (C(I, ℝ) × C(I, ℝ))), NoRightLeft (symmCode p) :=
    ae_of_ae_map continuous_symmCode.measurable.aemeasurable h'
  filter_upwards [h''] with p hp
  exact (noRightLeft_symmCode_iff p).mp hp

private noncomputable def rerootCodeAt (hμ : IsScaledCodeLimit μ) (u : I) :
    (C(I, ℝ) × C(I, ℝ)) → (C(I, ℝ) × C(I, ℝ)) :=
  Classical.choose (hμ.exists_map_reroot_eq u)

private lemma rerootCodeAt_measurable (hμ : IsScaledCodeLimit μ) (u : I) :
    Measurable (rerootCodeAt hμ u) :=
  (Classical.choose_spec (hμ.exists_map_reroot_eq u)).1

private lemma rerootCodeAt_map (hμ : IsScaledCodeLimit μ) (u : I) :
    μ.map (rerootCodeAt hμ u) = μ :=
  (Classical.choose_spec (hμ.exists_map_reroot_eq u)).2.1

private lemma rerootCodeAt_form (hμ : IsScaledCodeLimit μ) (u : I) :
    ∀ᵐ p ∂(μ : Measure (C(I, ℝ) × C(I, ℝ))), ∀ s : I,
      (rerootCodeAt hμ u p).1 s =
          Coding.codingDist p.1 u (Coding.circularShift u s) ∧
        (rerootCodeAt hμ u p).2 s =
          p.2 (Coding.circularShift u s) - p.2 u :=
  (Classical.choose_spec (hμ.exists_map_reroot_eq u)).2.2

private lemma codingDist_le_of_interval {e : C(I, ℝ)} {t u t' : I}
    (htu : t ≤ u) (ht'u : t' ≤ u)
    (he : ∀ s ∈ Icc t u, e t ≤ e s) (ht' : t' ≤ t) :
    Coding.codingDist e u t ≤ Coding.codingDist e u t' := by
  have hmin_tu : Coding.intervalMin e t u = e t := intervalMin_eq_left_of_le htu he
  have hm_t : Coding.intervalMin e t' u ≤ e t := by
    have hmem : t ∈ Set.uIcc t' u := by
      rw [Set.uIcc_of_le ht'u]
      exact ⟨ht', htu⟩
    exact Coding.intervalMin_le e t' u hmem
  have hm_t' : Coding.intervalMin e t' u ≤ e t' := Coding.intervalMin_le_left e t' u
  have hdist_t : Coding.codingDist e u t = e u - e t := by
    rw [Coding.codingDist, Coding.intervalMin_comm e u t, hmin_tu]
    ring
  have hdist_t' : Coding.codingDist e u t' = e u + e t' - 2 * Coding.intervalMin e t' u := by
    rw [Coding.codingDist, Coding.intervalMin_comm e u t']
  rw [hdist_t, hdist_t']
  linarith

private lemma not_right_left {D : Set I} (hDd : Dense D) {hμ : IsScaledCodeLimit μ}
    {p : C(I, ℝ) × C(I, ℝ)}
    (hform : ∀ u ∈ D, ∀ s : I,
      (rerootCodeAt hμ u p).1 s =
          Coding.codingDist p.1 u (Coding.circularShift u s) ∧
        (rerootCodeAt hμ u p).2 s =
          p.2 (Coding.circularShift u s) - p.2 u)
    (hleft : ∀ u ∈ D, ∀ t : I,
      ¬ (LeftIncrease (rerootCodeAt hμ u p).1 t ∧
         LeftIncrease (rerootCodeAt hμ u p).2 t)) :
    NoRightLeft p := by
  intro t hRL
  rcases hRL with ⟨⟨u₀, htu₀, he_le⟩, ⟨v₀, hv₀t, hz_le⟩⟩
  obtain ⟨mid, hmid_lo, hmid_hi⟩ := exists_between htu₀
  obtain ⟨u, ⟨htu, huu₀⟩, huD⟩ :=
    hDd.inter_open_nonempty (Ioo t u₀) isOpen_Ioo ⟨mid, hmid_lo, hmid_hi⟩
  have htR : (t : ℝ) < (u : ℝ) := Subtype.coe_lt_coe.mpr htu
  have hu1 : (u : ℝ) ≤ 1 := u.property.2
  have ht1 : (t : ℝ) < 1 := lt_of_lt_of_le htR hu1
  have htv : (t : ℝ) - (v₀ : ℝ) > 0 := by
    have : (v₀ : ℝ) < (t : ℝ) := Subtype.coe_lt_coe.mpr hv₀t
    linarith
  have htpos : 0 < (t : ℝ) := by
    have : (v₀ : ℝ) < (t : ℝ) := Subtype.coe_lt_coe.mpr hv₀t
    linarith [v₀.property.1]
  let s₀ : I := ⟨1 - ((u : ℝ) - (t : ℝ)), by
    constructor
    · linarith
    · linarith⟩
  have hs₀_pos : (0 : I) < s₀ := by
    apply Subtype.coe_lt_coe.mp
    dsimp [s₀]
    linarith
  have hs₀_pos_r : (0 : ℝ) < (s₀ : ℝ) := Subtype.coe_lt_coe.mp hs₀_pos
  have hcirc_s₀ : Coding.circularShift u s₀ = t := by
    apply Subtype.ext
    change Int.fract ((u : ℝ) + (s₀ : ℝ)) = (t : ℝ)
    have hsum : (u : ℝ) + (s₀ : ℝ) = (t : ℝ) + 1 := by
      dsimp [s₀]; ring
    rw [hsum, Int.fract_add_one, Int.fract_eq_self.mpr ⟨t.property.1, ht1⟩]
  let r : ℝ := min ((t : ℝ) - (v₀ : ℝ)) (s₀ : ℝ)
  have hr_pos : 0 < r := lt_min htv hs₀_pos_r
  have hr_le_s₀ : r ≤ (s₀ : ℝ) := min_le_right _ _
  have hr_le_tv : r ≤ (t : ℝ) - (v₀ : ℝ) := min_le_left _ _
  let s₁ : I := ⟨(s₀ : ℝ) - r, by
    constructor
    · linarith
    · have hs₀_le : (s₀ : ℝ) ≤ 1 := s₀.property.2
      linarith⟩
  have hs₁_lt_s₀ : s₁ < s₀ := by
    apply Subtype.coe_lt_coe.mp
    dsimp [s₁]
    linarith
  have hd_nonneg : ∀ s ∈ Icc s₁ s₀, (0 : ℝ) ≤ (s₀ : ℝ) - (s : ℝ) := by
    intro s hs
    have hle : s ≤ s₀ := hs.2
    have hle' : (s : ℝ) ≤ (s₀ : ℝ) := Subtype.coe_le_coe.mpr hle
    linarith
  have hd_le_r : ∀ s ∈ Icc s₁ s₀, (s₀ : ℝ) - (s : ℝ) ≤ r := by
    intro s hs
    have hle : s₁ ≤ s := hs.1
    have hle' : (s₁ : ℝ) ≤ (s : ℝ) := Subtype.coe_le_coe.mpr hle
    dsimp [s₁] at hle'
    linarith
  have ht'_mem : ∀ s ∈ Icc s₁ s₀,
      (0 : ℝ) ≤ (t : ℝ) - ((s₀ : ℝ) - (s : ℝ)) ∧
        (t : ℝ) - ((s₀ : ℝ) - (s : ℝ)) ≤ 1 := by
    intro s hs
    have h1 : (v₀ : ℝ) ≤ (t : ℝ) - ((s₀ : ℝ) - (s : ℝ)) := by
      linarith [hd_le_r s hs, hr_le_tv]
    have h2 : (t : ℝ) - ((s₀ : ℝ) - (s : ℝ)) ≤ (t : ℝ) := by
      linarith [hd_nonneg s hs]
    exact ⟨le_trans v₀.property.1 h1, le_trans h2 t.property.2⟩
  have hcirc_eq : ∀ (s : I) (hs : s ∈ Icc s₁ s₀),
      Coding.circularShift u s =
        (⟨(t : ℝ) - ((s₀ : ℝ) - (s : ℝ)), ht'_mem s hs⟩ : I) := by
    intro s hs
    apply Subtype.ext
    change Int.fract ((u : ℝ) + (s : ℝ)) = (t : ℝ) - ((s₀ : ℝ) - (s : ℝ))
    have hsum : (u : ℝ) + (s : ℝ) =
        ((t : ℝ) - ((s₀ : ℝ) - (s : ℝ))) + 1 := by
      have h1 : (u : ℝ) + (s₀ : ℝ) = (t : ℝ) + 1 := by
        dsimp [s₀]; ring
      linarith
    have hge : (0 : ℝ) ≤ (t : ℝ) - ((s₀ : ℝ) - (s : ℝ)) := (ht'_mem s hs).1
    have hlt : (t : ℝ) - ((s₀ : ℝ) - (s : ℝ)) < 1 := by
      linarith [hd_nonneg s hs, ht1]
    rw [hsum, Int.fract_add_one, Int.fract_eq_self.mpr ⟨hge, hlt⟩]
  have ht'_Icc : ∀ s (hs : s ∈ Icc s₁ s₀),
      (⟨(t : ℝ) - ((s₀ : ℝ) - (s : ℝ)), ht'_mem s hs⟩ : I) ∈ Icc v₀ t := by
    intro s hs
    constructor
    · apply Subtype.coe_le_coe.mp
      linarith [hd_le_r s hs, hr_le_tv]
    · apply Subtype.coe_le_coe.mp
      linarith [hd_nonneg s hs]
  have hlabel_left : LeftIncrease (rerootCodeAt hμ u p).2 s₀ := by
    refine ⟨s₁, hs₁_lt_s₀, ?_⟩
    intro s hs
    rw [(hform u huD s₀).2, (hform u huD s).2, hcirc_s₀, hcirc_eq s hs]
    have hz := hz_le _ (ht'_Icc s hs)
    linarith
  have hcontour_left : LeftIncrease (rerootCodeAt hμ u p).1 s₀ := by
    refine ⟨s₁, hs₁_lt_s₀, ?_⟩
    intro s hs
    rw [(hform u huD s₀).1, (hform u huD s).1, hcirc_s₀, hcirc_eq s hs]
    have hle_tu : t ≤ u := le_of_lt htu
    have ht'_le_u : (⟨(t : ℝ) - ((s₀ : ℝ) - (s : ℝ)), ht'_mem s hs⟩ : I) ≤ u := by
      apply Subtype.coe_le_coe.mp
      have h2 : (t : ℝ) - ((s₀ : ℝ) - (s : ℝ)) ≤ (t : ℝ) := by
        linarith [hd_nonneg s hs]
      linarith [Subtype.coe_le_coe.mpr hle_tu]
    have he_tu : ∀ x ∈ Icc t u, p.1 t ≤ p.1 x := fun x hx =>
      he_le x (Icc_subset_Icc le_rfl huu₀.le hx)
    have ht'_le_t : (⟨(t : ℝ) - ((s₀ : ℝ) - (s : ℝ)), ht'_mem s hs⟩ : I) ≤ t := by
      apply Subtype.coe_le_coe.mp
      linarith [hd_nonneg s hs]
    exact codingDist_le_of_interval hle_tu ht'_le_u he_tu ht'_le_t
  exact hleft u huD s₀ ⟨hcontour_left, hlabel_left⟩

private lemma ae_noRightLeft (hμ : IsScaledCodeLimit μ) :
    ∀ᵐ p ∂(μ : Measure (C(I, ℝ) × C(I, ℝ))), NoRightLeft p := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense I
  have : Countable D := hDc
  have hleft := ae_forall_not_left_left hμ
  have hform : ∀ᵐ p ∂(μ : Measure (C(I, ℝ) × C(I, ℝ))),
      ∀ u : D, ∀ s : I,
        (rerootCodeAt hμ u.1 p).1 s =
            Coding.codingDist p.1 u.1 (Coding.circularShift u.1 s) ∧
          (rerootCodeAt hμ u.1 p).2 s =
            p.2 (Coding.circularShift u.1 s) - p.2 u.1 := by
    rw [ae_all_iff]
    intro u
    exact rerootCodeAt_form hμ u.1
  have hleftD : ∀ᵐ p ∂(μ : Measure (C(I, ℝ) × C(I, ℝ))),
      ∀ u : D, ∀ t : I,
        ¬ (LeftIncrease (rerootCodeAt hμ u.1 p).1 t ∧
           LeftIncrease (rerootCodeAt hμ u.1 p).2 t) := by
    rw [ae_all_iff]
    intro u
    have hmap : (μ : Measure (C(I, ℝ) × C(I, ℝ))).map (rerootCodeAt hμ u.1) =
        (μ : Measure (C(I, ℝ) × C(I, ℝ))) :=
      congrArg ProbabilityMeasure.toMeasure (rerootCodeAt_map hμ u.1)
    have h' : ∀ᵐ q ∂((μ : Measure (C(I, ℝ) × C(I, ℝ))).map (rerootCodeAt hμ u.1)),
        ∀ t : I, ¬ (LeftIncrease q.1 t ∧ LeftIncrease q.2 t) := by
      rw [hmap]
      exact hleft
    exact ae_of_ae_map (rerootCodeAt_measurable hμ u.1).aemeasurable h'
  filter_upwards [hform, hleftD] with p hform_p hleft_p
  exact not_right_left hDd
    (fun u hu s => hform_p ⟨u, hu⟩ s)
    (fun u hu t => hleft_p ⟨u, hu⟩ t)

/-- **The contour and the labels have no common increase time**, almost surely. -/
theorem ae_forall_not_isIncreaseTime (hμ : IsScaledCodeLimit μ) :
    ∀ᵐ p ∂(μ : Measure (C(I, ℝ) × C(I, ℝ))),
      ∀ t, ¬ (IsIncreaseTime p.1 t ∧ IsIncreaseTime p.2 t) := by
  have hRR := ae_forall_not_forall_le hμ
  have hLL := ae_forall_not_left_left hμ
  have hRL := ae_noRightLeft hμ
  have hLR := ae_noLeftRight_of_ae_noRightLeft hμ hRL
  filter_upwards [hRR, hLL, hRL, hLR] with p hRRp hLLp hRLp hLRp t hboth
  rcases hboth with ⟨h1, h2⟩
  rcases h1 with h1R | h1L
  · rcases h2 with h2R | h2L
    · rcases h1R with ⟨u₁, hu₁, h₁⟩
      rcases h2R with ⟨u₂, hu₂, h₂⟩
      let u := min u₁ u₂
      have htu : t < u := lt_min hu₁ hu₂
      exact hRRp t u htu
        ⟨fun s hs => h₁ s ⟨hs.1, le_trans hs.2 (min_le_left _ _)⟩,
         fun s hs => h₂ s ⟨hs.1, le_trans hs.2 (min_le_right _ _)⟩⟩
    · exact hRLp t ⟨h1R, h2L⟩
  · rcases h2 with h2R | h2L
    · exact hLRp t ⟨h1L, h2R⟩
    · exact hLLp t ⟨h1L, h2L⟩

end IsScaledCodeLimit

end BrownianMap

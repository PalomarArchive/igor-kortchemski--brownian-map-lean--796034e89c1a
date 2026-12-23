/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Identification.LimitCode
public import BrownianMap.Limits.TripleLaw
public import BrownianMap.Limits.DistanceTable
public import BrownianMap.Limits.Separation
public import BrownianMap.Quadrangulations.CornerSeparation
public import BrownianMap.Geometry.TreePath
public import BrownianMap.Snake.LimitArcs
public import BrownianMap.Snake.CommonIncrease
public import BrownianMap.Snake.ComponentMass
public import BrownianMap.Snake.UniqueMinimumTime
public import BrownianMap.Snake.ExcursionRegularity

/-!
# Limits of uniform labelled trees are limit codes

We show that almost every element of a limit of the rescaled contour, labels and distances of
uniform trees has the properties of a limit code.
-/

@[expose] public section

open Filter MeasureTheory Set Topology BGW.ContinuumTrees BGW.ContinuumTrees.Coding
open scoped unitInterval

namespace BrownianMap

private lemma eq_intervalMin_of_codingDist_eq_zero' {e : C(I, ℝ)} {s t : I}
    (h : codingDist e s t = 0) :
    e s = intervalMin e s t ∧ e t = intervalMin e s t := by
  have hl := intervalMin_le_left e s t
  have hr := intervalMin_le_right e s t
  dsimp [codingDist] at h
  constructor <;> linarith

private lemma codingDist_eq_zero_of_intervalMin_eq {e : C(I, ℝ)} {s r t : I}
    (hsr : s ≤ r) (hrt : r ≤ t) (hmin : ∀ u ∈ Set.uIcc s t, e s ≤ e u)
    (her : e r = e s) (het : e t = e s) :
    codingDist e s r = 0 ∧ codingDist e r t = 0 := by
  have hl : ∀ u ∈ Set.uIcc s r, e s ≤ e u := by
    intro u hu
    rw [Set.uIcc_of_le hsr] at hu
    exact hmin u (by
      rw [Set.uIcc_of_le (hsr.trans hrt)]
      exact ⟨hu.1, hu.2.trans hrt⟩)
  have hr : ∀ u ∈ Set.uIcc r t, e r ≤ e u := by
    intro u hu
    rw [Set.uIcc_of_le hrt] at hu
    rw [her]
    exact hmin u (by
      rw [Set.uIcc_of_le (hsr.trans hrt)]
      exact ⟨hsr.trans hu.1, hu.2⟩)
  have hmin_sr : intervalMin e s r = e s :=
    le_antisymm (intervalMin_le_left e s r) (le_intervalMin e s r hl)
  have hmin_rt : intervalMin e r t = e r :=
    le_antisymm (intervalMin_le_left e r t) (le_intervalMin e r t hr)
  constructor
  · dsimp [codingDist]
    rw [hmin_sr, her]
    ring
  · dsimp [codingDist]
    rw [hmin_rt, het, ← her]
    ring

private lemma finite_of_not_four_visits {e : C(I, ℝ)}
    (hnfv : ∀ a b c d : I, a < b → b < c → c < d →
      ¬ (codingDist e a b = 0 ∧ codingDist e b c = 0 ∧ codingDist e c d = 0)) :
    ∀ s t : I, s < t → codingDist e s t = 0 →
      {r | s < r ∧ r < t ∧ e r = e s}.Finite := by
  intro s t _ hcd
  have hstm := eq_intervalMin_of_codingDist_eq_zero' hcd
  have hmin : ∀ u ∈ Set.uIcc s t, e s ≤ e u := by
    intro u hu
    rw [hstm.1]
    exact intervalMin_le e s t hu
  have hzero : ∀ r : I, s < r → r < t → e r = e s →
      codingDist e s r = 0 ∧ codingDist e r t = 0 := by
    intro r hsr hrt her
    have het : e t = e s := by rw [hstm.2, hstm.1]
    exact codingDist_eq_zero_of_intervalMin_eq (le_of_lt hsr) (le_of_lt hrt) hmin her het
  refine Set.Subsingleton.finite ?_
  intro r hr r' hr'
  by_contra hne
  have hgrow : ∀ u v : I, s < u → u < v → v < t → e u = e s → e v = e s →
      codingDist e u v = 0 := by
    intro u v hsu huv hvt heu hev
    have hmin_uv : intervalMin e u v = e u := by
      apply le_antisymm (intervalMin_le_left e u v)
      apply le_intervalMin
      intro w hw
      rw [Set.uIcc_of_le (le_of_lt huv)] at hw
      rw [heu]
      exact hmin w (by
        rw [Set.uIcc_of_le (le_of_lt (lt_trans (lt_trans hsu huv) hvt))]
        exact ⟨le_trans (le_of_lt hsu) hw.1, le_trans hw.2 (le_of_lt hvt)⟩)
    dsimp [codingDist]
    rw [hmin_uv, heu, hev]
    ring
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have h1 := hzero r hr.1 hr.2.1 hr.2.2
    have h2 := hzero r' hr'.1 hr'.2.1 hr'.2.2
    have hrr' := hgrow r r' hr.1 hlt hr'.2.1 hr.2.2 hr'.2.2
    exact hnfv s r r' t hr.1 hlt hr'.2.1 ⟨h1.1, hrr', h2.2⟩
  · have h1 := hzero r' hr'.1 hr'.2.1 hr'.2.2
    have h2 := hzero r hr.1 hr.2.1 hr.2.2
    have hrr' := hgrow r' r hr'.1 hlt hr.2.1 hr'.2.2 hr.2.2
    exact hnfv s r' r t hr'.1 hlt hr.2.1 ⟨h1.1, hrr', h2.2⟩

private lemma sub_le_of_codingDist_add_eq {e z : C(I, ℝ)} {D : C(I × I, ℝ)}
    (hDT : IsDistanceTableLimit e z D)
    (hZeq : ∀ s t : I, codingDist e s t = 0 → z s = z t)
    {s r t : I} (h : codingDist e s r + codingDist e r t = codingDist e s t) :
    z s + z t - 2 * z r ≤ D (s, t) := by
  rcases le_total s t with hst | hts
  · obtain ⟨r', hrr', hsr', hr't, hmin⟩ :=
      exists_eq_intervalMin_of_codingDist_add_eq (e := e) hst h
    have hzrr' : z r = z r' := hZeq r r' hrr'
    have hle := IsDistanceTableLimit.sub_le_of_intervalMin_eq hDT hZeq hsr' hr't hmin
    rwa [← hzrr'] at hle
  · have hcomm : codingDist e t r + codingDist e r s = codingDist e t s := by
      rw [codingDist_comm e t r, codingDist_comm e r s, codingDist_comm e t s]
      linarith
    obtain ⟨r', hrr', htr', hr's, hmin⟩ :=
      exists_eq_intervalMin_of_codingDist_add_eq (e := e) hts hcomm
    have hzrr' : z r = z r' := hZeq r r' hrr'
    have hle := IsDistanceTableLimit.sub_le_of_intervalMin_eq hDT hZeq htr' hr's hmin
    have hsymm : D (t, s) = D (s, t) :=
      (IsDistanceTableLimit.isPseudoDist hDT).symm t s
    rw [hsymm, ← hzrr'] at hle
    linarith

private lemma isSeparated_of_scaledTriple_tendsto {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (T : ∀ k, IncrementTreeWithEdges (φ k))
    {x : C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)}
    (hT : Tendsto (fun k => (T k).scaledTriple) atTop (𝓝 x)) :
    IsSeparated x.1 x.2.1 x.2.2 := by
  let ψ : ℕ → ℕ := fun k => φ (k + 1)
  let U : ∀ k, IncrementTreeWithEdges (ψ k) := fun k => T (k + 1)
  let N : ℕ → ℕ := fun k => 2 * ψ k
  let H : ℕ → ℕ → ℕ := fun k i => ((U k).1.contourHeights 0).getD i 0
  let ℓ : ℕ → ℕ → ℤ := fun k i => ((U k).1.contourLabels 0).getD i 0
  let d : ℕ → ℕ → ℕ → ℕ := fun k i j => (U k).1.mapDist i j
  let a : ℕ → ℝ := fun k => (√(2 * ψ k))⁻¹
  let b : ℕ → ℝ := fun k => distanceScale (ψ k)
  have hψ : Tendsto ψ atTop atTop :=
    hφ.tendsto_atTop.comp (Filter.tendsto_add_atTop_nat 1)
  have hφ1 : 1 ≤ φ 1 := by
    have h0 : 0 < φ 1 := lt_of_le_of_lt (Nat.zero_le _) (hφ (show (0 : ℕ) < 1 by norm_num))
    omega
  have hk0 : ∀ k, 1 ≤ ψ k := by
    intro k
    exact le_trans hφ1 (hφ.monotone (by omega : 1 ≤ k + 1))
  have hN : Tendsto N atTop atTop := by
    rw [Filter.tendsto_atTop] at hψ ⊢
    intro q
    filter_upwards [hψ q] with n hn
    dsimp [N]
    omega
  have ha : ∀ k, 0 < a k := by
    intro k
    have hψk : (1 : ℝ) ≤ (ψ k : ℝ) := by exact_mod_cast hk0 k
    dsimp [a]
    exact inv_pos.mpr (Real.sqrt_pos_of_pos (by linarith))
  have hb : ∀ k, 0 < b k := by
    intro k
    have hψk : (0 : ℝ) < (ψ k : ℝ) := by
      have := hk0 k
      exact_mod_cast (show 0 < ψ k by omega)
    unfold b distanceScale
    exact Real.rpow_pos_of_pos (div_pos (by norm_num) (mul_pos (by norm_num) hψk)) _
  have hsep : ∀ k, IsSeparatedTable (N k) (H k) (ℓ k) (d k) := by
    intro k
    have hnum : (U k).1.numNodes = ψ k := (U k).2
    simpa [N, H, ℓ, d, hnum] using IncrementTree.isSeparatedTable (U k).1
  have hT' : Tendsto (fun k => (U k).scaledTriple) atTop (𝓝 x) :=
    hT.comp (Filter.tendsto_add_atTop_nat 1)
  rw [Prod.tendsto_iff] at hT'
  obtain ⟨hT1, hT2⟩ := hT'
  rw [Prod.tendsto_iff] at hT2
  obtain ⟨hTz, hTD⟩ := hT2
  have he : Tendsto (fun k => a k • interpolate (N k) fun i => (H k i : ℝ))
      atTop (𝓝 x.1) := by
    refine hT1.congr fun k => ?_
    change (U k).scaledContour = a k • interpolate (N k) fun i => (H k i : ℝ)
    rw [IncrementTreeWithEdges.scaledContour, IncrementTreeWithEdges.contourFunction_plane]
  have hz : Tendsto (fun k => b k • interpolate (N k) fun i => (ℓ k i : ℝ))
      atTop (𝓝 x.2.1) := by
    refine hTz.congr fun k => ?_
    change (U k).scaledLabels = b k • interpolate (N k) fun i => (ℓ k i : ℝ)
    rw [IncrementTreeWithEdges.scaledLabels]
    rfl
  have hD : Tendsto (fun k => b k • interpolate₂ (N k) fun i j => (d k i j : ℝ))
      atTop (𝓝 x.2.2) := by
    refine hTD.congr fun k => ?_
    rfl
  exact isSeparated_of_tendsto hsep hN ha hb he hz hD

/-- **Limits of uniform labelled trees are limit codes.** Almost every element of a limit of the
rescaled contour, labels and distances of uniform trees has the properties of a limit code. -/
theorem IsScaledTripleLimit.ae_isLimitCode
    {π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))}
    (h : IsScaledTripleLimit π) :
    ∀ᵐ x ∂(π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))), IsLimitCode x.1 x.2.1 x.2.2 := by
  let proj : C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ) → C(I, ℝ) × C(I, ℝ) :=
    fun x => (x.1, x.2.1)
  let μ : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ)) := π.map proj
  have hμ : IsScaledCodeLimit μ := h.isScaledCodeLimit
  have hproj : Measurable proj :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hmap : Measure.map proj (π : Measure _) = (μ : Measure _) :=
    (ProbabilityMeasure.toMeasure_map _).symm
  have lift {P : C(I, ℝ) × C(I, ℝ) → Prop}
      (hP : ∀ᵐ p ∂(μ : Measure (C(I, ℝ) × C(I, ℝ))), P p) :
      ∀ᵐ x ∂(π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))), P (proj x) := by
    rw [← hmap] at hP
    exact MeasureTheory.ae_of_ae_map hproj.aemeasurable hP
  have hEnds : ∀ᵐ x ∂(π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))),
      (∀ t ∈ Ioo (0 : I) 1, 0 < x.1 t) ∧ x.1 0 = 0 ∧ x.1 1 = 0 ∧
        x.2.1 0 = 0 ∧ x.2.1 1 = 0 := by
    simpa [proj] using lift hμ.ae_apply_ends
  have hDT : ∀ᵐ x ∂(π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))),
      IsDistanceTableLimit x.1 x.2.1 x.2.2 := h.ae_isDistanceTableLimit
  have hZeq : ∀ᵐ x ∂(π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))),
      ∀ s t : I, codingDist x.1 s t = 0 → x.2.1 s = x.2.1 t := by
    simpa [proj] using lift hμ.ae_forall_eq_of_codingDist_eq_zero
  have hNFV : ∀ᵐ x ∂(π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))),
      ∀ a b c d : I, a < b → b < c → c < d →
        ¬ (codingDist x.1 a b = 0 ∧ codingDist x.1 b c = 0 ∧
          codingDist x.1 c d = 0) := by
    have hfst : (μ : Measure (C(I, ℝ) × C(I, ℝ))).fst =
        (StandardBrownianExcursion.law : Measure C(I, ℝ)) := by
      rw [Measure.fst, ← ProbabilityMeasure.toMeasure_map, hμ.map_fst]
    have hMulti : ∀ᵐ p ∂(μ : Measure (C(I, ℝ) × C(I, ℝ))),
        ∀ a b c d : I, a < b → b < c → c < d →
          ¬ (codingDist p.1 a b = 0 ∧ codingDist p.1 b c = 0 ∧
            codingDist p.1 c d = 0) := by
      have hmap := ae_excursion_codingDist_multiplicity
      rw [← hfst] at hmap
      exact MeasureTheory.ae_of_ae_map measurable_fst.aemeasurable hmap
    simpa [proj] using lift hMulti
  have hInc : ∀ᵐ x ∂(π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))),
      ∀ t : I, ¬ (IsIncreaseTime x.1 t ∧ IsIncreaseTime x.2.1 t) := by
    simpa [proj] using lift hμ.ae_forall_not_isIncreaseTime
  have hMin : ∀ᵐ x ∂(π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))),
      ∃ t ∈ Ioo (0 : I) 1, (∀ s, s ≠ t → x.2.1 t < x.2.1 s) ∧
        ∀ s, codingDist x.1 t s = 0 → s = t := by
    simpa [proj] using lift hμ.ae_exists_forall_lt
  have hArc : ∀ᵐ x ∂(π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))),
      ∀ (f : ℝ → I) (a b : ℝ), IsTreeArc x.1 f a b → ∀ u v, a < u → u < v → v < b →
        x.2.1 (f u) = x.2.1 (f v) → ∃ w ∈ Icc a b, x.2.1 (f w) < x.2.1 (f u) := by
    simpa [proj] using lift hμ.ae_forall_isTreeArc_exists_lt_of_eq
  have hBranch : ∀ᵐ x ∂(π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))),
      ∀ r s t : I, r < s → s < t → codingDist x.1 r s = 0 → codingDist x.1 s t = 0 →
        ∀ (f : ℝ → I) (a b : ℝ), a < b → IsTreeArc x.1 f a b →
          codingDist x.1 (f a) s = 0 → ∃ w ∈ Ioc a b, x.2.1 (f w) < x.2.1 s := by
    simpa [proj] using lift hμ.ae_forall_branch_isTreeArc_exists_lt
  have hVol : ∀ᵐ x ∂(π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))),
      ∀ (c u : I) (r : ℝ), 0 < codingDist x.1 c u → r < x.2.1 c →
        (∃ t, codingDist x.1 u t < codingDist x.1 u c + codingDist x.1 c t ∧ x.2.1 t < r) →
          Tendsto (fun ε : ℝ => ε ^ (-(7 / 2) : ℝ) * volume.real {t : I |
            codingDist x.1 u t < codingDist x.1 u c + codingDist x.1 c t ∧
              x.2.1 t ≤ r + ε ∧
              ∀ s, codingDist x.1 c s + codingDist x.1 s t = codingDist x.1 c t →
                r < x.2.1 s}) (𝓝[>] 0) atTop := by
    simpa [proj] using lift hμ.ae_forall_tendsto_volume_component
  have hTend : ∀ᵐ x ∂(π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))),
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ T : ∀ k, IncrementTreeWithEdges (φ k),
        Tendsto (fun k => (T k).scaledTriple) atTop (𝓝 x) := h.ae_exists_tendsto
  filter_upwards [hEnds, hDT, hZeq, hNFV, hInc, hMin, hArc, hBranch, hVol, hTend]
    with x hEnds hDT hZeq hNFV hInc hMin hArc hBranch hVol hTend
  obtain ⟨he_pos, he0, he1, hz0, _⟩ := hEnds
  have hfin := finite_of_not_four_visits hNFV
  obtain ⟨φ, hφ, T, hT⟩ := hTend
  refine
    { contour_zero := he0
      contour_one := he1
      contour_pos := he_pos
      not_four_visits := hNFV
      label_zero := hz0
      isPseudoDist := IsDistanceTableLimit.isPseudoDist hDT
      eq_zero_of_codingDist := fun s t hcd =>
        IsDistanceTableLimit.eq_zero_of_codingDist_eq_zero hDT hfin hcd
      abs_sub_le := fun s t => IsDistanceTableLimit.abs_sub_le hDT s t
      le_add_sub := fun s t m hst hm => IsDistanceTableLimit.le_add_sub hDT hst hm
      sub_le := fun s r t hcd => sub_le_of_codingDist_add_eq hDT hZeq hcd
      exists_between := fun s t x hx hx' =>
        IsDistanceTableLimit.exists_between hDT s t hx hx'
      isSeparated := isSeparated_of_scaledTriple_tendsto hφ T hT
      not_isIncreaseTime := hInc
      exists_forall_lt := hMin
      arc_exists_lt := hArc
      branch_exists_lt := hBranch
      tendsto_volume := hVol }

end BrownianMap

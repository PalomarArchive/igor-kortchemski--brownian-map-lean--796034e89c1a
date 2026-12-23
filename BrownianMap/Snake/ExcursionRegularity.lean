/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.ContinuumTrees.StandardBrownianExcursion
public import BGW.ContinuumTrees.Coding
import BGW.ContinuumTrees.BrownianPathRegularity
import BGW.ContinuumTrees.BrownianBridgeUniqueMinimum
public import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.Linarith

/-!
# Regularity of the standard Brownian excursion

Almost surely, the excursion vanishes exactly at the ends, its interior local minima have distinct
values, at most three times code the same vertex of the coded tree, and the excursion is Hölder for
every exponent below `1/2`.
-/

@[expose] public section

open MeasureTheory BGW.ContinuumTrees Filter Set ProbabilityTheory
open scoped unitInterval NNReal ENNReal Topology

namespace BrownianMap

private lemma eq_intervalMin_of_codingDist_eq_zero {g : C(I, ℝ)} {s t : I}
    (h : Coding.codingDist g s t = 0) :
    g s = Coding.intervalMin g s t ∧ g t = Coding.intervalMin g s t := by
  have hl := Coding.intervalMin_le_left g s t
  have hr := Coding.intervalMin_le_right g s t
  unfold Coding.codingDist at h
  constructor <;> linarith

private lemma localMin_of_codingDist_eq_zero_left {g : C(I, ℝ)} {a b c : I}
    (hab : a < b) (hbc : b < c)
    (hab0 : Coding.codingDist g a b = 0)
    (hbc0 : Coding.codingDist g b c = 0) :
    IsLocalMin g b := by
  have hab_val : g b = Coding.intervalMin g a b := (eq_intervalMin_of_codingDist_eq_zero hab0).2
  have hbc_val : g b = Coding.intervalMin g b c := (eq_intervalMin_of_codingDist_eq_zero hbc0).1
  have hmin : IsMinOn g (Set.Icc a c) b := by
    rw [isMinOn_iff]
    intro r hr
    rcases le_total r b with hrb | hbr
    · have hmem : r ∈ Set.uIcc a b := by
        rw [Set.uIcc_of_le hab.le]
        exact ⟨hr.1, hrb⟩
      rw [hab_val]
      exact Coding.intervalMin_le g a b hmem
    · have hmem : r ∈ Set.uIcc b c := by
        rw [Set.uIcc_of_le hbc.le]
        exact ⟨hbr, hr.2⟩
      rw [hbc_val]
      exact Coding.intervalMin_le g b c hmem
  refine hmin.isLocalMin ?_
  exact Filter.mem_of_superset (isOpen_Ioo.mem_nhds ⟨hab, hbc⟩) Set.Ioo_subset_Icc_self

private lemma localMin_of_codingDist_eq_zero_right {g : C(I, ℝ)} {b c d : I}
    (hbc : b < c) (hcd : c < d)
    (hbc0 : Coding.codingDist g b c = 0)
    (hcd0 : Coding.codingDist g c d = 0) :
    IsLocalMin g c := by
  have hbc_val : g c = Coding.intervalMin g b c := (eq_intervalMin_of_codingDist_eq_zero hbc0).2
  have hcd_val : g c = Coding.intervalMin g c d := (eq_intervalMin_of_codingDist_eq_zero hcd0).1
  have hmin : IsMinOn g (Set.Icc b d) c := by
    rw [isMinOn_iff]
    intro r hr
    rcases le_total r c with hrc | hcr
    · have hmem : r ∈ Set.uIcc b c := by
        rw [Set.uIcc_of_le hbc.le]
        exact ⟨hr.1, hrc⟩
      rw [hbc_val]
      exact Coding.intervalMin_le g b c hmem
    · have hmem : r ∈ Set.uIcc c d := by
        rw [Set.uIcc_of_le hcd.le]
        exact ⟨hcr, hr.2⟩
      rw [hcd_val]
      exact Coding.intervalMin_le g c d hmem
  exact hmin.isLocalMin
    (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ⟨hbc, hcd⟩) Set.Ioo_subset_Icc_self)

/-- Almost surely, the excursion vanishes at the ends and is positive inside. -/
theorem ae_excursion_pos :
    ∀ᵐ e : C(I, ℝ) ∂(StandardBrownianExcursion.law : Measure C(I, ℝ)),
      e 0 = 0 ∧ e 1 = 0 ∧ ∀ t ∈ Set.Ioo (0 : I) 1, 0 < e t := by
  rw [StandardBrownianExcursion.law_eq_vervaatBridge]
  have hend := StandardBrownianExcursion.ae_endpoints_nonneg
  rw [StandardBrownianExcursion.law_eq_vervaatBridge] at hend
  filter_upwards [VervaatBridge.ae_law_pos, hend] with e hpos hend
  refine ⟨hend.1, hend.2.1, fun t ht => ?_⟩
  exact hpos t ht.1 ht.2

/-- Almost surely, distinct interior local minima of the excursion have distinct values. -/
theorem ae_excursion_localMin_injective :
    ∀ᵐ e : C(I, ℝ) ∂(StandardBrownianExcursion.law : Measure C(I, ℝ)),
      ∀ s ∈ Set.Ioo (0 : I) 1, ∀ t ∈ Set.Ioo (0 : I) 1,
        IsLocalMin e s → IsLocalMin e t → e s = e t → s = t := by
  rw [StandardBrownianExcursion.law_eq_vervaatBridge]
  filter_upwards [BGW.ContinuumTrees.BrownianAux.ae_regular_vervaatBridge] with e he
  intro s hs t ht hls hlt heq
  exact he.1 hs ht hls hlt heq

/-- Almost surely, at most three times code the same vertex of the tree. -/
theorem ae_excursion_codingDist_multiplicity :
    ∀ᵐ e : C(I, ℝ) ∂(StandardBrownianExcursion.law : Measure C(I, ℝ)),
      ∀ a b c d : I, a < b → b < c → c < d →
        ¬ (Coding.codingDist e a b = 0 ∧ Coding.codingDist e b c = 0 ∧
          Coding.codingDist e c d = 0) := by
  filter_upwards [ae_excursion_localMin_injective] with e hloc
  intro a b c d hab hbc hcd h
  rcases h with ⟨hab0, hbc0, hcd0⟩
  have hb_loc : IsLocalMin e b := localMin_of_codingDist_eq_zero_left hab hbc hab0 hbc0
  have hc_loc : IsLocalMin e c := localMin_of_codingDist_eq_zero_right hbc hcd hbc0 hcd0
  have hb_mem : b ∈ Set.Ioo (0 : I) 1 :=
    ⟨lt_of_le_of_lt (unitInterval.nonneg a) hab,
      lt_of_lt_of_le (lt_trans hbc hcd) (unitInterval.le_one d)⟩
  have hc_mem : c ∈ Set.Ioo (0 : I) 1 :=
    ⟨lt_of_le_of_lt (unitInterval.nonneg b) hbc,
      lt_of_lt_of_le hcd (unitInterval.le_one d)⟩
  have hbc_val : e b = e c :=
    (eq_intervalMin_of_codingDist_eq_zero hbc0).1.trans
      (eq_intervalMin_of_codingDist_eq_zero hbc0).2.symm
  exact hbc.ne (hloc b hb_mem c hc_mem hb_loc hc_loc hbc_val)

private lemma exists_holderWith_of_locally_holderOnWith {β : ℝ≥0} (hβ : 0 < β)
    {f : I → ℝ}
    (hf : ∀ t : I, ∃ U ∈ 𝓝 t, ∃ C : ℝ≥0, HolderOnWith C β f U) :
    ∃ C : ℝ≥0, HolderWith C β f := by
  choose U hU C hC using hf
  let V : I → Set I := fun t => interior (U t)
  have hV_open (t : I) : IsOpen (V t) := isOpen_interior
  have hV_mem (t : I) : t ∈ V t := mem_interior_iff_mem_nhds.mpr (hU t)
  have hV_holder (t : I) : HolderOnWith (C t) β f (V t) := (hC t).mono interior_subset
  have hcov : (Set.univ : Set I) ⊆ ⋃ t, V t := fun x _ =>
    Set.mem_iUnion.mpr ⟨x, hV_mem x⟩
  obtain ⟨tfin, htfin⟩ := isCompact_univ.elim_finite_subcover V hV_open hcov
  have hcov' : (Set.univ : Set I) ⊆ ⋃ i : {t : I // t ∈ tfin}, V i.1 := by
    intro x hx
    have hx' := htfin hx
    simp only [Set.mem_iUnion] at hx' ⊢
    obtain ⟨i, hi, hxi⟩ := hx'
    exact ⟨⟨i, hi⟩, hxi⟩
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    lebesgue_number_lemma_of_metric (s := (Set.univ : Set I))
      (c := fun i : {t : I // t ∈ tfin} => V i.1)
      isCompact_univ (fun i => hV_open i.1) hcov'
  have hf_cont : Continuous f := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    exact ((hV_holder t).continuousOn hβ).continuousAt (isOpen_interior.mem_nhds (hV_mem t))
  have hbdd : Bornology.IsBounded (f '' (Set.univ : Set I)) :=
    (isCompact_univ.image hf_cont).isBounded
  obtain ⟨M, hM⟩ := Metric.isBounded_iff.mp hbdd
  let Cfin : ℝ≥0 := tfin.sup C
  let Cbig : ℝ≥0 :=
    ⟨max M 0 / δ ^ (β : ℝ), div_nonneg (le_max_right _ _) (Real.rpow_pos_of_pos hδ_pos _).le⟩
  refine ⟨max Cfin Cbig, ?_⟩
  intro p q
  rw [edist_nndist, edist_nndist]
  by_cases hlt : dist p q < δ
  · obtain ⟨i, hi⟩ := hδ p (Set.mem_univ p)
    have hp : p ∈ V i.1 := hi (Metric.mem_ball_self hδ_pos)
    have hq : q ∈ V i.1 := hi (by rw [Metric.mem_ball, dist_comm]; exact hlt)
    have hle : edist (f p) (f q) ≤ (C i.1 : ℝ≥0∞) * edist p q ^ (β : ℝ) :=
      hV_holder i.1 p hp q hq
    rw [edist_nndist, edist_nndist] at hle
    refine hle.trans ?_
    have hCi : (C i.1 : ℝ≥0∞) ≤ (max Cfin Cbig : ℝ≥0∞) := by
      exact_mod_cast le_trans (Finset.le_sup (f := C) i.2) (le_max_left _ _)
    exact mul_le_mul_left hCi _
  · push Not at hlt
    have hδβ_pos : 0 < δ ^ (β : ℝ) := Real.rpow_pos_of_pos hδ_pos _
    have hMpq : dist (f p) (f q) ≤ max M 0 :=
      (hM (Set.mem_image_of_mem f (Set.mem_univ p))
        (Set.mem_image_of_mem f (Set.mem_univ q))).trans (le_max_left _ _)
    have hreal : dist (f p) (f q) ≤ (Cbig : ℝ) * dist p q ^ (β : ℝ) := by
      calc dist (f p) (f q) ≤ max M 0 := hMpq
        _ = (max M 0 / δ ^ (β : ℝ)) * δ ^ (β : ℝ) := by
            rw [div_mul_cancel₀ _ hδβ_pos.ne']
        _ ≤ (max M 0 / δ ^ (β : ℝ)) * dist p q ^ (β : ℝ) := by
            gcongr
    rw [← ENNReal.coe_rpow_of_nonneg (nndist p q) (NNReal.coe_nonneg β), ← ENNReal.coe_mul,
      ENNReal.coe_le_coe]
    rw [← NNReal.coe_le_coe]
    rw [NNReal.coe_mul, NNReal.coe_rpow, coe_nndist, coe_nndist]
    calc dist (f p) (f q) ≤ (Cbig : ℝ) * dist p q ^ (β : ℝ) := hreal
      _ ≤ (max Cfin Cbig : ℝ) * dist p q ^ (β : ℝ) := by
          gcongr
          exact_mod_cast le_max_right Cfin Cbig

private lemma edist_time (s t : I) :
    edist (BrownianBridge.time s) (BrownianBridge.time t) = edist s t := by
  rw [edist_dist, edist_dist]
  congr 1

private lemma holderWith_of_dist_le {X : Type*} [PseudoMetricSpace X] {f : X → ℝ} {C β : ℝ≥0}
    (h : ∀ x y, dist (f x) (f y) ≤ (C : ℝ) * dist x y ^ (β : ℝ)) :
    HolderWith C β f := by
  intro x y
  rw [edist_nndist, edist_nndist, ← ENNReal.coe_rpow_of_nonneg (nndist x y) (NNReal.coe_nonneg β),
    ← ENNReal.coe_mul, ENNReal.coe_le_coe]
  rw [← NNReal.coe_le_coe]
  rw [NNReal.coe_mul, NNReal.coe_rpow, coe_nndist, coe_nndist]
  exact h x y

private lemma holderOnWith_sub {f g : I → ℝ} {U : Set I} {C1 C2 β : ℝ≥0}
    (hf : HolderOnWith C1 β f U) (hg : HolderOnWith C2 β g U) :
    HolderOnWith (C1 + C2) β (fun x => f x - g x) U := by
  intro x hx y hy
  have hfx := hf x hx y hy
  have hgy := hg x hx y hy
  have htri : edist (f x - g x) (f y - g y) ≤ edist (f x) (f y) + edist (g x) (g y) := by
    rw [edist_dist, edist_dist, edist_dist, ← ENNReal.ofReal_add (dist_nonneg) (dist_nonneg)]
    apply ENNReal.ofReal_le_ofReal
    calc dist (f x - g x) (f y - g y)
        = |(f x - g x) - (f y - g y)| := Real.dist_eq _ _
      _ = |(f x - f y) - (g x - g y)| := by ring_nf
      _ ≤ |f x - f y| + |g x - g y| := abs_sub _ _
      _ = dist (f x) (f y) + dist (g x) (g y) := by rw [Real.dist_eq, Real.dist_eq]
  calc edist (f x - g x) (f y - g y) ≤ edist (f x) (f y) + edist (g x) (g y) := htri
    _ ≤ (C1 : ℝ≥0∞) * edist x y ^ (β : ℝ) + (C2 : ℝ≥0∞) * edist x y ^ (β : ℝ) :=
        add_le_add hfx hgy
    _ = ((C1 + C2 : ℝ≥0) : ℝ≥0∞) * edist x y ^ (β : ℝ) := by
        rw [ENNReal.coe_add, add_mul]

private lemma linear_holder {β : ℝ≥0} (hβ1 : β ≤ 1) (c : ℝ) :
    HolderWith (Real.toNNReal |c|) β (fun t : I => (t : ℝ) * c) := by
  apply holderWith_of_dist_le
  intro s t
  have hst1 : dist s t ≤ 1 := by
    have h1 : dist s t = |(s : ℝ) - (t : ℝ)| := rfl
    rw [h1, abs_le]
    constructor
    · have hs := unitInterval.nonneg s
      have ht := unitInterval.le_one t
      linarith
    · have ht := unitInterval.nonneg t
      have hs := unitInterval.le_one s
      linarith
  have hdist : dist (s : ℝ) (t : ℝ) = dist s t := rfl
  have hcoec : (Real.toNNReal |c| : ℝ) = |c| := Real.coe_toNNReal _ (abs_nonneg c)
  rw [hcoec, ← hdist, Real.dist_eq, Real.dist_eq]
  have hmul : |(s : ℝ) * c - (t : ℝ) * c| = |(s : ℝ) - (t : ℝ)| * |c| := by
    rw [← sub_mul, abs_mul]
  rw [hmul]
  have hpow : |(s : ℝ) - (t : ℝ)| ≤ |(s : ℝ) - (t : ℝ)| ^ (β : ℝ) := by
    rcases eq_or_lt_of_le (abs_nonneg ((s : ℝ) - (t : ℝ))) with h | h
    · rw [← h]
      exact Real.zero_rpow_nonneg _
    · have hx1 : |(s : ℝ) - (t : ℝ)| ≤ 1 := by
        simpa [← hdist, Real.dist_eq] using hst1
      have hβ1' : (β : ℝ) ≤ 1 := by exact_mod_cast hβ1
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge h hx1 hβ1'
  calc |(s : ℝ) - (t : ℝ)| * |c| ≤ |(s : ℝ) - (t : ℝ)| ^ (β : ℝ) * |c| := by gcongr
    _ = |c| * |(s : ℝ) - (t : ℝ)| ^ (β : ℝ) := mul_comm _ _

private lemma brownian_time_local_holder (ω : ℝ≥0 → ℝ) {β : ℝ≥0}
    (hβ0 : 0 < β) (hβ : β < 2⁻¹) (s : I) :
    ∃ W ∈ 𝓝 s, ∃ C : ℝ≥0, HolderOnWith C β (fun t => brownian (BrownianBridge.time t) ω) W := by
  obtain ⟨U, hU, C, hC⟩ := ProbabilityTheory.memHolder_brownian ω (BrownianBridge.time s) β hβ0 hβ
  refine ⟨BrownianBridge.time ⁻¹' U, ?_, C, ?_⟩
  · exact BrownianBridge.continuous_time.continuousAt.preimage_mem_nhds hU
  · intro x hx y hy
    have h := hC (BrownianBridge.time x) hx (BrownianBridge.time y) hy
    rwa [edist_time] at h

private lemma bridge_path_local_holder (ω : ℝ≥0 → ℝ) {β : ℝ≥0}
    (hβ0 : 0 < β) (hβ : β < 2⁻¹) (s : I) :
    ∃ W ∈ 𝓝 s, ∃ C : ℝ≥0, HolderOnWith C β (fun t => BrownianBridge.path ω t) W := by
  have hβ1 : β ≤ 1 := le_trans (le_of_lt hβ) (by norm_num)
  obtain ⟨W1, hW1, C1, hC1⟩ := brownian_time_local_holder ω hβ0 hβ s
  let c : ℝ := brownian 1 ω - brownian 0 ω
  let Clin : ℝ≥0 := Real.toNNReal |c|
  have hlin : HolderOnWith Clin β (fun t : I => (t : ℝ) * c) W1 :=
    (linear_holder hβ1 c).holderOnWith W1
  have hconst : HolderOnWith 0 β (fun _ : I => brownian 0 ω) W1 :=
    (HolderWith.const (C := 0) (r := β) (y := brownian 0 ω)).holderOnWith W1
  have hsub1 : HolderOnWith (C1 + 0) β
      (fun t => brownian (BrownianBridge.time t) ω - brownian 0 ω) W1 :=
    holderOnWith_sub hC1 hconst
  have hsub2 : HolderOnWith ((C1 + 0) + Clin) β
      (fun t => (brownian (BrownianBridge.time t) ω - brownian 0 ω) - (t : ℝ) * c) W1 :=
    holderOnWith_sub hsub1 hlin
  refine ⟨W1, hW1, (C1 + 0) + Clin, ?_⟩
  convert hsub2 using 1
  ext t
  rw [BrownianBridge.path_apply]

private lemma bridge_path_holder (ω : ℝ≥0 → ℝ) {β : ℝ≥0}
    (hβ0 : 0 < β) (hβ : β < 2⁻¹) :
    ∃ C : ℝ≥0, HolderWith C β (BrownianBridge.path ω) := by
  have hloc : ∀ s : I, ∃ W ∈ 𝓝 s, ∃ C : ℝ≥0,
      HolderOnWith C β (fun t => BrownianBridge.path ω t) W :=
    bridge_path_local_holder ω hβ0 hβ
  exact exists_holderWith_of_locally_holderOnWith hβ0 hloc

private lemma sqrt_sum_sq_le_add (y0 y1 y2 u0 u1 u2 : ℝ) :
    Real.sqrt ((y0 + u0) ^ 2 + (y1 + u1) ^ 2 + (y2 + u2) ^ 2) ≤
      Real.sqrt (y0 ^ 2 + y1 ^ 2 + y2 ^ 2) + (|u0| + |u1| + |u2|) := by
  let B := y0 ^ 2 + y1 ^ 2 + y2 ^ 2
  let R := |u0| + |u1| + |u2|
  have hBnonneg : 0 ≤ B := by positivity
  have hRnonneg : 0 ≤ R := by positivity
  have hsq : u0 ^ 2 + u1 ^ 2 + u2 ^ 2 ≤ R ^ 2 := by
    have h0 : 0 ≤ |u0| := abs_nonneg u0
    have h1 : 0 ≤ |u1| := abs_nonneg u1
    have h2 : 0 ≤ |u2| := abs_nonneg u2
    have hsq0 : u0 ^ 2 = |u0| ^ 2 := (sq_abs u0).symm
    have hsq1 : u1 ^ 2 = |u1| ^ 2 := (sq_abs u1).symm
    have hsq2 : u2 ^ 2 = |u2| ^ 2 := (sq_abs u2).symm
    nlinarith [mul_nonneg h0 h1, mul_nonneg h0 h2, mul_nonneg h1 h2]
  have hcross : y0 * u0 + y1 * u1 + y2 * u2 ≤ Real.sqrt B * R := by
    have hy0sq : y0 ^ 2 ≤ B := by nlinarith [sq_nonneg y1, sq_nonneg y2]
    have hy1sq : y1 ^ 2 ≤ B := by nlinarith [sq_nonneg y0, sq_nonneg y2]
    have hy2sq : y2 ^ 2 ≤ B := by nlinarith [sq_nonneg y0, sq_nonneg y1]
    have hy0 : |y0| ≤ Real.sqrt B := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hy0sq
    have hy1 : |y1| ≤ Real.sqrt B := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hy1sq
    have hy2 : |y2| ≤ Real.sqrt B := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hy2sq
    have h0 : y0 * u0 ≤ Real.sqrt B * |u0| := by
      calc y0 * u0 ≤ |y0 * u0| := le_abs_self _
        _ = |y0| * |u0| := abs_mul _ _
        _ ≤ Real.sqrt B * |u0| := by gcongr
    have h1 : y1 * u1 ≤ Real.sqrt B * |u1| := by
      calc y1 * u1 ≤ |y1 * u1| := le_abs_self _
        _ = |y1| * |u1| := abs_mul _ _
        _ ≤ Real.sqrt B * |u1| := by gcongr
    have h2 : y2 * u2 ≤ Real.sqrt B * |u2| := by
      calc y2 * u2 ≤ |y2 * u2| := le_abs_self _
        _ = |y2| * |u2| := abs_mul _ _
        _ ≤ Real.sqrt B * |u2| := by gcongr
    have hsum : y0 * u0 + y1 * u1 + y2 * u2 ≤
        Real.sqrt B * |u0| + Real.sqrt B * |u1| + Real.sqrt B * |u2| := by linarith
    have hR : Real.sqrt B * |u0| + Real.sqrt B * |u1| + Real.sqrt B * |u2| =
        Real.sqrt B * R := by dsimp [R]; ring
    linarith
  have hA_le : (y0 + u0) ^ 2 + (y1 + u1) ^ 2 + (y2 + u2) ^ 2 ≤ (Real.sqrt B + R) ^ 2 := by
    have hAexp : (y0 + u0) ^ 2 + (y1 + u1) ^ 2 + (y2 + u2) ^ 2 =
        B + 2 * (y0 * u0 + y1 * u1 + y2 * u2) + (u0 ^ 2 + u1 ^ 2 + u2 ^ 2) := by
      dsimp [B]; ring
    have hBsq : (Real.sqrt B + R) ^ 2 = B + 2 * Real.sqrt B * R + R ^ 2 := by
      calc (Real.sqrt B + R) ^ 2 = (Real.sqrt B) ^ 2 + 2 * Real.sqrt B * R + R ^ 2 := by ring
        _ = B + 2 * Real.sqrt B * R + R ^ 2 := by rw [Real.sq_sqrt hBnonneg]
    nlinarith [hcross, hsq]
  exact (Real.sqrt_le_left (by positivity)).mpr hA_le

private lemma sqrt_triangle_bound (x0 x1 x2 y0 y1 y2 : ℝ) :
    |Real.sqrt (x0 ^ 2 + x1 ^ 2 + x2 ^ 2) - Real.sqrt (y0 ^ 2 + y1 ^ 2 + y2 ^ 2)| ≤
      |x0 - y0| + |x1 - y1| + |x2 - y2| := by
  let R := |x0 - y0| + |x1 - y1| + |x2 - y2|
  have h1 : Real.sqrt (x0 ^ 2 + x1 ^ 2 + x2 ^ 2) ≤
      Real.sqrt (y0 ^ 2 + y1 ^ 2 + y2 ^ 2) + R := by
    have := sqrt_sum_sq_le_add y0 y1 y2 (x0 - y0) (x1 - y1) (x2 - y2)
    simpa [R, add_sub_cancel] using this
  have h2 : Real.sqrt (y0 ^ 2 + y1 ^ 2 + y2 ^ 2) ≤
      Real.sqrt (x0 ^ 2 + x1 ^ 2 + x2 ^ 2) + R := by
    have hsub : |y0 - x0| + |y1 - x1| + |y2 - x2| = R := by
      dsimp [R]
      rw [abs_sub_comm y0 x0, abs_sub_comm y1 x1, abs_sub_comm y2 x2]
    have := sqrt_sum_sq_le_add x0 x1 x2 (y0 - x0) (y1 - x1) (y2 - x2)
    rw [← hsub]
    simpa [add_sub_cancel] using this
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma radialPath_holder {b : Fin 3 → C(I, ℝ)} {α : ℝ≥0} {C0 C1 C2 : ℝ≥0}
    (h0 : HolderWith C0 α (b 0)) (h1 : HolderWith C1 α (b 1)) (h2 : HolderWith C2 α (b 2)) :
    HolderWith (C0 + C1 + C2) α (StandardBrownianExcursion.radialPath b) := by
  apply holderWith_of_dist_le
  intro s t
  have hdist0 : dist (b 0 s) (b 0 t) = |(b 0 s : ℝ) - (b 0 t : ℝ)| := Real.dist_eq _ _
  have hdist1 : dist (b 1 s) (b 1 t) = |(b 1 s : ℝ) - (b 1 t : ℝ)| := Real.dist_eq _ _
  have hdist2 : dist (b 2 s) (b 2 t) = |(b 2 s : ℝ) - (b 2 t : ℝ)| := Real.dist_eq _ _
  have hl0 := (h0.dist_le s t)
  have hl1 := (h1.dist_le s t)
  have hl2 := (h2.dist_le s t)
  have hrad0 : (StandardBrownianExcursion.radialPath b) s =
      Real.sqrt ((b 0 s : ℝ) ^ 2 + (b 1 s : ℝ) ^ 2 + (b 2 s : ℝ) ^ 2) := by
    rw [StandardBrownianExcursion.radialPath_apply]
  have hrad1 : (StandardBrownianExcursion.radialPath b) t =
      Real.sqrt ((b 0 t : ℝ) ^ 2 + (b 1 t : ℝ) ^ 2 + (b 2 t : ℝ) ^ 2) := by
    rw [StandardBrownianExcursion.radialPath_apply]
  rw [hrad0, hrad1]
  have htri := sqrt_triangle_bound (b 0 s) (b 1 s) (b 2 s) (b 0 t) (b 1 t) (b 2 t)
  have hsum : |(b 0 s : ℝ) - (b 0 t : ℝ)| + |(b 1 s : ℝ) - (b 1 t : ℝ)| +
      |(b 2 s : ℝ) - (b 2 t : ℝ)| ≤
      ((C0 : ℝ) + C1 + C2) * dist s t ^ (α : ℝ) := by
    rw [← hdist0, ← hdist1, ← hdist2]
    have h01 : dist (b 0 s) (b 0 t) + dist (b 1 s) (b 1 t) ≤
        ((C0 : ℝ) + C1) * dist s t ^ (α : ℝ) := by
      have := add_le_add hl0 hl1
      nlinarith
    have := add_le_add h01 hl2
    nlinarith
  exact htri.trans hsum

private lemma measurableSet_exists_holderWith (α : ℝ≥0) :
    MeasurableSet {f : C(I, ℝ) | ∃ C : ℝ≥0, HolderWith C α f} := by
  have hset : {f : C(I, ℝ) | ∃ C : ℝ≥0, HolderWith C α f} =
      ⋃ n : ℕ, {f : C(I, ℝ) | HolderWith (n : ℝ≥0) α f} := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨C, hC⟩
      obtain ⟨n, hn⟩ := exists_nat_ge (C : ℝ)
      refine ⟨n, hC.mono ?_⟩
      exact_mod_cast hn
    · rintro ⟨n, hn⟩
      exact ⟨(n : ℝ≥0), hn⟩
  rw [hset]
  refine MeasurableSet.iUnion fun n => ?_
  have hclosed : IsClosed {f : C(I, ℝ) | HolderWith (n : ℝ≥0) α f} := by
    have hset' : {f : C(I, ℝ) | HolderWith (n : ℝ≥0) α f} =
        ⋂ x : I, ⋂ y : I,
          {f : C(I, ℝ) | edist (f x) (f y) ≤ ((n : ℝ≥0) : ℝ≥0∞) * edist x y ^ (α : ℝ)} := by
      ext f
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, HolderWith]
    rw [hset']
    refine isClosed_iInter fun x => isClosed_iInter fun y => ?_
    exact isClosed_le (continuous_edist.comp
      ((continuous_eval_const x).prodMk (continuous_eval_const y))) continuous_const
  exact hclosed.measurableSet

private lemma ae_holderWith_bridge (α : ℝ≥0) (hα0 : 0 < α) (hα : α < 2⁻¹) :
    ∀ᵐ f : C(I, ℝ) ∂(BrownianBridge.law : Measure C(I, ℝ)),
      ∃ C : ℝ≥0, HolderWith C α f := by
  rw [BrownianBridge.coe_law,
    ae_map_iff BrownianBridge.measurable_path.aemeasurable (measurableSet_exists_holderWith α)]
  exact ae_of_all _ fun ω => bridge_path_holder ω hα0 hα

private lemma ae_holderWith_pi (α : ℝ≥0) (hα0 : 0 < α) (hα : α < 2⁻¹) :
    ∀ᵐ b : Fin 3 → C(I, ℝ)
      ∂(Measure.pi fun _ : Fin 3 => (BrownianBridge.law : Measure C(I, ℝ))),
      ∃ C : ℝ≥0, HolderWith C α (StandardBrownianExcursion.radialPath b) := by
  have hcoord (i : Fin 3) :
      ∀ᵐ b : Fin 3 → C(I, ℝ)
        ∂(Measure.pi fun _ : Fin 3 => (BrownianBridge.law : Measure C(I, ℝ))),
        ∃ C : ℝ≥0, HolderWith C α (b i) :=
    (measurePreserving_eval (fun _ : Fin 3 => (BrownianBridge.law : Measure C(I, ℝ))) i)
      |>.quasiMeasurePreserving.ae (ae_holderWith_bridge α hα0 hα)
  filter_upwards [hcoord 0, hcoord 1, hcoord 2] with b h0 h1 h2
  obtain ⟨C0, hC0⟩ := h0
  obtain ⟨C1, hC1⟩ := h1
  obtain ⟨C2, hC2⟩ := h2
  exact ⟨C0 + C1 + C2, radialPath_holder hC0 hC1 hC2⟩

/-- For every exponent below `1/2`, the excursion is almost surely Hölder with this exponent. -/
theorem ae_holderWith_excursion {α : ℝ≥0} (hα0 : 0 < α) (hα : α < 2⁻¹) :
    ∀ᵐ e : C(I, ℝ) ∂(StandardBrownianExcursion.law : Measure C(I, ℝ)),
      ∃ C : ℝ≥0, HolderWith C α e := by
  rw [StandardBrownianExcursion.coe_law,
    ae_map_iff StandardBrownianExcursion.measurable_radialPath.aemeasurable
      (measurableSet_exists_holderWith α)]
  exact ae_holderWith_pi α hα0 hα

end BrownianMap

/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.UnitInterval
public import BrownianMotion.Continuity.KolmogorovChentsovInequality
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Kolmogorov–Chentsov estimates and tightness on `C([0, 1])`

We bound the integral of the Hölder quotient of continuous functions on `[0, 1]` by the
increment moments, and deduce tightness of families of laws with uniformly bounded increment
moments and anchored at zero.
-/

@[expose] public section

open MeasureTheory Filter
open scoped unitInterval ENNReal NNReal Topology BoundedContinuousFunction

namespace BrownianMap

private lemma hasCoveringExponent_unitInterval_univ :
    Metric.HasCoveringExponent (Set.univ : Set I) 1 1 := by
  have h_iso : Isometry ((↑) : I → ℝ) := isometry_subtype_coe
  have h_image : ((↑) : I → ℝ) '' (Set.univ : Set I) = Set.Icc (0 : ℝ) 1 := by
    ext x
    simp [unitInterval]
  have h_range : Set.range ((↑) : I → ℝ) = Set.Icc (0 : ℝ) 1 := by
    ext x
    simp [unitInterval]
  have h_diam : Metric.ediam (Set.univ : Set I) = 1 := by
    rw [← h_iso.ediam_range, h_range, Real.ediam_Icc]
    norm_num
  refine ⟨by simp [h_diam], fun ε hε => ?_⟩
  rw [← h_iso.coveringNumber_image, h_image]
  have hε1 : ε ≤ 1 := by simpa [h_diam] using hε
  calc (Metric.coveringNumber ε (Set.Icc (0 : ℝ) 1) : ℝ≥0∞)
      ≤ 1 / (ε : ℝ≥0∞) := coveringNumber_Icc_zero_one_le_one_div hε1
    _ = 1 * (ε : ℝ≥0∞)⁻¹ ^ (1 : ℝ) := by simp [one_div]

private lemma subtype_edist {T' : Set I} (s t : T') :
    edist s t = edist (s : I) (t : I) :=
  Subtype.edist_mk_mk s.2 t.2

private lemma edist_div_eq_ofReal_Q {f : C(I, ℝ)} {p β : ℝ} (hp : 0 < p) (hβ : 0 < β)
    {s u : I} (hsu : s ≠ u) :
    edist (f s) (f u) ^ p / edist s u ^ (β * p) =
      ENNReal.ofReal (dist (f s) (f u) ^ p / dist s u ^ (β * p)) := by
  have hpos : 0 < dist s u := dist_pos.mpr hsu
  have hβp : 0 ≤ β * p := by positivity
  have hden_pos : 0 < dist s u ^ (β * p) := Real.rpow_pos_of_pos hpos _
  have hnum : edist (f s) (f u) ^ p = ENNReal.ofReal (dist (f s) (f u) ^ p) := by
    rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp.le]
  have hden : edist s u ^ (β * p) = ENNReal.ofReal (dist s u ^ (β * p)) := by
    rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hβp]
  rw [hnum, hden, ENNReal.ofReal_div_of_pos hden_pos]

private lemma dense_sup_ge {f : C(I, ℝ)} {p β : ℝ} (hp : 0 < p) (hβ : 0 < β)
    {T' : Set I} (hT' : Dense T') :
    (⨆ (s : I) (u : I), edist (f s) (f u) ^ p / edist s u ^ (β * p)) ≤
      (⨆ (s : T') (u : T'),
        edist (f (s : I)) (f (u : I)) ^ p / edist (s : I) (u : I) ^ (β * p)) := by
  set B : ℝ≥0∞ := ⨆ (s : T') (u : T'),
    edist (f (s : I)) (f (u : I)) ^ p / edist (s : I) (u : I) ^ (β * p) with hBdef
  refine iSup_le fun s => iSup_le fun u => ?_
  by_cases hsu : s = u
  · subst hsu
    have hzero : edist (f s) (f s) ^ p / edist s s ^ (β * p) = 0 := by
      simp [ENNReal.zero_rpow_of_pos hp, ENNReal.zero_rpow_of_pos (by positivity : 0 < β * p)]
    rw [hzero]
    exact zero_le
  · by_cases hB : B = ∞
    · rw [hB]
      exact le_top
    · have hB_top : B ≠ ∞ := hB
      have hB_eq : B = ENNReal.ofReal B.toReal := (ENNReal.ofReal_toReal hB_top).symm
      have hB_real_nonneg : 0 ≤ B.toReal := ENNReal.toReal_nonneg
      have hmem_s : s ∈ closure T' := by rw [hT'.closure_eq]; trivial
      have hmem_u : u ∈ closure T' := by rw [hT'.closure_eq]; trivial
      have hex_s : ∀ n : ℕ, ∃ y ∈ T', dist s y < 1 / (n + 1 : ℝ) :=
        fun n => Metric.mem_closure_iff.mp hmem_s _ (by positivity)
      have hex_u : ∀ n : ℕ, ∃ y ∈ T', dist u y < 1 / (n + 1 : ℝ) :=
        fun n => Metric.mem_closure_iff.mp hmem_u _ (by positivity)
      choose a ha_mem ha_dist using hex_s
      choose b hb_mem hb_dist using hex_u
      let a' : ℕ → T' := fun n => ⟨a n, ha_mem n⟩
      let b' : ℕ → T' := fun n => ⟨b n, hb_mem n⟩
      have h_one_div : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have ha_tendsto : Tendsto (fun n => (a' n : I)) atTop (𝓝 s) := by
        rw [tendsto_iff_dist_tendsto_zero]
        refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) h_one_div
        rw [dist_comm]
        exact (ha_dist n).le
      have hb_tendsto : Tendsto (fun n => (b' n : I)) atTop (𝓝 u) := by
        rw [tendsto_iff_dist_tendsto_zero]
        refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) h_one_div
        rw [dist_comm]
        exact (hb_dist n).le
      have hfa : Tendsto (fun n => f (a' n : I)) atTop (𝓝 (f s)) :=
        (ContinuousMap.continuous f).continuousAt.tendsto.comp ha_tendsto
      have hfb : Tendsto (fun n => f (b' n : I)) atTop (𝓝 (f u)) :=
        (ContinuousMap.continuous f).continuousAt.tendsto.comp hb_tendsto
      have hnum0 : Tendsto (fun n => dist (f (a' n : I)) (f (b' n : I))) atTop
          (𝓝 (dist (f s) (f u))) :=
        Filter.Tendsto.dist hfa hfb
      have hden0 : Tendsto (fun n => dist (a' n : I) (b' n : I)) atTop (𝓝 (dist s u)) :=
        Filter.Tendsto.dist ha_tendsto hb_tendsto
      have hnum := Filter.Tendsto.rpow_const hnum0 (Or.inr hp.le)
      have hden := Filter.Tendsto.rpow_const hden0 (Or.inr (by positivity : 0 ≤ β * p))
      have hden_ne : dist s u ^ (β * p) ≠ 0 :=
        ne_of_gt (Real.rpow_pos_of_pos (dist_pos.mpr hsu) _)
      have hQ_tendsto : Tendsto (fun n : ℕ =>
          dist (f (a' n : I)) (f (b' n : I)) ^ p / dist (a' n : I) (b' n : I) ^ (β * p))
          atTop (𝓝 (dist (f s) (f u) ^ p / dist s u ^ (β * p))) :=
        Filter.Tendsto.div hnum hden hden_ne
      have hne_ev : ∀ᶠ n in atTop, (a' n : I) ≠ (b' n : I) := by
        have hdist_tendsto : Tendsto (fun n => dist (a' n : I) (b' n : I)) atTop
            (𝓝 (dist s u)) := Filter.Tendsto.dist ha_tendsto hb_tendsto
        refine (hdist_tendsto.eventually (isOpen_Ioi.mem_nhds (dist_pos.mpr hsu))).mono ?_
        intro n hn
        exact dist_pos.mp hn
      have hle_ev : ∀ᶠ n in atTop,
          dist (f (a' n : I)) (f (b' n : I)) ^ p / dist (a' n : I) (b' n : I) ^ (β * p) ≤
            B.toReal := by
        filter_upwards [hne_ev] with n hn
        have hg_le : edist (f ↑(a' n)) (f ↑(b' n)) ^ p / edist ↑(a' n) ↑(b' n) ^ (β * p) ≤ B := by
          rw [hBdef]
          exact le_iSup₂ (f := fun s u : T' =>
            edist (f (s : I)) (f (u : I)) ^ p / edist (s : I) (u : I) ^ (β * p)) (a' n) (b' n)
        rw [Subtype.edist_mk_mk] at hg_le
        rw [edist_div_eq_ofReal_Q hp hβ hn] at hg_le
        rw [hB_eq] at hg_le
        exact (ENNReal.ofReal_le_ofReal_iff hB_real_nonneg).mp hg_le
      have hQ_le : dist (f s) (f u) ^ p / dist s u ^ (β * p) ≤ B.toReal :=
        le_of_tendsto hQ_tendsto hle_ev
      rw [edist_div_eq_ofReal_Q hp hβ hsu, hB_eq]
      exact ENNReal.ofReal_le_ofReal hQ_le

/-- Kolmogorov and Chentsov on `[0, 1]`: if the `p`-th moments of the increments are at most
`M * |s - u| ^ q`, then the integral of the `p`-th power of the `β`-Hölder quotient is at most
`c * M` for `β < (q - 1) / p`, where `c` depends on `p`, `q` and `β` only. -/
theorem exists_lintegral_iSup_edist_div_le {p q β : ℝ} (hp : 0 < p) (hq : 1 < q) (hβ : 0 < β)
    (hβ' : β < (q - 1) / p) :
    ∃ c : ℝ≥0, ∀ (P : Measure C(I, ℝ)) (M : ℝ≥0),
      (∀ s u : I, ∫⁻ f, edist (f s) (f u) ^ p ∂P ≤ M * edist s u ^ q) →
        ∫⁻ f, ⨆ (s : I) (u : I), edist (f s) (f u) ^ p / edist s u ^ (β * p) ∂P ≤ c * M := by
  let β' : ℝ≥0 := ⟨β, hβ.le⟩
  have hβ'_coe : (β' : ℝ) = β := rfl
  have hconst_lt : ProbabilityTheory.constL 1 1 p q β < ∞ := by
    refine ProbabilityTheory.constL_lt_top (c := 1) (d := 1) (p := p) (q := q) (β := β')
      (by simp) one_pos hp (by linarith) ?_
    rwa [hβ'_coe]
  refine ⟨(ProbabilityTheory.constL 1 1 p q β).toNNReal, ?_⟩
  intro P M h
  let X : I → C(I, ℝ) → ℝ := fun s f => f s
  have hX : ProbabilityTheory.IsKolmogorovProcess X P p q M := by
    refine ProbabilityTheory.IsKolmogorovProcess.mk_of_secondCountableTopology (X := X) (P := P)
      (p := p) (q := q) (M := M) ?_ ?_ hp (by linarith)
    · intro s
      exact (continuous_eval_const s).measurable
    · intro s u
      exact h s u
  obtain ⟨T', hT'_countable, hT'_dense⟩ := TopologicalSpace.exists_countable_dense I
  have : Countable T' := hT'_countable
  have hkc := ProbabilityTheory.countable_kolmogorov_chentsov
    (X := X) (P := P) (M := M) (β := β') (U := Set.univ) (c := 1) (d := 1)
    (p := p) (q := q)
    hasCoveringExponent_unitInterval_univ hX.IsAEKolmogorovProcess one_pos (by linarith)
    hβ T' (Set.subset_univ T')
  have hkc' : ∫⁻ f, ⨆ (s : T') (u : T'),
      edist (f (s : I)) (f (u : I)) ^ p / edist (s : I) (u : I) ^ (β * p) ∂P ≤
      (M : ℝ≥0∞) * ProbabilityTheory.constL 1 1 p q β := by
    simpa [X, β', subtype_edist, hβ'_coe] using hkc
  calc ∫⁻ f, ⨆ (s : I) (u : I), edist (f s) (f u) ^ p / edist s u ^ (β * p) ∂P
      ≤ ∫⁻ f, ⨆ (s : T') (u : T'),
          edist (f (s : I)) (f (u : I)) ^ p / edist (s : I) (u : I) ^ (β * p) ∂P := by
        refine lintegral_mono ?_
        intro f
        exact dense_sup_ge hp hβ hT'_dense
    _ ≤ (M : ℝ≥0∞) * ProbabilityTheory.constL 1 1 p q β := hkc'
    _ = ((ProbabilityTheory.constL 1 1 p q β).toNNReal : ℝ≥0∞) * (M : ℝ≥0∞) := by
        rw [ENNReal.coe_toNNReal hconst_lt.ne, mul_comm]

private lemma exists_nnreal_div_le (a : ℝ≥0) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ R : ℝ≥0, R ≠ 0 ∧ (a : ℝ≥0∞) / (R : ℝ≥0∞) ≤ ε := by
  by_cases hε_top : ε = ∞
  · refine ⟨1, one_ne_zero, ?_⟩
    rw [hε_top]
    exact le_top
  · have hε_ne : ε ≠ ∞ := hε_top
    have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_ne
    let R : ℝ≥0 := ⟨(a : ℝ) / ε.toReal + 1, by positivity⟩
    have hR_pos : 0 < (R : ℝ) := by
      change 0 < (a : ℝ) / ε.toReal + 1
      positivity
    have hR_ne : R ≠ 0 := by
      intro h
      have := hR_pos
      rw [h] at this
      simp at this
    refine ⟨R, hR_ne, ?_⟩
    have ha_eq : (a : ℝ≥0∞) = ENNReal.ofReal (a : ℝ) := by
      rw [ENNReal.ofReal_coe_nnreal]
    have hR_eq : (R : ℝ≥0∞) = ENNReal.ofReal (R : ℝ) := by
      rw [ENNReal.ofReal_coe_nnreal]
    rw [ha_eq, hR_eq, ← ENNReal.ofReal_div_of_pos hR_pos]
    rw [← ENNReal.ofReal_toReal hε_ne]
    refine ENNReal.ofReal_le_ofReal ?_
    have hle : (a : ℝ) ≤ R * ε.toReal := by
      change (a : ℝ) ≤ ((a : ℝ) / ε.toReal + 1) * ε.toReal
      field_simp
      linarith
    rw [div_le_iff₀ hR_pos]
    linarith

private lemma holder_of_div_le {f : C(I, ℝ)} {p β : ℝ} (hp : 0 < p) (hβ : 0 < β)
    {R : ℝ≥0}
    (hR : ∀ s u : I, edist (f s) (f u) ^ p / edist s u ^ (β * p) ≤ (R : ℝ≥0∞)) :
    ∀ s u : I, |f s - f u| ≤ (R : ℝ) ^ (1 / p) * |(s : ℝ) - (u : ℝ)| ^ β := by
  intro s u
  by_cases hsu : s = u
  · subst hsu
    simp [Real.zero_rpow hβ.ne']
  · have hpos : 0 < dist s u := dist_pos.mpr hsu
    have hβp : 0 < β * p := mul_pos hβ hp
    have hd_pos : 0 < dist s u ^ (β * p) := Real.rpow_pos_of_pos hpos _
    have hd_ne : edist s u ^ (β * p) ≠ 0 := by
      rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hβp.le]
      exact (ENNReal.ofReal_pos.mpr hd_pos).ne'
    have hd_ne_top : edist s u ^ (β * p) ≠ ∞ := by
      rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hβp.le]
      exact ENNReal.ofReal_ne_top
    have hle := hR s u
    have hmul : edist (f s) (f u) ^ p ≤ (R : ℝ≥0∞) * edist s u ^ (β * p) := by
      calc edist (f s) (f u) ^ p
          = edist (f s) (f u) ^ p / edist s u ^ (β * p) * edist s u ^ (β * p) := by
            rw [ENNReal.div_mul_cancel hd_ne hd_ne_top]
        _ ≤ (R : ℝ≥0∞) * edist s u ^ (β * p) := by gcongr
    have h_real_pow : dist (f s) (f u) ^ p ≤ (R : ℝ) * dist s u ^ (β * p) := by
      have h1 : edist (f s) (f u) ^ p = ENNReal.ofReal (dist (f s) (f u) ^ p) := by
        rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp.le]
      have h2 : (R : ℝ≥0∞) * edist s u ^ (β * p) =
          ENNReal.ofReal ((R : ℝ) * dist s u ^ (β * p)) := by
        rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hβp.le,
          ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg R)]
      rw [h1, h2] at hmul
      exact (ENNReal.ofReal_le_ofReal_iff
        (mul_nonneg (NNReal.coe_nonneg R) (Real.rpow_nonneg dist_nonneg _))).mp hmul
    have hroot := Real.rpow_le_rpow (Real.rpow_nonneg dist_nonneg p) h_real_pow
      (one_div_pos.mpr hp).le
    have hL : (dist (f s) (f u) ^ p) ^ (1 / p) = dist (f s) (f u) := by
      rw [← Real.rpow_mul dist_nonneg, mul_one_div_cancel hp.ne', Real.rpow_one]
    have hR' : ((R : ℝ) * dist s u ^ (β * p)) ^ (1 / p) =
        (R : ℝ) ^ (1 / p) * dist s u ^ β := by
      rw [Real.mul_rpow (NNReal.coe_nonneg R) (Real.rpow_nonneg dist_nonneg _)]
      congr 1
      rw [← Real.rpow_mul dist_nonneg (β * p) (1 / p)]
      have : (β * p) * (1 / p) = β := by field_simp
      rw [this]
    rw [hL, hR'] at hroot
    simpa [Real.dist_eq, Subtype.dist_eq] using hroot

private lemma measurable_iSup_div_edist {p β : ℝ} (hp : 0 < p) (hβ : 0 < β) :
    Measurable (fun f : C(I, ℝ) =>
      ⨆ (s : I) (u : I), edist (f s) (f u) ^ p / edist s u ^ (β * p)) := by
  obtain ⟨T', hT'_countable, hT'_dense⟩ := TopologicalSpace.exists_countable_dense I
  have : Countable T' := hT'_countable
  have heq : (fun f : C(I, ℝ) =>
      ⨆ (s : I) (u : I), edist (f s) (f u) ^ p / edist s u ^ (β * p)) =
      (fun f : C(I, ℝ) =>
      ⨆ (s : T') (u : T'),
        edist (f (s : I)) (f (u : I)) ^ p / edist (s : I) (u : I) ^ (β * p)) := by
    funext f
    refine le_antisymm ?_ ?_
    · exact dense_sup_ge hp hβ hT'_dense
    · refine iSup_le fun s => iSup_le fun u => ?_
      exact le_iSup₂ (f := fun s u : I =>
        edist (f s) (f u) ^ p / edist s u ^ (β * p)) (s : I) (u : I)
  rw [heq]
  refine Measurable.iSup fun s => Measurable.iSup fun u => ?_
  have h_eval : Continuous fun f : C(I, ℝ) => edist (f (s : I)) (f (u : I)) :=
    continuous_edist.comp ((continuous_eval_const (s : I)).prodMk (continuous_eval_const (u : I)))
  have h_num : Measurable fun f : C(I, ℝ) => edist (f (s : I)) (f (u : I)) ^ p :=
    h_eval.measurable.pow_const p
  have h_den : Measurable fun _ : C(I, ℝ) => edist (s : I) (u : I) ^ (β * p) := measurable_const
  exact h_num.div h_den

private lemma exists_isCompact_holder_of_anchor {p β : ℝ} (hp : 0 < p) (hβ : 0 < β)
    (R : ℝ≥0) :
    ∃ K : Set C(I, ℝ), IsCompact K ∧
      ∀ f : C(I, ℝ), f 0 = 0 →
        (∀ s u : I, edist (f s) (f u) ^ p / edist s u ^ (β * p) ≤ (R : ℝ≥0∞)) →
        f ∈ K := by
  let L : ℝ := (R : ℝ) ^ (1 / p)
  have hL_nonneg : 0 ≤ L := Real.rpow_nonneg (NNReal.coe_nonneg R) _
  let A : Set (I →ᵇ ℝ) := {g | g (0 : I) = 0 ∧
    ∀ s u : I, |g s - g u| ≤ L * |(s : ℝ) - (u : ℝ)| ^ β}
  have heval (t : I) : Continuous (fun g : I →ᵇ ℝ => g t) :=
    (continuous_apply t).comp BoundedContinuousFunction.continuous_coe
  have hA_closed : IsClosed A := by
    have h1 : IsClosed {g : I →ᵇ ℝ | g (0 : I) = 0} :=
      isClosed_eq (heval 0) continuous_const
    have h2 : IsClosed {g : I →ᵇ ℝ | ∀ s u : I, |g s - g u| ≤ L * |(s : ℝ) - (u : ℝ)| ^ β} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun s => isClosed_iInter fun u =>
        isClosed_le (((heval s).sub (heval u)).abs) continuous_const
    rw [show A = {g : I →ᵇ ℝ | g (0 : I) = 0} ∩
        {g : I →ᵇ ℝ | ∀ s u : I, |g s - g u| ≤ L * |(s : ℝ) - (u : ℝ)| ^ β} by
      ext g; simp [A]]
    exact h1.inter h2
  have hA_bound : ∀ g ∈ A, ∀ t : I, g t ∈ Set.Icc (-L) L := by
    intro g hg t
    have hg0 : g (0 : I) = 0 := hg.1
    have hdiff : |g t - g 0| ≤ L * |(t : ℝ) - (0 : ℝ)| ^ β := hg.2 t 0
    have ht_abs : |(t : ℝ) - 0| ≤ 1 := by
      have ht0 : 0 ≤ (t : ℝ) := t.2.1
      have ht1 : (t : ℝ) ≤ 1 := t.2.2
      rw [sub_zero, abs_of_nonneg ht0]
      exact ht1
    have ht_rpow : |(t : ℝ) - 0| ^ β ≤ 1 := by
      have := Real.rpow_le_rpow (abs_nonneg _) ht_abs hβ.le
      simpa using this
    have hgt : |g t| ≤ L := by
      calc |g t| = |g t - g 0| := by rw [hg0, sub_zero]
        _ ≤ L * |(t : ℝ) - 0| ^ β := hdiff
        _ ≤ L * 1 := by gcongr
        _ = L := mul_one L
    exact abs_le.mp hgt
  have hA_eq : Equicontinuous ((↑) : A → I → ℝ) := by
    intro x
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    let δ : ℝ := min 1 ((ε / (L + 1)) ^ (1 / β))
    have hδ_pos : 0 < δ := by
      refine lt_min one_pos ?_
      exact Real.rpow_pos_of_pos (div_pos hε (by positivity)) _
    refine ⟨δ, hδ_pos, ?_⟩
    intro y hy g
    have hdist_nonneg : 0 ≤ dist y x := dist_nonneg
    have hδ_le : dist y x ≤ δ := hy.le
    have hδ_min : δ ≤ (ε / (L + 1)) ^ (1 / β) := min_le_right _ _
    have hdist_le_eps : dist y x ^ β ≤ ε / (L + 1) := by
      have h1 : dist y x ^ β ≤ δ ^ β := Real.rpow_le_rpow hdist_nonneg hδ_le hβ.le
      have h2 : δ ^ β ≤ ((ε / (L + 1)) ^ (1 / β)) ^ β :=
        Real.rpow_le_rpow (hδ_pos.le) hδ_min hβ.le
      have h3 : ((ε / (L + 1)) ^ (1 / β)) ^ β = ε / (L + 1) := by
        rw [← Real.rpow_mul (div_nonneg hε.le (by positivity)), one_div_mul_cancel hβ.ne',
          Real.rpow_one]
      linarith
    have hdiff : |g.1 x - g.1 y| ≤ L * |(x : ℝ) - (y : ℝ)| ^ β := g.2.2 x y
    have hdist_eq : dist y x = |(x : ℝ) - (y : ℝ)| := by
      rw [dist_comm, Subtype.dist_eq, Real.dist_eq, abs_sub_comm]
    have hfrac : L * (ε / (L + 1)) < ε := by
      have hL1 : 0 < L + 1 := by linarith
      have hLlt : L / (L + 1) < 1 := by
        rw [div_lt_one hL1]
        linarith
      calc L * (ε / (L + 1)) = (L / (L + 1)) * ε := by field_simp
        _ < 1 * ε := mul_lt_mul_of_pos_right hLlt hε
        _ = ε := one_mul ε
    calc dist (g.1 x) (g.1 y)
        = |g.1 x - g.1 y| := by rw [Real.dist_eq]
      _ ≤ L * |(x : ℝ) - (y : ℝ)| ^ β := hdiff
      _ = L * dist y x ^ β := by rw [hdist_eq]
      _ ≤ L * (ε / (L + 1)) := by gcongr
      _ < ε := hfrac
  have hA_compact : IsCompact A :=
    BoundedContinuousFunction.arzela_ascoli₂ (Set.Icc (-L) L) isCompact_Icc A hA_closed
      (fun g t hg => hA_bound g hg t) hA_eq
  let e := ContinuousMap.isometryEquivBoundedOfCompact I ℝ
  refine ⟨e.symm '' A, hA_compact.image e.symm.continuous, ?_⟩
  intro f hf0 hf_bound
  have hf_holder := holder_of_div_le hp hβ hf_bound
  have hmem : e f ∈ A := by
    constructor
    · change f 0 = 0
      exact hf0
    · intro s u
      change |f s - f u| ≤ L * |(s : ℝ) - (u : ℝ)| ^ β
      exact hf_holder s u
  exact ⟨e f, hmem, e.symm_apply_apply f⟩

/-- Laws of continuous functions on `[0, 1]` that start from `0`, with a uniform bound
`M * |s - u| ^ q`, `q > 1`, on the `p`-th moments of the increments, form a tight family. -/
theorem isTightMeasureSet_range_of_lintegral_edist_le {ι : Type*} {p q : ℝ} (hp : 0 < p)
    (hq : 1 < q)
    (P : ι → ProbabilityMeasure C(I, ℝ)) (M : ℝ≥0)
    (h0 : ∀ i, ∀ᵐ f ∂(P i : Measure C(I, ℝ)), f 0 = 0)
    (h : ∀ i, ∀ s u : I, ∫⁻ f, edist (f s) (f u) ^ p ∂(P i : Measure C(I, ℝ)) ≤ M * edist s u ^ q) :
    IsTightMeasureSet (Set.range fun i => (P i : Measure C(I, ℝ))) := by
  set β : ℝ := (q - 1) / (2 * p) with hβdef
  have hβ : 0 < β := by
    rw [hβdef]
    have hq1 : 0 < q - 1 := by linarith
    positivity
  have hβ' : β < (q - 1) / p := by
    rw [hβdef]
    have hq1 : 0 < q - 1 := by linarith
    have hp_pos : 0 < p := hp
    rw [div_lt_div_iff₀ (by positivity : 0 < 2 * p) hp_pos]
    nlinarith
  obtain ⟨c, hc⟩ := exists_lintegral_iSup_edist_div_le hp hq hβ hβ'
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨R, hR_ne, hR_le⟩ := exists_nnreal_div_le (c * M) ε hε
  obtain ⟨K, hK_compact, hK_contains⟩ := exists_isCompact_holder_of_anchor hp hβ R
  refine ⟨K, hK_compact, ?_⟩
  rintro μ ⟨i, rfl⟩
  let μi : Measure C(I, ℝ) := (P i : Measure C(I, ℝ))
  have hbound : ∫⁻ f, ⨆ (s : I) (u : I), edist (f s) (f u) ^ p / edist s u ^ (β * p) ∂μi ≤
      (c : ℝ≥0∞) * (M : ℝ≥0∞) := hc μi M (h i)
  have hmeas : Measurable (fun f : C(I, ℝ) =>
      ⨆ (s : I) (u : I), edist (f s) (f u) ^ p / edist s u ^ (β * p)) :=
    measurable_iSup_div_edist hp hβ
  have hR0 : (R : ℝ≥0∞) ≠ 0 := by exact_mod_cast hR_ne
  have hRtop : (R : ℝ≥0∞) ≠ ∞ := by simp
  have hmarkov : μi {f : C(I, ℝ) | (R : ℝ≥0∞) ≤
      ⨆ (s : I) (u : I), edist (f s) (f u) ^ p / edist s u ^ (β * p)} ≤
      ((c * M : ℝ≥0) : ℝ≥0∞) / (R : ℝ≥0∞) := by
    calc μi {f : C(I, ℝ) | (R : ℝ≥0∞) ≤
          ⨆ (s : I) (u : I), edist (f s) (f u) ^ p / edist s u ^ (β * p)}
        ≤ (∫⁻ f, ⨆ (s : I) (u : I), edist (f s) (f u) ^ p / edist s u ^ (β * p) ∂μi) /
            (R : ℝ≥0∞) :=
          meas_ge_le_lintegral_div hmeas.aemeasurable hR0 hRtop
      _ ≤ ((c : ℝ≥0∞) * (M : ℝ≥0∞)) / (R : ℝ≥0∞) := by gcongr
      _ = ((c * M : ℝ≥0) : ℝ≥0∞) / (R : ℝ≥0∞) := by norm_cast
  have h0i : ∀ᵐ f ∂μi, f 0 = 0 := h0 i
  have hzero : μi {f : C(I, ℝ) | f 0 ≠ 0} = 0 := by
    simpa using ae_iff.mp h0i
  have hsub : Kᶜ ⊆ {f : C(I, ℝ) | (R : ℝ≥0∞) <
      ⨆ (s : I) (u : I), edist (f s) (f u) ^ p / edist s u ^ (β * p)} ∪
      {f : C(I, ℝ) | f 0 ≠ 0} := by
    intro f hf
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, not_lt] at h
    exact hf (hK_contains f h.2 (fun s u =>
      (le_iSup₂ (f := fun s u : I => edist (f s) (f u) ^ p / edist s u ^ (β * p)) s u).trans h.1))
  calc μi (Kᶜ)
      ≤ μi ({f : C(I, ℝ) | (R : ℝ≥0∞) <
          ⨆ (s : I) (u : I), edist (f s) (f u) ^ p / edist s u ^ (β * p)} ∪
          {f : C(I, ℝ) | f 0 ≠ 0}) := measure_mono hsub
    _ ≤ μi {f : C(I, ℝ) | (R : ℝ≥0∞) <
          ⨆ (s : I) (u : I), edist (f s) (f u) ^ p / edist s u ^ (β * p)} +
          μi {f : C(I, ℝ) | f 0 ≠ 0} := measure_union_le _ _
    _ ≤ μi {f : C(I, ℝ) | (R : ℝ≥0∞) ≤
          ⨆ (s : I) (u : I), edist (f s) (f u) ^ p / edist s u ^ (β * p)} + 0 := by
        refine add_le_add ?_ ?_
        · apply measure_mono
          intro f hf
          simpa only [Set.mem_ofPred_eq] using le_of_lt hf
        · exact le_of_eq hzero
    _ = μi {f : C(I, ℝ) | (R : ℝ≥0∞) ≤
          ⨆ (s : I) (u : I), edist (f s) (f u) ^ p / edist s u ^ (β * p)} := add_zero _
    _ ≤ ((c * M : ℝ≥0) : ℝ≥0∞) / (R : ℝ≥0∞) := hmarkov
    _ ≤ ε := hR_le

end BrownianMap

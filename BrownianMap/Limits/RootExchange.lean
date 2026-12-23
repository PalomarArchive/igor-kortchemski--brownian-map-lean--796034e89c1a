/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Limits.SampledPoint
public import BrownianMap.Limits.RerootTriple
public import BrownianMap.Limits.LimitCode
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Exchanging the root and the point of least label

We show that closed conditions depending on distances between finitely many marked points are
determined by uniform samples, and deduce that in a limit of rescaled triples the root and the
point of least label can be exchanged.
-/

@[expose] public section

open MeasureTheory Filter Topology Metric
open BGW.ContinuumTrees.Coding
open scoped unitInterval ENNReal

namespace BrownianMap

private abbrev SampleBase (ι : Type*) := C(I × I, ℝ) × (ι → I)

private noncomputable def sampleArray {ι : Type*} (p : ℕ)
    (z : SampleBase ι × (Fin p → I)) : ι ⊕ Fin p → ι ⊕ Fin p → ℝ :=
  fun i j => z.1.1 (Sum.elim z.1.2 z.2 i, Sum.elim z.1.2 z.2 j)

private noncomputable def fullArray {ι κ : Type*} (z : SampleBase ι) (w : κ → I) :
    ι ⊕ κ → ι ⊕ κ → ℝ :=
  fun i j => z.1 (Sum.elim z.2 w i, Sum.elim z.2 w j)

private noncomputable def pullArray {ι κ : Type*} {p : ℕ} (f : κ → Fin p)
    (y : ι ⊕ Fin p → ι ⊕ Fin p → ℝ) : ι ⊕ κ → ι ⊕ κ → ℝ :=
  fun i j => y (Sum.map id f i) (Sum.map id f j)

private lemma fullArray_eq_pullArray_sampleArray {ι κ : Type*} (p : ℕ) (f : κ → Fin p)
    (z : SampleBase ι × (Fin p → I)) :
    pullArray f (sampleArray p z) = fullArray z.1 (fun j => z.2 (f j)) := by
  funext i j
  simp only [pullArray, sampleArray, fullArray]
  congr 1
  all_goals cases i <;> cases j <;> simp

private lemma continuous_sumElim {α β X : Type*} [TopologicalSpace X]
    (g : X → α → I) (h : X → β → I) (hg : Continuous g) (hh : Continuous h) :
    Continuous (fun x => Sum.elim (g x) (h x) : X → α ⊕ β → I) := by
  apply continuous_pi
  intro s
  cases s with
  | inl a => exact (continuous_apply a).comp hg
  | inr b => exact (continuous_apply b).comp hh

private lemma continuous_arrayMap {α : Type*} :
    Continuous (fun p : C(I × I, ℝ) × (α → I) =>
      (fun i j : α => p.1 (p.2 i, p.2 j))) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  have h1 : Continuous (fun p : C(I × I, ℝ) × (α → I) => p.1) := continuous_fst
  have h2 : Continuous (fun p : C(I × I, ℝ) × (α → I) => p.2 i) :=
    (continuous_apply i).comp continuous_snd
  have h3 : Continuous (fun p : C(I × I, ℝ) × (α → I) => p.2 j) :=
    (continuous_apply j).comp continuous_snd
  exact continuous_eval.comp (h1.prodMk (h2.prodMk h3))

private lemma continuous_sampleArray {ι : Type*} (p : ℕ) :
    Continuous (sampleArray (ι := ι) p) := by
  have hE : Continuous (fun z : SampleBase ι × (Fin p → I) =>
      Sum.elim z.1.2 z.2 : SampleBase ι × (Fin p → I) → ι ⊕ Fin p → I) :=
    continuous_sumElim (fun z : SampleBase ι × (Fin p → I) => z.1.2)
      (fun z : SampleBase ι × (Fin p → I) => z.2)
      (continuous_snd.comp continuous_fst) continuous_snd
  have hpair : Continuous (fun z : SampleBase ι × (Fin p → I) =>
      (z.1.1, Sum.elim z.1.2 z.2)) :=
    (continuous_fst.comp continuous_fst).prodMk hE
  exact continuous_arrayMap.comp hpair

private lemma continuous_fullArray {ι κ : Type*} :
    Continuous (fun z : SampleBase ι × (κ → I) => fullArray z.1 z.2) := by
  have hE : Continuous (fun z : SampleBase ι × (κ → I) =>
      Sum.elim z.1.2 z.2 : SampleBase ι × (κ → I) → ι ⊕ κ → I) :=
    continuous_sumElim (fun z : SampleBase ι × (κ → I) => z.1.2)
      (fun z : SampleBase ι × (κ → I) => z.2)
      (continuous_snd.comp continuous_fst) continuous_snd
  have hpair : Continuous (fun z : SampleBase ι × (κ → I) => (z.1.1, Sum.elim z.1.2 z.2)) :=
    (continuous_fst.comp continuous_fst).prodMk hE
  exact continuous_arrayMap.comp hpair

private lemma continuous_pullArray {ι κ : Type*} {p : ℕ} (f : κ → Fin p) :
    Continuous (fun y : ι ⊕ Fin p → ι ⊕ Fin p → ℝ => pullArray f y) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact (continuous_apply (Sum.map id f j)).comp (continuous_apply (Sum.map id f i))

private def Kset {ι κ : Type*} [Fintype ι] [Fintype κ] {p : ℕ} (θ : ℝ)
    (F : Set (ι ⊕ κ → ι ⊕ κ → ℝ)) : Set (ι ⊕ Fin p → ι ⊕ Fin p → ℝ) :=
  {y | ∃ f : κ → Fin p, infDist (pullArray f y) F ≤ θ}

private lemma isClosed_Kset {ι κ : Type*} [Fintype ι] [Fintype κ] {p : ℕ} (θ : ℝ)
    (F : Set (ι ⊕ κ → ι ⊕ κ → ℝ)) : IsClosed (Kset (ι := ι) (κ := κ) (p := p) θ F) := by
  classical
  have hset : Kset (ι := ι) (κ := κ) (p := p) θ F =
      ⋃ f : κ → Fin p, {y | infDist (pullArray f y) F ≤ θ} := by
    ext y
    simp [Kset]
  rw [hset]
  apply isClosed_iUnion_of_finite
  intro f
  exact isClosed_le (continuous_infDist_pt F |>.comp (continuous_pullArray f)) continuous_const

private def Eset {ι κ : Type*} [Fintype ι] [Fintype κ] {p : ℕ} (θ : ℝ)
    (F : Set (ι ⊕ κ → ι ⊕ κ → ℝ)) : Set (SampleBase ι × (Fin p → I)) :=
  sampleArray p ⁻¹' Kset (ι := ι) (κ := κ) (p := p) θ F

private def Gset {ι κ : Type*} [Fintype ι] [Fintype κ] (θ : ℝ)
    (F : Set (ι ⊕ κ → ι ⊕ κ → ℝ)) : Set (SampleBase ι) :=
  {x | ∃ w : κ → I, infDist (fullArray x w) F ≤ θ}

private lemma isClosed_Gset {ι κ : Type*} [Fintype ι] [Fintype κ] (θ : ℝ)
    (F : Set (ι ⊕ κ → ι ⊕ κ → ℝ)) : IsClosed (Gset (ι := ι) (κ := κ) θ F) := by
  classical
  let S : Set (SampleBase ι × (κ → I)) :=
    {z | infDist (fullArray z.1 z.2) F ≤ θ}
  have hS : IsClosed S := by
    exact isClosed_le (continuous_infDist_pt F |>.comp continuous_fullArray) continuous_const
  have himg : Prod.fst '' S = Gset (ι := ι) (κ := κ) θ F := by
    ext x
    simp [S, Gset]
  rw [← himg]
  exact isClosedMap_fst_of_compactSpace S hS

private lemma Gset_zero_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    {F : Set (ι ⊕ κ → ι ⊕ κ → ℝ)} (hF : IsClosed F) (hne : F.Nonempty) :
    Gset (ι := ι) (κ := κ) 0 F = {x | ∃ w : κ → I, fullArray x w ∈ F} := by
  ext x
  simp only [Gset, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨w, ?_⟩
    rw [hF.mem_iff_infDist_zero hne]
    exact le_antisymm hw infDist_nonneg
  · rintro ⟨w, hw⟩
    exact ⟨w, by simp [infDist_zero_of_mem hw]⟩

private lemma volume_ball_I_pos (w : I) {η : ℝ} (hη : 0 < η) :
    0 < volume (Metric.ball w η) := by
  let δ : ℝ := η / 2
  have hδ : 0 < δ := by positivity
  let aR : ℝ := max 0 ((w : ℝ) - δ)
  let bR : ℝ := min 1 ((w : ℝ) + δ)
  have ha0 : 0 ≤ aR := le_max_left _ _
  have ha1 : aR ≤ 1 := max_le (by norm_num) (by linarith [w.property.2])
  have hb0 : 0 ≤ bR := le_min (by norm_num) (by linarith [w.property.1, hδ])
  have hb1 : bR ≤ 1 := min_le_left _ _
  let a : I := ⟨aR, ha0, ha1⟩
  let b : I := ⟨bR, hb0, hb1⟩
  have hab : a < b := by
    change aR < bR
    rcases lt_or_eq_of_le w.property.2 with hw | hw
    · have hwb : (w : ℝ) < bR := lt_min hw (by linarith)
      exact lt_of_le_of_lt (max_le w.property.1 (by linarith)) hwb
    · have hb_eq : bR = 1 := by
        dsimp [bR]
        rw [← hw]
        exact min_eq_left (by linarith [hδ])
      have ha_lt : aR < 1 := by
        dsimp [aR]
        rw [max_lt_iff]
        refine ⟨by norm_num, ?_⟩
        rw [← hw]
        linarith
      rw [hb_eq]
      exact ha_lt
  have hsub : Set.Ioo a b ⊆ Metric.ball w η := by
    intro t ht
    rw [Metric.mem_ball]
    rw [Set.mem_Ioo] at ht
    have htR : aR < (t : ℝ) ∧ (t : ℝ) < bR := by
      constructor
      · exact ht.1
      · exact ht.2
    have hlow : (w : ℝ) - δ < (t : ℝ) := lt_of_le_of_lt (le_max_right _ _) htR.1
    have hhigh : (t : ℝ) < (w : ℝ) + δ := lt_of_lt_of_le htR.2 (min_le_right _ _)
    have hδlt : δ < η := by dsimp [δ]; linarith
    rw [Subtype.dist_eq, Real.dist_eq]
    rw [abs_sub_lt_iff]
    constructor <;> linarith
  have hvol : 0 < volume (Set.Ioo a b) := by
    rw [unitInterval.volume_Ioo]
    apply ENNReal.ofReal_pos.mpr
    exact sub_pos.mpr hab
  exact hvol.trans_le (measure_mono hsub)

private lemma tendsto_volume_hits {κ : Type*} [Fintype κ] (B : κ → Set I)
    (hmeas : ∀ j, MeasurableSet (B j)) (hpos : ∀ j, 0 < volume (B j)) :
    Tendsto (fun p => volume {W : Fin p → I | ∀ j, ∃ i, W i ∈ B j}) atTop (𝓝 1) := by
  classical
  have hset : ∀ p : ℕ,
      {W : Fin p → I | ¬ (∀ j, ∃ i, W i ∈ B j)} =
        ⋃ j : κ, Set.univ.pi (fun _ : Fin p => (B j)ᶜ) := by
    intro p
    ext W
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_univ_pi, Set.mem_compl_iff, not_forall,
      not_exists]
  have hPmeas : ∀ (j : κ) (p : ℕ),
      MeasurableSet (Set.univ.pi (fun _ : Fin p => (B j)ᶜ)) := by
    intro j p
    exact MeasurableSet.univ_pi fun _ => (hmeas j).compl
  have hcompl_meas : ∀ p : ℕ,
      MeasurableSet {W : Fin p → I | ¬ (∀ j, ∃ i, W i ∈ B j)} := by
    intro p
    rw [hset p]
    exact MeasurableSet.iUnion fun j => hPmeas j p
  have hcomp_ub : ∀ p : ℕ,
      volume {W : Fin p → I | ¬ (∀ j, ∃ i, W i ∈ B j)} ≤
        ∑ j : κ, volume (Set.univ.pi (fun _ : Fin p => (B j)ᶜ)) := by
    intro p
    rw [hset p]
    exact measure_iUnion_fintype_le volume _
  have hterm : ∀ (j : κ) (p : ℕ),
      (volume (Set.univ.pi (fun _ : Fin p => (B j)ᶜ))).toReal =
        ((volume ((B j)ᶜ)).toReal) ^ p := by
    intro j p
    rw [volume_pi_pi]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [ENNReal.toReal_pow]
  have hlt : ∀ j : κ, (volume ((B j)ᶜ)).toReal < 1 := by
    intro j
    have hfin : volume (B j) ≠ ⊤ := measure_ne_top _ _
    have hcompl : volume ((B j)ᶜ) = 1 - volume (B j) := by
      rw [measure_compl (hmeas j) hfin, measure_univ]
    have hle : volume (B j) ≤ 1 := by
      simpa only [measure_univ] using
        (measure_mono (μ := (volume : Measure I)) (Set.subset_univ (B j)))
    have hposr : 0 < (volume (B j)).toReal := by
      exact ENNReal.toReal_pos (ne_of_gt (hpos j)) hfin
    rw [hcompl, ENNReal.toReal_sub_of_le hle (by simp)]
    rw [ENNReal.toReal_one]
    linarith
  have hnonneg : ∀ j : κ, 0 ≤ (volume ((B j)ᶜ)).toReal := fun j => ENNReal.toReal_nonneg
  have hsum_tendsto : Tendsto (fun p : ℕ =>
      ∑ j : κ, ((volume ((B j)ᶜ)).toReal) ^ p) atTop (𝓝 0) := by
    have h := tendsto_finsetSum (Finset.univ : Finset κ)
      (fun j _ => tendsto_pow_atTop_nhds_zero_of_lt_one (hnonneg j) (hlt j))
    simpa using h
  have hcomp_tendsto : Tendsto (fun p : ℕ =>
      (volume {W : Fin p → I | ¬ (∀ j, ∃ i, W i ∈ B j)}).toReal) atTop (𝓝 0) := by
    refine squeeze_zero (f := fun p => (volume {W : Fin p → I | ¬ (∀ j, ∃ i, W i ∈ B j)}).toReal)
      (g := fun p => ∑ j : κ, ((volume ((B j)ᶜ)).toReal) ^ p)
      (fun _ => ENNReal.toReal_nonneg) (fun p => ?_) hsum_tendsto
    have hsum_fin : (∑ j : κ, volume (Set.univ.pi (fun _ : Fin p => (B j)ᶜ))) ≠ ⊤ := by
      simp [measure_ne_top]
    have h1 := ENNReal.toReal_mono hsum_fin (hcomp_ub p)
    calc
      (volume {W : Fin p → I | ¬ (∀ j, ∃ i, W i ∈ B j)}).toReal
        ≤ (∑ j : κ, volume (Set.univ.pi (fun _ : Fin p => (B j)ᶜ))).toReal := h1
      _ = ∑ j : κ, (volume (Set.univ.pi (fun _ : Fin p => (B j)ᶜ))).toReal := by
        rw [ENNReal.toReal_sum]
        intro j _
        exact measure_ne_top _ _
      _ = ∑ j : κ, ((volume ((B j)ᶜ)).toReal) ^ p := by
        apply Finset.sum_congr rfl
        intro j _
        exact hterm j p
  have hA_toReal : Tendsto (fun p : ℕ =>
      (volume {W : Fin p → I | ∀ j, ∃ i, W i ∈ B j}).toReal) atTop (𝓝 1) := by
    have hcongr : (fun p : ℕ => (volume {W : Fin p → I | ∀ j, ∃ i, W i ∈ B j}).toReal) =
        fun p => 1 - (volume {W : Fin p → I | ¬ (∀ j, ∃ i, W i ∈ B j)}).toReal := by
      funext p
      have hcompl := measure_compl (hcompl_meas p) (measure_ne_top volume _)
      have hsetc : {W : Fin p → I | ¬ (∀ j, ∃ i, W i ∈ B j)}ᶜ =
          {W : Fin p → I | ∀ j, ∃ i, W i ∈ B j} := by
        ext W; simp
      have hvol : volume {W : Fin p → I | ∀ j, ∃ i, W i ∈ B j} =
          1 - volume {W : Fin p → I | ¬ (∀ j, ∃ i, W i ∈ B j)} := by
        rw [← hsetc]
        simpa only [measure_univ] using hcompl
      have hle : volume {W : Fin p → I | ¬ (∀ j, ∃ i, W i ∈ B j)} ≤ 1 := by
        simpa only [measure_univ] using measure_mono (μ := (volume : Measure (Fin p → I)))
          (Set.subset_univ {W : Fin p → I | ¬ (∀ j, ∃ i, W i ∈ B j)})
      rw [hvol, ENNReal.toReal_sub_of_le hle (by simp), ENNReal.toReal_one]
    rw [hcongr]
    simpa using tendsto_const_nhds.sub hcomp_tendsto
  have hA_ofReal : Tendsto (fun p : ℕ =>
      ENNReal.ofReal (volume {W : Fin p → I | ∀ j, ∃ i, W i ∈ B j}).toReal) atTop (𝓝 1) := by
    simpa using ENNReal.tendsto_ofReal hA_toReal
  refine hA_ofReal.congr fun p => ?_
  exact ENNReal.ofReal_toReal (measure_ne_top volume _)

private lemma section_tendsto_one {ι κ : Type*} [Fintype ι] [Fintype κ]
    {F : Set (ι ⊕ κ → ι ⊕ κ → ℝ)} {θ : ℝ} (hθ : 0 < θ) (x : SampleBase ι)
    (hx : x ∈ Gset (ι := ι) (κ := κ) 0 F) :
    Tendsto (fun p : ℕ => volume {W : Fin p → I |
      (x, W) ∈ Eset (ι := ι) (κ := κ) (p := p) θ F}) atTop (𝓝 1) := by
  classical
  obtain ⟨w, hw_le⟩ := hx
  have hw0 : infDist (fullArray x w) F = 0 := le_antisymm hw_le infDist_nonneg
  have hgcont : Continuous (fun w' : κ → I => infDist (fullArray x w') F) := by
    have hfix : Continuous (fun w' : κ → I => (x, w')) :=
      (continuous_const : Continuous fun _ : κ → I => x).prodMk continuous_id
    exact (continuous_infDist_pt F).comp (continuous_fullArray.comp hfix)
  have hUopen : IsOpen {w' : κ → I | infDist (fullArray x w') F < θ} :=
    isOpen_lt hgcont continuous_const
  have hwU : w ∈ {w' : κ → I | infDist (fullArray x w') F < θ} := by
    simpa [hw0] using hθ
  obtain ⟨η, hηpos, hball⟩ := Metric.isOpen_iff.mp hUopen w hwU
  have hball' : ∀ w' : κ → I, dist w' w < η → infDist (fullArray x w') F < θ := by
    intro w' hw'
    exact hball (by simpa [Metric.mem_ball] using hw')
  let B : κ → Set I := fun j => Metric.ball (w j) η
  have hBmeas : ∀ j, MeasurableSet (B j) := fun _ => isOpen_ball.measurableSet
  have hBpos : ∀ j, 0 < volume (B j) := fun j => volume_ball_I_pos (w j) hηpos
  have hA := tendsto_volume_hits (κ := κ) B hBmeas hBpos
  have hsub : ∀ p : ℕ, {W : Fin p → I | ∀ j, ∃ i, W i ∈ B j} ⊆
      {W : Fin p → I | (x, W) ∈ Eset (ι := ι) (κ := κ) (p := p) θ F} := by
    intro p W hW
    let f : κ → Fin p := fun j => Classical.choose (hW j)
    have hf : ∀ j, W (f j) ∈ B j := fun j => Classical.choose_spec (hW j)
    have hdist : ∀ j, dist (W (f j)) (w j) < η := fun j => by
      simpa [B, Metric.mem_ball] using hf j
    have hdist' : dist (fun j => W (f j)) w < η := by
      rw [dist_pi_lt_iff hηpos]
      exact hdist
    have hg : infDist (fullArray x (fun j => W (f j))) F < θ := hball' _ hdist'
    refine ⟨f, ?_⟩
    rw [fullArray_eq_pullArray_sampleArray]
    exact le_of_lt hg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hA tendsto_const_nhds
    (Eventually.of_forall fun p => measure_mono (hsub p)) (Eventually.of_forall fun p => ?_)
  simpa only [measure_univ] using
    (measure_mono (μ := (volume : Measure (Fin p → I))) (Set.subset_univ _))

private lemma measure_exists_mem_le_of_map_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    {ν₁ ν₂ : ProbabilityMeasure (SampleBase ι)}
    (h : ∀ p : ℕ,
      ((ν₁ : Measure (SampleBase ι)).prod (volume : Measure (Fin p → I))).map
        (sampleArray (ι := ι) p) =
      ((ν₂ : Measure (SampleBase ι)).prod (volume : Measure (Fin p → I))).map
        (sampleArray (ι := ι) p))
    {F : Set (ι ⊕ κ → ι ⊕ κ → ℝ)} (hF : IsClosed F) :
    (ν₁ : Measure (SampleBase ι)) {x | ∃ w : κ → I, fullArray x w ∈ F} ≤
      (ν₂ : Measure (SampleBase ι)) {x | ∃ w : κ → I, fullArray x w ∈ F} := by
  classical
  let μ₁ : Measure (SampleBase ι) := (ν₁ : Measure (SampleBase ι))
  let μ₂ : Measure (SampleBase ι) := (ν₂ : Measure (SampleBase ι))
  by_cases hne : F.Nonempty
  · have hEp (θ : ℝ) (p : ℕ) :
        (μ₁.prod (volume : Measure (Fin p → I)))
            (Eset (ι := ι) (κ := κ) (p := p) θ F) =
          (μ₂.prod (volume : Measure (Fin p → I)))
            (Eset (ι := ι) (κ := κ) (p := p) θ F) := by
      have hKmeas : MeasurableSet (Kset (ι := ι) (κ := κ) (p := p) θ F) :=
        (isClosed_Kset θ F).measurableSet
      have hsample_meas : Measurable (sampleArray (ι := ι) p) :=
        (continuous_sampleArray p).measurable
      have hmap : (μ₁.prod (volume : Measure (Fin p → I))).map (sampleArray (ι := ι) p) =
          (μ₂.prod (volume : Measure (Fin p → I))).map (sampleArray (ι := ι) p) := h p
      calc
        (μ₁.prod (volume : Measure (Fin p → I)))
            (Eset (ι := ι) (κ := κ) (p := p) θ F)
          = ((μ₁.prod (volume : Measure (Fin p → I))).map (sampleArray (ι := ι) p))
              (Kset (ι := ι) (κ := κ) (p := p) θ F) := by
            rw [Measure.map_apply hsample_meas hKmeas]
            rfl
        _ = ((μ₂.prod (volume : Measure (Fin p → I))).map (sampleArray (ι := ι) p))
              (Kset (ι := ι) (κ := κ) (p := p) θ F) := by rw [hmap]
        _ = (μ₂.prod (volume : Measure (Fin p → I)))
              (Eset (ι := ι) (κ := κ) (p := p) θ F) := by
            rw [Measure.map_apply hsample_meas hKmeas]
            rfl
    have hupper (θ : ℝ) (p : ℕ) :
        (μ₂.prod (volume : Measure (Fin p → I)))
            (Eset (ι := ι) (κ := κ) (p := p) θ F) ≤
          μ₂ (Gset (ι := ι) (κ := κ) θ F) := by
      have hsub : Eset (ι := ι) (κ := κ) (p := p) θ F ⊆
          Gset (ι := ι) (κ := κ) θ F ×ˢ Set.univ := by
        rintro ⟨x, W⟩ hxW
        obtain ⟨f, hf⟩ := hxW
        refine ⟨⟨fun j => W (f j), ?_⟩, trivial⟩
        change infDist (fullArray x (fun j => W (f j))) F ≤ θ
        rw [← fullArray_eq_pullArray_sampleArray (p := p) f (x, W)]
        exact hf
      calc
        (μ₂.prod (volume : Measure (Fin p → I)))
            (Eset (ι := ι) (κ := κ) (p := p) θ F)
          ≤ (μ₂.prod (volume : Measure (Fin p → I)))
              (Gset (ι := ι) (κ := κ) θ F ×ˢ Set.univ) := measure_mono hsub
        _ = μ₂ (Gset (ι := ι) (κ := κ) θ F) *
              volume (Set.univ : Set (Fin p → I)) := Measure.prod_prod _ _
        _ = μ₂ (Gset (ι := ι) (κ := κ) θ F) := by simp
    have hlower (θ : ℝ) (hθ : 0 < θ) :
        μ₁ (Gset (ι := ι) (κ := κ) 0 F) ≤
          liminf (fun p : ℕ => (μ₁.prod (volume : Measure (Fin p → I)))
            (Eset (ι := ι) (κ := κ) (p := p) θ F)) atTop := by
      let f : ℕ → SampleBase ι → ℝ≥0∞ := fun p x =>
        volume (Prod.mk x ⁻¹' Eset (ι := ι) (κ := κ) (p := p) θ F)
      have hEmeas : ∀ p : ℕ,
          MeasurableSet (Eset (ι := ι) (κ := κ) (p := p) θ F) := fun p =>
        ((isClosed_Kset θ F).preimage (continuous_sampleArray p)).measurableSet
      have hf_meas : ∀ p : ℕ, Measurable (f p) := fun p =>
        measurable_measure_prodMk_left (hEmeas p)
      have hFatou : (∫⁻ x,
            liminf (fun p : ℕ => f p x) atTop ∂μ₁) ≤
          liminf (fun p : ℕ => ∫⁻ x, f p x ∂μ₁) atTop :=
        lintegral_liminf_le hf_meas
      have hmeasure_ge : μ₁ (Gset (ι := ι) (κ := κ) 0 F) ≤
          ∫⁻ x, liminf (fun p : ℕ => f p x) atTop ∂μ₁ := by
        have hGmeas : MeasurableSet (Gset (ι := ι) (κ := κ) 0 F) :=
          (isClosed_Gset 0 F).measurableSet
        have hind : (∫⁻ x,
              (Gset (ι := ι) (κ := κ) 0 F).indicator (fun _ => (1 : ℝ≥0∞)) x ∂μ₁) =
            μ₁ (Gset (ι := ι) (κ := κ) 0 F) := by
          rw [lintegral_indicator_const hGmeas 1, one_mul]
        rw [← hind]
        apply lintegral_mono
        intro x
        by_cases hx : x ∈ Gset (ι := ι) (κ := κ) 0 F
        · rw [Set.indicator_of_mem hx]
          have hsec := section_tendsto_one (F := F) (θ := θ) hθ x hx
          change (1 : ℝ≥0∞) ≤ liminf (fun p : ℕ => volume {W : Fin p → I |
            (x, W) ∈ Eset (ι := ι) (κ := κ) (p := p) θ F}) atTop
          rw [hsec.liminf_eq]
        · rw [Set.indicator_of_notMem hx]
          exact bot_le
      have hEqInt : liminf (fun p : ℕ => ∫⁻ x, f p x ∂μ₁) atTop =
          liminf (fun p : ℕ => (μ₁.prod (volume : Measure (Fin p → I)))
            (Eset (ι := ι) (κ := κ) (p := p) θ F)) atTop := by
        congr 1
        funext p
        exact (Measure.prod_apply (hEmeas p)).symm
      calc
        μ₁ (Gset (ι := ι) (κ := κ) 0 F)
          ≤ ∫⁻ x, liminf (fun p : ℕ => f p x) atTop ∂μ₁ := hmeasure_ge
        _ ≤ liminf (fun p : ℕ => ∫⁻ x, f p x ∂μ₁) atTop := hFatou
        _ = liminf (fun p : ℕ => (μ₁.prod (volume : Measure (Fin p → I)))
              (Eset (ι := ι) (κ := κ) (p := p) θ F)) atTop := hEqInt
    have hineq (θ : ℝ) (hθ : 0 < θ) :
        μ₁ (Gset (ι := ι) (κ := κ) 0 F) ≤ μ₂ (Gset (ι := ι) (κ := κ) θ F) := by
      have hlow := hlower θ hθ
      have hlelim : liminf (fun p : ℕ => (μ₁.prod (volume : Measure (Fin p → I)))
            (Eset (ι := ι) (κ := κ) (p := p) θ F)) atTop ≤
          μ₂ (Gset (ι := ι) (κ := κ) θ F) := by
        refine liminf_le_of_frequently_le' (Frequently.of_forall fun p => ?_)
        rw [hEp θ p]
        exact hupper θ p
      exact hlow.trans hlelim
    let θ : ℕ → ℝ := fun n => (1 : ℝ) / (n + 1)
    have hθpos : ∀ n, 0 < θ n := fun n => by dsimp [θ]; positivity
    have hθanti : ∀ i j : ℕ, i ≤ j → θ j ≤ θ i := by
      intro i j hij
      dsimp [θ]
      apply one_div_le_one_div_of_le
      · positivity
      · exact_mod_cast Nat.add_le_add_right hij 1
    have hInter : (⋂ n : ℕ, Gset (ι := ι) (κ := κ) (θ n) F) =
        Gset (ι := ι) (κ := κ) 0 F := by
      ext x
      constructor
      · intro hx
        let S : ℕ → Set (κ → I) := fun n => {w | infDist (fullArray x w) F ≤ θ n}
        have hSne : ∀ n, (S n).Nonempty := by
          intro n
          have hxn : x ∈ Gset (ι := ι) (κ := κ) (θ n) F := Set.mem_iInter.mp hx n
          obtain ⟨w', hw'⟩ := hxn
          exact ⟨w', by simpa [S] using hw'⟩
        have hSsub : ∀ n, S (n + 1) ⊆ S n := fun n _ hw =>
          hw.trans (hθanti n (n + 1) (Nat.le_succ n))
        have hScl : ∀ n, IsClosed (S n) := by
          intro n
          have hfix : Continuous (fun w' : κ → I => (x, w')) :=
            (continuous_const : Continuous fun _ : κ → I => x).prodMk continuous_id
          exact isClosed_le ((continuous_infDist_pt F).comp (continuous_fullArray.comp hfix))
            continuous_const
        obtain ⟨w, hw⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
          S hSsub hSne (hScl 0).isCompact hScl
        have hall : ∀ n, infDist (fullArray x w) F ≤ θ n := by
          intro n
          have := Set.mem_iInter.mp hw n
          simpa [S] using this
        have hnonpos : infDist (fullArray x w) F ≤ 0 := by
          by_contra hgt
          have hgt' : 0 < infDist (fullArray x w) F := lt_of_not_ge hgt
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt hgt'
          have := hall n
          dsimp [θ] at this
          linarith
        exact ⟨w, hnonpos⟩
      · intro hx
        refine Set.mem_iInter.mpr fun n => ?_
        obtain ⟨w, hw⟩ := hx
        exact ⟨w, hw.trans (le_of_lt (hθpos n))⟩
    have hs : ∀ n : ℕ, NullMeasurableSet (Gset (ι := ι) (κ := κ) (θ n) F) μ₂ :=
      fun n => (isClosed_Gset (θ n) F).measurableSet.nullMeasurableSet
    have hmono : Antitone (fun n : ℕ => Gset (ι := ι) (κ := κ) (θ n) F) := by
      intro i j hij x hx
      obtain ⟨w, hw⟩ := hx
      exact ⟨w, hw.trans (hθanti i j hij)⟩
    have htend := tendsto_measure_iInter_atTop (μ := μ₂) hs hmono
      (⟨0, measure_ne_top μ₂ _⟩)
    rw [hInter] at htend
    have hfinal : μ₁ (Gset (ι := ι) (κ := κ) 0 F) ≤
        μ₂ (Gset (ι := ι) (κ := κ) 0 F) :=
      ge_of_tendsto htend (Eventually.of_forall fun n => hineq (θ n) (hθpos n))
    have hG0 := Gset_zero_eq (ι := ι) (κ := κ) (F := F) hF hne
    simpa only [μ₁, μ₂, hG0] using hfinal
  · have hFempty : F = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have hzero : {x : SampleBase ι | ∃ w : κ → I, fullArray x w ∈ F} = ∅ := by
      ext x
      simp [hFempty]
    rw [hzero]
    simp

/-- **Closed conditions are determined by samples.** Consider two random continuous functions `D`
on the square of the interval, each with a family of marked times. Suppose that, for every `p`, the
values of `D` between the marked times and `p` independent uniform times have the same law in both
cases. Then, for each closed condition on the values of `D` between the marked times and a finite
family of other times, the probability that some family satisfies it is the same in both cases. -/
theorem measure_exists_mem_eq_of_map_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    {ν₁ ν₂ : ProbabilityMeasure (C(I × I, ℝ) × (ι → I))}
    (h : ∀ p : ℕ, ((ν₁ : Measure (C(I × I, ℝ) × (ι → I))).prod
          (volume : Measure (Fin p → I))).map
        (fun x => fun i j : ι ⊕ Fin p =>
          x.1.1 (Sum.elim x.1.2 x.2 i, Sum.elim x.1.2 x.2 j)) =
      ((ν₂ : Measure (C(I × I, ℝ) × (ι → I))).prod
          (volume : Measure (Fin p → I))).map
        (fun x => fun i j : ι ⊕ Fin p =>
          x.1.1 (Sum.elim x.1.2 x.2 i, Sum.elim x.1.2 x.2 j)))
    {F : Set (ι ⊕ κ → ι ⊕ κ → ℝ)} (hF : IsClosed F) :
    (ν₁ : Measure (C(I × I, ℝ) × (ι → I)))
        {x | ∃ w : κ → I,
          (fun i j => x.1 (Sum.elim x.2 w i, Sum.elim x.2 w j)) ∈ F} =
      (ν₂ : Measure (C(I × I, ℝ) × (ι → I)))
        {x | ∃ w : κ → I,
          (fun i j => x.1 (Sum.elim x.2 w i, Sum.elim x.2 w j)) ∈ F} := by
  classical
  have hle₁ : (ν₁ : Measure (C(I × I, ℝ) × (ι → I)))
      {x | ∃ w : κ → I,
        (fun i j => x.1 (Sum.elim x.2 w i, Sum.elim x.2 w j)) ∈ F} ≤
      (ν₂ : Measure (C(I × I, ℝ) × (ι → I)))
      {x | ∃ w : κ → I,
        (fun i j => x.1 (Sum.elim x.2 w i, Sum.elim x.2 w j)) ∈ F} := by
    refine measure_exists_mem_le_of_map_eq (F := F) ?_ hF
    intro p
    exact h p
  have hle₂ : (ν₂ : Measure (C(I × I, ℝ) × (ι → I)))
      {x | ∃ w : κ → I,
        (fun i j => x.1 (Sum.elim x.2 w i, Sum.elim x.2 w j)) ∈ F} ≤
      (ν₁ : Measure (C(I × I, ℝ) × (ι → I)))
      {x | ∃ w : κ → I,
        (fun i j => x.1 (Sum.elim x.2 w i, Sum.elim x.2 w j)) ∈ F} := by
    refine measure_exists_mem_le_of_map_eq (F := F) ?_ hF
    intro p
    exact (h p).symm
  exact le_antisymm hle₁ hle₂

private noncomputable def leastTime (z : C(I, ℝ)) : I :=
  sInf {t : I | ∀ s : I, z t ≤ z s}

private lemma bddBelow_I (s : Set I) : BddBelow s :=
  ⟨0, fun t _ => t.property.1⟩

private lemma leastTime_subset_nonempty (z : C(I, ℝ)) :
    ({t : I | ∀ s : I, z t ≤ z s}).Nonempty := by
  have hcomp : IsCompact (Set.univ : Set I) := isCompact_univ
  obtain ⟨t, -, ht⟩ := hcomp.exists_isMinOn Set.univ_nonempty z.continuous.continuousOn
  exact ⟨t, fun s => ht (Set.mem_univ s)⟩

private lemma leastTime_isClosed (z : C(I, ℝ)) :
    IsClosed {t : I | ∀ s : I, z t ≤ z s} := by
  have hset : {t : I | ∀ s : I, z t ≤ z s} = ⋂ s : I, {t : I | z t ≤ z s} := by
    ext t; simp
  rw [hset]
  exact isClosed_iInter fun s => isClosed_le z.continuous continuous_const

private lemma leastTime_mem (z : C(I, ℝ)) :
    ∀ s : I, z (leastTime z) ≤ z s := by
  have hne := leastTime_subset_nonempty z
  have hmem := (leastTime_isClosed z).csInf_mem hne (bddBelow_I _)
  exact hmem

private lemma leastTime_le_iff (z : C(I, ℝ)) (a : I) :
    leastTime z ≤ a ↔ ∃ t : I, t ≤ a ∧ ∀ s : I, z t ≤ z s := by
  constructor
  · intro h
    refine ⟨leastTime z, h, leastTime_mem z⟩
  · rintro ⟨t, hta, ht⟩
    exact (csInf_le (s := {t : I | ∀ s : I, z t ≤ z s}) (bddBelow_I _) ht).trans hta

private lemma measurable_leastTime : Measurable leastTime := by
  apply measurable_of_Iic
  intro a
  let S : Set (C(I, ℝ) × I) := {p | p.2 ≤ a ∧ ∀ s : I, p.1 p.2 ≤ p.1 s}
  have hS : IsClosed S := by
    have h1 : IsClosed {p : C(I, ℝ) × I | p.2 ≤ a} :=
      isClosed_le continuous_snd continuous_const
    have h2 : IsClosed {p : C(I, ℝ) × I | ∀ s : I, p.1 p.2 ≤ p.1 s} := by
      have hset : {p : C(I, ℝ) × I | ∀ s : I, p.1 p.2 ≤ p.1 s} =
          ⋂ s : I, {p : C(I, ℝ) × I | p.1 p.2 ≤ p.1 s} := by
        ext p; simp
      rw [hset]
      exact isClosed_iInter fun s => isClosed_le
        (continuous_eval.comp (continuous_fst.prodMk continuous_snd))
        (continuous_eval.comp (continuous_fst.prodMk
          ((continuous_const : Continuous fun _ : C(I, ℝ) × I => s))))
    exact h1.inter h2
  have himg : Prod.fst '' S = leastTime ⁻¹' Set.Iic a := by
    ext z
    constructor
    · rintro ⟨p, hp, hz⟩
      rcases p with ⟨z', t⟩
      simp only at hz
      subst z
      exact (leastTime_le_iff z' a).mpr ⟨t, hp.1, hp.2⟩
    · intro hz
      obtain ⟨t, hta, ht⟩ := (leastTime_le_iff z a).mp hz
      exact ⟨(z, t), ⟨hta, ht⟩, rfl⟩
  rw [← himg]
  exact (isClosedMap_fst_of_compactSpace S hS).measurableSet

private lemma leastTime_eq_of_unique_min {z : C(I, ℝ)} {t0 : I}
    (hmin : ∀ s : I, s ≠ t0 → z t0 < z s) : leastTime z = t0 := by
  have hset : {t : I | ∀ s : I, z t ≤ z s} = {t0} := by
    ext t
    constructor
    · intro ht
      by_contra hne
      exact not_lt_of_ge (ht t0) (hmin t hne)
    · intro ht
      rw [Set.mem_singleton_iff] at ht
      subst t
      intro s
      by_cases hs : s = t0
      · subst hs; exact le_rfl
      · exact le_of_lt (hmin s hs)
  rw [leastTime, hset]
  simp

private lemma leastTime_min_eq (z : C(I, ℝ)) :
    z (leastTime z) = ⨅ s : I, z s := by
  apply le_antisymm
  · exact le_ciInf (leastTime_mem z)
  · exact ciInf_le (isCompact_range z.continuous).bddBelow (leastTime z)

private lemma codingDist_zero_one_of_limitCode {e z : C(I, ℝ)} {D : C(I × I, ℝ)}
    (h : IsLimitCode e z D) : codingDist e 0 1 = 0 := by
  have hnn : ∀ u : I, 0 ≤ e u := by
    intro u
    rcases eq_or_ne u 0 with hu | hu
    · subst hu; rw [h.contour_zero]
    · rcases eq_or_ne u 1 with hu1 | hu1
      · subst hu1; rw [h.contour_one]
      · have hmem : u ∈ Set.Ioo (0 : I) 1 := ⟨lt_of_le_of_ne u.property.1 (Ne.symm hu),
            lt_of_le_of_ne u.property.2 hu1⟩
        exact le_of_lt (h.contour_pos u hmem)
  have hmin : intervalMin e 0 1 = 0 := by
    apply le_antisymm
    · simpa [h.contour_zero] using intervalMin_le_left e (0 : I) 1
    · apply le_intervalMin
      intro u hu
      exact hnn u
  dsimp [codingDist]
  rw [h.contour_zero, h.contour_one, hmin]
  norm_num

private lemma D_zero_one_of_limitCode {e z : C(I, ℝ)} {D : C(I × I, ℝ)}
    (h : IsLimitCode e z D) : D (0, 1) = 0 :=
  h.eq_zero_of_codingDist 0 1 (codingDist_zero_one_of_limitCode h)

private lemma label_zero_one_eq {e z : C(I, ℝ)} {D : C(I × I, ℝ)}
    (h : IsLimitCode e z D) : z 0 = z 1 := by
  have hD := D_zero_one_of_limitCode h
  have habs := h.abs_sub_le 0 1
  rw [hD] at habs
  have hz : |z 0 - z 1| = 0 := le_antisymm habs (abs_nonneg _)
  exact sub_eq_zero.mp (abs_eq_zero.mp hz)

private lemma D_zero_one_left {e z : C(I, ℝ)} {D : C(I × I, ℝ)}
    (h : IsLimitCode e z D) (t : I) : D (0, t) = D (1, t) := by
  have hD := D_zero_one_of_limitCode h
  have hps := h.isPseudoDist
  apply le_antisymm
  · calc D (0, t) ≤ D (0, 1) + D (1, t) := hps.triangle 0 1 t
      _ = D (1, t) := by rw [hD, zero_add]
  · calc D (1, t) ≤ D (1, 0) + D (0, t) := hps.triangle 1 0 t
      _ = D (0, t) := by rw [hps.symm 1 0, hD, zero_add]

private lemma D_eq_label_sub_on_limitCode {e z : C(I, ℝ)} {D : C(I × I, ℝ)}
    (h : IsLimitCode e z D) (t : I) :
    D (leastTime z, t) = z t - z (leastTime z) := by
  have hmin := leastTime_mem z
  apply le_antisymm
  · rcases le_total (leastTime z) t with hle | hle
    · have hup := h.le_add_sub (leastTime z) t (z (leastTime z)) hle
        (Or.inl fun r _ _ => hmin r)
      linarith
    · have hup := h.le_add_sub t (leastTime z) (z (leastTime z)) hle
        (Or.inl fun r _ _ => hmin r)
      have hsymm := h.isPseudoDist.symm (leastTime z) t
      linarith
  · have habs := h.abs_sub_le (leastTime z) t
    have hle : z t - z (leastTime z) ≤ |z t - z (leastTime z)| := le_abs_self _
    rw [abs_sub_comm] at habs
    exact hle.trans habs

private lemma circularShift_lt_one (v s : I) : (circularShift v s : ℝ) < 1 := by
  simpa [circularShift] using Int.fract_lt_one ((v : ℝ) + (s : ℝ))

private lemma circularShift_surj_lt_one {v t : I} (ht : (t : ℝ) < 1) :
    ∃ s : I, circularShift v s = t := by
  refine ⟨⟨Int.fract ((t : ℝ) - (v : ℝ)), unitInterval.fract_mem _⟩, ?_⟩
  apply Subtype.ext
  change Int.fract ((v : ℝ) + Int.fract ((t : ℝ) - (v : ℝ))) = (t : ℝ)
  rw [Int.fract_add_fract]
  have hsum : (v : ℝ) + ((t : ℝ) - (v : ℝ)) = (t : ℝ) := by linarith
  rw [hsum]
  exact Int.fract_eq_self.mpr ⟨t.property.1, ht⟩

private lemma circularShift_zero_of_lt_one {v : I} (hv : (v : ℝ) < 1) :
    circularShift v 0 = v := by
  apply Subtype.ext
  change Int.fract ((v : ℝ) + (0 : I)) = (v : ℝ)
  have h0 : ((0 : I) : ℝ) = 0 := rfl
  rw [h0, add_zero]
  exact Int.fract_eq_self.mpr ⟨v.property.1, hv⟩

private lemma circularShift_one_eq_zero (v : I) : circularShift v 1 = circularShift v 0 := by
  apply Subtype.ext
  change Int.fract ((v : ℝ) + (1 : I)) = Int.fract ((v : ℝ) + (0 : I))
  have h1 : ((1 : I) : ℝ) = 1 := rfl
  have h0 : ((0 : I) : ℝ) = 0 := rfl
  rw [h1, h0, add_zero]
  exact Int.fract_add_one (v : ℝ)

private lemma D_circularShift_zero_eq {e z : C(I, ℝ)} {D : C(I × I, ℝ)}
    (hL : IsLimitCode e z D) (v t : I) :
    D (circularShift v 0, t) = D (v, t) := by
  rcases eq_or_lt_of_le v.property.2 with hv | hv
  · have hσ : circularShift v 0 = 0 := by
      apply Subtype.ext
      change Int.fract ((v : ℝ) + ((0 : I) : ℝ)) = 0
      rw [show ((0 : I) : ℝ) = 0 by rfl, add_zero, hv]
      exact Int.fract_one
    rw [hσ]
    have hv1 : v = 1 := Subtype.ext hv
    rw [hv1]
    exact D_zero_one_left hL t
  · rw [circularShift_zero_of_lt_one hv]

private noncomputable def reduceOne (t : I) : I := if t = 1 then 0 else t

private lemma reduceOne_lt_one (t : I) : (reduceOne t : ℝ) < 1 := by
  unfold reduceOne
  by_cases h : t = 1
  · subst t
    simp
  · have hlt : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 (fun ht => h (Subtype.ext ht))
    simpa [h] using hlt

private lemma D_reduceOne {e z : C(I, ℝ)} {D : C(I × I, ℝ)}
    (hL : IsLimitCode e z D) (t u : I) :
    D (reduceOne t, u) = D (t, u) := by
  unfold reduceOne
  by_cases h : t = 1
  · subst t
    simp only [↓reduceIte]
    exact D_zero_one_left hL u
  · simp [h]

private lemma D_reduceOne_right {e z : C(I, ℝ)} {D : C(I × I, ℝ)}
    (hL : IsLimitCode e z D) (t u : I) :
    D (u, reduceOne t) = D (u, t) := by
  rw [hL.isPseudoDist.symm, D_reduceOne hL t u, hL.isPseudoDist.symm]

private lemma D_circularShift_zero_right {e z : C(I, ℝ)} {D : C(I × I, ℝ)}
    (hL : IsLimitCode e z D) (v t : I) :
    D (t, circularShift v 0) = D (t, v) := by
  rw [hL.isPseudoDist.symm, D_circularShift_zero_eq hL v t, hL.isPseudoDist.symm]

private lemma leastTime_strict {e z : C(I, ℝ)} {D : C(I × I, ℝ)} (hL : IsLimitCode e z D) :
    ∀ s : I, s ≠ leastTime z → z (leastTime z) < z s := by
  obtain ⟨t0, -, hstrict, -⟩ := hL.exists_forall_lt
  have hm : leastTime z = t0 :=
    leastTime_eq_of_unique_min (z := z) (t0 := t0) (fun s hs => hstrict s hs)
  intro s hs
  rw [hm] at hs ⊢
  exact hstrict s hs

private lemma leastTime_lt_one {e z : C(I, ℝ)} {D : C(I × I, ℝ)} (hL : IsLimitCode e z D) :
    (leastTime z : ℝ) < 1 := by
  obtain ⟨t0, ht0, hstrict, -⟩ := hL.exists_forall_lt
  have hm : leastTime z = t0 :=
    leastTime_eq_of_unique_min (z := z) (t0 := t0) (fun s hs => hstrict s hs)
  rw [hm]
  exact ht0.2

private def arrayD {κ : Type*} (D : C(I × I, ℝ)) (g : Fin 2 ⊕ κ → I) :
    Fin 2 ⊕ κ → Fin 2 ⊕ κ → ℝ :=
  fun i j => D (g i, g j)

private lemma arrayD_eq_explicit {κ : Type*} (D : C(I × I, ℝ)) (g : Fin 2 ⊕ κ → I) :
    arrayD D g = (fun i j => D (g i, g j)) := rfl

private lemma arrayD_reroot_eq₁ {e z : C(I, ℝ)} {D : C(I × I, ℝ)} {κ : Type*}
    (hL : IsLimitCode e z D) {v s0 : I} (hs0 : circularShift v s0 = leastTime z)
    (w' : κ → I)
    (hD : ∀ a b : I, (rerootTriple v (e, z, D)).2.2 (a, b) =
      D (circularShift v a, circularShift v b)) :
    arrayD (rerootTriple v (e, z, D)).2.2 (Sum.elim ![0, s0] w') =
      arrayD D (Sum.elim ![v, leastTime z] (fun j => circularShift v (w' j))) := by
  funext i j
  simp only [arrayD]
  rw [hD]
  have hroot := D_circularShift_zero_eq hL v
  have hrootr := D_circularShift_zero_right hL v
  cases i with
  | inl i =>
    fin_cases i
    · cases j with
      | inl j =>
        fin_cases j
        · simp [Sum.elim, hroot, hrootr]
        · simp [Sum.elim, hroot, hs0]
      | inr j => simp [Sum.elim, hroot]
    · cases j with
      | inl j =>
        fin_cases j
        · simp [Sum.elim, hrootr, hs0]
        · simp [Sum.elim, hs0]
      | inr j => simp [Sum.elim, hs0]
  | inr i =>
    cases j with
    | inl j =>
      fin_cases j
      · simp [Sum.elim, hrootr]
      · simp [Sum.elim, hs0]
    | inr j => simp [Sum.elim]

private lemma arrayD_reroot_eq₂ {e z : C(I, ℝ)} {D : C(I × I, ℝ)} {κ : Type*}
    (hL : IsLimitCode e z D) {v s0 : I} (hs0 : circularShift v s0 = leastTime z)
    (w' : κ → I)
    (hD : ∀ a b : I, (rerootTriple v (e, z, D)).2.2 (a, b) =
      D (circularShift v a, circularShift v b)) :
    arrayD (rerootTriple v (e, z, D)).2.2 (Sum.elim ![s0, 0] w') =
      arrayD D (Sum.elim ![leastTime z, v] (fun j => circularShift v (w' j))) := by
  funext i j
  simp only [arrayD]
  rw [hD]
  have hroot := D_circularShift_zero_eq hL v
  have hrootr := D_circularShift_zero_right hL v
  cases i with
  | inl i =>
    fin_cases i
    · cases j with
      | inl j =>
        fin_cases j
        · simp [Sum.elim, hs0]
        · simp [Sum.elim, hrootr, hs0]
      | inr j => simp [Sum.elim, hs0]
    · cases j with
      | inl j =>
        fin_cases j
        · simp [Sum.elim, hroot, hs0]
        · simp [Sum.elim, hroot, hrootr]
      | inr j => simp [Sum.elim, hroot]
  | inr i =>
    cases j with
    | inl j =>
      fin_cases j
      · simp [Sum.elim, hs0]
      · simp [Sum.elim, hrootr]
    | inr j => simp [Sum.elim]

private lemma arrayD_reduceOne_eq {e z : C(I, ℝ)} {D : C(I × I, ℝ)} {κ : Type*}
    (hL : IsLimitCode e z D) (v m : I) (w : κ → I) :
    arrayD D (Sum.elim ![v, m] (fun j => reduceOne (w j))) =
      arrayD D (Sum.elim ![v, m] w) := by
  funext i j
  simp only [arrayD]
  cases i with
  | inl i =>
    fin_cases i <;> cases j with
    | inl j => fin_cases j <;> rfl
    | inr j => simp only [Sum.elim_inl, Sum.elim_inr]; exact D_reduceOne_right hL (w j) _
  | inr i =>
    cases j with
    | inl j =>
      fin_cases j
      · simp only [Sum.elim_inr, Sum.elim_inl]; exact D_reduceOne hL (w i) _
      · simp only [Sum.elim_inr, Sum.elim_inl]; exact D_reduceOne hL (w i) _
    | inr j =>
      simp only [Sum.elim_inr]
      rw [D_reduceOne hL (w i) (reduceOne (w j)), D_reduceOne_right hL (w j) (w i)]

private lemma reroot_least_iff {e z : C(I, ℝ)} {D : C(I × I, ℝ)}
    (hL : IsLimitCode e z D) {v s : I}
    (hz : ∀ t : I, (rerootTriple v (e, z, D)).2.1 t =
      z (circularShift v t) - z v) :
    (∀ t : I, (rerootTriple v (e, z, D)).2.1 s ≤
        (rerootTriple v (e, z, D)).2.1 t) ↔ circularShift v s = leastTime z := by
  constructor
  · intro hleast
    have hmin : ∀ r : I, z (circularShift v s) ≤ z r := by
      intro r
      by_cases hr : (r : ℝ) < 1
      · obtain ⟨t, ht⟩ := circularShift_surj_lt_one (v := v) hr
        have h := hleast t
        rw [hz s, hz t, ht] at h
        linarith
      · have hr1 : r = 1 := Subtype.ext
          (le_antisymm r.property.2 (le_of_not_gt hr))
        subst r
        have h0 : z (circularShift v s) ≤ z 0 := by
          obtain ⟨t, ht⟩ := circularShift_surj_lt_one (v := v) (show ((0 : I) : ℝ) < 1 by norm_num)
          have h := hleast t
          rw [hz s, hz t, ht] at h
          linarith
        rwa [← label_zero_one_eq hL]
    by_contra hne
    exact not_lt_of_ge (hmin (leastTime z))
      (leastTime_strict hL (circularShift v s) hne)
  · intro hs t
    rw [hz s, hz t, hs]
    linarith [leastTime_mem z (circularShift v t)]

private def A₁ {κ : Type*} (F : Set (Fin 2 ⊕ κ → Fin 2 ⊕ κ → ℝ)) :
    Set (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)) :=
  {x | ∃ m : I, (∀ s : I, x.2.1 m ≤ x.2.1 s) ∧
    ∃ w : κ → I, arrayD x.2.2 (Sum.elim ![0, m] w) ∈ F}

private def A₂ {κ : Type*} (F : Set (Fin 2 ⊕ κ → Fin 2 ⊕ κ → ℝ)) :
    Set (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)) :=
  {x | ∃ m : I, (∀ s : I, x.2.1 m ≤ x.2.1 s) ∧
    ∃ w : κ → I, arrayD x.2.2 (Sum.elim ![m, 0] w) ∈ F}

private lemma reroot_mem_A₁_iff {e z : C(I, ℝ)} {D : C(I × I, ℝ)} {κ : Type*}
    {F : Set (Fin 2 ⊕ κ → Fin 2 ⊕ κ → ℝ)} (v : I)
    (hL : IsLimitCode e z D)
    (hR : ∀ u s t : I,
      (rerootTriple u (e, z, D)).1 s = codingDist e u (circularShift u s) ∧
      (rerootTriple u (e, z, D)).2.1 s = z (circularShift u s) - z u ∧
      (rerootTriple u (e, z, D)).2.2 (s, t) = D (circularShift u s, circularShift u t)) :
    rerootTriple v (e, z, D) ∈ A₁ F ↔
      ∃ w : κ → I, arrayD D (Sum.elim ![v, leastTime z] w) ∈ F := by
  classical
  let y := rerootTriple v (e, z, D)
  have hz : ∀ t : I, y.2.1 t = z (circularShift v t) - z v := fun t => (hR v t 0).2.1
  have hD : ∀ a b : I, y.2.2 (a, b) = D (circularShift v a, circularShift v b) :=
    fun a b => (hR v a b).2.2
  have hleast : ∀ s : I, (∀ t : I, y.2.1 s ≤ y.2.1 t) ↔
      circularShift v s = leastTime z := fun s => reroot_least_iff (s := s) hL hz
  constructor
  · intro hy
    obtain ⟨s, hsleast, w', hw'⟩ := hy
    have hs : circularShift v s = leastTime z := (hleast s).mp hsleast
    refine ⟨fun j => circularShift v (w' j), ?_⟩
    rw [← arrayD_reroot_eq₁ hL hs w' hD]
    exact hw'
  · rintro ⟨w, hw⟩
    let s0 : I := Classical.choose (circularShift_surj_lt_one (v := v) (leastTime_lt_one hL))
    have hs0 : circularShift v s0 = leastTime z :=
      Classical.choose_spec (circularShift_surj_lt_one (v := v) (leastTime_lt_one hL))
    let w' : κ → I := fun j =>
      Classical.choose (circularShift_surj_lt_one (v := v) (reduceOne_lt_one (w j)))
    have hw' : ∀ j : κ, circularShift v (w' j) = reduceOne (w j) := fun j =>
      Classical.choose_spec (circularShift_surj_lt_one (v := v) (reduceOne_lt_one (w j)))
    refine ⟨s0, (hleast s0).mpr hs0, w', ?_⟩
    rw [arrayD_reroot_eq₁ hL hs0 w' hD]
    have hseq : (fun j : κ => circularShift v (w' j)) = fun j => reduceOne (w j) :=
      funext hw'
    rw [hseq, arrayD_reduceOne_eq hL v (leastTime z) w]
    exact hw

private lemma reroot_mem_A₂_iff {e z : C(I, ℝ)} {D : C(I × I, ℝ)} {κ : Type*}
    {F : Set (Fin 2 ⊕ κ → Fin 2 ⊕ κ → ℝ)} (v : I)
    (hL : IsLimitCode e z D)
    (hR : ∀ u s t : I,
      (rerootTriple u (e, z, D)).1 s = codingDist e u (circularShift u s) ∧
      (rerootTriple u (e, z, D)).2.1 s = z (circularShift u s) - z u ∧
      (rerootTriple u (e, z, D)).2.2 (s, t) = D (circularShift u s, circularShift u t)) :
    rerootTriple v (e, z, D) ∈ A₂ F ↔
      ∃ w : κ → I, arrayD D (Sum.elim ![leastTime z, v] w) ∈ F := by
  classical
  let y := rerootTriple v (e, z, D)
  have hz : ∀ t : I, y.2.1 t = z (circularShift v t) - z v := fun t => (hR v t 0).2.1
  have hD : ∀ a b : I, y.2.2 (a, b) = D (circularShift v a, circularShift v b) :=
    fun a b => (hR v a b).2.2
  have hleast : ∀ s : I, (∀ t : I, y.2.1 s ≤ y.2.1 t) ↔
      circularShift v s = leastTime z := fun s => reroot_least_iff (s := s) hL hz
  constructor
  · intro hy
    obtain ⟨s, hsleast, w', hw'⟩ := hy
    have hs : circularShift v s = leastTime z := (hleast s).mp hsleast
    refine ⟨fun j => circularShift v (w' j), ?_⟩
    rw [← arrayD_reroot_eq₂ hL hs w' hD]
    exact hw'
  · rintro ⟨w, hw⟩
    let s0 : I := Classical.choose (circularShift_surj_lt_one (v := v) (leastTime_lt_one hL))
    have hs0 : circularShift v s0 = leastTime z :=
      Classical.choose_spec (circularShift_surj_lt_one (v := v) (leastTime_lt_one hL))
    let w' : κ → I := fun j =>
      Classical.choose (circularShift_surj_lt_one (v := v) (reduceOne_lt_one (w j)))
    have hw' : ∀ j : κ, circularShift v (w' j) = reduceOne (w j) := fun j =>
      Classical.choose_spec (circularShift_surj_lt_one (v := v) (reduceOne_lt_one (w j)))
    refine ⟨s0, (hleast s0).mpr hs0, w', ?_⟩
    rw [arrayD_reroot_eq₂ hL hs0 w' hD]
    have hseq : (fun j : κ => circularShift v (w' j)) = fun j => reduceOne (w j) :=
      funext hw'
    rw [hseq]
    rw [arrayD_reduceOne_eq hL (leastTime z) v w]
    exact hw

private lemma isClosed_leastLabelSet :
    IsClosed {p : (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)) × I |
      ∀ s : I, p.1.2.1 p.2 ≤ p.1.2.1 s} := by
  have hset : {p : (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)) × I |
      ∀ s : I, p.1.2.1 p.2 ≤ p.1.2.1 s} =
      ⋂ s : I, {p : (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)) × I |
        p.1.2.1 p.2 ≤ p.1.2.1 s} := by
    ext p; simp
  rw [hset]
  apply isClosed_iInter
  intro s
  have hlabel : Continuous (fun p : (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)) × I =>
      p.1.2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_fst)
  have hleft : Continuous (fun p : (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)) × I =>
      p.1.2.1 p.2) :=
    continuous_eval.comp (hlabel.prodMk continuous_snd)
  have hright : Continuous (fun p : (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)) × I =>
      p.1.2.1 s) :=
    continuous_eval.comp (hlabel.prodMk continuous_const)
  exact isClosed_le hleft hright

private lemma continuous_arrayMap' {α : Type*} :
    Continuous (fun p : C(I × I, ℝ) × (α → I) =>
      (fun i j : α => p.1 (p.2 i, p.2 j))) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  have h1 : Continuous (fun p : C(I × I, ℝ) × (α → I) => p.1) := continuous_fst
  have h2 : Continuous (fun p : C(I × I, ℝ) × (α → I) => p.2 i) :=
    (continuous_apply i).comp continuous_snd
  have h3 : Continuous (fun p : C(I × I, ℝ) × (α → I) => p.2 j) :=
    (continuous_apply j).comp continuous_snd
  exact continuous_eval.comp (h1.prodMk (h2.prodMk h3))

private lemma continuous_markedArray₁ {κ : Type*} [Fintype κ] :
    Continuous (fun z : (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)) × (I × (κ → I)) =>
      arrayD z.1.2.2 (Sum.elim ![0, z.2.1] z.2.2)) := by
  have hg : Continuous (fun z : (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)) × (I × (κ → I)) =>
      Sum.elim ![0, z.2.1] z.2.2 : _ → Fin 2 ⊕ κ → I) := by
    apply continuous_pi
    intro i
    cases i with
    | inl k =>
      fin_cases k <;> simp [Sum.elim] <;> fun_prop
    | inr j =>
      simp [Sum.elim]
      fun_prop
  have hD : Continuous (fun z : (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)) × (I × (κ → I)) =>
      z.1.2.2) := by fun_prop
  exact continuous_arrayMap'.comp (hD.prodMk hg)

private lemma continuous_markedArray₂ {κ : Type*} [Fintype κ] :
    Continuous (fun z : (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)) × (I × (κ → I)) =>
      arrayD z.1.2.2 (Sum.elim ![z.2.1, 0] z.2.2)) := by
  have hg : Continuous (fun z : (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)) × (I × (κ → I)) =>
      Sum.elim ![z.2.1, 0] z.2.2 : _ → Fin 2 ⊕ κ → I) := by
    apply continuous_pi
    intro i
    cases i with
    | inl k =>
      fin_cases k <;> simp [Sum.elim] <;> fun_prop
    | inr j =>
      simp [Sum.elim]
      fun_prop
  have hD : Continuous (fun z : (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)) × (I × (κ → I)) =>
      z.1.2.2) := by fun_prop
  exact continuous_arrayMap'.comp (hD.prodMk hg)

private lemma isClosed_A₁ {κ : Type*} [Fintype κ]
    {F : Set (Fin 2 ⊕ κ → Fin 2 ⊕ κ → ℝ)} (hF : IsClosed F) : IsClosed (A₁ F) := by
  classical
  let S : Set ((C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)) × (I × (κ → I))) :=
    {z | (∀ s : I, z.1.2.1 z.2.1 ≤ z.1.2.1 s) ∧
      arrayD z.1.2.2 (Sum.elim ![0, z.2.1] z.2.2) ∈ F}
  have hcond : IsClosed {z : (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)) × (I × (κ → I)) |
      ∀ s : I, z.1.2.1 z.2.1 ≤ z.1.2.1 s} :=
    isClosed_leastLabelSet.preimage
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have hpre : IsClosed {z : (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)) × (I × (κ → I)) |
      arrayD z.1.2.2 (Sum.elim ![0, z.2.1] z.2.2) ∈ F} :=
    hF.preimage continuous_markedArray₁
  have hS : IsClosed S := hcond.inter hpre
  have himg : Prod.fst '' S = A₁ F := by
    ext x
    simp [S, A₁, Prod.exists]
  rw [← himg]
  exact isClosedMap_fst_of_compactSpace S hS

private lemma isClosed_A₂ {κ : Type*} [Fintype κ]
    {F : Set (Fin 2 ⊕ κ → Fin 2 ⊕ κ → ℝ)} (hF : IsClosed F) : IsClosed (A₂ F) := by
  classical
  let S : Set ((C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)) × (I × (κ → I))) :=
    {z | (∀ s : I, z.1.2.1 z.2.1 ≤ z.1.2.1 s) ∧
      arrayD z.1.2.2 (Sum.elim ![z.2.1, 0] z.2.2) ∈ F}
  have hcond : IsClosed {z : (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)) × (I × (κ → I)) |
      ∀ s : I, z.1.2.1 z.2.1 ≤ z.1.2.1 s} :=
    isClosed_leastLabelSet.preimage
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have hpre : IsClosed {z : (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)) × (I × (κ → I)) |
      arrayD z.1.2.2 (Sum.elim ![z.2.1, 0] z.2.2) ∈ F} :=
    hF.preimage continuous_markedArray₂
  have hS : IsClosed S := hcond.inter hpre
  have himg : Prod.fst '' S = A₂ F := by
    ext x
    simp [S, A₂, Prod.exists]
  rw [← himg]
  exact isClosedMap_fst_of_compactSpace S hS

private def restIdx {p : ℕ} : Fin 2 ⊕ Fin p → Option (Fin (p + 1))
  | Sum.inl 0 => none
  | Sum.inl 1 => some 0
  | Sum.inr i => some i.succ

private def matrixFromPair {p : ℕ}
    (pair : (Fin (p + 1) → ℝ) × (Fin (p + 1) → Fin (p + 1) → ℝ)) :
    Fin 2 ⊕ Fin p → Fin 2 ⊕ Fin p → ℝ :=
  fun i j =>
    match restIdx i, restIdx j with
    | none, none => 0
    | none, some t => pair.1 t
    | some s, none => pair.1 s
    | some s, some t => pair.2 s t

private lemma continuous_matrixFromPair {p : ℕ} : Continuous (@matrixFromPair p) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  unfold matrixFromPair
  cases hi : restIdx i <;> cases hj : restIdx j <;> simp <;> fun_prop

private def gSplit {p : ℕ} (u : I) (T : Fin (p + 1) → I) : Fin 2 ⊕ Fin p → I :=
  Sum.elim ![u, T 0] (fun i : Fin p => T i.succ)

private lemma arrayD_gSplit_eq_matrixFromPair {p : ℕ} {D : C(I × I, ℝ)}
    (hps : IsPseudoDist fun s t => D (s, t)) (u : I) (T : Fin (p + 1) → I) :
    arrayD D (gSplit u T) =
      matrixFromPair ((fun i => D (u, T i)), (fun i j => D (T i, T j))) := by
  funext i j
  cases i with
  | inl i =>
    fin_cases i <;> cases j with
    | inl j =>
      fin_cases j <;> simp [arrayD, gSplit, matrixFromPair, restIdx, Sum.elim,
        hps.self, hps.symm]
    | inr j =>
      simp [arrayD, gSplit, matrixFromPair, restIdx, Sum.elim, hps.symm]
  | inr i =>
    cases j with
    | inl j =>
      fin_cases j <;> simp [arrayD, gSplit, matrixFromPair, restIdx, Sum.elim, hps.symm]
    | inr j =>
      simp [arrayD, gSplit, matrixFromPair, restIdx, Sum.elim]

private abbrev Triple := C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)

private lemma measurable_sumElim {X α β : Type*} [MeasurableSpace X]
    {g : X → α → I} {h : X → β → I} (hg : Measurable g) (hh : Measurable h) :
    Measurable (fun x => Sum.elim (g x) (h x) : X → α ⊕ β → I) := by
  apply measurable_pi_iff.mpr
  intro i
  cases i with
  | inl a => exact (measurable_pi_apply a).comp hg
  | inr b => exact (measurable_pi_apply b).comp hh

private lemma measurable_vec2 {X : Type*} [MeasurableSpace X] {f g : X → I}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => (![f x, g x] : Fin 2 → I)) := by
  apply measurable_pi_iff.mpr
  intro i
  fin_cases i
  · simpa using hf
  · simpa using hg

private lemma measurable_arrayD {X κ : Type*} [Fintype κ] [MeasurableSpace X]
    {D : X → C(I × I, ℝ)} {g : X → Fin 2 ⊕ κ → I}
    (hD : Measurable D) (hg : Measurable g) :
    Measurable (fun x => arrayD (D x) (g x)) := by
  apply measurable_pi_iff.mpr
  intro i
  apply measurable_pi_iff.mpr
  intro j
  have hgi : Measurable (fun x => g x i) := (measurable_pi_apply i).comp hg
  have hgj : Measurable (fun x => g x j) := (measurable_pi_apply j).comp hg
  exact continuous_eval.measurable.comp (hD.prodMk (hgi.prodMk hgj))

private lemma measurable_distOf : Measurable (fun x : Triple => x.2.2) := by fun_prop
private lemma measurable_labelOf : Measurable (fun x : Triple => x.2.1) := by fun_prop

private lemma measurable_leastTime_triple :
    Measurable (fun x : Triple => leastTime x.2.1) :=
  measurable_leastTime.comp measurable_labelOf

private noncomputable def ΦvP (p : ℕ) (z : (Triple × I) × (Fin p → I)) :
    Fin 2 ⊕ Fin p → Fin 2 ⊕ Fin p → ℝ :=
  arrayD z.1.1.2.2 (Sum.elim ![z.1.2, leastTime z.1.1.2.1] z.2)

private noncomputable def ΦmP (p : ℕ) (z : (Triple × I) × (Fin p → I)) :
    Fin 2 ⊕ Fin p → Fin 2 ⊕ Fin p → ℝ :=
  arrayD z.1.1.2.2 (Sum.elim ![leastTime z.1.1.2.1, z.1.2] z.2)

private noncomputable def ΦmT (p : ℕ) (z : Triple × (Fin (p + 1) → I)) :
    Fin 2 ⊕ Fin p → Fin 2 ⊕ Fin p → ℝ :=
  arrayD z.1.2.2 (gSplit (leastTime z.1.2.1) z.2)

private def ΦUT (p : ℕ) (z : Triple × (I × (Fin (p + 1) → I))) :
    Fin 2 ⊕ Fin p → Fin 2 ⊕ Fin p → ℝ :=
  arrayD z.1.2.2 (gSplit z.2.1 z.2.2)

private lemma measurable_ΦvP (p : ℕ) : Measurable (ΦvP p) := by
  have hD : Measurable (fun z : (Triple × I) × (Fin p → I) => z.1.1.2.2) := by fun_prop
  have hV : Measurable (fun z : (Triple × I) × (Fin p → I) => z.1.2) := by fun_prop
  have hm : Measurable (fun z : (Triple × I) × (Fin p → I) => leastTime z.1.1.2.1) :=
    measurable_leastTime_triple.comp (by
      fun_prop : Measurable fun z : (Triple × I) × (Fin p → I) => z.1.1)
  have hvec : Measurable (fun z : (Triple × I) × (Fin p → I) =>
      (![z.1.2, leastTime z.1.1.2.1] : Fin 2 → I)) := measurable_vec2 hV hm
  have hw : Measurable (fun z : (Triple × I) × (Fin p → I) => z.2) := by fun_prop
  exact measurable_arrayD hD (measurable_sumElim hvec hw)

private lemma measurable_ΦmP (p : ℕ) : Measurable (ΦmP p) := by
  have hD : Measurable (fun z : (Triple × I) × (Fin p → I) => z.1.1.2.2) := by fun_prop
  have hV : Measurable (fun z : (Triple × I) × (Fin p → I) => z.1.2) := by fun_prop
  have hm : Measurable (fun z : (Triple × I) × (Fin p → I) => leastTime z.1.1.2.1) :=
    measurable_leastTime_triple.comp (by
      fun_prop : Measurable fun z : (Triple × I) × (Fin p → I) => z.1.1)
  have hvec : Measurable (fun z : (Triple × I) × (Fin p → I) =>
      (![leastTime z.1.1.2.1, z.1.2] : Fin 2 → I)) := measurable_vec2 hm hV
  have hw : Measurable (fun z : (Triple × I) × (Fin p → I) => z.2) := by fun_prop
  exact measurable_arrayD hD (measurable_sumElim hvec hw)

private lemma measurable_ΦmT (p : ℕ) : Measurable (ΦmT p) := by
  have hD : Measurable (fun z : Triple × (Fin (p + 1) → I) => z.1.2.2) := by fun_prop
  have hm : Measurable (fun z : Triple × (Fin (p + 1) → I) => leastTime z.1.2.1) :=
    measurable_leastTime_triple.comp (by
      fun_prop : Measurable fun z : Triple × (Fin (p + 1) → I) => z.1)
  have hT : Measurable (fun z : Triple × (Fin (p + 1) → I) => z.2) := by fun_prop
  have hg : Measurable (fun z : Triple × (Fin (p + 1) → I) => gSplit (leastTime z.1.2.1) z.2) := by
    unfold gSplit
    apply measurable_sumElim
    · exact measurable_vec2 hm ((measurable_pi_apply 0).comp hT)
    · -- fun z i => z.2 i.succ
      apply measurable_pi_iff.mpr
      intro i
      exact (measurable_pi_apply i.succ).comp hT
  exact measurable_arrayD hD hg

private lemma measurable_ΦUT (p : ℕ) : Measurable (ΦUT p) := by
  have hD : Measurable (fun z : Triple × (I × (Fin (p + 1) → I)) => z.1.2.2) := by fun_prop
  have hu : Measurable (fun z : Triple × (I × (Fin (p + 1) → I)) => z.2.1) := by fun_prop
  have hT : Measurable (fun z : Triple × (I × (Fin (p + 1) → I)) => z.2.2) := by fun_prop
  have hg : Measurable (fun z : Triple × (I × (Fin (p + 1) → I)) => gSplit z.2.1 z.2.2) := by
    unfold gSplit
    apply measurable_sumElim
    · exact measurable_vec2 hu ((measurable_pi_apply 0).comp hT)
    · apply measurable_pi_iff.mpr
      intro i
      exact (measurable_pi_apply i.succ).comp hT
  exact measurable_arrayD hD hg

private abbrev PairSpace (p : ℕ) :=
  (Fin (p + 1) → ℝ) × (Fin (p + 1) → Fin (p + 1) → ℝ)

private noncomputable def pairUT (p : ℕ)
    (z : Triple × (I × (Fin (p + 1) → I))) : PairSpace p :=
  ((fun i => z.1.2.2 (z.2.1, z.2.2 i)),
    (fun i j => z.1.2.2 (z.2.2 i, z.2.2 j)))

private noncomputable def pairZ (p : ℕ) (z : Triple × (Fin (p + 1) → I)) : PairSpace p :=
  ((fun i => z.1.2.1 (z.2 i) - ⨅ r : I, z.1.2.1 r),
    (fun i j => z.1.2.2 (z.2 i, z.2 j)))

private noncomputable def pairM (p : ℕ) (z : Triple × (Fin (p + 1) → I)) : PairSpace p :=
  ((fun i => z.1.2.2 (leastTime z.1.2.1, z.2 i)),
    (fun i j => z.1.2.2 (z.2 i, z.2 j)))

private lemma measurable_eval2 {X : Type*} [MeasurableSpace X]
    {f : X → C(I × I, ℝ)} {a b : X → I}
    (hf : Measurable f) (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun x => f x (a x, b x)) :=
  continuous_eval.measurable.comp (hf.prodMk (ha.prodMk hb))

private lemma measurable_pairUT (p : ℕ) : Measurable (pairUT p) := by
  have hD : Measurable (fun z : Triple × (I × (Fin (p + 1) → I)) => z.1.2.2) := by fun_prop
  have hu : Measurable (fun z : Triple × (I × (Fin (p + 1) → I)) => z.2.1) := by fun_prop
  have hT : Measurable (fun z : Triple × (I × (Fin (p + 1) → I)) => z.2.2) := by fun_prop
  have hv : Measurable (fun z : Triple × (I × (Fin (p + 1) → I)) =>
      fun i : Fin (p + 1) => z.1.2.2 (z.2.1, z.2.2 i)) := by
    apply measurable_pi_iff.mpr
    intro i
    exact measurable_eval2 hD hu ((measurable_pi_apply i).comp hT)
  have hA : Measurable (fun z : Triple × (I × (Fin (p + 1) → I)) =>
      fun i j : Fin (p + 1) => z.1.2.2 (z.2.2 i, z.2.2 j)) := by
    apply measurable_pi_iff.mpr
    intro i
    apply measurable_pi_iff.mpr
    intro j
    exact measurable_eval2 hD ((measurable_pi_apply i).comp hT) ((measurable_pi_apply j).comp hT)
  exact hv.prodMk hA

private lemma measurable_pairM (p : ℕ) : Measurable (pairM p) := by
  have hD : Measurable (fun z : Triple × (Fin (p + 1) → I) => z.1.2.2) := by fun_prop
  have hm : Measurable (fun z : Triple × (Fin (p + 1) → I) => leastTime z.1.2.1) :=
    measurable_leastTime_triple.comp (by
      fun_prop : Measurable fun z : Triple × (Fin (p + 1) → I) => z.1)
  have hT : Measurable (fun z : Triple × (Fin (p + 1) → I) => z.2) := by fun_prop
  have hv : Measurable (fun z : Triple × (Fin (p + 1) → I) =>
      fun i : Fin (p + 1) => z.1.2.2 (leastTime z.1.2.1, z.2 i)) := by
    apply measurable_pi_iff.mpr
    intro i
    exact measurable_eval2 hD hm ((measurable_pi_apply i).comp hT)
  have hA : Measurable (fun z : Triple × (Fin (p + 1) → I) =>
      fun i j : Fin (p + 1) => z.1.2.2 (z.2 i, z.2 j)) := by
    apply measurable_pi_iff.mpr
    intro i
    apply measurable_pi_iff.mpr
    intro j
    exact measurable_eval2 hD ((measurable_pi_apply i).comp hT) ((measurable_pi_apply j).comp hT)
  exact hv.prodMk hA

private lemma ae_isLimitCode_prod_fst {μ : Measure Triple} {β : Type*} [MeasurableSpace β]
    {ν : Measure β} [IsProbabilityMeasure ν]
    (hL : ∀ᵐ x ∂μ, IsLimitCode x.1 x.2.1 x.2.2) :
    ∀ᵐ z ∂(μ.prod ν), IsLimitCode z.1.1 z.1.2.1 z.1.2.2 := by
  have hmap : (μ.prod ν).map Prod.fst = μ := by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have h' : ∀ᵐ x ∂(μ.prod ν).map Prod.fst, IsLimitCode x.1 x.2.1 x.2.2 := by
    rw [hmap]
    exact hL
  exact ae_of_ae_map measurable_fst.aemeasurable h'

private lemma sampled_law_step {π : ProbabilityMeasure Triple} (h : IsScaledTripleLimit π)
    (p : ℕ) :
    let μ : Measure Triple := π
    let νT : Measure (Triple × (Fin (p + 1) → I)) :=
      μ.prod (volume : Measure (Fin (p + 1) → I))
    let νUT : Measure (Triple × (I × (Fin (p + 1) → I))) :=
      μ.prod (volume : Measure (I × (Fin (p + 1) → I)))
    νUT.map (ΦUT p) = νT.map (ΦmT p) := by
  intro μ νT νUT
  have hdist := IsScaledTripleLimit.map_dist_eq_map_label h (p + 1)
  have hpair1 : νUT.map (pairUT p) = νT.map (pairZ p) := hdist
  have haeT : ∀ᵐ z ∂νT, IsLimitCode z.1.1 z.1.2.1 z.1.2.2 :=
    ae_isLimitCode_prod_fst h.ae_isLimitCode
  have hpair2 : νUT.map (pairUT p) = νT.map (pairM p) := by
    rw [hpair1]
    apply Measure.map_congr
    filter_upwards [haeT] with z hz
    apply Prod.ext
    · funext i
      have hm := leastTime_min_eq z.1.2.1
      have hD := D_eq_label_sub_on_limitCode hz (z.2 i)
      change z.1.2.1 (z.2 i) - ⨅ r : I, z.1.2.1 r =
        z.1.2.2 (leastTime z.1.2.1, z.2 i)
      rw [← hm, ← hD]
    · rfl
  have hmat : (νUT.map (pairUT p)).map matrixFromPair =
      (νT.map (pairM p)).map matrixFromPair := congrArg _ hpair2
  rw [Measure.map_map continuous_matrixFromPair.measurable (measurable_pairUT p)] at hmat
  rw [Measure.map_map continuous_matrixFromPair.measurable (measurable_pairM p)] at hmat
  have haeUT : ∀ᵐ z ∂νUT, IsLimitCode z.1.1 z.1.2.1 z.1.2.2 :=
    ae_isLimitCode_prod_fst h.ae_isLimitCode
  have hleft : (matrixFromPair ∘ pairUT p) =ᵐ[νUT] ΦUT p := by
    filter_upwards [haeUT] with z hz
    change matrixFromPair (pairUT p z) = arrayD z.1.2.2 (gSplit z.2.1 z.2.2)
    exact (arrayD_gSplit_eq_matrixFromPair hz.isPseudoDist z.2.1 z.2.2).symm
  have hright : (matrixFromPair ∘ pairM p) =ᵐ[νT] ΦmT p := by
    filter_upwards [haeT] with z hz
    change matrixFromPair (pairM p z) =
      arrayD z.1.2.2 (gSplit (leastTime z.1.2.1) z.2)
    exact (arrayD_gSplit_eq_matrixFromPair hz.isPseudoDist (leastTime z.1.2.1) z.2).symm
  rw [Measure.map_congr hleft, Measure.map_congr hright] at hmat
  exact hmat

private noncomputable def reindexMap (p : ℕ) :
    Triple × (Fin (p + 1) → I) → (Triple × I) × (Fin p → I) :=
  fun z => MeasurableEquiv.prodAssoc.symm
    (Prod.map id (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (p + 1) => I) 0) z)

private lemma reindexMap_apply (p : ℕ) (z : Triple × (Fin (p + 1) → I)) :
    reindexMap p z = ((z.1, z.2 0), fun i : Fin p => z.2 i.succ) := by
  unfold reindexMap
  simp only [MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_zero]
  change (Equiv.prodAssoc Triple I (Fin p → I)).symm (z.1, (z.2 0, Fin.tail z.2)) =
    ((z.1, z.2 0), fun i => z.2 i.succ)
  rw [Equiv.prodAssoc_symm_apply]
  rfl

private lemma measurePreserving_reindexMap (μ : Measure Triple) [SFinite μ] (p : ℕ) :
    MeasurePreserving (reindexMap p)
      (μ.prod (volume : Measure (Fin (p + 1) → I)))
      ((μ.prod (volume : Measure I)).prod (volume : Measure (Fin p → I))) := by
  let eT : (Fin (p + 1) → I) ≃ᵐ I × (Fin p → I) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (p + 1) => I) 0
  have h1 : MeasurePreserving (Prod.map (id : Triple → Triple) eT)
      (μ.prod (volume : Measure (Fin (p + 1) → I)))
      (μ.prod ((volume : Measure I).prod (volume : Measure (Fin p → I)))) :=
    (MeasurePreserving.id μ).prod
      (volume_preserving_piFinSuccAbove (fun _ : Fin (p + 1) => I) 0)
  have h2 : MeasurePreserving (MeasurableEquiv.prodAssoc.symm)
      (μ.prod ((volume : Measure I).prod (volume : Measure (Fin p → I))))
      ((μ.prod (volume : Measure I)).prod (volume : Measure (Fin p → I))) :=
    (measurePreserving_prodAssoc μ (volume : Measure I)
      (volume : Measure (Fin p → I))).symm
  exact h2.comp h1

private lemma ΦmP_reindexMap (p : ℕ) (z : Triple × (Fin (p + 1) → I)) :
    ΦmP p (reindexMap p z) = ΦmT p z := by
  rw [reindexMap_apply]
  simp only [ΦmP, ΦmT, gSplit]

private def swapIndex {κ : Type*} : Fin 2 ⊕ κ → Fin 2 ⊕ κ
  | Sum.inl 0 => Sum.inl 1
  | Sum.inl 1 => Sum.inl 0
  | Sum.inr i => Sum.inr i

private def permSwap {κ : Type*}
    (A : Fin 2 ⊕ κ → Fin 2 ⊕ κ → ℝ) : Fin 2 ⊕ κ → Fin 2 ⊕ κ → ℝ :=
  fun i j => A (swapIndex i) (swapIndex j)

private lemma continuous_permSwap {κ : Type*} : Continuous (permSwap (κ := κ)) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact (continuous_apply (swapIndex j)).comp (continuous_apply (swapIndex i))

private lemma permSwap_arrayD {κ : Type*} (D : C(I × I, ℝ)) (g : Fin 2 ⊕ κ → I) :
    permSwap (arrayD D g) = arrayD D (g ∘ swapIndex) := rfl

private lemma permSwap_ΦmP (p : ℕ) (z : (Triple × I) × (Fin p → I)) :
    permSwap (ΦmP p z) = ΦvP p z := by
  rw [ΦmP, permSwap_arrayD]
  have hvec : (Sum.elim ![leastTime z.1.1.2.1, z.1.2] z.2 ∘ swapIndex) =
      Sum.elim ![z.1.2, leastTime z.1.1.2.1] z.2 := by
    funext i
    cases i with
    | inl k => fin_cases k <;> simp [Sum.elim, swapIndex]
    | inr k => simp [Sum.elim, swapIndex]
  rw [hvec, ← ΦvP]

private def swapUT (p : ℕ) (z : Triple × (I × (Fin (p + 1) → I))) :
    Triple × (I × (Fin (p + 1) → I)) :=
  (z.1, (z.2.2 0, Fin.cons z.2.1 (Fin.tail z.2.2)))

private lemma permSwap_ΦUT (p : ℕ) (z : Triple × (I × (Fin (p + 1) → I))) :
    permSwap (ΦUT p z) = ΦUT p (swapUT p z) := by
  rw [ΦUT, permSwap_arrayD]
  have hvec : (gSplit z.2.1 z.2.2 ∘ swapIndex) =
      gSplit (z.2.2 0) (Fin.cons z.2.1 (Fin.tail z.2.2)) := by
    funext i
    cases i with
    | inl k => fin_cases k <;> simp [gSplit, Sum.elim, swapIndex]
    | inr k => simp [gSplit, Sum.elim, swapIndex, Fin.tail]
  rw [hvec]
  rfl

private noncomputable def eT (p : ℕ) :
    (Fin (p + 1) → I) ≃ᵐ I × (Fin p → I) :=
  MeasurableEquiv.piFinSuccAbove (fun _ : Fin (p + 1) => I) 0

private lemma eT_apply (p : ℕ) (T : Fin (p + 1) → I) :
    eT p T = (T 0, Fin.tail T) := by
  simp only [eT, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_zero,
    Fin.consEquiv_symm_apply]

private lemma measurePreserving_eT (p : ℕ) :
    MeasurePreserving (eT p) (volume : Measure (Fin (p + 1) → I))
      (volume : Measure (I × (Fin p → I))) :=
  volume_preserving_piFinSuccAbove (fun _ : Fin (p + 1) => I) 0

private noncomputable def eUT (p : ℕ) :
    I × (Fin (p + 1) → I) ≃ᵐ (I × I) × (Fin p → I) where
  toFun w := ((w.1, w.2 0), Fin.tail w.2)
  invFun z := (z.1.1, Fin.cons z.1.2 z.2)
  left_inv w := by
    apply Prod.ext
    · rfl
    · simp
  right_inv z := by
    apply Prod.ext
    · apply Prod.ext <;> simp
    · simp
  measurable_toFun := by
    apply Measurable.prodMk
    · exact measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd)
    · exact measurable_pi_iff.mpr fun i => (measurable_pi_apply i.succ).comp measurable_snd
  measurable_invFun := by
    change Measurable (fun z : (I × I) × (Fin p → I) =>
      (z.1.1, Fin.cons (α := fun _ => I) z.1.2 z.2))
    apply Measurable.prodMk (measurable_fst.comp measurable_fst)
    apply measurable_pi_iff.mpr
    intro i
    refine Fin.cases ?_ ?_ i
    · exact measurable_snd.comp measurable_fst
    · intro j
      exact (measurable_pi_apply j).comp measurable_snd

private lemma eUT_apply (p : ℕ) (w : I × (Fin (p + 1) → I)) :
    eUT p w = ((w.1, w.2 0), Fin.tail w.2) := rfl

private lemma eUT_symm_apply (p : ℕ) (z : (I × I) × (Fin p → I)) :
    (eUT p).symm z = (z.1.1, Fin.cons z.1.2 z.2) := rfl

private lemma measurePreserving_eUT (p : ℕ) :
    MeasurePreserving (eUT p) (volume : Measure (I × (Fin (p + 1) → I)))
      (volume : Measure ((I × I) × (Fin p → I))) := by
  have h1 : MeasurePreserving (Prod.map (id : I → I) (eT p))
      (volume : Measure (I × (Fin (p + 1) → I)))
      (volume : Measure (I × (I × (Fin p → I)))) :=
    (MeasurePreserving.id _).prod (measurePreserving_eT p)
  have h2 : MeasurePreserving (MeasurableEquiv.prodAssoc.symm)
      (volume : Measure (I × (I × (Fin p → I))))
      (volume : Measure ((I × I) × (Fin p → I))) :=
    (measurePreserving_prodAssoc (volume : Measure I) (volume : Measure I)
      (volume : Measure (Fin p → I))).symm
  convert h2.comp h1 using 1
  funext w
  change eUT p w = MeasurableEquiv.prodAssoc.symm (w.1, eT p w.2)
  rw [eUT_apply, eT_apply]
  change ((w.1, w.2 0), Fin.tail w.2) =
    (Equiv.prodAssoc I I (Fin p → I)).symm (w.1, (w.2 0, Fin.tail w.2))
  rw [Equiv.prodAssoc_symm_apply]

private def swapCoord (p : ℕ) (w : I × (Fin (p + 1) → I)) : I × (Fin (p + 1) → I) :=
  (w.2 0, Fin.cons w.1 (Fin.tail w.2))

private lemma swapCoord_eq (p : ℕ) :
    swapCoord p = (eUT p).symm ∘
      (Prod.map Prod.swap (id : (Fin p → I) → (Fin p → I))) ∘ eUT p := by
  funext w
  change swapCoord p w =
    (eUT p).symm ((Prod.swap (w.1, w.2 0)), Fin.tail w.2)
  rw [eUT_symm_apply]
  rfl

private lemma measurePreserving_swapCoord (p : ℕ) :
    MeasurePreserving (swapCoord p) (volume : Measure (I × (Fin (p + 1) → I)))
      (volume : Measure (I × (Fin (p + 1) → I))) := by
  have hswap : MeasurePreserving
      (Prod.map Prod.swap (id : (Fin p → I) → (Fin p → I)))
      (volume : Measure ((I × I) × (Fin p → I)))
      (volume : Measure ((I × I) × (Fin p → I))) :=
    MeasurePreserving.prod Measure.measurePreserving_swap (MeasurePreserving.id _)
  have h := (measurePreserving_eUT p).symm.comp (hswap.comp (measurePreserving_eUT p))
  convert h using 1
  exact (swapCoord_eq p).symm

private lemma measurePreserving_swapUT (μ : Measure Triple) [SFinite μ] (p : ℕ) :
    MeasurePreserving (swapUT p)
      (μ.prod (volume : Measure (I × (Fin (p + 1) → I))))
      (μ.prod (volume : Measure (I × (Fin (p + 1) → I)))) := by
  have hcoord := measurePreserving_swapCoord p
  have h := (MeasurePreserving.id μ).prod hcoord
  convert h using 1
  funext z
  rfl

private lemma sampled_array_law_eq {π : ProbabilityMeasure Triple}
    (h : IsScaledTripleLimit π) (p : ℕ) :
    let μ : Measure Triple := π
    let νP : Measure ((Triple × I) × (Fin p → I)) :=
      (μ.prod (volume : Measure I)).prod (volume : Measure (Fin p → I))
    νP.map (ΦvP p) = νP.map (ΦmP p) := by
  intro μ νP
  let νT : Measure (Triple × (Fin (p + 1) → I)) :=
    μ.prod (volume : Measure (Fin (p + 1) → I))
  let νUT : Measure (Triple × (I × (Fin (p + 1) → I))) :=
    μ.prod (volume : Measure (I × (Fin (p + 1) → I)))
  have hUT : νUT.map (ΦUT p) = νT.map (ΦmT p) := sampled_law_step h p
  have hun : MeasurePreserving (reindexMap p) νT νP := measurePreserving_reindexMap μ p
  have hP : νP.map (ΦmP p) = νT.map (ΦmT p) := by
    rw [← hun.map_eq]
    rw [Measure.map_map (measurable_ΦmP p) hun.measurable]
    apply Measure.map_congr
    exact Eventually.of_forall fun z => by
      simpa only [Function.comp_apply] using ΦmP_reindexMap p z
  have hperm : (νP.map (ΦmP p)).map (permSwap (κ := Fin p)) = νP.map (ΦvP p) := by
    rw [Measure.map_map (continuous_permSwap.measurable) (measurable_ΦmP p)]
    apply Measure.map_congr
    exact Eventually.of_forall fun z => by
      simpa only [Function.comp_apply] using permSwap_ΦmP p z
  have hswapUT : MeasurePreserving (swapUT p) νUT νUT :=
    measurePreserving_swapUT μ p
  have hswap : νUT.map (permSwap (κ := Fin p) ∘ ΦUT p) = νUT.map (ΦUT p) := by
    have hfun : (permSwap (κ := Fin p) ∘ ΦUT p) = ΦUT p ∘ swapUT p := by
      funext z
      exact permSwap_ΦUT p z
    rw [hfun]
    rw [← Measure.map_map (measurable_ΦUT p) hswapUT.measurable]
    rw [hswapUT.map_eq]
  calc
    νP.map (ΦvP p)
      = (νP.map (ΦmP p)).map (permSwap (κ := Fin p)) := hperm.symm
    _ = (νT.map (ΦmT p)).map (permSwap (κ := Fin p)) := by rw [hP]
    _ = (νUT.map (ΦUT p)).map (permSwap (κ := Fin p)) := by rw [hUT]
    _ = νUT.map (permSwap (κ := Fin p) ∘ ΦUT p) := by
      rw [Measure.map_map (continuous_permSwap.measurable) (measurable_ΦUT p)]
    _ = νUT.map (ΦUT p) := hswap
    _ = νT.map (ΦmT p) := hUT
    _ = νP.map (ΦmP p) := hP.symm

private def sampleArrayD (p : ℕ)
    (z : (C(I × I, ℝ) × (Fin 2 → I)) × (Fin p → I)) :
    Fin 2 ⊕ Fin p → Fin 2 ⊕ Fin p → ℝ :=
  arrayD z.1.1 (Sum.elim z.1.2 z.2)

private lemma continuous_sampleArrayD (p : ℕ) : Continuous (sampleArrayD p) := by
  have hg : Continuous (fun z : (C(I × I, ℝ) × (Fin 2 → I)) × (Fin p → I) =>
      Sum.elim z.1.2 z.2 : _ → Fin 2 ⊕ Fin p → I) := by
    apply continuous_pi
    intro i
    cases i with
    | inl k =>
      simp only [Sum.elim]
      fun_prop
    | inr j =>
      simp only [Sum.elim]
      fun_prop
  have hD : Continuous (fun z : (C(I × I, ℝ) × (Fin 2 → I)) × (Fin p → I) =>
      z.1.1) := by fun_prop
  exact continuous_arrayMap'.comp (hD.prodMk hg)

private noncomputable def f₁ :
    Triple × I → C(I × I, ℝ) × (Fin 2 → I) :=
  fun xv => (xv.1.2.2, ![xv.2, leastTime xv.1.2.1])

private noncomputable def f₂ :
    Triple × I → C(I × I, ℝ) × (Fin 2 → I) :=
  fun xv => (xv.1.2.2, ![leastTime xv.1.2.1, xv.2])

private lemma measurable_f₁ : Measurable f₁ := by
  have hD : Measurable (fun xv : Triple × I => xv.1.2.2) :=
    measurable_distOf.comp measurable_fst
  have hm : Measurable (fun xv : Triple × I => leastTime xv.1.2.1) :=
    measurable_leastTime_triple.comp measurable_fst
  have hv : Measurable (fun xv : Triple × I => xv.2) := measurable_snd
  have hvec : Measurable (fun xv : Triple × I =>
      (![xv.2, leastTime xv.1.2.1] : Fin 2 → I)) := measurable_vec2 hv hm
  exact hD.prodMk hvec

private lemma measurable_f₂ : Measurable f₂ := by
  have hD : Measurable (fun xv : Triple × I => xv.1.2.2) :=
    measurable_distOf.comp measurable_fst
  have hm : Measurable (fun xv : Triple × I => leastTime xv.1.2.1) :=
    measurable_leastTime_triple.comp measurable_fst
  have hv : Measurable (fun xv : Triple × I => xv.2) := measurable_snd
  have hvec : Measurable (fun xv : Triple × I =>
      (![leastTime xv.1.2.1, xv.2] : Fin 2 → I)) := measurable_vec2 hm hv
  exact hD.prodMk hvec

private noncomputable def volProbI : ProbabilityMeasure I :=
  Measure.toProbabilityMeasure (volume : Measure I)

private noncomputable def ν₁Of (π : ProbabilityMeasure Triple) :
    ProbabilityMeasure (C(I × I, ℝ) × (Fin 2 → I)) :=
  (π.prod volProbI).map f₁

private noncomputable def ν₂Of (π : ProbabilityMeasure Triple) :
    ProbabilityMeasure (C(I × I, ℝ) × (Fin 2 → I)) :=
  (π.prod volProbI).map f₂

private lemma sampled_map_eq_ΦvP (π : ProbabilityMeasure Triple) (p : ℕ) :
    Measure.map (sampleArrayD p)
        (((ν₁Of π : ProbabilityMeasure (C(I × I, ℝ) × (Fin 2 → I))) :
            Measure (C(I × I, ℝ) × (Fin 2 → I))).prod
          (volume : Measure (Fin p → I))) =
      Measure.map (ΦvP p)
        ((((π : Measure Triple).prod (volume : Measure I)).prod
          (volume : Measure (Fin p → I)))) := by
  let νP : Measure ((Triple × I) × (Fin p → I)) :=
    ((π : Measure Triple).prod (volume : Measure I)).prod
      (volume : Measure (Fin p → I))
  have hν₁ : (ν₁Of π : Measure (C(I × I, ℝ) × (Fin 2 → I))) =
      Measure.map f₁ (((π : Measure Triple).prod (volume : Measure I))) := by
    simp [ν₁Of, volProbI, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod]
  have hprod : (Measure.map f₁ (((π : Measure Triple).prod (volume : Measure I)))).prod
        (volume : Measure (Fin p → I)) =
      Measure.map (Prod.map f₁ id)
        ((((π : Measure Triple).prod (volume : Measure I)).prod
          (volume : Measure (Fin p → I)))) := by
    simpa only [Measure.map_id] using
      (Measure.map_prod_map (((π : Measure Triple).prod (volume : Measure I)))
        (volume : Measure (Fin p → I)) measurable_f₁ measurable_id)
  have hfun : (sampleArrayD p ∘ Prod.map f₁ id) = ΦvP p := by
    funext z
    rfl
  calc
    Measure.map (sampleArrayD p)
        (((ν₁Of π : ProbabilityMeasure (C(I × I, ℝ) × (Fin 2 → I))) :
            Measure (C(I × I, ℝ) × (Fin 2 → I))).prod
          (volume : Measure (Fin p → I)))
      = Measure.map (sampleArrayD p)
          ((Measure.map f₁ (((π : Measure Triple).prod (volume : Measure I)))).prod
            (volume : Measure (Fin p → I))) := by rw [hν₁]
    _ = Measure.map (sampleArrayD p)
          (Measure.map (Prod.map f₁ id)
            ((((π : Measure Triple).prod (volume : Measure I)).prod
              (volume : Measure (Fin p → I))))) := by rw [hprod]
    _ = Measure.map (sampleArrayD p ∘ Prod.map f₁ id) νP := by
      rw [Measure.map_map (continuous_sampleArrayD p).measurable
        (measurable_f₁.prodMap measurable_id)]
    _ = Measure.map (ΦvP p) νP := by rw [hfun]
    _ = Measure.map (ΦvP p)
        ((((π : Measure Triple).prod (volume : Measure I)).prod
          (volume : Measure (Fin p → I)))) := rfl

private lemma sampled_map_eq_ΦmP (π : ProbabilityMeasure Triple) (p : ℕ) :
    Measure.map (sampleArrayD p)
        (((ν₂Of π : ProbabilityMeasure (C(I × I, ℝ) × (Fin 2 → I))) :
            Measure (C(I × I, ℝ) × (Fin 2 → I))).prod
          (volume : Measure (Fin p → I))) =
      Measure.map (ΦmP p)
        ((((π : Measure Triple).prod (volume : Measure I)).prod
          (volume : Measure (Fin p → I)))) := by
  let νP : Measure ((Triple × I) × (Fin p → I)) :=
    ((π : Measure Triple).prod (volume : Measure I)).prod
      (volume : Measure (Fin p → I))
  have hν₂ : (ν₂Of π : Measure (C(I × I, ℝ) × (Fin 2 → I))) =
      Measure.map f₂ (((π : Measure Triple).prod (volume : Measure I))) := by
    simp [ν₂Of, volProbI, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod]
  have hprod : (Measure.map f₂ (((π : Measure Triple).prod (volume : Measure I)))).prod
        (volume : Measure (Fin p → I)) =
      Measure.map (Prod.map f₂ id)
        ((((π : Measure Triple).prod (volume : Measure I)).prod
          (volume : Measure (Fin p → I)))) := by
    simpa only [Measure.map_id] using
      (Measure.map_prod_map (((π : Measure Triple).prod (volume : Measure I)))
        (volume : Measure (Fin p → I)) measurable_f₂ measurable_id)
  have hfun : (sampleArrayD p ∘ Prod.map f₂ id) = ΦmP p := by
    funext z
    rfl
  calc
    Measure.map (sampleArrayD p)
        (((ν₂Of π : ProbabilityMeasure (C(I × I, ℝ) × (Fin 2 → I))) :
            Measure (C(I × I, ℝ) × (Fin 2 → I))).prod
          (volume : Measure (Fin p → I)))
      = Measure.map (sampleArrayD p)
          ((Measure.map f₂ (((π : Measure Triple).prod (volume : Measure I)))).prod
            (volume : Measure (Fin p → I))) := by rw [hν₂]
    _ = Measure.map (sampleArrayD p)
          (Measure.map (Prod.map f₂ id)
            ((((π : Measure Triple).prod (volume : Measure I)).prod
              (volume : Measure (Fin p → I))))) := by rw [hprod]
    _ = Measure.map (sampleArrayD p ∘ Prod.map f₂ id) νP := by
      rw [Measure.map_map (continuous_sampleArrayD p).measurable
        (measurable_f₂.prodMap measurable_id)]
    _ = Measure.map (ΦmP p) νP := by rw [hfun]
    _ = Measure.map (ΦmP p)
        ((((π : Measure Triple).prod (volume : Measure I)).prod
          (volume : Measure (Fin p → I)))) := rfl

private lemma sampled_measure_eq {π : ProbabilityMeasure Triple}
    (h : IsScaledTripleLimit π) (p : ℕ) :
    Measure.map (sampleArrayD p)
        (((ν₁Of π : ProbabilityMeasure (C(I × I, ℝ) × (Fin 2 → I))) :
            Measure (C(I × I, ℝ) × (Fin 2 → I))).prod
          (volume : Measure (Fin p → I))) =
      Measure.map (sampleArrayD p)
        (((ν₂Of π : ProbabilityMeasure (C(I × I, ℝ) × (Fin 2 → I))) :
            Measure (C(I × I, ℝ) × (Fin 2 → I))).prod
          (volume : Measure (Fin p → I))) := by
  rw [sampled_map_eq_ΦvP π p, sampled_map_eq_ΦmP π p]
  exact sampled_array_law_eq h p

private lemma isClosed_sampledSet {κ : Type*} [Fintype κ]
    {F : Set (Fin 2 ⊕ κ → Fin 2 ⊕ κ → ℝ)} (hF : IsClosed F) :
    IsClosed {y : C(I × I, ℝ) × (Fin 2 → I) |
      ∃ w : κ → I, arrayD y.1 (Sum.elim y.2 w) ∈ F} := by
  classical
  let S : Set ((C(I × I, ℝ) × (Fin 2 → I)) × (κ → I)) :=
    {z | arrayD z.1.1 (Sum.elim z.1.2 z.2) ∈ F}
  have hcont : Continuous (fun z : (C(I × I, ℝ) × (Fin 2 → I)) × (κ → I) =>
      arrayD z.1.1 (Sum.elim z.1.2 z.2)) := by
    have hg : Continuous (fun z : (C(I × I, ℝ) × (Fin 2 → I)) × (κ → I) =>
        Sum.elim z.1.2 z.2 : _ → Fin 2 ⊕ κ → I) := by
      apply continuous_pi
      intro i
      cases i with
      | inl k => simp only [Sum.elim]; fun_prop
      | inr j => simp only [Sum.elim]; fun_prop
    have hD : Continuous (fun z : (C(I × I, ℝ) × (Fin 2 → I)) × (κ → I) =>
        z.1.1) := by fun_prop
    exact continuous_arrayMap'.comp (hD.prodMk hg)
  have hS : IsClosed S := hF.preimage hcont
  have himg : Prod.fst '' S = {y : C(I × I, ℝ) × (Fin 2 → I) |
      ∃ w : κ → I, arrayD y.1 (Sum.elim y.2 w) ∈ F} := by
    ext y
    simp [S, Prod.exists]
  rw [← himg]
  exact isClosedMap_fst_of_compactSpace S hS

private lemma sampled_exists_eq {π : ProbabilityMeasure Triple}
    (h : IsScaledTripleLimit π) {κ : Type*} [Fintype κ]
    {F : Set (Fin 2 ⊕ κ → Fin 2 ⊕ κ → ℝ)} (hF : IsClosed F) :
    ((π : Measure Triple).prod (volume : Measure I))
        {xv : Triple × I | ∃ w : κ → I,
          (fun i j => xv.1.2.2 (Sum.elim ![xv.2, leastTime xv.1.2.1] w i,
            Sum.elim ![xv.2, leastTime xv.1.2.1] w j)) ∈ F} =
      ((π : Measure Triple).prod (volume : Measure I))
        {xv : Triple × I | ∃ w : κ → I,
          (fun i j => xv.1.2.2 (Sum.elim ![leastTime xv.1.2.1, xv.2] w i,
            Sum.elim ![leastTime xv.1.2.1, xv.2] w j)) ∈ F} := by
  classical
  let B : Set (C(I × I, ℝ) × (Fin 2 → I)) :=
    {y | ∃ w : κ → I,
      (fun i j => y.1 (Sum.elim y.2 w i, Sum.elim y.2 w j)) ∈ F}
  have hBmeas : MeasurableSet B := (isClosed_sampledSet hF).measurableSet
  have hfirst : (ν₁Of π : Measure (C(I × I, ℝ) × (Fin 2 → I))) B =
      (ν₂Of π : Measure (C(I × I, ℝ) × (Fin 2 → I))) B := by
    have hh : ∀ p : ℕ,
        ((ν₁Of π : Measure (C(I × I, ℝ) × (Fin 2 → I))).prod
            (volume : Measure (Fin p → I))).map
          (fun x => fun i j : Fin 2 ⊕ Fin p =>
            x.1.1 (Sum.elim x.1.2 x.2 i, Sum.elim x.1.2 x.2 j)) =
        ((ν₂Of π : Measure (C(I × I, ℝ) × (Fin 2 → I))).prod
            (volume : Measure (Fin p → I))).map
          (fun x => fun i j : Fin 2 ⊕ Fin p =>
            x.1.1 (Sum.elim x.1.2 x.2 i, Sum.elim x.1.2 x.2 j)) := by
      intro p
      have hfun : sampleArrayD p = (fun x : (C(I × I, ℝ) × (Fin 2 → I)) × (Fin p → I) =>
          fun i j : Fin 2 ⊕ Fin p =>
            x.1.1 (Sum.elim x.1.2 x.2 i, Sum.elim x.1.2 x.2 j)) := by
        funext x
        rfl
      simpa only [hfun] using sampled_measure_eq h p
    have := measure_exists_mem_eq_of_map_eq hh hF
    simpa only [B] using this
  have hmap₁ : (ν₁Of π : Measure (C(I × I, ℝ) × (Fin 2 → I))) B =
      ((π : Measure Triple).prod (volume : Measure I)) (f₁ ⁻¹' B) := by
    have hν : (ν₁Of π : Measure (C(I × I, ℝ) × (Fin 2 → I))) =
        Measure.map f₁ (((π : Measure Triple).prod (volume : Measure I))) := by
      simp [ν₁Of, volProbI, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod]
    rw [hν, Measure.map_apply measurable_f₁ hBmeas]
  have hmap₂ : (ν₂Of π : Measure (C(I × I, ℝ) × (Fin 2 → I))) B =
      ((π : Measure Triple).prod (volume : Measure I)) (f₂ ⁻¹' B) := by
    have hν : (ν₂Of π : Measure (C(I × I, ℝ) × (Fin 2 → I))) =
        Measure.map f₂ (((π : Measure Triple).prod (volume : Measure I))) := by
      simp [ν₂Of, volProbI, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod]
    rw [hν, Measure.map_apply measurable_f₂ hBmeas]
  have hpre₁ : f₁ ⁻¹' B = {xv : Triple × I | ∃ w : κ → I,
      (fun i j => xv.1.2.2 (Sum.elim ![xv.2, leastTime xv.1.2.1] w i,
        Sum.elim ![xv.2, leastTime xv.1.2.1] w j)) ∈ F} := by
    ext xv
    simp [B, f₁]
  have hpre₂ : f₂ ⁻¹' B = {xv : Triple × I | ∃ w : κ → I,
      (fun i j => xv.1.2.2 (Sum.elim ![leastTime xv.1.2.1, xv.2] w i,
        Sum.elim ![leastTime xv.1.2.1, xv.2] w j)) ∈ F} := by
    ext xv
    simp [B, f₂]
  rw [← hpre₁, ← hpre₂, ← hmap₁, ← hmap₂]
  exact hfirst

private lemma ae_prod_fst {β : Type*} [MeasurableSpace β] {μ : Measure Triple}
    {ν : Measure β} [IsProbabilityMeasure ν] {P : Triple → Prop}
    (h : ∀ᵐ x ∂μ, P x) : ∀ᵐ z ∂(μ.prod ν), P z.1 := by
  have hmap : (μ.prod ν).map Prod.fst = μ := by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have h' : ∀ᵐ x ∂(μ.prod ν).map Prod.fst, P x := by
    rw [hmap]
    exact h
  exact ae_of_ae_map measurable_fst.aemeasurable h'

private lemma continuous_rerootTriple_fixed (v : I) : Continuous (rerootTriple v) :=
  continuous_rerootTriple.comp (continuous_const.prodMk continuous_id)

private lemma prod_reroot_A₁_eq {π : ProbabilityMeasure Triple} (h : IsScaledTripleLimit π)
    {κ : Type*} [Fintype κ] {F : Set (Fin 2 ⊕ κ → Fin 2 ⊕ κ → ℝ)} (hF : IsClosed F) :
    ((π : Measure Triple).prod (volume : Measure I))
        {z : Triple × I | rerootTriple z.2 z.1 ∈ A₁ F} =
      (π : Measure Triple) (A₁ F) := by
  have hAmeas : MeasurableSet (A₁ F) := (isClosed_A₁ hF).measurableSet
  have hcont : Continuous (fun z : Triple × I => rerootTriple z.2 z.1) :=
    continuous_rerootTriple.comp (continuous_snd.prodMk continuous_fst)
  have hRmeas : MeasurableSet {z : Triple × I | rerootTriple z.2 z.1 ∈ A₁ F} :=
    hAmeas.preimage hcont.measurable
  rw [Measure.prod_apply_symm hRmeas]
  have hconst : ∀ v : I,
      (π : Measure Triple) ((fun x : Triple => (x, v)) ⁻¹'
        {z : Triple × I | rerootTriple z.2 z.1 ∈ A₁ F}) =
      (π : Measure Triple) (A₁ F) := by
    intro v
    have hpre : (fun x : Triple => (x, v)) ⁻¹'
        {z : Triple × I | rerootTriple z.2 z.1 ∈ A₁ F} =
        (rerootTriple v) ⁻¹' A₁ F := rfl
    have hmapv : Measure.map (rerootTriple v) (π : Measure Triple) = (π : Measure Triple) := by
      simpa only [ProbabilityMeasure.toMeasure_map] using
        congrArg (fun μ : ProbabilityMeasure Triple => (μ : Measure Triple))
          (h.map_rerootTriple v)
    rw [hpre, ← Measure.map_apply (continuous_rerootTriple_fixed v).measurable hAmeas, hmapv]
  simp_rw [hconst]
  simp [measure_univ]

private lemma prod_reroot_A₂_eq {π : ProbabilityMeasure Triple} (h : IsScaledTripleLimit π)
    {κ : Type*} [Fintype κ] {F : Set (Fin 2 ⊕ κ → Fin 2 ⊕ κ → ℝ)} (hF : IsClosed F) :
    ((π : Measure Triple).prod (volume : Measure I))
        {z : Triple × I | rerootTriple z.2 z.1 ∈ A₂ F} =
      (π : Measure Triple) (A₂ F) := by
  have hAmeas : MeasurableSet (A₂ F) := (isClosed_A₂ hF).measurableSet
  have hcont : Continuous (fun z : Triple × I => rerootTriple z.2 z.1) :=
    continuous_rerootTriple.comp (continuous_snd.prodMk continuous_fst)
  have hRmeas : MeasurableSet {z : Triple × I | rerootTriple z.2 z.1 ∈ A₂ F} :=
    hAmeas.preimage hcont.measurable
  rw [Measure.prod_apply_symm hRmeas]
  have hconst : ∀ v : I,
      (π : Measure Triple) ((fun x : Triple => (x, v)) ⁻¹'
        {z : Triple × I | rerootTriple z.2 z.1 ∈ A₂ F}) =
      (π : Measure Triple) (A₂ F) := by
    intro v
    have hpre : (fun x : Triple => (x, v)) ⁻¹'
        {z : Triple × I | rerootTriple z.2 z.1 ∈ A₂ F} =
        (rerootTriple v) ⁻¹' A₂ F := rfl
    have hmapv : Measure.map (rerootTriple v) (π : Measure Triple) = (π : Measure Triple) := by
      simpa only [ProbabilityMeasure.toMeasure_map] using
        congrArg (fun μ : ProbabilityMeasure Triple => (μ : Measure Triple))
          (h.map_rerootTriple v)
    rw [hpre, ← Measure.map_apply (continuous_rerootTriple_fixed v).measurable hAmeas, hmapv]
  simp_rw [hconst]
  simp [measure_univ]

private lemma reroot_preimage_ae_eq {π : ProbabilityMeasure Triple} (h : IsScaledTripleLimit π)
    {κ : Type*} [Fintype κ] {F : Set (Fin 2 ⊕ κ → Fin 2 ⊕ κ → ℝ)} :
    let μ : Measure Triple := π
    let ν : Measure I := volume
    {z : Triple × I | rerootTriple z.2 z.1 ∈ A₁ F} =ᵐ[μ.prod ν]
      {z : Triple × I | ∃ w : κ → I,
        arrayD z.1.2.2 (Sum.elim ![z.2, leastTime z.1.2.1] w) ∈ F} ∧
    {z : Triple × I | rerootTriple z.2 z.1 ∈ A₂ F} =ᵐ[μ.prod ν]
      {z : Triple × I | ∃ w : κ → I,
        arrayD z.1.2.2 (Sum.elim ![leastTime z.1.2.1, z.2] w) ∈ F} := by
  intro μ ν
  have hgood : ∀ᵐ x ∂(π : Measure Triple),
      IsLimitCode x.1 x.2.1 x.2.2 ∧
        (∀ u s t : I,
          (rerootTriple u x).1 s = codingDist x.1 u (circularShift u s) ∧
          (rerootTriple u x).2.1 s = x.2.1 (circularShift u s) - x.2.1 u ∧
          (rerootTriple u x).2.2 (s, t) =
            x.2.2 (circularShift u s, circularShift u t)) := by
    filter_upwards [h.ae_isLimitCode, h.ae_rerootTriple_apply] with x hL hR
    exact ⟨hL, hR⟩
  have hgood_prod : ∀ᵐ z ∂(μ.prod ν),
      IsLimitCode z.1.1 z.1.2.1 z.1.2.2 ∧
        (∀ u s t : I,
          (rerootTriple u z.1).1 s = codingDist z.1.1 u (circularShift u s) ∧
          (rerootTriple u z.1).2.1 s = z.1.2.1 (circularShift u s) - z.1.2.1 u ∧
          (rerootTriple u z.1).2.2 (s, t) =
            z.1.2.2 (circularShift u s, circularShift u t)) :=
    ae_prod_fst hgood
  refine ⟨?_, ?_⟩
  · filter_upwards [hgood_prod] with z hz
    apply propext
    exact reroot_mem_A₁_iff z.2 hz.1 hz.2
  · filter_upwards [hgood_prod] with z hz
    apply propext
    exact reroot_mem_A₂_iff z.2 hz.1 hz.2

/-- **The root and the point of least label can be exchanged.** In a limit of the rescaled
contour, labels and distances of uniform trees, consider a closed condition on the distances
between the root, the point of least label and a finite family of other points. The probability
that some family satisfies it does not change when the root and the point of least label are
exchanged. -/
theorem IsScaledTripleLimit.measure_exchange
    {π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))}
    (h : IsScaledTripleLimit π) {κ : Type*} [Fintype κ]
    {F : Set (Fin 2 ⊕ κ → Fin 2 ⊕ κ → ℝ)} (hF : IsClosed F) :
    (π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)))
        {x | ∃ m : I, (∀ s, x.2.1 m ≤ x.2.1 s) ∧ ∃ w : κ → I,
          (fun i j => x.2.2 (Sum.elim ![0, m] w i, Sum.elim ![0, m] w j)) ∈ F} =
      (π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)))
        {x | ∃ m : I, (∀ s, x.2.1 m ≤ x.2.1 s) ∧ ∃ w : κ → I,
          (fun i j => x.2.2 (Sum.elim ![m, 0] w i, Sum.elim ![m, 0] w j)) ∈ F} := by
  let μ : Measure Triple := π
  let R₁ : Set (Triple × I) := {z | rerootTriple z.2 z.1 ∈ A₁ F}
  let R₂ : Set (Triple × I) := {z | rerootTriple z.2 z.1 ∈ A₂ F}
  let S₁ : Set (Triple × I) := {z | ∃ w : κ → I,
    arrayD z.1.2.2 (Sum.elim ![z.2, leastTime z.1.2.1] w) ∈ F}
  let S₂ : Set (Triple × I) := {z | ∃ w : κ → I,
    arrayD z.1.2.2 (Sum.elim ![leastTime z.1.2.1, z.2] w) ∈ F}
  have hR₁ : (μ.prod (volume : Measure I)) R₁ = μ (A₁ F) :=
    prod_reroot_A₁_eq h hF
  have hR₂ : (μ.prod (volume : Measure I)) R₂ = μ (A₂ F) :=
    prod_reroot_A₂_eq h hF
  have hRae := reroot_preimage_ae_eq (π := π) (κ := κ) (F := F) h
  have hR₁S₁ : R₁ =ᵐ[μ.prod (volume : Measure I)] S₁ := hRae.1
  have hR₂S₂ : R₂ =ᵐ[μ.prod (volume : Measure I)] S₂ := hRae.2
  have hS₁eq : S₁ = {z : Triple × I | ∃ w : κ → I,
      (fun i j => z.1.2.2 (Sum.elim ![z.2, leastTime z.1.2.1] w i,
        Sum.elim ![z.2, leastTime z.1.2.1] w j)) ∈ F} := by
    ext z
    simp only [S₁]
    apply exists_congr
    intro w
    rw [arrayD_eq_explicit]
  have hS₂eq : S₂ = {z : Triple × I | ∃ w : κ → I,
      (fun i j => z.1.2.2 (Sum.elim ![leastTime z.1.2.1, z.2] w i,
        Sum.elim ![leastTime z.1.2.1, z.2] w j)) ∈ F} := by
    ext z
    simp only [S₂]
    apply exists_congr
    intro w
    rw [arrayD_eq_explicit]
  have hS₁S₂ : (μ.prod (volume : Measure I)) S₁ = (μ.prod (volume : Measure I)) S₂ := by
    rw [hS₁eq, hS₂eq]
    exact sampled_exists_eq (π := π) (κ := κ) (F := F) h hF
  have h₁ : μ (A₁ F) = (μ.prod (volume : Measure I)) S₁ := by
    rw [← hR₁]
    exact measure_congr hR₁S₁
  have h₂ : (μ.prod (volume : Measure I)) S₂ = μ (A₂ F) := by
    rw [← measure_congr hR₂S₂]
    exact hR₂
  have hfin : μ (A₁ F) = μ (A₂ F) := by
    calc
      μ (A₁ F) = (μ.prod (volume : Measure I)) S₁ := h₁
      _ = (μ.prod (volume : Measure I)) S₂ := hS₁S₂
      _ = μ (A₂ F) := h₂
  change μ (A₁ F) = μ (A₂ F)
  exact hfin

end BrownianMap

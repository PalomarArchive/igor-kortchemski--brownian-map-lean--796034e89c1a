/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Identification.TwoMetrics
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.OrderClosed

/-!
# Reading a geodesic from an array of distances

Distance arrays indexed by three marked points and a sequence of points, and
measurability and reconstruction results for the distance to a geodesic.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped ENNReal

namespace BrownianMap

/-- An array of real numbers indexed by three marked points and a sequence of
points, meant to hold the distances between them. -/
abbrev DistanceArray : Type := Fin 3 ⊕ ℕ → Fin 3 ⊕ ℕ → ℝ

namespace DistanceArray

/-- The array of the distances between three points and the points of a
sequence. -/
def ofPoints {M : Type*} [PseudoMetricSpace M] (x : Fin 3 → M) (w : ℕ → M) : DistanceArray :=
  fun i j => dist (Sum.elim x w i) (Sum.elim x w j)

/-- The points of the sequence that are almost on a geodesic from the first
marked point to the second one, almost at the distance `t` of the first one:
both errors are less than `1 / (j + 1)`. -/
def slice (A : DistanceArray) (t : ℝ) (j : ℕ) : Set ℕ :=
  {m | |A (.inl 0) (.inr m) - t| < 1 / (j + 1) ∧
    |A (.inl 1) (.inr m) - (A (.inl 0) (.inl 1) - t)| < 1 / (j + 1)}

/-- The distance from the third marked point to the point at distance `t` on
the geodesic between the first two, computed from the array. -/
noncomputable def pathDist (A : DistanceArray) (t : ℝ) : ℝ≥0∞ :=
  ⨆ j : ℕ, ⨅ m : ℕ, ⨅ _ : m ∈ A.slice t j, ENNReal.ofReal (A (.inl 2) (.inr m))

/-- The diameters of the slices at the rational levels tend to `0`. -/
def HasThinSlices (A : DistanceArray) : Prop :=
  ∀ q : ℚ, (q : ℝ) ∈ Icc 0 (A (.inl 0) (.inl 1)) → ∀ k : ℕ, ∃ j : ℕ,
    ∀ m ∈ A.slice q j, ∀ m' ∈ A.slice q j, A (.inr m) (.inr m') < 1 / (k + 1)

open scoped Classical in
/-- The number of the dyadic levels `i / 2 ^ k` between `u` and the distance of
the first two marked points at which `pathDist` does not decrease at full speed
on either side. -/
noncomputable def slowCount (A : DistanceArray) (u : ℝ) (k : ℕ) : ℕ :=
  ((Finset.Ioo ⌊2 ^ k * u⌋₊ ⌊2 ^ k * A (.inl 0) (.inl 1)⌋₊).filter fun i : ℕ =>
    A.pathDist (i / 2 ^ k) < A.pathDist ((i - 1) / 2 ^ k) + ENNReal.ofReal (1 / 2 ^ k) ∧
      A.pathDist (i / 2 ^ k) <
        A.pathDist ((i + 1) / 2 ^ k) + ENNReal.ofReal (1 / 2 ^ k)).card

private lemma measurable_coord (i j : Fin 3 ⊕ ℕ) :
    Measurable fun A : DistanceArray => A i j := by
  fun_prop

private lemma measurableSet_mem_slice (m : ℕ) (j : ℕ) :
    MeasurableSet {p : DistanceArray × ℝ | m ∈ p.1.slice p.2 j} := by
  have h1 : Measurable fun p : DistanceArray × ℝ =>
      |p.1 (.inl 0) (.inr m) - p.2| := by
    fun_prop
  have h2 : Measurable fun p : DistanceArray × ℝ =>
      |p.1 (.inl 1) (.inr m) - (p.1 (.inl 0) (.inl 1) - p.2)| := by
    fun_prop
  have hconst : Measurable fun _ : DistanceArray × ℝ => (1 / (j + 1) : ℝ) := measurable_const
  exact (measurableSet_lt h1 hconst).inter (measurableSet_lt h2 hconst)

/-- The function `pathDist` is measurable. -/
theorem measurable_pathDist : Measurable fun p : DistanceArray × ℝ => p.1.pathDist p.2 := by
  classical
  refine Measurable.iSup fun j => Measurable.iInf fun m => ?_
  have hset : MeasurableSet {p : DistanceArray × ℝ | m ∈ p.1.slice p.2 j} :=
    measurableSet_mem_slice m j
  have hcoord : Measurable fun p : DistanceArray × ℝ =>
      ENNReal.ofReal (p.1 (.inl 2) (.inr m)) := by
    fun_prop
  simp_rw [ciInf_eq_ite]
  exact Measurable.ite hset hcoord measurable_const

/-- The function `slowCount` is measurable. -/
theorem measurable_slowCount (u : ℝ) (k : ℕ) :
    Measurable fun A : DistanceArray => A.slowCount u k := by
  classical
  refine measurable_to_countable' fun n => ?_
  let N : DistanceArray → ℕ := fun A => ⌊2 ^ k * A (.inl 0) (.inl 1)⌋₊
  let P : DistanceArray → ℕ → Prop := fun A i =>
    A.pathDist (i / 2 ^ k) < A.pathDist ((i - 1) / 2 ^ k) + ENNReal.ofReal (1 / 2 ^ k) ∧
      A.pathDist (i / 2 ^ k) <
        A.pathDist ((i + 1) / 2 ^ k) + ENNReal.ofReal (1 / 2 ^ k)
  have hN : Measurable N := by
    have hcoord : Measurable fun A : DistanceArray => A (.inl 0) (.inl 1) :=
      measurable_coord _ _
    have hmul : Measurable fun A : DistanceArray => 2 ^ k * A (.inl 0) (.inl 1) :=
      measurable_const.mul hcoord
    exact hmul.nat_floor
  let a : ℕ := ⌊2 ^ k * u⌋₊
  have hP : ∀ i : ℕ, MeasurableSet {A : DistanceArray | P A i} := by
    intro i
    have hdist : ∀ t : ℝ, Measurable fun A : DistanceArray => A.pathDist t := by
      intro t
      have hmap : Measurable fun A : DistanceArray => (A, t) :=
        measurable_id.prodMk (measurable_const (a := t))
      simpa only [Function.comp_def] using measurable_pathDist.comp hmap
    have h1 : Measurable fun A : DistanceArray =>
        A.pathDist (i / 2 ^ k) := hdist _
    have h2 : Measurable fun A : DistanceArray =>
        A.pathDist ((i - 1) / 2 ^ k) + ENNReal.ofReal (1 / 2 ^ k) :=
      (hdist _).add (measurable_const (a := ENNReal.ofReal (1 / 2 ^ k)))
    have h3 : Measurable fun A : DistanceArray =>
        A.pathDist ((i + 1) / 2 ^ k) + ENNReal.ofReal (1 / 2 ^ k) :=
      (hdist _).add (measurable_const (a := ENNReal.ofReal (1 / 2 ^ k)))
    exact (measurableSet_lt h1 h2).inter (measurableSet_lt h1 h3)
  have hcard : ∀ N₀ : ℕ, MeasurableSet {A : DistanceArray |
      ((Finset.Ioo a N₀).filter fun i => P A i).card = n} := by
    intro N₀
    have hsum : Measurable fun A : DistanceArray =>
        ∑ i ∈ Finset.Ioo a N₀, if P A i then (1 : ℕ) else 0 := by
      refine Finset.measurable_sum _ ?_
      intro i _
      exact Measurable.ite (hP i) (measurable_const (a := 1)) (measurable_const (a := 0))
    have hEq : {A : DistanceArray | ((Finset.Ioo a N₀).filter fun i => P A i).card = n} =
        {A : DistanceArray |
          (∑ i ∈ Finset.Ioo a N₀, if P A i then (1 : ℕ) else 0) = n} := by
      ext A
      simp only [Set.mem_ofPred_eq]
      rw [← Finset.card_filter]
    rw [hEq]
    exact measurableSet_eq_fun hsum (measurable_const (a := n))
  have hset : {A : DistanceArray | A.slowCount u k = n} =
      ⋃ N₀ : ℕ, {A : DistanceArray | N A = N₀} ∩
        {A : DistanceArray | ((Finset.Ioo a N₀).filter fun i => P A i).card = n} := by
    ext A
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, slowCount, N, P, a]
    constructor
    · intro h
      exact ⟨⌊2 ^ k * A (.inl 0) (.inl 1)⌋₊, rfl, h⟩
    · rintro ⟨N₀, hN₀, hc⟩
      simpa [hN₀] using hc
  change MeasurableSet {A : DistanceArray | A.slowCount u k = n}
  rw [hset]
  refine MeasurableSet.iUnion fun N₀ => ?_
  exact (measurableSet_eq_fun hN (measurable_const (a := N₀))).inter (hcard N₀)

private lemma hasThinSlices_iff (A : DistanceArray) :
    A.HasThinSlices ↔
      ∀ q : ℚ, ∀ k : ℕ, (q : ℝ) ∈ Icc 0 (A (.inl 0) (.inl 1)) →
        ∃ j : ℕ, ∀ m m' : ℕ, m ∈ A.slice (q : ℝ) j → m' ∈ A.slice (q : ℝ) j →
          A (.inr m) (.inr m') < 1 / (k + 1) := by
  constructor
  · intro h q k hq
    rcases h q hq k with ⟨j, hj⟩
    exact ⟨j, fun m m' hm hm' => hj m hm m' hm'⟩
  · intro h q hq k
    rcases h q k hq with ⟨j, hj⟩
    exact ⟨j, fun m hm m' hm' => hj m m' hm hm'⟩

/-- The set of the arrays with thin slices is measurable. -/
theorem measurableSet_hasThinSlices : MeasurableSet {A : DistanceArray | A.HasThinSlices} := by
  classical
  have hcoord11 : Measurable fun A : DistanceArray => A (.inl 0) (.inl 1) :=
    measurable_coord _ _
  have hmem : ∀ (q : ℚ) (j m : ℕ),
      MeasurableSet {A : DistanceArray | m ∈ A.slice (q : ℝ) j} := by
    intro q j m
    have hmap : Measurable fun A : DistanceArray => (A, (q : ℝ)) :=
      measurable_id.prodMk (measurable_const (a := (q : ℝ)))
    exact (measurableSet_mem_slice m j).preimage hmap
  let badq : ℚ → Set DistanceArray := fun q =>
    {A | (q : ℝ) < 0 ∨ A (.inl 0) (.inl 1) < (q : ℝ)}
  let S : ℚ → ℕ → ℕ → Set DistanceArray := fun q j m => {A | m ∈ A.slice (q : ℝ) j}
  let G : ℕ → ℕ → ℕ → Set DistanceArray := fun k m m' =>
    {A | A (.inr m) (.inr m') < 1 / (k + 1)}
  have hset : {A : DistanceArray | A.HasThinSlices} =
      ⋂ q : ℚ, ⋂ k : ℕ, badq q ∪
        ⋃ j : ℕ, ⋂ m : ℕ, ⋂ m' : ℕ, (S q j m ∩ S q j m')ᶜ ∪ G k m m' := by
    ext A
    change A.HasThinSlices ↔ A ∈ ⋂ q : ℚ, ⋂ k : ℕ, badq q ∪
      ⋃ j : ℕ, ⋂ m : ℕ, ⋂ m' : ℕ, (S q j m ∩ S q j m')ᶜ ∪ G k m m'
    rw [hasThinSlices_iff]
    simp only [Set.mem_iInter, Set.mem_union, Set.mem_iUnion, Set.mem_compl_iff,
      Set.mem_inter_iff]
    constructor
    · intro h q k
      by_cases hq : (q : ℝ) ∈ Icc 0 (A (.inl 0) (.inl 1))
      · right
        rcases h q k hq with ⟨j, hj⟩
        refine ⟨j, fun m m' => ?_⟩
        by_cases hm : m ∈ A.slice (q : ℝ) j
        · by_cases hm' : m' ∈ A.slice (q : ℝ) j
          · exact Or.inr (hj m m' hm hm')
          · exact Or.inl (fun h : m ∈ A.slice (q : ℝ) j ∧
              m' ∈ A.slice (q : ℝ) j => hm' h.2)
        · exact Or.inl (fun h : m ∈ A.slice (q : ℝ) j ∧
            m' ∈ A.slice (q : ℝ) j => hm h.1)
      · left
        change (q : ℝ) < 0 ∨ A (.inl 0) (.inl 1) < (q : ℝ)
        rw [Set.mem_Icc] at hq
        by_cases hq0 : 0 ≤ (q : ℝ)
        · right
          by_contra hle
          exact hq ⟨hq0, le_of_not_gt hle⟩
        · left
          exact lt_of_not_ge hq0
    · intro h q k hq
      rcases h q k with hleft | ⟨j, hj⟩
      · change (q : ℝ) < 0 ∨ A (.inl 0) (.inl 1) < (q : ℝ) at hleft
        rw [Set.mem_Icc] at hq
        rcases hleft with hlt | hlt
        · linarith [hq.1]
        · linarith [hq.2]
      · refine ⟨j, fun m m' hm hm' => ?_⟩
        have hstep := hj m m'
        rcases hstep with hbad | hgood
        · exact absurd ⟨hm, hm'⟩ hbad
        · exact hgood
  rw [hset]
  refine MeasurableSet.iInter fun q => MeasurableSet.iInter fun k => ?_
  refine .union ?_ (MeasurableSet.iUnion fun j => MeasurableSet.iInter fun m =>
    MeasurableSet.iInter fun m' => ?_)
  · change MeasurableSet {A : DistanceArray |
      (q : ℝ) < 0 ∨ A (.inl 0) (.inl 1) < (q : ℝ)}
    have hq0 : MeasurableSet {A : DistanceArray | (q : ℝ) < 0} :=
      measurableSet_lt (measurable_const (a := (q : ℝ))) (measurable_const (a := (0 : ℝ)))
    exact hq0.union (measurableSet_lt hcoord11 (measurable_const (a := (q : ℝ))))
  · exact ((hmem q j m).inter (hmem q j m')).compl.union
      (measurableSet_lt (measurable_coord _ _) (measurable_const (a := 1 / (k + 1 : ℝ))))

private noncomputable def concatPaths' {M : Type*} (γ δ : ℝ → M) (L : ℝ) : ℝ → M :=
  fun t => if t ≤ L then γ t else δ (t - L)

private lemma isGeodesicPath_concat' {M : Type*} [PseudoMetricSpace M] {γ δ : ℝ → M}
    {L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hγ : IsGeodesicPath γ L) (hδ : IsGeodesicPath δ R) (hjoin : γ L = δ 0)
    (htotal : dist (γ 0) (δ R) = L + R) :
    IsGeodesicPath (concatPaths' γ δ L) (L + R) := by
  have key : ∀ u ∈ Icc 0 (L + R), ∀ v ∈ Icc 0 (L + R), u ≤ v →
      dist (concatPaths' γ δ L u) (concatPaths' γ δ L v) = |u - v| := by
    intro u hu v hv huv
    by_cases huL : u ≤ L
    · by_cases hvL : v ≤ L
      · simpa only [concatPaths', huL, hvL, ite_true] using
          hγ u ⟨hu.1, huL⟩ v ⟨hv.1, hvL⟩
      · have hvL' : L ≤ v := le_of_not_ge hvL
        simp only [concatPaths', huL, hvL, ite_true, ite_false]
        apply le_antisymm
        · calc
            dist (γ u) (δ (v - L)) ≤ dist (γ u) (γ L) + dist (γ L) (δ (v - L)) :=
              dist_triangle _ _ _
            _ = |u - L| + |(v - L) - 0| := by
              rw [hγ u ⟨hu.1, huL⟩ L ⟨hL, le_rfl⟩, hjoin,
                dist_comm (δ 0) (δ (v - L)),
                hδ (v - L) ⟨by linarith, by linarith [hv.2]⟩ 0 ⟨le_rfl, hR⟩]
            _ = v - u := by
              rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
              ring
            _ = |u - v| := by rw [abs_of_nonpos (by linarith)]; ring
        · have htri := dist_triangle4 (γ 0) (γ u) (δ (v - L)) (δ R)
          rw [htotal, hγ 0 ⟨le_rfl, hL⟩ u ⟨hu.1, huL⟩,
            hδ (v - L) ⟨by linarith, by linarith [hv.2]⟩ R ⟨hR, le_rfl⟩] at htri
          rw [zero_sub, abs_neg, abs_of_nonneg hu.1,
            abs_of_nonpos (show v - L - R ≤ 0 by linarith [hv.2])] at htri
          rw [abs_of_nonpos (by linarith)]
          linarith
    · have hvL : ¬v ≤ L := fun hv => huL (huv.trans hv)
      have huL' : L ≤ u := le_of_not_ge huL
      have hvL' : L ≤ v := le_of_not_ge hvL
      simp only [concatPaths', huL, hvL, ite_false]
      rw [hδ (u - L) ⟨by linarith, by linarith [hu.2]⟩
        (v - L) ⟨by linarith, by linarith [hv.2]⟩]
      congr 1
      ring
  intro u hu v hv
  rcases le_total u v with huv | hvu
  · exact key u hu v hv huv
  · rw [dist_comm, abs_sub_comm]
    exact key v hv u hu hvu

private lemma continuousOn_geodesic' {M : Type*} [PseudoMetricSpace M] {γ : ℝ → M} {L : ℝ}
    (hγ : IsGeodesicPath γ L) : ContinuousOn γ (Icc 0 L) := by
  apply LipschitzOnWith.continuousOn
  apply LipschitzOnWith.of_dist_le_mul (K := 1)
  intro s hs t ht
  rw [hγ s hs t ht]
  simp [Real.dist_eq]

private lemma dist_marked_of_geodesic {M : Type*} [PseudoMetricSpace M] {x : Fin 3 → M}
    {γ : ℝ → M} {L : ℝ} (hL : L = dist (x 0) (x 1))
    (hγ : IsGeodesicPath γ (dist (x 0) (x 1))) (h0 : γ 0 = x 0)
    (h1 : γ (dist (x 0) (x 1)) = x 1) {t : ℝ}
    (ht : t ∈ Icc 0 (dist (x 0) (x 1))) :
    dist (x 0) (γ t) = t ∧ dist (x 1) (γ t) = L - t := by
  constructor
  · rw [← h0]
    rw [hγ 0 ⟨le_rfl, dist_nonneg⟩ t ⟨ht.1, ht.2⟩]
    rw [zero_sub, abs_neg, abs_of_nonneg ht.1]
  · rw [← h1]
    rw [hγ (dist (x 0) (x 1)) ⟨dist_nonneg, le_rfl⟩ t ⟨ht.1, ht.2⟩]
    rw [hL]
    rw [abs_of_nonneg (sub_nonneg.mpr ht.2)]

private lemma exists_geodesic_through {M : Type*} [MetricSpace M] (hM : HasGeodesics M)
    {a b y : M} {t L : ℝ} (hL : L = dist a b) (ht : t ∈ Icc 0 L)
    (hda : dist a y = t) (hdb : dist y b = L - t) :
    ∃ γ : ℝ → M, IsGeodesicPath γ L ∧ γ 0 = a ∧ γ L = b ∧ γ t = y := by
  obtain ⟨γ₁, hγ₁, hγ₁0, hγ₁t⟩ := hM a y
  obtain ⟨γ₂, hγ₂, hγ₂0, hγ₂L⟩ := hM y b
  let L0 := dist a y
  let R0 := dist y b
  have hL0 : 0 ≤ L0 := dist_nonneg
  have hR0 : 0 ≤ R0 := dist_nonneg
  have hjoin : γ₁ L0 = γ₂ 0 := hγ₁t.trans hγ₂0.symm
  have htotal : dist (γ₁ 0) (γ₂ R0) = L0 + R0 := by
    rw [hγ₁0, hγ₂L, ← hL]
    dsimp [L0, R0]
    rw [hda, hdb]
    ring
  let γ := concatPaths' γ₁ γ₂ L0
  have hγ0 : IsGeodesicPath γ (L0 + R0) :=
    isGeodesicPath_concat' hL0 hR0 hγ₁ hγ₂ hjoin htotal
  have hLsum : L0 + R0 = L := by
    dsimp [L0, R0]
    rw [hda, hdb]
    ring
  refine ⟨γ, hLsum ▸ hγ0, ?_, ?_, ?_⟩
  · change (if (0 : ℝ) ≤ L0 then γ₁ 0 else γ₂ (0 - L0)) = a
    rw [ite_eq_left hL0]
    exact hγ₁0
  · by_cases hle : L ≤ L0
    · have hL0le : L0 ≤ L := by
        dsimp [L0]
        rw [hda]
        exact ht.2
      have hL0eq : L0 = L := le_antisymm hL0le hle
      have hyb : y = b := by
        apply dist_eq_zero.mp
        rw [hdb]
        have hzero : L - t = 0 := by rw [← hda]; linarith
        exact hzero
      have hγL0 : γ L0 = y := by
        change (if L0 ≤ L0 then γ₁ L0 else γ₂ (L0 - L0)) = y
        rw [ite_eq_left le_rfl]
        exact hγ₁t
      rw [show L = L0 from hL0eq.symm, hγL0, hyb]
    · have hsub : L - L0 = R0 := by dsimp [L0, R0]; rw [hda, hdb]
      change (if L ≤ L0 then γ₁ L else γ₂ (L - L0)) = b
      rw [ite_eq_right hle, hsub]
      exact hγ₂L
  · change (if t ≤ L0 then γ₁ t else γ₂ (t - L0)) = y
    have htL0 : t ≤ L0 := by dsimp [L0]; rw [hda]
    rw [ite_eq_left htL0]
    rw [← hda]
    exact hγ₁t

private lemma eqOn_of_continuousOn_of_eqOn_rat' {M : Type*} [MetricSpace M]
    {γ γ' : ℝ → M} {L : ℝ} (hL : 0 ≤ L)
    (hγ : ContinuousOn γ (Icc 0 L)) (hγ' : ContinuousOn γ' (Icc 0 L))
    (h : ∀ q : ℚ, (q : ℝ) ∈ Icc 0 L → γ q = γ' q) :
    EqOn γ γ' (Icc 0 L) := by
  intro t ht
  by_cases hL0 : L = 0
  · have ht0 : t = 0 := by
      rw [hL0] at ht
      exact le_antisymm ht.2 ht.1
    have h0 : γ 0 = γ' 0 := by
      simpa using h 0 (by rw [hL0]; simp)
    rw [ht0, h0]
  · have hLpos : 0 < L := lt_of_le_of_ne hL (Ne.symm hL0)
    let D : Set (Icc 0 L) := range fun q : {q : ℚ // (q : ℝ) ∈ Icc 0 L} =>
      (⟨(q : ℝ), q.property⟩ : Icc 0 L)
    have hDense : Dense D := by
      rw [Subtype.dense_iff]
      have himage : (Subtype.val : Icc 0 L → ℝ) '' D =
          Icc (0 : ℝ) L ∩ range (Rat.cast : ℚ → ℝ) := by
        ext x
        constructor
        · rintro ⟨y, ⟨q, rfl⟩, rfl⟩
          exact ⟨q.property, ⟨q, rfl⟩⟩
        · rintro ⟨hxI, ⟨q, rfl⟩⟩
          exact ⟨⟨(q : ℝ), hxI⟩, ⟨⟨q, hxI⟩, rfl⟩, rfl⟩
      have hord : (Icc (0 : ℝ) L).OrdConnected := ordConnected_Icc
      have hnt : (Icc (0 : ℝ) L).Nontrivial := by
        rw [Set.nontrivial_iff_pair_subset]
        refine ⟨0, L, by linarith, ?_⟩
        intro x hx
        rcases hx with rfl | rfl
        · exact ⟨le_rfl, hL⟩
        · exact ⟨hL, le_rfl⟩
      have hclosure : closure (Icc (0 : ℝ) L ∩ range (Rat.cast : ℚ → ℝ)) =
          Icc 0 L := by
        rw [closure_ordConnected_inter_rat hord hnt, closure_Icc]
      rw [himage, hclosure]
    let f : Icc 0 L → M × M := fun x => (γ x, γ' x)
    have hf : Continuous f := by
      have hc1 : Continuous fun x : Icc 0 L => γ x :=
        continuousOn_iff_continuous_domRestrict.mp hγ
      have hc2 : Continuous fun x : Icc 0 L => γ' x :=
        continuousOn_iff_continuous_domRestrict.mp hγ'
      exact hc1.prodMk hc2
    have hd_closed : IsClosed {x : Icc 0 L | (γ x, γ' x) ∈ {p : M × M | p.1 = p.2}} := by
      exact (isClosed_eq continuous_fst continuous_snd).preimage hf
    have hDsubset : D ⊆ {x : Icc 0 L | (γ x, γ' x) ∈ {p : M × M | p.1 = p.2}} := by
      rintro y ⟨q, rfl⟩
      exact h q q.property
    have huniv : (Set.univ : Set (Icc 0 L)) ⊆
        {x : Icc 0 L | (γ x, γ' x) ∈ {p : M × M | p.1 = p.2}} := by
      rw [← hDense.closure_eq]
      exact closure_minimal hDsubset hd_closed
    have hmem := huniv (Set.mem_univ ⟨t, ht⟩)
    exact hmem

private lemma dist_of_tendsto_slice {M : Type*} [PseudoMetricSpace M] {x : Fin 3 → M}
    {w : ℕ → M} {t : ℝ} {m χ : ℕ → ℕ} {y : M}
    (hχ : Tendsto χ atTop atTop)
    (hlim : Tendsto (fun n => w (m (χ n))) atTop (𝓝 y))
    (hslice : ∀ n, m (χ n) ∈ (ofPoints x w).slice t (χ n)) :
    dist (x 0) y = t ∧ dist (x 1) y = dist (x 0) (x 1) - t := by
  have hlim_rhs : Tendsto (fun n : ℕ => 1 / (χ n + 1 : ℝ)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hχ
  have hcoord0 : Tendsto (fun n => dist (x 0) (w (m (χ n)))) atTop (𝓝 t) := by
    have hbound : ∀ n, |dist (x 0) (w (m (χ n))) - t| < 1 / (χ n + 1 : ℝ) := by
      intro n
      simpa [ofPoints] using (hslice n).1
    have hlim_abs : Tendsto (fun n => |dist (x 0) (w (m (χ n))) - t|) atTop (𝓝 0) :=
      squeeze_zero (fun n => abs_nonneg _) (fun n => (hbound n).le) hlim_rhs
    rw [tendsto_iff_dist_tendsto_zero]
    have hfun : (fun n => dist (dist (x 0) (w (m (χ n)))) t) =
        (fun n => |dist (x 0) (w (m (χ n))) - t|) := by
      funext n
      exact Real.dist_eq _ _
    rw [hfun]
    exact hlim_abs
  have hcont0 : Tendsto (fun n => dist (x 0) (w (m (χ n)))) atTop (𝓝 (dist (x 0) y)) :=
    tendsto_const_nhds.dist hlim
  have hres0 : dist (x 0) y = t := tendsto_nhds_unique hcont0 hcoord0
  have hcoord1 : Tendsto (fun n => dist (x 1) (w (m (χ n)))) atTop
      (𝓝 (dist (x 0) (x 1) - t)) := by
    have hbound : ∀ n, |dist (x 1) (w (m (χ n))) - (dist (x 0) (x 1) - t)| <
        1 / (χ n + 1 : ℝ) := by
      intro n
      simpa [ofPoints] using (hslice n).2
    have hlim_abs : Tendsto
        (fun n => |dist (x 1) (w (m (χ n))) - (dist (x 0) (x 1) - t)|) atTop (𝓝 0) :=
      squeeze_zero (fun n => abs_nonneg _) (fun n => (hbound n).le) hlim_rhs
    rw [tendsto_iff_dist_tendsto_zero]
    have hfun : (fun n => dist (dist (x 1) (w (m (χ n)))) (dist (x 0) (x 1) - t)) =
        (fun n => |dist (x 1) (w (m (χ n))) - (dist (x 0) (x 1) - t)|) := by
      funext n
      exact Real.dist_eq _ _
    rw [hfun]
    exact hlim_abs
  have hcont1 : Tendsto (fun n => dist (x 1) (w (m (χ n)))) atTop (𝓝 (dist (x 1) y)) :=
    tendsto_const_nhds.dist hlim
  have hres1 : dist (x 1) y = dist (x 0) (x 1) - t := tendsto_nhds_unique hcont1 hcoord1
  exact ⟨hres0, hres1⟩

variable {M : Type*} [MetricSpace M] [CompactSpace M] {x : Fin 3 → M} {w : ℕ → M}

/-- **Reading the distance to a geodesic in the array.** If the first two marked
points are joined by one geodesic only, then `pathDist` is the distance from the
third marked point to the points of this geodesic. -/
theorem pathDist_ofPoints (hM : HasGeodesics M) (hw : DenseRange w) {γ : ℝ → M}
    (hγ : IsGeodesicPath γ (dist (x 0) (x 1))) (h0 : γ 0 = x 0)
    (h1 : γ (dist (x 0) (x 1)) = x 1)
    (huniq : ∀ γ' : ℝ → M, IsGeodesicPath γ' (dist (x 0) (x 1)) → γ' 0 = x 0 →
      γ' (dist (x 0) (x 1)) = x 1 → EqOn γ' γ (Icc 0 (dist (x 0) (x 1))))
    {t : ℝ} (ht : t ∈ Icc 0 (dist (x 0) (x 1))) :
    (ofPoints x w).pathDist t = ENNReal.ofReal (dist (x 2) (γ t)) := by
  classical
  let L : ℝ := dist (x 0) (x 1)
  have hL : L = dist (x 0) (x 1) := rfl
  let y0 : M := γ t
  have hγmark : dist (x 0) (γ t) = t ∧ dist (x 1) (γ t) = L - t :=
    dist_marked_of_geodesic hL hγ h0 h1 ht
  have hy0_0 : dist (x 0) y0 = t := hγmark.1
  have hy0_1 : dist (x 1) y0 = L - t := hγmark.2
  have hdist01 : dist (x 0) (x 1) - t = dist (x 1) y0 := by
    rw [hy0_1, hL]
  apply le_antisymm
  · refine iSup_le fun j => ?_
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hεpos : (0 : ℝ) < (ε : ℝ) := hε
    let δ : ℝ := min (ε : ℝ) (1 / (j + 1 : ℝ))
    have hδpos : 0 < δ := lt_min hεpos (by positivity)
    obtain ⟨m, hm⟩ := hw.exists_dist_lt y0 hδpos
    have hm' : dist (w m) y0 < δ := by simpa [dist_comm] using hm
    have hm_slice : m ∈ (ofPoints x w).slice t j := by
      constructor
      · calc
          |(ofPoints x w) (.inl 0) (.inr m) - t|
              = |dist (x 0) (w m) - dist (x 0) y0| := by
                simp [ofPoints, hy0_0]
          _ ≤ dist (w m) y0 := by
                simpa [dist_comm] using abs_dist_sub_le (w m) y0 (x 0)
          _ < δ := hm'
          _ ≤ 1 / (j + 1 : ℝ) := min_le_right _ _
      · calc
          |(ofPoints x w) (.inl 1) (.inr m) -
              ((ofPoints x w) (.inl 0) (.inl 1) - t)|
              = |dist (x 1) (w m) - dist (x 1) y0| := by
                rw [show (ofPoints x w) (.inl 1) (.inr m) = dist (x 1) (w m) by
                      simp [ofPoints],
                    show (ofPoints x w) (.inl 0) (.inl 1) = dist (x 0) (x 1) by
                      simp [ofPoints], hdist01]
          _ ≤ dist (w m) y0 := by
                simpa [dist_comm] using abs_dist_sub_le (w m) y0 (x 1)
          _ < δ := hm'
          _ ≤ 1 / (j + 1 : ℝ) := min_le_right _ _
    have hval : ENNReal.ofReal ((ofPoints x w) (.inl 2) (.inr m)) ≤
        ENNReal.ofReal (dist (x 2) y0) + (ε : ℝ≥0∞) := by
      have htri : dist (x 2) (w m) ≤ dist (x 2) y0 + dist y0 (w m) :=
        dist_triangle _ _ _
      have hlt : dist (x 2) (w m) < dist (x 2) y0 + (ε : ℝ) := by
        have h1' : dist (w m) y0 < δ := hm'
        have h2' : δ ≤ (ε : ℝ) := min_le_left _ _
        have h3' : dist y0 (w m) = dist (w m) y0 := dist_comm _ _
        linarith
      have hA2 : (ofPoints x w) (.inl 2) (.inr m) = dist (x 2) (w m) := by
        simp [ofPoints]
      rw [hA2]
      calc
        ENNReal.ofReal (dist (x 2) (w m))
            ≤ ENNReal.ofReal (dist (x 2) y0 + (ε : ℝ)) :=
              ENNReal.ofReal_le_ofReal hlt.le
        _ = ENNReal.ofReal (dist (x 2) y0) + ENNReal.ofReal (ε : ℝ) := by
              rw [ENNReal.ofReal_add dist_nonneg hεpos.le]
        _ = ENNReal.ofReal (dist (x 2) y0) + (ε : ℝ≥0∞) := by
              rw [ENNReal.ofReal_coe_nnreal]
    have hinner : (⨅ _ : m ∈ (ofPoints x w).slice t j,
        ENNReal.ofReal ((ofPoints x w) (.inl 2) (.inr m))) =
        ENNReal.ofReal ((ofPoints x w) (.inl 2) (.inr m)) := by
      rw [ciInf_eq_ite, dite_eq_left hm_slice]
    have hle : (⨅ m : ℕ, ⨅ _ : m ∈ (ofPoints x w).slice t j,
        ENNReal.ofReal ((ofPoints x w) (.inl 2) (.inr m))) ≤
        ENNReal.ofReal ((ofPoints x w) (.inl 2) (.inr m)) := by
      refine le_trans (iInf_le _ m) ?_
      exact le_of_eq hinner
    exact hle.trans hval
  · by_contra hnot
    have hlt_path : (ofPoints x w).pathDist t < ENNReal.ofReal (dist (x 2) y0) :=
      lt_of_not_ge hnot
    obtain ⟨r, hr0, hpath_lt, hrd⟩ := ENNReal.lt_iff_exists_real_btwn.mp hlt_path
    have hrd' : r < dist (x 2) y0 := (ENNReal.ofReal_lt_ofReal_iff'.mp hrd).1
    let g : ℕ → ℝ≥0∞ := fun j => ⨅ m : ℕ, ⨅ _ : m ∈ (ofPoints x w).slice t j,
      ENNReal.ofReal ((ofPoints x w) (.inl 2) (.inr m))
    have hpath_eq : (ofPoints x w).pathDist t = ⨆ j, g j := rfl
    rw [hpath_eq] at hpath_lt
    have hex : ∀ j : ℕ, ∃ m : ℕ, m ∈ (ofPoints x w).slice t j ∧
        dist (x 2) (w m) < r := by
      intro j
      have hinf_lt : g j < ENNReal.ofReal r :=
        lt_of_le_of_lt (le_iSup g j) hpath_lt
      obtain ⟨m, hm_lt⟩ := iInf_lt_iff.mp hinf_lt
      have hm_slice : m ∈ (ofPoints x w).slice t j := by
        by_contra hnotmem
        have htop : (⨅ _ : m ∈ (ofPoints x w).slice t j,
            ENNReal.ofReal ((ofPoints x w) (.inl 2) (.inr m))) = ⊤ := by
          rw [ciInf_eq_ite, dite_eq_right hnotmem]
          exact sInf_empty
        rw [htop] at hm_lt
        exact not_lt_of_ge le_top hm_lt
      have hof_lt : ENNReal.ofReal ((ofPoints x w) (.inl 2) (.inr m)) <
          ENNReal.ofReal r := by
        have hinner : (⨅ _ : m ∈ (ofPoints x w).slice t j,
            ENNReal.ofReal ((ofPoints x w) (.inl 2) (.inr m))) =
            ENNReal.ofReal ((ofPoints x w) (.inl 2) (.inr m)) := by
          rw [ciInf_eq_ite, dite_eq_left hm_slice]
        rwa [hinner] at hm_lt
      have hA2 : (ofPoints x w) (.inl 2) (.inr m) = dist (x 2) (w m) := by
        simp [ofPoints]
      rw [hA2] at hof_lt
      exact ⟨m, hm_slice, (ENNReal.ofReal_lt_ofReal_iff'.mp hof_lt).1⟩
    choose m hm_slice hm_dist using hex
    obtain ⟨y, φ, hφmono, hφlim⟩ := CompactSpace.tendsto_subseq (fun j => w (m j))
    have hφ_tendsto : Tendsto φ atTop atTop := hφmono.tendsto_atTop
    have hslice_φ : ∀ n, m (φ n) ∈ (ofPoints x w).slice t (φ n) := fun n => hm_slice (φ n)
    have hmark : dist (x 0) y = t ∧ dist (x 1) y = L - t := by
      have hres := dist_of_tendsto_slice hφ_tendsto hφlim hslice_φ
      refine ⟨hres.1, ?_⟩
      rw [hL]
      exact hres.2
    have hx2_le : dist (x 2) y ≤ r := by
      have hcont : Tendsto (fun n => dist (x 2) (w (m (φ n)))) atTop
          (𝓝 (dist (x 2) y)) :=
        tendsto_const_nhds.dist hφlim
      exact le_of_tendsto' hcont (fun n => (hm_dist (φ n)).le)
    have hy_geodesic : ∃ γ' : ℝ → M, IsGeodesicPath γ' L ∧ γ' 0 = x 0 ∧
        γ' L = x 1 ∧ γ' t = y := by
      refine exists_geodesic_through hM hL ht hmark.1 ?_
      rw [dist_comm]
      exact hmark.2
    obtain ⟨γ', hγ', hγ'0, hγ'L, hγ't⟩ := hy_geodesic
    have hγ'L' : IsGeodesicPath γ' (dist (x 0) (x 1)) := by rwa [← hL]
    have hγ'L1 : γ' (dist (x 0) (x 1)) = x 1 := by rwa [← hL]
    have hEq : γ' t = γ t := huniq γ' hγ'L' hγ'0 hγ'L1 ht
    have hy_eq_y0 : y = y0 := by
      rw [← hγ't, hEq]
    have : dist (x 2) y0 ≤ r := by
      rwa [hy_eq_y0] at hx2_le
    linarith

/-- **Reading the uniqueness of geodesics in the array.** In a compact geodesic
space, two points are joined by one geodesic only if and only if the array of the
distances to a dense sequence has thin slices. -/
theorem hasThinSlices_ofPoints_iff (hM : HasGeodesics M) (hw : DenseRange w) :
    (ofPoints x w).HasThinSlices ↔
      ∀ γ γ' : ℝ → M, IsGeodesicPath γ (dist (x 0) (x 1)) → γ 0 = x 0 →
        γ (dist (x 0) (x 1)) = x 1 → IsGeodesicPath γ' (dist (x 0) (x 1)) →
        γ' 0 = x 0 → γ' (dist (x 0) (x 1)) = x 1 → EqOn γ γ' (Icc 0 (dist (x 0) (x 1))) := by
  classical
  constructor
  · intro hthin γ γ' hγ hγ0 hγ1 hγ' hγ'0 hγ'1
    let L : ℝ := dist (x 0) (x 1)
    have hL : L = dist (x 0) (x 1) := rfl
    apply eqOn_of_continuousOn_of_eqOn_rat' (L := L) (by rw [hL]; exact dist_nonneg)
    · exact continuousOn_geodesic' hγ
    · exact continuousOn_geodesic' hγ'
    intro q hq
    have hq_dist : (q : ℝ) ∈ Icc 0 (dist (x 0) (x 1)) := by
      simpa [L] using hq
    have hqA : (q : ℝ) ∈ Icc 0 ((ofPoints x w) (.inl 0) (.inl 1)) := by
      simpa [ofPoints] using hq_dist
    have hγq := dist_marked_of_geodesic hL hγ hγ0 hγ1 hq_dist
    have hγ'q := dist_marked_of_geodesic hL hγ' hγ'0 hγ'1 hq_dist
    have hdist_le : ∀ k : ℕ, dist (γ (q : ℝ)) (γ' (q : ℝ)) ≤ 1 / (k + 1 : ℝ) := by
      intro k
      obtain ⟨j, hj⟩ := hthin q hqA k
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have hε2 : 0 < ε / 2 := by linarith
      let δ : ℝ := min (ε / 2) (1 / (j + 1 : ℝ))
      have hδpos : 0 < δ := lt_min hε2 (by positivity)
      obtain ⟨m, hm⟩ := hw.exists_dist_lt (γ (q : ℝ)) hδpos
      obtain ⟨m', hm'⟩ := hw.exists_dist_lt (γ' (q : ℝ)) hδpos
      have hmd : dist (w m) (γ (q : ℝ)) < δ := by simpa [dist_comm] using hm
      have hm'd : dist (w m') (γ' (q : ℝ)) < δ := by simpa [dist_comm] using hm'
      have hA0 : (ofPoints x w) (.inl 0) (.inr m) = dist (x 0) (w m) := by simp [ofPoints]
      have hA1 : (ofPoints x w) (.inl 1) (.inr m) = dist (x 1) (w m) := by simp [ofPoints]
      have hA01 : (ofPoints x w) (.inl 0) (.inl 1) = dist (x 0) (x 1) := by simp [ofPoints]
      have hdistq : dist (x 0) (x 1) - (q : ℝ) = dist (x 1) (γ (q : ℝ)) := by
        rw [hγq.2, hL]
      have hm_slice : m ∈ (ofPoints x w).slice (q : ℝ) j := by
        constructor
        · calc
            |(ofPoints x w) (.inl 0) (.inr m) - (q : ℝ)|
                = |dist (x 0) (w m) - dist (x 0) (γ (q : ℝ))| := by
                  rw [hA0, hγq.1]
            _ ≤ dist (w m) (γ (q : ℝ)) := by
                  simpa [dist_comm] using abs_dist_sub_le (w m) (γ (q : ℝ)) (x 0)
            _ < δ := hmd
            _ ≤ 1 / (j + 1 : ℝ) := min_le_right _ _
        · calc
            |(ofPoints x w) (.inl 1) (.inr m) -
                ((ofPoints x w) (.inl 0) (.inl 1) - (q : ℝ))|
                = |dist (x 1) (w m) - dist (x 1) (γ (q : ℝ))| := by
                  rw [hA1, hA01, hdistq]
            _ ≤ dist (w m) (γ (q : ℝ)) := by
                  simpa [dist_comm] using abs_dist_sub_le (w m) (γ (q : ℝ)) (x 1)
            _ < δ := hmd
            _ ≤ 1 / (j + 1 : ℝ) := min_le_right _ _
      have hA0' : (ofPoints x w) (.inl 0) (.inr m') = dist (x 0) (w m') := by simp [ofPoints]
      have hA1' : (ofPoints x w) (.inl 1) (.inr m') = dist (x 1) (w m') := by simp [ofPoints]
      have hdistq' : dist (x 0) (x 1) - (q : ℝ) = dist (x 1) (γ' (q : ℝ)) := by
        rw [hγ'q.2, hL]
      have hm'_slice : m' ∈ (ofPoints x w).slice (q : ℝ) j := by
        constructor
        · calc
            |(ofPoints x w) (.inl 0) (.inr m') - (q : ℝ)|
                = |dist (x 0) (w m') - dist (x 0) (γ' (q : ℝ))| := by
                  rw [hA0', hγ'q.1]
            _ ≤ dist (w m') (γ' (q : ℝ)) := by
                  simpa [dist_comm] using abs_dist_sub_le (w m') (γ' (q : ℝ)) (x 0)
            _ < δ := hm'd
            _ ≤ 1 / (j + 1 : ℝ) := min_le_right _ _
        · calc
            |(ofPoints x w) (.inl 1) (.inr m') -
                ((ofPoints x w) (.inl 0) (.inl 1) - (q : ℝ))|
                = |dist (x 1) (w m') - dist (x 1) (γ' (q : ℝ))| := by
                  rw [hA1', hA01, hdistq']
            _ ≤ dist (w m') (γ' (q : ℝ)) := by
                  simpa [dist_comm] using abs_dist_sub_le (w m') (γ' (q : ℝ)) (x 1)
            _ < δ := hm'd
            _ ≤ 1 / (j + 1 : ℝ) := min_le_right _ _
      have hmm' : dist (w m) (w m') < 1 / (k + 1 : ℝ) := by
        simpa [ofPoints] using hj m hm_slice m' hm'_slice
      have hδle : δ ≤ ε / 2 := min_le_left _ _
      calc
        dist (γ (q : ℝ)) (γ' (q : ℝ))
            ≤ dist (γ (q : ℝ)) (w m) + dist (w m) (w m') +
                dist (w m') (γ' (q : ℝ)) :=
              dist_triangle4 _ _ _ _
        _ ≤ (ε / 2) + (1 / (k + 1 : ℝ)) + (ε / 2) := by
              have h1' : dist (γ (q : ℝ)) (w m) ≤ ε / 2 := by
                rw [dist_comm]
                exact hmd.le.trans hδle
              have h2' : dist (w m') (γ' (q : ℝ)) ≤ ε / 2 := hm'd.le.trans hδle
              have h4' : dist (w m) (w m') ≤ 1 / (k + 1 : ℝ) := hmm'.le
              linarith
        _ = 1 / (k + 1 : ℝ) + ε := by ring
    have hdist0 : dist (γ (q : ℝ)) (γ' (q : ℝ)) ≤ 0 := by
      refine ge_of_tendsto (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) ?_
      exact Eventually.of_forall hdist_le
    exact dist_eq_zero.mp (le_antisymm hdist0 dist_nonneg)
  · intro huniq q hq k
    have hq_dist : (q : ℝ) ∈ Icc 0 (dist (x 0) (x 1)) := by
      simpa [ofPoints] using hq
    by_contra hnot
    have hex : ∀ j : ℕ, ∃ m m' : ℕ,
        m ∈ (ofPoints x w).slice (q : ℝ) j ∧
        m' ∈ (ofPoints x w).slice (q : ℝ) j ∧
        1 / (k + 1 : ℝ) ≤ dist (w m) (w m') := by
      intro j
      by_contra hj
      apply hnot
      refine ⟨j, fun m hm m' hm' => ?_⟩
      by_contra hge
      exact hj ⟨m, m', hm, hm', le_of_not_gt hge⟩
    choose m m' hm hm' hdist using hex
    obtain ⟨y, φ, hφmono, hφlim⟩ := CompactSpace.tendsto_subseq (fun j => w (m j))
    obtain ⟨y', ψ, hψmono, hψlim⟩ :=
      CompactSpace.tendsto_subseq (fun n => w (m' (φ n)))
    let χ : ℕ → ℕ := φ ∘ ψ
    have hχmono : StrictMono χ := hφmono.comp hψmono
    have hχ_tendsto : Tendsto χ atTop atTop := hχmono.tendsto_atTop
    have hlim_y : Tendsto (fun n => w (m (χ n))) atTop (𝓝 y) := by
      simpa [χ, Function.comp_def] using hφlim.comp hψmono.tendsto_atTop
    have hlim_y' : Tendsto (fun n => w (m' (χ n))) atTop (𝓝 y') := by
      simpa [χ, Function.comp_def] using hψlim
    let L : ℝ := dist (x 0) (x 1)
    have hL : L = dist (x 0) (x 1) := rfl
    have hχslice : ∀ n, m (χ n) ∈ (ofPoints x w).slice (q : ℝ) (χ n) :=
      fun n => hm (χ n)
    have hχslice' : ∀ n, m' (χ n) ∈ (ofPoints x w).slice (q : ℝ) (χ n) :=
      fun n => hm' (χ n)
    have hmark_y : dist (x 0) y = (q : ℝ) ∧ dist (x 1) y = L - (q : ℝ) := by
      have hres := dist_of_tendsto_slice hχ_tendsto hlim_y hχslice
      refine ⟨hres.1, ?_⟩
      rw [hL]
      exact hres.2
    have hmark_y' : dist (x 0) y' = (q : ℝ) ∧ dist (x 1) y' = L - (q : ℝ) := by
      have hres := dist_of_tendsto_slice hχ_tendsto hlim_y' hχslice'
      refine ⟨hres.1, ?_⟩
      rw [hL]
      exact hres.2
    have hqL : (q : ℝ) ∈ Icc 0 L := by simpa [L] using hq_dist
    have hgeod_y : ∃ γ : ℝ → M, IsGeodesicPath γ L ∧ γ 0 = x 0 ∧
        γ L = x 1 ∧ γ (q : ℝ) = y := by
      refine exists_geodesic_through hM hL hqL hmark_y.1 ?_
      rw [dist_comm]
      exact hmark_y.2
    obtain ⟨γ, hγ, hγ0, hγL, hγq⟩ := hgeod_y
    have hgeod_y' : ∃ γ' : ℝ → M, IsGeodesicPath γ' L ∧ γ' 0 = x 0 ∧
        γ' L = x 1 ∧ γ' (q : ℝ) = y' := by
      refine exists_geodesic_through hM hL hqL hmark_y'.1 ?_
      rw [dist_comm]
      exact hmark_y'.2
    obtain ⟨γ', hγ', hγ'0, hγ'L, hγ'q⟩ := hgeod_y'
    have hγd : IsGeodesicPath γ (dist (x 0) (x 1)) := by rwa [← hL]
    have hγ1 : γ (dist (x 0) (x 1)) = x 1 := by rwa [← hL]
    have hγ'd : IsGeodesicPath γ' (dist (x 0) (x 1)) := by rwa [← hL]
    have hγ'1 : γ' (dist (x 0) (x 1)) = x 1 := by rwa [← hL]
    have hEq_q : γ (q : ℝ) = γ' (q : ℝ) :=
      huniq γ γ' hγd hγ0 hγ1 hγ'd hγ'0 hγ'1 (by simpa [L] using hqL)
    have hy_eq : y = y' := by
      rw [← hγq, ← hγ'q]
      exact hEq_q
    have hlim_dist : Tendsto (fun n => dist (w (m (χ n))) (w (m' (χ n)))) atTop
        (𝓝 (dist y y')) :=
      hlim_y.dist hlim_y'
    have hdist_ge : 1 / (k + 1 : ℝ) ≤ dist y y' :=
      ge_of_tendsto' hlim_dist (fun n => hdist (χ n))
    have hy_ne : y ≠ y' := by
      intro heq
      have hd0 : dist y y' = 0 := by rw [heq, dist_self]
      have hpos : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
      linarith
    exact hy_ne hy_eq

end DistanceArray

end BrownianMap

/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Comparison of distances along geodesics

Pseudodistances, geodesics, and volume and combinatorial comparison lemmas.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped unitInterval ENNReal

namespace BrownianMap

/-- A symmetric function that vanishes on the diagonal and satisfies the triangle inequality. -/
structure IsPseudoDist {M : Type*} (D : M → M → ℝ) : Prop where
  self (x : M) : D x x = 0
  symm (x y : M) : D x y = D y x
  triangle (x y z : M) : D x z ≤ D x y + D y z

/-- `γ` restricted to `[0, L]` is an isometric embedding. -/
def IsGeodesicPath {M : Type*} [PseudoMetricSpace M] (γ : ℝ → M) (L : ℝ) : Prop :=
  ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, dist (γ s) (γ t) = |s - t|

/-- Any two points are joined by a geodesic. -/
def HasGeodesics (M : Type*) [PseudoMetricSpace M] : Prop :=
  ∀ x y : M, ∃ γ : ℝ → M, IsGeodesicPath γ (dist x y) ∧ γ 0 = x ∧ γ (dist x y) = y

private lemma ofReal_half_le_volume_abs (s : I) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ENNReal.ofReal (r / 2) ≤ volume {t : I | |(s : ℝ) - t| < r} := by
  let q := r / 2
  have hq : 0 < q := by positivity
  have hq1 : q ≤ 1 / 2 := by dsimp [q]; linarith
  by_cases hs : (s : ℝ) + q ≤ 1
  · let b : I := ⟨s + q, ⟨by linarith [s.property.1], hs⟩⟩
    have hsub : Icc s b ⊆ {t : I | |(s : ℝ) - t| < r} := by
      intro t ht
      have hst : (s : ℝ) ≤ t := ht.1
      have htb : (t : ℝ) ≤ s + q := ht.2
      change |(s : ℝ) - (t : ℝ)| < r
      rw [abs_of_nonpos (by linarith)]
      dsimp [q] at htb
      linarith
    calc
      ENNReal.ofReal (r / 2) = volume (Icc s b) := by
        simp [unitInterval.volume_Icc, b, q]
      _ ≤ volume {t : I | |(s : ℝ) - t| < r} := measure_mono hsub
  · have hsq : q ≤ (s : ℝ) := by
      have := s.property.2
      dsimp [q] at hs ⊢
      linarith
    let a : I := ⟨s - q, ⟨by linarith, by linarith [s.property.2]⟩⟩
    have hsub : Icc a s ⊆ {t : I | |(s : ℝ) - t| < r} := by
      intro t ht
      have hat : (s : ℝ) - q ≤ t := ht.1
      have hts : (t : ℝ) ≤ s := ht.2
      change |(s : ℝ) - (t : ℝ)| < r
      rw [abs_of_nonneg (by linarith)]
      dsimp [q] at hat
      linarith
    calc
      ENNReal.ofReal (r / 2) = volume (Icc a s) := by
        simp [unitInterval.volume_Icc, a, q]
      _ ≤ volume {t : I | |(s : ℝ) - t| < r} := measure_mono hsub

/-- A lower bound for the volume of balls, from a Hölder bound along the unit interval. -/
theorem exists_le_volume_ball (α K : ℝ) (hα : 0 < α) :
    ∃ c : ℝ, 0 < c ∧ ∀ D : I → I → ℝ, (∀ s t : I, D s t ≤ K * |(s : ℝ) - t| ^ α) →
      ∀ s : I, ∀ h ∈ Ioo (0 : ℝ) 1,
        ENNReal.ofReal (c * h ^ (1 / α)) ≤ volume {t : I | D s t < h} := by
  let A := max K 1
  let c := (1 / 2 : ℝ) * A ^ (-(1 / α))
  have hA : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_right K 1)
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c, hc, fun D hD s h hh => ?_⟩
  let r := (h / A) ^ (1 / α)
  have hhA : 0 < h / A := div_pos hh.1 hA
  have hr : 0 < r := Real.rpow_pos_of_pos hhA _
  have hr1 : r ≤ 1 := by
    calc
      r ≤ (1 : ℝ) ^ (1 / α) := Real.rpow_le_rpow hhA.le (by
        apply (div_le_one hA).2
        exact hh.2.le.trans (le_max_right K 1)) (by positivity)
      _ = 1 := Real.one_rpow _
  have hr_def : r = A ^ (-(1 / α)) * h ^ (1 / α) := by
    dsimp [r]
    rw [Real.div_rpow hh.1.le hA.le, Real.rpow_neg hA.le]
    ring
  have hsub : {t : I | |(s : ℝ) - t| < r} ⊆ {t : I | D s t < h} := by
    intro t ht
    have hpow : |(s : ℝ) - t| ^ α < r ^ α :=
      Real.rpow_lt_rpow (abs_nonneg _) ht (by positivity)
    calc
      D s t ≤ K * |(s : ℝ) - t| ^ α := hD s t
      _ ≤ A * |(s : ℝ) - t| ^ α := by
        exact mul_le_mul_of_nonneg_right (le_max_left K 1) (by positivity)
      _ < A * r ^ α := mul_lt_mul_of_pos_left hpow hA
      _ = h := by
        dsimp [r]
        rw [← Real.rpow_mul hhA.le, one_div, inv_mul_cancel₀ hα.ne', Real.rpow_one]
        field_simp
  calc
    ENNReal.ofReal (c * h ^ (1 / α)) = ENNReal.ofReal (r / 2) := by
      congr 1
      calc
        c * h ^ (1 / α) = (1 / 2 : ℝ) * (A ^ (-(1 / α)) * h ^ (1 / α)) := by
          dsimp [c]
          ring
        _ = r / 2 := by rw [← hr_def]; ring
    _ ≤ volume {t : I | |(s : ℝ) - t| < r} := ofReal_half_le_volume_abs s hr hr1
    _ ≤ volume {t : I | D s t < h} := measure_mono hsub

section

variable {M : Type*} [PseudoMetricSpace M] {D : M → M → ℝ}

private lemma packing_card_le [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (hD : IsPseudoDist D) (hle : ∀ x y, dist x y ≤ D x y)
    (hcont : Continuous fun p : M × M => D p.1 p.2) (ν : Measure M) [IsProbabilityMeasure ν]
    {δ c c' : ℝ} (hc' : 0 < c')
    (hupper : ∀ x : M, ∀ h ∈ Ioo (0 : ℝ) 1, ν (Metric.ball x h) ≤ ENNReal.ofReal (c * h ^ (4 - δ)))
    (hlower : ∀ x : M, ∀ h ∈ Ioo (0 : ℝ) 1, ENNReal.ofReal (c' * h ^ (4 + δ)) ≤ ν {y | D x y < h})
    {γ : ℝ → M} {r : ℝ} (hr : 0 < r) (hrhalf : r < 1 / 2) (hγ : IsGeodesicPath γ r)
    {x : M} (hγ0 : γ 0 = x) (T : ℕ → ℝ) (N : ℕ) (hN : 0 < N)
    (hT : ∀ i : Fin N, T i ∈ Icc 0 r)
    (hsep : ∀ i j : Fin N, i ≠ j → r ≤ D (γ (T i)) (γ (T j))) :
    (N : ℝ) * (c' * (r / 2) ^ (4 + δ)) ≤ c * (2 * r) ^ (4 - δ) := by
  let E := fun i : Fin N => {z : M | D (γ (T i)) z < r / 2}
  have hr2 : r / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hr2' : 2 * r ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hmeas : ∀ i : Fin N, MeasurableSet (E i) := by
    intro i
    have hc : Continuous (fun z => D (γ (T i)) z) :=
      hcont.comp (continuous_const.prodMk continuous_id)
    exact (isOpen_Iio.preimage hc).measurableSet
  have hdisj : (↑(Finset.univ : Finset (Fin N)) : Set (Fin N)).PairwiseDisjoint E := by
    intro i hi j hj hij
    apply Set.disjoint_left.2
    intro z hzi hzj
    have htri := hD.triangle (γ (T i)) z (γ (T j))
    rw [hD.symm z (γ (T j))] at htri
    have hsep' := hsep i j hij
    dsimp [E] at hzi hzj
    linarith
  have hsub : (⋃ i ∈ (Finset.univ : Finset (Fin N)), E i) ⊆ Metric.ball x (2 * r) := by
    intro z hz
    simp only [Set.mem_iUnion] at hz
    rcases hz with ⟨i, hi, hz⟩
    have hTi := hT i
    have hdist : dist (γ 0) (γ (T i)) = T i := by
      rw [hγ 0 ⟨le_rfl, hr.le⟩ (T i) hTi, zero_sub, abs_neg, abs_of_nonneg hTi.1]
    rw [Metric.mem_ball, dist_comm, ← hγ0]
    calc
      dist (γ 0) z ≤ dist (γ 0) (γ (T i)) + dist (γ (T i)) z := dist_triangle _ _ _
      _ ≤ T i + D (γ (T i)) z := by rw [hdist]; have := hle (γ (T i)) z; linarith
      _ < 2 * r := by dsimp [E] at hz; nlinarith [hTi.2]
  have hEnn : ENNReal.ofReal ((N : ℝ) * (c' * (r / 2) ^ (4 + δ))) ≤
      ENNReal.ofReal (c * (2 * r) ^ (4 - δ)) := by
    calc
      ENNReal.ofReal ((N : ℝ) * (c' * (r / 2) ^ (4 + δ))) =
          ∑ i : Fin N, ENNReal.ofReal (c' * (r / 2) ^ (4 + δ)) := by
        simp [ENNReal.ofReal_mul (Nat.cast_nonneg N), nsmul_eq_mul]
      _ ≤ ∑ i : Fin N, ν (E i) := by
        apply Finset.sum_le_sum
        intro i hi
        exact hlower (γ (T i)) (r / 2) hr2
      _ = ν (⋃ i ∈ (Finset.univ : Finset (Fin N)), E i) :=
        (MeasureTheory.measure_biUnion_finset hdisj (fun i hi => hmeas i)).symm
      _ ≤ ν (Metric.ball x (2 * r)) := measure_mono hsub
      _ ≤ ENNReal.ofReal (c * (2 * r) ^ (4 - δ)) := hupper x (2 * r) hr2'
  have hleft : 0 < (N : ℝ) * (c' * (r / 2) ^ (4 + δ)) := by
    have : (0 : ℝ) < N := by exact_mod_cast hN
    positivity
  rcases (ENNReal.ofReal_le_ofReal_iff').1 hEnn with h | h
  · exact h
  · linarith

private lemma packing_card_bound {δ c c' r : ℝ} {N : ℕ} (hr : 0 < r) (hc : 0 < c)
    (hc' : 0 < c')
    (hpack : (N : ℝ) * (c' * (r / 2) ^ (4 + δ)) ≤ c * (2 * r) ^ (4 - δ)) :
    (N : ℝ) ≤ (c / c') * 2 ^ 8 * r ^ (-2 * δ) := by
  have hA : 0 < c' * (r / 2) ^ (4 + δ) := by positivity
  apply le_of_mul_le_mul_right (a := c' * (r / 2) ^ (4 + δ)) ?_ hA
  calc
    (N : ℝ) * (c' * (r / 2) ^ (4 + δ)) ≤ c * (2 * r) ^ (4 - δ) := hpack
    _ = ((c / c') * 2 ^ 8 * r ^ (-2 * δ)) * (c' * (r / 2) ^ (4 + δ)) := by
      rw [Real.div_rpow hr.le (by norm_num : (0 : ℝ) ≤ 2),
        Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr.le,
        Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
        Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        Real.rpow_sub hr]
      field_simp [Real.rpow_neg hr.le]
      ring_nf
      rw [← Real.rpow_add hr, ← Real.rpow_add hr]
      congr 2
      ring

open scoped Classical in
/-- Between two edges along which a function does not vary at full speed, there is a vertex where
it does not decrease at full speed on either side. -/
theorem card_slowEdge_le (a : ℕ → ℝ) (h : ℝ) (lo hi : ℕ)
    (ha : ∀ i ∈ Finset.Ico lo hi, |a i - a (i + 1)| ≤ h) :
    ((Finset.Ico lo hi).filter fun i => |a i - a (i + 1)| < h).card ≤
      ((Finset.Ioo lo hi).filter fun i => a i < a (i - 1) + h ∧ a i < a (i + 1) + h).card + 1 := by
  by_cases hh : 0 < h
  · let S := (Finset.Ico lo hi).filter fun i => |a i - a (i + 1)| < h
    let N := (Finset.Ico lo hi).filter fun i => ¬|a i - a (i + 1)| < h
    let G := (Finset.Ioo lo hi).filter fun i =>
      a i < a (i - 1) + h ∧ a i < a (i + 1) + h
    let B := (Finset.Ioo lo hi).filter fun i =>
      ¬(a i < a (i - 1) + h ∧ a i < a (i + 1) + h)
    have hBN : B.card ≤ N.card := by
      let f := fun j => if h ≤ a j - a (j - 1) then j - 1 else j
      apply Finset.card_le_card_of_injOn f
      · intro j hj
        simp only [Finset.mem_coe, B, Finset.mem_filter, Finset.mem_Ioo] at hj
        rcases hj with ⟨⟨hlo, jhi⟩, hbad⟩
        have hja := ha (j - 1) (by simp [Finset.mem_Ico]; omega)
        by_cases hjleft : h ≤ a j - a (j - 1)
        · have hnon : ¬|a (j - 1) - a j| < h := by
            rw [abs_sub_comm]
            exact not_lt_of_ge (hjleft.trans (le_abs_self _))
          show f j ∈ N
          simp only [f, hjleft, ite_true, N, Finset.mem_filter, Finset.mem_Ico,
            Nat.sub_add_cancel (show 1 ≤ j by omega)]
          exact ⟨⟨by omega, by omega⟩, hnon⟩
        · have hjright : h ≤ a j - a (j + 1) := by
            by_contra! hright
            exact hbad ⟨by linarith, by linarith⟩
          have hnon : ¬|a j - a (j + 1)| < h :=
            not_lt_of_ge (hjright.trans (le_abs_self _))
          show f j ∈ N
          simp only [f, hjleft, ite_false, N, Finset.mem_filter, Finset.mem_Ico]
          exact ⟨⟨hlo.le, jhi⟩, hnon⟩
      · intro j hj k hk hjk
        simp only [Finset.mem_coe, B, Finset.mem_filter, Finset.mem_Ioo] at hj hk
        rcases hj with ⟨⟨hloj, jhi⟩, hbadj⟩
        rcases hk with ⟨⟨hlok, khi⟩, hbadk⟩
        by_cases hjleft : h ≤ a j - a (j - 1)
        · by_cases hkleft : h ≤ a k - a (k - 1)
          · simp [f, hjleft, hkleft] at hjk
            omega
          · have hkright : h ≤ a k - a (k + 1) := by
              by_contra! hright
              exact hbadk ⟨by linarith, by linarith⟩
            simp [f, hjleft, hkleft] at hjk
            have hkj : k + 1 = j := by omega
            rw [hkj, ← hjk] at hkright
            linarith
        · have hjright : h ≤ a j - a (j + 1) := by
            by_contra! hright
            exact hbadj ⟨by linarith, by linarith⟩
          by_cases hkleft : h ≤ a k - a (k - 1)
          · simp [f, hjleft, hkleft] at hjk
            have hjk' : j + 1 = k := by omega
            rw [hjk'] at hjright
            rw [← hjk] at hkleft
            linarith
          · simp [f, hjleft, hkleft] at hjk
            exact hjk
    have hS : S.card + N.card = (Finset.Ico lo hi).card :=
      Finset.card_filter_add_card_filter_not _
    have hG : G.card + B.card = (Finset.Ioo lo hi).card :=
      Finset.card_filter_add_card_filter_not _
    simp only [Nat.card_Ico] at hS
    simp only [Nat.card_Ioo] at hG
    change S.card ≤ G.card + 1
    omega
  · have hempty : (Finset.Ico lo hi).filter (fun i => |a i - a (i + 1)| < h) = ∅ := by
      apply Finset.filter_eq_empty_iff.2
      intro i hi
      exact not_lt_of_ge ((le_of_not_gt hh).trans (abs_nonneg _))
    simp [hempty]

private noncomputable def concatPaths (γ δ : ℝ → M) (L : ℝ) : ℝ → M :=
  fun t => if t ≤ L then γ t else δ (t - L)

private lemma isGeodesicPath_concat {γ δ : ℝ → M} {L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hγ : IsGeodesicPath γ L) (hδ : IsGeodesicPath δ R) (hjoin : γ L = δ 0)
    (htotal : dist (γ 0) (δ R) = L + R) :
    IsGeodesicPath (concatPaths γ δ L) (L + R) := by
  have key : ∀ u ∈ Icc 0 (L + R), ∀ v ∈ Icc 0 (L + R), u ≤ v →
      dist (concatPaths γ δ L u) (concatPaths γ δ L v) = |u - v| := by
    intro u hu v hv huv
    by_cases huL : u ≤ L
    · by_cases hvL : v ≤ L
      · simpa only [concatPaths, huL, hvL, ite_true] using
          hγ u ⟨hu.1, huL⟩ v ⟨hv.1, hvL⟩
      · have hvL' : L ≤ v := le_of_not_ge hvL
        simp only [concatPaths, huL, hvL, ite_true, ite_false]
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
    · have hvL : ¬v ≤ L := by exact fun hv => huL (huv.trans hv)
      have huL' : L ≤ u := le_of_not_ge huL
      have hvL' : L ≤ v := le_of_not_ge hvL
      simp only [concatPaths, huL, hvL, ite_false]
      rw [hδ (u - L) ⟨by linarith, by linarith [hu.2]⟩
        (v - L) ⟨by linarith, by linarith [hv.2]⟩]
      congr 1
      ring
  intro u hu v hv
  rcases le_total u v with huv | hvu
  · exact key u hu v hv huv
  · rw [dist_comm, abs_sub_comm]
    exact key v hv u hu hvu

private lemma eq_of_dist_eq_add (hM : HasGeodesics M) (hD : IsPseudoDist D) {x : M}
    (hx : ∀ (γ : ℝ → M) (L : ℝ), 0 ≤ L → IsGeodesicPath γ L → γ L = x →
      ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, D (γ s) (γ t) = |s - t|)
    {γ : ℝ → M} {L : ℝ} (hγ : IsGeodesicPath γ L) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ L) (h : dist x (γ s) = (t - s) + dist x (γ t)) : D (γ s) (γ t) = t - s := by
  have _hD : IsPseudoDist D := hD
  let e := t - s
  let d := dist (γ t) x
  have he : 0 ≤ e := by dsimp [e]; linarith
  have hd : 0 ≤ d := dist_nonneg
  let η := fun u => γ (s + u)
  have hη : IsGeodesicPath η e := by
    intro u hu v hv
    have hu' : s + u ∈ Icc 0 L := ⟨by linarith [hu.1], by
      dsimp [e] at hu
      linarith [hu.2]⟩
    have hv' : s + v ∈ Icc 0 L := ⟨by linarith [hv.1], by
      dsimp [e] at hv
      linarith [hv.2]⟩
    dsimp [η]
    rw [hγ (s + u) hu' (s + v) hv']
    congr 1
    ring
  obtain ⟨δ, hδ, hδ0, hδd⟩ := hM (γ t) x
  have hjoin : η e = δ 0 := by
    dsimp [η, e]
    rw [show s + (t - s) = t by ring, hδ0]
  have htotal : dist (η 0) (δ d) = e + d := by
    dsimp [η, d]
    rw [hδd, add_zero, dist_comm, h]
    simp [e, dist_comm]
  let ω := concatPaths η δ e
  have hω : IsGeodesicPath ω (e + d) :=
    isGeodesicPath_concat he hd hη (by simpa [d] using hδ) hjoin htotal
  have hωend : ω (e + d) = x := by
    by_cases hd0 : d = 0
    · have htx : γ t = x := by
        calc
          γ t = δ 0 := hδ0.symm
          _ = δ d := by rw [hd0]
          _ = x := by simpa [d] using hδd
      simp [ω, concatPaths, η, e, hd0, htx]
    · have hdpos : 0 < d := lt_of_le_of_ne hd (Ne.symm hd0)
      have hle : ¬e + d ≤ e := by linarith
      simp [ω, concatPaths, hle, d, hδd]
  have happ := hx ω (e + d) (add_nonneg he hd) hω hωend 0
    ⟨le_rfl, add_nonneg he hd⟩ e ⟨he, le_add_of_nonneg_right hd⟩
  have hse : s + e = t := by dsimp [e]; ring
  simpa [ω, concatPaths, η, he, hse, abs_of_nonneg he] using happ

private lemma continuousOn_geodesic {γ : ℝ → M} {L : ℝ} (hγ : IsGeodesicPath γ L) :
    ContinuousOn γ (Icc 0 L) := by
  apply LipschitzOnWith.continuousOn
  apply LipschitzOnWith.of_dist_le_mul (K := 1)
  intro s hs t ht
  rw [hγ s hs t ht]
  simp [Real.dist_eq]

omit [PseudoMetricSpace M] in
private noncomputable def nextTime (γ : ℝ → M) (D : M → M → ℝ) (r t : ℝ) : ℝ :=
  if r < D (γ t) (γ r) then
    sSup (Icc t r ∩ (fun u => D (γ t) (γ u)) ⁻¹' {r})
  else r

private lemma nextTime_spec {γ : ℝ → M} {r t : ℝ} (hr : 0 < r) (hγ : IsGeodesicPath γ r)
    (hD : IsPseudoDist D) (hcont : Continuous fun p : M × M => D p.1 p.2)
    (ht : t ∈ Icc 0 r) (hbig : r < D (γ t) (γ r)) :
    nextTime γ D r t ∈ Icc t r ∧ D (γ t) (γ (nextTime γ D r t)) = r ∧
      t < nextTime γ D r t ∧ nextTime γ D r t < r ∧
      ∀ u, nextTime γ D r t < u → u ≤ r → r < D (γ t) (γ u) := by
  let S := Icc t r ∩ (fun u => D (γ t) (γ u)) ⁻¹' {r}
  have hsub : Icc t r ⊆ Icc 0 r := Icc_subset_Icc ht.1 le_rfl
  have hγcont : ContinuousOn γ (Icc 0 r) := continuousOn_geodesic hγ
  have hf : ContinuousOn (fun u => D (γ t) (γ u)) (Icc t r) := by
    change ContinuousOn ((fun p : M × M => D p.1 p.2) ∘ (fun u => (γ t, γ u))) (Icc t r)
    exact hcont.comp_continuousOn (continuousOn_const.prodMk (hγcont.mono hsub))
  have hSnonempty : S.Nonempty := by
    have hmem : r ∈ Icc (D (γ t) (γ t)) (D (γ t) (γ r)) := by
      rw [hD.self]
      exact ⟨hr.le, hbig.le⟩
    rcases intermediate_value_Icc ht.2 hf hmem with ⟨u, hu, hfu⟩
    exact ⟨u, hu, hfu⟩
  have hScompact : IsCompact S := by
    apply isCompact_Icc.of_isClosed_subset
      (hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  have hSmem : sSup S ∈ S := hScompact.sSup_mem hSnonempty
  have hnext : nextTime γ D r t = sSup S := by simp [nextTime, S, hbig]
  have hnextIcc : nextTime γ D r t ∈ Icc t r := hnext ▸ hSmem.1
  have hnextEq : D (γ t) (γ (nextTime γ D r t)) = r := hnext ▸ hSmem.2
  have htnext : t < nextTime γ D r t := by
    apply lt_of_le_of_ne hnextIcc.1
    intro hteq
    have heq := hnextEq
    rw [← hteq, hD.self] at heq
    linarith
  have hnextlast : nextTime γ D r t < r := by
    apply lt_of_le_of_ne hnextIcc.2
    intro hreq
    rw [hreq] at hnextEq
    linarith
  refine ⟨hnextIcc, hnextEq, htnext, hnextlast, ?_⟩
  intro u hu hur
  by_contra! hDu
  by_cases heq : D (γ t) (γ u) = r
  · have huS : u ∈ S := ⟨⟨hnextIcc.1.trans hu.le, hur⟩, heq⟩
    have hle : u ≤ sSup S := le_csSup hScompact.bddAbove huS
    rw [← hnext] at hle
    linarith
  · have hult : D (γ t) (γ u) < r := lt_of_le_of_ne hDu heq
    have hmem : r ∈ Icc (D (γ t) (γ u)) (D (γ t) (γ r)) := ⟨hult.le, hbig.le⟩
    have hfu : ContinuousOn (fun v => D (γ t) (γ v)) (Icc u r) :=
      hf.mono (Icc_subset_Icc (hnextIcc.1.trans hu.le) le_rfl)
    rcases intermediate_value_Icc hur hfu hmem with ⟨v, hv, hfv⟩
    have hvS : v ∈ S := ⟨⟨hnextIcc.1.trans (hu.le.trans hv.1), hv.2⟩, hfv⟩
    have hle : v ≤ sSup S := le_csSup hScompact.bddAbove hvS
    rw [← hnext] at hle
    have huv : u ≤ v := hv.1
    linarith

omit [PseudoMetricSpace M] in
private noncomputable def geodesicTimes (γ : ℝ → M) (D : M → M → ℝ) (r : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => nextTime γ D r (geodesicTimes γ D r n)

/-- Two distances with comparable volumes of balls are comparable up to a small loss in the
exponent. -/
theorem exists_le_rpow_dist [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (hM : HasGeodesics M) (hD : IsPseudoDist D) (hle : ∀ x y, dist x y ≤ D x y)
    (hcont : Continuous fun p : M × M => D p.1 p.2) (ν : Measure M) [IsProbabilityMeasure ν]
    {δ c c' : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2) (hc' : 0 < c')
    (hupper : ∀ x : M, ∀ h ∈ Ioo (0 : ℝ) 1, ν (Metric.ball x h) ≤ ENNReal.ofReal (c * h ^ (4 - δ)))
    (hlower : ∀ x : M, ∀ h ∈ Ioo (0 : ℝ) 1, ENNReal.ofReal (c' * h ^ (4 + δ)) ≤ ν {y | D x y < h}) :
    ∃ C : ℝ, ∀ x y : M, D x y ≤ C * dist x y ^ (1 - 2 * δ) := by
  have hp : 0 < 1 - 2 * δ := by linarith
  obtain ⟨K, hK⟩ := isCompact_univ.bddAbove_image (f := fun p : M × M => D p.1 p.2)
    hcont.continuousOn
  have hDK : ∀ x y : M, D x y ≤ K := by
    intro x y
    exact hK ⟨(x, y), Set.mem_univ _, rfl⟩
  let B := (max c 0 / c') * 2 ^ 8
  refine ⟨max B (K * 2 ^ (1 - 2 * δ)), fun x y => ?_⟩
  let r := dist x y
  change D x y ≤ max B (K * 2 ^ (1 - 2 * δ)) * r ^ (1 - 2 * δ)
  by_cases hr0 : r = 0
  · have hxy : Inseparable x y := Metric.inseparable_iff.2 hr0
    have hxy' : Inseparable (x, y) (x, x) := (Inseparable.refl x).prod hxy.symm
    have hzero : D x y = 0 := (hxy'.map hcont).eq.trans (hD.self x)
    rw [hzero, hr0, Real.zero_rpow hp.ne', mul_zero]
  · have hr : 0 < r := lt_of_le_of_ne dist_nonneg (Ne.symm hr0)
    have hK0 : 0 ≤ K := by
      have h := hDK x x
      rw [hD.self] at h
      exact h
    by_cases hrfar : 1 / 2 ≤ r
    · have h2r : 1 ≤ 2 * r := by linarith
      have hprod : 1 ≤ 2 ^ (1 - 2 * δ) * r ^ (1 - 2 * δ) := by
        rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) dist_nonneg]
        exact Real.one_le_rpow h2r hp.le
      calc
        D x y ≤ K := hDK x y
        _ ≤ (K * 2 ^ (1 - 2 * δ)) * r ^ (1 - 2 * δ) := by nlinarith
        _ ≤ max B (K * 2 ^ (1 - 2 * δ)) * r ^ (1 - 2 * δ) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    · have hrhalf : r < 1 / 2 := lt_of_not_ge hrfar
      obtain ⟨γ, hγ, hγ0, hγr⟩ := hM x y
      have hγr' : γ r = y := hγr
      let T := geodesicTimes γ D r
      have hT0 : T 0 = 0 := rfl
      have hTsucc : ∀ n, T (n + 1) = nextTime γ D r (T n) := fun n => rfl
      have hTmem : ∀ n, T n ∈ Icc 0 r := by
        intro n
        induction n with
        | zero => exact ⟨le_rfl, hr.le⟩
        | succ n ih =>
            rw [hTsucc]
            by_cases hbig : r < D (γ (T n)) (γ r)
            · have hspec := nextTime_spec hr hγ hD hcont ih hbig
              exact ⟨ih.1.trans hspec.1.1, hspec.1.2⟩
            · simp [nextTime, hbig, hr.le]
      have hstep : ∀ n, r < D (γ (T n)) (γ r) →
          T (n + 1) ∈ Icc (T n) r ∧ D (γ (T n)) (γ (T (n + 1))) = r ∧
          T n < T (n + 1) ∧ T (n + 1) < r ∧
          ∀ u, T (n + 1) < u → u ≤ r → r < D (γ (T n)) (γ u) := by
        intro n hbig
        rw [hTsucc]
        exact nextTime_spec hr hγ hD hcont (hTmem n) hbig
      have hpack : ∀ n : ℕ, (∀ i < n, r < D (γ (T i)) (γ r)) →
          ((n + 1 : ℕ) : ℝ) * (c' * (r / 2) ^ (4 + δ)) ≤ c * (2 * r) ^ (4 - δ) := by
        intro n hall
        have hstrict : ∀ {i j : ℕ}, i < j → j ≤ n → T i < T j := by
          intro i j
          induction j with
          | zero => intro hij; omega
          | succ j ih =>
              intro hij hjn
              by_cases hji : i = j
              · subst i
                exact (hstep j (hall j (by omega))).2.2.1
              · have hij' : i < j := by omega
                have h1 := ih hij' (by omega)
                have h2 := (hstep j (hall j (by omega))).2.2.1
                exact h1.trans h2
        have hsepNat : ∀ {i j : ℕ}, i < j → j ≤ n → r ≤ D (γ (T i)) (γ (T j)) := by
          intro i j hij hjn
          by_cases hji : j = i + 1
          · subst j
            exact (hstep i (hall i (by omega))).2.1.ge
          · have hlt : i + 1 < j := by omega
            exact ((hstep i (hall i (by omega))).2.2.2.2 (T j)
              (hstrict hlt hjn) (hTmem j).2).le
        apply packing_card_le hD hle hcont ν hc' hupper hlower hr hrhalf hγ hγ0 T (n + 1)
          (Nat.succ_pos _) (fun i => hTmem i)
        intro i j hij
        have hij' : i.val ≠ j.val := fun h => hij (Fin.ext h)
        rcases lt_or_gt_of_ne hij' with hlt | hlt
        · exact hsepNat hlt (by omega)
        · rw [hD.symm]
          exact hsepNat hlt (by omega)
      have hex : ∃ n, ¬r < D (γ (T n)) (γ r) := by
        by_contra! hall
        have hpackAll : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) * (c' * (r / 2) ^ (4 + δ)) ≤
            c * (2 * r) ^ (4 - δ) := fun n => hpack n (fun i hi => hall i)
        have hc : 0 < c := by
          by_contra! hc
          have h0 := hpackAll 0
          have hnonpos : c * (2 * r) ^ (4 - δ) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg hc (by positivity)
          norm_num at h0
          have hpos : 0 < c' * (r / 2) ^ (4 + δ) := by positivity
          linarith
        have hcardAll : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) ≤ (c / c') * 2 ^ 8 * r ^ (-2 * δ) :=
          fun n => packing_card_bound hr hc hc' (hpackAll n)
        obtain ⟨n, hn⟩ := exists_nat_gt ((c / c') * 2 ^ 8 * r ^ (-2 * δ))
        have hn' := hcardAll n
        norm_num at hn hn'
        linarith
      let n := Nat.find hex
      have hnstop : ¬r < D (γ (T n)) (γ r) := Nat.find_spec hex
      have hall : ∀ i < n, r < D (γ (T i)) (γ r) := by
        intro i hi
        exact not_not.mp (Nat.find_min hex hi)
      have hc : 0 < c := by
        by_contra! hc
        have h0 := hpack 0 (fun i hi => hall i (by omega))
        have hnonpos : c * (2 * r) ^ (4 - δ) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hc (by positivity)
        norm_num at h0
        have hpos : 0 < c' * (r / 2) ^ (4 + δ) := by positivity
        linarith
      have hchain : ∀ m ≤ n, D (γ 0) (γ (T m)) ≤ (m : ℝ) * r := by
        intro m
        induction m with
        | zero => intro hm; simp [hT0, hD.self]
        | succ m ih =>
            intro hm
            have hspec := hstep m (hall m (by omega))
            calc
              D (γ 0) (γ (T (m + 1))) ≤ D (γ 0) (γ (T m)) + D (γ (T m)) (γ (T (m + 1))) :=
                hD.triangle _ _ _
              _ ≤ (m : ℝ) * r + r := add_le_add (ih (by omega)) hspec.2.1.le
              _ = ((m + 1 : ℕ) : ℝ) * r := by push_cast; ring
      have hcard : ((n + 1 : ℕ) : ℝ) ≤ (c / c') * 2 ^ 8 * r ^ (-2 * δ) :=
        packing_card_bound hr hc hc' (hpack n hall)
      have hrpow : r ^ (-2 * δ) * r = r ^ (1 - 2 * δ) := by
        calc
          r ^ (-2 * δ) * r = r ^ (-2 * δ) * r ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = r ^ (-2 * δ + 1) := (Real.rpow_add hr _ _).symm
          _ = r ^ (1 - 2 * δ) := by congr 1; ring
      rw [← hγ0, ← hγr']
      calc
        D (γ 0) (γ r) ≤ D (γ 0) (γ (T n)) + D (γ (T n)) (γ r) := hD.triangle _ _ _
        _ ≤ (n : ℝ) * r + r := add_le_add (hchain n le_rfl) (le_of_not_gt hnstop)
        _ = ((n + 1 : ℕ) : ℝ) * r := by push_cast; ring
        _ ≤ ((c / c') * 2 ^ 8 * r ^ (-2 * δ)) * r :=
          mul_le_mul_of_nonneg_right hcard hr.le
        _ = ((c / c') * 2 ^ 8) * r ^ (1 - 2 * δ) := by rw [mul_assoc, hrpow]
        _ ≤ max B (K * 2 ^ (1 - 2 * δ)) * r ^ (1 - 2 * δ) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply le_trans _ (le_max_left _ _)
          dsimp [B]
          rw [max_eq_left hc.le]

/-- If the geodesics to `x` are geodesics for `D`, then `D` is the distance along a piece of
geodesic on which the distance to `x` varies at full speed. -/
theorem eq_of_abs_dist_sub_eq (hM : HasGeodesics M) (hD : IsPseudoDist D) {x : M}
    (hx : ∀ (γ : ℝ → M) (L : ℝ), 0 ≤ L → IsGeodesicPath γ L → γ L = x →
      ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, D (γ s) (γ t) = |s - t|)
    {γ : ℝ → M} {L : ℝ} (hγ : IsGeodesicPath γ L) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ L)
    (h : |dist x (γ s) - dist x (γ t)| = t - s) : D (γ s) (γ t) = t - s := by
  by_cases hsign : 0 ≤ dist x (γ s) - dist x (γ t)
  · rw [abs_of_nonneg hsign] at h
    exact eq_of_dist_eq_add hM hD hx hγ hs hst ht (by linarith)
  · have hsign' : dist x (γ s) - dist x (γ t) < 0 := lt_of_not_ge hsign
    rw [abs_of_neg hsign'] at h
    have hrev : IsGeodesicPath (fun u => γ (L - u)) L := by
      intro u hu v hv
      have hu' : L - u ∈ Icc 0 L := ⟨by linarith [hu.2], by linarith [hu.1]⟩
      have hv' : L - v ∈ Icc 0 L := ⟨by linarith [hv.2], by linarith [hv.1]⟩
      rw [hγ (L - u) hu' (L - v) hv']
      rw [abs_sub_comm]
      congr 1
      ring
    have hdist : dist x (γ (L - (L - t))) =
        ((L - s) - (L - t)) + dist x (γ (L - (L - s))) := by
      simp only [sub_sub_cancel]
      linarith
    have hh := eq_of_dist_eq_add hM hD hx hrev (s := L - t) (t := L - s)
      (by linarith) (by linarith) (by linarith) hdist
    calc
      D (γ s) (γ t) = D (γ t) (γ s) := hD.symm _ _
      _ = t - s := by simpa only [sub_sub_cancel, sub_sub_sub_cancel_left] using hh

omit [PseudoMetricSpace M] in
private lemma pseudoDist_le_sum {f : ℕ → M} {a b : ℕ} (hD : IsPseudoDist D) (hab : a ≤ b) :
    D (f a) (f b) ≤ ∑ i ∈ Finset.Ico a b, D (f i) (f (i + 1)) := by
  induction b generalizing a with
  | zero =>
      have : a = 0 := Nat.eq_zero_of_le_zero hab
      subst a
      simp [hD.self]
  | succ b ih =>
      by_cases ha : a = b + 1
      · subst a
        simp [hD.self]
      · have hab' : a ≤ b := by omega
        calc
          D (f a) (f (b + 1)) ≤ D (f a) (f b) + D (f b) (f (b + 1)) := hD.triangle _ _ _
          _ ≤ (∑ i ∈ Finset.Ico a b, D (f i) (f (i + 1))) + D (f b) (f (b + 1)) :=
            add_le_add (ih hab') le_rfl
          _ = ∑ i ∈ Finset.Ico a (b + 1), D (f i) (f (i + 1)) :=
            (Finset.sum_Ico_succ_top hab' _).symm

open scoped Classical in
/-- If `D` is the distance on all but few dyadic pieces of a geodesic, and is controlled by a power
of the distance close to `1`, then `D` is the distance between the ends of the geodesic. -/
theorem eq_of_card_badEdge (hD : IsPseudoDist D) (hle : ∀ x y, dist x y ≤ D x y)
    (hH : ∀ δ ∈ Ioo (0 : ℝ) 1, ∃ C : ℝ, ∀ x y : M, D x y ≤ C * dist x y ^ (1 - δ))
    {γ : ℝ → M} {L : ℝ} (hL : 0 ≤ L) (hγ : IsGeodesicPath γ L) {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1)
    (hbad : ∀ u : ℚ, 0 < u → Tendsto (fun k : ℕ =>
      (((Finset.Ico ⌊2 ^ k * u⌋₊ ⌊2 ^ k * L⌋₊).filter fun i : ℕ =>
        D (γ (i / 2 ^ k)) (γ ((i + 1) / 2 ^ k)) ≠ 1 / 2 ^ k).card : ℝ) *
          (2 : ℝ) ^ (-(1 - β) * k)) atTop (𝓝 0)) :
    D (γ 0) (γ L) = L := by
  let p := 1 - β
  have hp : 0 < p := by dsimp [p]; linarith [hβ.2]
  have hLdist : dist (γ 0) (γ L) = L := by
    rw [hγ 0 ⟨le_rfl, hL⟩ L ⟨hL, le_rfl⟩, zero_sub, abs_neg, abs_of_nonneg hL]
  have hLD : L ≤ D (γ 0) (γ L) := hLdist.symm.trans_le (hle _ _)
  obtain ⟨C, hC⟩ := hH β hβ
  apply le_antisymm ?_ hLD
  by_cases hL0 : L = 0
  · subst L
    have hzero := hC (γ 0) (γ 0)
    have hpne : 1 - β ≠ 0 := by dsimp [p] at hp; linarith
    rw [hLdist, Real.zero_rpow hpne, mul_zero] at hzero
    exact hzero
  · have hLpos : 0 < L := lt_of_le_of_ne hL (Ne.symm hL0)
    have hC0 : 0 ≤ C := by
      by_contra! hCneg
      have hzero := hC (γ 0) (γ L)
      rw [hLdist] at hzero
      have hneg : C * L ^ (1 - β) < 0 :=
        mul_neg_of_neg_of_pos hCneg (Real.rpow_pos_of_pos hLpos _)
      linarith
    have hbound : ∀ u : ℚ, 0 < u → (u : ℝ) < L →
        D (γ 0) (γ L) ≤ C * (u : ℝ) ^ p + L := by
      intro u hu huL
      have hu0 : (0 : ℝ) ≤ u := by exact_mod_cast hu.le
      have hpow0 : Tendsto (fun k : ℕ => ((2 : ℝ) ^ k) ^ (-p)) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop hp).comp
          (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
      have hqpow : ∀ k : ℕ, ((2 : ℝ) ^ k) ^ (-p) = (2 : ℝ) ^ (-p * k) := by
        intro k
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1
        ring
      have hbad' : Tendsto (fun k : ℕ =>
          (((Finset.Ico ⌊2 ^ k * u⌋₊ ⌊2 ^ k * L⌋₊).filter fun i : ℕ =>
            D (γ (i / 2 ^ k)) (γ ((i + 1) / 2 ^ k)) ≠ 1 / 2 ^ k).card : ℝ) *
            C * ((2 : ℝ) ^ k) ^ (-p)) atTop (𝓝 0) := by
        have ht := (hbad u hu).mul_const C
        have heq : (fun k : ℕ =>
            (((Finset.Ico ⌊2 ^ k * u⌋₊ ⌊2 ^ k * L⌋₊).filter fun i : ℕ =>
              D (γ (i / 2 ^ k)) (γ ((i + 1) / 2 ^ k)) ≠ 1 / 2 ^ k).card : ℝ) *
              C * ((2 : ℝ) ^ k) ^ (-p)) = (fun k : ℕ =>
            (((Finset.Ico ⌊2 ^ k * u⌋₊ ⌊2 ^ k * L⌋₊).filter fun i : ℕ =>
              D (γ (i / 2 ^ k)) (γ ((i + 1) / 2 ^ k)) ≠ 1 / 2 ^ k).card : ℝ) *
              (2 : ℝ) ^ (-(1 - β) * k) * C) := by
          funext k
          rw [← hqpow]
          dsimp [p]
          ring
        rw [heq]
        simpa using ht
      have hlast : Tendsto (fun k : ℕ => C * ((2 : ℝ) ^ k) ^ (-p)) atTop (𝓝 0) := by
        simpa using hpow0.const_mul C
      have hlim : Tendsto (fun k : ℕ => C * (u : ℝ) ^ p + L +
          (((Finset.Ico ⌊2 ^ k * u⌋₊ ⌊2 ^ k * L⌋₊).filter fun i : ℕ =>
            D (γ (i / 2 ^ k)) (γ ((i + 1) / 2 ^ k)) ≠ 1 / 2 ^ k).card : ℝ) *
            C * ((2 : ℝ) ^ k) ^ (-p) + C * ((2 : ℝ) ^ k) ^ (-p)) atTop
            (𝓝 (C * (u : ℝ) ^ p + L)) := by
        convert ((tendsto_const_nhds.add tendsto_const_nhds).add hbad').add hlast using 1 ; simp
      apply ge_of_tendsto hlim
      filter_upwards [] with k
      let q : ℝ := 2 ^ k
      let A : ℕ := ⌊2 ^ k * u⌋₊
      let B : ℕ := ⌊2 ^ k * L⌋₊
      let bad := (Finset.Ico A B).filter fun i : ℕ =>
        D (γ (i / q)) (γ ((i + 1) / q)) ≠ 1 / q
      have hq : 0 < q := by dsimp [q]; positivity
      have hAq : (A : ℝ) ≤ q * (u : ℝ) := by
        have hAq' : (A : ℚ) ≤ 2 ^ k * u := Nat.floor_le (by positivity)
        dsimp [q]
        exact_mod_cast hAq'
      have hAB : A ≤ B := by
        apply Nat.le_floor
        exact hAq.trans (mul_le_mul_of_nonneg_left huL.le (by positivity))
      have hAu : (A : ℝ) / q ≤ u := (div_le_iff₀ hq).2 (by simpa [mul_comm] using hAq)
      have hBq : (B : ℝ) ≤ q * L := by
        dsimp [B, q]
        exact Nat.floor_le (by positivity)
      have hBL : (B : ℝ) / q ≤ L := (div_le_iff₀ hq).2 (by simpa [mul_comm] using hBq)
      have hA0 : 0 ≤ (A : ℝ) / q := by positivity
      have hB0 : 0 ≤ (B : ℝ) / q := by positivity
      have hLq : L < ((B : ℝ) + 1) / q := by
        apply (lt_div_iff₀ hq).2
        have ht := Nat.lt_floor_add_one (q * L)
        simpa [B, Nat.cast_add, Nat.cast_one, mul_comm] using ht
      have hlastgap : L - (B : ℝ) / q ≤ 1 / q := by
        apply (sub_le_iff_le_add).2
        calc
          L ≤ ((B : ℝ) + 1) / q := hLq.le
          _ = 1 / q + (B : ℝ) / q := by ring
      have hfirstdist : dist (γ 0) (γ ((A : ℝ) / q)) = (A : ℝ) / q := by
        rw [hγ 0 ⟨le_rfl, hL⟩ ((A : ℝ) / q) ⟨hA0, hAu.trans huL.le⟩,
          zero_sub, abs_neg, abs_of_nonneg hA0]
      have hlastdist : dist (γ ((B : ℝ) / q)) (γ L) = L - (B : ℝ) / q := by
        rw [hγ ((B : ℝ) / q) ⟨hB0, hBL⟩ L ⟨hL, le_rfl⟩,
          abs_of_nonpos (by linarith)]
        ring
      have hfirst : D (γ 0) (γ ((A : ℝ) / q)) ≤ C * (u : ℝ) ^ p := by
        calc
          D (γ 0) (γ ((A : ℝ) / q)) ≤ C * dist (γ 0) (γ ((A : ℝ) / q)) ^ p := hC _ _
          _ ≤ C * (u : ℝ) ^ p := by
            rw [hfirstdist]
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow hA0 hAu hp.le) hC0
      have hlastD : D (γ ((B : ℝ) / q)) (γ L) ≤ C * q ^ (-p) := by
        calc
          D (γ ((B : ℝ) / q)) (γ L) ≤ C * dist (γ ((B : ℝ) / q)) (γ L) ^ p := hC _ _
          _ ≤ C * (1 / q) ^ p := by
            rw [hlastdist]
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by linarith [hBL]) hlastgap hp.le) hC0
          _ = C * q ^ (-p) := by rw [one_div, ← Real.rpow_neg_eq_inv_rpow]
      have hedgeDist : ∀ i ∈ Finset.Ico A B,
          dist (γ (i / q)) (γ ((i + 1) / q)) = 1 / q := by
        intro i hi
        have hiB : i < B := (Finset.mem_Ico.1 hi).2
        have hi0 : 0 ≤ (i : ℝ) / q := by positivity
        have hi1L : ((i : ℝ) + 1) / q ≤ L := by
          have hi1B : (i : ℝ) + 1 ≤ B := by exact_mod_cast (Nat.succ_le_of_lt hiB)
          exact (div_le_div_iff_of_pos_right hq).2 hi1B |>.trans hBL
        rw [hγ (i / q) ⟨hi0, by
            have hile : (i : ℝ) / q ≤ ((i : ℝ) + 1) / q := by
              apply div_le_div_of_nonneg_right (by linarith) hq.le
            exact hile.trans hi1L⟩
          ((i + 1) / q) ⟨by positivity, hi1L⟩]
        rw [show (i : ℝ) / q - ((i : ℝ) + 1) / q = -(1 / q) by ring]
        rw [abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / q)]
      have hsum : (∑ i ∈ Finset.Ico A B, D (γ (i / q)) (γ ((i + 1) / q))) ≤
          ((B - A : ℕ) : ℝ) * (1 / q) + (bad.card : ℝ) * (C * q ^ (-p)) := by
        calc
          (∑ i ∈ Finset.Ico A B, D (γ (i / q)) (γ ((i + 1) / q))) ≤
              ∑ i ∈ Finset.Ico A B, (1 / q + if D (γ (i / q)) (γ ((i + 1) / q)) ≠ 1 / q
                then C * q ^ (-p) else 0) := by
            apply Finset.sum_le_sum
            intro i hi
            by_cases hbad_i : D (γ (i / q)) (γ ((i + 1) / q)) ≠ 1 / q
            · rw [ite_eq_left hbad_i]
              have ht := hC (γ (i / q)) (γ ((i + 1) / q))
              rw [hedgeDist i hi] at ht
              have hpowid : (1 / q) ^ (1 - β) = q ^ (-p) := by
                rw [one_div, ← Real.rpow_neg_eq_inv_rpow]
              have ht' : D (γ (i / q)) (γ ((i + 1) / q)) ≤ C * q ^ (-p) := by
                rw [← hpowid]
                exact ht
              have : 0 ≤ 1 / q := by positivity
              linarith
            · rw [ite_eq_right hbad_i]
              have hbad_eq : D (γ (i / q)) (γ ((i + 1) / q)) = 1 / q := not_not.mp hbad_i
              rw [hbad_eq]
              simp
          _ = ((B - A : ℕ) : ℝ) * (1 / q) + (bad.card : ℝ) * (C * q ^ (-p)) := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Nat.card_Ico]
            rw [Finset.sum_ite]
            simp [bad, Finset.sum_const, nsmul_eq_mul]
      have hcard : ((B - A : ℕ) : ℝ) * (1 / q) ≤ L := by
        rw [Nat.cast_sub hAB]
        have hBminus : (B : ℝ) - A ≤ L * q := by
          have hA0' : (0 : ℝ) ≤ A := by positivity
          nlinarith
        calc
          ((B : ℝ) - A) * (1 / q) ≤ (L * q) * (1 / q) :=
            mul_le_mul_of_nonneg_right hBminus (by positivity)
          _ = L := by field_simp
      have htri1 := hD.triangle (γ 0) (γ ((A : ℝ) / q)) (γ L)
      have htri2 := hD.triangle (γ ((A : ℝ) / q)) (γ ((B : ℝ) / q)) (γ L)
      have hsumPath : D (γ ((A : ℝ) / q)) (γ ((B : ℝ) / q)) ≤
          ∑ i ∈ Finset.Ico A B, D (γ (i / q)) (γ ((i + 1) / q)) := by
        simpa only [Nat.cast_add, Nat.cast_one] using
          (pseudoDist_le_sum (D := D) (f := fun i : ℕ => γ ((i : ℝ) / q)) hD hAB)
      change D (γ 0) (γ L) ≤ C * (u : ℝ) ^ p + L +
        (bad.card : ℝ) * C * q ^ (-p) + C * q ^ (-p)
      dsimp [p] at hfirst hlastD ⊢
      nlinarith
    have huT : Tendsto (fun n : ℕ => (((1 / (n + 1) : ℚ)) : ℝ)) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hlim : Tendsto (fun n : ℕ => L + C * (((1 / (n + 1) : ℚ)) : ℝ) ^ p) atTop (𝓝 L) := by
      have ht := (huT.rpow_const_nhds_zero hp).const_mul C
      simpa using tendsto_const_nhds.add ht
    apply ge_of_tendsto hlim
    filter_upwards [huT.eventually (Iio_mem_nhds hLpos)] with n hn
    have hn0 : (0 : ℚ) < 1 / (n + 1) := by positivity
    exact (hbound (1 / (n + 1)) hn0 hn).trans_eq (add_comm _ _)

end

end BrownianMap

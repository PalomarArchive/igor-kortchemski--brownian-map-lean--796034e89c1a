/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Limits.TripleLaw
public import BrownianMap.Quadrangulations.Pointing
public import BrownianMap.Quadrangulations.StepVertex
public import BrownianMap.Snake.ScaledCode
public import BrownianMap.Quadrangulations.UniformIncrementTree
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.MetricSpace.ThickenedIndicator
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Sampling a uniform point in the limit of rescaled trees

We show that in a limit of the rescaled contour, labels and distances of a uniform tree with
increments, the labels minus the least label, at uniform times, have together with the mutual
distances the same law as the distances from an independent uniform time. The proof uses the
finite pointing identity on corner graphs, the step-to-vertex correspondence of the contour,
interpolation bounds, and weak convergence of the rescaled triples.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped unitInterval ENNReal BoundedContinuousFunction

namespace BrownianMap

private noncomputable instance instFintypeIncrementTreeWithEdges (n : ℕ) :
    Fintype (IncrementTreeWithEdges n) := Fintype.ofFinite _

private abbrev BFConfig (p : ℕ) := (Fin p → ℝ) × (Fin p → Fin p → ℝ)

private abbrev BFTriple := C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)

private lemma graphIso_dist {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (u v : V) : H.dist (f u) (f v) = G.dist u v := by
  by_cases hG : G.Reachable u v
  · obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist
    have hH : H.Reachable (f u) (f v) := hG.map f.toHom
    obtain ⟨q, hq⟩ := hH.exists_walk_length_eq_dist
    refine le_antisymm ?_ ?_
    · calc H.dist (f u) (f v) ≤ (p.map f.toHom).length := H.dist_le _
        _ = p.length := SimpleGraph.Walk.length_map _ p
        _ = G.dist u v := hp
    · have hwalk : G.dist (f.symm (f u)) (f.symm (f v)) ≤
          (q.map f.symm.toHom).length := G.dist_le _
      rw [f.symm_apply_apply, f.symm_apply_apply] at hwalk
      calc G.dist u v ≤ (q.map f.symm.toHom).length := hwalk
        _ = q.length := SimpleGraph.Walk.length_map _ q
        _ = H.dist (f u) (f v) := hq
  · have hH : ¬ H.Reachable (f u) (f v) := by
      intro hH
      exact hG (by simpa using hH.map f.symm.toHom)
    rw [SimpleGraph.dist_eq_zero_of_not_reachable hH,
      SimpleGraph.dist_eq_zero_of_not_reachable hG]

private lemma tent_nonneg (x : ℝ) : 0 ≤ tent x := le_max_left _ _

private lemma tent_eq_zero_of_one_le_abs {x : ℝ} (hx : 1 ≤ |x|) : tent x = 0 := by
  unfold tent
  exact max_eq_left (by linarith)

private lemma tent_eq_one_sub_of_mem {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    tent x = 1 - x := by
  unfold tent
  rw [abs_of_nonneg hx0]
  exact max_eq_right (by linarith)

private lemma tent_eq_one_add_of_mem {x : ℝ} (hx0 : -1 ≤ x) (hx1 : x ≤ 0) :
    tent x = 1 + x := by
  unfold tent
  rw [abs_of_nonpos hx1]
  have hx : 0 ≤ 1 + x := by linarith
  simpa [sub_neg_eq_add] using max_eq_right hx

private noncomputable def stepIndexOf (N : ℕ) (t : I) : ℕ :=
  min ⌊(N : ℝ) * (t : ℝ)⌋₊ (N - 1)

private lemma stepIndexOf_lt (N : ℕ) (hN : 0 < N) (t : I) :
    stepIndexOf N t < N := by
  unfold stepIndexOf
  exact lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hN Nat.zero_lt_one)

private lemma stepIndexOf_cast_le (N : ℕ) (t : I) :
    (stepIndexOf N t : ℝ) ≤ (N : ℝ) * (t : ℝ) := by
  unfold stepIndexOf
  refine (Nat.cast_le.mpr (min_le_left _ _)).trans ?_
  exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) (unitInterval.nonneg t))

private lemma stepIndexOf_le_succ (N : ℕ) (hN : 0 < N) (t : I) :
    (N : ℝ) * (t : ℝ) ≤ (stepIndexOf N t : ℝ) + 1 := by
  set x : ℝ := (N : ℝ) * (t : ℝ)
  have hx0 : 0 ≤ x := mul_nonneg (Nat.cast_nonneg N) (unitInterval.nonneg t)
  have hxN : x ≤ (N : ℝ) := by
    calc x ≤ (N : ℝ) * 1 := mul_le_mul_of_nonneg_left (unitInterval.le_one t) (Nat.cast_nonneg N)
      _ = N := mul_one _
  set j : ℕ := ⌊x⌋₊
  have hjN : j ≤ N := by
    have : (j : ℝ) ≤ (N : ℝ) := (Nat.floor_le hx0).trans hxN
    exact_mod_cast this
  unfold stepIndexOf
  by_cases hj : j ≤ N - 1
  · have hmin : min j (N - 1) = j := min_eq_left hj
    rw [hmin]
    have hlt := Nat.lt_floor_add_one x
    have hcast : x < (j : ℝ) + 1 := by simpa [j] using hlt
    linarith
  · have hjge : N - 1 ≤ j := by omega
    have hmin : min j (N - 1) = N - 1 := min_eq_right hjge
    rw [hmin]
    have hN1 : (1 : ℕ) ≤ N := hN
    have hcast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
      rw [Nat.cast_sub hN1]
      norm_num
    linarith

private lemma stepIndexOf_eq_iff_lt {N : ℕ} (hN : 0 < N) (t : I) {k : ℕ} (hk : k + 1 < N) :
    stepIndexOf N t = k ↔
      (k : ℝ) / (N : ℝ) ≤ (t : ℝ) ∧ (t : ℝ) < ((k + 1 : ℕ) : ℝ) / (N : ℝ) := by
  set x : ℝ := (N : ℝ) * (t : ℝ)
  have hx0 : 0 ≤ x := mul_nonneg (Nat.cast_nonneg N) (unitInterval.nonneg t)
  have hxN : x ≤ (N : ℝ) := by
    calc x ≤ (N : ℝ) * 1 := mul_le_mul_of_nonneg_left (unitInterval.le_one t) (Nat.cast_nonneg N)
      _ = N := mul_one _
  set j : ℕ := ⌊x⌋₊
  have hjN : j ≤ N := by
    have : (j : ℝ) ≤ (N : ℝ) := (Nat.floor_le hx0).trans hxN
    exact_mod_cast this
  unfold stepIndexOf
  have hmin_eq : min j (N - 1) = k ↔ j = k := by
    constructor
    · intro h
      rcases lt_trichotomy j k with hjk | hjk | hjk
      · have : min j (N - 1) ≤ j := min_le_left _ _
        omega
      · exact hjk
      · have hkN : N - 1 ≤ k := by omega
        have : min j (N - 1) ≤ N - 1 := min_le_right _ _
        omega
    · intro h; subst h; exact min_eq_left (by omega)
  rw [hmin_eq]
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  constructor
  · intro hj
    have hfl := (Nat.floor_eq_iff hx0).mp hj
    constructor
    · rw [div_le_iff₀ hNpos]
      simpa [x, mul_comm] using hfl.1
    · rw [lt_div_iff₀ hNpos]
      simpa [x, mul_comm] using hfl.2
  · rintro ⟨h1, h2⟩
    apply (Nat.floor_eq_iff hx0).mpr
    have h1' : (k : ℝ) ≤ x := by
      rw [← mul_div_cancel₀ (k : ℝ) hNpos.ne']
      exact mul_le_mul_of_nonneg_left h1 hNpos.le
    have h2' : x < (k : ℝ) + 1 := by
      have h2'' : x < ((k + 1 : ℕ) : ℝ) := by
        have hm := mul_lt_mul_of_pos_left h2 hNpos
        rwa [mul_div_cancel₀ _ hNpos.ne'] at hm
      simpa using h2''
    exact ⟨h1', h2'⟩

private lemma stepIndexOf_eq_iff_last (N : ℕ) (t : I) :
    stepIndexOf N t = N - 1 ↔ (N - 1 : ℕ) ≤ ⌊(N : ℝ) * (t : ℝ)⌋₊ := by
  unfold stepIndexOf
  constructor
  · intro h
    have : min ⌊(N : ℝ) * (t : ℝ)⌋₊ (N - 1) ≤ ⌊(N : ℝ) * (t : ℝ)⌋₊ := min_le_left _ _
    omega
  · intro h
    exact min_eq_right h

private noncomputable def gridI (N : ℕ) (hN : 0 < N) (k : ℕ) (hk : k ≤ N) : I :=
  ⟨(k : ℝ) / (N : ℝ), by
    constructor
    · positivity
    · rw [div_le_one (Nat.cast_pos.mpr hN)]
      exact_mod_cast hk⟩

private lemma gridI_coe (N : ℕ) (hN : 0 < N) (k : ℕ) (hk : k ≤ N) :
    (gridI N hN k hk : ℝ) = (k : ℝ) / (N : ℝ) := rfl

private lemma mul_gridI (N : ℕ) (hN : 0 < N) (k : ℕ) (hk : k ≤ N) :
    (N : ℝ) * (gridI N hN k hk : ℝ) = (k : ℝ) := by
  rw [gridI_coe]
  field_simp [Nat.cast_ne_zero.mpr hN.ne']

private lemma levelSet_eq_Ico {N : ℕ} (hN : 0 < N) (t : I) {k : ℕ} (hk : k + 1 < N) :
    stepIndexOf N t = k ↔
      t ∈ Set.Ico (gridI N hN k (by omega)) (gridI N hN (k + 1) (by omega)) := by
  rw [stepIndexOf_eq_iff_lt hN t hk]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · exact h1
    · exact h2
  · rintro ⟨h1, h2⟩
    exact ⟨h1, h2⟩

private lemma levelSet_eq_Ici {N : ℕ} (hN : 0 < N) (t : I) :
    stepIndexOf N t = N - 1 ↔ t ∈ Set.Ici (gridI N hN (N - 1) (Nat.sub_le N 1)) := by
  rw [stepIndexOf_eq_iff_last N t]
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  constructor
  · intro h
    rw [Set.mem_Ici, ← Subtype.coe_le_coe, gridI_coe]
    rw [div_le_iff₀ hNpos]
    have hle : ((N - 1 : ℕ) : ℝ) ≤ ((⌊(N : ℝ) * (t : ℝ)⌋₊ : ℕ) : ℝ) := by
      exact_mod_cast h
    have hfloor : ((⌊(N : ℝ) * (t : ℝ)⌋₊ : ℕ) : ℝ) ≤ (N : ℝ) * (t : ℝ) :=
      Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) (unitInterval.nonneg t))
    have h' : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) * (t : ℝ) := hle.trans hfloor
    simpa [mul_comm] using h'
  · intro h
    rw [Set.mem_Ici, ← Subtype.coe_le_coe, gridI_coe, div_le_iff₀ hNpos] at h
    have h' : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) * (t : ℝ) := by simpa [mul_comm] using h
    exact (Nat.le_floor_iff (mul_nonneg (Nat.cast_nonneg N) (unitInterval.nonneg t))).mpr h'

private lemma volume_levelSet_stepIndex {N : ℕ} (hN : 0 < N) (k : Fin N) :
    volume {t : I | stepIndexOf N t = k.1} = ENNReal.ofReal ((N : ℝ)⁻¹) := by
  have hklt : k.1 < N := k.2
  by_cases hlast : k.1 + 1 < N
  · have hset : {t : I | stepIndexOf N t = k.1} =
        Set.Ico (gridI N hN k.1 (by omega)) (gridI N hN (k.1 + 1) (by omega)) := by
      ext t; exact levelSet_eq_Ico hN t hlast
    rw [hset, unitInterval.volume_Ico, gridI_coe, gridI_coe]
    congr 1
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have h1 : (k.1 : ℝ) + 1 = ((k.1 + 1 : ℕ) : ℝ) := by norm_num
    rw [← h1]
    field_simp [hNpos.ne']
    ring
  · have hkeq : k.1 = N - 1 := by omega
    have hset : {t : I | stepIndexOf N t = k.1} =
        Set.Ici (gridI N hN (N - 1) (Nat.sub_le N 1)) := by
      ext t
      rw [hkeq]
      exact levelSet_eq_Ici hN t
    rw [hset, unitInterval.volume_Ici, gridI_coe]
    congr 1
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hNcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub hN]
      norm_num
    rw [hNcast]
    field_simp [hNpos.ne']
    ring

private lemma sum_tent_stepIndex {N : ℕ} (hN : 0 < N) (t : I) :
    ∑ i ∈ Finset.range (N + 1), tent ((N : ℝ) * (t : ℝ) - (i : ℝ)) = 1 := by
  set k := stepIndexOf N t
  have hklt : k < N := stepIndexOf_lt N hN t
  set x : ℝ := (N : ℝ) * (t : ℝ)
  have hxk0 : (k : ℝ) ≤ x := stepIndexOf_cast_le N t
  have hxk1 : x ≤ (k : ℝ) + 1 := stepIndexOf_le_succ N hN t
  have hsub : ({k, k + 1} : Finset ℕ) ⊆ Finset.range (N + 1) := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> simp only [Finset.mem_range] <;> omega
  have hzero : ∀ i ∈ Finset.range (N + 1), i ∉ ({k, k + 1} : Finset ℕ) →
      tent (x - (i : ℝ)) = 0 := by
    intro i hi hmem
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
    obtain ⟨hik, hik1⟩ := hmem
    apply tent_eq_zero_of_one_le_abs
    by_cases hlt : i < k
    · have hle : (i : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hlt)
      have hx : (1 : ℝ) ≤ x - (i : ℝ) := by linarith
      rw [abs_of_nonneg (by linarith)]
      exact hx
    · have hgt : k + 1 < i := by omega
      have hle : (k : ℝ) + 2 ≤ (i : ℝ) := by exact_mod_cast hgt
      have hx : (1 : ℝ) ≤ (i : ℝ) - x := by linarith
      have hneg : x - (i : ℝ) ≤ -1 := by linarith
      rw [abs_of_nonpos (by linarith)]
      linarith
  rw [← Finset.sum_subset hsub hzero]
  rw [Finset.sum_pair (by omega)]
  have hy0 : 0 ≤ x - (k : ℝ) := by linarith
  have hy1 : x - (k : ℝ) ≤ 1 := by linarith
  have h1 : tent (x - (k : ℝ)) = 1 - (x - (k : ℝ)) :=
    tent_eq_one_sub_of_mem hy0 hy1
  have h2 : tent (x - ((k + 1 : ℕ) : ℝ)) = x - (k : ℝ) := by
    have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by norm_num
    rw [hcast]
    have := tent_eq_one_add_of_mem (x := x - (k : ℝ) - 1) (by linarith) (by linarith)
    ring_nf at this ⊢
    linarith
  rw [h1, h2]
  ring

private lemma tent_eq_zero_of_ne_stepIndexOf {N : ℕ} (hN : 0 < N) (t : I) {i : ℕ}
    (hik : i ≠ stepIndexOf N t) (hik1 : i ≠ stepIndexOf N t + 1) :
    tent ((N : ℝ) * (t : ℝ) - (i : ℝ)) = 0 := by
  set k := stepIndexOf N t
  set x : ℝ := (N : ℝ) * (t : ℝ)
  have hk0 : (k : ℝ) ≤ x := stepIndexOf_cast_le N t
  have hk1 : x ≤ (k : ℝ) + 1 := stepIndexOf_le_succ N hN t
  apply tent_eq_zero_of_one_le_abs
  by_cases hlt : i < k
  · have hle : (i : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hlt)
    have hx : (1 : ℝ) ≤ x - (i : ℝ) := by linarith
    rw [abs_of_nonneg (by linarith)]
    exact hx
  · have hgt : k + 1 < i := by omega
    have hle : (k : ℝ) + 2 ≤ (i : ℝ) := by exact_mod_cast hgt
    have hx : (1 : ℝ) ≤ (i : ℝ) - x := by linarith
    have hneg : x - (i : ℝ) ≤ -1 := by linarith
    rw [abs_of_nonpos (by linarith)]
    linarith

private lemma abs_weighted_sum_sub_le {ι : Type*} (s : Finset ι) (w a : ι → ℝ) {L B : ℝ}
    (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1)
    (h : ∀ i ∈ s, w i ≠ 0 → |a i - L| ≤ B) :
    |(∑ i ∈ s, w i * a i) - L| ≤ B := by
  have hsumL : (∑ i ∈ s, w i * L) = L := by rw [← Finset.sum_mul, hw1, one_mul]
  have hrewrite : (∑ i ∈ s, w i * a i) - L = ∑ i ∈ s, w i * (a i - L) := by
    calc
      (∑ i ∈ s, w i * a i) - L = (∑ i ∈ s, w i * a i) - ∑ i ∈ s, w i * L :=
        congrArg (fun x => (∑ i ∈ s, w i * a i) - x) hsumL.symm
      _ = ∑ i ∈ s, (w i * a i - w i * L) :=
        (Finset.sum_sub_distrib (s := s) (f := fun i => w i * a i)
          (g := fun i => w i * L)).symm
      _ = ∑ i ∈ s, w i * (a i - L) := by
        refine Finset.sum_congr rfl fun i _ => by ring
  rw [hrewrite]
  calc |∑ i ∈ s, w i * (a i - L)|
      ≤ ∑ i ∈ s, |w i * (a i - L)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, w i * B := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [abs_mul, abs_of_nonneg (hw0 i hi)]
        by_cases hwi : w i = 0
        · rw [hwi, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left (h i hi hwi) (hw0 i hi)
    _ = B := by rw [← Finset.sum_mul, hw1, one_mul]

private lemma abs_double_weighted_sum_sub_le {ι κ : Type*} (s : Finset ι) (r : Finset κ)
    (u : ι → ℝ) (v : κ → ℝ) (a : ι → κ → ℝ) {L B : ℝ}
    (hu0 : ∀ i ∈ s, 0 ≤ u i) (hv0 : ∀ j ∈ r, 0 ≤ v j)
    (hu1 : ∑ i ∈ s, u i = 1) (hv1 : ∑ j ∈ r, v j = 1)
    (h : ∀ i ∈ s, ∀ j ∈ r, u i ≠ 0 → v j ≠ 0 → |a i j - L| ≤ B) :
    |(∑ i ∈ s, ∑ j ∈ r, a i j * (u i * v j)) - L| ≤ B := by
  have hinner : ∀ i ∈ s, u i ≠ 0 → |(∑ j ∈ r, v j * a i j) - L| ≤ B := by
    intro i hi hui
    exact abs_weighted_sum_sub_le r v (fun j => a i j) hv0 hv1
      (fun j hj hvj => h i hi j hj hui hvj)
  have houter := abs_weighted_sum_sub_le s u (fun i => ∑ j ∈ r, v j * a i j)
    hu0 hu1 (fun i hi hui => hinner i hi hui)
  have hexpr : (∑ i ∈ s, ∑ j ∈ r, a i j * (u i * v j)) =
      ∑ i ∈ s, u i * ∑ j ∈ r, v j * a i j := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hexpr]
  exact houter

private lemma IncrementTree.mapDist_self (T : IncrementTree) (i : ℕ) : T.mapDist i i = 0 := by
  unfold mapDist
  exact SimpleGraph.dist_self

private lemma IncrementTree.mapDist_consecutive_le_three (T : IncrementTree) {i : ℕ}
    (hi : i + 1 ≤ 2 * T.numNodes) : T.mapDist i (i + 1) ≤ 3 := by
  have htab := IncrementTree.isDistanceTable T
  have hiN : i < 2 * T.numNodes := by omega
  have hstep := htab.label_step i hiN
  set ℓi : ℤ := (T.contourLabels 0).getD i 0
  set ℓj : ℤ := (T.contourLabels 0).getD (i + 1) 0
  set m : ℤ := min ℓi ℓj
  have hm : ∀ k, i ≤ k → k ≤ i + 1 → m ≤ (T.contourLabels 0).getD k 0 := by
    intro k hik hkj
    have hk : k = i ∨ k = i + 1 := by omega
    rcases hk with rfl | rfl
    · exact min_le_left _ _
    · exact min_le_right _ _
  have hdist := htab.dist_le i (i + 1) m (Nat.le_succ i) hi (Or.inl hm)
  have hmle : ℓi + ℓj - 2 * m ≤ 1 := by
    rcases le_total ℓi ℓj with hle | hle
    · have hmin : m = ℓi := min_eq_left hle
      rw [hmin]
      have h2 : ℓj - ℓi ≤ 1 := (abs_le.mp hstep).2
      omega
    · have hmin : m = ℓj := min_eq_right hle
      rw [hmin]
      have h1 : -1 ≤ ℓj - ℓi := (abs_le.mp hstep).1
      omega
  have hleZ : (T.mapDist i (i + 1) : ℤ) ≤ 3 := by omega
  exact_mod_cast hleZ

private lemma IncrementTree.mapDist_le_three_of_mem_pair (T : IncrementTree) {k : ℕ}
    (hk : k < 2 * T.numNodes) {a b : ℕ} (ha : a = k ∨ a = k + 1) (hb : b = k ∨ b = k + 1) :
    T.mapDist a b ≤ 3 := by
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · subst a; subst b
    rw [IncrementTree.mapDist_self]
    norm_num
  · subst a; subst b
    exact IncrementTree.mapDist_consecutive_le_three T (by omega)
  · subst a; subst b
    have hcomm : T.mapDist (k + 1) k = T.mapDist k (k + 1) := by
      unfold mapDist
      exact SimpleGraph.dist_comm
    rw [hcomm]
    exact IncrementTree.mapDist_consecutive_le_three T (by omega)
  · subst a; subst b
    rw [IncrementTree.mapDist_self]
    norm_num

private lemma IncrementTree.label_corner_abs_le_one (T : IncrementTree) {k : ℕ}
    (hk : k < 2 * T.numNodes) {a b : ℕ} (ha : a = k ∨ a = k + 1) (hb : b = k ∨ b = k + 1) :
    |((T.contourLabels 0).getD a 0 : ℝ) - ((T.contourLabels 0).getD b 0 : ℝ)| ≤ 1 := by
  have htab := IncrementTree.isDistanceTable T
  have hstep := htab.label_step k hk
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · subst a; subst b; simp
  · subst a; subst b
    have h : |(T.contourLabels 0).getD k 0 - (T.contourLabels 0).getD (k + 1) 0| ≤ 1 := by
      simpa [abs_sub_comm] using hstep
    exact_mod_cast h
  · subst a; subst b
    have h : |(T.contourLabels 0).getD (k + 1) 0 - (T.contourLabels 0).getD k 0| ≤ 1 := hstep
    exact_mod_cast h
  · subst a; subst b; simp

private lemma IncrementTree.scaledLabels_step_approx {n : ℕ} (T : IncrementTreeWithEdges n)
    (hn : 1 ≤ n) (w : ℕ → T.1.plane.Vertex)
    (hw : ∀ k < 2 * n,
      w k = cornerVertex T.1.plane k ∨ w k = cornerVertex T.1.plane (k + 1))
    (s : I) :
    |T.scaledLabels s -
      distanceScale n * (T.1.vertexLabel (w (stepIndexOf (2 * n) s)) : ℝ)| ≤
        distanceScale n := by
  classical
  set N := 2 * n
  have hN : 0 < N := by omega
  set k := stepIndexOf N s
  have hklt : k < N := stepIndexOf_lt N hN s
  have hkN : k < 2 * T.1.numNodes := by simpa [N, T.2] using hklt
  have hwcase := hw k (by simpa [N, T.2] using hklt)
  set wi := if w k = cornerVertex T.1.plane k then k else k + 1
  have hwi : w k = cornerVertex T.1.plane wi := by
    dsimp only [wi]
    split_ifs with h
    · exact h
    · exact hwcase.resolve_left h
  have hwi_mem : wi = k ∨ wi = k + 1 := by
    dsimp only [wi]
    split_ifs <;> simp
  have hlab_w : T.1.vertexLabel (w k) = (T.1.contourLabels 0).getD wi 0 := by
    rw [hwi]
    exact IncrementTree.vertexLabel_cornerVertex T.1 wi
  have hscaled : T.scaledLabels s = distanceScale n *
      (∑ i ∈ Finset.range (N + 1),
        tent ((N : ℝ) * (s : ℝ) - (i : ℝ)) *
          ((T.1.contourLabels 0).getD i 0 : ℝ)) := by
    rw [IncrementTreeWithEdges.scaledLabels, ContinuousMap.smul_apply, smul_eq_mul]
    congr 1
    change (∑ i ∈ Finset.range (N + 1),
      ((T.1.contourLabels 0).getD i 0 : ℝ) * tent ((N : ℝ) * (s : ℝ) - (i : ℝ))) = _
    exact Finset.sum_congr rfl fun i _ => by ring
  set u : ℕ → ℝ := fun i => tent ((N : ℝ) * (s : ℝ) - (i : ℝ))
  have hu0 : ∀ i ∈ Finset.range (N + 1), 0 ≤ u i := fun i _ => tent_nonneg _
  have hu1 : ∑ i ∈ Finset.range (N + 1), u i = 1 := sum_tent_stepIndex hN s
  have hbound : |(∑ i ∈ Finset.range (N + 1),
      u i * ((T.1.contourLabels 0).getD i 0 : ℝ)) -
        ((T.1.contourLabels 0).getD wi 0 : ℝ)| ≤ 1 := by
    refine abs_weighted_sum_sub_le (Finset.range (N + 1)) u
      (fun i => ((T.1.contourLabels 0).getD i 0 : ℝ)) hu0 hu1 ?_
    intro i hi hui
    have hnotzero : tent ((N : ℝ) * (s : ℝ) - (i : ℝ)) ≠ 0 := hui
    have hik : i = k ∨ i = k + 1 := by
      by_contra hcases
      have hik1 : i ≠ k := fun h => hcases (Or.inl h)
      have hik2 : i ≠ k + 1 := fun h => hcases (Or.inr h)
      exact hnotzero (tent_eq_zero_of_ne_stepIndexOf hN s hik1 hik2)
    exact IncrementTree.label_corner_abs_le_one T.1 hkN hik hwi_mem
  rw [hscaled, hlab_w]
  have hbound' : |(∑ i ∈ Finset.range (N + 1),
      tent ((N : ℝ) * (s : ℝ) - (i : ℝ)) *
        ((T.1.contourLabels 0).getD i 0 : ℝ)) -
        ((T.1.contourLabels 0).getD wi 0 : ℝ)| ≤ 1 := by
    simpa [u] using hbound
  have hc0 : 0 ≤ distanceScale n := by
    unfold distanceScale
    exact Real.rpow_nonneg (div_nonneg (by norm_num) (by positivity)) _
  have hcalc : |distanceScale n *
      (∑ i ∈ Finset.range (N + 1),
        tent ((N : ℝ) * (s : ℝ) - (i : ℝ)) *
          ((T.1.contourLabels 0).getD i 0 : ℝ)) -
        distanceScale n * ((T.1.contourLabels 0).getD wi 0 : ℝ)|
      = distanceScale n * |(∑ i ∈ Finset.range (N + 1),
          tent ((N : ℝ) * (s : ℝ) - (i : ℝ)) *
            ((T.1.contourLabels 0).getD i 0 : ℝ)) -
          ((T.1.contourLabels 0).getD wi 0 : ℝ)| := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hc0]
  rw [hcalc]
  calc distanceScale n * |(∑ i ∈ Finset.range (N + 1),
          tent ((N : ℝ) * (s : ℝ) - (i : ℝ)) *
            ((T.1.contourLabels 0).getD i 0 : ℝ)) -
          ((T.1.contourLabels 0).getD wi 0 : ℝ)|
      ≤ distanceScale n * 1 := mul_le_mul_of_nonneg_left hbound' hc0
    _ = distanceScale n := mul_one _

private lemma IncrementTree.scaledDist_step_approx {n : ℕ} (T : IncrementTreeWithEdges n)
    (hn : 1 ≤ n) (w : ℕ → T.1.plane.Vertex)
    (hw : ∀ k < 2 * n,
      w k = cornerVertex T.1.plane k ∨ w k = cornerVertex T.1.plane (k + 1))
    (s t : I) :
    |T.scaledDist (s, t) -
      distanceScale n * ((cornerGraph T.1.plane T.1.vertexLabel).dist
        (some (w (stepIndexOf (2 * n) s))) (some (w (stepIndexOf (2 * n) t))) : ℝ)| ≤
      6 * distanceScale n := by
  classical
  set N := 2 * n
  have hN : 0 < N := by omega
  set c := distanceScale n
  set ks := stepIndexOf N s
  set kt := stepIndexOf N t
  have hksN : ks < N := stepIndexOf_lt N hN s
  have hktN : kt < N := stepIndexOf_lt N hN t
  have hksV : ks < 2 * T.1.numNodes := by simpa [N, T.2] using hksN
  have hktV : kt < 2 * T.1.numNodes := by simpa [N, T.2] using hktN
  have hws_case := hw ks (by simpa [N, T.2] using hksN)
  have hwt_case := hw kt (by simpa [N, T.2] using hktN)
  let wsIdx : ℕ := if w ks = cornerVertex T.1.plane ks then ks else ks + 1
  let wtIdx : ℕ := if w kt = cornerVertex T.1.plane kt then kt else kt + 1
  have hws : w ks = cornerVertex T.1.plane wsIdx := by
    dsimp only [wsIdx]
    split_ifs with h
    · exact h
    · exact hws_case.resolve_left h
  have hwt : w kt = cornerVertex T.1.plane wtIdx := by
    dsimp only [wtIdx]
    split_ifs with h
    · exact h
    · exact hwt_case.resolve_left h
  have hws_mem : wsIdx = ks ∨ wsIdx = ks + 1 := by
    dsimp only [wsIdx]; split_ifs <;> simp
  have hwt_mem : wtIdx = kt ∨ wtIdx = kt + 1 := by
    dsimp only [wtIdx]; split_ifs <;> simp
  have hdist_w : (cornerGraph T.1.plane T.1.vertexLabel).dist
      (some (w ks)) (some (w kt)) = T.1.mapDist wsIdx wtIdx := by
    unfold IncrementTree.mapDist
    rw [hws, hwt]
  set u : ℕ → ℝ := fun i => tent ((N : ℝ) * (s : ℝ) - (i : ℝ))
  set v : ℕ → ℝ := fun j => tent ((N : ℝ) * (t : ℝ) - (j : ℝ))
  set a : ℕ → ℕ → ℝ := fun i j => (T.1.mapDist i j : ℝ)
  have hscaled : T.scaledDist (s, t) =
      c * (∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
        a i j * (u i * v j)) := by
    rw [IncrementTreeWithEdges.scaledDist, ContinuousMap.smul_apply, smul_eq_mul]
    rfl
  have hu0 : ∀ i ∈ Finset.range (N + 1), 0 ≤ u i := fun i _ => tent_nonneg _
  have hv0 : ∀ j ∈ Finset.range (N + 1), 0 ≤ v j := fun j _ => tent_nonneg _
  have hu1 : ∑ i ∈ Finset.range (N + 1), u i = 1 := sum_tent_stepIndex hN s
  have hv1 : ∑ j ∈ Finset.range (N + 1), v j = 1 := sum_tent_stepIndex hN t
  have htab := IncrementTree.isDistanceTable T.1
  have hbound : |(∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
      a i j * (u i * v j)) - a wsIdx wtIdx| ≤ 6 := by
    refine abs_double_weighted_sum_sub_le (Finset.range (N + 1)) (Finset.range (N + 1))
      u v a hu0 hv0 hu1 hv1 ?_
    intro i hi j hj hui hvj
    have hi_mem : i = ks ∨ i = ks + 1 := by
      by_contra hcases
      have h1 : i ≠ ks := fun h => hcases (Or.inl h)
      have h2 : i ≠ ks + 1 := fun h => hcases (Or.inr h)
      exact hui (tent_eq_zero_of_ne_stepIndexOf hN s h1 h2)
    have hj_mem : j = kt ∨ j = kt + 1 := by
      by_contra hcases
      have h1 : j ≠ kt := fun h => hcases (Or.inl h)
      have h2 : j ≠ kt + 1 := fun h => hcases (Or.inr h)
      exact hvj (tent_eq_zero_of_ne_stepIndexOf hN t h1 h2)
    have hi_ws : T.1.mapDist i wsIdx ≤ 3 :=
      IncrementTree.mapDist_le_three_of_mem_pair T.1 hksV hi_mem hws_mem
    have hwt_j : T.1.mapDist wtIdx j ≤ 3 :=
      IncrementTree.mapDist_le_three_of_mem_pair T.1 hktV hwt_mem hj_mem
    have h1nat : T.1.mapDist i j ≤ T.1.mapDist wsIdx wtIdx + 6 := by
      have h1 := htab.dist_triangle i wsIdx j
      have h2 := htab.dist_triangle wsIdx wtIdx j
      omega
    have h2nat : T.1.mapDist wsIdx wtIdx ≤ T.1.mapDist i j + 6 := by
      have h1 := htab.dist_triangle wsIdx i wtIdx
      have h2 := htab.dist_triangle i j wtIdx
      have h3 : T.1.mapDist wsIdx i ≤ 3 :=
        IncrementTree.mapDist_le_three_of_mem_pair T.1 hksV hws_mem hi_mem
      have h4 : T.1.mapDist j wtIdx ≤ 3 :=
        IncrementTree.mapDist_le_three_of_mem_pair T.1 hktV hj_mem hwt_mem
      omega
    have h1R : (T.1.mapDist i j : ℝ) ≤ (T.1.mapDist wsIdx wtIdx : ℝ) + 6 := by
      exact_mod_cast h1nat
    have h2R : (T.1.mapDist wsIdx wtIdx : ℝ) ≤ (T.1.mapDist i j : ℝ) + 6 := by
      exact_mod_cast h2nat
    dsimp only [a]
    rw [abs_sub_le_iff]
    constructor <;> linarith
  have hdist_graph : distanceScale n * ((cornerGraph T.1.plane T.1.vertexLabel).dist
      (some (w ks)) (some (w kt)) : ℝ) = c * a wsIdx wtIdx := by
    rw [hdist_w]
  rw [hscaled, hdist_graph]
  have hc0 : 0 ≤ c := by
    unfold c distanceScale
    exact Real.rpow_nonneg (div_nonneg (by norm_num) (by positivity)) _
  have hcalc : |c * (∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
      a i j * (u i * v j)) - c * a wsIdx wtIdx|
      = c * |(∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
          a i j * (u i * v j)) - a wsIdx wtIdx| := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hc0]
  rw [hcalc]
  calc c * |(∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
          a i j * (u i * v j)) - a wsIdx wtIdx|
      ≤ c * 6 := mul_le_mul_of_nonneg_left hbound hc0
    _ = 6 * c := by ring

private lemma IncrementTree.exists_cornerVertex_le (T : IncrementTree) (u : T.plane.Vertex) :
    ∃ i ≤ 2 * T.numNodes, cornerVertex T.plane i = u := by
  have hmem : u.1 ∈ T.plane.vertexContour :=
    (BGW.PlaneTree.mem_vertexContour_iff T.plane u.1).mpr u.2
  obtain ⟨i, hi, hcont⟩ := List.getElem_of_mem hmem
  have hlen : T.plane.vertexContour.length = 2 * T.numNodes + 1 := by
    rw [BGW.PlaneTree.length_vertexContour, IncrementTree.size_plane]
    omega
  have hiN : i ≤ 2 * T.numNodes := by omega
  refine ⟨i, hiN, ?_⟩
  apply Subtype.ext
  change T.plane.vertexContour.getD i [] = u.1
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, hcont]
  simp

private lemma IncrementTree.scaledLabels_iInf_eq_min {n : ℕ} (T : IncrementTreeWithEdges n)
    (hn : 1 ≤ n) {wmin : T.1.plane.Vertex}
    (hwmin : ∀ x, T.1.vertexLabel wmin ≤ T.1.vertexLabel x) :
    (⨅ r : I, T.scaledLabels r) =
      distanceScale n * (T.1.vertexLabel wmin : ℝ) := by
  classical
  set N := 2 * n
  have hN : 0 < N := by omega
  set c := distanceScale n
  have hc0 : 0 ≤ c := by
    unfold c distanceScale
    exact Real.rpow_nonneg (div_nonneg (by norm_num) (by positivity)) _
  have hbound_each : ∀ r : I, c * (T.1.vertexLabel wmin : ℝ) ≤ T.scaledLabels r := by
    intro r
    have hscaled : T.scaledLabels r = c *
        (∑ i ∈ Finset.range (N + 1),
          tent ((N : ℝ) * (r : ℝ) - (i : ℝ)) *
            ((T.1.contourLabels 0).getD i 0 : ℝ)) := by
      rw [IncrementTreeWithEdges.scaledLabels, ContinuousMap.smul_apply, smul_eq_mul]
      congr 1
      change (∑ i ∈ Finset.range (N + 1),
        ((T.1.contourLabels 0).getD i 0 : ℝ) * tent ((N : ℝ) * (r : ℝ) - (i : ℝ))) = _
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hscaled]
    refine mul_le_mul_of_nonneg_left ?_ hc0
    set u : ℕ → ℝ := fun i => tent ((N : ℝ) * (r : ℝ) - (i : ℝ))
    have hu0 : ∀ i ∈ Finset.range (N + 1), 0 ≤ u i := fun i _ => tent_nonneg _
    have hu1 : ∑ i ∈ Finset.range (N + 1), u i = 1 := sum_tent_stepIndex hN r
    have hsum_min : ∑ i ∈ Finset.range (N + 1), u i * (T.1.vertexLabel wmin : ℝ) =
        (T.1.vertexLabel wmin : ℝ) := by
      rw [← Finset.sum_mul, hu1, one_mul]
    rw [← hsum_min]
    refine Finset.sum_le_sum fun i hi => ?_
    have hli : (T.1.vertexLabel wmin : ℝ) ≤
        ((T.1.contourLabels 0).getD i 0 : ℝ) := by
      have h1 := hwmin (cornerVertex T.1.plane i)
      rw [IncrementTree.vertexLabel_cornerVertex] at h1
      exact_mod_cast h1
    exact mul_le_mul_of_nonneg_left hli (hu0 i hi)
  have hlow : c * (T.1.vertexLabel wmin : ℝ) ≤ ⨅ r : I, T.scaledLabels r :=
    le_ciInf hbound_each
  have hup : (⨅ r : I, T.scaledLabels r) ≤ c * (T.1.vertexLabel wmin : ℝ) := by
    obtain ⟨i, hiNold, hcorner⟩ := IncrementTree.exists_cornerVertex_le T.1 wmin
    have hiN : i ≤ N := by simpa [N, T.2] using hiNold
    let s := gridI N hN i hiN
    have hgrid : (N : ℝ) * (s : ℝ) = (i : ℝ) := mul_gridI N hN i hiN
    have hbdd : BddBelow (Set.range T.scaledLabels) :=
      ⟨c * (T.1.vertexLabel wmin : ℝ), by
        rintro _ ⟨r, rfl⟩
        exact hbound_each r⟩
    have hlab : (T.1.contourLabels 0).getD i 0 = T.1.vertexLabel wmin := by
      rw [← IncrementTree.vertexLabel_cornerVertex T.1 i, hcorner]
    have hval : T.scaledLabels s = c * (T.1.vertexLabel wmin : ℝ) := by
      rw [IncrementTreeWithEdges.scaledLabels, ContinuousMap.smul_apply, smul_eq_mul]
      congr 1
      change interpolate N (fun i => ((T.1.contourLabels 0).getD i 0 : ℝ)) s = _
      rw [interpolate_apply_of_eq (fun i => ((T.1.contourLabels 0).getD i 0 : ℝ)) hiN hgrid]
      exact_mod_cast hlab
    calc (⨅ r : I, T.scaledLabels r) ≤ T.scaledLabels s := ciInf_le hbdd s
      _ = c * (T.1.vertexLabel wmin : ℝ) := hval
  exact le_antisymm hup hlow

private lemma IncrementTree.scaledLabels_step_min_approx {n : ℕ} (T : IncrementTreeWithEdges n)
    (hn : 1 ≤ n) (w : ℕ → T.1.plane.Vertex)
    (hw : ∀ k < 2 * n,
      w k = cornerVertex T.1.plane k ∨ w k = cornerVertex T.1.plane (k + 1))
    {wmin : T.1.plane.Vertex} (hwmin : ∀ x, T.1.vertexLabel wmin ≤ T.1.vertexLabel x)
    (s : I) :
    |(T.scaledLabels s - ⨅ r : I, T.scaledLabels r) -
      distanceScale n * ((cornerGraph T.1.plane T.1.vertexLabel).dist
        (some (w (stepIndexOf (2 * n) s))) none : ℝ)| ≤
      2 * distanceScale n := by
  classical
  set N := 2 * n
  have hN : 0 < N := by omega
  set c := distanceScale n
  have hc0 : 0 ≤ c := by
    unfold c distanceScale
    exact Real.rpow_nonneg (div_nonneg (by norm_num) (by positivity)) _
  have hlabel := IncrementTree.scaledLabels_step_approx T hn w hw s
  have hmin := IncrementTree.scaledLabels_iInf_eq_min T hn hwmin
  have hG : IsCornerGraph T.1.vertexLabel (cornerGraph T.1.plane T.1.vertexLabel) :=
    isCornerGraph_cornerGraph T.1.plane T.1.vertexLabel
  have hℓ : ∀ (u : List ℕ) (i : ℕ) (h : T.1.plane.IsVertex (u ++ [i])),
      |T.1.vertexLabel ⟨u ++ [i], h⟩ - T.1.vertexLabel ⟨u, h.prefix⟩| ≤ 1 := by
    intro u i h
    simpa [IncrementTree.vertexLabel] using IncrementTree.abs_labelAt_sub_le T.1 0 u i h
  have ht : 1 < T.1.plane.size := by
    rw [IncrementTree.size_plane, T.2]
    omega
  have hdn : ((cornerGraph T.1.plane T.1.vertexLabel).dist
      (some (w (stepIndexOf N s))) none : ℤ) =
        T.1.vertexLabel (w (stepIndexOf N s)) - T.1.vertexLabel wmin + 1 :=
    hG.dist_none hℓ ht hwmin (w (stepIndexOf N s))
  have hdnR : ((cornerGraph T.1.plane T.1.vertexLabel).dist
      (some (w (stepIndexOf N s))) none : ℝ) =
        (T.1.vertexLabel (w (stepIndexOf N s)) : ℝ) -
          (T.1.vertexLabel wmin : ℝ) + 1 := by
    exact_mod_cast hdn
  have hrewrite : (T.scaledLabels s - ⨅ r : I, T.scaledLabels r) -
      c * ((cornerGraph T.1.plane T.1.vertexLabel).dist
        (some (w (stepIndexOf N s))) none : ℝ) =
        (T.scaledLabels s - c * (T.1.vertexLabel (w (stepIndexOf N s)) : ℝ)) - c := by
    rw [hmin, hdnR]
    ring
  rw [hrewrite]
  calc |(T.scaledLabels s - c * (T.1.vertexLabel (w (stepIndexOf N s)) : ℝ)) - c|
      ≤ |T.scaledLabels s - c * (T.1.vertexLabel (w (stepIndexOf N s)) : ℝ)| + |c| :=
        abs_sub _ _
    _ ≤ c + c := by
        rw [abs_of_nonneg hc0]
        linarith [hlabel]
    _ = 2 * c := by ring

private noncomputable def stepIndexFin (N : ℕ) (hN : 0 < N) (t : I) : Fin N :=
  ⟨stepIndexOf N t, stepIndexOf_lt N hN t⟩

private noncomputable def stepSet (N : ℕ) (k : Fin N) : Set I :=
  {t : I | stepIndexOf N t = k.1}

private lemma measurableSet_stepSet {N : ℕ} (hN : 0 < N) (k : Fin N) :
    MeasurableSet (stepSet N k) := by
  by_cases hlast : k.1 + 1 < N
  · have hset : stepSet N k =
        Set.Ico (gridI N hN k.1 (by omega)) (gridI N hN (k.1 + 1) (by omega)) := by
      ext t
      exact levelSet_eq_Ico hN t hlast
    rw [hset]
    exact measurableSet_Ico
  · have hkeq : k.1 = N - 1 := by omega
    have hset : stepSet N k = Set.Ici (gridI N hN (N - 1) (Nat.sub_le N 1)) := by
      ext t
      have hk : k = ⟨N - 1, by omega⟩ := Fin.ext hkeq
      rw [hk]
      exact levelSet_eq_Ici hN t
    rw [hset]
    exact measurableSet_Ici

private lemma volumeReal_stepBox {N : ℕ} (hN : 0 < N) (q : ℕ) (k : Fin q → Fin N) :
    volume.real (Set.univ.pi fun i => stepSet N (k i)) = ((N : ℝ)⁻¹) ^ q := by
  rw [Measure.real_def, volume_pi_pi]
  have hprod : ∏ i : Fin q, volume (stepSet N (k i)) =
      ∏ _i : Fin q, ENNReal.ofReal ((N : ℝ)⁻¹) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    exact volume_levelSet_stepIndex hN (k i)
  rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)]

private lemma integral_stepIndex_pi {N : ℕ} (hN : 0 < N) (q : ℕ)
    (G : (Fin q → Fin N) → ℝ) :
    ∫ t : Fin q → I, G (fun i => stepIndexFin N hN (t i)) ∂volume =
      ((N : ℝ)⁻¹) ^ q * ∑ k : Fin q → Fin N, G k := by
  classical
  let box : (Fin q → Fin N) → Set (Fin q → I) :=
    fun k => Set.univ.pi fun i => stepSet N (k i)
  have hboxmeas : ∀ k, MeasurableSet (box k) := by
    intro k
    exact MeasurableSet.univ_pi fun i => measurableSet_stepSet hN (k i)
  have hboxvol : ∀ k, volume.real (box k) = ((N : ℝ)⁻¹) ^ q := by
    intro k
    exact volumeReal_stepBox hN q k
  have hpoint : ∀ t : Fin q → I, G (fun i => stepIndexFin N hN (t i)) =
      ∑ k : Fin q → Fin N, (box k).indicator (fun _ => G k) t := by
    intro t
    let k0 : Fin q → Fin N := fun i => ⟨stepIndexOf N (t i), stepIndexOf_lt N hN (t i)⟩
    have ht0 : t ∈ box k0 := by
      rw [Set.mem_univ_pi]
      intro i
      rfl
    rw [Finset.sum_eq_single k0]
    · simp only [Set.indicator_of_mem ht0]
      rfl
    · intro k _ hkne
      have hnot : t ∉ box k := by
        intro ht
        rw [Set.mem_univ_pi] at ht
        apply hkne
        funext i
        exact Fin.ext (ht i).symm
      simp only [Set.indicator_of_notMem hnot]
    · intro hnot
      exact (hnot (Finset.mem_univ k0)).elim
  calc
    ∫ t : Fin q → I, G (fun i => stepIndexFin N hN (t i)) ∂volume
        = ∫ t : Fin q → I, ∑ k : Fin q → Fin N,
            (box k).indicator (fun _ => G k) t ∂volume := by
          simp_rw [hpoint]
    _ = ∑ k : Fin q → Fin N,
          ∫ t : Fin q → I, (box k).indicator (fun _ => G k) t ∂volume := by
          rw [integral_finsetSum]
          intro k _
          exact (integrable_const (G k)).indicator (hboxmeas k)
    _ = ∑ k : Fin q → Fin N, volume.real (box k) * G k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [integral_indicator_const (G k) (hboxmeas k), smul_eq_mul]
    _ = ∑ k : Fin q → Fin N, ((N : ℝ)⁻¹) ^ q * G k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hboxvol k]
    _ = ((N : ℝ)⁻¹) ^ q * ∑ k : Fin q → Fin N, G k := by
          rw [Finset.mul_sum]

private lemma IncrementTree.stepVertex_sum_real (T : IncrementTree) (w : ℕ → T.plane.Vertex)
    (hwsum : ∀ g : T.plane.Vertex → ℝ≥0∞,
      ∑ k ∈ Finset.range (2 * T.numNodes), g (w k) +
          2 * g (cornerVertex T.plane 0) = 2 * ∑' v, g v)
    (h : T.plane.Vertex → ℝ) (hh : ∀ v, 0 ≤ h v) :
    ∑ k ∈ Finset.range (2 * T.numNodes), h (w k) +
        2 * h (cornerVertex T.plane 0) = 2 * ∑ v, h v := by
  classical
  let L : ℝ := ∑ k ∈ Finset.range (2 * T.numNodes), h (w k) +
    2 * h (cornerVertex T.plane 0)
  let R : ℝ := 2 * ∑ v, h v
  have hL0 : 0 ≤ L := by
    dsimp only [L]
    refine add_nonneg (Finset.sum_nonneg fun k _ => hh (w k)) ?_
    exact mul_nonneg (by norm_num) (hh _)
  have hR0 : 0 ≤ R := by
    dsimp only [R]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun v _ => hh v)
  have hENN := hwsum (fun v => ENNReal.ofReal (h v))
  have hsum_ofReal : (∑ k ∈ Finset.range (2 * T.numNodes),
      ENNReal.ofReal (h (w k))) =
      ENNReal.ofReal (∑ k ∈ Finset.range (2 * T.numNodes), h (w k)) :=
    (ENNReal.ofReal_sum_of_nonneg (fun k _ => hh (w k))).symm
  have h2 : (2 : ℝ≥0∞) * ENNReal.ofReal (h (cornerVertex T.plane 0)) =
      ENNReal.ofReal (2 * h (cornerVertex T.plane 0)) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) by norm_num]
    exact (ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)).symm
  have hLENN : (∑ k ∈ Finset.range (2 * T.numNodes),
      ENNReal.ofReal (h (w k))) +
      2 * ENNReal.ofReal (h (cornerVertex T.plane 0)) = ENNReal.ofReal L := by
    rw [hsum_ofReal, h2]
    dsimp only [L]
    rw [ENNReal.ofReal_add
      (Finset.sum_nonneg fun k _ => hh (w k))
      (mul_nonneg (by norm_num) (hh _))]
  have htsum : (∑' v : T.plane.Vertex, ENNReal.ofReal (h v)) =
      ENNReal.ofReal (∑ v, h v) := by
    rw [tsum_fintype]
    exact (ENNReal.ofReal_sum_of_nonneg (fun v _ => hh v)).symm
  have hRENN : 2 * (∑' v : T.plane.Vertex, ENNReal.ofReal (h v)) =
      ENNReal.ofReal R := by
    rw [htsum]
    dsimp only [R]
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) by norm_num]
    exact (ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)).symm
  rw [hLENN, hRENN] at hENN
  exact (ENNReal.ofReal_eq_ofReal_iff hL0 hR0).mp hENN

private lemma sum_step_le_two_one {n : ℕ} (T : IncrementTreeWithEdges n)
    (w : ℕ → T.1.plane.Vertex)
    (hwsum : ∀ g : T.1.plane.Vertex → ℝ≥0∞,
      ∑ k ∈ Finset.range (2 * n), g (w k) +
          2 * g (cornerVertex T.1.plane 0) = 2 * ∑' v, g v)
    (G : Option T.1.plane.Vertex → ℝ) (hG0 : ∀ v, 0 ≤ G v) :
    ∑ k : Fin (2 * n), G (some (w k.val)) ≤
      2 * ∑ v : Option T.1.plane.Vertex, G v := by
  classical
  let H : T.1.plane.Vertex → ℝ := fun u => G (some u)
  have hH : ∀ u, 0 ≤ H u := fun u => hG0 (some u)
  have hreal : ∑ k ∈ Finset.range (2 * n), H (w k) +
      2 * H (cornerVertex T.1.plane 0) = 2 * ∑ u : T.1.plane.Vertex, H u := by
    have h := IncrementTree.stepVertex_sum_real T.1 w (by simpa [T.2] using hwsum) H hH
    simpa [H, T.2] using h
  have hsum_eq : ∑ k : Fin (2 * n), G (some (w k.val)) =
      ∑ k ∈ Finset.range (2 * n), H (w k) := by
    simpa [H] using (Fin.sum_univ_eq_sum_range (fun k => G (some (w k))) (2 * n))
  rw [hsum_eq]
  have hle1 : ∑ k ∈ Finset.range (2 * n), H (w k) ≤
      2 * ∑ u : T.1.plane.Vertex, H u := by
    have hpos := hH (cornerVertex T.1.plane 0)
    linarith
  have hle2 : ∑ u : T.1.plane.Vertex, H u ≤
      ∑ v : Option T.1.plane.Vertex, G v := by
    rw [Fintype.sum_option]
    have hnone := hG0 none
    change ∑ u : T.1.plane.Vertex, G (some u) ≤ G none + ∑ u, G (some u)
    linarith
  exact hle1.trans (mul_le_mul_of_nonneg_left hle2 (by norm_num))

private lemma sum_step_le_two_pow {n : ℕ} (T : IncrementTreeWithEdges n)
    (w : ℕ → T.1.plane.Vertex)
    (hwsum : ∀ g : T.1.plane.Vertex → ℝ≥0∞,
      ∑ k ∈ Finset.range (2 * n), g (w k) +
          2 * g (cornerVertex T.1.plane 0) = 2 * ∑' v, g v)
    (q : ℕ) (H : (Fin q → Option T.1.plane.Vertex) → ℝ)
    (hH0 : ∀ x, 0 ≤ H x) :
    ∑ k : Fin q → Fin (2 * n), H (fun i => some (w (k i).val)) ≤
      2 ^ q * ∑ x : Fin q → Option T.1.plane.Vertex, H x := by
  classical
  induction q with
  | zero =>
      rw [Fintype.sum_subsingleton _ (fun i : Fin 0 => i.elim0)]
      rw [Fintype.sum_subsingleton _ (fun i : Fin 0 => i.elim0)]
      have hfun : (fun i : Fin 0 =>
          some (w (((fun i : Fin 0 => i.elim0) : Fin 0 → Fin (2 * n)) i).val)) =
          (fun i : Fin 0 => i.elim0) := by
        funext i
        exact i.elim0
      rw [hfun]
      simp only [pow_zero, one_mul]
      exact le_rfl
  | succ q ih =>
      let eN : Fin (2 * n) × (Fin q → Fin (2 * n)) ≃ (Fin (q + 1) → Fin (2 * n)) :=
        Fin.consEquiv (fun _ : Fin (q + 1) => Fin (2 * n))
      let eV : Option T.1.plane.Vertex × (Fin q → Option T.1.plane.Vertex) ≃
          (Fin (q + 1) → Option T.1.plane.Vertex) :=
        Fin.consEquiv (fun _ : Fin (q + 1) => Option T.1.plane.Vertex)
      let F : (Fin (q + 1) → Fin (2 * n)) → ℝ := fun k =>
        H (fun i => some (w (k i).val))
      have hL : ∑ k : Fin (q + 1) → Fin (2 * n), F k =
          ∑ k0 : Fin (2 * n), ∑ k' : Fin q → Fin (2 * n),
            H (fun i => some (w ((Fin.cons k0 k' : Fin (q + 1) → Fin (2 * n)) i).val)) := by
        rw [← eN.sum_comp F]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun k0 _ => Finset.sum_congr rfl fun k' _ => ?_
        dsimp only [F, eN]
        rfl
      have hstep1 : ∀ k0 : Fin (2 * n),
          ∑ k' : Fin q → Fin (2 * n),
            H (fun i => some (w ((Fin.cons k0 k' : Fin (q + 1) → Fin (2 * n)) i).val)) ≤
          2 ^ q * ∑ x' : Fin q → Option T.1.plane.Vertex,
            H (Fin.cons (some (w k0.val)) x') := by
        intro k0
        let H' : (Fin q → Option T.1.plane.Vertex) → ℝ :=
          fun x' => H (Fin.cons (some (w k0.val)) x')
        have hH' : ∀ x', 0 ≤ H' x' := fun x' => hH0 _
        have hih := ih H' hH'
        refine le_trans ?_ hih
        refine Finset.sum_le_sum fun k' _ => ?_
        dsimp only [H']
        have hfun : (fun i : Fin (q + 1) =>
            some (w ((Fin.cons k0 k' : Fin (q + 1) → Fin (2 * n)) i).val)) =
            Fin.cons (some (w k0.val)) (fun i => some (w (k' i).val)) := by
          funext i
          refine Fin.cases ?_ ?_ i
          · simp
          · intro j
            simp
        rw [hfun]
      have hstep2 : ∑ k0 : Fin (2 * n),
          ∑ k' : Fin q → Fin (2 * n),
            H (fun i => some (w ((Fin.cons k0 k' : Fin (q + 1) → Fin (2 * n)) i).val)) ≤
          2 ^ q * ∑ k0 : Fin (2 * n),
            ∑ x' : Fin q → Option T.1.plane.Vertex,
              H (Fin.cons (some (w k0.val)) x') := by
        calc
          ∑ k0 : Fin (2 * n), ∑ k' : Fin q → Fin (2 * n),
              H (fun i => some (w ((Fin.cons k0 k' : Fin (q + 1) → Fin (2 * n)) i).val))
              ≤ ∑ k0 : Fin (2 * n), 2 ^ q *
                  ∑ x' : Fin q → Option T.1.plane.Vertex,
                    H (Fin.cons (some (w k0.val)) x') :=
                Finset.sum_le_sum fun k0 _ => hstep1 k0
          _ = 2 ^ q * ∑ k0 : Fin (2 * n),
                ∑ x' : Fin q → Option T.1.plane.Vertex,
                  H (Fin.cons (some (w k0.val)) x') := by
                rw [← Finset.mul_sum]
      let G : Option T.1.plane.Vertex → ℝ :=
        fun v0 => ∑ x' : Fin q → Option T.1.plane.Vertex, H (Fin.cons v0 x')
      have hG0 : ∀ v0, 0 ≤ G v0 := fun v0 =>
        Finset.sum_nonneg fun x' _ => hH0 _
      have hstep3 : ∑ k0 : Fin (2 * n), G (some (w k0.val)) ≤
          2 * ∑ v0 : Option T.1.plane.Vertex, G v0 :=
        sum_step_le_two_one T w hwsum G hG0
      have hR : ∑ v0 : Option T.1.plane.Vertex,
            ∑ x' : Fin q → Option T.1.plane.Vertex, H (Fin.cons v0 x') =
          ∑ x : Fin (q + 1) → Option T.1.plane.Vertex, H x := by
        rw [← eV.sum_comp H]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun v0 _ => Finset.sum_congr rfl fun x' _ => ?_
        apply congrArg H
        funext i
        simp only [eV, Fin.consEquiv_apply]
      rw [hL]
      calc
        ∑ k0 : Fin (2 * n), ∑ k' : Fin q → Fin (2 * n),
            H (fun i => some (w ((Fin.cons k0 k' : Fin (q + 1) → Fin (2 * n)) i).val))
            ≤ 2 ^ q * ∑ k0 : Fin (2 * n), G (some (w k0.val)) := hstep2
        _ ≤ 2 ^ q * (2 * ∑ v0 : Option T.1.plane.Vertex, G v0) :=
              mul_le_mul_of_nonneg_left hstep3 (by positivity)
        _ = 2 ^ (q + 1) * ∑ x : Fin (q + 1) → Option T.1.plane.Vertex, H x := by
              rw [hR]
              ring

private noncomputable def graphConfig {p : ℕ} {V : Type} (G : SimpleGraph V) (c : ℝ)
    (y : V) (x : Fin p → V) : BFConfig p :=
  ((fun i => c * (G.dist y (x i) : ℝ)), (fun i j => c * (G.dist (x i) (x j) : ℝ)))

private noncomputable def allVertexSum {p : ℕ} (n : ℕ) (Φ : BFConfig p → ℝ)
    (T : IncrementTree) : ℝ :=
  ∑ y : Option T.plane.Vertex, ∑ x : Fin p → Option T.plane.Vertex,
    Φ (graphConfig (cornerGraph T.plane T.vertexLabel) (distanceScale n) y x)

private noncomputable def noneVertexSum {p : ℕ} (n : ℕ) (Φ : BFConfig p → ℝ)
    (T : IncrementTree) : ℝ :=
  ∑ x : Fin p → Option T.plane.Vertex,
    Φ (graphConfig (cornerGraph T.plane T.vertexLabel) (distanceScale n) none x)

private lemma allVertexSum_nonneg {p n : ℕ} {Φ : BFConfig p → ℝ}
    (hΦ0 : ∀ z, 0 ≤ Φ z) (T : IncrementTree) : 0 ≤ allVertexSum n Φ T :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hΦ0 _

private lemma noneVertexSum_nonneg {p n : ℕ} {Φ : BFConfig p → ℝ}
    (hΦ0 : ∀ z, 0 ≤ Φ z) (T : IncrementTree) : 0 ≤ noneVertexSum n Φ T :=
  Finset.sum_nonneg fun _ _ => hΦ0 _

private lemma card_option_vertex {n : ℕ} (T : IncrementTreeWithEdges n) :
    Fintype.card (Option T.1.plane.Vertex) = n + 2 := by
  rw [Fintype.card_option, BGW.ContinuumTrees.FiniteTree.card_vertex,
    IncrementTree.size_plane, T.2]

private lemma sum_finSucc_config_eq_allVertexSum {p n : ℕ} (Φ : BFConfig p → ℝ)
    (T : IncrementTree) :
    ∑ z : Fin (p + 1) → Option T.plane.Vertex,
      Φ (graphConfig (cornerGraph T.plane T.vertexLabel) (distanceScale n)
        (z 0) (fun i => z i.succ)) =
      allVertexSum n Φ T := by
  classical
  let e : Option T.plane.Vertex × (Fin p → Option T.plane.Vertex) ≃
      (Fin (p + 1) → Option T.plane.Vertex) :=
    Fin.consEquiv (fun _ : Fin (p + 1) => Option T.plane.Vertex)
  let f : (Fin (p + 1) → Option T.plane.Vertex) → ℝ := fun z =>
    Φ (graphConfig (cornerGraph T.plane T.vertexLabel) (distanceScale n)
      (z 0) (fun i => z i.succ))
  rw [← e.sum_comp f]
  rw [Fintype.sum_prod_type]
  unfold allVertexSum
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  dsimp only [f, e]
  have hfun : (Fin.consEquiv (fun _ : Fin (p + 1) => Option T.plane.Vertex)) (y, x) =
      Fin.cons y x := rfl
  rw [hfun]
  simp [Fin.cons_zero, Fin.cons_succ]

private noncomputable def pointingKernel {p : ℕ} (n : ℕ) (Φ : BFConfig p → ℝ)
    (V : Type) (G : SimpleGraph V) (y : V) : ℝ≥0∞ :=
  ∑' x : Fin p → V,
    ENNReal.ofReal (Φ (graphConfig G (distanceScale n) y x))

private lemma pointingKernel_iso {p n : ℕ} (Φ : BFConfig p → ℝ)
    {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (y : V) :
    pointingKernel n Φ W H (f y) = pointingKernel n Φ V G y := by
  classical
  unfold pointingKernel
  let e : (Fin p → V) ≃ (Fin p → W) := Equiv.piCongrRight fun _ => f.toEquiv
  rw [← e.tsum_eq (fun x : Fin p → W =>
    ENNReal.ofReal (Φ (graphConfig H (distanceScale n) (f y) x)))]
  refine tsum_congr fun x => ?_
  congr 2
  unfold graphConfig
  congr 1
  · funext i
    simp only [e, Equiv.piCongrRight_apply, Pi.map_apply]
    change distanceScale n * (H.dist (f y) (f (x i)) : ℝ) =
      distanceScale n * (G.dist y (x i) : ℝ)
    rw [graphIso_dist f]
  · funext i j
    simp only [e, Equiv.piCongrRight_apply, Pi.map_apply]
    change distanceScale n * (H.dist (f (x i)) (f (x j)) : ℝ) =
      distanceScale n * (G.dist (x i) (x j) : ℝ)
    rw [graphIso_dist f]

private lemma sum_allVertexSum_eq {p n : ℕ} (hn : 1 ≤ n) {Φ : BFConfig p → ℝ}
    (hΦ0 : ∀ z, 0 ≤ Φ z) :
    ∑ T : IncrementTreeWithEdges n, allVertexSum n Φ T.1 =
      (n + 2) * ∑ T : IncrementTreeWithEdges n, noneVertexSum n Φ T.1 := by
  classical
  let F : (V : Type) → SimpleGraph V → V → ℝ≥0∞ := fun V G y =>
    pointingKernel n Φ V G y
  have hF : ∀ (V W : Type) (G : SimpleGraph V) (H : SimpleGraph W) (f : G ≃g H) (v : V),
      F W H (f v) = F V G v := fun V W G H f v => pointingKernel_iso Φ f v
  have h := sum_tsum_cornerGraph (n := n) hn F hF
  have hall (T : IncrementTreeWithEdges n) :
      (∑ y : Option T.1.plane.Vertex,
          F (Option T.1.plane.Vertex) (cornerGraph T.1.plane T.1.vertexLabel) y) =
        ENNReal.ofReal (allVertexSum n Φ T.1) := by
    dsimp only [F]
    simp_rw [pointingKernel, tsum_fintype]
    unfold allVertexSum
    simp_rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => hΦ0 _)]
    rw [← ENNReal.ofReal_sum_of_nonneg
      (fun y _ => Finset.sum_nonneg fun _ _ => hΦ0 _)]
  have hnone (T : IncrementTreeWithEdges n) :
      F (Option T.1.plane.Vertex) (cornerGraph T.1.plane T.1.vertexLabel) none =
        ENNReal.ofReal (noneVertexSum n Φ T.1) := by
    dsimp only [F]
    rw [pointingKernel, tsum_fintype]
    unfold noneVertexSum
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => hΦ0 _)]
  have hL : (∑' T : IncrementTreeWithEdges n,
      ∑' y : Option T.1.plane.Vertex,
        F (Option T.1.plane.Vertex) (cornerGraph T.1.plane T.1.vertexLabel) y) =
      ENNReal.ofReal (∑ T : IncrementTreeWithEdges n, allVertexSum n Φ T.1) := by
    rw [tsum_fintype]
    simp_rw [tsum_fintype]
    simp_rw [hall]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun T _ => allVertexSum_nonneg hΦ0 T.1)]
  have hR : (∑' T : IncrementTreeWithEdges n,
      F (Option T.1.plane.Vertex) (cornerGraph T.1.plane T.1.vertexLabel) none) =
      ENNReal.ofReal (∑ T : IncrementTreeWithEdges n, noneVertexSum n Φ T.1) := by
    simp_rw [tsum_fintype]
    simp_rw [hnone]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun T _ => noneVertexSum_nonneg hΦ0 T.1)]
  have hfactor : (↑n + 2 : ℝ≥0∞) = ENNReal.ofReal ((n : ℝ) + 2) := by
    rw [ENNReal.ofReal_add (Nat.cast_nonneg n) (by norm_num),
      ENNReal.ofReal_natCast]
    norm_num
  rw [hL, hR, hfactor, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 2))] at h
  have hleft0 : 0 ≤ ∑ T : IncrementTreeWithEdges n, allVertexSum n Φ T.1 :=
    Finset.sum_nonneg fun T _ => allVertexSum_nonneg hΦ0 T.1
  have hright0 : 0 ≤ ((n : ℝ) + 2) *
      ∑ T : IncrementTreeWithEdges n, noneVertexSum n Φ T.1 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun T _ => noneVertexSum_nonneg hΦ0 T.1)
  exact (ENNReal.ofReal_eq_ofReal_iff hleft0 hright0).mp h

private lemma dist_config_le_of_coord {p : ℕ} {a b : BFConfig p} {δ : ℝ} (hδ : 0 ≤ δ)
    (h1 : ∀ i, |a.1 i - b.1 i| ≤ δ)
    (h2 : ∀ i j, |a.2 i j - b.2 i j| ≤ δ) :
    dist a b ≤ δ := by
  rw [Prod.dist_eq, max_le_iff]
  constructor
  · rw [dist_pi_le_iff hδ]
    intro i
    rw [Real.dist_eq]
    exact h1 i
  · rw [dist_pi_le_iff hδ]
    intro i
    rw [dist_pi_le_iff hδ]
    intro j
    rw [Real.dist_eq]
    exact h2 i j

private lemma image_sub_le_of_dist_le {X : Type*} [PseudoMetricSpace X] {K : NNReal}
    {Φ : X → ℝ} (hLip : LipschitzWith K Φ) {a b : X} {δ : ℝ} (hδ : dist a b ≤ δ) :
    Φ a ≤ Φ b + (K : ℝ) * δ := by
  have h := hLip.dist_le_mul a b
  rw [Real.dist_eq] at h
  have hle : Φ a - Φ b ≤ (K : ℝ) * dist a b := (abs_le.mp h).2
  have hmul : (K : ℝ) * dist a b ≤ (K : ℝ) * δ :=
    mul_le_mul_of_nonneg_left hδ K.coe_nonneg
  linarith

private lemma continuous_iInf_eval :
    Continuous fun z : C(I, ℝ) => ⨅ r : I, z r := by
  have heval : Continuous fun p : C(I, ℝ) × I => p.1 p.2 := continuous_eval
  have h := isCompact_univ.continuous_sInf (f := fun (z : C(I, ℝ)) (r : I) => z r) heval
  have hfun : (fun z : C(I, ℝ) => sInf (z '' Set.univ)) =
      fun z : C(I, ℝ) => ⨅ r : I, z r := by
    funext z
    congr 1
    exact Set.image_univ
  rwa [hfun] at h

private noncomputable def leftEval {p : ℕ}
    (x : BFTriple × (I × (Fin p → I))) : BFConfig p :=
  ((fun i => x.1.2.2 (x.2.1, x.2.2 i)),
    (fun i j => x.1.2.2 (x.2.2 i, x.2.2 j)))

private noncomputable def rightEval {p : ℕ}
    (x : BFTriple × (Fin p → I)) : BFConfig p :=
  ((fun i => x.1.2.1 (x.2 i) - ⨅ r : I, x.1.2.1 r),
    (fun i j => x.1.2.2 (x.2 i, x.2 j)))

private lemma continuous_leftEval {p : ℕ} : Continuous (@leftEval p) := by
  unfold leftEval
  have hD : Continuous fun x : BFTriple × (I × (Fin p → I)) => x.1.2.2 :=
    continuous_snd.comp (continuous_snd.comp continuous_fst)
  have hs : Continuous fun x : BFTriple × (I × (Fin p → I)) => x.2.1 :=
    continuous_fst.comp continuous_snd
  have ht : Continuous fun x : BFTriple × (I × (Fin p → I)) => x.2.2 :=
    continuous_snd.comp continuous_snd
  have hti : ∀ i : Fin p, Continuous fun x : BFTriple × (I × (Fin p → I)) => x.2.2 i :=
    fun i => (continuous_apply i).comp ht
  refine Continuous.prodMk ?_ ?_
  · refine continuous_pi fun i => ?_
    exact continuous_eval.comp (hD.prodMk (hs.prodMk (hti i)))
  · refine continuous_pi fun i => continuous_pi fun j => ?_
    exact continuous_eval.comp (hD.prodMk ((hti i).prodMk (hti j)))

private lemma continuous_rightEval {p : ℕ} : Continuous (@rightEval p) := by
  unfold rightEval
  have hD : Continuous fun x : BFTriple × (Fin p → I) => x.1.2.2 :=
    continuous_snd.comp (continuous_snd.comp continuous_fst)
  have hL : Continuous fun x : BFTriple × (Fin p → I) => x.1.2.1 :=
    continuous_fst.comp (continuous_snd.comp continuous_fst)
  have ht : Continuous fun x : BFTriple × (Fin p → I) => x.2 := continuous_snd
  have hti : ∀ i : Fin p, Continuous fun x : BFTriple × (Fin p → I) => x.2 i :=
    fun i => (continuous_apply i).comp ht
  refine Continuous.prodMk ?_ ?_
  · refine continuous_pi fun i => ?_
    exact (continuous_eval.comp (hL.prodMk (hti i))).sub (continuous_iInf_eval.comp hL)
  · refine continuous_pi fun i => continuous_pi fun j => ?_
    exact continuous_eval.comp (hD.prodMk ((hti i).prodMk (hti j)))

private lemma dist_snd_le_dist {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    (x y : α × β) : dist x.2 y.2 ≤ dist x y := by
  rw [Prod.dist_eq]
  exact le_max_right _ _

private lemma dist_fst_le_dist {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    (x y : α × β) : dist x.1 y.1 ≤ dist x y := by
  rw [Prod.dist_eq]
  exact le_max_left _ _

private lemma dist_leftEval_fst_le {p : ℕ} (x y : BFTriple)
    (z : I × (Fin p → I)) :
    dist (leftEval (x, z)) (leftEval (y, z)) ≤ dist x y := by
  have hD : dist x.2.2 y.2.2 ≤ dist x y :=
    (dist_snd_le_dist x.2 y.2).trans (dist_snd_le_dist x y)
  have hdx : dist x.2.2 y.2.2 ≤ dist x y := hD
  refine dist_config_le_of_coord dist_nonneg (fun i => ?_) (fun i j => ?_)
  · rw [← Real.dist_eq]
    exact (ContinuousMap.dist_apply_le_dist (f := x.2.2) (g := y.2.2) (z.1, z.2 i)).trans hD
  · rw [← Real.dist_eq]
    exact (ContinuousMap.dist_apply_le_dist (f := x.2.2) (g := y.2.2) (z.2 i, z.2 j)).trans hD

private lemma abs_iInf_sub_iInf_le_dist (u v : C(I, ℝ)) :
    |(⨅ r : I, u r) - (⨅ r : I, v r)| ≤ dist u v := by
  have hu_bdd : BddBelow (Set.range fun r : I => u r) :=
    (isCompact_range u.continuous).bddBelow
  have hv_bdd : BddBelow (Set.range fun r : I => v r) :=
    (isCompact_range v.continuous).bddBelow
  have hpoint : ∀ r : I, |u r - v r| ≤ dist u v := fun r => by
    have h := ContinuousMap.dist_apply_le_dist (f := u) (g := v) r
    rw [Real.dist_eq] at h
    exact h
  have h1 : (⨅ r : I, u r) - dist u v ≤ (⨅ r : I, v r) := by
    refine le_ciInf fun r => ?_
    have hu : (⨅ s : I, u s) ≤ u r := ciInf_le hu_bdd r
    have hle : u r - v r ≤ dist u v := (abs_le.mp (hpoint r)).2
    linarith
  have h2 : (⨅ r : I, v r) - dist u v ≤ (⨅ r : I, u r) := by
    refine le_ciInf fun r => ?_
    have hv : (⨅ s : I, v s) ≤ v r := ciInf_le hv_bdd r
    have hle : v r - u r ≤ dist u v := by
      have := (abs_le.mp (hpoint r)).1
      linarith
    linarith
  rw [abs_le]
  constructor <;> linarith

private lemma dist_rightEval_fst_le {p : ℕ} (x y : BFTriple)
    (z : Fin p → I) :
    dist (rightEval (x, z)) (rightEval (y, z)) ≤ 2 * dist x y := by
  have hD : dist x.2.2 y.2.2 ≤ dist x y :=
    (dist_snd_le_dist x.2 y.2).trans (dist_snd_le_dist x y)
  have hL : dist x.2.1 y.2.1 ≤ dist x y :=
    (dist_fst_le_dist x.2 y.2).trans (dist_snd_le_dist x y)
  refine dist_config_le_of_coord (by positivity) (fun i => ?_) (fun i j => ?_)
  · have h1 : |x.2.1 (z i) - y.2.1 (z i)| ≤ dist x y := by
      rw [← Real.dist_eq]
      exact (ContinuousMap.dist_apply_le_dist (f := x.2.1) (g := y.2.1) (z i)).trans hL
    have h2 : |(⨅ r : I, x.2.1 r) - (⨅ r : I, y.2.1 r)| ≤ dist x y :=
      (abs_iInf_sub_iInf_le_dist x.2.1 y.2.1).trans hL
    have htri : |(x.2.1 (z i) - ⨅ r : I, x.2.1 r) -
        (y.2.1 (z i) - ⨅ r : I, y.2.1 r)| ≤
        |x.2.1 (z i) - y.2.1 (z i)| +
          |(⨅ r : I, x.2.1 r) - (⨅ r : I, y.2.1 r)| := by
      calc |(x.2.1 (z i) - ⨅ r : I, x.2.1 r) -
            (y.2.1 (z i) - ⨅ r : I, y.2.1 r)|
          = |(x.2.1 (z i) - y.2.1 (z i)) -
              ((⨅ r : I, x.2.1 r) - (⨅ r : I, y.2.1 r))| := by ring_nf
        _ ≤ |x.2.1 (z i) - y.2.1 (z i)| +
              |((⨅ r : I, x.2.1 r) - (⨅ r : I, y.2.1 r))| := abs_sub _ _
    have hsum : |x.2.1 (z i) - y.2.1 (z i)| +
        |(⨅ r : I, x.2.1 r) - (⨅ r : I, y.2.1 r)| ≤ 2 * dist x y := by linarith
    exact htri.trans hsum
  · rw [← Real.dist_eq]
    change dist (x.2.2 (z i, z j)) (y.2.2 (z i, z j)) ≤ 2 * dist x y
    have h := (ContinuousMap.dist_apply_le_dist (f := x.2.2) (g := y.2.2) (z i, z j)).trans hD
    have hd0 : 0 ≤ dist x y := dist_nonneg
    linarith

private lemma dist_integral_le_of_pointwise {p : ℕ} {X Z : Type*}
    [PseudoMetricSpace X] [MeasureSpace Z]
    [IsProbabilityMeasure (volume : Measure Z)]
    {Φ : BFConfig p → ℝ} {K : NNReal} (hLip : LipschitzWith K Φ)
    (M : X → Z → BFConfig p) {C : ℝ}
    (hM : ∀ x y z, dist (M x z) (M y z) ≤ C * dist x y)
    (hInt : ∀ x, Integrable (fun z => Φ (M x z)) volume) (x y : X) :
    dist (∫ z, Φ (M x z) ∂volume) (∫ z, Φ (M y z) ∂volume) ≤ (K : ℝ) * C * dist x y := by
  have hsub : Integrable (fun z => Φ (M x z) - Φ (M y z)) volume :=
    (hInt x).sub (hInt y)
  have hdiff : (∫ z, Φ (M x z) ∂volume) - (∫ z, Φ (M y z) ∂volume) =
      ∫ z, (Φ (M x z) - Φ (M y z)) ∂volume := by
    rw [integral_sub (hInt x) (hInt y)]
  have h1 : |(∫ z, Φ (M x z) ∂volume) - (∫ z, Φ (M y z) ∂volume)| ≤
      ∫ z, |Φ (M x z) - Φ (M y z)| ∂volume := by
    rw [hdiff]
    exact abs_integral_le_integral_abs
  have h2 : ∫ z, |Φ (M x z) - Φ (M y z)| ∂volume ≤
      ∫ _z : Z, ((K : ℝ) * (C * dist x y)) ∂volume := by
    refine integral_mono hsub.abs (integrable_const _) fun z => ?_
    have hlipdist := hLip.dist_le_mul (M x z) (M y z)
    rw [Real.dist_eq] at hlipdist
    calc |Φ (M x z) - Φ (M y z)| ≤ (K : ℝ) * dist (M x z) (M y z) := hlipdist
      _ ≤ (K : ℝ) * (C * dist x y) :=
          mul_le_mul_of_nonneg_left (hM x y z) K.coe_nonneg
  have h3 : ∫ _z : Z, ((K : ℝ) * (C * dist x y)) ∂volume =
      (K : ℝ) * C * dist x y := by
    rw [integral_const]
    simp [Measure.real]
    ring
  rw [Real.dist_eq]
  exact h1.trans (h2.trans_eq h3)

private lemma integral_mem_Icc {Z : Type*} [MeasureSpace Z]
    [IsProbabilityMeasure (volume : Measure Z)] {f : Z → ℝ}
    (hf0 : ∀ z, 0 ≤ f z) (hf1 : ∀ z, f z ≤ 1) (hInt : Integrable f volume) :
    0 ≤ ∫ z, f z ∂volume ∧ ∫ z, f z ∂volume ≤ 1 := by
  constructor
  · exact integral_nonneg hf0
  · have h := integral_mono hInt (integrable_const (1 : ℝ)) hf1
    simpa [Measure.real] using h

private lemma integrable_leftEval_fixed {p : ℕ} {Φ : BFConfig p → ℝ}
    (hcont : Continuous Φ) (h0 : ∀ z, 0 ≤ Φ z) (h1 : ∀ z, Φ z ≤ 1) (x : BFTriple) :
    Integrable (fun z : I × (Fin p → I) => Φ (leftEval (x, z))) volume := by
  have hc : Continuous fun z : I × (Fin p → I) => Φ (leftEval (x, z)) :=
    hcont.comp (continuous_leftEval.comp (continuous_const.prodMk continuous_id))
  refine Integrable.of_bound hc.aestronglyMeasurable 1 (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (h0 _)]
  exact h1 _

private lemma integrable_rightEval_fixed {p : ℕ} {Φ : BFConfig p → ℝ}
    (hcont : Continuous Φ) (h0 : ∀ z, 0 ≤ Φ z) (h1 : ∀ z, Φ z ≤ 1) (x : BFTriple) :
    Integrable (fun z : Fin p → I => Φ (rightEval (x, z))) volume := by
  have hc : Continuous fun z : Fin p → I => Φ (rightEval (x, z)) :=
    hcont.comp (continuous_rightEval.comp (continuous_const.prodMk continuous_id))
  refine Integrable.of_bound hc.aestronglyMeasurable 1 (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (h0 _)]
  exact h1 _

private lemma continuous_leftIntegral {p : ℕ} {K : NNReal} {Φ : BFConfig p → ℝ}
    (hLip : LipschitzWith K Φ) (h0 : ∀ z, 0 ≤ Φ z) (h1 : ∀ z, Φ z ≤ 1) :
    Continuous fun x : BFTriple =>
      ∫ z : I × (Fin p → I), Φ (leftEval (x, z)) ∂volume := by
  refine (LipschitzWith.of_dist_le_mul (K := K) fun x y => ?_).continuous
  have h := dist_integral_le_of_pointwise (K := K) hLip
    (fun x z => leftEval (x, z)) (C := 1)
    (fun x y z => by simpa using dist_leftEval_fst_le x y z)
    (fun x => integrable_leftEval_fixed hLip.continuous h0 h1 x) x y
  simpa using h

private lemma continuous_rightIntegral {p : ℕ} {K : NNReal} {Φ : BFConfig p → ℝ}
    (hLip : LipschitzWith K Φ) (h0 : ∀ z, 0 ≤ Φ z) (h1 : ∀ z, Φ z ≤ 1) :
    Continuous fun x : BFTriple =>
      ∫ z : Fin p → I, Φ (rightEval (x, z)) ∂volume := by
  refine (LipschitzWith.of_dist_le_mul (K := K * 2) fun x y => ?_).continuous
  have h := dist_integral_le_of_pointwise (K := K) hLip
    (fun x z => rightEval (x, z)) (C := 2)
    (fun x y z => by simpa [mul_assoc] using dist_rightEval_fst_le x y z)
    (fun x => integrable_rightEval_fixed hLip.continuous h0 h1 x) x y
  simpa [NNReal.coe_mul, mul_assoc, mul_comm, mul_left_comm] using h

private lemma stepIndex_pi_eq_sum_indicator {N : ℕ} (hN : 0 < N) (q : ℕ)
    (G : (Fin q → Fin N) → ℝ) :
    (fun t : Fin q → I => G (fun i => stepIndexFin N hN (t i))) =
      fun t => ∑ k : Fin q → Fin N,
        (Set.univ.pi fun i => stepSet N (k i)).indicator (fun _ => G k) t := by
  funext t
  let k0 : Fin q → Fin N := fun i => stepIndexFin N hN (t i)
  have ht0 : t ∈ Set.univ.pi fun i => stepSet N (k0 i) := by
    rw [Set.mem_univ_pi]
    intro i
    rfl
  rw [Finset.sum_eq_single k0]
  · simp only [Set.indicator_of_mem ht0]
    rfl
  · intro k _ hkne
    have hnot : t ∉ Set.univ.pi fun i => stepSet N (k i) := by
      intro ht
      rw [Set.mem_univ_pi] at ht
      apply hkne
      funext i
      exact Fin.ext (ht i).symm
    simp only [Set.indicator_of_notMem hnot]
  · intro hnot
    exact (hnot (Finset.mem_univ k0)).elim

private lemma integrable_stepIndex_pi {N : ℕ} (hN : 0 < N) (q : ℕ)
    (G : (Fin q → Fin N) → ℝ) :
    Integrable (fun t : Fin q → I => G (fun i => stepIndexFin N hN (t i))) volume := by
  rw [stepIndex_pi_eq_sum_indicator hN q G]
  refine integrable_finsetSum Finset.univ fun k _ => ?_
  exact (integrable_const (G k)).indicator
    (MeasurableSet.univ_pi fun i => measurableSet_stepSet hN (k i))

private lemma factor_eq (n : ℕ) (hn : 1 ≤ n) (q : ℕ) :
    ((2 * (n : ℝ))⁻¹) ^ q * 2 ^ q =
      (1 + 2 / (n : ℝ)) ^ q * (((n + 2 : ℕ) : ℝ)⁻¹) ^ q := by
  have hn0 : (n : ℝ) ≠ 0 := by
    exact_mod_cast (show n ≠ 0 by omega)
  have hcast : ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
  have hn20 : (n : ℝ) + 2 ≠ 0 := by positivity
  rw [← mul_pow, ← mul_pow, hcast]
  congr 1
  field_simp [hn0, hn20]

private lemma leftTreeBound {p n : ℕ} (hn : 1 ≤ n) (T : IncrementTreeWithEdges n)
    (w : ℕ → T.1.plane.Vertex)
    (hw_end : ∀ k < 2 * T.1.numNodes,
      w k = cornerVertex T.1.plane k ∨ w k = cornerVertex T.1.plane (k + 1))
    (hw_sum : ∀ g : T.1.plane.Vertex → ℝ≥0∞,
      ∑ k ∈ Finset.range (2 * T.1.numNodes), g (w k) +
          2 * g (cornerVertex T.1.plane 0) = 2 * ∑' v, g v)
    {K : NNReal} {Φ : BFConfig p → ℝ}
    (hLip : LipschitzWith K Φ) (h0 : ∀ z, 0 ≤ Φ z) (h1 : ∀ z, Φ z ≤ 1) :
    ∫ x : I × (Fin p → I), Φ (leftEval (T.scaledTriple, x)) ∂volume ≤
      6 * (K : ℝ) * distanceScale n +
        (1 + 2 / (n : ℝ)) ^ (p + 1) * (((n + 2 : ℕ) : ℝ)⁻¹) ^ (p + 1) *
          allVertexSum n Φ T.1 := by
  classical
  set N := 2 * n
  have hN : 0 < N := by omega
  set c := distanceScale n
  have hc0 : 0 ≤ c := by
    dsimp only [c, distanceScale]
    exact Real.rpow_nonneg (div_nonneg (by norm_num) (by positivity)) _
  set Gcorner := cornerGraph T.1.plane T.1.vertexLabel
  let u0 : Fin N → Option T.1.plane.Vertex := fun k => some (w k.val)
  have hw_end_n : ∀ k < 2 * n,
      w k = cornerVertex T.1.plane k ∨ w k = cornerVertex T.1.plane (k + 1) := by
    intro k hk
    exact hw_end k (by simpa [T.2] using hk)
  have hw_sum_n : ∀ g : T.1.plane.Vertex → ℝ≥0∞,
      ∑ k ∈ Finset.range (2 * n), g (w k) +
          2 * g (cornerVertex T.1.plane 0) = 2 * ∑' v, g v := by
    intro g
    simpa [T.2] using hw_sum g
  let Ftime : (Fin (p + 1) → I) → ℝ := fun t =>
    Φ (leftEval (T.scaledTriple, (t 0, fun i => t i.succ)))
  let Gleft : (Fin (p + 1) → Fin N) → ℝ := fun k =>
    Φ (graphConfig Gcorner c (u0 (k 0)) (fun i => u0 (k i.succ)))
  have hrewrite : (∫ x : I × (Fin p → I), Φ (leftEval (T.scaledTriple, x)) ∂volume) =
      ∫ t : Fin (p + 1) → I, Ftime t ∂volume := by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (p + 1) => I) 0
    have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (p + 1) => I) 0
    rw [← hmp.integral_comp' (fun x : I × (Fin p → I) =>
      Φ (leftEval (T.scaledTriple, x)))]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    dsimp only [Ftime]
    congr 2
  have hpoint : ∀ t : Fin (p + 1) → I,
      Ftime t ≤ Gleft (fun i => stepIndexFin N hN (t i)) + 6 * (K : ℝ) * c := by
    intro t
    let k : Fin (p + 1) → Fin N := fun i => stepIndexFin N hN (t i)
    let a := leftEval (T.scaledTriple, (t 0, fun i => t i.succ))
    let b := graphConfig Gcorner c (u0 (k 0)) (fun i => u0 (k i.succ))
    have hdist : dist a b ≤ 6 * c := by
      have h6c : 0 ≤ 6 * c := mul_nonneg (by norm_num) hc0
      refine dist_config_le_of_coord h6c (fun i => ?_) (fun i j => ?_)
      · have h := IncrementTree.scaledDist_step_approx T hn w hw_end_n (t 0) (t i.succ)
        simpa [a, b, k, u0, Gcorner, c, N, stepIndexFin, leftEval, graphConfig,
          IncrementTreeWithEdges.scaledTriple] using h
      · have h := IncrementTree.scaledDist_step_approx T hn w hw_end_n (t i.succ) (t j.succ)
        simpa [a, b, k, u0, Gcorner, c, N, stepIndexFin, leftEval, graphConfig,
          IncrementTreeWithEdges.scaledTriple] using h
    have hle := image_sub_le_of_dist_le hLip hdist
    dsimp only [Ftime, Gleft]
    calc
      Φ (leftEval (T.scaledTriple, (t 0, fun i => t i.succ)))
          ≤ Φ (graphConfig Gcorner c (u0 (k 0)) (fun i => u0 (k i.succ))) +
              (K : ℝ) * (6 * c) := hle
      _ = Φ (graphConfig Gcorner c (u0 (k 0)) (fun i => u0 (k i.succ))) +
              6 * (K : ℝ) * c := by ring
  have hFint : Integrable Ftime volume := by
    have hcont : Continuous Ftime := by
      refine hLip.continuous.comp (continuous_leftEval.comp ?_)
      refine continuous_const.prodMk ?_
      exact (continuous_apply 0).prodMk (continuous_pi fun i => continuous_apply i.succ)
    refine Integrable.of_bound hcont.aestronglyMeasurable 1 (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 _)]
    exact h1 _
  have hGint : Integrable (fun t : Fin (p + 1) → I =>
      Gleft (fun i => stepIndexFin N hN (t i))) volume :=
    integrable_stepIndex_pi hN (p + 1) Gleft
  have hconstint : Integrable (fun _t : Fin (p + 1) → I => 6 * (K : ℝ) * c) volume :=
    integrable_const _
  have hmono : ∫ t : Fin (p + 1) → I, Ftime t ∂volume ≤
      ∫ t : Fin (p + 1) → I,
        (Gleft (fun i => stepIndexFin N hN (t i)) + 6 * (K : ℝ) * c) ∂volume :=
    integral_mono hFint (hGint.add hconstint) hpoint
  have hconst_int : ∫ _t : Fin (p + 1) → I, (6 * (K : ℝ) * c) ∂volume =
      6 * (K : ℝ) * c := by
    rw [integral_const]
    simp [Measure.real]
  have hRint : ∫ t : Fin (p + 1) → I,
        (Gleft (fun i => stepIndexFin N hN (t i)) + 6 * (K : ℝ) * c) ∂volume =
      ((N : ℝ)⁻¹) ^ (p + 1) * ∑ k : Fin (p + 1) → Fin N, Gleft k +
        6 * (K : ℝ) * c := by
    rw [integral_add hGint hconstint, integral_stepIndex_pi hN (p + 1) Gleft, hconst_int]
  let H : (Fin (p + 1) → Option T.1.plane.Vertex) → ℝ := fun z =>
    Φ (graphConfig Gcorner c (z 0) (fun i => z i.succ))
  have hH0 : ∀ z, 0 ≤ H z := fun z => h0 _
  have hsum : ∑ k : Fin (p + 1) → Fin N, Gleft k ≤
      2 ^ (p + 1) * allVertexSum n Φ T.1 := by
    have h := sum_step_le_two_pow T w hw_sum_n (p + 1) H hH0
    have hleft_eq : ∑ k : Fin (p + 1) → Fin N, Gleft k =
        ∑ k : Fin (p + 1) → Fin N, H (fun i => some (w (k i).val)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [Gleft, H, u0]
    have hall_eq : ∑ z : Fin (p + 1) → Option T.1.plane.Vertex, H z =
        allVertexSum n Φ T.1 :=
      sum_finSucc_config_eq_allVertexSum Φ T.1
    rw [hleft_eq, hall_eq] at h
    exact h
  have hfac : ((N : ℝ)⁻¹) ^ (p + 1) * 2 ^ (p + 1) =
      (1 + 2 / (n : ℝ)) ^ (p + 1) * (((n + 2 : ℕ) : ℝ)⁻¹) ^ (p + 1) := by
    simpa [N, Nat.cast_mul] using factor_eq n hn (p + 1)
  calc
    ∫ x : I × (Fin p → I), Φ (leftEval (T.scaledTriple, x)) ∂volume
        = ∫ t : Fin (p + 1) → I, Ftime t ∂volume := hrewrite
    _ ≤ ∫ t : Fin (p + 1) → I,
          (Gleft (fun i => stepIndexFin N hN (t i)) + 6 * (K : ℝ) * c) ∂volume := hmono
    _ = ((N : ℝ)⁻¹) ^ (p + 1) * ∑ k : Fin (p + 1) → Fin N, Gleft k +
          6 * (K : ℝ) * c := hRint
    _ ≤ ((N : ℝ)⁻¹) ^ (p + 1) * (2 ^ (p + 1) * allVertexSum n Φ T.1) +
          6 * (K : ℝ) * c := by
          have hmul : ((N : ℝ)⁻¹) ^ (p + 1) * ∑ k : Fin (p + 1) → Fin N, Gleft k ≤
              ((N : ℝ)⁻¹) ^ (p + 1) * (2 ^ (p + 1) * allVertexSum n Φ T.1) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
          linarith
    _ = (((N : ℝ)⁻¹) ^ (p + 1) * 2 ^ (p + 1)) * allVertexSum n Φ T.1 +
          6 * (K : ℝ) * c := by ring
    _ = ((1 + 2 / (n : ℝ)) ^ (p + 1) * (((n + 2 : ℕ) : ℝ)⁻¹) ^ (p + 1)) *
          allVertexSum n Φ T.1 + 6 * (K : ℝ) * c := by rw [hfac]
    _ = 6 * (K : ℝ) * distanceScale n +
          (1 + 2 / (n : ℝ)) ^ (p + 1) * (((n + 2 : ℕ) : ℝ)⁻¹) ^ (p + 1) *
            allVertexSum n Φ T.1 := by
          dsimp only [c]
          ring

private lemma rightTreeBound {p n : ℕ} (hn : 1 ≤ n) (T : IncrementTreeWithEdges n)
    (w : ℕ → T.1.plane.Vertex)
    (hw_end : ∀ k < 2 * T.1.numNodes,
      w k = cornerVertex T.1.plane k ∨ w k = cornerVertex T.1.plane (k + 1))
    (hw_sum : ∀ g : T.1.plane.Vertex → ℝ≥0∞,
      ∑ k ∈ Finset.range (2 * T.1.numNodes), g (w k) +
          2 * g (cornerVertex T.1.plane 0) = 2 * ∑' v, g v)
    {wmin : T.1.plane.Vertex} (hwmin : ∀ x, T.1.vertexLabel wmin ≤ T.1.vertexLabel x)
    {K : NNReal} {Φ : BFConfig p → ℝ}
    (hLip : LipschitzWith K Φ) (h0 : ∀ z, 0 ≤ Φ z) (h1 : ∀ z, Φ z ≤ 1) :
    ∫ t : Fin p → I, Φ (rightEval (T.scaledTriple, t)) ∂volume ≤
      6 * (K : ℝ) * distanceScale n +
        (1 + 2 / (n : ℝ)) ^ p * (((n + 2 : ℕ) : ℝ)⁻¹) ^ p *
          noneVertexSum n Φ T.1 := by
  classical
  set N := 2 * n
  have hN : 0 < N := by omega
  set c := distanceScale n
  have hc0 : 0 ≤ c := by
    dsimp only [c, distanceScale]
    exact Real.rpow_nonneg (div_nonneg (by norm_num) (by positivity)) _
  set Gcorner := cornerGraph T.1.plane T.1.vertexLabel
  let u0 : Fin N → Option T.1.plane.Vertex := fun k => some (w k.val)
  have hw_end_n : ∀ k < 2 * n,
      w k = cornerVertex T.1.plane k ∨ w k = cornerVertex T.1.plane (k + 1) := by
    intro k hk
    exact hw_end k (by simpa [T.2] using hk)
  have hw_sum_n : ∀ g : T.1.plane.Vertex → ℝ≥0∞,
      ∑ k ∈ Finset.range (2 * n), g (w k) +
          2 * g (cornerVertex T.1.plane 0) = 2 * ∑' v, g v := by
    intro g
    simpa [T.2] using hw_sum g
  let Fright : (Fin p → I) → ℝ := fun t =>
    Φ (rightEval (T.scaledTriple, t))
  let Gright : (Fin p → Fin N) → ℝ := fun k =>
    Φ (graphConfig Gcorner c none (fun i => u0 (k i)))
  have hpoint : ∀ t : Fin p → I,
      Fright t ≤ Gright (fun i => stepIndexFin N hN (t i)) + 6 * (K : ℝ) * c := by
    intro t
    let k : Fin p → Fin N := fun i => stepIndexFin N hN (t i)
    let a := rightEval (T.scaledTriple, t)
    let b := graphConfig Gcorner c none (fun i => u0 (k i))
    have hdist : dist a b ≤ 6 * c := by
      have h6c : 0 ≤ 6 * c := mul_nonneg (by norm_num) hc0
      refine dist_config_le_of_coord h6c (fun i => ?_) (fun i j => ?_)
      · have hl := IncrementTree.scaledLabels_step_min_approx T hn w hw_end_n hwmin (t i)
        have hcomm : Gcorner.dist none (some (w (stepIndexOf N (t i)))) =
            Gcorner.dist (some (w (stepIndexOf N (t i)))) none :=
          SimpleGraph.dist_comm
        have h2 : |(rightEval (T.scaledTriple, t)).1 i -
            (graphConfig Gcorner c none (fun i => u0 (k i))).1 i| ≤ 2 * c := by
          simpa [rightEval, graphConfig, k, u0, Gcorner, c, N, stepIndexFin,
            IncrementTreeWithEdges.scaledTriple, hcomm] using hl
        linarith
      · have hdistStep := IncrementTree.scaledDist_step_approx T hn w hw_end_n (t i) (t j)
        have h2 : |(rightEval (T.scaledTriple, t)).2 i j -
            (graphConfig Gcorner c none (fun i => u0 (k i))).2 i j| ≤ 6 * c := by
          simpa [rightEval, graphConfig, k, u0, Gcorner, c, N, stepIndexFin,
            IncrementTreeWithEdges.scaledTriple] using hdistStep
        exact h2
    have hle := image_sub_le_of_dist_le hLip hdist
    dsimp only [Fright, Gright]
    calc
      Φ (rightEval (T.scaledTriple, t))
          ≤ Φ (graphConfig Gcorner c none (fun i => u0 (k i))) + (K : ℝ) * (6 * c) := hle
      _ = Φ (graphConfig Gcorner c none (fun i => u0 (k i))) + 6 * (K : ℝ) * c := by ring
  have hFint : Integrable Fright volume := by
    have hcont : Continuous Fright := by
      refine hLip.continuous.comp (continuous_rightEval.comp ?_)
      exact continuous_const.prodMk continuous_id
    refine Integrable.of_bound hcont.aestronglyMeasurable 1 (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 _)]
    exact h1 _
  have hGint : Integrable (fun t : Fin p → I =>
      Gright (fun i => stepIndexFin N hN (t i))) volume :=
    integrable_stepIndex_pi hN p Gright
  have hconstint : Integrable (fun _t : Fin p → I => 6 * (K : ℝ) * c) volume :=
    integrable_const _
  have hmono : ∫ t : Fin p → I, Fright t ∂volume ≤
      ∫ t : Fin p → I,
        (Gright (fun i => stepIndexFin N hN (t i)) + 6 * (K : ℝ) * c) ∂volume :=
    integral_mono hFint (hGint.add hconstint) hpoint
  have hconst_int : ∫ _t : Fin p → I, (6 * (K : ℝ) * c) ∂volume =
      6 * (K : ℝ) * c := by
    rw [integral_const]
    simp [Measure.real]
  have hRint : ∫ t : Fin p → I,
        (Gright (fun i => stepIndexFin N hN (t i)) + 6 * (K : ℝ) * c) ∂volume =
      ((N : ℝ)⁻¹) ^ p * ∑ k : Fin p → Fin N, Gright k +
        6 * (K : ℝ) * c := by
    rw [integral_add hGint hconstint, integral_stepIndex_pi hN p Gright, hconst_int]
  let H : (Fin p → Option T.1.plane.Vertex) → ℝ := fun x =>
    Φ (graphConfig Gcorner c none x)
  have hH0 : ∀ z, 0 ≤ H z := fun z => h0 _
  have hsum : ∑ k : Fin p → Fin N, Gright k ≤
      2 ^ p * noneVertexSum n Φ T.1 := by
    have h := sum_step_le_two_pow T w hw_sum_n p H hH0
    have hleft_eq : ∑ k : Fin p → Fin N, Gright k =
        ∑ k : Fin p → Fin N, H (fun i => some (w (k i).val)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [Gright, H, u0]
    have hright_eq : ∑ x : Fin p → Option T.1.plane.Vertex, H x =
        noneVertexSum n Φ T.1 := by
      dsimp only [H, noneVertexSum]
    rw [hleft_eq, hright_eq] at h
    exact h
  have hfac : ((N : ℝ)⁻¹) ^ p * 2 ^ p =
      (1 + 2 / (n : ℝ)) ^ p * (((n + 2 : ℕ) : ℝ)⁻¹) ^ p := by
    simpa [N, Nat.cast_mul] using factor_eq n hn p
  calc
    ∫ t : Fin p → I, Φ (rightEval (T.scaledTriple, t)) ∂volume
        = ∫ t : Fin p → I, Fright t ∂volume := rfl
    _ ≤ ∫ t : Fin p → I,
          (Gright (fun i => stepIndexFin N hN (t i)) + 6 * (K : ℝ) * c) ∂volume := hmono
    _ = ((N : ℝ)⁻¹) ^ p * ∑ k : Fin p → Fin N, Gright k +
          6 * (K : ℝ) * c := hRint
    _ ≤ ((N : ℝ)⁻¹) ^ p * (2 ^ p * noneVertexSum n Φ T.1) +
          6 * (K : ℝ) * c := by
          have hmul : ((N : ℝ)⁻¹) ^ p * ∑ k : Fin p → Fin N, Gright k ≤
              ((N : ℝ)⁻¹) ^ p * (2 ^ p * noneVertexSum n Φ T.1) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
          linarith
    _ = (((N : ℝ)⁻¹) ^ p * 2 ^ p) * noneVertexSum n Φ T.1 +
          6 * (K : ℝ) * c := by ring
    _ = ((1 + 2 / (n : ℝ)) ^ p * (((n + 2 : ℕ) : ℝ)⁻¹) ^ p) *
          noneVertexSum n Φ T.1 + 6 * (K : ℝ) * c := by rw [hfac]
    _ = 6 * (K : ℝ) * distanceScale n +
          (1 + 2 / (n : ℝ)) ^ p * (((n + 2 : ℕ) : ℝ)⁻¹) ^ p *
            noneVertexSum n Φ T.1 := by
          dsimp only [c]
          ring

private noncomputable def stepVertexChoice (T : IncrementTree) : ℕ → T.plane.Vertex :=
  Classical.choose (IncrementTree.exists_stepVertex T)

private lemma stepVertexChoice_end (T : IncrementTree) {k : ℕ} (hk : k < 2 * T.numNodes) :
    stepVertexChoice T k = cornerVertex T.plane k ∨
      stepVertexChoice T k = cornerVertex T.plane (k + 1) :=
  (Classical.choose_spec (IncrementTree.exists_stepVertex T)).1 k hk

private lemma stepVertexChoice_sum (T : IncrementTree)
    (g : T.plane.Vertex → ℝ≥0∞) :
    ∑ k ∈ Finset.range (2 * T.numNodes), g (stepVertexChoice T k) +
        2 * g (cornerVertex T.plane 0) = 2 * ∑' v, g v :=
  (Classical.choose_spec (IncrementTree.exists_stepVertex T)).2 g

private noncomputable def minLabelChoice (T : IncrementTree) : T.plane.Vertex :=
  Classical.choose (Finite.exists_min (α := T.plane.Vertex) (fun v => T.vertexLabel v))

private lemma minLabelChoice_le (T : IncrementTree) (x : T.plane.Vertex) :
    T.vertexLabel (minLabelChoice T) ≤ T.vertexLabel x :=
  Classical.choose_spec (Finite.exists_min (α := T.plane.Vertex)
    (fun v => T.vertexLabel v)) x

private lemma integral_uniformLaw_real {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (f : α → ℝ) :
    ∫ a, f a ∂(uniformLaw α : Measure α) = (Fintype.card α : ℝ)⁻¹ * ∑ a, f a := by
  rw [MeasureTheory.integral_fintype (Integrable.of_finite)]
  have hsing_enn : ∀ a : α,
      (uniformLaw α : Measure α) {a} = (Fintype.card α : ℝ≥0∞)⁻¹ := by
    intro a
    have hF : Fintype.ofFinite α = ‹Fintype α› := Subsingleton.elim _ _
    change @Measure.uniformOfFinset α _ (@Finset.univ α (Fintype.ofFinite α)) {a} = _
    rw [hF, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ a), Finset.card_univ]
  have hsing : ∀ a : α, Measure.real (uniformLaw α : Measure α) {a} =
      (Fintype.card α : ℝ)⁻¹ := by
    intro a
    rw [Measure.real_def, hsing_enn a]
    simp [ENNReal.toReal_inv]
  simp_rw [hsing, smul_eq_mul, ← Finset.mul_sum]

private noncomputable def leftFinite (n p : ℕ) (Φ : BFConfig p → ℝ) : ℝ :=
  ∫ T : IncrementTreeWithEdges n,
    ∫ x : I × (Fin p → I), Φ (leftEval (T.scaledTriple, x)) ∂volume
    ∂(uniformLaw (IncrementTreeWithEdges n) : Measure (IncrementTreeWithEdges n))

private noncomputable def rightFinite (n p : ℕ) (Φ : BFConfig p → ℝ) : ℝ :=
  ∫ T : IncrementTreeWithEdges n,
    ∫ t : Fin p → I, Φ (rightEval (T.scaledTriple, t)) ∂volume
    ∂(uniformLaw (IncrementTreeWithEdges n) : Measure (IncrementTreeWithEdges n))

private noncomputable def leftDiscreteAverage (n p : ℕ) (Φ : BFConfig p → ℝ) : ℝ :=
  (((n + 2 : ℕ) : ℝ)⁻¹) ^ (p + 1) *
    ((Fintype.card (IncrementTreeWithEdges n) : ℝ)⁻¹ *
      ∑ T : IncrementTreeWithEdges n, allVertexSum n Φ T.1)

private noncomputable def rightDiscreteAverage (n p : ℕ) (Φ : BFConfig p → ℝ) : ℝ :=
  (((n + 2 : ℕ) : ℝ)⁻¹) ^ p *
    ((Fintype.card (IncrementTreeWithEdges n) : ℝ)⁻¹ *
      ∑ T : IncrementTreeWithEdges n, noneVertexSum n Φ T.1)

private lemma leftDiscreteAverage_eq_rightDiscreteAverage {p n : ℕ} (hn : 1 ≤ n)
    {Φ : BFConfig p → ℝ} (hΦ0 : ∀ z, 0 ≤ Φ z) :
    leftDiscreteAverage n p Φ = rightDiscreteAverage n p Φ := by
  classical
  unfold leftDiscreteAverage rightDiscreteAverage
  have hsum := sum_allVertexSum_eq (p := p) hn hΦ0
  have hsum' : ∑ T : IncrementTreeWithEdges n, allVertexSum n Φ T.1 =
      ((n + 2 : ℕ) : ℝ) * ∑ T : IncrementTreeWithEdges n, noneVertexSum n Φ T.1 := by
    simpa using hsum
  rw [hsum']
  have hn2 : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have hcard : (Fintype.card (IncrementTreeWithEdges n) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (IncrementTreeWithEdges n) ≠ 0)
  calc
    (((n + 2 : ℕ) : ℝ)⁻¹) ^ (p + 1) *
        ((Fintype.card (IncrementTreeWithEdges n) : ℝ)⁻¹ *
          (((n + 2 : ℕ) : ℝ) *
            ∑ T : IncrementTreeWithEdges n, noneVertexSum n Φ T.1))
        = (((n + 2 : ℕ) : ℝ)⁻¹) ^ p *
            ((Fintype.card (IncrementTreeWithEdges n) : ℝ)⁻¹ *
              ∑ T : IncrementTreeWithEdges n, noneVertexSum n Φ T.1) := by
          rw [pow_succ]
          field_simp [hn2, hcard]

private lemma leftAverageBound {p n : ℕ} (hn : 1 ≤ n) {K : NNReal} {Φ : BFConfig p → ℝ}
    (hLip : LipschitzWith K Φ) (h0 : ∀ z, 0 ≤ Φ z) (h1 : ∀ z, Φ z ≤ 1) :
    leftFinite n p Φ ≤
      6 * (K : ℝ) * distanceScale n +
        (1 + 2 / (n : ℝ)) ^ (p + 1) * (((n + 2 : ℕ) : ℝ)⁻¹) ^ (p + 1) *
          ((Fintype.card (IncrementTreeWithEdges n) : ℝ)⁻¹ *
            ∑ T : IncrementTreeWithEdges n, allVertexSum n Φ T.1) := by
  classical
  set α := (1 + 2 / (n : ℝ)) ^ (p + 1) * (((n + 2 : ℕ) : ℝ)⁻¹) ^ (p + 1)
  set D := 6 * (K : ℝ) * distanceScale n
  have hpoint : ∀ T : IncrementTreeWithEdges n,
      (∫ x : I × (Fin p → I), Φ (leftEval (T.scaledTriple, x)) ∂volume) ≤
        D + α * allVertexSum n Φ T.1 := by
    intro T
    have h := leftTreeBound hn T (stepVertexChoice T.1)
      (fun k hk => stepVertexChoice_end T.1 hk) (stepVertexChoice_sum T.1)
      hLip h0 h1
    simpa [D, α, mul_assoc] using h
  have hint_mono : leftFinite n p Φ ≤
      ∫ T : IncrementTreeWithEdges n,
        (D + α * allVertexSum n Φ T.1) ∂(uniformLaw (IncrementTreeWithEdges n)) := by
    unfold leftFinite
    refine integral_mono Integrable.of_finite Integrable.of_finite hpoint
  have hconst : ∫ _T : IncrementTreeWithEdges n, D
      ∂(uniformLaw (IncrementTreeWithEdges n)) = D := by
    rw [integral_const]
    simp [Measure.real]
  have hsum_int : ∫ T : IncrementTreeWithEdges n, allVertexSum n Φ T.1
      ∂(uniformLaw (IncrementTreeWithEdges n)) =
        (Fintype.card (IncrementTreeWithEdges n) : ℝ)⁻¹ *
          ∑ T : IncrementTreeWithEdges n, allVertexSum n Φ T.1 :=
    integral_uniformLaw_real _
  have hint_val : ∫ T : IncrementTreeWithEdges n,
        (D + α * allVertexSum n Φ T.1)
        ∂(uniformLaw (IncrementTreeWithEdges n)) =
      D + α * ((Fintype.card (IncrementTreeWithEdges n) : ℝ)⁻¹ *
        ∑ T : IncrementTreeWithEdges n, allVertexSum n Φ T.1) := by
    rw [integral_add Integrable.of_finite Integrable.of_finite, hconst,
      integral_const_mul, hsum_int]
  exact hint_mono.trans_eq hint_val

private lemma rightAverageBound {p n : ℕ} (hn : 1 ≤ n) {K : NNReal} {Φ : BFConfig p → ℝ}
    (hLip : LipschitzWith K Φ) (h0 : ∀ z, 0 ≤ Φ z) (h1 : ∀ z, Φ z ≤ 1) :
    rightFinite n p Φ ≤
      6 * (K : ℝ) * distanceScale n +
        (1 + 2 / (n : ℝ)) ^ p * (((n + 2 : ℕ) : ℝ)⁻¹) ^ p *
          ((Fintype.card (IncrementTreeWithEdges n) : ℝ)⁻¹ *
            ∑ T : IncrementTreeWithEdges n, noneVertexSum n Φ T.1) := by
  classical
  set β := (1 + 2 / (n : ℝ)) ^ p * (((n + 2 : ℕ) : ℝ)⁻¹) ^ p
  set D := 6 * (K : ℝ) * distanceScale n
  have hpoint : ∀ T : IncrementTreeWithEdges n,
      (∫ t : Fin p → I, Φ (rightEval (T.scaledTriple, t)) ∂volume) ≤
        D + β * noneVertexSum n Φ T.1 := by
    intro T
    have h := rightTreeBound hn T (stepVertexChoice T.1)
      (fun k hk => stepVertexChoice_end T.1 hk) (stepVertexChoice_sum T.1)
      (minLabelChoice_le T.1) hLip h0 h1
    simpa [D, β, mul_assoc] using h
  have hint_mono : rightFinite n p Φ ≤
      ∫ T : IncrementTreeWithEdges n,
        (D + β * noneVertexSum n Φ T.1) ∂(uniformLaw (IncrementTreeWithEdges n)) := by
    unfold rightFinite
    refine integral_mono Integrable.of_finite Integrable.of_finite hpoint
  have hconst : ∫ _T : IncrementTreeWithEdges n, D
      ∂(uniformLaw (IncrementTreeWithEdges n)) = D := by
    rw [integral_const]
    simp [Measure.real]
  have hsum_int : ∫ T : IncrementTreeWithEdges n, noneVertexSum n Φ T.1
      ∂(uniformLaw (IncrementTreeWithEdges n)) =
        (Fintype.card (IncrementTreeWithEdges n) : ℝ)⁻¹ *
          ∑ T : IncrementTreeWithEdges n, noneVertexSum n Φ T.1 :=
    integral_uniformLaw_real _
  have hint_val : ∫ T : IncrementTreeWithEdges n,
        (D + β * noneVertexSum n Φ T.1)
        ∂(uniformLaw (IncrementTreeWithEdges n)) =
      D + β * ((Fintype.card (IncrementTreeWithEdges n) : ℝ)⁻¹ *
        ∑ T : IncrementTreeWithEdges n, noneVertexSum n Φ T.1) := by
    rw [integral_add Integrable.of_finite Integrable.of_finite, hconst,
      integral_const_mul, hsum_int]
  exact hint_mono.trans_eq hint_val

private lemma allVertexSum_upper {p n : ℕ} {Φ : BFConfig p → ℝ}
    (h1 : ∀ z, Φ z ≤ 1) (T : IncrementTree) :
    allVertexSum n Φ T ≤ ((Fintype.card (Option T.plane.Vertex) : ℝ)) ^ (p + 1) := by
  unfold allVertexSum
  calc
    ∑ y : Option T.plane.Vertex, ∑ x : Fin p → Option T.plane.Vertex,
        Φ (graphConfig (cornerGraph T.plane T.vertexLabel) (distanceScale n) y x)
        ≤ ∑ _y : Option T.plane.Vertex, ∑ _x : Fin p → Option T.plane.Vertex, (1 : ℝ) := by
          refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun x _ => h1 _
    _ = (Fintype.card (Option T.plane.Vertex) : ℝ) *
          (Fintype.card (Fin p → Option T.plane.Vertex) : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul]
    _ = (Fintype.card (Option T.plane.Vertex) : ℝ) ^ (p + 1) := by
          rw [Fintype.card_fun, Fintype.card_fin, pow_succ]
          push_cast
          ring

private lemma leftDiscreteAverage_mem_Icc {p n : ℕ} {Φ : BFConfig p → ℝ}
    (h0 : ∀ z, 0 ≤ Φ z) (h1 : ∀ z, Φ z ≤ 1) :
    0 ≤ leftDiscreteAverage n p Φ ∧ leftDiscreteAverage n p Φ ≤ 1 := by
  classical
  have hinv0 : 0 ≤ (((n + 2 : ℕ) : ℝ)⁻¹) ^ (p + 1) := by positivity
  have hcard0 : 0 ≤ (Fintype.card (IncrementTreeWithEdges n) : ℝ)⁻¹ := by positivity
  have hT0 : ∀ T : IncrementTreeWithEdges n, 0 ≤ allVertexSum n Φ T.1 :=
    fun T => allVertexSum_nonneg h0 T.1
  have hT1 : ∀ T : IncrementTreeWithEdges n,
      allVertexSum n Φ T.1 ≤ ((n + 2 : ℕ) : ℝ) ^ (p + 1) := by
    intro T
    have h := allVertexSum_upper (n := n) h1 T.1
    rwa [card_option_vertex T] at h
  constructor
  · unfold leftDiscreteAverage
    exact mul_nonneg hinv0 (mul_nonneg hcard0 (Finset.sum_nonneg fun T _ => hT0 T))
  · unfold leftDiscreteAverage
    have hsum_le : ∑ T : IncrementTreeWithEdges n, allVertexSum n Φ T.1 ≤
        (Fintype.card (IncrementTreeWithEdges n) : ℝ) * (((n + 2 : ℕ) : ℝ) ^ (p + 1)) := by
      calc
        ∑ T : IncrementTreeWithEdges n, allVertexSum n Φ T.1
            ≤ ∑ _T : IncrementTreeWithEdges n, (((n + 2 : ℕ) : ℝ) ^ (p + 1)) :=
              Finset.sum_le_sum fun T _ => hT1 T
        _ = (Fintype.card (IncrementTreeWithEdges n) : ℝ) *
              (((n + 2 : ℕ) : ℝ) ^ (p + 1)) := by
              simp [Finset.sum_const, nsmul_eq_mul]
    have hmul := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hsum_le hcard0) hinv0
    have hR : (((n + 2 : ℕ) : ℝ)⁻¹) ^ (p + 1) *
        ((Fintype.card (IncrementTreeWithEdges n) : ℝ)⁻¹ *
          ((Fintype.card (IncrementTreeWithEdges n) : ℝ) * (((n + 2 : ℕ) : ℝ) ^ (p + 1)))) = 1 := by
      have hc : (Fintype.card (IncrementTreeWithEdges n) : ℝ) ≠ 0 := by
        exact_mod_cast (Fintype.card_ne_zero : Fintype.card (IncrementTreeWithEdges n) ≠ 0)
      have hn2 : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hc, hn2]
      rw [one_div, ← mul_pow, inv_mul_cancel₀ hn2, one_pow]
    exact hmul.trans_eq hR

private lemma noneVertexSum_one_sub {p n : ℕ} (Φ : BFConfig p → ℝ) (T : IncrementTree) :
    noneVertexSum n (fun z => 1 - Φ z) T =
      ((Fintype.card (Option T.plane.Vertex) : ℝ) ^ p) - noneVertexSum n Φ T := by
  unfold noneVertexSum
  rw [Finset.sum_sub_distrib]
  congr 1
  simp [Finset.sum_const, nsmul_eq_mul]

private lemma rightDiscreteAverage_one_sub {p n : ℕ} (Φ : BFConfig p → ℝ) :
    rightDiscreteAverage n p (fun z => 1 - Φ z) =
      1 - rightDiscreteAverage n p Φ := by
  classical
  unfold rightDiscreteAverage
  have hsum : ∑ T : IncrementTreeWithEdges n,
      noneVertexSum n (fun z => 1 - Φ z) T.1 =
      (Fintype.card (IncrementTreeWithEdges n) : ℝ) * (((n + 2 : ℕ) : ℝ) ^ p) -
        ∑ T : IncrementTreeWithEdges n, noneVertexSum n Φ T.1 := by
    simp_rw [noneVertexSum_one_sub]
    simp_rw [card_option_vertex]
    rw [Finset.sum_sub_distrib]
    congr 1
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [hsum]
  set a : ℝ := ((n + 2 : ℕ) : ℝ)
  set c : ℝ := (Fintype.card (IncrementTreeWithEdges n) : ℝ)
  set S : ℝ := ∑ T : IncrementTreeWithEdges n, noneVertexSum n Φ T.1
  have hgoal : (a⁻¹) ^ p * (c⁻¹ * (c * a ^ p - S)) =
      1 - (a⁻¹) ^ p * (c⁻¹ * S) := by
    have ha0 : a ≠ 0 := by positivity
    have hc0 : c ≠ 0 := by
      dsimp only [c]
      exact_mod_cast (Fintype.card_ne_zero : Fintype.card (IncrementTreeWithEdges n) ≠ 0)
    have hpow : a ^ p * (a⁻¹) ^ p = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ ha0, one_pow]
    have hcp : c * c⁻¹ = 1 := mul_inv_cancel₀ hc0
    calc
      (a⁻¹) ^ p * (c⁻¹ * (c * a ^ p - S))
          = (a ^ p * (a⁻¹) ^ p) * (c * c⁻¹) - (a⁻¹) ^ p * (c⁻¹ * S) := by ring
      _ = 1 - (a⁻¹) ^ p * (c⁻¹ * S) := by rw [hpow, hcp]; ring
  simpa [a, c, S] using hgoal

private lemma rightFinite_one_sub {p n : ℕ} {K : NNReal} {Φ : BFConfig p → ℝ}
    (hLip : LipschitzWith K Φ) (h0 : ∀ z, 0 ≤ Φ z) (h1 : ∀ z, Φ z ≤ 1) :
    rightFinite n p (fun z => 1 - Φ z) = 1 - rightFinite n p Φ := by
  classical
  unfold rightFinite
  have hinner : ∀ T : IncrementTreeWithEdges n,
      (∫ t : Fin p → I, (1 - Φ (rightEval (T.scaledTriple, t))) ∂volume) =
        1 - ∫ t : Fin p → I, Φ (rightEval (T.scaledTriple, t)) ∂volume := by
    intro T
    have hInt : Integrable (fun t : Fin p → I => Φ (rightEval (T.scaledTriple, t))) volume :=
      integrable_rightEval_fixed hLip.continuous h0 h1 T.scaledTriple
    rw [integral_sub (integrable_const (1 : ℝ)) hInt, integral_const]
    simp [Measure.real]
  simp_rw [hinner]
  rw [integral_sub (integrable_const (1 : ℝ)) Integrable.of_finite, integral_const]
  simp [Measure.real]

private theorem finiteComparison {p n : ℕ} (hn : 1 ≤ n) {K : NNReal} {Φ : BFConfig p → ℝ}
    (hLip : LipschitzWith K Φ) (h0 : ∀ z, 0 ≤ Φ z) (h1 : ∀ z, Φ z ≤ 1) :
    leftFinite n p Φ ≤ rightFinite n p Φ +
      (12 * (K : ℝ) * distanceScale n + (1 + 2 / (n : ℝ)) ^ (p + 1) - 1) := by
  classical
  set D := 6 * (K : ℝ) * distanceScale n
  set α := (1 + 2 / (n : ℝ)) ^ (p + 1)
  set β := (1 + 2 / (n : ℝ)) ^ p
  set A := leftDiscreteAverage n p Φ
  have hAeq : leftDiscreteAverage n p Φ = rightDiscreteAverage n p Φ :=
    leftDiscreteAverage_eq_rightDiscreteAverage hn h0
  have hL := leftAverageBound hn hLip h0 h1
  have hΨ0 : ∀ z, 0 ≤ (fun z => 1 - Φ z) z := fun z => by dsimp; linarith [h1 z]
  have hΨ1 : ∀ z, (fun z => 1 - Φ z) z ≤ 1 := fun z => by dsimp; linarith [h0 z]
  have hLipΨ : LipschitzWith K (fun z => 1 - Φ z) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have h := hLip.dist_le_mul x y
    rw [Real.dist_eq] at h ⊢
    rw [show (1 - Φ x) - (1 - Φ y) = -(Φ x - Φ y) by ring, abs_neg]
    exact h
  have hR' := rightAverageBound hn hLipΨ hΨ0 hΨ1
  have hRone := rightFinite_one_sub (p := p) (n := n) hLip h0 h1
  have hDone := rightDiscreteAverage_one_sub (p := p) (n := n) Φ
  have hAeqΨ : rightDiscreteAverage n p (fun z => 1 - Φ z) = 1 - A := by
    rw [hDone]
    have hAeq' : rightDiscreteAverage n p Φ = A := hAeq.symm
    rw [hAeq']
  rw [hRone] at hR'
  have hR'n : 1 - rightFinite n p Φ ≤
      D + β * rightDiscreteAverage n p (fun z => 1 - Φ z) := by
    simpa [D, β, rightDiscreteAverage, mul_assoc] using hR'
  rw [hAeqΨ] at hR'n
  have hbase1 : 1 ≤ 1 + 2 / (n : ℝ) := by
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have h2 : 0 ≤ 2 / (n : ℝ) := by positivity
    linarith
  have hpowle : β ≤ α := by
    dsimp only [α, β]
    exact pow_le_pow_right₀ hbase1 (Nat.le_succ p)
  have hαβ : 0 ≤ α - β := sub_nonneg.mpr hpowle
  have hA0 : 0 ≤ A := (leftDiscreteAverage_mem_Icc (p := p) (n := n) h0 h1).1
  have hA1 : A ≤ 1 := (leftDiscreteAverage_mem_Icc (p := p) (n := n) h0 h1).2
  have hL' : leftFinite n p Φ ≤ D + α * A := by
    simpa [D, α, A, leftDiscreteAverage, mul_assoc] using hL
  have hR'' : 1 - rightFinite n p Φ ≤ D + β * (1 - A) := by
    simpa [D, β] using hR'n
  have hmulA : (α - β) * A ≤ α - β := by
    nlinarith
  have hfin : leftFinite n p Φ - rightFinite n p Φ ≤ 2 * D + β - 1 + (α - β) := by
    linarith
  have hfin' : leftFinite n p Φ - rightFinite n p Φ ≤ 2 * D + α - 1 := by
    linarith
  have hfinal : leftFinite n p Φ ≤ rightFinite n p Φ +
      (12 * (K : ℝ) * distanceScale n + (1 + 2 / (n : ℝ)) ^ (p + 1) - 1) := by
    have h2D : 2 * D = 12 * (K : ℝ) * distanceScale n := by dsimp only [D]; ring
    rw [h2D] at hfin'
    linarith
  exact hfinal

private noncomputable def leftLimitMeasure (π : ProbabilityMeasure BFTriple) (p : ℕ) :
    Measure (BFConfig p) :=
  ((π : Measure BFTriple).prod (volume : Measure (I × (Fin p → I)))).map (@leftEval p)

private noncomputable def rightLimitMeasure (π : ProbabilityMeasure BFTriple) (p : ℕ) :
    Measure (BFConfig p) :=
  ((π : Measure BFTriple).prod (volume : Measure (Fin p → I))).map (@rightEval p)

private instance instIsProbabilityMeasureLeftLimitMeasure (π : ProbabilityMeasure BFTriple)
    (p : ℕ) : IsProbabilityMeasure (leftLimitMeasure π p) := by
  unfold leftLimitMeasure
  infer_instance

private instance instIsProbabilityMeasureRightLimitMeasure (π : ProbabilityMeasure BFTriple)
    (p : ℕ) : IsProbabilityMeasure (rightLimitMeasure π p) := by
  unfold rightLimitMeasure
  infer_instance

private lemma leftFinite_eq_integral {p n : ℕ} {K : NNReal} {Φ : BFConfig p → ℝ}
    (hLip : LipschitzWith K Φ) (h0 : ∀ z, 0 ≤ Φ z) (h1 : ∀ z, Φ z ≤ 1) :
    leftFinite n p Φ =
      ∫ x : BFTriple,
        (∫ z : I × (Fin p → I), Φ (leftEval (x, z)) ∂volume)
        ∂(scaledTripleLaw n : Measure BFTriple) := by
  classical
  unfold leftFinite
  rw [scaledTripleLaw, ProbabilityMeasure.toMeasure_map]
  rw [integral_map (Measurable.of_discrete.aemeasurable)
    ((continuous_leftIntegral hLip h0 h1).aestronglyMeasurable)]

private lemma rightFinite_eq_integral {p n : ℕ} {K : NNReal} {Φ : BFConfig p → ℝ}
    (hLip : LipschitzWith K Φ) (h0 : ∀ z, 0 ≤ Φ z) (h1 : ∀ z, Φ z ≤ 1) :
    rightFinite n p Φ =
      ∫ x : BFTriple,
        (∫ t : Fin p → I, Φ (rightEval (x, t)) ∂volume)
        ∂(scaledTripleLaw n : Measure BFTriple) := by
  classical
  unfold rightFinite
  rw [scaledTripleLaw, ProbabilityMeasure.toMeasure_map]
  rw [integral_map (Measurable.of_discrete.aemeasurable)
    ((continuous_rightIntegral hLip h0 h1).aestronglyMeasurable)]

private noncomputable def leftIntegralBC {p : ℕ} {K : NNReal} {Φ : BFConfig p → ℝ}
    (hLip : LipschitzWith K Φ) (h0 : ∀ z, 0 ≤ Φ z) (h1 : ∀ z, Φ z ≤ 1) :
    BFTriple →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x : BFTriple => ∫ z : I × (Fin p → I), Φ (leftEval (x, z)) ∂volume,
      continuous_leftIntegral hLip h0 h1⟩
    1 (fun x y => by
      rw [Real.dist_eq]
      change |(∫ z : I × (Fin p → I), Φ (leftEval (x, z)) ∂volume) -
          (∫ z : I × (Fin p → I), Φ (leftEval (y, z)) ∂volume)| ≤ 1
      have hx : 0 ≤ ∫ z : I × (Fin p → I), Φ (leftEval (x, z)) ∂volume ∧
          ∫ z : I × (Fin p → I), Φ (leftEval (x, z)) ∂volume ≤ 1 :=
        integral_mem_Icc (fun z => h0 _) (fun z => h1 _)
          (integrable_leftEval_fixed hLip.continuous h0 h1 x)
      have hy : 0 ≤ ∫ z : I × (Fin p → I), Φ (leftEval (y, z)) ∂volume ∧
          ∫ z : I × (Fin p → I), Φ (leftEval (y, z)) ∂volume ≤ 1 :=
        integral_mem_Icc (fun z => h0 _) (fun z => h1 _)
          (integrable_leftEval_fixed hLip.continuous h0 h1 y)
      rw [abs_le]
      constructor <;> linarith)

private noncomputable def rightIntegralBC {p : ℕ} {K : NNReal} {Φ : BFConfig p → ℝ}
    (hLip : LipschitzWith K Φ) (h0 : ∀ z, 0 ≤ Φ z) (h1 : ∀ z, Φ z ≤ 1) :
    BFTriple →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x : BFTriple => ∫ t : Fin p → I, Φ (rightEval (x, t)) ∂volume,
      continuous_rightIntegral hLip h0 h1⟩
    1 (fun x y => by
      rw [Real.dist_eq]
      change |(∫ t : Fin p → I, Φ (rightEval (x, t)) ∂volume) -
          (∫ t : Fin p → I, Φ (rightEval (y, t)) ∂volume)| ≤ 1
      have hx : 0 ≤ ∫ t : Fin p → I, Φ (rightEval (x, t)) ∂volume ∧
          ∫ t : Fin p → I, Φ (rightEval (x, t)) ∂volume ≤ 1 :=
        integral_mem_Icc (fun t => h0 _) (fun t => h1 _)
          (integrable_rightEval_fixed hLip.continuous h0 h1 x)
      have hy : 0 ≤ ∫ t : Fin p → I, Φ (rightEval (y, t)) ∂volume ∧
          ∫ t : Fin p → I, Φ (rightEval (y, t)) ∂volume ≤ 1 :=
        integral_mem_Icc (fun t => h0 _) (fun t => h1 _)
          (integrable_rightEval_fixed hLip.continuous h0 h1 y)
      rw [abs_le]
      constructor <;> linarith)

private lemma tendsto_distanceScale : Tendsto distanceScale atTop (𝓝 0) := by
  have hbase : Tendsto (fun n : ℕ => (9 / 8 : ℝ) * (1 / (n : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (9 / 8 : ℝ)
  have hbase' : Tendsto (fun n : ℕ => 9 / (8 * (n : ℝ))) atTop (𝓝 0) := by
    refine hbase.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
    field_simp [hn0]
  have hpow := hbase'.rpow_const_nhds_zero (p := (1 / 4 : ℝ)) (by norm_num)
  change Tendsto (fun n : ℕ => (9 / (8 * (n : ℝ))) ^ (1 / 4 : ℝ)) atTop (𝓝 0)
  simpa only [one_div] using hpow

private lemma tendsto_finiteError (K : NNReal) (p : ℕ) :
    Tendsto (fun n : ℕ => 12 * (K : ℝ) * distanceScale n +
      (1 + 2 / (n : ℝ)) ^ (p + 1) - 1) atTop (𝓝 0) := by
  have hdist : Tendsto (fun n : ℕ => 12 * (K : ℝ) * distanceScale n) atTop (𝓝 0) := by
    have h := tendsto_distanceScale.const_mul (12 * (K : ℝ))
    simpa using h
  have hdiv : Tendsto (fun n : ℕ => 2 / (n : ℝ)) atTop (𝓝 0) := by
    have h := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 : ℝ)
    simpa [div_eq_mul_inv] using h
  have hbase : Tendsto (fun n : ℕ => 1 + 2 / (n : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.add hdiv)
  have hpow : Tendsto (fun n : ℕ => (1 + 2 / (n : ℝ)) ^ (p + 1)) atTop (𝓝 1) := by
    simpa using hbase.pow (p + 1)
  have hsum := hdist.add hpow
  have hsub := hsum.sub_const 1
  simpa using hsub

private lemma integral_leftLimitMeasure (π : ProbabilityMeasure BFTriple) (p : ℕ)
    {K : NNReal} {Φ : BFConfig p → ℝ} (hLip : LipschitzWith K Φ)
    (h0 : ∀ z, 0 ≤ Φ z) (h1 : ∀ z, Φ z ≤ 1) :
    ∫ z, Φ z ∂(leftLimitMeasure π p) =
      ∫ x : BFTriple,
        (∫ z : I × (Fin p → I), Φ (leftEval (x, z)) ∂volume)
        ∂(π : Measure BFTriple) := by
  have hcont : Continuous fun x : BFTriple × (I × (Fin p → I)) => Φ (leftEval x) :=
    hLip.continuous.comp continuous_leftEval
  have hInt : Integrable (fun x : BFTriple × (I × (Fin p → I)) => Φ (leftEval x))
      ((π : Measure BFTriple).prod (volume : Measure (I × (Fin p → I)))) := by
    refine Integrable.of_bound hcont.aestronglyMeasurable 1 (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 _)]
    exact h1 _
  unfold leftLimitMeasure
  rw [integral_map (continuous_leftEval.measurable.aemeasurable)
    hLip.continuous.aestronglyMeasurable]
  rw [integral_prod _ hInt]

private lemma integral_rightLimitMeasure (π : ProbabilityMeasure BFTriple) (p : ℕ)
    {K : NNReal} {Φ : BFConfig p → ℝ} (hLip : LipschitzWith K Φ)
    (h0 : ∀ z, 0 ≤ Φ z) (h1 : ∀ z, Φ z ≤ 1) :
    ∫ z, Φ z ∂(rightLimitMeasure π p) =
      ∫ x : BFTriple,
        (∫ t : Fin p → I, Φ (rightEval (x, t)) ∂volume)
        ∂(π : Measure BFTriple) := by
  have hcont : Continuous fun x : BFTriple × (Fin p → I) => Φ (rightEval x) :=
    hLip.continuous.comp continuous_rightEval
  have hInt : Integrable (fun x : BFTriple × (Fin p → I) => Φ (rightEval x))
      ((π : Measure BFTriple).prod (volume : Measure (Fin p → I))) := by
    refine Integrable.of_bound hcont.aestronglyMeasurable 1 (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 _)]
    exact h1 _
  unfold rightLimitMeasure
  rw [integral_map (continuous_rightEval.measurable.aemeasurable)
    hLip.continuous.aestronglyMeasurable]
  rw [integral_prod _ hInt]

private lemma integral_one_sub_leftLimitMeasure (π : ProbabilityMeasure BFTriple) (p : ℕ)
    {K : NNReal} {Φ : BFConfig p → ℝ} (hLip : LipschitzWith K Φ)
    (h0 : ∀ z, 0 ≤ Φ z) (h1 : ∀ z, Φ z ≤ 1) :
    ∫ z, (1 - Φ z) ∂(leftLimitMeasure π p) =
      1 - ∫ z, Φ z ∂(leftLimitMeasure π p) := by
  have hInt : Integrable Φ (leftLimitMeasure π p) := by
    refine Integrable.of_bound hLip.continuous.aestronglyMeasurable 1 (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 _)]
    exact h1 _
  rw [integral_sub (integrable_const (1 : ℝ)) hInt, integral_const]
  simp [Measure.real]

private lemma integral_one_sub_rightLimitMeasure (π : ProbabilityMeasure BFTriple) (p : ℕ)
    {K : NNReal} {Φ : BFConfig p → ℝ} (hLip : LipschitzWith K Φ)
    (h0 : ∀ z, 0 ≤ Φ z) (h1 : ∀ z, Φ z ≤ 1) :
    ∫ z, (1 - Φ z) ∂(rightLimitMeasure π p) =
      1 - ∫ z, Φ z ∂(rightLimitMeasure π p) := by
  have hInt : Integrable Φ (rightLimitMeasure π p) := by
    refine Integrable.of_bound hLip.continuous.aestronglyMeasurable 1 (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 _)]
    exact h1 _
  rw [integral_sub (integrable_const (1 : ℝ)) hInt, integral_const]
  simp [Measure.real]

private lemma lipschitzOneSub {X : Type*} [PseudoMetricSpace X] {K : NNReal}
    {Φ : X → ℝ} (h : LipschitzWith K Φ) :
    LipschitzWith K (fun z => 1 - Φ z) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have hd := h.dist_le_mul x y
  rw [Real.dist_eq] at hd ⊢
  rw [show (1 - Φ x) - (1 - Φ y) = -(Φ x - Φ y) by ring, abs_neg]
  exact hd

private lemma limit_le {π : ProbabilityMeasure BFTriple} (h : IsScaledTripleLimit π) (p : ℕ)
    {K : NNReal} {Φ : BFConfig p → ℝ} (hLip : LipschitzWith K Φ)
    (h0 : ∀ z, 0 ≤ Φ z) (h1 : ∀ z, Φ z ≤ 1) :
    ∫ z, Φ z ∂(leftLimitMeasure π p) ≤ ∫ z, Φ z ∂(rightLimitMeasure π p) := by
  classical
  obtain ⟨φ, hφ, hlim⟩ := h
  have hconvL := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim)
    (leftIntegralBC hLip h0 h1)
  have hconvR := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim)
    (rightIntegralBC hLip h0 h1)
  have hEqL : ∀ᶠ k in atTop,
      (∫ x, (leftIntegralBC hLip h0 h1 : BFTriple → ℝ) x
        ∂(scaledTripleLaw (φ k) : Measure BFTriple)) = leftFinite (φ k) p Φ :=
    Eventually.of_forall fun k => by
      rw [leftFinite_eq_integral hLip h0 h1]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      rfl
  have hEqR : ∀ᶠ k in atTop,
      (∫ x, (rightIntegralBC hLip h0 h1 : BFTriple → ℝ) x
        ∂(scaledTripleLaw (φ k) : Measure BFTriple)) = rightFinite (φ k) p Φ :=
    Eventually.of_forall fun k => by
      rw [rightFinite_eq_integral hLip h0 h1]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      rfl
  have hLlim := hconvL.congr' hEqL
  have hRlim := hconvR.congr' hEqR
  have hErr : Tendsto (fun k : ℕ => 12 * (K : ℝ) * distanceScale (φ k) +
      (1 + 2 / (φ k : ℝ)) ^ (p + 1) - 1) atTop (𝓝 0) :=
    (tendsto_finiteError K p).comp hφ.tendsto_atTop
  have hglim : Tendsto (fun k : ℕ => rightFinite (φ k) p Φ +
      (12 * (K : ℝ) * distanceScale (φ k) +
        (1 + 2 / (φ k : ℝ)) ^ (p + 1) - 1)) atTop
      (𝓝 ((∫ x, (rightIntegralBC hLip h0 h1 : BFTriple → ℝ) x
        ∂(π : Measure BFTriple)) + 0)) :=
    hRlim.add hErr
  have hle_ev : ∀ᶠ k in atTop, leftFinite (φ k) p Φ ≤
      rightFinite (φ k) p Φ + (12 * (K : ℝ) * distanceScale (φ k) +
        (1 + 2 / (φ k : ℝ)) ^ (p + 1) - 1) := by
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop 1)] with k hk
    exact finiteComparison hk hLip h0 h1
  have hle := le_of_tendsto_of_tendsto hLlim hglim hle_ev
  simp only [add_zero] at hle
  rw [integral_leftLimitMeasure π p hLip h0 h1,
    integral_rightLimitMeasure π p hLip h0 h1]
  simpa [leftIntegralBC, rightIntegralBC] using hle

private theorem integral_eq_of_lipschitz {π : ProbabilityMeasure BFTriple}
    (h : IsScaledTripleLimit π) (p : ℕ) {K : NNReal} {Φ : BFConfig p → ℝ}
    (hLip : LipschitzWith K Φ) (h0 : ∀ z, 0 ≤ Φ z) (h1 : ∀ z, Φ z ≤ 1) :
    ∫ z, Φ z ∂(leftLimitMeasure π p) = ∫ z, Φ z ∂(rightLimitMeasure π p) := by
  have hle := limit_le h p hLip h0 h1
  have hΨ0 : ∀ z, 0 ≤ (fun z => 1 - Φ z) z := fun z => by dsimp; linarith [h1 z]
  have hΨ1 : ∀ z, (fun z => 1 - Φ z) z ≤ 1 := fun z => by dsimp; linarith [h0 z]
  have hge := limit_le h p (lipschitzOneSub hLip) hΨ0 hΨ1
  rw [integral_one_sub_leftLimitMeasure π p hLip h0 h1,
    integral_one_sub_rightLimitMeasure π p hLip h0 h1] at hge
  linarith

private theorem measure_eq_of_lipschitz_integral {π : ProbabilityMeasure BFTriple}
    (h : IsScaledTripleLimit π) (p : ℕ) :
    leftLimitMeasure π p = rightLimitMeasure π p := by
  classical
  set μ := leftLimitMeasure π p
  set ν := rightLimitMeasure π p
  have hclosed : ∀ F : Set (BFConfig p), IsClosed F → μ F = ν F := by
    intro F hF
    let δ : ℕ → ℝ := fun n => (1 : ℝ) / (n + 1)
    have hδpos : ∀ n : ℕ, 0 < δ n := fun n => by dsimp [δ]; positivity
    have hδlim : Tendsto δ atTop (𝓝 0) := by
      dsimp [δ]
      simpa [Nat.cast_add, Nat.cast_one] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    let g : ℕ → BFConfig p → ℝ := fun n z =>
      (thickenedIndicator (hδpos n) F z : ℝ)
    have hglip : ∀ n, LipschitzWith ((δ n).toNNReal)⁻¹ (g n) := by
      intro n
      have hlip := (NNReal.isometry_coe.lipschitzWith).comp
        (lipschitzWith_thickenedIndicator (hδpos n) F)
      simpa [g, Function.comp_def] using hlip
    have hg0 : ∀ n z, 0 ≤ g n z := fun n z => by
      dsimp only [g]
      exact NNReal.coe_nonneg _
    have hg1 : ∀ n z, g n z ≤ 1 := fun n z => by
      dsimp only [g]
      exact_mod_cast thickenedIndicator_le_one (hδpos n) F z
    have heq (n : ℕ) : ∫ z, g n z ∂μ = ∫ z, g n z ∂ν :=
      integral_eq_of_lipschitz h p (hglip n) (hg0 n) (hg1 n)
    have hμlim : Tendsto (fun n : ℕ => ∫ z, g n z ∂μ) atTop (𝓝 (μ.real F)) :=
      tendsto_integral_thickenedIndicator_of_isClosed μ hF hδpos hδlim
    have hνlim : Tendsto (fun n : ℕ => ∫ z, g n z ∂ν) atTop (𝓝 (ν.real F)) :=
      tendsto_integral_thickenedIndicator_of_isClosed ν hF hδpos hδlim
    have hfun_eq : (fun n : ℕ => ∫ z, g n z ∂μ) = fun n => ∫ z, g n z ∂ν := by
      funext n
      exact heq n
    have hμlim' : Tendsto (fun n : ℕ => ∫ z, g n z ∂μ) atTop (𝓝 (ν.real F)) := by
      rw [hfun_eq]
      exact hνlim
    have hreal : μ.real F = ν.real F := tendsto_nhds_unique hμlim hμlim'
    have hreal' : (μ F).toReal = (ν F).toReal := by
      simpa [Measure.real_def] using hreal
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ F) (measure_ne_top ν F)).mp hreal'
  apply ext_of_generate_finite (C := {s : Set (BFConfig p) | IsClosed s}) ?_ isPiSystem_isClosed
  · exact fun F hF => hclosed F hF
  · exact hclosed Set.univ isClosed_univ
  · rw [BorelSpace.measurable_eq (α := BFConfig p), borel_eq_generateFrom_isClosed]

/-- **The labels seen from their minimum have the law of the distances from a uniform point.** In a
limit of the rescaled contour, labels and distances, take uniform times `s, t 0, …, t (p - 1)`,
independent of each other and of the limit. The distances from `s` to the `t i` and the distances
between the `t i` have the same joint law as the labels of the `t i` minus the least label and the
distances between the `t i`. -/
theorem IsScaledTripleLimit.map_dist_eq_map_label
    {π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))}
    (h : IsScaledTripleLimit π) (p : ℕ) :
    ((π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))).prod
        (volume : Measure (I × (Fin p → I)))).map
        (fun x => ((fun i => x.1.2.2 (x.2.1, x.2.2 i),
          fun i j => x.1.2.2 (x.2.2 i, x.2.2 j)) :
            (Fin p → ℝ) × (Fin p → Fin p → ℝ))) =
      ((π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))).prod
        (volume : Measure (Fin p → I))).map
        (fun x => ((fun i => x.1.2.1 (x.2 i) - ⨅ r, x.1.2.1 r,
          fun i j => x.1.2.2 (x.2 i, x.2 j)) :
            (Fin p → ℝ) × (Fin p → Fin p → ℝ))) := by
  change leftLimitMeasure π p = rightLimitMeasure π p
  exact measure_eq_of_lipschitz_integral h p

end BrownianMap

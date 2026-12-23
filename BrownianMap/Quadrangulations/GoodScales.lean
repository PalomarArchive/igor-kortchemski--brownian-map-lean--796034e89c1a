/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Quadrangulations.BlockPath
public import BrownianMap.Quadrangulations.DecoratedChain
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Success of a block and many scales

Success of a block at a scale, and exponential decay of the probability that none of many
well-separated scales is good.
-/

@[expose] public section

open scoped ENNReal
open scoped Classical

namespace BrownianMap
namespace SpineChain

/-- The labels of the tree, relative to its root, exceed `-d`. -/
def Shallow (d : ℝ) (T : IncrementTree) : Prop :=
  ∀ y ∈ T.vertexLabels 0, -d < (y : ℝ)

/-- The decorated path from `z` succeeds at scale `R`: one eligible index carries a tree of `G`,
and the other trees are shallow. -/
def BlockParam.Success (θ : BlockParam) (c R : ℝ) (G : Set IncrementTree) (z : ℕ)
    (q : List (IncrementTree × ℕ)) : Prop :=
  ∃ i, ∃ hi : i < q.length, θ.Eligible R (z :: q.map Prod.snd) i ∧ q[i].1 ∈ G ∧
    ∀ j, ∀ hj : j < q.length, j ≠ i → Shallow (c * R) q[j].1

private lemma shallow_iff_allPos {d : ℝ} (hd : 0 < d) (T : IncrementTree) :
    Shallow d T ↔ T.AllPos (⌈d⌉₊ : ℤ) := by
  let k : ℕ := ⌈d⌉₊
  have hk_le : d ≤ (k : ℝ) := Nat.le_ceil d
  have hk_lt : (k : ℝ) < d + 1 := Nat.ceil_lt_add_one hd.le
  have hmap : T.vertexLabels (k : ℤ) = (T.vertexLabels 0).map (· + (k : ℤ)) := by
    simpa using T.vertexLabels_add 0 (k : ℤ)
  rw [IncrementTree.AllPos, hmap]
  constructor
  · intro h z hz
    rcases Multiset.mem_map.mp hz with ⟨y, hy, rfl⟩
    have hyR : (-d : ℝ) < (y : ℝ) := h y hy
    by_contra hnot
    have hyz : (y + (k : ℤ)) ≤ 0 := le_of_not_gt hnot
    have hy_le : y ≤ -(k : ℤ) := by omega
    have hyRle : (y : ℝ) ≤ -(k : ℝ) := by exact_mod_cast hy_le
    linarith
  · intro h y hy
    have hpos : (0 : ℤ) < y + (k : ℤ) := by
      exact h (y + (k : ℤ)) (Multiset.mem_map.mpr ⟨y, hy, rfl⟩)
    have h1 : (1 : ℝ) ≤ (y : ℝ) + (k : ℝ) := by
      have : (1 : ℤ) ≤ y + (k : ℤ) := by omega
      exact_mod_cast this
    linarith

private lemma tsum_prod_fun (n : ℕ) (f : IncrementTree → ℝ≥0∞) :
    (∑' T : Fin n → IncrementTree, ∏ i, f (T i)) = (∑' T : IncrementTree, f T) ^ n := by
  induction n with
  | zero =>
      rw [tsum_eq_single (fun i : Fin 0 => i.elim0)]
      · simp
      · intro T hT
        exfalso
        apply hT
        funext i
        exact i.elim0
  | succ n ih =>
      let e : (IncrementTree × (Fin n → IncrementTree)) ≃ (Fin (n + 1) → IncrementTree) :=
        Fin.consEquiv (fun _ : Fin (n + 1) => IncrementTree)
      rw [← e.tsum_eq, ENNReal.tsum_prod']
      have hval (p : IncrementTree × (Fin n → IncrementTree)) :
          (∏ i : Fin (n + 1), f ((e p) i)) =
            f p.1 * ∏ i : Fin n, f (p.2 i) := by
        rcases p with ⟨x, U⟩
        have he : e (x, U) = Fin.cons x U := rfl
        rw [he, Fin.prod_univ_succ]
        simp
      simp_rw [hval]
      simp_rw [ENNReal.tsum_mul_left]
      rw [ENNReal.tsum_mul_right, ih, pow_succ']

private lemma tsum_prod_weight_single_event {n : ℕ} (i : Fin (n + 1))
    (P Q : IncrementTree → Prop) (w : IncrementTree → ℝ≥0∞) :
    (∑' T : Fin (n + 1) → IncrementTree,
      if P (T i) ∧ ∀ j, j ≠ i → Q (T j) then ∏ k, w (T k) else 0) =
      (∑' T : IncrementTree, if P T then w T else 0) *
        (∑' T : IncrementTree, if Q T then w T else 0) ^ n := by
  classical
  let e : (IncrementTree × (Fin n → IncrementTree)) ≃ (Fin (n + 1) → IncrementTree) :=
    Fin.insertNthEquiv (fun _ : Fin (n + 1) => IncrementTree) i
  have hpred (t : IncrementTree) (U : Fin n → IncrementTree) :
      (P ((e (t, U)) i) ∧ ∀ j, j ≠ i → Q ((e (t, U)) j)) ↔
        (P t ∧ ∀ k, Q (U k)) := by
    have he : e (t, U) = i.insertNth t U := rfl
    rw [he]
    constructor
    · rintro ⟨hP, hQ⟩
      refine ⟨by simpa using hP, fun k => by simpa using hQ (i.succAbove k) (Fin.succAbove_ne i k)⟩
    · rintro ⟨hP, hQ⟩
      refine ⟨by simpa using hP, fun j hji => ?_⟩
      rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩
      · exact (hji rfl).elim
      · simpa using hQ k
  have hprod (t : IncrementTree) (U : Fin n → IncrementTree) :
      (∏ k, w ((e (t, U)) k)) = w t * ∏ k, w (U k) := by
    have he : e (t, U) = i.insertNth t U := rfl
    rw [he, Fin.prod_univ_succAbove _ i]
    simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  have hfactor (t : IncrementTree) (U : Fin n → IncrementTree) :
      (if P t ∧ ∀ k, Q (U k) then w t * ∏ k, w (U k) else 0) =
        (if P t then w t else 0) * ∏ k, (if Q (U k) then w (U k) else 0) := by
    by_cases hP : P t
    · by_cases hQ : ∀ k, Q (U k)
      · simp [hP, hQ]
      · push Not at hQ
        rcases hQ with ⟨k, hk⟩
        have hprodzero : (∏ k, (if Q (U k) then w (U k) else 0)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ k) (by rw [ite_eq_right hk])
        rw [ite_eq_right (fun h => hk (h.2 k)), ite_eq_left hP, hprodzero, mul_zero]
    · simp [hP]
  rw [← e.tsum_eq]
  simp_rw [hpred, hprod, hfactor]
  rw [ENNReal.tsum_prod']
  simp_rw [ENNReal.tsum_mul_left]
  simp_rw [tsum_prod_fun n (fun T => if Q T then w T else 0)]
  rw [ENNReal.tsum_mul_right]

private lemma tsum_prod_weight_single_event_pos {n : ℕ} (hn : 0 < n) (i : Fin n)
    (P Q : IncrementTree → Prop) (w : IncrementTree → ℝ≥0∞) :
    (∑' T : Fin n → IncrementTree,
      if P (T i) ∧ ∀ j, j ≠ i → Q (T j) then ∏ k, w (T k) else 0) =
      (∑' T : IncrementTree, if P T then w T else 0) *
        (∑' T : IncrementTree, if Q T then w T else 0) ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  exact tsum_prod_weight_single_event i P Q w

private lemma ennreal_tsum_finset_sum {α β : Type*} (s : Finset α)
    (f : α → β → ℝ≥0∞) :
    (∑' b, ∑ a ∈ s, f a b) = ∑ a ∈ s, ∑' b, f a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [ENNReal.tsum_add, ih]

private lemma tsum_prod_weight_event_finset {n : ℕ} (hn : 0 < n)
    (J : Finset (Fin n)) (P Q : IncrementTree → Prop)
    (w : IncrementTree → ℝ≥0∞) (hdisj : ∀ T, P T → ¬ Q T) :
    (∑' T : Fin n → IncrementTree,
      if (∃ i ∈ J, P (T i) ∧ ∀ j, j ≠ i → Q (T j)) then ∏ k, w (T k) else 0) =
      (J.card : ℝ≥0∞) * (∑' T : IncrementTree, if P T then w T else 0) *
        (∑' T : IncrementTree, if Q T then w T else 0) ^ (n - 1) := by
  classical
  let E : Fin n → (Fin n → IncrementTree) → Prop :=
    fun i T => P (T i) ∧ ∀ j, j ≠ i → Q (T j)
  change (∑' T : Fin n → IncrementTree,
      if (∃ i ∈ J, E i T) then ∏ k, w (T k) else 0) =
    (J.card : ℝ≥0∞) * (∑' T : IncrementTree, if P T then w T else 0) *
      (∑' T : IncrementTree, if Q T then w T else 0) ^ (n - 1)
  have hpoint (T : Fin n → IncrementTree) :
      (if (∃ i ∈ J, E i T) then ∏ k, w (T k) else 0) =
        ∑ i ∈ J, (if E i T then ∏ k, w (T k) else 0) := by
    by_cases h : ∃ i ∈ J, E i T
    · obtain ⟨i₀, hi₀, hE₀⟩ := h
      rw [ite_eq_left (show ∃ i ∈ J, E i T from ⟨i₀, hi₀, hE₀⟩), Finset.sum_eq_single i₀]
      · rw [ite_eq_left hE₀]
      · intro i hi hne
        have hnot : ¬ E i T := by
          intro hEi
          exact hdisj (T i) hEi.1 (hE₀.2 i hne)
        rw [ite_eq_right hnot]
      · intro hnot
        exact (hnot hi₀).elim
    · have hall : ∀ i ∈ J, ¬ E i T := fun i hi hEi => h ⟨i, hi, hEi⟩
      rw [ite_eq_right h]
      exact (Finset.sum_eq_zero fun i hi => by rw [ite_eq_right (hall i hi)]).symm
  simp_rw [hpoint]
  rw [ennreal_tsum_finset_sum]
  change (∑ i ∈ J, ∑' T : Fin n → IncrementTree,
      if P (T i) ∧ ∀ j, j ≠ i → Q (T j) then ∏ k, w (T k) else 0) = _
  trans ∑ i ∈ J, ((∑' T : IncrementTree, if P T then w T else 0) *
      (∑' T : IncrementTree, if Q T then w T else 0) ^ (n - 1))
  · apply Finset.sum_congr rfl
    intro i hi
    exact tsum_prod_weight_single_event_pos hn i P Q w
  rw [Finset.sum_const, nsmul_eq_mul]
  ring

private lemma map_snd_ofFn_dec (p : List ℕ) (T : Fin p.length → IncrementTree) :
    (List.ofFn fun i : Fin p.length => (T i, p.get i)).map Prod.snd = p := by
  rw [List.map_ofFn]
  simp [Function.comp_def]

private lemma success_ofFn_iff (θ : BlockParam) {c R : ℝ} {G : Set IncrementTree} {z : ℕ}
    {p : List ℕ} (T : Fin p.length → IncrementTree) :
    θ.Success c R G z (List.ofFn fun i : Fin p.length => (T i, p.get i)) ↔
      ∃ i : Fin p.length, θ.Eligible R (z :: p) i.1 ∧ T i ∈ G ∧
        ∀ j : Fin p.length, j ≠ i → Shallow (c * R) (T j) := by
  classical
  let q : List (IncrementTree × ℕ) := List.ofFn fun i : Fin p.length => (T i, p.get i)
  have hqlen : q.length = p.length := by simp [q]
  have hqmap : q.map Prod.snd = p := map_snd_ofFn_dec p T
  change θ.Success c R G z q ↔ _
  constructor
  · rintro ⟨i, hi, hel, hmem, hsh⟩
    have hi' : i < p.length := by simpa [hqlen] using hi
    refine ⟨⟨i, hi'⟩, ?_, ?_, ?_⟩
    · have hel' : θ.Eligible R (z :: q.map Prod.snd) i := hel
      rw [hqmap] at hel'
      exact hel'
    · have hget : q[i] = (T ⟨i, hi'⟩, p.get ⟨i, hi'⟩) := by
        simp [q, List.getElem_ofFn]
      simpa [hget] using hmem
    · intro j hji
      have hj' : j.1 < p.length := j.2
      have hget : q[j.1] = (T j, p.get j) := by
        simp [q, List.getElem_ofFn]
      have hne : j.1 ≠ i := fun h => hji (Fin.ext h)
      have hjq : j.1 < q.length := by rw [hqlen]; exact hj'
      simpa [hget] using hsh j.1 hjq hne
  · rintro ⟨i, hel, hmem, hsh⟩
    refine ⟨i.1, by simp [hqlen], ?_, ?_, ?_⟩
    · rw [hqmap]
      exact hel
    · have hget : q[i.1] = (T i, p.get i) := by
        simp [q, List.getElem_ofFn]
      simpa [hget] using hmem
    · intro j hj hne
      have hj' : j < p.length := by simpa [hqlen] using hj
      have hget : q[j] = (T ⟨j, hj'⟩, p.get ⟨j, hj'⟩) := by
        simp [q, List.getElem_ofFn]
      have hfin : (⟨j, hj'⟩ : Fin p.length) ≠ i := fun h => hne (congrArg Fin.val h)
      simpa [hget] using hsh ⟨j, hj'⟩ hfin

private lemma card_filter_fin_eq (n : ℕ) (P : ℕ → Prop) :
    (Finset.univ.filter (fun i : Fin n => P i.1)).card =
      ((Finset.range n).filter P).card := by
  classical
  refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_range, true_and] at hi ⊢
    exact ⟨i.2, hi⟩
  · intro i₁ _ i₂ _ h
    exact Fin.ext h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    refine ⟨⟨j, hj.1⟩, ?_, rfl⟩
    simp [hj.2]

private lemma tsum_prod_weight_success_eq (θ : BlockParam) {c R : ℝ} {G : Set IncrementTree}
    {z : ℕ} {p : List ℕ} (hn : 0 < p.length)
    (hG : ∀ T ∈ G, ¬ Shallow (c * R) T) :
    (∑' T : Fin p.length → IncrementTree,
      (∏ k, (T k).weight) *
        (if θ.Success c R G z (List.ofFn fun i : Fin p.length => (T i, p.get i)) then 1 else 0)) =
      (((Finset.univ.filter fun i : Fin p.length =>
        θ.Eligible R (z :: p) i.1).card : ℕ) : ℝ≥0∞) *
        (∑' T : IncrementTree, if T ∈ G then T.weight else 0) *
        (∑' T : IncrementTree, if Shallow (c * R) T then T.weight else 0) ^ (p.length - 1) := by
  classical
  let J : Finset (Fin p.length) :=
    Finset.univ.filter fun i : Fin p.length => θ.Eligible R (z :: p) i.1
  let P : IncrementTree → Prop := fun T => T ∈ G
  let Q : IncrementTree → Prop := fun T => Shallow (c * R) T
  let w : IncrementTree → ℝ≥0∞ := fun T => T.weight
  have hrew : ∀ T : Fin p.length → IncrementTree,
      (∏ k, (T k).weight) *
          (if θ.Success c R G z (List.ofFn fun i : Fin p.length => (T i, p.get i)) then 1 else 0) =
        if (∃ i ∈ J, P (T i) ∧ ∀ j, j ≠ i → Q (T j)) then ∏ k, w (T k) else 0 := by
    intro T
    have hs := success_ofFn_iff (θ := θ) (c := c) (R := R) (G := G) (z := z) (p := p) T
    by_cases h : ∃ i ∈ J, P (T i) ∧ ∀ j, j ≠ i → Q (T j)
    · have hs' : θ.Success c R G z (List.ofFn fun i : Fin p.length => (T i, p.get i)) := by
        obtain ⟨i, hi, hPi, hQi⟩ := h
        rw [hs]
        exact ⟨i, (Finset.mem_filter.mp hi).2, hPi, hQi⟩
      rw [ite_eq_left h, ite_eq_left hs', mul_one]
    · have hs' : ¬ θ.Success c R G z (List.ofFn fun i : Fin p.length => (T i, p.get i)) := by
        intro hsucc
        rw [hs] at hsucc
        obtain ⟨i, hel, hPi, hQi⟩ := hsucc
        exact h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hel⟩, hPi, hQi⟩
      rw [ite_eq_right h, ite_eq_right hs', mul_zero]
  calc
    (∑' T : Fin p.length → IncrementTree,
      (∏ k, (T k).weight) *
        (if θ.Success c R G z (List.ofFn fun i : Fin p.length => (T i, p.get i)) then 1 else 0))
        = ∑' T : Fin p.length → IncrementTree,
            if (∃ i ∈ J, P (T i) ∧ ∀ j, j ≠ i → Q (T j)) then ∏ k, w (T k) else 0 := by
            exact tsum_congr hrew
    _ = (J.card : ℝ≥0∞) * (∑' T : IncrementTree, if P T then w T else 0) *
          (∑' T : IncrementTree, if Q T then w T else 0) ^ (p.length - 1) :=
          tsum_prod_weight_event_finset hn J P Q w (fun T hP => hG T hP)

private lemma tsum_weight_not_shallow {d : ℝ} (hd : 0 < d) :
    (∑' T : IncrementTree, (if ¬ Shallow d T then T.weight else 0)) =
      ENNReal.ofReal (2 / (((⌈d⌉₊ : ℝ) + 1) * ((⌈d⌉₊ : ℝ) + 2))) := by
  classical
  let k : ℕ := ⌈d⌉₊
  have hrew : ∀ T : IncrementTree,
      (if ¬ Shallow d T then T.weight else 0) =
        (if T.AllPos (k : ℤ) then 0 else T.weight) := by
    intro T
    have hiff := shallow_iff_allPos hd T
    by_cases h : Shallow d T
    · have hA : T.AllPos (k : ℤ) := hiff.mp h
      simp [h, hA]
    · have hA : ¬ T.AllPos (k : ℤ) := fun ha => h (hiff.mpr ha)
      simp [h, hA]
  rw [tsum_congr hrew]
  exact IncrementTree.tsum_weight_not_allPos k

private lemma tsum_weight_not_shallow_le {d : ℝ} (hd : 0 < d) :
    (∑' T : IncrementTree, (if ¬ Shallow d T then T.weight else 0)) ≤
      ENNReal.ofReal (2 / d ^ 2) := by
  rw [tsum_weight_not_shallow hd]
  apply ENNReal.ofReal_le_ofReal
  let k : ℕ := ⌈d⌉₊
  have hk : d ≤ (k : ℝ) := Nat.le_ceil d
  have hd2 : 0 < d ^ 2 := by positivity
  have hk12 : 0 < ((k : ℝ) + 1) * ((k : ℝ) + 2) := by positivity
  have hsq : d ^ 2 ≤ ((k : ℝ) + 1) * ((k : ℝ) + 2) := by nlinarith [sq_nonneg (k : ℝ), hk]
  exact div_le_div_of_nonneg_left (by norm_num) hd2 hsq

private lemma tsum_weight_shallow_add_not_shallow (d : ℝ) :
    (∑' T : IncrementTree, (if Shallow d T then T.weight else 0)) +
        (∑' T : IncrementTree, (if ¬ Shallow d T then T.weight else 0)) = 1 := by
  classical
  calc
    (∑' T : IncrementTree, (if Shallow d T then T.weight else 0)) +
        (∑' T : IncrementTree, (if ¬ Shallow d T then T.weight else 0))
        = ∑' T : IncrementTree,
            ((if Shallow d T then T.weight else 0) +
              (if ¬ Shallow d T then T.weight else 0)) := by
          rw [ENNReal.tsum_add]
    _ = ∑' T : IncrementTree, T.weight := by
          apply tsum_congr
          intro T
          by_cases h : Shallow d T <;> simp [h]
    _ = 1 := IncrementTree.tsum_weight

private lemma ofReal_one_sub_le_shallow {d ε : ℝ} (_hd : 0 < d) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hle : (∑' T : IncrementTree, (if ¬ Shallow d T then T.weight else 0)) ≤ ENNReal.ofReal ε) :
    ENNReal.ofReal (1 - ε) ≤ ∑' T : IncrementTree, (if Shallow d T then T.weight else 0) := by
  classical
  let S : ℝ≥0∞ := ∑' T : IncrementTree, (if Shallow d T then T.weight else 0)
  let NS : ℝ≥0∞ := ∑' T : IncrementTree, (if ¬ Shallow d T then T.weight else 0)
  have hsum : S + NS = 1 := tsum_weight_shallow_add_not_shallow d
  have h1 : (1 : ℝ≥0∞) ≤ S + ENNReal.ofReal ε := by
    rw [← hsum]
    simpa only [add_comm] using add_le_add_left hle S
  have hsplit : ENNReal.ofReal (1 - ε) + ENNReal.ofReal ε = 1 := by
    rw [← ENNReal.ofReal_add (by linarith) hε0, show 1 - ε + ε = 1 by ring,
      ENNReal.ofReal_one]
  have h2 : ENNReal.ofReal (1 - ε) + ENNReal.ofReal ε ≤ S + ENNReal.ofReal ε := by
    simpa [hsplit] using h1
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp h2

private lemma pow_one_sub_ge_exp {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) (m : ℕ) :
    Real.exp (-(2 * x * (m : ℝ))) ≤ (1 - x) ^ m := by
  have hpos : 0 < 1 + 2 * x := by linarith
  have hmul : Real.exp (2 * x) * Real.exp (-(2 * x)) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  have hinv : Real.exp (-(2 * x)) = (Real.exp (2 * x))⁻¹ :=
    eq_inv_of_mul_eq_one_right hmul
  have hexp_le : Real.exp (-(2 * x)) ≤ 1 - x := by
    have h1 : (Real.exp (2 * x))⁻¹ ≤ (1 + 2 * x)⁻¹ :=
      inv_anti₀ hpos (by linarith [Real.add_one_le_exp (2 * x)])
    rw [hinv]
    refine h1.trans ?_
    rw [inv_le_iff_one_le_mul₀' hpos]
    nlinarith [hx0, hx1]
  calc
    Real.exp (-(2 * x * (m : ℝ))) = (Real.exp (-(2 * x))) ^ m := by
      rw [← Real.exp_nat_mul (-(2 * x)) m]
      congr 1
      ring
    _ ≤ (1 - x) ^ m := pow_le_pow_left₀ (Real.exp_nonneg _) hexp_le m

private lemma tree_sum_success_lower (θ : BlockParam) {c g H R : ℝ} {z : ℕ}
    {G : Set IncrementTree} {p : List ℕ} (hc : 0 < c) (hg : 0 < g) (hR : 0 < R)
    (hxhalf : 2 / (c * R) ^ 2 ≤ 1 / 2)
    (hG : ∀ T ∈ G, ¬ Shallow (c * R) T)
    (hwG : ENNReal.ofReal (g / R ^ 2) ≤
      ∑' T : IncrementTree, (if T ∈ G then T.weight else 0))
    (hlen : (p.length : ℝ) ≤ H * R ^ 2)
    (hcard : R ^ 2 / 2 ≤
      ((Finset.range p.length).filter fun i => θ.Eligible R (z :: p) i).card) :
    ENNReal.ofReal ((g / 2) * Real.exp (-(4 * H / c ^ 2))) ≤
      ∑' T : Fin p.length → IncrementTree,
        (∏ k, (T k).weight) *
          (if θ.Success c R G z
              (List.ofFn fun i : Fin p.length => (T i, p.get i)) then 1 else 0) := by
  classical
  let Jnat : Finset ℕ :=
    (Finset.range p.length).filter fun i => θ.Eligible R (z :: p) i
  let Jfin : Finset (Fin p.length) :=
    Finset.univ.filter fun i : Fin p.length => θ.Eligible R (z :: p) i.1
  have hR2pos : 0 < R ^ 2 / 2 := by positivity
  have hcardRpos : (0 : ℝ) < (Jnat.card : ℝ) := lt_of_lt_of_le hR2pos hcard
  have hcardpos : 0 < Jnat.card := by exact_mod_cast hcardRpos
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hcardpos
  have hn : 0 < p.length := by
    have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    omega
  let x : ℝ := 2 / (c * R) ^ 2
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have hx1 : x ≤ 1 := by linarith
  let wG : ℝ≥0∞ := ∑' T : IncrementTree, (if T ∈ G then T.weight else 0)
  let wS : ℝ≥0∞ := ∑' T : IncrementTree,
    (if Shallow (c * R) T then T.weight else 0)
  let wNS : ℝ≥0∞ := ∑' T : IncrementTree,
    (if ¬ Shallow (c * R) T then T.weight else 0)
  have hNSle : wNS ≤ ENNReal.ofReal x := by
    dsimp [wNS, x]
    simpa [mul_pow] using tsum_weight_not_shallow_le (mul_pos hc hR)
  have hSlow : ENNReal.ofReal (1 - x) ≤ wS := by
    dsimp [wS]
    exact ofReal_one_sub_le_shallow (mul_pos hc hR) hx0 hx1 hNSle
  have hcardEN : ENNReal.ofReal (R ^ 2 / 2) ≤ (Jfin.card : ℝ≥0∞) := by
    calc
      ENNReal.ofReal (R ^ 2 / 2) ≤ ENNReal.ofReal (Jnat.card : ℝ) :=
        ENNReal.ofReal_le_ofReal hcard
      _ = (Jnat.card : ℝ≥0∞) := ENNReal.ofReal_natCast _
      _ = (Jfin.card : ℝ≥0∞) := by rw [card_filter_fin_eq]
  have hpow : ENNReal.ofReal (1 - x) ^ (p.length - 1) ≤ wS ^ (p.length - 1) := by
    exact pow_le_pow_left₀ (by positivity) hSlow (p.length - 1)
  have hRG : ENNReal.ofReal (R ^ 2 / 2) * ENNReal.ofReal (g / R ^ 2) =
      ENNReal.ofReal (g / 2) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hR2 : R ^ 2 ≠ 0 := by positivity
    field_simp [hR2]
  have hexp : Real.exp (-(4 * H / c ^ 2)) ≤ (1 - x) ^ (p.length - 1) := by
    have hmle : ((p.length - 1 : ℕ) : ℝ) ≤ H * R ^ 2 := by
      have hcast : ((p.length - 1 : ℕ) : ℝ) ≤ (p.length : ℝ) := by
        exact_mod_cast Nat.sub_le p.length 1
      exact hcast.trans hlen
    have h2x : 0 ≤ 2 * x * ((p.length - 1 : ℕ) : ℝ) := by positivity
    have hmdim : 2 * x * ((p.length - 1 : ℕ) : ℝ) ≤ 4 * H / c ^ 2 := by
      have hxH : 2 * x * (H * R ^ 2) = 4 * H / c ^ 2 := by
        dsimp [x]
        field_simp
        ring
      rw [← hxH]
      exact mul_le_mul_of_nonneg_left hmle (by positivity)
    have h1 := pow_one_sub_ge_exp hx0 hxhalf (p.length - 1)
    refine (Real.exp_le_exp.mpr ?_).trans h1
    linarith
  have htree : ENNReal.ofReal ((g / 2) * Real.exp (-(4 * H / c ^ 2))) ≤
      (Jfin.card : ℝ≥0∞) * wG * wS ^ (p.length - 1) := by
    calc
      ENNReal.ofReal ((g / 2) * Real.exp (-(4 * H / c ^ 2)))
          = ENNReal.ofReal (g / 2) * ENNReal.ofReal (Real.exp (-(4 * H / c ^ 2))) := by
              rw [ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (g / 2) * ENNReal.ofReal ((1 - x) ^ (p.length - 1)) := by
              gcongr
      _ = (ENNReal.ofReal (R ^ 2 / 2) * ENNReal.ofReal (g / R ^ 2)) *
            ENNReal.ofReal (1 - x) ^ (p.length - 1) := by
              rw [hRG, ENNReal.ofReal_pow (by linarith : 0 ≤ 1 - x)]
      _ ≤ (Jfin.card : ℝ≥0∞) * wG * wS ^ (p.length - 1) := by
              gcongr
  rw [tsum_prod_weight_success_eq θ hn hG]
  simpa [Jfin, wG, wS] using htree

private lemma pathProb_nonneg (a : ℕ) (l : List ℕ) : 0 ≤ pathProb a l := by
  induction l generalizing a with
  | nil => simp [pathProb]
  | cons j l ih => exact mul_nonneg (prob_nonneg a j) (ih j)

open scoped Classical in
/-- **Success of a block.** The probability is bounded below, for any set of trees that are not
shallow and have a weight of order `R ^ (-2)`. -/
theorem BlockParam.exists_le_tsum_success (θ : BlockParam) {c g : ℝ} (hc : 0 < c)
    (hg : 0 < g) :
    ∃ p₀ : ℝ, 0 < p₀ ∧ ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R → ∀ z : ℕ, (z : ℝ) ≤ R / 2 →
      ∀ G : Set IncrementTree,
      (∀ T ∈ G, ¬ Shallow (c * R) T) →
      ENNReal.ofReal (g / R ^ 2) ≤
        ∑' T : IncrementTree, (if T ∈ G then T.weight else 0) →
        ENNReal.ofReal p₀ ≤ ∑' q : List (IncrementTree × ℕ),
          if IsDecVisit ⌈θ.D * R⌉₊ z q ∧ θ.Success c R G z q then decWeight z q else 0 := by
  classical
  obtain ⟨p₁, hp₁, H, R₁, hpath⟩ := θ.exists_le_tsum_path
  let C : ℝ := (g / 2) * Real.exp (-(4 * H / c ^ 2))
  have hCpos : 0 < C := by dsimp [C]; positivity
  refine ⟨p₁ * C, mul_pos hp₁ hCpos, max R₁ (max 1 (2 / c + 1)), ?_⟩
  intro R hR z hz G hG hwG
  have hR₁ : R₁ ≤ R := (le_max_left _ _).trans hR
  have hRc : 2 / c + 1 ≤ R :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hR
  have hR1 : (1 : ℝ) ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans hR
  have hRpos : 0 < R := by linarith
  have hcR : 2 ≤ c * R := by
    have hmul := mul_le_mul_of_nonneg_left hRc hc.le
    have hcalc : c * (2 / c + 1) = 2 + c := by
      field_simp [ne_of_gt hc]
    nlinarith
  have hxhalf : 2 / (c * R) ^ 2 ≤ 1 / 2 := by
    have hden : 0 < (c * R) ^ 2 := by positivity
    rw [div_le_iff₀ hden]
    nlinarith
  let b : ℕ := ⌈θ.D * R⌉₊
  let P : List ℕ → Prop := fun p =>
    IsFirstVisit b z p ∧ (p.length : ℝ) ≤ H * R ^ 2 ∧
      R ^ 2 / 2 ≤
        ((Finset.range p.length).filter fun i => θ.Eligible R (z :: p) i).card
  have hpathR := hpath R hR₁ z hz
  have hpathR' : ENNReal.ofReal p₁ ≤
      ∑' p : List ℕ, if P p then ENNReal.ofReal (pathProb z p) else 0 := by
    simpa [P, b] using hpathR
  let F : List (IncrementTree × ℕ) → ℝ≥0∞ :=
    fun q => if θ.Success c R G z q then 1 else 0
  have hEq : (∑' q : List (IncrementTree × ℕ),
      if IsDecVisit b z q ∧ θ.Success c R G z q then decWeight z q else 0) =
      ∑' p : List ℕ, if IsFirstVisit b z p then ENNReal.ofReal (pathProb z p) *
        ∑' T : Fin p.length → IncrementTree,
          (∏ i, (T i).weight) *
            (if θ.Success c R G z (List.ofFn fun i => (T i, p.get i)) then 1 else 0)
        else 0 := by
    have hL : (∑' q : List (IncrementTree × ℕ),
        if IsDecVisit b z q ∧ θ.Success c R G z q then decWeight z q else 0) =
        ∑' q : List (IncrementTree × ℕ),
          if IsDecVisit b z q then decWeight z q * F q else 0 := by
      apply tsum_congr
      intro q
      by_cases hd : IsDecVisit b z q <;> by_cases hs : θ.Success c R G z q <;>
        simp [F, hd, hs]
    calc
      (∑' q : List (IncrementTree × ℕ),
        if IsDecVisit b z q ∧ θ.Success c R G z q then decWeight z q else 0)
          = ∑' q : List (IncrementTree × ℕ),
              if IsDecVisit b z q then decWeight z q * F q else 0 := hL
      _ = ∑' p : List ℕ, if IsFirstVisit b z p then ENNReal.ofReal (pathProb z p) *
            ∑' T : Fin p.length → IncrementTree,
              (∏ i, (T i).weight) *
                F (List.ofFn fun i => (T i, p.get i)) else 0 :=
            tsum_decWeight_eq z b F
      _ = ∑' p : List ℕ, if IsFirstVisit b z p then ENNReal.ofReal (pathProb z p) *
            ∑' T : Fin p.length → IncrementTree,
              (∏ i, (T i).weight) *
                (if θ.Success c R G z (List.ofFn fun i => (T i, p.get i)) then 1 else 0)
            else 0 := by
            apply tsum_congr
            intro p
            by_cases hp : IsFirstVisit b z p <;> simp [F, hp]
  rw [hEq]
  have htermLower : ∀ p : List ℕ,
      (if IsFirstVisit b z p then ENNReal.ofReal (pathProb z p) *
        ∑' T : Fin p.length → IncrementTree,
          (∏ i, (T i).weight) *
            (if θ.Success c R G z (List.ofFn fun i => (T i, p.get i)) then 1 else 0)
        else 0) ≥
      (if P p then ENNReal.ofReal (pathProb z p * C) else 0) := by
    intro p
    by_cases hP : P p
    · have hfirst : IsFirstVisit b z p := hP.1
      have hlen : (p.length : ℝ) ≤ H * R ^ 2 := hP.2.1
      have hcard : R ^ 2 / 2 ≤
          ((Finset.range p.length).filter fun i => θ.Eligible R (z :: p) i).card := hP.2.2
      have htree := tree_sum_success_lower θ hc hg hRpos hxhalf hG hwG hlen hcard
      have hpathp : 0 ≤ pathProb z p := pathProb_nonneg z p
      have hconv : ENNReal.ofReal (pathProb z p * C) =
          ENNReal.ofReal (pathProb z p) * ENNReal.ofReal C :=
        ENNReal.ofReal_mul hpathp
      simp only [hP, hfirst, ↓reduceIte]
      rw [hconv]
      rw [mul_comm (ENNReal.ofReal (pathProb z p)) (ENNReal.ofReal C),
        mul_comm (ENNReal.ofReal (pathProb z p)) _]
      exact mul_le_mul_left htree (ENNReal.ofReal (pathProb z p))
    · simp only [hP, ↓reduceIte]
      by_cases hfirst : IsFirstVisit b z p
      · simp [hfirst]
      · simp [hfirst]
  calc
    ENNReal.ofReal (p₁ * C) = ENNReal.ofReal p₁ * ENNReal.ofReal C :=
      ENNReal.ofReal_mul hp₁.le
    _ ≤ (∑' p : List ℕ, if P p then ENNReal.ofReal (pathProb z p) else 0) *
          ENNReal.ofReal C := mul_le_mul_left hpathR' (ENNReal.ofReal C)
    _ = ∑' p : List ℕ, if P p then ENNReal.ofReal (pathProb z p * C) else 0 := by
          rw [← ENNReal.tsum_mul_right]
          apply tsum_congr
          intro p
          by_cases hP : P p
          · rw [ite_eq_left hP, ite_eq_left hP, ENNReal.ofReal_mul (pathProb_nonneg z p)]
          · rw [ite_eq_right hP, ite_eq_right hP, zero_mul]
    _ ≤ ∑' p : List ℕ, (if IsFirstVisit b z p then ENNReal.ofReal (pathProb z p) *
          ∑' T : Fin p.length → IncrementTree,
            (∏ i, (T i).weight) *
              (if θ.Success c R G z (List.ofFn fun i => (T i, p.get i)) then 1 else 0)
          else 0) := ENNReal.tsum_le_tsum htermLower

private def qSize (q : List (IncrementTree × ℕ)) : ℕ :=
  (q.map fun u => u.1.numNodes).sum

private def stepNonShallow (c L R : ℝ) (h : ℕ) (q : List (IncrementTree × ℕ)) : Prop :=
  ∃ u ∈ q, ¬ Shallow (c * L ^ (h + 1) * R) u.1

private noncomputable def countNonShallow (c L R : ℝ) (q : List (IncrementTree × ℕ)) : ℕ :=
  ((Finset.range (qSize q)).filter fun h => stepNonShallow c L R h q).card

private noncomputable def blockExp (c L R : ℝ) (G : Set IncrementTree) (z : ℕ) (θ : BlockParam)
    (q : List (IncrementTree × ℕ)) : ℝ :=
  Real.exp ((countNonShallow c L R q : ℝ) -
    (if θ.Success c R G z q then (1 : ℝ) else 0))

private lemma shallow_mono {d D : ℝ} (hdD : d ≤ D) {T : IncrementTree}
    (h : Shallow d T) : Shallow D T := by
  intro y hy
  exact lt_of_le_of_lt (by linarith : -D ≤ -d) (h y hy)

private lemma numNodes_le_qSize (q : List (IncrementTree × ℕ)) {u : IncrementTree × ℕ}
    (hu : u ∈ q) : u.1.numNodes ≤ qSize q := by
  induction q with
  | nil => cases hu
  | cons v q ih =>
      simp only [List.mem_cons] at hu
      rcases hu with rfl | hu
      · dsimp [qSize]
        rw [List.map_cons, List.sum_cons]
        exact Nat.le_add_right _ _
      · have hle := ih hu
        dsimp [qSize] at hle ⊢
        rw [List.map_cons, List.sum_cons]
        omega

private lemma vertexLabels_bound (T : IncrementTree) (x : ℤ) {y : ℤ}
    (hy : y ∈ T.vertexLabels x) :
    x - (T.numNodes : ℤ) ≤ y ∧ y ≤ x + (T.numNodes : ℤ) := by
  induction T generalizing x with
  | nil =>
      simp only [IncrementTree.vertexLabels_nil, Multiset.mem_singleton] at hy
      subst hy
      simp
  | node ε t s iht ihs =>
      rw [IncrementTree.vertexLabels_node, Multiset.mem_add] at hy
      have hε : (-1 : ℤ) ≤ (ε : ℤ) ∧ (ε : ℤ) ≤ 1 := by cases ε <;> simp
      rcases hy with hyt | hys
      · have h := iht (x + (ε : ℤ)) hyt
        simp only [BinaryTree.numNodes, Nat.cast_add, Nat.cast_one]
        constructor <;> omega
      · have h := ihs x hys
        simp only [BinaryTree.numNodes, Nat.cast_add, Nat.cast_one]
        constructor <;> omega

private lemma tree_shallow_of_numNodes_lt {c L R : ℝ} (hcR : 1 ≤ c * R)
    (hL : 2 ≤ L) {T : IncrementTree} {h : ℕ}
    (hn : T.numNodes ≤ h) :
    Shallow (c * L ^ (h + 1) * R) T := by
  intro y hy
  have hyb := (vertexLabels_bound T 0 hy).1
  have hnum : (T.numNodes : ℝ) ≤ (h : ℝ) := by exact_mod_cast hn
  have hpow_nat : h + 1 < 2 ^ (h + 1) := Nat.lt_two_pow_self
  have hpow_two : (h : ℝ) < (2 : ℝ) ^ (h + 1) := by
    have : ((h + 1 : ℕ) : ℝ) < (2 : ℝ) ^ (h + 1) := by exact_mod_cast hpow_nat
    push_cast at this
    linarith
  have hLpow : (2 : ℝ) ^ (h + 1) ≤ L ^ (h + 1) :=
    pow_le_pow_left₀ (by norm_num) hL (h + 1)
  have hthr : (h : ℝ) < c * L ^ (h + 1) * R := by
    calc
      (h : ℝ) < (2 : ℝ) ^ (h + 1) := hpow_two
      _ ≤ L ^ (h + 1) := hLpow
      _ = 1 * L ^ (h + 1) := by ring
      _ ≤ (c * R) * L ^ (h + 1) := mul_le_mul hcR le_rfl (by positivity) (by positivity)
      _ = c * L ^ (h + 1) * R := by ring
  have hy_ge : -(T.numNodes : ℝ) ≤ (y : ℝ) := by
    have hyb' : -(T.numNodes : ℤ) ≤ y := by simpa using hyb
    have : -((T.numNodes : ℤ) : ℝ) ≤ (y : ℝ) := by exact_mod_cast hyb'
    simpa using this
  linarith

private lemma stepNonShallow_mono {c L R : ℝ} (hc : 0 < c) (hL : 1 ≤ L) (hR : 0 < R)
    (q : List (IncrementTree × ℕ)) {h h' : ℕ} (hh : h ≤ h')
    (hstep : stepNonShallow c L R h' q) : stepNonShallow c L R h q := by
  rcases hstep with ⟨u, hu, hns⟩
  refine ⟨u, hu, fun hsh => hns ?_⟩
  have hpow : L ^ (h + 1) ≤ L ^ (h' + 1) :=
    pow_le_pow_right₀ hL (Nat.succ_le_succ hh)
  have hd : c * L ^ (h + 1) * R ≤ c * L ^ (h' + 1) * R := by
    gcongr
  exact shallow_mono hd hsh

private lemma exp_card_filter_range {n : ℕ} (P : ℕ → Prop)
    (hmono : ∀ h h', h ≤ h' → P h' → P h) :
    Real.exp ((((Finset.range n).filter P).card : ℕ) : ℝ) =
      1 + (Real.exp 1 - 1) *
        ∑ h ∈ (Finset.range n).filter P, Real.exp (h : ℝ) := by
  classical
  let S : Finset ℕ := (Finset.range n).filter P
  let N : ℕ := S.card
  have hSrange : S = Finset.range N := by
    ext h
    constructor
    · intro hh
      have hmem := Finset.mem_filter.mp hh
      have hhn : h < n := Finset.mem_range.mp hmem.1
      have hPh : P h := hmem.2
      rw [Finset.mem_range]
      by_contra hlt
      have hle : N ≤ h := Nat.le_of_not_gt hlt
      have hsub : Finset.range (h + 1) ⊆ S := by
        intro k hk
        have hkn : k < n := by
          have : k < h + 1 := Finset.mem_range.mp hk
          omega
        have hkh : k ≤ h := by
          have : k < h + 1 := Finset.mem_range.mp hk
          omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkn, hmono k h hkh hPh⟩
      have hcardle : (Finset.range (h + 1)).card ≤ N := Finset.card_le_card hsub
      simp only [Finset.card_range] at hcardle
      omega
    · intro hh
      have hhN : h < N := Finset.mem_range.mp hh
      have hNle : N ≤ n := by
        dsimp [N, S]
        exact (Finset.card_filter_le _ _).trans (by simp)
      have hn : h < n := lt_of_lt_of_le hhN hNle
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn, ?_⟩
      by_contra hPh
      have hsub : S ⊆ Finset.range h := by
        intro k hk
        have hkm := Finset.mem_filter.mp hk
        have hkn : k < n := Finset.mem_range.mp hkm.1
        rw [Finset.mem_range]
        by_contra hkh
        have hhk : h ≤ k := Nat.le_of_not_gt hkh
        exact hPh (hmono h k hhk hkm.2)
      have hcardle : N ≤ h := by
        calc
          N = S.card := rfl
          _ ≤ (Finset.range h).card := Finset.card_le_card hsub
          _ = h := Finset.card_range h
      omega
  have hgeom : Real.exp (N : ℝ) =
      1 + (Real.exp 1 - 1) * ∑ k ∈ Finset.range N, Real.exp (k : ℝ) := by
    induction N with
    | zero => simp
    | succ m ih =>
        rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one, Real.exp_add, ih]
        ring
  rw [show S.card = N from rfl, hgeom]
  congr 2
  rw [← hSrange]

private lemma exp_countNonShallow {c L R : ℝ} (hc : 0 < c) (hL : 1 ≤ L) (hR : 0 < R)
    (q : List (IncrementTree × ℕ)) :
    Real.exp (countNonShallow c L R q : ℝ) =
      1 + (Real.exp 1 - 1) *
        ∑ h ∈ Finset.range (qSize q),
          (if stepNonShallow c L R h q then Real.exp (h : ℝ) else 0) := by
  classical
  have h := exp_card_filter_range (n := qSize q) (P := fun h => stepNonShallow c L R h q)
    (fun h h' hh hP => stepNonShallow_mono hc hL hR q hh hP)
  dsimp [countNonShallow]
  rw [h, Finset.sum_filter]

private lemma ite_exists_le_sum {α : Type*} (q : List α) (P : α → Prop)
    [DecidablePred P] :
    (if ∃ u ∈ q, P u then (1 : ℝ≥0∞) else 0) ≤
      (q.map fun u => if P u then (1 : ℝ≥0∞) else 0).sum := by
  induction q with
  | nil => simp
  | cons v q ih =>
      by_cases hv : P v
      · have hex : ∃ u ∈ v :: q, P u := ⟨v, by simp, hv⟩
        rw [ite_eq_left hex]
        simp [hv]
      · have hexiff : (∃ u ∈ v :: q, P u) ↔ (∃ u ∈ q, P u) := by
          constructor
          · rintro ⟨u, hu, hPu⟩
            simp only [List.mem_cons] at hu
            rcases hu with rfl | hu
            · exact (hv hPu).elim
            · exact ⟨u, hu, hPu⟩
          · rintro ⟨u, hu, hPu⟩
            exact ⟨u, by simp [hu], hPu⟩
        simpa only [hexiff, List.map_cons, List.sum_cons, hv, ite_false, zero_add] using ih

private lemma ofReal_exp_count_le_tsum {c L R : ℝ} (hc : 0 < c) (hL : 1 ≤ L) (hR : 0 < R)
    (q : List (IncrementTree × ℕ)) :
    ENNReal.ofReal (Real.exp (countNonShallow c L R q : ℝ)) ≤
      1 + ENNReal.ofReal (Real.exp 1 - 1) *
        ∑' h : ℕ,
          (if stepNonShallow c L R h q then ENNReal.ofReal (Real.exp (h : ℝ)) else 0) := by
  classical
  have he1 : 0 ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp 1]
  have hsumnn : ∀ h ∈ Finset.range (qSize q),
      0 ≤ (if stepNonShallow c L R h q then Real.exp (h : ℝ) else 0) := by
    intro h _
    split_ifs <;> positivity
  calc
    ENNReal.ofReal (Real.exp (countNonShallow c L R q : ℝ))
        = ENNReal.ofReal (1 + (Real.exp 1 - 1) *
            ∑ h ∈ Finset.range (qSize q),
              (if stepNonShallow c L R h q then Real.exp (h : ℝ) else 0)) := by
            rw [exp_countNonShallow hc hL hR q]
    _ = 1 + ENNReal.ofReal (Real.exp 1 - 1) *
          ENNReal.ofReal (∑ h ∈ Finset.range (qSize q),
            (if stepNonShallow c L R h q then Real.exp (h : ℝ) else 0)) := by
            rw [ENNReal.ofReal_add zero_le_one (mul_nonneg he1 (Finset.sum_nonneg hsumnn)),
              ENNReal.ofReal_mul he1, ENNReal.ofReal_one]
    _ = 1 + ENNReal.ofReal (Real.exp 1 - 1) *
          ∑ h ∈ Finset.range (qSize q),
            (if stepNonShallow c L R h q then ENNReal.ofReal (Real.exp (h : ℝ)) else 0) := by
            congr 2
            rw [ENNReal.ofReal_sum_of_nonneg hsumnn]
            apply Finset.sum_congr rfl
            intro h _
            by_cases hs : stepNonShallow c L R h q <;> simp [hs]
    _ ≤ 1 + ENNReal.ofReal (Real.exp 1 - 1) *
          ∑' h : ℕ,
            (if stepNonShallow c L R h q then ENNReal.ofReal (Real.exp (h : ℝ)) else 0) := by
            gcongr
            exact ENNReal.sum_le_tsum _

private lemma scale_markov {c L R : ℝ} (hc : 0 < c) (hL : 1 ≤ L) (hR : 0 < R)
    (b z : ℕ) (hzb : z ≤ b) (h : ℕ) :
    (∑' q : List (IncrementTree × ℕ),
      (if IsDecVisit b z q then decWeight z q *
        (if stepNonShallow c L R h q then ENNReal.ofReal (Real.exp (h : ℝ)) else 0)
        else 0)) ≤
      ENNReal.ofReal (Real.exp (h : ℝ)) *
        (ENNReal.ofReal (3 / 2 * ((b : ℝ) ^ 2 - (z : ℝ) ^ 2)) *
          ENNReal.ofReal (2 / (c * L ^ (h + 1) * R) ^ 2)) := by
  classical
  let d : ℝ := c * L ^ (h + 1) * R
  let eh : ℝ≥0∞ := ENNReal.ofReal (Real.exp (h : ℝ))
  let φ : IncrementTree → ℝ≥0∞ := fun T => if ¬ Shallow d T then 1 else 0
  have hdpos : 0 < d := by dsimp [d]; positivity
  have hq (q : List (IncrementTree × ℕ)) :
      (if stepNonShallow c L R h q then eh else 0) ≤
        eh * (q.map fun u => φ u.1).sum := by
    by_cases hs : stepNonShallow c L R h q
    · rw [ite_eq_left hs]
      have hsum : (1 : ℝ≥0∞) ≤ (q.map fun u => φ u.1).sum := by
        have hcond : ∃ u ∈ q, ¬ Shallow d u.1 := by
          simpa [stepNonShallow, d] using hs
        have hthis := ite_exists_le_sum q (fun u : IncrementTree × ℕ => ¬ Shallow d u.1)
        rw [ite_eq_left hcond] at hthis
        simpa [φ] using hthis
      calc
        eh = eh * 1 := (mul_one eh).symm
        _ ≤ eh * (q.map fun u => φ u.1).sum := by gcongr
    · rw [ite_eq_right hs]
      exact bot_le
  have hpoint (q : List (IncrementTree × ℕ)) :
      (if IsDecVisit b z q then decWeight z q *
        (if stepNonShallow c L R h q then eh else 0) else 0) ≤
      (if IsDecVisit b z q then decWeight z q *
        (eh * (q.map fun u => φ u.1).sum) else 0) := by
    by_cases hd : IsDecVisit b z q
    · simp only [hd, ↓reduceIte]
      gcongr
      exact hq q
    · simp [hd]
  have h1 : (∑' q : List (IncrementTree × ℕ),
      (if IsDecVisit b z q then decWeight z q *
        (if stepNonShallow c L R h q then eh else 0) else 0)) ≤
      ∑' q : List (IncrementTree × ℕ),
        (if IsDecVisit b z q then decWeight z q *
          (eh * (q.map fun u => φ u.1).sum) else 0) :=
    ENNReal.tsum_le_tsum hpoint
  have h2 : (∑' q : List (IncrementTree × ℕ),
      (if IsDecVisit b z q then decWeight z q *
        (eh * (q.map fun u => φ u.1).sum) else 0)) =
      eh * ∑' q : List (IncrementTree × ℕ),
        (if IsDecVisit b z q then decWeight z q *
          (q.map fun u => φ u.1).sum else 0) := by
    rw [← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro q
    by_cases hd : IsDecVisit b z q
    · simp only [hd, ↓reduceIte]
      ring
    · simp [hd]
  have h3 : (∑' q : List (IncrementTree × ℕ),
      (if IsDecVisit b z q then decWeight z q *
        (q.map fun u => φ u.1).sum else 0)) ≤
      ENNReal.ofReal (3 / 2 * ((b : ℝ) ^ 2 - (z : ℝ) ^ 2)) *
        ∑' T : IncrementTree, T.weight * φ T :=
    tsum_isDecVisit_sum_le z b hzb φ
  have hφ : (∑' T : IncrementTree, T.weight * φ T) =
      ∑' T : IncrementTree, (if ¬ Shallow d T then T.weight else 0) := by
    apply tsum_congr
    intro T
    by_cases hs : ¬ Shallow d T <;> simp [φ, hs]
  have h4 : (∑' T : IncrementTree, T.weight * φ T) ≤
      ENNReal.ofReal (2 / (c * L ^ (h + 1) * R) ^ 2) := by
    rw [hφ]
    simpa [d] using tsum_weight_not_shallow_le hdpos
  calc
    (∑' q : List (IncrementTree × ℕ),
      (if IsDecVisit b z q then decWeight z q *
        (if stepNonShallow c L R h q then ENNReal.ofReal (Real.exp (h : ℝ)) else 0)
        else 0))
        ≤ ∑' q : List (IncrementTree × ℕ),
            (if IsDecVisit b z q then decWeight z q *
              (eh * (q.map fun u => φ u.1).sum) else 0) := h1
    _ = eh * ∑' q : List (IncrementTree × ℕ),
          (if IsDecVisit b z q then decWeight z q *
            (q.map fun u => φ u.1).sum else 0) := h2
    _ ≤ eh * (ENNReal.ofReal (3 / 2 * ((b : ℝ) ^ 2 - (z : ℝ) ^ 2)) *
          ∑' T : IncrementTree, T.weight * φ T) := by gcongr
    _ ≤ eh * (ENNReal.ofReal (3 / 2 * ((b : ℝ) ^ 2 - (z : ℝ) ^ 2)) *
          ENNReal.ofReal (2 / (c * L ^ (h + 1) * R) ^ 2)) := by gcongr

private lemma tsum_exp_div_pow {L : ℝ} (hL : 1 ≤ L) (hLsq : Real.exp 1 < L ^ 2) :
    (∑' h : ℕ, Real.exp (h : ℝ) / (L ^ (h + 1)) ^ 2) =
      1 / (L ^ 2 - Real.exp 1) := by
  let r : ℝ := Real.exp 1 / L ^ 2
  have hLpos : 0 < L := by linarith
  have hL2pos : 0 < L ^ 2 := by positivity
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r < 1 := by
    dsimp [r]
    rw [div_lt_one hL2pos]
    exact hLsq
  have hterm (h : ℕ) :
      Real.exp (h : ℝ) / (L ^ (h + 1)) ^ 2 = (1 / L ^ 2) * r ^ h := by
    have hnum : Real.exp (h : ℝ) = (Real.exp 1) ^ h := by
      rw [← Real.exp_nat_mul 1 h]
      congr 1
      norm_num
    have hden : (L ^ (h + 1)) ^ 2 = L ^ 2 * (L ^ 2) ^ h := by
      calc
        (L ^ (h + 1)) ^ 2 = L ^ ((h + 1) * 2) := by rw [pow_mul]
        _ = L ^ (2 * (h + 1)) := by ring_nf
        _ = (L ^ 2) ^ (h + 1) := by rw [pow_mul]
        _ = L ^ 2 * (L ^ 2) ^ h := by rw [pow_succ']
    rw [hnum, hden]
    dsimp [r]
    rw [div_pow]
    field_simp [hL2pos]
  calc
    (∑' h : ℕ, Real.exp (h : ℝ) / (L ^ (h + 1)) ^ 2)
        = ∑' h : ℕ, (1 / L ^ 2) * r ^ h := by
            apply tsum_congr
            exact hterm
    _ = (1 / L ^ 2) * ∑' h : ℕ, r ^ h := tsum_mul_left
    _ = (1 / L ^ 2) * (1 - r)⁻¹ := by
            rw [tsum_geometric_of_lt_one hr0 hr1]
    _ = 1 / (L ^ 2 - Real.exp 1) := by
            dsimp [r]
            have hne : L ^ 2 - Real.exp 1 ≠ 0 := by linarith
            field_simp [hL2pos, hne]

private lemma summable_exp_div_pow {L : ℝ} (hL : 1 ≤ L) (hLsq : Real.exp 1 < L ^ 2) :
    Summable fun h : ℕ => Real.exp (h : ℝ) / (L ^ (h + 1)) ^ 2 := by
  let r : ℝ := Real.exp 1 / L ^ 2
  have hL2pos : 0 < L ^ 2 := by positivity
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r < 1 := by
    dsimp [r]
    rw [div_lt_one hL2pos]
    exact hLsq
  have hterm (h : ℕ) :
      Real.exp (h : ℝ) / (L ^ (h + 1)) ^ 2 = (1 / L ^ 2) * r ^ h := by
    have hnum : Real.exp (h : ℝ) = (Real.exp 1) ^ h := by
      rw [← Real.exp_nat_mul 1 h]
      congr 1
      norm_num
    have hden : (L ^ (h + 1)) ^ 2 = L ^ 2 * (L ^ 2) ^ h := by
      calc
        (L ^ (h + 1)) ^ 2 = L ^ ((h + 1) * 2) := by rw [pow_mul]
        _ = L ^ (2 * (h + 1)) := by ring_nf
        _ = (L ^ 2) ^ (h + 1) := by rw [pow_mul]
        _ = L ^ 2 * (L ^ 2) ^ h := by rw [pow_succ']
    rw [hnum, hden]
    dsimp [r]
    rw [div_pow]
    field_simp [hL2pos]
  convert (summable_geometric_of_lt_one hr0 hr1).mul_left (1 / L ^ 2) using 1
  ext h
  exact hterm h

private lemma tsum_exp_count_le (θ : BlockParam) {c L R : ℝ} (hc : 0 < c) (hR : 0 < R)
    (hL : 1 ≤ L) (_hL2 : 2 ≤ L) (hLsq : Real.exp 1 < L ^ 2)
    {b z : ℕ} (hzb : z ≤ b) (hb : (b : ℝ) ≤ (θ.D + 1) * R)
    (_hzR : (z : ℝ) ≤ R / 2) :
    (∑' q : List (IncrementTree × ℕ),
      (if IsDecVisit b z q then decWeight z q *
        ENNReal.ofReal (Real.exp (countNonShallow c L R q : ℝ)) else 0)) ≤
      1 + ENNReal.ofReal (Real.exp 1 - 1) *
        ENNReal.ofReal (3 * (θ.D + 1) ^ 2 / c ^ 2 / (L ^ 2 - Real.exp 1)) := by
  classical
  let ce : ℝ≥0∞ := ENNReal.ofReal (Real.exp 1 - 1)
  let Dq : List (IncrementTree × ℕ) → ℝ≥0∞ :=
    fun q => if IsDecVisit b z q then decWeight z q else 0
  let fh : ℕ → List (IncrementTree × ℕ) → ℝ≥0∞ :=
    fun h q => if stepNonShallow c L R h q then ENNReal.ofReal (Real.exp (h : ℝ)) else 0
  have hD (q : List (IncrementTree × ℕ)) :
      Dq q = if IsDecVisit b z q then decWeight z q else 0 := rfl
  have hcount (q : List (IncrementTree × ℕ)) :
      ENNReal.ofReal (Real.exp (countNonShallow c L R q : ℝ)) ≤
        1 + ce * ∑' h : ℕ, fh h q :=
    ofReal_exp_count_le_tsum hc hL hR q
  have h1 : (∑' q : List (IncrementTree × ℕ),
      (if IsDecVisit b z q then decWeight z q *
        ENNReal.ofReal (Real.exp (countNonShallow c L R q : ℝ)) else 0)) ≤
      ∑' q : List (IncrementTree × ℕ), Dq q * (1 + ce * ∑' h : ℕ, fh h q) := by
    apply ENNReal.tsum_le_tsum
    intro q
    by_cases hd : IsDecVisit b z q
    · simp only [Dq, hd, ↓reduceIte]
      gcongr
      exact hcount q
    · simp [Dq, hd]
  have h2 : (∑' q : List (IncrementTree × ℕ), Dq q * (1 + ce * ∑' h : ℕ, fh h q)) =
      1 + ce * (∑' h : ℕ, ∑' q : List (IncrementTree × ℕ), Dq q * fh h q) := by
    have hExp : ∀ q : List (IncrementTree × ℕ),
        Dq q * (1 + ce * ∑' h : ℕ, fh h q) =
          Dq q + ce * (Dq q * ∑' h : ℕ, fh h q) := by
      intro q
      ring
    simp_rw [hExp, ENNReal.tsum_add, ENNReal.tsum_mul_left]
    have hDsum : (∑' q : List (IncrementTree × ℕ), Dq q) = 1 := by
      simpa [Dq] using tsum_isDecVisit z b hzb
    have hswap : (∑' q : List (IncrementTree × ℕ), Dq q * ∑' h : ℕ, fh h q) =
        ∑' h : ℕ, ∑' q : List (IncrementTree × ℕ), Dq q * fh h q := by
      simp_rw [← ENNReal.tsum_mul_left]
      exact ENNReal.tsum_comm (f := fun q h => Dq q * fh h q)
    rw [hDsum, hswap]
  have h3 : (∑' h : ℕ, ∑' q : List (IncrementTree × ℕ), Dq q * fh h q) ≤
      ∑' h : ℕ, ENNReal.ofReal (Real.exp (h : ℝ)) *
        (ENNReal.ofReal (3 / 2 * ((b : ℝ) ^ 2 - (z : ℝ) ^ 2)) *
          ENNReal.ofReal (2 / (c * L ^ (h + 1) * R) ^ 2)) := by
    apply ENNReal.tsum_le_tsum
    intro h
    have hmark := scale_markov hc hL hR b z hzb h
    have hDfh : (∑' q : List (IncrementTree × ℕ), Dq q * fh h q) =
        ∑' q : List (IncrementTree × ℕ),
          (if IsDecVisit b z q then decWeight z q *
            (if stepNonShallow c L R h q then ENNReal.ofReal (Real.exp (h : ℝ)) else 0)
            else 0) := by
      apply tsum_congr
      intro q
      by_cases hd : IsDecVisit b z q <;> simp [Dq, fh, hd]
    rw [hDfh]
    exact hmark
  have hbound (h : ℕ) :
      ENNReal.ofReal (Real.exp (h : ℝ)) *
        (ENNReal.ofReal (3 / 2 * ((b : ℝ) ^ 2 - (z : ℝ) ^ 2)) *
          ENNReal.ofReal (2 / (c * L ^ (h + 1) * R) ^ 2)) ≤
      ENNReal.ofReal (Real.exp (h : ℝ) *
        (3 * (θ.D + 1) ^ 2 / c ^ 2 / (L ^ (h + 1)) ^ 2)) := by
    have hzn : (z : ℝ) ≤ (b : ℝ) := by exact_mod_cast hzb
    have hz0 : 0 ≤ (z : ℝ) := Nat.cast_nonneg z
    have hb2 : (b : ℝ) ^ 2 ≤ (θ.D + 1) ^ 2 * R ^ 2 := by
      have hbp : 0 ≤ (b : ℝ) := Nat.cast_nonneg b
      have hDp : 0 ≤ θ.D + 1 := by
        have := θ.U_lt_D; linarith [θ.one_lt_K, θ.K_lt_U]
      nlinarith [hb, hR.le]
    have hA0 : 0 ≤ 3 / 2 * ((b : ℝ) ^ 2 - (z : ℝ) ^ 2) := by nlinarith
    have hreal : (3 / 2 * ((b : ℝ) ^ 2 - (z : ℝ) ^ 2)) *
          (2 / (c * L ^ (h + 1) * R) ^ 2) ≤
        3 * (θ.D + 1) ^ 2 / c ^ 2 / (L ^ (h + 1)) ^ 2 := by
      have hLpowpos : 0 < L ^ (h + 1) := by positivity
      have hLpowne : L ^ (h + 1) ≠ 0 := ne_of_gt hLpowpos
      have hnum : 3 / 2 * ((b : ℝ) ^ 2 - (z : ℝ) ^ 2) ≤
          3 / 2 * ((θ.D + 1) ^ 2 * R ^ 2) := by nlinarith
      have hden : 0 < (c * L ^ (h + 1) * R) ^ 2 := by positivity
      calc
        (3 / 2 * ((b : ℝ) ^ 2 - (z : ℝ) ^ 2)) *
              (2 / (c * L ^ (h + 1) * R) ^ 2)
            ≤ (3 / 2 * ((θ.D + 1) ^ 2 * R ^ 2)) *
                (2 / (c * L ^ (h + 1) * R) ^ 2) := by gcongr
        _ = 3 * (θ.D + 1) ^ 2 / c ^ 2 / (L ^ (h + 1)) ^ 2 := by
              field_simp [ne_of_gt hc, ne_of_gt hR, hLpowne]
    rw [← ENNReal.ofReal_mul hA0, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_left hreal (Real.exp_nonneg _)
  have h4 : (∑' h : ℕ, ENNReal.ofReal (Real.exp (h : ℝ)) *
        (ENNReal.ofReal (3 / 2 * ((b : ℝ) ^ 2 - (z : ℝ) ^ 2)) *
          ENNReal.ofReal (2 / (c * L ^ (h + 1) * R) ^ 2))) ≤
      ∑' h : ℕ, ENNReal.ofReal (Real.exp (h : ℝ) *
        (3 * (θ.D + 1) ^ 2 / c ^ 2 / (L ^ (h + 1)) ^ 2)) :=
    ENNReal.tsum_le_tsum hbound
  have hD1pos : 0 < θ.D + 1 := by linarith [θ.one_lt_K, θ.K_lt_U, θ.U_lt_D]
  have hCpos : 0 < 3 * (θ.D + 1) ^ 2 / c ^ 2 := by positivity
  have h5 : (∑' h : ℕ, ENNReal.ofReal (Real.exp (h : ℝ) *
        (3 * (θ.D + 1) ^ 2 / c ^ 2 / (L ^ (h + 1)) ^ 2))) =
      ENNReal.ofReal (3 * (θ.D + 1) ^ 2 / c ^ 2 / (L ^ 2 - Real.exp 1)) := by
    have hterm (h : ℕ) : Real.exp (h : ℝ) *
          (3 * (θ.D + 1) ^ 2 / c ^ 2 / (L ^ (h + 1)) ^ 2) =
        (3 * (θ.D + 1) ^ 2 / c ^ 2) *
          (Real.exp (h : ℝ) / (L ^ (h + 1)) ^ 2) := by ring
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun h => mul_nonneg hCpos.le (by positivity))
      ((summable_exp_div_pow hL hLsq).mul_left _)]
    congr 1
    rw [tsum_mul_left, tsum_exp_div_pow hL hLsq]
    field_simp
  calc
    (∑' q : List (IncrementTree × ℕ),
      (if IsDecVisit b z q then decWeight z q *
        ENNReal.ofReal (Real.exp (countNonShallow c L R q : ℝ)) else 0))
        ≤ ∑' q : List (IncrementTree × ℕ), Dq q * (1 + ce * ∑' h : ℕ, fh h q) := h1
    _ = 1 + ce * (∑' h : ℕ, ∑' q : List (IncrementTree × ℕ), Dq q * fh h q) := h2
    _ ≤ 1 + ce * (∑' h : ℕ, ENNReal.ofReal (Real.exp (h : ℝ)) *
          (ENNReal.ofReal (3 / 2 * ((b : ℝ) ^ 2 - (z : ℝ) ^ 2)) *
            ENNReal.ofReal (2 / (c * L ^ (h + 1) * R) ^ 2))) := by gcongr
    _ ≤ 1 + ce * (∑' h : ℕ, ENNReal.ofReal (Real.exp (h : ℝ) *
          (3 * (θ.D + 1) ^ 2 / c ^ 2 / (L ^ (h + 1)) ^ 2))) := by gcongr
    _ = 1 + ENNReal.ofReal (Real.exp 1 - 1) *
          ENNReal.ofReal (3 * (θ.D + 1) ^ 2 / c ^ 2 / (L ^ 2 - Real.exp 1)) := by
          rw [h5]

private lemma exp_sub_indicator_add_le (N : ℕ) (A : Prop) [Decidable A] :
    Real.exp ((N : ℝ) - (if A then 1 else 0)) +
        (1 - Real.exp (-1)) * (if A then 1 else 0) ≤ Real.exp (N : ℝ) := by
  by_cases hA : A
  · simp only [hA, ↓reduceIte]
    cases N with
    | zero =>
        norm_num only [Nat.cast_zero, sub_zero]
        rw [Real.exp_zero]
        ring_nf
        norm_num
    | succ m =>
        have hcast : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
        rw [hcast]
        have hm1 : 1 ≤ Real.exp (m : ℝ) := by
          simp
        have he2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
        have hepos : 0 < Real.exp (-1) := Real.exp_pos _
        have hadd : Real.exp ((m : ℝ) + 1) = Real.exp (m : ℝ) * Real.exp 1 := by
          rw [Real.exp_add]
        rw [Nat.cast_add, Nat.cast_one, hadd]
        have hdiff : 1 - Real.exp (-1) ≤ Real.exp (m : ℝ) * (Real.exp 1 - 1) := by
          have hfirst : 1 ≤ Real.exp (m : ℝ) * (Real.exp 1 - 1) := by
            have hge : 1 ≤ Real.exp 1 - 1 := by linarith
            calc
              1 ≤ Real.exp 1 - 1 := hge
              _ = 1 * (Real.exp 1 - 1) := by ring
              _ ≤ Real.exp (m : ℝ) * (Real.exp 1 - 1) := by gcongr
          have hle1 : 1 - Real.exp (-1) ≤ 1 := by linarith
          linarith
        nlinarith
  · simp only [hA, ↓reduceIte]
    ring_nf
    exact le_rfl

private lemma exp_sub_ennreal_le (N : ℕ) (A : Prop) [Decidable A] :
    ENNReal.ofReal (Real.exp ((N : ℝ) - (if A then 1 else 0))) +
        ENNReal.ofReal (1 - Real.exp (-1)) * (if A then 1 else 0) ≤
      ENNReal.ofReal (Real.exp (N : ℝ)) := by
  have hnn2 : 0 ≤ 1 - Real.exp (-1) := by
    have hle : Real.exp (-1) ≤ 1 := by
      simp
    linarith
  have hreal := exp_sub_indicator_add_le N A
  by_cases hA : A
  · simp only [hA, ↓reduceIte, mul_one]
    rw [← ENNReal.ofReal_add (Real.exp_nonneg _) hnn2]
    exact ENNReal.ofReal_le_ofReal (by simpa [hA] using hreal)
  · simp only [hA, ↓reduceIte, mul_zero, add_zero]
    exact ENNReal.ofReal_le_ofReal (by simp)

private lemma one_block_upper (θ : BlockParam) {c g p0 L R : ℝ}
    (hc : 0 < c) (_hg : 0 < g) (hp0 : 0 < p0) (hp0le : p0 ≤ 1 / 2)
    (hL1 : 1 ≤ L) (hL2 : 2 ≤ L) (hLsq : Real.exp 1 < L ^ 2)
    (hLbound : ENNReal.ofReal (Real.exp 1 - 1) *
      ENNReal.ofReal (3 * (θ.D + 1) ^ 2 / c ^ 2 / (L ^ 2 - Real.exp 1)) ≤
      ENNReal.ofReal (p0 / 4))
    (hR : 0 < R) (hR1 : 1 ≤ R) (_hcR : 1 ≤ c * R) (z : ℕ) (hzR : (z : ℝ) ≤ R / 2)
    (G : Set IncrementTree) (_hG : ∀ T ∈ G, ¬ Shallow (c * R) T)
    (hSuccess : ENNReal.ofReal p0 ≤ ∑' q : List (IncrementTree × ℕ),
      if IsDecVisit ⌈θ.D * R⌉₊ z q ∧ θ.Success c R G z q then decWeight z q else 0) :
    (∑' q : List (IncrementTree × ℕ),
      if IsDecVisit ⌈θ.D * R⌉₊ z q then decWeight z q *
        ENNReal.ofReal (blockExp c L R G z θ q) else 0) ≤
      ENNReal.ofReal (1 - p0 / 4) := by
  classical
  let b : ℕ := ⌈θ.D * R⌉₊
  let c0 : ℝ := 1 - Real.exp (-1)
  let ec0 : ℝ≥0∞ := ENNReal.ofReal c0
  let S : ℝ≥0∞ := ∑' q : List (IncrementTree × ℕ),
    if IsDecVisit b z q ∧ θ.Success c R G z q then decWeight z q else 0
  let T : ℝ≥0∞ := ∑' q : List (IncrementTree × ℕ),
    if IsDecVisit b z q then decWeight z q *
      ENNReal.ofReal (blockExp c L R G z θ q) else 0
  let E : ℝ≥0∞ := ∑' q : List (IncrementTree × ℕ),
    if IsDecVisit b z q then decWeight z q *
      ENNReal.ofReal (Real.exp (countNonShallow c L R q : ℝ)) else 0
  have hD1 : 1 < θ.D := by linarith [θ.one_lt_K, θ.K_lt_U, θ.U_lt_D]
  have hzbR : (z : ℝ) ≤ (b : ℝ) := by
    have hbR : θ.D * R ≤ (b : ℝ) := Nat.le_ceil _
    nlinarith
  have hzb : z ≤ b := by exact_mod_cast hzbR
  have hb : (b : ℝ) ≤ (θ.D + 1) * R := by
    have hlt : (b : ℝ) < θ.D * R + 1 := Nat.ceil_lt_add_one (by positivity)
    nlinarith
  have hE_bound := tsum_exp_count_le θ hc hR hL1 hL2 hLsq hzb hb hzR
  have hE' : E ≤ ENNReal.ofReal (1 + p0 / 4) := by
    have hstep : 1 + ENNReal.ofReal (Real.exp 1 - 1) *
        ENNReal.ofReal (3 * (θ.D + 1) ^ 2 / c ^ 2 / (L ^ 2 - Real.exp 1)) ≤
        1 + ENNReal.ofReal (p0 / 4) := by gcongr
    have hcombine : (1 : ℝ≥0∞) + ENNReal.ofReal (p0 / 4) =
        ENNReal.ofReal (1 + p0 / 4) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
    calc
      E ≤ 1 + ENNReal.ofReal (Real.exp 1 - 1) *
          ENNReal.ofReal (3 * (θ.D + 1) ^ 2 / c ^ 2 / (L ^ 2 - Real.exp 1)) := hE_bound
      _ ≤ 1 + ENNReal.ofReal (p0 / 4) := hstep
      _ = ENNReal.ofReal (1 + p0 / 4) := hcombine
  have hexp1 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hprod : Real.exp (-1) * Real.exp 1 = 1 := by
    rw [← Real.exp_add]
    norm_num
  have hexpneg_le : Real.exp (-1) ≤ 1 / 2 := by
    have hpos : 0 < Real.exp (-1) := Real.exp_pos _
    nlinarith
  have hc0half : (1 / 2 : ℝ) ≤ c0 := by dsimp [c0]; linarith
  have hc0nonneg : 0 ≤ c0 := by linarith
  have hpoint (q : List (IncrementTree × ℕ)) :
      (if IsDecVisit b z q then decWeight z q *
        ENNReal.ofReal (blockExp c L R G z θ q) else 0) +
        ec0 * (if IsDecVisit b z q ∧ θ.Success c R G z q then decWeight z q else 0) ≤
      (if IsDecVisit b z q then decWeight z q *
        ENNReal.ofReal (Real.exp (countNonShallow c L R q : ℝ)) else 0) := by
    by_cases hd : IsDecVisit b z q
    · simp only [hd, true_and, ↓reduceIte]
      have hsub := exp_sub_ennreal_le (countNonShallow c L R q) (θ.Success c R G z q)
      calc
        decWeight z q * ENNReal.ofReal (blockExp c L R G z θ q) +
            ec0 * (if θ.Success c R G z q then decWeight z q else 0)
            = decWeight z q * ENNReal.ofReal (blockExp c L R G z θ q) +
                decWeight z q * (ec0 * (if θ.Success c R G z q then 1 else 0)) := by
              by_cases hs : θ.Success c R G z q <;> simp [ec0, hs]
              ring
        _ = decWeight z q *
              (ENNReal.ofReal (blockExp c L R G z θ q) +
                ec0 * (if θ.Success c R G z q then 1 else 0)) := by ring
        _ ≤ decWeight z q *
              ENNReal.ofReal (Real.exp (countNonShallow c L R q : ℝ)) := by
              gcongr
              simpa [blockExp, ec0] using hsub
    · simp [hd]
  have hsumle : T + ec0 * S ≤ E := by
    have h := ENNReal.tsum_le_tsum hpoint
    have hleft : (∑' q : List (IncrementTree × ℕ),
        ((if IsDecVisit b z q then decWeight z q *
            ENNReal.ofReal (blockExp c L R G z θ q) else 0) +
          ec0 * (if IsDecVisit b z q ∧ θ.Success c R G z q then decWeight z q else 0))) =
        T + ec0 * S := by
      rw [ENNReal.tsum_add]
      congr 1
      simp only [ec0]
      rw [← ENNReal.tsum_mul_left]
    have hright : (∑' q : List (IncrementTree × ℕ),
        (if IsDecVisit b z q then decWeight z q *
          ENNReal.ofReal (Real.exp (countNonShallow c L R q : ℝ)) else 0)) = E := rfl
    rw [hleft, hright] at h
    exact h
  have hS : ENNReal.ofReal p0 ≤ S := by simpa [S, b] using hSuccess
  have hp02 : ENNReal.ofReal (p0 / 2) ≤ ec0 * S := by
    calc
      ENNReal.ofReal (p0 / 2) ≤ ENNReal.ofReal (c0 * p0) :=
        ENNReal.ofReal_le_ofReal (by nlinarith)
      _ = ec0 * ENNReal.ofReal p0 := by
            dsimp [ec0]
            exact ENNReal.ofReal_mul hc0nonneg
      _ ≤ ec0 * S := by gcongr
  have hTplus : T + ENNReal.ofReal (p0 / 2) ≤
      ENNReal.ofReal (1 - p0 / 4) + ENNReal.ofReal (p0 / 2) := by
    calc
      T + ENNReal.ofReal (p0 / 2) ≤ T + ec0 * S := by gcongr
      _ ≤ E := hsumle
      _ ≤ ENNReal.ofReal (1 + p0 / 4) := hE'
      _ = ENNReal.ofReal (1 - p0 / 4) + ENNReal.ofReal (p0 / 2) := by
            rw [← ENNReal.ofReal_add (by linarith) (by positivity)]
            congr 1
            ring
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hTplus

private inductive BlockTuple : ℕ → Type
  | nil : BlockTuple 0
  | cons {m : ℕ} (q : List (IncrementTree × ℕ)) (rest : BlockTuple m) : BlockTuple (m + 1)

private def concatTuple : {m : ℕ} → BlockTuple m → List (IncrementTree × ℕ)
  | 0, .nil => []
  | _, .cons q rest => q ++ concatTuple rest

private noncomputable def blockTsum : (m : ℕ) → (BlockTuple m → ℝ≥0∞) → ℝ≥0∞
  | 0, F => F .nil
  | m + 1, F => ∑' q : List (IncrementTree × ℕ),
      blockTsum m (fun rest => F (.cons q rest))

private lemma blockTsum_const_mul {m : ℕ} (c : ℝ≥0∞) (F : BlockTuple m → ℝ≥0∞) :
    blockTsum m (fun t => c * F t) = c * blockTsum m F := by
  induction m with
  | zero => rfl
  | succ m ih =>
      dsimp [blockTsum]
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro q
      exact ih (fun rest => F (.cons q rest))

private lemma blockTsum_zero (m : ℕ) : blockTsum m (fun _ => 0) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
      dsimp [blockTsum]
      simp [ih]

private lemma blockTsum_congr {m : ℕ} {F G : BlockTuple m → ℝ≥0∞}
    (h : ∀ t, F t = G t) : blockTsum m F = blockTsum m G := by
  induction m with
  | zero => exact h .nil
  | succ m ih =>
      dsimp [blockTsum]
      apply tsum_congr
      intro q
      apply ih
      intro rest
      exact h (.cons q rest)

private def TupleVisit (a : ℕ) (b : ℕ → ℕ) : {m : ℕ} → BlockTuple m → Prop
  | 0, .nil => True
  | _, .cons q rest => IsDecVisit (b 0) a q ∧ TupleVisit (b 0) (fun k => b (k + 1)) rest

private noncomputable def tupleProd (f : ℕ → List (IncrementTree × ℕ) → ℝ≥0∞) :
    {m : ℕ} → ℕ → BlockTuple m → ℝ≥0∞
  | 0, _, .nil => 1
  | _, j, .cons q rest => f j q * tupleProd f (j + 1) rest

private lemma blockTsum_tupleProd (f : ℕ → List (IncrementTree × ℕ) → ℝ≥0∞)
    (m j : ℕ) :
    blockTsum m (fun t => tupleProd f j t) =
      ∏ k ∈ Finset.range m, (∑' q : List (IncrementTree × ℕ), f (j + k) q) := by
  induction m generalizing j with
  | zero => simp [blockTsum, tupleProd]
  | succ m ih =>
      dsimp [blockTsum]
      have hstep : ∀ q : List (IncrementTree × ℕ),
          blockTsum m (fun rest => tupleProd f j (.cons q rest)) =
            f j q * ∏ k ∈ Finset.range m,
              (∑' q' : List (IncrementTree × ℕ), f (j + 1 + k) q') := by
        intro q
        have hcongr : blockTsum m (fun rest => tupleProd f j (.cons q rest)) =
            blockTsum m (fun rest => f j q * tupleProd f (j + 1) rest) := by
          apply blockTsum_congr
          intro rest
          simp [tupleProd]
        rw [hcongr, blockTsum_const_mul, ih (j + 1)]
      simp_rw [hstep]
      rw [ENNReal.tsum_mul_right, Finset.prod_range_succ', mul_comm]
      congr 1
      apply Finset.prod_congr rfl
      intro k hk
      rw [show j + 1 + k = j + (k + 1) by omega]

private lemma decWeight_append {a b : ℕ} (q q' : List (IncrementTree × ℕ))
    (hq : IsDecVisit b a q) :
    decWeight a (q ++ q') = decWeight a q * decWeight b q' := by
  induction q generalizing a with
  | nil =>
      simp only [IsDecVisit, IsFirstVisit, List.map_nil] at hq
      subst b
      simp [decWeight]
  | cons u q ih =>
      rcases u with ⟨T, j⟩
      simp only [IsDecVisit, IsFirstVisit, List.map_cons] at hq
      have htail : IsDecVisit b j q := hq.2
      have hih := ih htail
      simp only [List.cons_append, decWeight]
      rw [hih]
      ring

private lemma blockTsum_decomp_succ (a : ℕ) (b : ℕ → ℕ) (m : ℕ)
    (ha : a ≤ b 0) (hmono : Monotone b) (F : List (IncrementTree × ℕ) → ℝ≥0∞) :
    (∑' q : List (IncrementTree × ℕ),
      if IsDecVisit (b m) a q then decWeight a q * F q else 0) =
      blockTsum (m + 1) (fun t =>
        if TupleVisit a b t then decWeight a (concatTuple t) * F (concatTuple t) else 0) := by
  classical
  induction m generalizing a b F with
  | zero =>
      dsimp [blockTsum]
      apply tsum_congr
      intro q
      simp [TupleVisit, concatTuple]
  | succ m ih =>
      let G : BlockTuple (m + 2) → ℝ≥0∞ := fun t =>
        if TupleVisit a b t then decWeight a (concatTuple t) * F (concatTuple t) else 0
      change (∑' q : List (IncrementTree × ℕ),
          if IsDecVisit (b (m + 1)) a q then decWeight a q * F q else 0) =
        blockTsum (m + 2) G
      rw [show blockTsum (m + 2) G =
        ∑' q : List (IncrementTree × ℕ),
          blockTsum (m + 1) (fun rest => G (.cons q rest)) from rfl]
      rw [tsum_isDecVisit_append a (b 0) (b (m + 1)) ha (hmono (Nat.zero_le _)) F]
      apply tsum_congr
      intro q
      by_cases hq : IsDecVisit (b 0) a q
      · have hfactor : (∑' q' : List (IncrementTree × ℕ),
            (if IsDecVisit (b 0) a q ∧ IsDecVisit (b (m + 1)) (b 0) q' then
              decWeight a q * decWeight (b 0) q' * F (q ++ q') else 0)) =
            decWeight a q * (∑' q' : List (IncrementTree × ℕ),
              if IsDecVisit (b (m + 1)) (b 0) q' then
                decWeight (b 0) q' * F (q ++ q') else 0) := by
          rw [← ENNReal.tsum_mul_left]
          apply tsum_congr
          intro q'
          by_cases hq' : IsDecVisit (b (m + 1)) (b 0) q'
          · simp only [hq, hq', and_self, ↓reduceIte]
            ring
          · simp [hq']
        rw [hfactor]
        let bshift : ℕ → ℕ := fun k => b (k + 1)
        have hmono' : Monotone bshift := by
          intro x y hxy
          exact hmono (Nat.succ_le_succ hxy)
        have ha' : b 0 ≤ bshift 0 := hmono (Nat.zero_le _)
        have hinner := ih (a := b 0) (b := bshift) (F := fun r => F (q ++ r)) ha' hmono'
        have hinner' : (∑' q' : List (IncrementTree × ℕ),
              if IsDecVisit (b (m + 1)) (b 0) q' then
                decWeight (b 0) q' * F (q ++ q') else 0) =
            blockTsum (m + 1) (fun rest =>
              if TupleVisit (b 0) bshift rest then
                decWeight (b 0) (concatTuple rest) * F (q ++ concatTuple rest) else 0) := by
          simpa [bshift] using hinner
        have hRHSfun : blockTsum (m + 1) (fun rest => G (.cons q rest)) =
            decWeight a q * blockTsum (m + 1) (fun rest =>
              if TupleVisit (b 0) bshift rest then
                decWeight (b 0) (concatTuple rest) * F (q ++ concatTuple rest) else 0) := by
          rw [← blockTsum_const_mul]
          apply blockTsum_congr
          intro rest
          have hdec := decWeight_append q (concatTuple rest) hq
          have hconcat : concatTuple (BlockTuple.cons q rest) = q ++ concatTuple rest := rfl
          dsimp [G]
          by_cases hr : TupleVisit (b 0) bshift rest
          · have htv : TupleVisit a b (BlockTuple.cons q rest) := ⟨hq, hr⟩
            simp only [htv, hr, ↓reduceIte]
            rw [hconcat, hdec]
            ring
          · have htv : ¬ TupleVisit a b (BlockTuple.cons q rest) := by
              intro h; exact hr h.2
            simp [htv, hr]
        rw [hinner', hRHSfun]
      · have hzero : (∑' q' : List (IncrementTree × ℕ),
            (if IsDecVisit (b 0) a q ∧ IsDecVisit (b (m + 1)) (b 0) q' then
              decWeight a q * decWeight (b 0) q' * F (q ++ q') else 0)) = 0 := by
          simp [hq]
        rw [hzero]
        symm
        trans blockTsum (m + 1) (fun _ => 0)
        · apply blockTsum_congr
          intro rest
          have hnot : ¬ TupleVisit a b (BlockTuple.cons q rest) := by
            simp [TupleVisit, hq]
          dsimp [G]
          rw [ite_eq_right hnot]
        · exact blockTsum_zero _

/-- The scale `R` is good for a decorated path from `0`: one eligible index carries a tree of `G`,
and all other trees met before the first state at least `D R` are shallow. -/
def BlockParam.GoodScale (θ : BlockParam) (c R : ℝ) (G : Set IncrementTree)
    (q : List (IncrementTree × ℕ)) : Prop :=
  ∃ i, ∃ hi : i < q.length, θ.Eligible R (0 :: q.map Prod.snd) i ∧ q[i].1 ∈ G ∧
    ∀ j, ∀ hj : j < q.length, j ≠ i →
      (∀ k ≤ j, ((0 :: q.map Prod.snd).getD k 0 : ℝ) < θ.D * R) →
        Shallow (c * R) q[j].1

private lemma pathProb_ne_zero_of_decWeight_ne_zero (a : ℕ)
    (q : List (IncrementTree × ℕ)) (h : decWeight a q ≠ 0) :
    pathProb a (q.map Prod.snd) ≠ 0 := by
  induction q generalizing a with
  | nil => simp [pathProb]
  | cons u q ih =>
      rcases u with ⟨T, j⟩
      simp only [decWeight, List.map_cons, pathProb] at h ⊢
      have hrest : decWeight j q ≠ 0 := by
        intro hrest
        apply h
        simp [hrest]
      have hprob : prob a j ≠ 0 := by
        intro hprob
        apply h
        simp [hprob]
      exact mul_ne_zero hprob (ih j hrest)

private lemma mem_le_of_isFirstVisit (z a : ℕ) (hza : z ≤ a) (p : List ℕ)
    (hf : IsFirstVisit a z p) (hp : pathProb z p ≠ 0) :
    ∀ x ∈ z :: p, x ≤ a := by
  induction p generalizing z with
  | nil =>
      simp only [IsFirstVisit] at hf
      subst a
      simp
  | cons j p ih =>
      have hp' : prob z j ≠ 0 ∧ pathProb j p ≠ 0 := by
        simp only [pathProb] at hp
        exact mul_ne_zero_iff.mp hp
      have hstep : z ≤ j + 1 ∧ j ≤ z + 1 := by
        by_cases hz0 : z = 0
        · subst z
          have hj : j = 1 := by
            by_contra hj
            exact hp'.1 (by simp [prob, hj])
          omega
        · by_contra hn
          exact hp'.1 (by simp [prob, hz0, hn])
      have hza' : z < a := by
        simp only [IsFirstVisit] at hf
        omega
      have hja : j ≤ a := by omega
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hza
      · exact ih j hja hf.2 hp'.2 x (by simp [hx])

private lemma getD_shift (z a : ℕ) (p₁ p₂ : List ℕ) {i : ℕ} (hi : 0 < i) :
    (z :: (p₁ ++ p₂)).getD (p₁.length + i) 0 = (a :: p₂).getD i 0 := by
  rw [show z :: (p₁ ++ p₂) = (z :: p₁) ++ p₂ by rfl]
  rw [List.getD_append_right _ _ _ _ (by simp only [List.length_cons]; omega)]
  rw [show p₁.length + i - (z :: p₁).length = i - 1 by simp only [List.length_cons]; omega]
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  simp

private lemma eligible_shift (θ : BlockParam) {R : ℝ} {z a : ℕ} (hza : z ≤ a)
    (haU : (a : ℝ) ≤ θ.U * R) (haK : (a : ℝ) ≤ θ.K * R)
    {p₁ : List (IncrementTree × ℕ)} (hf : IsDecVisit a z p₁)
    (hp : pathProb z (p₁.map Prod.snd) ≠ 0)
    {p₂ : List (IncrementTree × ℕ)} {i : ℕ} (hi : i < p₂.length)
    (h : θ.Eligible R (a :: p₂.map Prod.snd) i) :
    θ.Eligible R (z :: (p₁ ++ p₂).map Prod.snd) (p₁.length + i) := by
  let s₁ := p₁.map Prod.snd
  let s₂ := p₂.map Prod.snd
  have hs₁len : s₁.length = p₁.length := by simp [s₁]
  have hs₂len : s₂.length = p₂.length := by simp [s₂]
  have hpre := mem_le_of_isFirstVisit z a hza s₁ hf hp
  have hglobal : (z :: (p₁ ++ p₂).map Prod.snd) = z :: (s₁ ++ s₂) := by
    simp [s₁, s₂]
  rw [hglobal]
  rcases h with ⟨hiN, hlo, hhi, ⟨j, hji, hjK⟩, k, hik, hkN, hkv, hkU⟩
  have hi0 : 0 < i := by omega
  have hj0 : 0 < j := by
    by_contra hj
    have hjz : j = 0 := by omega
    subst j
    have hget0 : (a :: s₂).getD 0 0 = a := by simp
    rw [hget0] at hjK
    linarith
  have hgeti := getD_shift z a s₁ s₂ (i := i) hi0
  have hgetj := getD_shift z a s₁ s₂ (i := j) hj0
  have hgetk := getD_shift z a s₁ s₂ (i := k) (by omega)
  have hgeti' : (z :: (s₁ ++ s₂)).getD (p₁.length + i) 0 = (a :: s₂).getD i 0 := by
    rw [← hs₁len]
    exact hgeti
  have hgetj' : (z :: (s₁ ++ s₂)).getD (p₁.length + j) 0 = (a :: s₂).getD j 0 := by
    rw [← hs₁len]
    exact hgetj
  have hgetk' : (z :: (s₁ ++ s₂)).getD (p₁.length + k) 0 = (a :: s₂).getD k 0 := by
    rw [← hs₁len]
    exact hgetk
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hlen : (z :: (s₁ ++ s₂)).length = p₁.length + p₂.length + 1 := by
      simp [s₁, s₂]
    rw [hlen]
    omega
  · rw [hgeti']
    exact hlo
  · rw [hgeti']
    exact hhi
  · exact ⟨p₁.length + j, by omega, by rw [hgetj']; exact hjK⟩
  · refine ⟨p₁.length + k, by omega, ?_, ?_, ?_⟩
    · have hlen : (z :: (s₁ ++ s₂)).length = p₁.length + p₂.length + 1 := by
        simp [s₁, s₂]
      have hklen : k < p₂.length + 1 := by simpa [s₂] using hkN
      rw [hlen]
      omega
    · rw [hgetk']
      exact hkv
    · intro t ht
      by_cases htp : t ≤ p₁.length
      · have htl : t < (z :: s₁).length := by
          simp only [List.length_cons, hs₁len]; omega
        have hget : (z :: (s₁ ++ s₂)).getD t 0 = (z :: s₁).getD t 0 := by
          rw [show z :: (s₁ ++ s₂) = (z :: s₁) ++ s₂ by rfl]
          rw [List.getD_append _ _ _ _ htl]
        rw [hget, List.getD_eq_getElem _ _ htl]
        have hnat := hpre _ (List.getElem_mem htl)
        have hreal : (((z :: s₁)[t] : ℕ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast hnat
        exact hreal.trans haU
      · let u := t - p₁.length
        have hu : 0 < u := by dsimp [u]; omega
        have hut : t = p₁.length + u := by dsimp [u]; omega
        have huk : u ≤ k := by dsimp [u]; omega
        have hgetu := getD_shift z a s₁ s₂ (i := u) hu
        have hgetu' : (z :: (s₁ ++ s₂)).getD (p₁.length + u) 0 = (a :: s₂).getD u 0 := by
          rw [← hs₁len]
          exact hgetu
        rw [hut, hgetu']
        exact hkU u huk

private lemma isFirstVisit_last {b a : ℕ} {l : List ℕ} (h : IsFirstVisit b a l)
    (hne : l ≠ []) : l.getLast hne = b := by
  induction l generalizing a with
  | nil => exact (hne rfl).elim
  | cons j l ih =>
      simp only [IsFirstVisit] at h
      cases l with
      | nil =>
          simp only [IsFirstVisit] at h
          simp [h.2]
      | cons k l =>
          have htailne : k :: l ≠ [] := by simp
          simpa using ih h.2 htailne

private lemma state_after_blocks (a b : ℕ) (p q suffix : List (IncrementTree × ℕ))
    (_hp : IsDecVisit a 0 p) (hq : IsDecVisit b a q) (hqne : q ≠ []) :
    ((0 :: (p ++ q ++ suffix).map Prod.snd).getD (p.length + q.length) 0) = b := by
  have hqmapne : q.map Prod.snd ≠ [] := by
    intro h
    apply hqne
    cases q with
    | nil => rfl
    | cons _ _ =>
        simp at h
  have hlast : (q.map Prod.snd).getLast hqmapne = b :=
    isFirstVisit_last hq hqmapne
  have hqlen : 0 < q.length := by
    cases q with
    | nil => contradiction
    | cons _ _ => simp
  rw [List.map_append, List.map_append]
  rw [show 0 :: (p.map Prod.snd ++ q.map Prod.snd ++ suffix.map Prod.snd) =
      (0 :: p.map Prod.snd) ++ (q.map Prod.snd ++ suffix.map Prod.snd) by
        simp [List.append_assoc]]
  have hind : (0 :: p.map Prod.snd).length ≤ p.length + q.length := by
    simp
    omega
  rw [List.getD_append_right _ _ _ _ hind]
  have hsub : p.length + q.length - (0 :: p.map Prod.snd).length = q.length - 1 := by
    simp
    omega
  rw [hsub]
  have hltq : q.length - 1 < (q.map Prod.snd).length := by
    simp
    omega
  rw [List.getD_append _ _ _ _ hltq]
  rw [List.getD_eq_getElem _ _ hltq]
  have hlast_eq : (q.map Prod.snd)[q.length - 1]'hltq =
      (q.map Prod.snd).getLast hqmapne := by
    rw [List.getLast_eq_getElem]
    simp
  rw [hlast_eq, hlast]

private lemma eligible_append_right (θ : BlockParam) {R : ℝ} {s t : List ℕ} {i : ℕ}
    (h : θ.Eligible R s i) : θ.Eligible R (s ++ t) i := by
  rcases h with ⟨hiN, hlo, hhi, ⟨j, hji, hjK⟩, k, hik, hkN, hkv, hkU⟩
  have hget (x : ℕ) (hx : x < s.length) : (s ++ t).getD x 0 = s.getD x 0 := by
    rw [List.getD_append _ _ _ _ hx]
  refine ⟨by simp; omega, ?_, ?_, ?_, ?_⟩
  · rw [hget i hiN]
    exact hlo
  · rw [hget i hiN]
    exact hhi
  · exact ⟨j, hji, by rw [hget j (by omega)]; exact hjK⟩
  · refine ⟨k, hik, by simp; omega, ?_, ?_⟩
    · rw [hget k hkN]
      exact hkv
    · intro x hx
      rw [hget x (by omega)]
      exact hkU x hx

private lemma spoiled_of_success (θ : BlockParam) {c R : ℝ} (_hR : 0 < R) (_hc : 0 < c)
    {G : Set IncrementTree} {a b : ℕ} {p q suffix : List (IncrementTree × ℕ)}
    (haU : (a : ℝ) ≤ θ.U * R) (haK : (a : ℝ) ≤ θ.K * R)
    (hbD : (b : ℝ) ≥ θ.D * R)
    (hpvisit : IsDecVisit a 0 p) (hpne : pathProb 0 (p.map Prod.snd) ≠ 0)
    (hqne : pathProb a (q.map Prod.snd) ≠ 0) (hqvisit : IsDecVisit b a q)
    (hsucc : θ.Success c R G a q)
    (hno : ¬ θ.GoodScale c R G (p ++ q ++ suffix)) :
    ∃ u ∈ p, ¬ Shallow (c * R) u.1 := by
  classical
  by_contra hnot
  push Not at hnot
  rcases hsucc with ⟨i, hi, hel, hmem, hsh⟩
  have hqnil : q ≠ [] := by
    intro hnil
    subst q
    simp at hi
  have hel0 := eligible_shift θ (Nat.zero_le a) haU haK hpvisit hpne hi hel
  have hel1 : θ.Eligible R (0 :: ((p ++ q ++ suffix).map Prod.snd)) (p.length + i) := by
    have h := eligible_append_right θ (s := 0 :: (p ++ q).map Prod.snd)
      (t := suffix.map Prod.snd) hel0
    simpa [List.map_append] using h
  have hfullne : p ++ q ++ suffix ≠ [] := by
    intro hnil
    have : (p ++ q ++ suffix).length = 0 := by simp [hnil]
    simp only [List.length_append] at this
    omega
  have hstate := state_after_blocks a b p q suffix hpvisit hqvisit hqnil
  refine hno ⟨p.length + i, ?_, hel1, ?_, ?_⟩
  · simp only [List.length_append]
    omega
  · have hidx : p.length + i < (p ++ q ++ suffix).length := by
      simp only [List.length_append]
      omega
    have hget : (p ++ q ++ suffix)[p.length + i]'hidx = q[i]'hi := by
      have hidx1 : p.length + i < (p ++ q).length := by
        simp only [List.length_append]
        omega
      have h1 : (p ++ q ++ suffix)[p.length + i]'hidx = (p ++ q)[p.length + i]'hidx1 :=
        List.getElem_append_left (as := p ++ q) (bs := suffix) hidx1
      have h2 : (p ++ q)[p.length + i]'hidx1 = q[i]'hi := by
        have h := List.getElem_append_right (as := p) (bs := q)
          (i := p.length + i) (by omega) (h₂ := hidx1)
        simp only [Nat.add_sub_cancel_left] at h
        exact h
      exact h1.trans h2
    rw [hget]
    exact hmem
  · intro j hj hji hlt
    by_cases hjp : j < p.length
    · have hj1 : j < (p ++ q).length := by
        simp only [List.length_append]
        omega
      have h1 : (p ++ q ++ suffix)[j]'hj = (p ++ q)[j]'hj1 :=
        List.getElem_append_left (as := p ++ q) (bs := suffix) hj1
      have h2 : (p ++ q)[j]'hj1 = p[j]'hjp :=
        List.getElem_append_left (as := p) (bs := q) hjp
      have hget : (p ++ q ++ suffix)[j]'hj = p[j]'hjp := h1.trans h2
      rw [hget]
      exact hnot (p[j]) (List.getElem_mem hjp)
    · by_cases hjq : j < p.length + q.length
      · let r := j - p.length
        have hrn : r < q.length := by dsimp [r]; omega
        have hj1 : j < (p ++ q).length := by
          simp only [List.length_append]
          omega
        have h1 : (p ++ q ++ suffix)[j]'hj = (p ++ q)[j]'hj1 :=
          List.getElem_append_left (as := p ++ q) (bs := suffix) hj1
        have h2 : (p ++ q)[j]'hj1 = q[r]'hrn := by
          have h := List.getElem_append_right (as := p) (bs := q)
            (i := j) (by omega) (h₂ := hj1)
          simpa [r] using h
        have hget : (p ++ q ++ suffix)[j]'hj = q[r]'hrn := h1.trans h2
        rw [hget]
        have hrne : r ≠ i := by
          intro hri
          apply hji
          dsimp [r] at hri
          omega
        exact hsh r hrn hrne
      · have hkj : p.length + q.length ≤ j := by omega
        exfalso
        have hltk := hlt (p.length + q.length) hkj
        rw [hstate] at hltk
        linarith

private def blockAt : {m : ℕ} → BlockTuple m → ℕ → List (IncrementTree × ℕ)
  | 0, _, _ => []
  | _ + 1, .cons q _, 0 => q
  | _ + 1, .cons _ rest, j + 1 => blockAt rest j

private def prefixBefore : {m : ℕ} → BlockTuple m → ℕ → List (IncrementTree × ℕ)
  | 0, _, _ => []
  | _ + 1, .cons _ _, 0 => []
  | _ + 1, .cons q rest, j + 1 => q ++ prefixBefore rest j

private def suffixAfter : {m : ℕ} → BlockTuple m → ℕ → List (IncrementTree × ℕ)
  | 0, _, _ => []
  | _ + 1, .cons _ rest, 0 => concatTuple rest
  | _ + 1, .cons _ rest, j + 1 => suffixAfter rest j

private lemma prefixBefore_zero {m : ℕ} (t : BlockTuple m) : prefixBefore t 0 = [] := by
  cases t with
  | nil => rfl
  | cons _ _ => rfl

private lemma tuple_split {m : ℕ} (t : BlockTuple m) (j : ℕ) (hj : j < m) :
    concatTuple t = prefixBefore t j ++ blockAt t j ++ suffixAfter t j := by
  induction t generalizing j with
  | nil => cases hj
  | @cons m0 q rest ih =>
      cases j with
      | zero =>
          simp [concatTuple, prefixBefore, blockAt, suffixAfter]
      | succ j =>
          have hj' : j < m0 := by simp at hj; omega
          have h := ih j hj'
          simp only [concatTuple, prefixBefore, blockAt, suffixAfter]
          rw [h]
          simp only [List.append_assoc]

private lemma mem_prefixBefore {m : ℕ} {t : BlockTuple m} {j : ℕ} {u : IncrementTree × ℕ}
    (hu : u ∈ prefixBefore t j) : ∃ i < j, u ∈ blockAt t i := by
  induction t generalizing j with
  | nil => simp [prefixBefore] at hu
  | @cons m0 q rest ih =>
      cases j with
      | zero => simp [prefixBefore] at hu
      | succ j =>
          simp only [prefixBefore, List.mem_append] at hu
          rcases hu with hq | hrest
          · exact ⟨0, by omega, by simpa [blockAt] using hq⟩
          · obtain ⟨i, hi, hmem⟩ := ih hrest
            exact ⟨i + 1, by omega, by simpa [blockAt] using hmem⟩

private def TuplePathNonzero (a : ℕ) (b : ℕ → ℕ) : {m : ℕ} → BlockTuple m → Prop
  | 0, .nil => True
  | _, .cons q rest => pathProb a (q.map Prod.snd) ≠ 0 ∧
      TuplePathNonzero (b 0) (fun k => b (k + 1)) rest

private lemma isFirstVisit_append (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c)
    (l l' : List ℕ) (hl : IsFirstVisit b a l) (hl' : IsFirstVisit c b l')
    (hprob : pathProb a l ≠ 0) : IsFirstVisit c a (l ++ l') := by
  induction l generalizing a with
  | nil =>
      simp only [IsFirstVisit] at hl
      subst a
      simpa using hl'
  | cons j l ih =>
      simp only [IsFirstVisit] at hl
      have hp : prob a j ≠ 0 ∧ pathProb j l ≠ 0 := by
        simp only [pathProb] at hprob
        exact mul_ne_zero_iff.mp hprob
      have hstep : a ≤ j + 1 ∧ j ≤ a + 1 := by
        by_cases ha0 : a = 0
        · subst a
          have hj : j = 1 := by
            by_contra hj
            exact hp.1 (by simp [prob, hj])
          omega
        · by_contra hn
          exact hp.1 (by simp [prob, ha0, hn])
      simp only [List.cons_append, IsFirstVisit]
      exact ⟨by omega, ih j (by omega) hl.2 hp.2⟩

private lemma pathProb_append (a b : ℕ) (l l' : List ℕ) (hl : IsFirstVisit b a l) :
    pathProb a (l ++ l') = pathProb a l * pathProb b l' := by
  induction l generalizing a with
  | nil =>
      simp only [IsFirstVisit] at hl
      subst a
      simp [pathProb]
  | cons j l ih =>
      simp only [IsFirstVisit] at hl
      simp only [List.cons_append, pathProb]
      rw [ih j hl.2, mul_assoc]

private lemma prefixBefore_isDecVisit : ∀ {m : ℕ} (t : BlockTuple m) (b : ℕ → ℕ),
    Monotone b → ∀ {a : ℕ}, a ≤ b 0 → TupleVisit a b t → TuplePathNonzero a b t →
      ∀ j, j ≤ m → IsDecVisit (if j = 0 then a else b (j - 1)) a (prefixBefore t j) := by
  intro m t
  induction t with
  | nil =>
      intro b hmono a ha hv hp j hj
      have hj0 : j = 0 := by simp at hj; omega
      subst j
      simp [prefixBefore, IsDecVisit, IsFirstVisit]
  | @cons m0 q rest ih =>
      intro b hmono a ha hv hp j hj
      cases j with
      | zero => simp [prefixBefore, IsDecVisit, IsFirstVisit]
      | succ j =>
          have hj' : j ≤ m0 := by simp at hj; omega
          by_cases hj0 : j = 0
          · subst j
            simp only [Nat.add_sub_cancel, prefixBefore]
            rw [prefixBefore_zero rest]
            simpa [IsDecVisit] using hv.1
          · have hrestvisit := ih (fun k => b (k + 1))
              (by intro x y hxy; exact hmono (Nat.succ_le_succ hxy))
              (by exact hmono (Nat.zero_le _)) hv.2 hp.2 j hj'
            have hjpos : 0 < j := Nat.pos_of_ne_zero hj0
            have hstart : (if j = 0 then b 0 else (fun k => b (k + 1)) (j - 1)) = b j := by
              rw [ite_eq_right hj0]
              dsimp only
              rw [Nat.sub_add_cancel (Nat.succ_le_of_lt hjpos)]
            rw [hstart] at hrestvisit
            have hq : IsDecVisit (b 0) a q := hv.1
            have hprobq : pathProb a (q.map Prod.snd) ≠ 0 := hp.1
            have hmono0j : b 0 ≤ b j := hmono (Nat.zero_le j)
            have hfirst := isFirstVisit_append a (b 0) (b j) ha hmono0j
              (q.map Prod.snd) ((prefixBefore rest j).map Prod.snd) hq hrestvisit hprobq
            simpa [IsDecVisit, List.map_append, prefixBefore, List.append_assoc] using hfirst

private lemma prefixBefore_pathProb : ∀ {m : ℕ} (t : BlockTuple m) (b : ℕ → ℕ),
    ∀ {a : ℕ}, TupleVisit a b t → TuplePathNonzero a b t →
      ∀ j, j ≤ m → pathProb a ((prefixBefore t j).map Prod.snd) ≠ 0 := by
  intro m t
  induction t with
  | nil =>
      intro b a hv hp j hj
      have hj0 : j = 0 := by simp at hj; omega
      subst j
      simp [prefixBefore, pathProb]
  | @cons m0 q rest ih =>
      intro b a hv hp j hj
      cases j with
      | zero => simp [prefixBefore, pathProb]
      | succ j =>
          have hj' : j ≤ m0 := by simp at hj; omega
          simp only [prefixBefore, List.map_append]
          rw [pathProb_append a (b 0) (q.map Prod.snd)
            ((prefixBefore rest j).map Prod.snd) hv.1]
          exact mul_ne_zero hp.1 (ih (fun k => b (k + 1)) hv.2 hp.2 j hj')

private lemma geom_R (R : ℕ → ℝ) {L : ℝ} (hR : ∀ j, R (j + 1) = L * R j) {i j : ℕ}
    (hij : i ≤ j) : R j = L ^ (j - i) * R i := by
  induction j with
  | zero =>
      have hi0 : i = 0 := by omega
      subst i
      simp
  | succ j ih =>
      by_cases h : i = j + 1
      · subst i
        simp
      · have hij' : i ≤ j := by omega
        rw [hR j, ih hij']
        have hsub : j + 1 - i = (j - i) + 1 := by omega
        rw [hsub, pow_succ]
        ring

private lemma tupleVisit_blockAt : ∀ {m : ℕ} (t : BlockTuple m) (b : ℕ → ℕ) {a : ℕ},
    TupleVisit a b t → ∀ j < m, IsDecVisit (b j) (if j = 0 then a else b (j - 1))
      (blockAt t j) := by
  intro m t
  induction t with
  | nil => intro b a hv j hj; cases hj
  | @cons m0 q rest ih =>
      intro b a hv j hj
      cases j with
      | zero => simpa [blockAt] using hv.1
      | succ j =>
          have hj' : j < m0 := by simpa using hj
          have h := ih (fun k => b (k + 1)) hv.2 j hj'
          have htarget : (if j = 0 then b 0 else (fun k => b (k + 1)) (j - 1)) =
              (if j + 1 = 0 then a else b (j + 1 - 1)) := by
            by_cases hj0 : j = 0
            · subst j; simp
            · have hjpos : 0 < j := Nat.pos_of_ne_zero hj0
              rw [ite_eq_right hj0, ite_eq_right (by omega : ¬ (j + 1 = 0))]
              dsimp only
              rw [Nat.sub_add_cancel (Nat.succ_le_of_lt hjpos)]
              rw [Nat.add_sub_cancel]
          rw [htarget] at h
          simpa [blockAt] using h

private lemma tuplePathNonzero_blockAt : ∀ {m : ℕ} (t : BlockTuple m) (b : ℕ → ℕ) {a : ℕ},
    TuplePathNonzero a b t → ∀ j < m,
      pathProb (if j = 0 then a else b (j - 1)) ((blockAt t j).map Prod.snd) ≠ 0 := by
  intro m t
  induction t with
  | nil => intro b a hp j hj; cases hj
  | @cons m0 q rest ih =>
      intro b a hp j hj
      cases j with
      | zero => simpa [blockAt] using hp.1
      | succ j =>
          have hj' : j < m0 := by simpa using hj
          have h := ih (fun k => b (k + 1)) hp.2 j hj'
          have htarget : (if j = 0 then b 0 else (fun k => b (k + 1)) (j - 1)) =
              (if j + 1 = 0 then a else b (j + 1 - 1)) := by
            by_cases hj0 : j = 0
            · subst j; simp
            · have hjpos : 0 < j := Nat.pos_of_ne_zero hj0
              rw [ite_eq_right hj0, ite_eq_right (by omega : ¬ (j + 1 = 0))]
              dsimp only
              rw [Nat.sub_add_cancel (Nat.succ_le_of_lt hjpos)]
              rw [Nat.add_sub_cancel]
          rw [htarget] at h
          simpa [blockAt] using h

private noncomputable def tupleDecWeight (a : ℕ) (b : ℕ → ℕ) :
    {m : ℕ} → BlockTuple m → ℝ≥0∞
  | 0, .nil => 1
  | _ + 1, .cons q rest =>
      decWeight a q * tupleDecWeight (b 0) (fun k => b (k + 1)) rest

private lemma decWeight_concatTuple_eq {a : ℕ} {b : ℕ → ℕ} {m : ℕ} (t : BlockTuple m)
    (hv : TupleVisit a b t) :
    decWeight a (concatTuple t) = tupleDecWeight a b t := by
  induction t generalizing a b with
  | nil => rfl
  | @cons m0 q rest ih =>
      have hvq : IsDecVisit (b 0) a q := hv.1
      have hrest := ih (a := b 0) (b := fun k => b (k + 1)) hv.2
      simp only [concatTuple, tupleDecWeight]
      rw [decWeight_append q (concatTuple rest) hvq, hrest]

private lemma tupleProd_add (f : ℕ → List (IncrementTree × ℕ) → ℝ≥0∞) :
    ∀ {m : ℕ} (t : BlockTuple m) (j s : ℕ),
      tupleProd f (j + s) t = tupleProd (fun k q => f (j + k) q) s t := by
  intro m t
  induction t with
  | nil => intro j s; rfl
  | @cons m0 q rest ih =>
      intro j s
      simp only [tupleProd]
      congr 1
      have h := ih j (s + 1)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

private lemma tupleDecWeight_eq_tupleProd (a : ℕ) (b : ℕ → ℕ) :
    ∀ {m : ℕ} (t : BlockTuple m),
      tupleDecWeight a b t =
        tupleProd (fun j q => decWeight (if j = 0 then a else b (j - 1)) q) 0 t := by
  intro m t
  induction t generalizing a b with
  | nil => rfl
  | @cons m0 q rest ih =>
      simp only [tupleDecWeight, tupleProd]
      congr 1
      have h0 := ih (a := b 0) (b := fun k => b (k + 1))
      have h1 := tupleProd_add (f := fun j q => decWeight (if j = 0 then a else b (j - 1)) q)
        (t := rest) (j := 1) (s := 0)
      rw [Nat.add_zero] at h1
      rw [h0, h1]
      apply congrArg (fun g => tupleProd g 0 rest)
      funext k q
      congr 1
      by_cases hk0 : k = 0
      · subst k; simp
      · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
        rw [ite_eq_right hk0, ite_eq_right (by omega : ¬ (1 + k = 0))]
        rw [Nat.sub_add_cancel (Nat.succ_le_of_lt hkpos)]
        have h1k : 1 + k - 1 = k := by omega
        rw [h1k]

private lemma tuplePathNonzero_of_tupleDecWeight_ne_zero :
    ∀ {m : ℕ} (t : BlockTuple m) (a : ℕ) (b : ℕ → ℕ),
      tupleDecWeight a b t ≠ 0 → TuplePathNonzero a b t := by
  intro m t
  induction t with
  | nil => intro a b h; trivial
  | @cons m0 q rest ih =>
      intro a b h
      simp only [tupleDecWeight] at h
      have hq : decWeight a q ≠ 0 := by
        intro hq0; apply h; simp [hq0]
      have hr : tupleDecWeight (b 0) (fun k => b (k + 1)) rest ≠ 0 := by
        intro hr0; apply h; simp [hr0]
      exact ⟨pathProb_ne_zero_of_decWeight_ne_zero a q hq,
        ih (b 0) (fun k => b (k + 1)) hr⟩

private lemma count_success_le_nonShallow (θ : BlockParam) {c L : ℝ} {M : ℕ}
    {R : ℕ → ℝ} {G : ℕ → Set IncrementTree} {bseq : ℕ → ℕ}
    (hc : 0 < c) (_hL1 : 1 ≤ L) (hL2 : 2 ≤ L)
    (hRpos : ∀ j, 0 < R j) (hcR1 : ∀ j, 1 ≤ c * R j)
    (hRstep : ∀ j, R (j + 1) = L * R j)
    (hbmono : Monotone bseq) (hbge : ∀ j, (bseq j : ℝ) ≥ θ.D * R j)
    (hstartU : ∀ j, ((if j = 0 then 0 else bseq (j - 1) : ℕ) : ℝ) ≤ θ.U * R j)
    (hstartK : ∀ j, ((if j = 0 then 0 else bseq (j - 1) : ℕ) : ℝ) ≤ θ.K * R j)
    (_hG : ∀ j < M, ∀ T ∈ G j, ¬ Shallow (c * R j) T)
    {t : BlockTuple M} (hv : TupleVisit 0 bseq t) (hpn : TuplePathNonzero 0 bseq t)
    (hno : ∀ j < M, ¬ θ.GoodScale c (R j) (G j) (concatTuple t)) :
    (∑ j ∈ Finset.range M,
      if θ.Success c (R j) (G j) (if j = 0 then 0 else bseq (j - 1)) (blockAt t j)
        then 1 else 0)
      ≤ ∑ j ∈ Finset.range M, countNonShallow c L (R j) (blockAt t j) := by
  classical
  let A : ℕ → ℕ := fun j =>
    if θ.Success c (R j) (G j) (if j = 0 then 0 else bseq (j - 1)) (blockAt t j)
      then 1 else 0
  let Sp : ℕ → ℕ → Prop := fun i j =>
    stepNonShallow c L (R i) (j - i - 1) (blockAt t i)
  have hspoil : ∀ j < M, A j = 1 → ∃ i < j, Sp i j := by
    intro j hj hAj
    have hsucc : θ.Success c (R j) (G j) (if j = 0 then 0 else bseq (j - 1)) (blockAt t j) := by
      by_contra h
      simp [A, h] at hAj
    have hmj : j ≤ M := le_of_lt hj
    have hpvisit : IsDecVisit (if j = 0 then 0 else bseq (j - 1)) 0 (prefixBefore t j) := by
      have h := prefixBefore_isDecVisit t bseq hbmono (Nat.zero_le (bseq 0)) hv hpn j hmj
      simpa using h
    have hpne : pathProb 0 ((prefixBefore t j).map Prod.snd) ≠ 0 :=
      prefixBefore_pathProb t bseq hv hpn j hmj
    have hqne := tuplePathNonzero_blockAt t bseq hpn j hj
    have hqvisit := tupleVisit_blockAt t bseq hv j hj
    have hno' : ¬ θ.GoodScale c (R j) (G j)
        (prefixBefore t j ++ blockAt t j ++ suffixAfter t j) := by
      have hsplit := tuple_split t j hj
      have hconcat : concatTuple t = prefixBefore t j ++ blockAt t j ++ suffixAfter t j := hsplit
      intro hgood
      apply hno j hj
      rwa [hconcat]
    have hspoiled := spoiled_of_success θ (hRpos j) hc (hstartU j) (hstartK j) (hbge j)
      hpvisit hpne hqne hqvisit hsucc hno'
    rcases hspoiled with ⟨u, hu, hns⟩
    obtain ⟨i, hij, hui⟩ := mem_prefixBefore hu
    refine ⟨i, hij, ?_⟩
    refine ⟨u, hui, ?_⟩
    have hgeom := geom_R R hRstep (le_of_lt hij)
    have hpow : (j - i - 1) + 1 = j - i := by omega
    have hthr : c * L ^ ((j - i - 1) + 1) * R i = c * R j := by
      rw [hpow, hgeom]
      ring
    simpa [hthr] using hns
  have hpoint (j : ℕ) (hj : j < M) :
      A j ≤ ∑ i ∈ Finset.range M, (if i < j ∧ Sp i j then 1 else 0) := by
    by_cases hAj : A j = 1
    · obtain ⟨i0, hi0, hsp⟩ := hspoil j hj hAj
      have hmem : i0 ∈ Finset.range M := Finset.mem_range.mpr (lt_trans hi0 hj)
      have hterm : (if i0 < j ∧ Sp i0 j then (1 : ℕ) else 0) = 1 := by
        simp [hi0, hsp]
      have hnonneg : ∀ i ∈ Finset.range M, 0 ≤ (if i < j ∧ Sp i j then (1 : ℕ) else 0) :=
        fun i _ => by split_ifs <;> omega
      have hle := Finset.single_le_sum hnonneg hmem
      rw [hAj]
      simpa [hterm] using hle
    · have hA0 : A j = 0 := by
        have hAle : A j ≤ 1 := by
          dsimp [A]
          split_ifs <;> omega
        omega
      simp [hA0]
  have hsum : (∑ j ∈ Finset.range M, A j) ≤
      ∑ j ∈ Finset.range M, ∑ i ∈ Finset.range M, (if i < j ∧ Sp i j then 1 else 0) := by
    apply Finset.sum_le_sum
    intro j hj
    exact hpoint j (Finset.mem_range.mp hj)
  have hswap : (∑ j ∈ Finset.range M, ∑ i ∈ Finset.range M,
        (if i < j ∧ Sp i j then 1 else 0)) =
      ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
        (if i < j ∧ Sp i j then 1 else 0) :=
    Finset.sum_comm
  have hper (i : ℕ) (hi : i < M) :
      (∑ j ∈ Finset.range M, (if i < j ∧ Sp i j then 1 else 0)) ≤
        countNonShallow c L (R i) (blockAt t i) := by
    let source := (Finset.range M).filter (fun j => i < j ∧ Sp i j)
    let target := ((Finset.range (qSize (blockAt t i))).filter
      (fun h => stepNonShallow c L (R i) h (blockAt t i)))
    have hsum_eq : (∑ j ∈ Finset.range M, (if i < j ∧ Sp i j then 1 else 0)) =
        source.card := by
      simp [source]
    rw [hsum_eq]
    have hmaps : Set.MapsTo (fun j => j - i - 1) (source : Set ℕ) (target : Set ℕ) := by
      intro j hj
      simp only [Finset.mem_coe, source, Finset.mem_filter, Finset.mem_range] at hj
      have hstep : Sp i j := hj.2.2
      have hh : j - i - 1 ∈ Finset.range (qSize (blockAt t i)) := by
        rw [Finset.mem_range]
        by_contra hnot
        have hqle : qSize (blockAt t i) ≤ j - i - 1 := by omega
        rcases hstep with ⟨u, hu, hns⟩
        have hnum : u.1.numNodes ≤ j - i - 1 :=
          (numNodes_le_qSize _ hu).trans hqle
        have hsh := tree_shallow_of_numNodes_lt (hcR := hcR1 i) (hL := hL2)
          (T := u.1) (h := j - i - 1) hnum
        have hgeom := geom_R R hRstep (le_of_lt hj.2.1)
        have hpow : (j - i - 1) + 1 = j - i := by omega
        have hthr : c * L ^ ((j - i - 1) + 1) * R i = c * R j := by
          rw [hpow, hgeom]; ring
        exact hns (by simpa [hthr] using hsh)
      exact Finset.mem_filter.mpr ⟨hh, hstep⟩
    have hinj : (source : Set ℕ).InjOn (fun j => j - i - 1) := by
      intro j₁ hj₁ j₂ hj₂ heq
      simp only [Finset.mem_coe, source, Finset.mem_filter, Finset.mem_range] at hj₁ hj₂
      dsimp only at heq
      omega
    have hcard := Finset.card_le_card_of_injOn (fun j => j - i - 1) hmaps hinj
    simpa [target, countNonShallow] using hcard
  calc
    (∑ j ∈ Finset.range M,
      if θ.Success c (R j) (G j) (if j = 0 then 0 else bseq (j - 1)) (blockAt t j)
        then 1 else 0)
        = ∑ j ∈ Finset.range M, A j := rfl
    _ ≤ ∑ j ∈ Finset.range M, ∑ i ∈ Finset.range M, (if i < j ∧ Sp i j then 1 else 0) := hsum
    _ = ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, (if i < j ∧ Sp i j then 1 else 0) := hswap
    _ ≤ ∑ i ∈ Finset.range M, countNonShallow c L (R i) (blockAt t i) := by
          apply Finset.sum_le_sum
          intro i hi
          exact hper i (Finset.mem_range.mp hi)

private lemma tupleProd_eq_blockAt (f : ℕ → List (IncrementTree × ℕ) → ℝ≥0∞) :
    ∀ {m : ℕ} (t : BlockTuple m),
      tupleProd f 0 t = ∏ j ∈ Finset.range m, f j (blockAt t j) := by
  intro m t
  induction t generalizing f with
  | nil => simp [tupleProd]
  | @cons m0 q rest ih =>
      simp only [tupleProd]
      have hshift := tupleProd_add f rest (j := 1) (s := 0)
      rw [Nat.add_zero] at hshift
      rw [hshift, ih (f := fun k q => f (1 + k) q)]
      rw [Finset.prod_range_succ']
      change f 0 q * ∏ k ∈ Finset.range m0, f (1 + k) (blockAt rest k) =
        (∏ k ∈ Finset.range m0, f (k + 1) (blockAt rest k)) * f 0 q
      rw [mul_comm]
      congr 1
      apply Finset.prod_congr rfl
      intro k hk
      rw [show k + 1 = 1 + k by omega]

private lemma tupleProd_blockFactor_eq {bseq : ℕ → ℕ} {m : ℕ} (t : BlockTuple m)
    (hv : TupleVisit 0 bseq t)
    (B : ℕ → List (IncrementTree × ℕ) → ℝ≥0∞) :
    (tupleProd (fun j q =>
      if IsDecVisit (bseq j) (if j = 0 then 0 else bseq (j - 1)) q then
        decWeight (if j = 0 then 0 else bseq (j - 1)) q * B j q else 0) 0 t) =
      (tupleProd (fun j q => decWeight (if j = 0 then 0 else bseq (j - 1)) q) 0 t) *
        ∏ j ∈ Finset.range m, B j (blockAt t j) := by
  rw [tupleProd_eq_blockAt, tupleProd_eq_blockAt]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j hj
  have hjlt : j < m := Finset.mem_range.mp hj
  have hvisit := tupleVisit_blockAt t bseq hv j hjlt
  simp [hvisit]

private lemma prod_exp_range (f : ℕ → ℝ) (M : ℕ) :
    (∏ j ∈ Finset.range M, Real.exp (f j)) =
      Real.exp (∑ j ∈ Finset.range M, f j) := by
  induction M with
  | zero => simp
  | succ M ih =>
      rw [Finset.prod_range_succ, Finset.sum_range_succ, Real.exp_add, ih]

private lemma tuple_noGood_le_prodBlockExp (θ : BlockParam) {c L : ℝ} {M : ℕ}
    {R : ℕ → ℝ} {G : ℕ → Set IncrementTree} {bseq : ℕ → ℕ}
    (hc : 0 < c) (hL1 : 1 ≤ L) (hL2 : 2 ≤ L)
    (hRpos : ∀ j, 0 < R j) (hcR1 : ∀ j, 1 ≤ c * R j)
    (hRstep : ∀ j, R (j + 1) = L * R j)
    (hbmono : Monotone bseq) (hbge : ∀ j, (bseq j : ℝ) ≥ θ.D * R j)
    (hstartU : ∀ j, ((if j = 0 then 0 else bseq (j - 1) : ℕ) : ℝ) ≤ θ.U * R j)
    (hstartK : ∀ j, ((if j = 0 then 0 else bseq (j - 1) : ℕ) : ℝ) ≤ θ.K * R j)
    (hG : ∀ j < M, ∀ T ∈ G j, ¬ Shallow (c * R j) T)
    {t : BlockTuple M} (hv : TupleVisit 0 bseq t) :
    decWeight 0 (concatTuple t) *
        (if ∀ j < M, ¬ θ.GoodScale c (R j) (G j) (concatTuple t) then 1 else 0) ≤
      tupleProd (fun j q =>
        if IsDecVisit (bseq j) (if j = 0 then 0 else bseq (j - 1)) q then
          decWeight (if j = 0 then 0 else bseq (j - 1)) q *
            ENNReal.ofReal (blockExp c L (R j) (G j)
              (if j = 0 then 0 else bseq (j - 1)) θ q) else 0) 0 t := by
  classical
  let start : ℕ → ℕ := fun j => if j = 0 then 0 else bseq (j - 1)
  let B : ℕ → List (IncrementTree × ℕ) → ℝ≥0∞ := fun j q =>
    ENNReal.ofReal (blockExp c L (R j) (G j) (start j) θ q)
  let f : ℕ → List (IncrementTree × ℕ) → ℝ≥0∞ := fun j q =>
    if IsDecVisit (bseq j) (start j) q then decWeight (start j) q * B j q else 0
  by_cases hgood : ∀ j < M, ¬ θ.GoodScale c (R j) (G j) (concatTuple t)
  · rw [ite_eq_left hgood, mul_one]
    have hconcat := decWeight_concatTuple_eq (a := 0) (b := bseq) t hv
    have hdec : tupleDecWeight 0 bseq t =
        tupleProd (fun j q => decWeight (if j = 0 then 0 else bseq (j - 1)) q) 0 t := by
      simpa using tupleDecWeight_eq_tupleProd 0 bseq t
    rw [hconcat, hdec]
    by_cases hzero : tupleDecWeight 0 bseq t = 0
    · have hzero' :
          tupleProd (fun j q => decWeight (if j = 0 then 0 else bseq (j - 1)) q) 0 t = 0 := by
        rw [← hdec]
        exact hzero
      rw [hzero']
      exact bot_le
    · have hpn : TuplePathNonzero 0 bseq t :=
        tuplePathNonzero_of_tupleDecWeight_ne_zero t 0 bseq hzero
      have hcount := count_success_le_nonShallow θ hc hL1 hL2 hRpos hcR1 hRstep
        hbmono hbge hstartU hstartK hG hv hpn hgood
      let Aexp : ℕ → ℝ := fun j =>
        if θ.Success c (R j) (G j) (start j) (blockAt t j) then 1 else 0
      let Nexp : ℕ → ℝ := fun j => (countNonShallow c L (R j) (blockAt t j) : ℝ)
      have hcountR : (∑ j ∈ Finset.range M, Aexp j) ≤ ∑ j ∈ Finset.range M, Nexp j := by
        have hcast : ((∑ j ∈ Finset.range M,
            (if θ.Success c (R j) (G j) (start j) (blockAt t j) then (1 : ℕ) else 0) : ℕ) : ℝ) ≤
            ((∑ j ∈ Finset.range M, countNonShallow c L (R j) (blockAt t j)) : ℕ) := by
          exact_mod_cast hcount
        simpa [Aexp, Nexp] using hcast
      have hsumexp : 0 ≤ ∑ j ∈ Finset.range M,
          ((countNonShallow c L (R j) (blockAt t j) : ℝ) -
            (if θ.Success c (R j) (G j) (start j) (blockAt t j) then 1 else 0)) := by
        have hsub : (∑ j ∈ Finset.range M,
            ((countNonShallow c L (R j) (blockAt t j) : ℝ) -
              (if θ.Success c (R j) (G j) (start j) (blockAt t j) then 1 else 0))) =
            (∑ j ∈ Finset.range M, Nexp j) - ∑ j ∈ Finset.range M, Aexp j := by
          rw [Finset.sum_sub_distrib]
        rw [hsub]
        linarith
      have hBprod_real : (1 : ℝ) ≤
          ∏ j ∈ Finset.range M, blockExp c L (R j) (G j) (start j) θ (blockAt t j) := by
        have hprod_eq : (∏ j ∈ Finset.range M,
            blockExp c L (R j) (G j) (start j) θ (blockAt t j)) =
            ∏ j ∈ Finset.range M, Real.exp
              ((countNonShallow c L (R j) (blockAt t j) : ℝ) -
                (if θ.Success c (R j) (G j) (start j) (blockAt t j) then 1 else 0)) := by
          apply Finset.prod_congr rfl
          intro j hj
          rfl
        rw [hprod_eq, prod_exp_range]
        calc
          (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
          _ ≤ Real.exp (∑ j ∈ Finset.range M,
              ((countNonShallow c L (R j) (blockAt t j) : ℝ) -
                (if θ.Success c (R j) (G j) (start j) (blockAt t j) then 1 else 0))) :=
              Real.exp_le_exp.mpr hsumexp
      have hBprod : (1 : ℝ≥0∞) ≤
          ∏ j ∈ Finset.range M, B j (blockAt t j) := by
        rw [← ENNReal.ofReal_one]
        calc
          ENNReal.ofReal 1 ≤ ENNReal.ofReal
              (∏ j ∈ Finset.range M, blockExp c L (R j) (G j) (start j) θ (blockAt t j)) :=
            ENNReal.ofReal_le_ofReal hBprod_real
          _ = ∏ j ∈ Finset.range M, B j (blockAt t j) := by
            change ENNReal.ofReal (∏ j ∈ Finset.range M,
                blockExp c L (R j) (G j) (start j) θ (blockAt t j)) =
              ∏ j ∈ Finset.range M,
                ENNReal.ofReal (blockExp c L (R j) (G j) (start j) θ (blockAt t j))
            rw [ENNReal.ofReal_prod_of_nonneg
              (f := fun j => blockExp c L (R j) (G j) (start j) θ (blockAt t j))
              (fun j _ => (Real.exp_pos _).le)]
      have hfactor := tupleProd_blockFactor_eq t hv B
      calc
        (tupleProd (fun j q => decWeight (if j = 0 then 0 else bseq (j - 1)) q) 0 t)
            = (tupleProd (fun j q => decWeight (if j = 0 then 0 else bseq (j - 1)) q) 0 t) *
                (1 : ℝ≥0∞) := (mul_one _).symm
        _ ≤ (tupleProd (fun j q => decWeight (if j = 0 then 0 else bseq (j - 1)) q) 0 t) *
              ∏ j ∈ Finset.range M, B j (blockAt t j) := by
              simpa [mul_comm] using mul_le_mul_left hBprod
                (tupleProd (fun j q => decWeight (if j = 0 then 0 else bseq (j - 1)) q) 0 t)
        _ = tupleProd f 0 t := hfactor.symm
  · have hgood' : ¬ (∀ j < M, ¬ θ.GoodScale c (R j) (G j) (concatTuple t)) := hgood
    rw [ite_eq_right hgood', mul_zero]
    exact bot_le

private lemma blockTsum_mono {m : ℕ} {F G : BlockTuple m → ℝ≥0∞}
    (h : ∀ t, F t ≤ G t) : blockTsum m F ≤ blockTsum m G := by
  induction m with
  | zero => exact h .nil
  | succ m ih =>
      dsimp [blockTsum]
      apply ENNReal.tsum_le_tsum
      intro q
      apply ih
      intro rest
      exact h (.cons q rest)

private lemma goodScale_append_of_boundary (θ : BlockParam) {c R : ℝ} {G : Set IncrementTree}
    {p suffix : List (IncrementTree × ℕ)} (hgood : θ.GoodScale c R G p)
    (hbound : ((0 :: p.map Prod.snd).getD p.length 0 : ℝ) ≥ θ.D * R) :
    θ.GoodScale c R G (p ++ suffix) := by
  classical
  rcases hgood with ⟨i, hi, hel, hmem, hsh⟩
  have hel' : θ.Eligible R (0 :: (p ++ suffix).map Prod.snd) i := by
    have h := eligible_append_right θ (s := 0 :: p.map Prod.snd)
      (t := suffix.map Prod.snd) hel
    simpa [List.map_append] using h
  refine ⟨i, by simp only [List.length_append]; omega, hel', ?_, ?_⟩
  · have hget : (p ++ suffix)[i]'(by simp only [List.length_append]; omega) = p[i]'hi :=
      List.getElem_append_left (as := p) (bs := suffix) hi
    rw [hget]
    exact hmem
  · intro j hj hji hlt
    by_cases hjp : j < p.length
    · have hj1 : j < (0 :: p.map Prod.snd ++ suffix.map Prod.snd).length := by
        simp only [List.length_append, List.length_cons, List.length_map]; omega
      have hgetp : (p ++ suffix)[j]'hj = p[j]'hjp :=
        List.getElem_append_left (as := p) (bs := suffix) hjp
      rw [hgetp]
      apply hsh j hjp hji
      intro k hk
      have hk1 : k < (0 :: p.map Prod.snd ++ suffix.map Prod.snd).length := by
        simp only [List.length_append, List.length_cons, List.length_map]; omega
      have hklen : k < (0 :: p.map Prod.snd).length := by
        simp only [List.length_cons, List.length_map]; omega
      have hget : ((0 :: (p ++ suffix).map Prod.snd).getD k 0) =
          ((0 :: p.map Prod.snd).getD k 0) := by
        simp only [List.map_append]
        rw [show 0 :: (p.map Prod.snd ++ suffix.map Prod.snd) =
          (0 :: p.map Prod.snd) ++ suffix.map Prod.snd by rfl]
        rw [List.getD_append _ _ _ _ hklen]
      have hfull := hlt k hk
      rw [hget] at hfull
      exact hfull
    · exfalso
      have hkj : p.length ≤ j := by omega
      have hltk := hlt p.length hkj
      have hglob : ((0 :: (p ++ suffix).map Prod.snd).getD p.length 0) =
          ((0 :: p.map Prod.snd).getD p.length 0) := by
        simp only [List.map_append]
        rw [show 0 :: (p.map Prod.snd ++ suffix.map Prod.snd) =
          (0 :: p.map Prod.snd) ++ suffix.map Prod.snd by rfl]
        have hltlen : p.length < (0 :: p.map Prod.snd).length := by simp
        rw [List.getD_append _ _ _ _ hltlen]
      rw [hglob] at hltk
      linarith

private lemma getD_cons_length : ∀ (l : List ℕ) (hne : l ≠ []),
    (0 :: l).getD l.length 0 = l.getLast hne := by
  intro l
  induction l with
  | nil => intro hne; contradiction
  | cons a l ih =>
      intro hne
      cases l with
      | nil => simp [List.getD]
      | cons b l' =>
          have hl0 : b :: l' ≠ [] := by simp
          have h := ih hl0
          simp only [List.length_cons]
          change (a :: b :: l').getD (l'.length + 1) 0 = (a :: b :: l').getLast hne
          change (b :: l').getD l'.length 0 = (b :: l').getLast hl0
          rw [← h]
          rfl

private lemma getD_end_of_isDecVisit {b a : ℕ} {p : List (IncrementTree × ℕ)}
    (h : IsDecVisit b a p) (hne : p ≠ []) :
    ((0 :: p.map Prod.snd).getD p.length 0) = b := by
  have hmapne : p.map Prod.snd ≠ [] := by
    intro hm
    apply hne
    cases p with
    | nil => rfl
    | cons _ _ => simp at hm
  have hlast : (p.map Prod.snd).getLast hmapne = b :=
    isFirstVisit_last h hmapne
  have hget := getD_cons_length (p.map Prod.snd) hmapne
  simpa [hlast] using hget

private lemma one_sub_pow_le_exp_neg {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) (M : ℕ) :
    (1 - x) ^ M ≤ Real.exp (-(x * (M : ℝ))) := by
  have hbase : 1 - x ≤ Real.exp (-x) := by
    linarith [Real.add_one_le_exp (-x)]
  have h0 : 0 ≤ 1 - x := by linarith
  have hpow : (1 - x) ^ M ≤ (Real.exp (-x)) ^ M :=
    pow_le_pow_left₀ h0 hbase M
  calc
    (1 - x) ^ M ≤ (Real.exp (-x)) ^ M := hpow
    _ = Real.exp ((M : ℝ) * (-x)) := (Real.exp_nat_mul (-x) M).symm
    _ = Real.exp (-(x * (M : ℝ))) := by congr 1; ring

private lemma many_scales_bound (θ : BlockParam) {c g p0 L : ℝ}
    (hc : 0 < c) (hg : 0 < g) (hp0 : 0 < p0) (hp0le : p0 ≤ 1 / 2)
    (hL1 : 1 ≤ L) (hL2 : 2 ≤ L) (hLsq : Real.exp 1 < L ^ 2)
    (hLbound : ENNReal.ofReal (Real.exp 1 - 1) *
      ENNReal.ofReal (3 * (θ.D + 1) ^ 2 / c ^ 2 / (L ^ 2 - Real.exp 1)) ≤
      ENNReal.ofReal (p0 / 4))
    {M : ℕ} {R : ℕ → ℝ} {G : ℕ → Set IncrementTree} {b : ℕ}
    (hRpos : ∀ j, 0 < R j) (hR1 : ∀ j, 1 ≤ R j) (hcR1 : ∀ j, 1 ≤ c * R j)
    (hRstep : ∀ j, R (j + 1) = L * R j)
    (hstart_half : ∀ j,
      ((if j = 0 then 0 else ⌈θ.D * R (j - 1)⌉₊ : ℕ) : ℝ) ≤ R j / 2)
    (hG : ∀ j < M, ∀ T ∈ G j, ¬ Shallow (c * R j) T)
    (hSuccess : ∀ j < M, ENNReal.ofReal p0 ≤
      ∑' q : List (IncrementTree × ℕ),
        if IsDecVisit ⌈θ.D * R j⌉₊ (if j = 0 then 0 else ⌈θ.D * R (j - 1)⌉₊) q ∧
          θ.Success c (R j) (G j) (if j = 0 then 0 else ⌈θ.D * R (j - 1)⌉₊) q
        then decWeight (if j = 0 then 0 else ⌈θ.D * R (j - 1)⌉₊) q else 0)
    (hb : ∀ j < M, ⌈θ.D * R j⌉₊ ≤ b) :
    (∑' q : List (IncrementTree × ℕ),
      if IsDecVisit b 0 q ∧ ∀ j < M, ¬ θ.GoodScale c (R j) (G j) q
      then decWeight 0 q else 0) ≤
      ENNReal.ofReal ((1 - p0 / 4) ^ M) := by
  let bseq : ℕ → ℕ := fun j => ⌈θ.D * R j⌉₊
  let start : ℕ → ℕ := fun j => if j = 0 then 0 else bseq (j - 1)
  let Fm : List (IncrementTree × ℕ) → ℝ≥0∞ := fun q =>
    if ∀ j < M, ¬ θ.GoodScale c (R j) (G j) q then 1 else 0
  have hDpos : 0 < θ.D := by linarith [θ.one_lt_K, θ.K_lt_U, θ.U_lt_D]
  have hD1 : 1 < θ.D := by linarith [θ.one_lt_K, θ.K_lt_U, θ.U_lt_D]
  have hU1 : 1 < θ.U := by linarith [θ.one_lt_K, θ.K_lt_U]
  by_cases hM : M = 0
  · subst M
    refine le_trans (b := ∑' q : List (IncrementTree × ℕ),
      if IsDecVisit b 0 q then decWeight 0 q else 0) ?_ ?_
    · apply ENNReal.tsum_le_tsum
      intro q
      by_cases hd : IsDecVisit b 0 q <;> simp [hd]
    · rw [tsum_isDecVisit 0 b (Nat.zero_le b)]
      simp
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM
    have hRmono : Monotone R := by
      intro i j hij
      rw [geom_R R hRstep hij]
      have hpow : 1 ≤ L ^ (j - i) := by
        have := pow_le_pow_right₀ hL1 (Nat.zero_le (j - i))
        simpa using this
      nlinarith [hRpos i]
    have hbmono : Monotone bseq := by
      intro i j hij
      dsimp [bseq]
      apply Nat.ceil_mono
      exact mul_le_mul_of_nonneg_left (hRmono hij) hDpos.le
    have hbge : ∀ j, (bseq j : ℝ) ≥ θ.D * R j := by
      intro j
      dsimp [bseq]
      exact Nat.le_ceil _
    have hstartU : ∀ j, (start j : ℝ) ≤ θ.U * R j := by
      intro j
      have h := hstart_half j
      have hhalf : (start j : ℝ) ≤ R j / 2 := by simpa [start, bseq] using h
      have hR := hRpos j
      have hmul : R j / 2 ≤ θ.U * R j := by nlinarith
      exact hhalf.trans hmul
    have hstartK : ∀ j, (start j : ℝ) ≤ θ.K * R j := by
      intro j
      have h := hstart_half j
      have hhalf : (start j : ℝ) ≤ R j / 2 := by simpa [start, bseq] using h
      have hR := hRpos j
      have hK1 : 1 < θ.K := θ.one_lt_K
      nlinarith
    have htargetEq : (∑' q : List (IncrementTree × ℕ),
        if IsDecVisit b 0 q ∧ ∀ j < m + 1, ¬ θ.GoodScale c (R j) (G j) q
        then decWeight 0 q else 0) =
        ∑' q : List (IncrementTree × ℕ),
          if IsDecVisit b 0 q then decWeight 0 q * Fm q else 0 := by
      apply tsum_congr
      intro q
      by_cases hd : IsDecVisit b 0 q
      · simp only [Fm, hd, true_and, ↓reduceIte]
        simp
      · simp [hd]
    let bM : ℕ := bseq m
    have hle : bM ≤ b := hb m (by omega)
    have hbMpos : 0 < bM := by
      have hge := hbge m
      have hpos : (0 : ℝ) < (bM : ℝ) :=
        lt_of_lt_of_le (mul_pos hDpos (hRpos m)) (by simpa [bM] using hge)
      exact_mod_cast hpos
    have hprefixBound : (∑' p : List (IncrementTree × ℕ),
        if IsDecVisit bM 0 p then decWeight 0 p * Fm p else 0) ≤
        ENNReal.ofReal ((1 - p0 / 4) ^ (m + 1)) := by
      have hdecompPrefix := blockTsum_decomp_succ 0 bseq m (Nat.zero_le _) hbmono Fm
      rw [hdecompPrefix]
      let B : ℕ → List (IncrementTree × ℕ) → ℝ≥0∞ := fun j q =>
        ENNReal.ofReal (blockExp c L (R j) (G j) (start j) θ q)
      let f : ℕ → List (IncrementTree × ℕ) → ℝ≥0∞ := fun j q =>
        if IsDecVisit (bseq j) (start j) q then decWeight (start j) q * B j q else 0
      have hstep1 : blockTsum (m + 1)
          (fun t => if TupleVisit 0 bseq t then
            decWeight 0 (concatTuple t) * Fm (concatTuple t) else 0) ≤
          blockTsum (m + 1) (fun t => tupleProd f 0 t) := by
        apply blockTsum_mono
        intro t
        by_cases hv : TupleVisit 0 bseq t
        · simp only [hv, ↓reduceIte]
          have hgoodEq : Fm (concatTuple t) =
              (if ∀ j < m + 1, ¬ θ.GoodScale c (R j) (G j) (concatTuple t) then 1 else 0) := rfl
          rw [hgoodEq]
          have hbound := tuple_noGood_le_prodBlockExp θ hc hL1 hL2 hRpos hcR1 hRstep
            hbmono hbge hstartU hstartK hG hv
          simpa [f, B, start] using hbound
        · simp [hv]
      have hstep2 : blockTsum (m + 1) (fun t => tupleProd f 0 t) =
          ∏ j ∈ Finset.range (m + 1),
            (∑' q : List (IncrementTree × ℕ), f j q) := by
        simpa [Nat.zero_add] using blockTsum_tupleProd f (m + 1) 0
      have hfactor (j : ℕ) (hj : j < m + 1) :
          (∑' q : List (IncrementTree × ℕ), f j q) ≤ ENNReal.ofReal (1 - p0 / 4) := by
        have hstart_le : (start j : ℝ) ≤ R j / 2 := by
          simpa [start, bseq] using hstart_half j
        have hsuccess_j : ENNReal.ofReal p0 ≤
            ∑' q : List (IncrementTree × ℕ),
              if IsDecVisit (bseq j) (start j) q ∧
                θ.Success c (R j) (G j) (start j) q then decWeight (start j) q else 0 := by
          simpa [bseq, start] using hSuccess j hj
        have h := one_block_upper θ hc hg hp0 hp0le hL1 hL2 hLsq hLbound
          (hRpos j) (hR1 j) (hcR1 j) (start j) hstart_le (G j) (hG j hj) hsuccess_j
        simpa [f, B] using h
      have hprodBound : (∏ j ∈ Finset.range (m + 1),
            (∑' q : List (IncrementTree × ℕ), f j q)) ≤
          ∏ _j ∈ Finset.range (m + 1), ENNReal.ofReal (1 - p0 / 4) := by
        exact Finset.prod_le_prod (fun j hj => hfactor j (Finset.mem_range.mp hj))
      have hconst : (∏ _j ∈ Finset.range (m + 1),
            ENNReal.ofReal (1 - p0 / 4)) = ENNReal.ofReal ((1 - p0 / 4) ^ (m + 1)) := by
        rw [← ENNReal.ofReal_prod_of_nonneg
          (f := fun _ : ℕ => 1 - p0 / 4)
          (fun _ _ => by linarith)]
        congr 1
        rw [Finset.prod_const, Finset.card_range]
      calc
        blockTsum (m + 1)
            (fun t => if TupleVisit 0 bseq t then
              decWeight 0 (concatTuple t) * Fm (concatTuple t) else 0)
            ≤ blockTsum (m + 1) (fun t => tupleProd f 0 t) := hstep1
        _ = ∏ j ∈ Finset.range (m + 1),
              (∑' q : List (IncrementTree × ℕ), f j q) := hstep2
        _ ≤ ∏ _j ∈ Finset.range (m + 1), ENNReal.ofReal (1 - p0 / 4) := hprodBound
        _ = ENNReal.ofReal ((1 - p0 / 4) ^ (m + 1)) := hconst
    have hdecomp := tsum_isDecVisit_append 0 bM b (Nat.zero_le _) hle Fm
    have hreduce : (∑' q : List (IncrementTree × ℕ),
        if IsDecVisit b 0 q then decWeight 0 q * Fm q else 0) ≤
        ∑' p : List (IncrementTree × ℕ),
          if IsDecVisit bM 0 p then decWeight 0 p * Fm p else 0 := by
      rw [hdecomp]
      apply ENNReal.tsum_le_tsum
      intro p
      by_cases hp : IsDecVisit bM 0 p
      · have hpne : p ≠ [] := by
          intro hp0
          subst p
          simp [IsDecVisit, IsFirstVisit] at hp
          omega
        have hstateEnd := getD_end_of_isDecVisit hp hpne
        have hboundary : ∀ j < m + 1,
            ((0 :: p.map Prod.snd).getD p.length 0 : ℝ) ≥ θ.D * R j := by
          intro j hj
          rw [hstateEnd]
          have hRle : R j ≤ R m := hRmono (by omega)
          have hge := hbge m
          have hmul : θ.D * R j ≤ θ.D * R m :=
            mul_le_mul_of_nonneg_left hRle hDpos.le
          exact hmul.trans (by simpa [bM] using hge)
        have hFle (q' : List (IncrementTree × ℕ)) : Fm (p ++ q') ≤ Fm p := by
          change (if ∀ j < m + 1, ¬ θ.GoodScale c (R j) (G j) (p ++ q') then 1 else 0) ≤
            (if ∀ j < m + 1, ¬ θ.GoodScale c (R j) (G j) p then 1 else 0)
          by_cases hgoodp : ∀ j < m + 1, ¬ θ.GoodScale c (R j) (G j) p
          · rw [ite_eq_left hgoodp]
            split_ifs <;> simp
          · have hnot : ¬ (∀ j < m + 1, ¬ θ.GoodScale c (R j) (G j) (p ++ q')) := by
              intro hall
              apply hgoodp
              intro j hj hGp
              exact hall j hj (goodScale_append_of_boundary θ hGp (hboundary j hj))
            rw [ite_eq_right hgoodp, ite_eq_right hnot]
        have hpoint (q' : List (IncrementTree × ℕ)) :
            (if IsDecVisit bM 0 p ∧ IsDecVisit b bM q' then
              decWeight 0 p * decWeight bM q' * Fm (p ++ q') else 0) ≤
            (if IsDecVisit b bM q' then
              decWeight 0 p * decWeight bM q' * Fm p else 0) := by
          by_cases hq' : IsDecVisit b bM q'
          · simp only [hp, hq', and_self, ↓reduceIte]
            gcongr
            exact hFle q'
          · simp [hq']
        have hin : (∑' q' : List (IncrementTree × ℕ),
            (if IsDecVisit bM 0 p ∧ IsDecVisit b bM q' then
              decWeight 0 p * decWeight bM q' * Fm (p ++ q') else 0)) ≤
            decWeight 0 p * Fm p := by
          calc
            (∑' q' : List (IncrementTree × ℕ),
              (if IsDecVisit bM 0 p ∧ IsDecVisit b bM q' then
                decWeight 0 p * decWeight bM q' * Fm (p ++ q') else 0))
                ≤ ∑' q' : List (IncrementTree × ℕ),
                    (if IsDecVisit b bM q' then
                      decWeight 0 p * decWeight bM q' * Fm p else 0) :=
                  ENNReal.tsum_le_tsum hpoint
            _ = (decWeight 0 p * Fm p) *
                  ∑' q' : List (IncrementTree × ℕ),
                    (if IsDecVisit b bM q' then decWeight bM q' else 0) := by
                  rw [← ENNReal.tsum_mul_left]
                  apply tsum_congr
                  intro q'
                  by_cases hq' : IsDecVisit b bM q'
                  · simp only [hq', ↓reduceIte]
                    ring
                  · simp [hq']
            _ = decWeight 0 p * Fm p := by
                  rw [tsum_isDecVisit bM b hle, mul_one]
        simpa [hp] using hin
      · simp [hp]
    calc
      (∑' q : List (IncrementTree × ℕ),
        if IsDecVisit b 0 q ∧ ∀ j < m + 1, ¬ θ.GoodScale c (R j) (G j) q
        then decWeight 0 q else 0)
          = ∑' q : List (IncrementTree × ℕ),
              if IsDecVisit b 0 q then decWeight 0 q * Fm q else 0 := htargetEq
      _ ≤ ∑' p : List (IncrementTree × ℕ),
            if IsDecVisit bM 0 p then decWeight 0 p * Fm p else 0 := hreduce
      _ ≤ ENNReal.ofReal ((1 - p0 / 4) ^ (m + 1)) := hprefixBound

open scoped Classical in
/-- **Many scales.** The probability that none of `M` well separated scales is good decays
exponentially in `M`, at a rate that does not depend on the ratio of the scales. -/
theorem BlockParam.exists_tsum_forall_not_goodScale_le (θ : BlockParam) {c g : ℝ}
    (hc : 0 < c) (hg : 0 < g) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
      ∃ R₀ : ℝ, ∀ (M : ℕ) (R : ℕ → ℝ) (G : ℕ → Set IncrementTree) (b : ℕ),
        R₀ ≤ R 0 → (∀ j, R (j + 1) = L * R j) → (∀ j < M, ⌈θ.D * R j⌉₊ ≤ b) →
        (∀ j < M, ∀ T ∈ G j, ¬ Shallow (c * R j) T) →
        (∀ j < M, ENNReal.ofReal (g / R j ^ 2) ≤
          ∑' T : IncrementTree, if T ∈ G j then T.weight else 0) →
        ∑' q : List (IncrementTree × ℕ),
          (if IsDecVisit b 0 q ∧ ∀ j < M, ¬ θ.GoodScale c (R j) (G j) q
            then decWeight 0 q else 0) ≤
          ENNReal.ofReal (Real.exp (-(ρ * M))) := by
  obtain ⟨pS, hpSpos, RS, hsuccess⟩ := θ.exists_le_tsum_success hc hg
  let p0 : ℝ := min pS (1 / 2)
  have hp0 : 0 < p0 := lt_min hpSpos (by norm_num)
  have hp0le : p0 ≤ 1 / 2 := min_le_right _ _
  have hpSle : p0 ≤ pS := min_le_left _ _
  let C : ℝ := 3 * (θ.D + 1) ^ 2 / c ^ 2
  have hCpos : 0 < C := by
    have hD1 : 0 < θ.D + 1 := by linarith [θ.one_lt_K, θ.K_lt_U, θ.U_lt_D]
    dsimp [C]
    positivity
  have he1pos : 0 < Real.exp 1 - 1 := by linarith [Real.add_one_le_exp 1]
  have hDpos : 0 < θ.D := by linarith [θ.one_lt_K, θ.K_lt_U, θ.U_lt_D]
  have hD1 : 1 < θ.D := by linarith [θ.one_lt_K, θ.K_lt_U, θ.U_lt_D]
  let Treal : ℝ := Real.exp 1 + 4 * (Real.exp 1 - 1) * C / p0
  obtain ⟨N, hN⟩ := exists_nat_gt Treal
  let L₀ : ℝ := max (max 2 (4 * θ.D)) (max 1 (N : ℝ))
  have hL0ge1 : 1 ≤ L₀ := by
    dsimp [L₀]
    have h1 : (1 : ℝ) ≤ max 1 (N : ℝ) := le_max_left _ _
    exact h1.trans (le_max_right _ _)
  refine ⟨p0 / 4, by positivity, L₀, hL0ge1, ?_⟩
  intro L hL
  have hLge2 : 2 ≤ L := by
    have : (2 : ℝ) ≤ max 2 (4 * θ.D) := le_max_left _ _
    exact this.trans ((le_max_left _ _).trans hL)
  have hLge4D : 4 * θ.D ≤ L := by
    have : (4 * θ.D) ≤ max 2 (4 * θ.D) := le_max_right _ _
    exact this.trans ((le_max_left _ _).trans hL)
  have hLge1 : 1 ≤ L := by linarith
  have hLge4 : 4 ≤ L := by nlinarith [hLge4D, hD1]
  have hLgeN : (N : ℝ) ≤ L := by
    have : (N : ℝ) ≤ max 1 (N : ℝ) := le_max_right _ _
    exact this.trans ((le_max_right _ _).trans hL)
  have hLgtT : Treal < L := lt_of_lt_of_le hN hLgeN
  have hLsq : Real.exp 1 < L ^ 2 := by
    have hLsqge : L ≤ L ^ 2 := by nlinarith
    have hTgt : Real.exp 1 < Treal := by
      dsimp [Treal]
      have hpos : 0 < 4 * (Real.exp 1 - 1) * C / p0 := by positivity
      linarith
    linarith
  have hLbound : ENNReal.ofReal (Real.exp 1 - 1) *
      ENNReal.ofReal (3 * (θ.D + 1) ^ 2 / c ^ 2 / (L ^ 2 - Real.exp 1)) ≤
      ENNReal.ofReal (p0 / 4) := by
    have hdenpos : 0 < L ^ 2 - Real.exp 1 := by linarith
    have hdenge : 4 * (Real.exp 1 - 1) * C / p0 ≤ L ^ 2 - Real.exp 1 := by
      have hLsqge : L ≤ L ^ 2 := by nlinarith
      have hleT : Treal ≤ L := le_of_lt hLgtT
      dsimp [Treal] at hleT
      linarith
    have hgoal : (Real.exp 1 - 1) * C ≤ (p0 / 4) * (L ^ 2 - Real.exp 1) := by
      have hkey : (p0 / 4) * (4 * (Real.exp 1 - 1) * C / p0) =
          (Real.exp 1 - 1) * C := by
        field_simp [ne_of_gt hp0]
      have hmul := mul_le_mul_of_nonneg_left hdenge (by positivity : 0 ≤ p0 / 4)
      simpa [hkey] using hmul
    have hreal : (Real.exp 1 - 1) * (C / (L ^ 2 - Real.exp 1)) ≤ p0 / 4 := by
      have hdenne : L ^ 2 - Real.exp 1 ≠ 0 := ne_of_gt hdenpos
      field_simp [hdenne]
      nlinarith [hgoal]
    rw [← ENNReal.ofReal_mul he1pos.le]
    exact ENNReal.ofReal_le_ofReal hreal
  let R₀ : ℝ := max (max RS 1) (max (1 / c) 4)
  refine ⟨R₀, ?_⟩
  intro M R G b hR0 hRstep hb hG hwG
  have hR0ge1 : 1 ≤ R₀ := by
    dsimp [R₀]
    have h1 : (1 : ℝ) ≤ max RS 1 := le_max_right _ _
    exact h1.trans (le_max_left _ _)
  have hR0geRS : RS ≤ R₀ := by
    dsimp [R₀]
    exact (le_max_left _ _).trans (le_max_left _ _)
  have hR0geInv : 1 / c ≤ R₀ := by
    dsimp [R₀]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hR0ge4 : 4 ≤ R₀ := by
    dsimp [R₀]
    exact (le_max_right _ _).trans (le_max_right _ _)
  have hR0pos : 0 < R₀ := by linarith
  have hR_ge : ∀ j, R₀ ≤ R j := by
    intro j
    have hgeom := geom_R R hRstep (Nat.zero_le j)
    have hjeq : R j = L ^ j * R 0 := by simpa using hgeom
    rw [hjeq]
    have hpow : 1 ≤ L ^ j := by
      have := pow_le_pow_right₀ hLge1 (Nat.zero_le j)
      simpa using this
    nlinarith [hR0]
  have hRpos : ∀ j, 0 < R j := fun j => lt_of_lt_of_le hR0pos (hR_ge j)
  have hR1 : ∀ j, 1 ≤ R j := fun j => hR0ge1.trans (hR_ge j)
  have hcR1 : ∀ j, 1 ≤ c * R j := by
    intro j
    have hcR0 : 1 ≤ c * R₀ := by
      have h := mul_le_mul_of_nonneg_left hR0geInv hc.le
      simpa [mul_one_div, hc.ne'] using h
    exact hcR0.trans (mul_le_mul_of_nonneg_left (hR_ge j) hc.le)
  have hstart_half : ∀ j,
      ((if j = 0 then 0 else ⌈θ.D * R (j - 1)⌉₊ : ℕ) : ℝ) ≤ R j / 2 := by
    intro j
    cases j with
    | zero =>
        simp
        linarith [hRpos 0]
    | succ k =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        have hlt : (⌈θ.D * R k⌉₊ : ℝ) < θ.D * R k + 1 :=
          Nat.ceil_lt_add_one (mul_nonneg hDpos.le (hRpos k).le)
        have hDR : θ.D * R k ≤ L * R k / 4 := by
          have hRk := hRpos k
          nlinarith
        have hquarter : 1 ≤ L * R k / 4 := by
          have := hR1 k
          nlinarith
        have hRstepk := hRstep k
        have hrw : R (k + 1) / 2 = L * R k / 2 := by rw [hRstepk]
        rw [hrw]
        nlinarith
  have hSuccess : ∀ j < M, ENNReal.ofReal p0 ≤
      ∑' q : List (IncrementTree × ℕ),
        if IsDecVisit ⌈θ.D * R j⌉₊ (if j = 0 then 0 else ⌈θ.D * R (j - 1)⌉₊) q ∧
          θ.Success c (R j) (G j) (if j = 0 then 0 else ⌈θ.D * R (j - 1)⌉₊) q
        then decWeight (if j = 0 then 0 else ⌈θ.D * R (j - 1)⌉₊) q else 0 := by
    intro j hj
    have hRj : RS ≤ R j := hR0geRS.trans (hR_ge j)
    have hS := hsuccess (R j) hRj (if j = 0 then 0 else ⌈θ.D * R (j - 1)⌉₊)
      (hstart_half j) (G j) (hG j hj) (hwG j hj)
    exact (ENNReal.ofReal_le_ofReal hpSle).trans hS
  have hmain := many_scales_bound θ hc hg hp0 hp0le hLge1 hLge2 hLsq hLbound
    hRpos hR1 hcR1 hRstep hstart_half hG hSuccess hb
  have hexp : (1 - p0 / 4) ^ M ≤ Real.exp (-((p0 / 4) * (M : ℝ))) :=
    one_sub_pow_le_exp_neg (by positivity) (by linarith) M
  exact hmain.trans (ENNReal.ofReal_le_ofReal hexp)

end SpineChain
end BrownianMap

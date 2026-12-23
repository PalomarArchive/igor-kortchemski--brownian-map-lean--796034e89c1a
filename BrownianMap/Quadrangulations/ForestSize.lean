/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Quadrangulations.FreeTree
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Logic.Equiv.Set
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Forest sizes for critical geometric trees

This module computes the law of the total number of edges of a finite family of independent
critical geometric trees with increments, proves the ballot formula and a uniform bound, estimates
the weight of trees with a prescribed number of edges, and bounds the tail of the number of corners
of such a family.
-/

@[expose] public section

open scoped ENNReal BigOperators
open BinaryTree

namespace BrownianMap.IncrementTree

/-- The number of edges of a finite family of trees. -/
def forestSize {k : ℕ} (T : Fin k → IncrementTree) : ℕ := ∑ i, (T i).numNodes

private noncomputable def q (k s : ℕ) : ℝ≥0∞ :=
  ∑' T : Fin k → IncrementTree, (if forestSize T = s then ∏ i, (T i).weight else 0)

private abbrev finConsEquiv (k : ℕ) :
    IncrementTree × (Fin k → IncrementTree) ≃ (Fin (k + 1) → IncrementTree) :=
  Fin.consEquiv (fun _ : Fin (k + 1) => IncrementTree)

private lemma forestSize_finCons (k : ℕ) (t : IncrementTree) (rest : Fin k → IncrementTree) :
    forestSize (finConsEquiv k (t, rest)) = t.numNodes + forestSize rest := by
  simp [forestSize, finConsEquiv, Fin.consEquiv, Fin.sum_univ_succ]

private lemma prod_weight_finCons (k : ℕ) (t : IncrementTree) (rest : Fin k → IncrementTree) :
    ∏ i, ((finConsEquiv k (t, rest)) i).weight = t.weight * ∏ i, (rest i).weight := by
  simp [finConsEquiv, Fin.consEquiv, Fin.prod_univ_succ]

private def finCons₂Equiv (k : ℕ) :
    IncrementTree × IncrementTree × (Fin k → IncrementTree) ≃ (Fin (k + 2) → IncrementTree) :=
  (Equiv.prodCongr (Equiv.refl IncrementTree) (finConsEquiv k)).trans (finConsEquiv (k + 1))

private lemma forestSize_finCons₂ (k : ℕ) (a b : IncrementTree) (rest : Fin k → IncrementTree) :
    forestSize (finCons₂Equiv k (a, b, rest)) =
      a.numNodes + b.numNodes + forestSize rest := by
  simp [finCons₂Equiv, finConsEquiv, forestSize, Fin.consEquiv, Fin.sum_univ_succ]
  omega

private lemma prod_weight_finCons₂ (k : ℕ) (a b : IncrementTree) (rest : Fin k → IncrementTree) :
    ∏ i, ((finCons₂Equiv k (a, b, rest)) i).weight =
      a.weight * (b.weight * ∏ i, (rest i).weight) := by
  simp [finCons₂Equiv, finConsEquiv, Fin.consEquiv, Fin.prod_univ_succ]

private noncomputable def nodeTerm (k s : ℕ) (a b : IncrementTree)
    (rest : Fin k → IncrementTree) : ℝ≥0∞ :=
  if (a.numNodes + b.numNodes + 1) + forestSize rest = s then
    (6⁻¹ : ℝ≥0∞) * (a.weight * b.weight) * ∏ i, (rest i).weight else 0

private def nonNilTreeEquiv :
    {T : IncrementTree // T ≠ .nil} ≃ SignType × IncrementTree × IncrementTree where
  toFun T := match T with
    | ⟨.nil, h⟩ => (h rfl).elim
    | ⟨.node ε a b, _⟩ => (ε, a, b)
  invFun p := ⟨.node p.1 p.2.1 p.2.2, by simp⟩
  left_inv T := by
    rcases T with ⟨T, hT⟩
    cases T with
    | nil => exact (hT rfl).elim
    | node ε a b => rfl
  right_inv p := by
    rcases p with ⟨ε, a, b⟩
    rfl

private lemma tsum_tree_eq_nil_add (f : IncrementTree → ℝ≥0∞) :
    ∑' T : IncrementTree, f T = f .nil + ∑' ε : SignType, ∑' a : IncrementTree,
      ∑' b : IncrementTree, f (.node ε a b) := by
  let s : Finset IncrementTree := {.nil}
  rw [← ENNReal.sum_add_tsum_compl s f]
  simp only [s, Finset.sum_singleton]
  congr 1
  let c : Set IncrementTree := Set.compl (s : Set IncrementTree)
  have hset : c = {T : IncrementTree | T ≠ .nil} := by
    ext x
    change ¬ (x ∈ (s : Set IncrementTree)) ↔ x ≠ .nil
    simp [s]
  let e' : SignType × IncrementTree × IncrementTree ≃ ↥c :=
    nonNilTreeEquiv.symm.trans (Set.equivOfEq hset.symm)
  change ∑' x : ↥c, f ↑x = _
  rw [← e'.tsum_eq (fun x : ↥c => f x.1)]
  rw [show (∑' ε : SignType, ∑' a : IncrementTree, ∑' b : IncrementTree, f (.node ε a b)) =
      ∑' p : SignType × IncrementTree × IncrementTree,
        (fun ε q => f (.node ε q.1 q.2)) p.1 p.2 from by
    symm
    rw [ENNReal.tsum_prod (f := fun ε (q : IncrementTree × IncrementTree) =>
      f (.node ε q.1 q.2))]
    apply tsum_congr
    intro ε
    rw [ENNReal.tsum_prod (f := fun a b => f (.node ε a b))]]
  apply tsum_congr
  rintro ⟨ε, a, b⟩
  rfl

private lemma q_zero_zero : q 0 0 = 1 := by
  simp [q, forestSize]

private lemma q_zero_succ (s : ℕ) : q 0 (s + 1) = 0 := by
  simp [q, forestSize]

private lemma node_part_eq (k s : ℕ) (hs : 0 < s) :
    (∑' a : IncrementTree, ∑' b : IncrementTree, ∑' rest : Fin k → IncrementTree,
      nodeTerm k s a b rest) = (6⁻¹ : ℝ≥0∞) * q (k + 2) (s - 1) := by
  have htriple : (∑' a : IncrementTree, ∑' b : IncrementTree, ∑' rest : Fin k → IncrementTree,
      nodeTerm k s a b rest) =
      ∑' p : IncrementTree × IncrementTree × (Fin k → IncrementTree),
        nodeTerm k s p.1 p.2.1 p.2.2 := by
    symm
    calc
      (∑' p : IncrementTree × IncrementTree × (Fin k → IncrementTree),
          nodeTerm k s p.1 p.2.1 p.2.2)
        = ∑' a : IncrementTree, ∑' q : IncrementTree × (Fin k → IncrementTree),
            (fun a (q : IncrementTree × (Fin k → IncrementTree)) =>
              nodeTerm k s a q.1 q.2) a q :=
          ENNReal.tsum_prod (f := fun a (q : IncrementTree × (Fin k → IncrementTree)) =>
            nodeTerm k s a q.1 q.2)
      _ = ∑' a : IncrementTree, ∑' b : IncrementTree, ∑' rest : Fin k → IncrementTree,
            nodeTerm k s a b rest := by
          apply tsum_congr
          intro a
          exact ENNReal.tsum_prod (f := fun b rest => nodeTerm k s a b rest)
  rw [htriple]
  have hq : (6⁻¹ : ℝ≥0∞) * q (k + 2) (s - 1) =
      ∑' F : Fin (k + 2) → IncrementTree,
        (if forestSize F = s - 1 then (6⁻¹ : ℝ≥0∞) * ∏ i, (F i).weight else 0) := by
    unfold q
    rw [← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro F
    split_ifs <;> simp
  rw [hq, ← (finCons₂Equiv k).tsum_eq (fun F : Fin (k + 2) → IncrementTree =>
    if forestSize F = s - 1 then (6⁻¹ : ℝ≥0∞) * ∏ i, (F i).weight else 0)]
  apply tsum_congr
  rintro ⟨a, b, rest⟩
  dsimp only
  rw [forestSize_finCons₂, prod_weight_finCons₂]
  have hiff : a.numNodes + b.numNodes + forestSize rest = s - 1 ↔
      (a.numNodes + b.numNodes + 1) + forestSize rest = s := by omega
  by_cases h : (a.numNodes + b.numNodes + 1) + forestSize rest = s
  · have h' : a.numNodes + b.numNodes + forestSize rest = s - 1 := hiff.mpr h
    simp only [nodeTerm, h, h', ite_true, mul_assoc]
  · have h' : ¬ (a.numNodes + b.numNodes + forestSize rest = s - 1) := fun hh => h (hiff.mp hh)
    simp only [nodeTerm, h, h', ite_false]

private lemma three_mul_inv_six : (3 : ℝ≥0∞) * 6⁻¹ = 2⁻¹ := by
  have h6 : (6 : ℝ≥0∞) = 2 * 3 := by norm_num
  rw [h6, ENNReal.mul_inv (by norm_num) (by norm_num)]
  rw [mul_left_comm, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]

private lemma q_succ (k s : ℕ) :
    q (k + 1) s = 2⁻¹ * q k s + (if 0 < s then 2⁻¹ * q (k + 2) (s - 1) else 0) := by
  have hcons : (∑' T : Fin (k + 1) → IncrementTree,
      (if forestSize T = s then ∏ i, (T i).weight else 0)) =
      ∑' t : IncrementTree, ∑' rest : Fin k → IncrementTree,
        (if t.numNodes + forestSize rest = s then
          t.weight * ∏ i, (rest i).weight else 0) := by
    rw [← (finConsEquiv k).tsum_eq (fun T : Fin (k + 1) → IncrementTree =>
      if forestSize T = s then ∏ i, (T i).weight else 0)]
    calc
      (∑' p : IncrementTree × (Fin k → IncrementTree),
          (if forestSize (finConsEquiv k p) = s then
            ∏ i, ((finConsEquiv k p) i).weight else 0))
        = ∑' t : IncrementTree, ∑' rest : Fin k → IncrementTree,
            (if forestSize (finConsEquiv k (t, rest)) = s then
              ∏ i, ((finConsEquiv k (t, rest)) i).weight else 0) := by
          exact ENNReal.tsum_prod (f := fun t rest =>
            if forestSize (finConsEquiv k (t, rest)) = s then
              ∏ i, ((finConsEquiv k (t, rest)) i).weight else 0)
      _ = ∑' t : IncrementTree, ∑' rest : Fin k → IncrementTree,
            (if t.numNodes + forestSize rest = s then
              t.weight * ∏ i, (rest i).weight else 0) := by
          apply tsum_congr
          intro t
          apply tsum_congr
          intro rest
          rw [forestSize_finCons, prod_weight_finCons]
  change (∑' T : Fin (k + 1) → IncrementTree,
      (if forestSize T = s then ∏ i, (T i).weight else 0)) =
    (2⁻¹ * q k s + (if 0 < s then 2⁻¹ * q (k + 2) (s - 1) else 0))
  rw [hcons]
  rw [tsum_tree_eq_nil_add (fun t : IncrementTree =>
    ∑' rest : Fin k → IncrementTree,
      (if t.numNodes + forestSize rest = s then
        t.weight * ∏ i, (rest i).weight else 0))]
  have hnil : (∑' rest : Fin k → IncrementTree,
      (if (.nil : IncrementTree).numNodes + forestSize rest = s then
        weight (.nil : IncrementTree) * ∏ i, (rest i).weight else 0))
      = (2⁻¹ : ℝ≥0∞) * q k s := by
    unfold q
    simp only [BinaryTree.numNodes, weight_nil, zero_add]
    rw [← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro rest
    split_ifs <;> simp
  rw [hnil]
  have hnodeSum : (∑' ε : SignType, ∑' a : IncrementTree, ∑' b : IncrementTree,
      ∑' rest : Fin k → IncrementTree,
        (if (BinaryTree.node ε a b).numNodes + forestSize rest = s then
          weight (BinaryTree.node ε a b) * ∏ i, (rest i).weight else 0))
      = 3 * (∑' a : IncrementTree, ∑' b : IncrementTree, ∑' rest : Fin k → IncrementTree,
          nodeTerm k s a b rest) := by
    have hεterm : ∀ (ε : SignType) (a b : IncrementTree) (rest : Fin k → IncrementTree),
        (if (BinaryTree.node ε a b).numNodes + forestSize rest = s then
          weight (BinaryTree.node ε a b) * ∏ i, (rest i).weight else 0) =
        nodeTerm k s a b rest := by
      intro ε a b rest
      simp [nodeTerm, weight_node, BinaryTree.numNodes]
    simp_rw [hεterm]
    rw [tsum_fintype]
    simp [SignType.univ_eq, Finset.sum_const, nsmul_eq_mul]
  rw [hnodeSum]
  by_cases hs : 0 < s
  · simp only [hs, ite_true]
    have hnd : (∑' a : IncrementTree, ∑' b : IncrementTree, ∑' rest : Fin k → IncrementTree,
        nodeTerm k s a b rest) = (6⁻¹ : ℝ≥0∞) * q (k + 2) (s - 1) :=
      node_part_eq k s hs
    rw [hnd, ← mul_assoc, three_mul_inv_six]
  · simp only [hs, ite_false]
    have hzero : (∑' a : IncrementTree, ∑' b : IncrementTree, ∑' rest : Fin k → IncrementTree,
        nodeTerm k s a b rest) = 0 := by
      apply ENNReal.tsum_eq_zero.2
      intro a
      apply ENNReal.tsum_eq_zero.2
      intro b
      apply ENNReal.tsum_eq_zero.2
      intro rest
      have h : ¬ ((a.numNodes + b.numNodes + 1) + forestSize rest = s) := by
        have hs0 : s = 0 := Nat.eq_zero_of_not_pos hs
        omega
      simp [nodeTerm, h]
    rw [hzero]
    simp

private noncomputable def F (k s : ℕ) : ℝ :=
  (k : ℝ) / ((2 * s + k : ℕ) : ℝ) * ((2 * s + k).choose s : ℝ) /
    (2 : ℝ) ^ (2 * s + k)

private lemma F_nonneg (k s : ℕ) : 0 ≤ F k s := by
  unfold F
  positivity

private lemma F_one_zero : F 1 0 = 1 / 2 := by
  norm_num [F]

private lemma F_zero_pos (s : ℕ) : F 0 s = 0 := by
  unfold F
  simp

private lemma F_succ_zero (k : ℕ) (hk : 1 ≤ k) :
    F (k + 1) 0 = (1 / 2 : ℝ) * F k 0 := by
  unfold F
  simp only [Nat.choose_zero_right, Nat.cast_one, mul_zero, zero_add]
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hk0, hk1]
  ring_nf

private lemma F_succ_pos (k s : ℕ) (hs : 1 ≤ s) :
    F (k + 1) s = (1 / 2 : ℝ) * F k s + (1 / 2 : ℝ) * F (k + 2) (s - 1) := by
  have h1n := Nat.choose_mul_succ_eq (2 * s + k) s
  have h1sub : 2 * s + k + 1 - s = s + k + 1 := by omega
  rw [h1sub] at h1n
  have h1 : ((2 * s + k).choose s : ℝ) * (((2 * s + k + 1 : ℕ) : ℝ)) =
      ((2 * s + k + 1).choose s : ℝ) * ((s + k + 1 : ℕ) : ℝ) := by
    exact_mod_cast h1n
  have h2n := Nat.choose_succ_right_eq (2 * s + k) (s - 1)
  have h2s : s - 1 + 1 = s := by omega
  have h2sub : 2 * s + k - (s - 1) = s + k + 1 := by omega
  rw [h2s, h2sub] at h2n
  have h2 : ((2 * s + k).choose s : ℝ) * (s : ℝ) =
      ((2 * s + k).choose (s - 1) : ℝ) * ((s + k + 1 : ℕ) : ℝ) := by
    exact_mod_cast h2n
  have hC : ((2 * s + k + 1).choose s : ℝ) =
      ((2 * s + k).choose s : ℝ) * (((2 * s + k + 1 : ℕ) : ℝ)) /
        ((s + k + 1 : ℕ) : ℝ) := by
    have hd : ((s + k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [eq_div_iff hd]
    linarith [h1]
  have hB : ((2 * s + k).choose (s - 1) : ℝ) =
      ((2 * s + k).choose s : ℝ) * (s : ℝ) / ((s + k + 1 : ℕ) : ℝ) := by
    have hd : ((s + k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [eq_div_iff hd]
    linarith [h2]
  have hk1 : 2 * s + (k + 1) = 2 * s + k + 1 := by omega
  have hk2 : 2 * (s - 1) + (k + 2) = 2 * s + k := by omega
  unfold F
  rw [hk1, hk2, hC, hB]
  have hm : ((2 * s + k : ℕ) : ℝ) ≠ 0 := by positivity
  have hm1 : (((2 * s + k + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  have hd : ((s + k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hpow : (2 : ℝ) ^ (2 * s + k + 1) ≠ 0 := by positivity
  have hpowm : (2 : ℝ) ^ (2 * (s - 1) + (k + 2)) ≠ 0 := by positivity
  field_simp [hm, hm1, hd, hpow, hpowm]
  push_cast
  ring

private lemma inv_two_eq_ofReal : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) := by norm_num
  rw [h2, ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
  norm_num

private lemma half_mul_ofReal (x : ℝ) :
    (2⁻¹ : ℝ≥0∞) * ENNReal.ofReal x = ENNReal.ofReal ((1 / 2 : ℝ) * x) := by
  rw [inv_two_eq_ofReal, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]

private lemma q_eq_formula_aux (N : ℕ) :
    ∀ k s : ℕ, 0 < k → 2 * s + k = N → q k s = ENNReal.ofReal (F k s) := by
  induction N using Nat.strong_induction_on with
  | h N IH =>
    intro k s hk hN
    obtain ⟨k0, rfl⟩ : ∃ k0, k = k0 + 1 := ⟨k - 1, by omega⟩
    rw [q_succ k0 s]
    by_cases hs : 0 < s
    · simp only [hs, ite_true]
      cases k0 with
      | zero =>
        obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
        simp only [zero_add, Nat.add_sub_cancel]
        have hq2 : q 2 s' = ENNReal.ofReal (F 2 s') := by
          apply IH (2 * s' + 2)
          · omega
          · decide
          · rfl
        rw [q_zero_succ, hq2]
        simp only [mul_zero, zero_add]
        rw [half_mul_ofReal]
        have hF : F 1 (s' + 1) = (1 / 2 : ℝ) * F 2 s' := by
          have h := F_succ_pos 0 (s' + 1) (by omega)
          rw [F_zero_pos (s' + 1)] at h
          simpa using h
        rw [← hF]
      | succ k1 =>
        have hq1 : q (k1 + 1) s = ENNReal.ofReal (F (k1 + 1) s) := by
          apply IH (2 * s + (k1 + 1))
          · omega
          · omega
          · rfl
        have hq2 : q (k1 + 3) (s - 1) = ENNReal.ofReal (F (k1 + 3) (s - 1)) := by
          apply IH (2 * (s - 1) + (k1 + 3))
          · omega
          · omega
          · rfl
        rw [hq1, hq2, half_mul_ofReal, half_mul_ofReal]
        rw [← ENNReal.ofReal_add
          (mul_nonneg (by norm_num) (F_nonneg _ _))
          (mul_nonneg (by norm_num) (F_nonneg _ _))]
        rw [F_succ_pos (k1 + 1) s (by omega)]
    · have hs0 : s = 0 := Nat.eq_zero_of_not_pos hs
      subst s
      simp only [lt_self_iff_false, ite_false, add_zero]
      cases k0 with
      | zero =>
        rw [q_zero_zero, mul_one, F_one_zero, inv_two_eq_ofReal]
      | succ k1 =>
        have hq : q (k1 + 1) 0 = ENNReal.ofReal (F (k1 + 1) 0) := by
          apply IH (2 * 0 + (k1 + 1))
          · omega
          · omega
          · rfl
        rw [hq, half_mul_ofReal, ← F_succ_zero (k1 + 1) (by omega)]

private lemma choose_le_of_le_le_half {n a b : ℕ} (hab : a ≤ b) (hb : b ≤ n / 2) :
    n.choose a ≤ n.choose b := by
  revert hb
  induction hab with
  | refl => intro _; rfl
  | step h ih =>
      intro hb
      exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

private lemma choose_bound_nat (k s : ℕ) (hk : 1 ≤ k) :
    (2 * s + k).choose s * k ≤ 2 * 2 ^ (2 * s + k) := by
  let m := 2 * s + k
  let S : Finset ℕ := Finset.Icc s (m / 2)
  have hmid : m / 2 = s + k / 2 := by
    simp only [m]
    omega
  have hcard : k ≤ 2 * S.card := by
    have hc : S.card = m / 2 + 1 - s := Nat.card_Icc s (m / 2)
    rw [hc, hmid]
    omega
  have hmono : S.card * m.choose s ≤ ∑ j ∈ S, m.choose j := by
    have hconst : (∑ j ∈ S, m.choose s) = S.card * m.choose s := by
      exact Finset.sum_const_nat (s := S) (f := fun _ => m.choose s) (m := m.choose s)
        (by intro x hx; rfl)
    rw [← hconst]
    apply Finset.sum_le_sum
    intro j hj
    rw [Finset.mem_Icc] at hj
    exact choose_le_of_le_le_half hj.1 hj.2
  have hsubset : S ⊆ Finset.range (m + 1) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    simp only [Finset.mem_range]
    omega
  have hsum : (∑ j ∈ S, m.choose j) ≤ 2 ^ m := by
    calc
      (∑ j ∈ S, m.choose j) ≤ ∑ j ∈ Finset.range (m + 1), m.choose j :=
        Finset.sum_le_sum_of_subset_of_nonneg hsubset (by intro x _ _; exact Nat.zero_le _)
      _ = 2 ^ m := Nat.sum_range_choose m
  have hbound : S.card * m.choose s ≤ 2 ^ m := hmono.trans hsum
  calc
    m.choose s * k = k * m.choose s := Nat.mul_comm _ _
    _ ≤ (2 * S.card) * m.choose s := Nat.mul_le_mul_right _ hcard
    _ = 2 * (S.card * m.choose s) := by rw [Nat.mul_assoc]
    _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left _ hbound

private lemma choose_div_pow_le (k s : ℕ) (hk : 1 ≤ k) :
    ((2 * s + k).choose s : ℝ) / (2 : ℝ) ^ (2 * s + k) ≤ 2 / (k : ℝ) := by
  have hnat := choose_bound_nat k s hk
  have hcast : ((2 * s + k).choose s : ℝ) * (k : ℝ) ≤ 2 * (2 : ℝ) ^ (2 * s + k) := by
    exact_mod_cast hnat
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (2 * s + k) := by positivity
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  rw [div_le_div_iff₀ hpow hkpos]
  exact hcast

private lemma F_le (k s : ℕ) (hk : 1 ≤ k) :
    F k s ≤ 2 / ((2 * s + k : ℕ) : ℝ) := by
  unfold F
  have hm : (0 : ℝ) < ((2 * s + k : ℕ) : ℝ) := by positivity
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hb := choose_div_pow_le k s hk
  calc
    (k : ℝ) / ((2 * s + k : ℕ) : ℝ) * ((2 * s + k).choose s : ℝ) /
        (2 : ℝ) ^ (2 * s + k)
      = ((k : ℝ) / ((2 * s + k : ℕ) : ℝ)) *
          (((2 * s + k).choose s : ℝ) / (2 : ℝ) ^ (2 * s + k)) := by ring
    _ ≤ ((k : ℝ) / ((2 * s + k : ℕ) : ℝ)) * (2 / (k : ℝ)) := by
        apply mul_le_mul_of_nonneg_left hb
        positivity
    _ = 2 / ((2 * s + k : ℕ) : ℝ) := by
        field_simp [hm.ne', hkpos.ne']

private lemma centralBinom_upper_sq (m : ℕ) :
    (2 * m + 1) * Nat.centralBinom m ^ 2 ≤ 16 ^ m := by
  induction m with
  | zero => simp [Nat.centralBinom]
  | succ m ih =>
    have hrec := Nat.succ_mul_centralBinom_succ m
    have hsq : (m + 1) ^ 2 * Nat.centralBinom (m + 1) ^ 2 =
        4 * (2 * m + 1) ^ 2 * Nat.centralBinom m ^ 2 := by
      calc
        (m + 1) ^ 2 * Nat.centralBinom (m + 1) ^ 2 =
            ((m + 1) * Nat.centralBinom (m + 1)) ^ 2 := by ring
        _ = (2 * (2 * m + 1) * Nat.centralBinom m) ^ 2 := by rw [hrec]
        _ = 4 * (2 * m + 1) ^ 2 * Nat.centralBinom m ^ 2 := by ring
    have hcoef : 4 * (2 * m + 1) ^ 2 * ((2 * m + 1) + 2) * Nat.centralBinom m ^ 2 ≤
        16 * (m + 1) ^ 2 * (2 * m + 1) * Nat.centralBinom m ^ 2 := by
      apply Nat.mul_le_mul_right
      have hid : 16 * (m + 1) ^ 2 * (2 * m + 1) =
          4 * (2 * m + 1) ^ 2 * ((2 * m + 1) + 2) + 4 * (2 * m + 1) := by ring
      rw [hid]
      exact Nat.le_add_right _ _
    have hmul : (m + 1) ^ 2 * ((2 * (m + 1) + 1) * Nat.centralBinom (m + 1) ^ 2) ≤
        16 * (m + 1) ^ 2 * ((2 * m + 1) * Nat.centralBinom m ^ 2) := by
      calc
        (m + 1) ^ 2 * ((2 * (m + 1) + 1) * Nat.centralBinom (m + 1) ^ 2) =
            (2 * (m + 1) + 1) * ((m + 1) ^ 2 * Nat.centralBinom (m + 1) ^ 2) := by ring
        _ = (2 * m + 3) * (4 * (2 * m + 1) ^ 2 * Nat.centralBinom m ^ 2) := by
          rw [hsq]
          ring
        _ = 4 * (2 * m + 1) ^ 2 * ((2 * m + 1) + 2) * Nat.centralBinom m ^ 2 := by ring
        _ ≤ 16 * (m + 1) ^ 2 * (2 * m + 1) * Nat.centralBinom m ^ 2 := hcoef
        _ = 16 * (m + 1) ^ 2 * ((2 * m + 1) * Nat.centralBinom m ^ 2) := by ring
    calc
      (2 * (m + 1) + 1) * Nat.centralBinom (m + 1) ^ 2 ≤ 16 ^ (m + 1) := by
        have hmul2 : (m + 1) ^ 2 * ((2 * (m + 1) + 1) * Nat.centralBinom (m + 1) ^ 2) ≤
            (m + 1) ^ 2 * 16 ^ (m + 1) := by
          calc
            (m + 1) ^ 2 * ((2 * (m + 1) + 1) * Nat.centralBinom (m + 1) ^ 2)
                ≤ 16 * (m + 1) ^ 2 * ((2 * m + 1) * Nat.centralBinom m ^ 2) := hmul
            _ ≤ 16 * (m + 1) ^ 2 * 16 ^ m := Nat.mul_le_mul_left _ ih
            _ = (m + 1) ^ 2 * 16 ^ (m + 1) := by ring
        exact Nat.le_of_mul_le_mul_left hmul2 (by positivity)

private lemma centralBinom_lower_sq (m : ℕ) (hm : 1 ≤ m) :
    16 ^ m ≤ 4 * m * Nat.centralBinom m ^ 2 := by
  induction m, hm using Nat.le_induction with
  | base => simp [Nat.centralBinom]
  | succ m hm ih =>
    have hrec := Nat.succ_mul_centralBinom_succ m
    have hsq : (m + 1) ^ 2 * Nat.centralBinom (m + 1) ^ 2 =
        4 * (2 * m + 1) ^ 2 * Nat.centralBinom m ^ 2 := by
      calc
        (m + 1) ^ 2 * Nat.centralBinom (m + 1) ^ 2 =
            ((m + 1) * Nat.centralBinom (m + 1)) ^ 2 := by ring
        _ = (2 * (2 * m + 1) * Nat.centralBinom m) ^ 2 := by rw [hrec]
        _ = 4 * (2 * m + 1) ^ 2 * Nat.centralBinom m ^ 2 := by ring
    have hcoef : 64 * m * (m + 1) * Nat.centralBinom m ^ 2 ≤
        16 * (2 * m + 1) ^ 2 * Nat.centralBinom m ^ 2 := by
      apply Nat.mul_le_mul_right
      have hid : 64 * m * (m + 1) + 16 = 16 * (2 * m + 1) ^ 2 := by ring
      rw [← hid]
      exact Nat.le_add_right _ _
    have hmul : (m + 1) * (16 * (4 * m * Nat.centralBinom m ^ 2)) ≤
        (m + 1) * (4 * (m + 1) * Nat.centralBinom (m + 1) ^ 2) := by
      calc
        (m + 1) * (16 * (4 * m * Nat.centralBinom m ^ 2)) =
            64 * m * (m + 1) * Nat.centralBinom m ^ 2 := by ring
        _ ≤ 16 * (2 * m + 1) ^ 2 * Nat.centralBinom m ^ 2 := hcoef
        _ = 4 * (4 * (2 * m + 1) ^ 2 * Nat.centralBinom m ^ 2) := by ring
        _ = 4 * ((m + 1) ^ 2 * Nat.centralBinom (m + 1) ^ 2) := by rw [hsq]
        _ = 4 * (m + 1) ^ 2 * Nat.centralBinom (m + 1) ^ 2 := by ring
        _ = (m + 1) * (4 * (m + 1) * Nat.centralBinom (m + 1) ^ 2) := by ring
    have hstep : 16 * (4 * m * Nat.centralBinom m ^ 2) ≤
        4 * (m + 1) * Nat.centralBinom (m + 1) ^ 2 :=
      Nat.le_of_mul_le_mul_left hmul (by positivity)
    calc
      16 ^ (m + 1) = 16 * 16 ^ m := by ring
      _ ≤ 16 * (4 * m * Nat.centralBinom m ^ 2) := Nat.mul_le_mul_left _ ih
      _ ≤ 4 * (m + 1) * Nat.centralBinom (m + 1) ^ 2 := hstep

private lemma sq_four_pow (m : ℕ) : ((4 : ℝ) ^ m) ^ 2 = (16 : ℝ) ^ m := by
  calc
    ((4 : ℝ) ^ m) ^ 2 = (4 : ℝ) ^ (m * 2) := (pow_mul _ _ _).symm
    _ = (4 : ℝ) ^ (2 * m) := by rw [mul_comm]
    _ = ((4 : ℝ) ^ 2) ^ m := pow_mul _ _ _
    _ = (16 : ℝ) ^ m := by norm_num

private lemma centralBinom_div_four_pow_le (m : ℕ) :
    (Nat.centralBinom m : ℝ) / (4 : ℝ) ^ m ≤ 1 / Real.sqrt (2 * (m : ℝ) + 1) := by
  have hpow : (0 : ℝ) < (4 : ℝ) ^ m := by positivity
  have hsqrt : (0 : ℝ) < Real.sqrt (2 * (m : ℝ) + 1) := by positivity
  have hcast : (((2 * m + 1) * Nat.centralBinom m ^ 2 : ℕ) : ℝ) ≤
      (16 : ℝ) ^ m := by
    exact_mod_cast centralBinom_upper_sq m
  push_cast at hcast
  have hR : ((Nat.centralBinom m : ℝ) * Real.sqrt (2 * (m : ℝ) + 1)) ^ 2 ≤
      ((4 : ℝ) ^ m) ^ 2 := by
    calc
      ((Nat.centralBinom m : ℝ) * Real.sqrt (2 * (m : ℝ) + 1)) ^ 2 =
          (Nat.centralBinom m : ℝ) ^ 2 * (2 * (m : ℝ) + 1) := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
      _ = (2 * (m : ℝ) + 1) * (Nat.centralBinom m : ℝ) ^ 2 := by ring
      _ ≤ (16 : ℝ) ^ m := hcast
      _ = ((4 : ℝ) ^ m) ^ 2 := (sq_four_pow m).symm
  have hle : (Nat.centralBinom m : ℝ) * Real.sqrt (2 * (m : ℝ) + 1) ≤ (4 : ℝ) ^ m := by
    have habs : |(Nat.centralBinom m : ℝ) * Real.sqrt (2 * (m : ℝ) + 1)| ≤
        |(4 : ℝ) ^ m| := (sq_le_sq).mp hR
    rwa [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] at habs
  rw [div_le_div_iff₀ hpow hsqrt]
  simpa [one_mul] using hle

private lemma centralBinom_div_four_pow_ge (m : ℕ) (hm : 1 ≤ m) :
    1 / (2 * Real.sqrt (m : ℝ)) ≤ (Nat.centralBinom m : ℝ) / (4 : ℝ) ^ m := by
  have hpow : (0 : ℝ) < (4 : ℝ) ^ m := by positivity
  have hsqrt : (0 : ℝ) < Real.sqrt (m : ℝ) := by positivity
  have hcast : (16 : ℝ) ^ m ≤
      ((4 * m * Nat.centralBinom m ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast centralBinom_lower_sq m hm
  push_cast at hcast
  have hR : ((4 : ℝ) ^ m) ^ 2 ≤
      (2 * (Nat.centralBinom m : ℝ) * Real.sqrt (m : ℝ)) ^ 2 := by
    calc
      ((4 : ℝ) ^ m) ^ 2 = (16 : ℝ) ^ m := sq_four_pow m
      _ ≤ 4 * (m : ℝ) * (Nat.centralBinom m : ℝ) ^ 2 := hcast
      _ = (Nat.centralBinom m : ℝ) ^ 2 * (4 * (m : ℝ)) := by ring
      _ = (Nat.centralBinom m : ℝ) ^ 2 * (4 * Real.sqrt (m : ℝ) ^ 2) := by
        rw [Real.sq_sqrt (by positivity)]
      _ = (2 * (Nat.centralBinom m : ℝ) * Real.sqrt (m : ℝ)) ^ 2 := by ring
  have hle : (4 : ℝ) ^ m ≤ 2 * (Nat.centralBinom m : ℝ) * Real.sqrt (m : ℝ) := by
    have habs : |(4 : ℝ) ^ m| ≤ |2 * (Nat.centralBinom m : ℝ) * Real.sqrt (m : ℝ)| :=
      (sq_le_sq).mp hR
    rwa [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] at habs
  rw [div_le_div_iff₀ (by positivity) hpow]
  calc
    (1 : ℝ) * (4 : ℝ) ^ m = (4 : ℝ) ^ m := by ring
    _ ≤ 2 * (Nat.centralBinom m : ℝ) * Real.sqrt (m : ℝ) := hle
    _ = (Nat.centralBinom m : ℝ) * (2 * Real.sqrt (m : ℝ)) := by ring

private lemma rpow_three_halves (m : ℕ) (hm : 1 ≤ m) :
    (m : ℝ) ^ (3 / 2 : ℝ) = (m : ℝ) * Real.sqrt (m : ℝ) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hmpos, Real.rpow_one,
    ← Real.sqrt_eq_rpow]

private lemma F_one_eq_centralBinom (m : ℕ) :
    F 1 m = (Nat.centralBinom m : ℝ) / (2 * (m + 1) * (4 : ℝ) ^ m) := by
  unfold F
  have hchoose_nat := Nat.choose_mul_succ_eq (2 * m) m
  have hsub : 2 * m + 1 - m = m + 1 := by omega
  rw [hsub] at hchoose_nat
  have hchoose : ((2 * m + 1).choose m : ℝ) * ((m + 1 : ℕ) : ℝ) =
      (Nat.centralBinom m : ℝ) * ((2 * m + 1 : ℕ) : ℝ) := by
    exact_mod_cast hchoose_nat.symm
  have hpow : (2 : ℝ) ^ (2 * m + 1) = 2 * (4 : ℝ) ^ m := by
    rw [pow_succ, pow_mul]
    norm_num
    ring
  rw [hpow]
  have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h2m1 : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h4 : (4 : ℝ) ^ m ≠ 0 := by positivity
  have hchoose' : ((2 * m + 1).choose m : ℝ) =
      (Nat.centralBinom m : ℝ) * ((2 * m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) := by
    rw [eq_div_iff hm1]
    exact hchoose
  rw [hchoose']
  field_simp [hm1, h2m1, h4]
  push_cast
  ring

private lemma F_one_lower (m : ℕ) (hm : 1 ≤ m) :
    1 / (8 * (m : ℝ) ^ (3 / 2 : ℝ)) ≤ F 1 m := by
  rw [F_one_eq_centralBinom]
  have h1 : (1 : ℝ) / (2 * Real.sqrt (m : ℝ)) ≤
      (Nat.centralBinom m : ℝ) / (4 : ℝ) ^ m :=
    centralBinom_div_four_pow_ge m hm
  have hF_eq : (Nat.centralBinom m : ℝ) / (2 * (m + 1) * (4 : ℝ) ^ m) =
      ((Nat.centralBinom m : ℝ) / (4 : ℝ) ^ m) / (2 * ((m : ℝ) + 1)) := by
    have h4 : (4 : ℝ) ^ m ≠ 0 := by positivity
    field_simp [h4]
  rw [hF_eq]
  have h2 : (1 / (2 * Real.sqrt (m : ℝ))) / (2 * ((m : ℝ) + 1)) ≤
      ((Nat.centralBinom m : ℝ) / (4 : ℝ) ^ m) / (2 * ((m : ℝ) + 1)) :=
    div_le_div_of_nonneg_right h1 (by positivity)
  refine le_trans ?_ h2
  rw [rpow_three_halves m hm]
  have hsqrtpos : 0 < Real.sqrt (m : ℝ) := by positivity
  have hmpos : 0 < (m : ℝ) := by positivity
  have hsimp : (1 / (2 * Real.sqrt (m : ℝ))) / (2 * ((m : ℝ) + 1)) =
      1 / (4 * ((m : ℝ) + 1) * Real.sqrt (m : ℝ)) := by
    have hden : 4 * ((m : ℝ) + 1) * Real.sqrt (m : ℝ) ≠ 0 := by positivity
    field_simp [hsqrtpos.ne', hden]
    ring
  rw [hsimp]
  apply one_div_le_one_div_of_le (by positivity)
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hcoef : 4 * ((m : ℝ) + 1) ≤ 8 * (m : ℝ) := by nlinarith
  calc
    4 * ((m : ℝ) + 1) * Real.sqrt (m : ℝ)
        ≤ 8 * (m : ℝ) * Real.sqrt (m : ℝ) := by
      exact mul_le_mul_of_nonneg_right hcoef hsqrtpos.le
    _ = 8 * ((m : ℝ) * Real.sqrt (m : ℝ)) := by ring

private lemma F_one_upper (m : ℕ) (hm : 1 ≤ m) :
    F 1 m ≤ 1 / (2 * (m : ℝ) ^ (3 / 2 : ℝ)) := by
  rw [F_one_eq_centralBinom]
  have h1 := centralBinom_div_four_pow_le m
  have hF_eq : (Nat.centralBinom m : ℝ) / (2 * (m + 1) * (4 : ℝ) ^ m) =
      ((Nat.centralBinom m : ℝ) / (4 : ℝ) ^ m) / (2 * ((m : ℝ) + 1)) := by
    have h4 : (4 : ℝ) ^ m ≠ 0 := by positivity
    field_simp [h4]
  rw [hF_eq]
  have h2 : ((Nat.centralBinom m : ℝ) / (4 : ℝ) ^ m) / (2 * ((m : ℝ) + 1)) ≤
      (1 / Real.sqrt (2 * (m : ℝ) + 1)) / (2 * ((m : ℝ) + 1)) :=
    div_le_div_of_nonneg_right h1 (by positivity)
  refine le_trans h2 ?_
  rw [rpow_three_halves m hm]
  have hsimp : (1 / Real.sqrt (2 * (m : ℝ) + 1)) / (2 * ((m : ℝ) + 1)) =
      1 / (2 * ((m : ℝ) + 1) * Real.sqrt (2 * (m : ℝ) + 1)) := by
    have hden : 2 * ((m : ℝ) + 1) * Real.sqrt (2 * (m : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hden]
  rw [hsimp]
  apply one_div_le_one_div_of_le (by positivity)
  have hmle : (m : ℝ) ≤ (m : ℝ) + 1 := by linarith
  have hsle : Real.sqrt (m : ℝ) ≤ Real.sqrt (2 * (m : ℝ) + 1) := by
    apply Real.sqrt_le_sqrt
    nlinarith
  have hle : (m : ℝ) * Real.sqrt (m : ℝ) ≤
      ((m : ℝ) + 1) * Real.sqrt (2 * (m : ℝ) + 1) :=
    mul_le_mul hmle hsle (Real.sqrt_nonneg _) (by positivity)
  nlinarith

private def finOneEquiv : IncrementTree ≃ (Fin 1 → IncrementTree) where
  toFun t := fun _ => t
  invFun f := f 0
  left_inv t := rfl
  right_inv f := by
    funext i
    have hi : i = 0 := Fin.eq_zero i
    rw [hi]

private lemma oneTree_eq_q_one (m : ℕ) :
    (∑' T : IncrementTree, (if T.numNodes = m then T.weight else 0)) = q 1 m := by
  symm
  change (∑' f : Fin 1 → IncrementTree,
    (if forestSize f = m then ∏ i, (f i).weight else 0)) = _
  rw [← finOneEquiv.tsum_eq (fun f : Fin 1 → IncrementTree =>
    (if forestSize f = m then ∏ i, (f i).weight else 0))]
  apply tsum_congr
  intro T
  simp [finOneEquiv, forestSize]

/-- The probability that `k` independent trees have `s` edges in total: the ballot formula. -/
theorem tsum_forest_size_eq (k s : ℕ) (hk : 0 < k) :
    ∑' T : Fin k → IncrementTree, (if forestSize T = s then ∏ i, (T i).weight else 0) =
      ENNReal.ofReal (k / (2 * s + k) * (2 * s + k).choose s / 2 ^ (2 * s + k)) := by
  have h := q_eq_formula_aux (2 * s + k) k s hk rfl
  rw [show (∑' T : Fin k → IncrementTree,
      (if forestSize T = s then ∏ i, (T i).weight else 0)) = q k s from rfl]
  rw [h]
  congr 1
  unfold F
  push_cast
  ring

/-- The probability that `k` independent trees have `s` edges in total is at most
`2 / (2 * s + k)`. -/
theorem tsum_forest_size_le (k s : ℕ) (hk : 0 < k) :
    ∑' T : Fin k → IncrementTree, (if forestSize T = s then ∏ i, (T i).weight else 0) ≤
      ENNReal.ofReal (2 / (2 * s + k)) := by
  rw [show (∑' T : Fin k → IncrementTree,
      (if forestSize T = s then ∏ i, (T i).weight else 0)) = q k s from rfl]
  rw [q_eq_formula_aux (2 * s + k) k s hk rfl]
  apply ENNReal.ofReal_le_ofReal
  have h := F_le k s hk
  push_cast at h ⊢
  exact h

/-- Lower bound for the weight of the trees with `m` edges. -/
theorem le_tsum_numNodes_eq (m : ℕ) (hm : 1 ≤ m) :
    ENNReal.ofReal (1 / (8 * (m : ℝ) ^ (3 / 2 : ℝ))) ≤
      ∑' T : IncrementTree, (if T.numNodes = m then T.weight else 0) := by
  rw [oneTree_eq_q_one m, q_eq_formula_aux (2 * m + 1) 1 m (by decide) rfl]
  apply ENNReal.ofReal_le_ofReal
  exact F_one_lower m hm

/-- Upper bound for the weight of the trees with `m` edges. -/
theorem tsum_numNodes_eq_le (m : ℕ) (hm : 1 ≤ m) :
    ∑' T : IncrementTree, (if T.numNodes = m then T.weight else 0) ≤
      ENNReal.ofReal (1 / (2 * (m : ℝ) ^ (3 / 2 : ℝ))) := by
  rw [oneTree_eq_q_one m, q_eq_formula_aux (2 * m + 1) 1 m (by decide) rfl]
  apply ENNReal.ofReal_le_ofReal
  exact F_one_upper m hm

private noncomputable def treeMass : ℝ≥0∞ := ∑' T : IncrementTree, T.weight

private noncomputable def forestMass (k : ℕ) : ℝ≥0∞ :=
  ∑' T : Fin k → IncrementTree, ∏ i, (T i).weight

private lemma treeMass_eq_tsum_q_one : treeMass = ∑' m : ℕ, q 1 m := by
  unfold treeMass
  calc
    (∑' T : IncrementTree, T.weight)
        = ∑' T : IncrementTree, ∑' m : ℕ,
            (if T.numNodes = m then T.weight else 0) := by
          apply tsum_congr
          intro T
          symm
          have h := tsum_eq_single (L := SummationFilter.unconditional ℕ)
            (f := fun m => if T.numNodes = m then T.weight else 0)
            T.numNodes (by
              intro m hm
              have hne : ¬ (T.numNodes = m) := fun hh => hm hh.symm
              simp [hne])
          calc
            (∑' m : ℕ, (if T.numNodes = m then T.weight else 0)) =
                (if T.numNodes = T.numNodes then T.weight else 0) := h
            _ = T.weight := by simp
    _ = ∑' m : ℕ, ∑' T : IncrementTree,
            (if T.numNodes = m then T.weight else 0) := ENNReal.tsum_comm
    _ = ∑' m : ℕ, q 1 m := by
          apply tsum_congr
          intro m
          exact oneTree_eq_q_one m

private lemma forestMass_zero : forestMass 0 = 1 := by
  simp [forestMass]

private lemma forestMass_succ (k : ℕ) : forestMass (k + 1) = treeMass * forestMass k := by
  unfold forestMass treeMass
  rw [← (finConsEquiv k).tsum_eq (fun T : Fin (k + 1) → IncrementTree =>
    ∏ i, (T i).weight)]
  calc
    (∑' p : IncrementTree × (Fin k → IncrementTree),
        ∏ i, ((finConsEquiv k p) i).weight)
        = ∑' p : IncrementTree × (Fin k → IncrementTree),
            (fun t (rest : Fin k → IncrementTree) =>
              ∏ i, ((finConsEquiv k (t, rest)) i).weight) p.1 p.2 := rfl
    _ = ∑' t : IncrementTree, ∑' rest : Fin k → IncrementTree,
            ∏ i, ((finConsEquiv k (t, rest)) i).weight :=
          ENNReal.tsum_prod (f := fun t (rest : Fin k → IncrementTree) =>
            ∏ i, ((finConsEquiv k (t, rest)) i).weight)
    _ = ∑' t : IncrementTree, ∑' rest : Fin k → IncrementTree,
            t.weight * ∏ i, (rest i).weight := by
          apply tsum_congr
          intro t
          apply tsum_congr
          intro rest
          exact prod_weight_finCons k t rest
    _ = ∑' t : IncrementTree, t.weight *
            ∑' rest : Fin k → IncrementTree, ∏ i, (rest i).weight := by
          apply tsum_congr
          intro t
          exact ENNReal.tsum_mul_left
    _ = (∑' t : IncrementTree, t.weight) *
            ∑' rest : Fin k → IncrementTree, ∏ i, (rest i).weight :=
          ENNReal.tsum_mul_right

private lemma forestMass_eq_pow (k : ℕ) : forestMass k = treeMass ^ k := by
  induction k with
  | zero => simp [forestMass_zero]
  | succ k ih => rw [forestMass_succ, ih, pow_succ]; ring

private lemma sum_q_eq_forestMass (k : ℕ) : (∑' s : ℕ, q k s) = forestMass k := by
  unfold forestMass
  simp_rw [q]
  calc
    (∑' s : ℕ, ∑' T : Fin k → IncrementTree,
        (if forestSize T = s then ∏ i, (T i).weight else 0))
        = ∑' T : Fin k → IncrementTree, ∑' s : ℕ,
            (if forestSize T = s then ∏ i, (T i).weight else 0) := ENNReal.tsum_comm
    _ = ∑' T : Fin k → IncrementTree, ∏ i, (T i).weight := by
          apply tsum_congr
          intro T
          symm
          have h := tsum_eq_single (L := SummationFilter.unconditional ℕ)
            (f := fun s => if forestSize T = s then ∏ i, (T i).weight else 0)
            (forestSize T) (by
              intro s hs
              have hne : ¬ (forestSize T = s) := fun hh => hs hh.symm
              simp [hne])
          calc
            (∏ i, (T i).weight) =
                (if forestSize T = forestSize T then ∏ i, (T i).weight else 0) := by simp
            _ = ∑' s : ℕ,
                (if forestSize T = s then ∏ i, (T i).weight else 0) := h.symm

private lemma tsum_ite_pos_sub (f : ℕ → ℝ≥0∞) :
    (∑' s : ℕ, (if 0 < s then f (s - 1) else 0)) = ∑' s : ℕ, f s := by
  rw [tsum_eq_zero_add' ENNReal.summable]
  simp only [lt_self_iff_false, ite_false, zero_add, Nat.succ_pos, ite_true,
    Nat.add_sub_cancel]

private lemma sum_q_zero : (∑' s : ℕ, q 0 s) = 1 := by
  rw [tsum_eq_zero_add' ENNReal.summable]
  simp [q_zero_zero, q_zero_succ]

private lemma treeMass_eq_half_add : treeMass = 2⁻¹ + 2⁻¹ * treeMass ^ 2 := by
  conv_lhs => rw [treeMass_eq_tsum_q_one]
  calc
    (∑' s : ℕ, q 1 s)
        = ∑' s : ℕ, (2⁻¹ * q 0 s +
            (if 0 < s then 2⁻¹ * q 2 (s - 1) else 0)) := by
          apply tsum_congr
          intro s
          exact q_succ 0 s
    _ = (∑' s : ℕ, 2⁻¹ * q 0 s) +
          ∑' s : ℕ, (if 0 < s then 2⁻¹ * q 2 (s - 1) else 0) := ENNReal.tsum_add
    _ = 2⁻¹ * (∑' s : ℕ, q 0 s) +
          ∑' s : ℕ, (if 0 < s then 2⁻¹ * q 2 (s - 1) else 0) := by
          rw [ENNReal.tsum_mul_left]
    _ = 2⁻¹ * 1 + 2⁻¹ * (∑' s : ℕ, q 2 s) := by
          congr 1
          · rw [sum_q_zero]
          · calc
              (∑' s : ℕ, (if 0 < s then 2⁻¹ * q 2 (s - 1) else 0))
                  = ∑' s : ℕ, 2⁻¹ * (if 0 < s then q 2 (s - 1) else 0) := by
                    apply tsum_congr
                    intro s
                    split_ifs <;> simp
              _ = 2⁻¹ * ∑' s : ℕ, (if 0 < s then q 2 (s - 1) else 0) :=
                    ENNReal.tsum_mul_left
              _ = 2⁻¹ * ∑' s : ℕ, q 2 s := by rw [tsum_ite_pos_sub]
    _ = 2⁻¹ + 2⁻¹ * treeMass ^ 2 := by
          rw [mul_one, sum_q_eq_forestMass 2, forestMass_eq_pow]

private lemma one_add_rpow_le (m : ℕ) (hm : 1 ≤ m) :
    (((m : ℝ) + 1) ^ (3 / 2 : ℝ)) ≤ 4 * (m : ℝ) ^ (3 / 2 : ℝ) := by
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  rw [show (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) by rw [hcast],
    rpow_three_halves (m + 1) (by omega), rpow_three_halves m hm]
  simp only [hcast]
  have h1 : (m : ℝ) + 1 ≤ 2 * (m : ℝ) := by linarith
  have hsqrt1 : Real.sqrt ((m : ℝ) + 1) ≤ 2 * Real.sqrt (m : ℝ) := by
    calc
      Real.sqrt ((m : ℝ) + 1) ≤ Real.sqrt (2 * (m : ℝ)) := by
        apply Real.sqrt_le_sqrt
        linarith
      _ = Real.sqrt 2 * Real.sqrt (m : ℝ) := Real.sqrt_mul (by norm_num) (m : ℝ)
      _ ≤ 2 * Real.sqrt (m : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
        calc
          Real.sqrt 2 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
          _ = 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  calc
    ((m : ℝ) + 1) * Real.sqrt ((m : ℝ) + 1)
        ≤ (2 * (m : ℝ)) * (2 * Real.sqrt (m : ℝ)) :=
          mul_le_mul h1 hsqrt1 (Real.sqrt_nonneg _) (by positivity)
    _ = 4 * ((m : ℝ) * Real.sqrt (m : ℝ)) := by ring

private lemma F_one_le_shifted (m : ℕ) :
    F 1 m ≤ 8 / (((m : ℝ) + 1) ^ (3 / 2 : ℝ)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · rw [F_one_zero]
    norm_num
  · have hm : 1 ≤ m := hm0
    refine (F_one_upper m hm).trans ?_
    have hpow : (0 : ℝ) < ((m : ℝ) + 1) ^ (3 / 2 : ℝ) := by positivity
    have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
    rw [div_le_div_iff₀ (by positivity) hpow]
    have h := one_add_rpow_le m hm
    nlinarith

private lemma summable_one_div_add_one_rpow :
    Summable (fun m : ℕ => (8 : ℝ) / ((m : ℝ) + 1) ^ (3 / 2 : ℝ)) := by
  have hbase : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ)) :=
    Real.summable_one_div_nat_rpow.mpr (by norm_num)
  have hshift : Summable (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1) ^ (3 / 2 : ℝ)) := by
    have h := (summable_nat_add_iff (f := fun n : ℕ =>
      (1 : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ)) 1).mpr hbase
    simpa [Nat.cast_add, Nat.cast_one] using h
  simpa [div_eq_mul_inv] using hshift.mul_left 8

private lemma treeMass_ne_top : treeMass ≠ ∞ := by
  have hsum := summable_one_div_add_one_rpow
  have hle : treeMass ≤
      ENNReal.ofReal (∑' m : ℕ, (8 : ℝ) / ((m : ℝ) + 1) ^ (3 / 2 : ℝ)) := by
    rw [treeMass_eq_tsum_q_one]
    calc
      (∑' m : ℕ, q 1 m) = ∑' m : ℕ, ENNReal.ofReal (F 1 m) := by
        apply tsum_congr
        intro m
        exact q_eq_formula_aux (2 * m + 1) 1 m (by decide) rfl
      _ ≤ ∑' m : ℕ, ENNReal.ofReal (8 / ((m : ℝ) + 1) ^ (3 / 2 : ℝ)) := by
        apply ENNReal.tsum_le_tsum
        intro m
        exact ENNReal.ofReal_le_ofReal (F_one_le_shifted m)
      _ = ENNReal.ofReal (∑' m : ℕ, (8 : ℝ) / ((m : ℝ) + 1) ^ (3 / 2 : ℝ)) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (by intro m; positivity) hsum]
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle

private lemma treeMass_eq_one : treeMass = 1 := by
  have htop := treeMass_ne_top
  have hsq_top : treeMass ^ 2 ≠ ∞ := ENNReal.pow_ne_top htop
  have hhalf_top : (2⁻¹ : ℝ≥0∞) ≠ ∞ := by simp
  have hmul_top : 2⁻¹ * treeMass ^ 2 ≠ ∞ := ENNReal.mul_ne_top hhalf_top hsq_top
  have hreal : treeMass.toReal = 1 / 2 + 1 / 2 * treeMass.toReal ^ 2 := by
    have h := congrArg ENNReal.toReal treeMass_eq_half_add
    rw [ENNReal.toReal_add hhalf_top hmul_top, ENNReal.toReal_mul,
      ENNReal.toReal_pow] at h
    norm_num at h
    exact h
  have hreal1 : treeMass.toReal = 1 := by nlinarith
  calc
    treeMass = ENNReal.ofReal treeMass.toReal := (ENNReal.ofReal_toReal htop).symm
    _ = ENNReal.ofReal 1 := by rw [hreal1]
    _ = 1 := by simp

private lemma forestMass_eq_one (k : ℕ) : forestMass k = 1 := by
  rw [forestMass_eq_pow, treeMass_eq_one, one_pow]

private noncomputable def treeWeightSum (φ : IncrementTree → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' T : IncrementTree, T.weight * φ T

private noncomputable def forestWeightSum (k : ℕ)
    (Φ : (Fin k → IncrementTree) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' T : Fin k → IncrementTree, (∏ i, (T i).weight) * Φ T

private lemma prod_weight_insertNth (k : ℕ) (i : Fin (k + 1))
    (t : IncrementTree) (rest : Fin k → IncrementTree) :
    ∏ j, ((Fin.insertNthEquiv (fun _ : Fin (k + 1) => IncrementTree) i)
      (t, rest) j).weight = t.weight * ∏ j, (rest j).weight := by
  rw [Fin.prod_univ_succAbove _ i]
  simp [Fin.insertNthEquiv]

private lemma forestWeightSum_coord (k : ℕ) (i : Fin (k + 1))
    (φ : IncrementTree → ℝ≥0∞) :
    forestWeightSum (k + 1) (fun T => φ (T i)) = treeWeightSum φ * forestMass k := by
  unfold forestWeightSum treeWeightSum
  let e := Fin.insertNthEquiv (fun _ : Fin (k + 1) => IncrementTree) i
  rw [← e.tsum_eq (fun T : Fin (k + 1) → IncrementTree =>
    (∏ j, (T j).weight) * φ (T i))]
  calc
    (∑' p : IncrementTree × (Fin k → IncrementTree),
        (∏ j, (e p j).weight) * φ ((e p) i))
        = ∑' p : IncrementTree × (Fin k → IncrementTree),
            (fun t (rest : Fin k → IncrementTree) =>
              (∏ j, (e (t, rest) j).weight) * φ ((e (t, rest)) i)) p.1 p.2 := rfl
    _ = ∑' t : IncrementTree, ∑' rest : Fin k → IncrementTree,
            (∏ j, (e (t, rest) j).weight) * φ ((e (t, rest)) i) :=
          ENNReal.tsum_prod (f := fun t (rest : Fin k → IncrementTree) =>
            (∏ j, (e (t, rest) j).weight) * φ ((e (t, rest)) i))
    _ = ∑' t : IncrementTree, ∑' rest : Fin k → IncrementTree,
            (t.weight * φ t) * ∏ j, (rest j).weight := by
          apply tsum_congr
          intro t
          apply tsum_congr
          intro rest
          have hval : (e (t, rest)) i = t := by simp [e]
          rw [hval, prod_weight_insertNth k i t rest]
          ring
    _ = ∑' t : IncrementTree, (t.weight * φ t) *
            ∑' rest : Fin k → IncrementTree, ∏ j, (rest j).weight := by
          apply tsum_congr
          intro t
          rw [ENNReal.tsum_mul_left]
    _ = (∑' t : IncrementTree, t.weight * φ t) *
            ∑' rest : Fin k → IncrementTree, ∏ j, (rest j).weight :=
          ENNReal.tsum_mul_right

private noncomputable def treeTail (u : ℕ) : ℝ≥0∞ :=
  treeWeightSum (fun T : IncrementTree =>
    if u < 2 * T.numNodes + 1 then 1 else 0)

private lemma treeTail_eq_sum_q_one (u : ℕ) :
    treeTail u = ∑' m : ℕ, (if u < 2 * m + 1 then q 1 m else 0) := by
  unfold treeTail treeWeightSum
  calc
    (∑' T : IncrementTree, T.weight *
        (if u < 2 * T.numNodes + 1 then 1 else 0))
        = ∑' T : IncrementTree, ∑' m : ℕ,
            (if T.numNodes = m then
              T.weight * (if u < 2 * m + 1 then 1 else 0) else 0) := by
          apply tsum_congr
          intro T
          symm
          have h := tsum_eq_single (L := SummationFilter.unconditional ℕ)
            (f := fun m => if T.numNodes = m then
              T.weight * (if u < 2 * m + 1 then 1 else 0) else 0)
            T.numNodes (by
              intro m hm
              have hne : ¬ (T.numNodes = m) := fun hh => hm hh.symm
              simp [hne])
          calc
            (∑' m : ℕ, (if T.numNodes = m then
                T.weight * (if u < 2 * m + 1 then 1 else 0) else 0)) =
                (if T.numNodes = T.numNodes then
                  T.weight * (if u < 2 * T.numNodes + 1 then 1 else 0) else 0) := h
            _ = T.weight * (if u < 2 * T.numNodes + 1 then 1 else 0) := by simp
    _ = ∑' m : ℕ, ∑' T : IncrementTree,
            (if T.numNodes = m then
              T.weight * (if u < 2 * m + 1 then 1 else 0) else 0) := ENNReal.tsum_comm
    _ = ∑' m : ℕ, (if u < 2 * m + 1 then q 1 m else 0) := by
          apply tsum_congr
          intro m
          by_cases hm : u < 2 * m + 1
          · simp only [hm, ite_true]
            rw [← oneTree_eq_q_one m]
            apply tsum_congr
            intro T
            split_ifs <;> simp
          · simp only [hm, ite_false]
            apply ENNReal.tsum_eq_zero.2
            intro T
            split_ifs <;> simp

private lemma treeTail_zero : treeTail 0 = 1 := by
  unfold treeTail treeWeightSum
  simp only [Nat.zero_lt_succ, ite_true, mul_one]
  exact treeMass_eq_one

private lemma g_eq_one_div (m : ℕ) (hm : 1 ≤ m) :
    (m : ℝ) ^ (-3 / 2 : ℝ) = 1 / (m : ℝ) ^ (3 / 2 : ℝ) := by
  rw [show (-3 / 2 : ℝ) = -(3 / 2) by norm_num, Real.rpow_neg (by positivity), one_div]

private lemma tsum_inv_rpow_three_halves_tail_le (M : ℕ) (hM : 1 ≤ M) :
    (∑' m : ℕ, if M ≤ m then (1 : ℝ) / (m : ℝ) ^ (3 / 2 : ℝ) else 0) ≤
      3 / Real.sqrt (M : ℝ) := by
  let g : ℕ → ℝ := fun m => (m : ℝ) ^ (-3 / 2 : ℝ)
  let h : ℕ → ℝ := fun m => if M ≤ m then g m else 0
  have hsum_g : Summable g := by
    have hbase : Summable (fun m : ℕ => (m : ℝ) ^ (-3 / 2 : ℝ)) :=
      Real.summable_nat_rpow.mpr (by norm_num)
    simpa [g] using hbase
  have hsum_h : Summable h := by
    refine Summable.of_nonneg_of_le (fun m => ?_) (fun m => ?_) hsum_g
    · dsimp [h]; split_ifs <;> positivity
    · dsimp [h]; split_ifs with hm
      · exact le_rfl
      · have : (0 : ℝ) ≤ g m := by dsimp [g]; positivity
        exact this
  have hsplit := hsum_h.sum_add_tsum_nat_add M
  have hzeros : (∑ i ∈ Finset.range M, h i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hlt : i < M := Finset.mem_range.mp hi
    simp [h, Nat.not_le.mpr hlt]
  have htail_eq : (∑' m, h m) = g M + ∑' n, g (n + M + 1) := by
    rw [← hsplit, hzeros, zero_add]
    have hshift : ∀ i : ℕ, h (i + M) = g (i + M) := by
      intro i
      simp [h]
    simp_rw [hshift]
    have hsum_shift : Summable (fun i : ℕ => g (i + M)) :=
      (summable_nat_add_iff M).mpr hsum_g
    rw [hsum_shift.tsum_eq_zero_add]
    simp only [Nat.zero_add]
    congr 1
    apply tsum_congr
    intro n
    congr 1
    omega
  have hMpos : (0 : ℝ) < (M : ℝ) := by
    have hmR : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  have hgM : g M ≤ 1 / Real.sqrt (M : ℝ) := by
    change (M : ℝ) ^ (-3 / 2 : ℝ) ≤ 1 / Real.sqrt (M : ℝ)
    rw [g_eq_one_div M hM, rpow_three_halves M hM]
    apply one_div_le_one_div_of_le (by positivity)
    have hmR : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    simpa using mul_le_mul_of_nonneg_right hmR (Real.sqrt_nonneg (M : ℝ))
  have htail_integral : (∑' n : ℕ, g (n + M + 1)) ≤
      ∫ x in Set.Ioi (M : ℝ), x ^ (-3 / 2 : ℝ) := by
    apply AntitoneOn.tsum_comp_add_le_integral (N := M)
      (f := fun x : ℝ => x ^ (-3 / 2 : ℝ))
    · intro x hx y hy hxy
      have hx0 : (0 : ℝ) < x := lt_of_lt_of_le hMpos hx
      exact Real.rpow_le_rpow_of_nonpos hx0 hxy (by norm_num)
    · exact integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 / 2 : ℝ) < -1) hMpos
    · intro t ht
      simp only [Set.mem_Ioi] at ht
      exact Real.rpow_nonneg (le_of_lt (hMpos.trans ht)) _
  have hint : (∫ x in Set.Ioi (M : ℝ), x ^ (-3 / 2 : ℝ)) = 2 / Real.sqrt (M : ℝ) := by
    rw [integral_Ioi_rpow_of_lt (by norm_num : (-3 / 2 : ℝ) < -1) hMpos]
    rw [show (-3 / 2 : ℝ) + 1 = -(1 / 2) by norm_num, Real.rpow_neg hMpos.le,
      ← Real.sqrt_eq_rpow]
    field_simp
  calc
    (∑' m : ℕ, if M ≤ m then (1 : ℝ) / (m : ℝ) ^ (3 / 2 : ℝ) else 0)
        = ∑' m : ℕ, h m := by
          apply tsum_congr
          intro m
          dsimp [h]
          split_ifs with hm
          · have hm1 : 1 ≤ m := le_trans hM hm
            rw [← g_eq_one_div m hm1]
          · rfl
    _ = g M + ∑' n : ℕ, g (n + M + 1) := htail_eq
    _ ≤ 1 / Real.sqrt (M : ℝ) + 2 / Real.sqrt (M : ℝ) :=
          add_le_add hgM (htail_integral.trans_eq hint)
    _ = 3 / Real.sqrt (M : ℝ) := by ring

private lemma treeTail_le (u : ℕ) (hu : 1 ≤ u) :
    treeTail u ≤ ENNReal.ofReal (4 / Real.sqrt (u : ℝ)) := by
  let M := (u + 1) / 2
  have hM : 1 ≤ M := by dsimp [M]; omega
  have htail_eq : treeTail u = ∑' m : ℕ, (if M ≤ m then q 1 m else 0) := by
    rw [treeTail_eq_sum_q_one]
    apply tsum_congr
    intro m
    have hiff : u < 2 * m + 1 ↔ M ≤ m := by dsimp [M]; omega
    by_cases hm : M ≤ m
    · have h' : u < 2 * m + 1 := hiff.mpr hm
      simp only [h', hm, ite_true]
    · have h' : ¬ (u < 2 * m + 1) := fun hh => hm (hiff.mp hh)
      simp only [h', hm, ite_false]
  have hq_bound : ∀ m, (if M ≤ m then q 1 m else 0) ≤
      (if M ≤ m then ENNReal.ofReal (1 / (2 * (m : ℝ) ^ (3 / 2 : ℝ))) else 0) := by
    intro m
    by_cases hm : M ≤ m
    · have hm1 : 1 ≤ m := le_trans hM hm
      simp only [hm, ite_true]
      rw [q_eq_formula_aux (2 * m + 1) 1 m (by decide) rfl]
      apply ENNReal.ofReal_le_ofReal
      exact F_one_upper m hm1
    · simp [hm]
  let g : ℕ → ℝ := fun m => if M ≤ m then 1 / (m : ℝ) ^ (3 / 2 : ℝ) else 0
  have hg_nonneg : ∀ m, 0 ≤ g m := by intro m; dsimp [g]; split_ifs <;> positivity
  have hg_sum : Summable g := by
    have hsum : Summable (fun m : ℕ => (1 : ℝ) / (m : ℝ) ^ (3 / 2 : ℝ)) :=
      Real.summable_one_div_nat_rpow.mpr (by norm_num)
    refine Summable.of_nonneg_of_le (fun m => hg_nonneg m) (fun m => ?_) hsum
    dsimp [g]
    split_ifs with hm
    · exact le_rfl
    · positivity
  have hbound1 : treeTail u ≤
      ∑' m : ℕ,
        (if M ≤ m then ENNReal.ofReal (1 / (2 * (m : ℝ) ^ (3 / 2 : ℝ))) else 0) := by
    rw [htail_eq]
    apply ENNReal.tsum_le_tsum
    intro m
    exact hq_bound m
  have hterm : ∀ m, (if M ≤ m then
        ENNReal.ofReal (1 / (2 * (m : ℝ) ^ (3 / 2 : ℝ))) else 0) =
      2⁻¹ * ENNReal.ofReal (g m) := by
    intro m
    dsimp [g]
    by_cases hm : M ≤ m
    · simp only [hm, ite_true]
      have h : (1 / (2 * (m : ℝ) ^ (3 / 2 : ℝ))) =
          (1 / 2 : ℝ) * (1 / (m : ℝ) ^ (3 / 2 : ℝ)) := by ring
      rw [h, half_mul_ofReal]
    · simp [hm]
  have hbound2 : treeTail u ≤ 2⁻¹ * ENNReal.ofReal (∑' m : ℕ, g m) := by
    refine hbound1.trans ?_
    simp_rw [hterm]
    rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg hg_nonneg hg_sum]
  have hreal : (∑' m : ℕ, g m) ≤ 3 / Real.sqrt (M : ℝ) := by
    dsimp [g]
    exact tsum_inv_rpow_three_halves_tail_le M hM
  have h4M_nat : u ≤ 4 * M := by dsimp [M]; omega
  have h4M : (u : ℝ) ≤ 4 * (M : ℝ) := by exact_mod_cast h4M_nat
  have hsqrt_le : Real.sqrt (u : ℝ) ≤ 2 * Real.sqrt (M : ℝ) := by
    calc
      Real.sqrt (u : ℝ) ≤ Real.sqrt (4 * (M : ℝ)) := Real.sqrt_le_sqrt h4M
      _ = Real.sqrt 4 * Real.sqrt (M : ℝ) := Real.sqrt_mul (by norm_num) _
      _ = 2 * Real.sqrt (M : ℝ) := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h1M : 1 / Real.sqrt (M : ℝ) ≤ 2 / Real.sqrt (u : ℝ) := by
    have hMposR : 0 < Real.sqrt (M : ℝ) := by positivity
    have huposR : 0 < Real.sqrt (u : ℝ) := by positivity
    rw [div_le_div_iff₀ hMposR huposR]
    simpa using hsqrt_le
  have hsqrt_u_ge1 : (1 : ℝ) ≤ Real.sqrt (u : ℝ) := by
    calc
      (1 : ℝ) = Real.sqrt 1 := by simp
      _ ≤ Real.sqrt (u : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hu)
  have hfinal_real : 3 / (2 * Real.sqrt (M : ℝ)) ≤ 4 / Real.sqrt (u : ℝ) := by
    have huposR : 0 < Real.sqrt (u : ℝ) := by positivity
    calc
      3 / (2 * Real.sqrt (M : ℝ)) = (3 / 2) * (1 / Real.sqrt (M : ℝ)) := by ring
      _ ≤ (3 / 2) * (2 / Real.sqrt (u : ℝ)) := by
            exact mul_le_mul_of_nonneg_left h1M (by norm_num)
      _ = 3 / Real.sqrt (u : ℝ) := by ring
      _ ≤ 4 / Real.sqrt (u : ℝ) :=
            (div_le_div_iff_of_pos_right huposR).mpr (by norm_num)
  calc
    treeTail u ≤ 2⁻¹ * ENNReal.ofReal (∑' m : ℕ, g m) := hbound2
    _ ≤ 2⁻¹ * ENNReal.ofReal (3 / Real.sqrt (M : ℝ)) := by
          exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hreal) (by positivity)
    _ = ENNReal.ofReal ((1 / 2 : ℝ) * (3 / Real.sqrt (M : ℝ))) := half_mul_ofReal _
    _ ≤ ENNReal.ofReal (4 / Real.sqrt (u : ℝ)) := by
          apply ENNReal.ofReal_le_ofReal
          simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hfinal_real

private lemma min_eq_sum_range_ite (n t : ℕ) :
    min n t = ∑ j ∈ Finset.range t, (if j < n then 1 else 0) := by
  have hfilter : (Finset.range t).filter (fun j => j < n) = Finset.range (min n t) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_min, and_comm]
  rw [← Finset.card_filter (fun j => j < n) (Finset.range t), hfilter, Finset.card_range]

private lemma treeWeightSum_min_eq_sum_treeTail (t : ℕ) :
    treeWeightSum (fun T : IncrementTree => (min (2 * T.numNodes + 1) t : ℕ)) =
      ∑ j ∈ Finset.range t, treeTail j := by
  unfold treeWeightSum treeTail
  calc
    (∑' T : IncrementTree, T.weight *
        ((min (2 * T.numNodes + 1) t : ℕ) : ℝ≥0∞))
        = ∑' T : IncrementTree, T.weight *
            (∑ j ∈ Finset.range t,
              ((if j < 2 * T.numNodes + 1 then 1 else 0 : ℕ) : ℝ≥0∞)) := by
          apply tsum_congr
          intro T
          rw [min_eq_sum_range_ite]
          congr 1
          push_cast
          rfl
    _ = ∑' T : IncrementTree, ∑ j ∈ Finset.range t,
            T.weight * ((if j < 2 * T.numNodes + 1 then 1 else 0 : ℕ) : ℝ≥0∞) := by
          apply tsum_congr
          intro T
          rw [Finset.mul_sum]
    _ = ∑ j ∈ Finset.range t, ∑' T : IncrementTree,
            T.weight * ((if j < 2 * T.numNodes + 1 then 1 else 0 : ℕ) : ℝ≥0∞) :=
          Summable.tsum_finsetSum (fun j hj => ENNReal.summable)
    _ = ∑ j ∈ Finset.range t, treeTail j := by
          apply Finset.sum_congr rfl
          intro j hj
          apply tsum_congr
          intro T
          congr 1
          by_cases h : j < 2 * T.numNodes + 1 <;> simp [h]

private lemma inv_sqrt_succ_le_two_sub (k : ℕ) :
    (1 : ℝ) / Real.sqrt ((k + 1 : ℕ) : ℝ) ≤
      2 * (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) := by
  set a := Real.sqrt ((k + 1 : ℕ) : ℝ)
  set b := Real.sqrt (k : ℝ)
  have ha : 0 < a := by positivity
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = (k : ℝ) + 1 := by
    dsimp [a]
    rw [Real.sq_sqrt (by positivity)]
    push_cast
    ring
  have hb2 : b ^ 2 = (k : ℝ) := by
    dsimp [b]
    exact Real.sq_sqrt (by positivity)
  have hdiff : (a - b) * (a + b) = 1 := by nlinarith [ha2, hb2]
  have hb_le_a : b ≤ a := by nlinarith [ha2, hb2, hb, ha]
  change (1 : ℝ) / a ≤ 2 * (a - b)
  field_simp [ha.ne']
  nlinarith [hdiff, hb_le_a, ha]

private lemma sum_range_inv_sqrt_le (t : ℕ) (_ht : 1 ≤ t) :
    (∑ j ∈ Finset.range t, (1 : ℝ) / Real.sqrt ((j + 1 : ℕ) : ℝ)) ≤
      2 * Real.sqrt (t : ℝ) := by
  calc
    (∑ j ∈ Finset.range t, (1 : ℝ) / Real.sqrt ((j + 1 : ℕ) : ℝ))
        ≤ ∑ j ∈ Finset.range t,
            2 * (Real.sqrt ((j + 1 : ℕ) : ℝ) - Real.sqrt (j : ℝ)) := by
          apply Finset.sum_le_sum
          intro j hj
          exact inv_sqrt_succ_le_two_sub j
    _ = 2 * ∑ j ∈ Finset.range t,
            (Real.sqrt ((j + 1 : ℕ) : ℝ) - Real.sqrt (j : ℝ)) := by
          rw [Finset.mul_sum]
    _ = 2 * (Real.sqrt (t : ℝ) - Real.sqrt ((0 : ℕ) : ℝ)) := by
          rw [Finset.sum_range_sub (fun j : ℕ => Real.sqrt (j : ℝ)) t]
    _ = 2 * Real.sqrt (t : ℝ) := by simp

private lemma sum_treeTail_le (t : ℕ) (ht : 1 ≤ t) :
    (∑ j ∈ Finset.range t, treeTail j) ≤ ENNReal.ofReal (10 * Real.sqrt (t : ℝ)) := by
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  have hsum_bound : (∑ k ∈ Finset.range t', treeTail (k + 1)) ≤
      ENNReal.ofReal (8 * Real.sqrt ((t' + 1 : ℕ) : ℝ)) := by
    calc
      (∑ k ∈ Finset.range t', treeTail (k + 1))
          ≤ ∑ k ∈ Finset.range t',
              ENNReal.ofReal (4 / Real.sqrt ((k + 1 : ℕ) : ℝ)) := by
            apply Finset.sum_le_sum
            intro k hk
            exact treeTail_le (k + 1) (by omega)
      _ = ENNReal.ofReal (∑ k ∈ Finset.range t',
              4 / Real.sqrt ((k + 1 : ℕ) : ℝ)) := by
            rw [ENNReal.ofReal_sum_of_nonneg]
            intro k hk
            positivity
      _ ≤ ENNReal.ofReal (8 * Real.sqrt ((t' + 1 : ℕ) : ℝ)) := by
            apply ENNReal.ofReal_le_ofReal
            have hfull := sum_range_inv_sqrt_le (t' + 1) (by omega)
            have hpart : (∑ k ∈ Finset.range t',
                1 / Real.sqrt ((k + 1 : ℕ) : ℝ)) ≤
                ∑ k ∈ Finset.range (t' + 1),
                  1 / Real.sqrt ((k + 1 : ℕ) : ℝ) := by
              apply Finset.sum_le_sum_of_subset_of_nonneg
              · intro k hk
                simp only [Finset.mem_range] at hk ⊢
                omega
              · intro k hk _
                positivity
            have h := hpart.trans hfull
            calc
              (∑ k ∈ Finset.range t', 4 / Real.sqrt ((k + 1 : ℕ) : ℝ))
                  = 4 * (∑ k ∈ Finset.range t',
                      1 / Real.sqrt ((k + 1 : ℕ) : ℝ)) := by
                    rw [Finset.mul_sum]
                    apply Finset.sum_congr rfl
                    intro k hk
                    ring
              _ ≤ 4 * (2 * Real.sqrt ((t' + 1 : ℕ) : ℝ)) := by
                    exact mul_le_mul_of_nonneg_left h (by norm_num)
              _ = 8 * Real.sqrt ((t' + 1 : ℕ) : ℝ) := by ring
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt ((t' + 1 : ℕ) : ℝ) := by
    calc
      (1 : ℝ) = Real.sqrt 1 := by simp
      _ ≤ Real.sqrt ((t' + 1 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ t' + 1))
  calc
    (∑ j ∈ Finset.range (t' + 1), treeTail j)
        = (∑ k ∈ Finset.range t', treeTail (k + 1)) + treeTail 0 :=
          Finset.sum_range_succ' treeTail t'
    _ = (∑ k ∈ Finset.range t', treeTail (k + 1)) + 1 := by rw [treeTail_zero]
    _ ≤ ENNReal.ofReal (8 * Real.sqrt ((t' + 1 : ℕ) : ℝ)) + ENNReal.ofReal 1 := by
          have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal 1 := by simp
          rw [h1]
          gcongr
    _ = ENNReal.ofReal (8 * Real.sqrt ((t' + 1 : ℕ) : ℝ) + 1) := by
          rw [ENNReal.ofReal_add (by positivity) (by norm_num)]
    _ ≤ ENNReal.ofReal (10 * Real.sqrt ((t' + 1 : ℕ) : ℝ)) := by
          apply ENNReal.ofReal_le_ofReal
          nlinarith

private lemma sum_vertexCount {k : ℕ} (T : Fin k → IncrementTree) :
    (∑ i : Fin k, (2 * (T i).numNodes + 1)) = 2 * forestSize T + k := by
  rw [Finset.sum_add_distrib]
  have h1 : (∑ i : Fin k, 2 * (T i).numNodes) = 2 * forestSize T := by
    rw [forestSize, Finset.mul_sum]
  have h2 : (∑ _i : Fin k, (1 : ℕ)) = k := by simp
  rw [h1, h2]

private lemma pointwise_tail_bound {k t : ℕ} (ht : 1 ≤ t) (v : Fin k → ℕ) :
    (if t < ∑ i, v i then (1 : ℝ≥0∞) else 0) ≤
      (∑ i : Fin k, (if t < v i then (1 : ℝ≥0∞) else 0)) +
        ENNReal.ofReal (1 / (t : ℝ)) *
          ((∑ i : Fin k, min (v i) t : ℕ) : ℝ≥0∞) := by
  by_cases hS : t < ∑ i, v i
  · simp only [hS, ite_true]
    by_cases hex : ∃ i, t < v i
    · rcases hex with ⟨i, hi⟩
      have hterm : (1 : ℝ≥0∞) ≤
          ∑ i : Fin k, (if t < v i then (1 : ℝ≥0∞) else 0) := by
        calc
          (1 : ℝ≥0∞) = (if t < v i then (1 : ℝ≥0∞) else 0) := by simp [hi]
          _ ≤ ∑ j : Fin k, (if t < v j then (1 : ℝ≥0∞) else 0) :=
                Finset.single_le_sum
                  (f := fun j : Fin k => if t < v j then (1 : ℝ≥0∞) else 0)
                  (fun j _ => zero_le) (Finset.mem_univ i)
      exact hterm.trans (le_add_of_nonneg_right (by positivity))
    · push Not at hex
      have hmin : (∑ i : Fin k, min (v i) t) = ∑ i, v i := by
        apply Finset.sum_congr rfl
        intro i hi
        exact Nat.min_eq_left (hex i)
      rw [hmin]
      have hge : (1 : ℝ≥0∞) ≤
          ENNReal.ofReal (1 / (t : ℝ)) * ((∑ i, v i : ℕ) : ℝ≥0∞) := by
        have htpos : (0 : ℝ) < (t : ℝ) := by positivity
        have hSle : (t : ℝ) ≤ ((∑ i, v i : ℕ) : ℝ) := by
          exact_mod_cast hS.le
        have hmul : ENNReal.ofReal (1 / (t : ℝ)) * ((∑ i, v i : ℕ) : ℝ≥0∞) =
            ENNReal.ofReal ((1 / (t : ℝ)) * ((∑ i, v i : ℕ) : ℝ)) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        rw [hmul, ← ENNReal.ofReal_one]
        apply ENNReal.ofReal_le_ofReal
        rw [one_div, inv_mul_eq_div, le_div_iff₀ htpos]
        linarith
      exact hge.trans (by
        rw [add_comm]
        exact le_add_of_nonneg_right (by positivity))
  · simp only [hS, ite_false]
    exact zero_le

private noncomputable def treeMinSum (t : ℕ) : ℝ≥0∞ :=
  treeWeightSum (fun T : IncrementTree =>
    ((min (2 * T.numNodes + 1) t : ℕ) : ℝ≥0∞))

private noncomputable def forestTail (k t : ℕ) : ℝ≥0∞ :=
  ∑' T : Fin k → IncrementTree,
    (if t < 2 * forestSize T + k then ∏ i, (T i).weight else 0)

private lemma forestWeightSum_add (k : ℕ)
    (Φ Ψ : (Fin k → IncrementTree) → ℝ≥0∞) :
    forestWeightSum k (fun T => Φ T + Ψ T) =
      forestWeightSum k Φ + forestWeightSum k Ψ := by
  unfold forestWeightSum
  rw [← ENNReal.tsum_add]
  apply tsum_congr
  intro T
  rw [mul_add]

private lemma forestWeightSum_mul_left (k : ℕ) (c : ℝ≥0∞)
    (Φ : (Fin k → IncrementTree) → ℝ≥0∞) :
    forestWeightSum k (fun T => c * Φ T) = c * forestWeightSum k Φ := by
  unfold forestWeightSum
  calc
    (∑' T : Fin k → IncrementTree, (∏ i, (T i).weight) * (c * Φ T))
        = ∑' T : Fin k → IncrementTree,
            c * ((∏ i, (T i).weight) * Φ T) := by
          apply tsum_congr
          intro T
          ring
    _ = c * ∑' T : Fin k → IncrementTree, (∏ i, (T i).weight) * Φ T :=
          ENNReal.tsum_mul_left

private lemma forestWeightSum_finset_sum (k : ℕ) {ι : Type*} (s : Finset ι)
    (Ψ : ι → (Fin k → IncrementTree) → ℝ≥0∞) :
    forestWeightSum k (fun T => ∑ i ∈ s, Ψ i T) =
      ∑ i ∈ s, forestWeightSum k (fun T => Ψ i T) := by
  unfold forestWeightSum
  calc
    (∑' T : Fin k → IncrementTree,
        (∏ j, (T j).weight) * ∑ i ∈ s, Ψ i T)
        = ∑' T : Fin k → IncrementTree,
            ∑ i ∈ s, (∏ j, (T j).weight) * Ψ i T := by
          apply tsum_congr
          intro T
          rw [Finset.mul_sum]
    _ = ∑ i ∈ s, ∑' T : Fin k → IncrementTree,
            (∏ j, (T j).weight) * Ψ i T :=
          Summable.tsum_finsetSum (fun i hi => ENNReal.summable)

private lemma forestTail_eq_weightSum (k t : ℕ) :
    forestTail k t = forestWeightSum k
      (fun T : Fin k → IncrementTree => if t < 2 * forestSize T + k then 1 else 0) := by
  unfold forestTail forestWeightSum
  apply tsum_congr
  intro T
  by_cases h : t < 2 * forestSize T + k <;> simp [h]

private lemma treeMinSum_eq (t : ℕ) :
    treeMinSum t = ∑ j ∈ Finset.range t, treeTail j :=
  treeWeightSum_min_eq_sum_treeTail t

private lemma forestTail_le_coord (k t : ℕ) (ht : 1 ≤ t) :
    forestTail (k + 1) t ≤
      ((k + 1 : ℕ) : ℝ≥0∞) * treeTail t +
        ENNReal.ofReal (1 / (t : ℝ)) *
          (((k + 1 : ℕ) : ℝ≥0∞) * treeMinSum t) := by
  have hpoint : ∀ T : Fin (k + 1) → IncrementTree,
      (if t < 2 * forestSize T + (k + 1) then (1 : ℝ≥0∞) else 0) ≤
        (∑ i : Fin (k + 1),
            (if t < 2 * (T i).numNodes + 1 then (1 : ℝ≥0∞) else 0)) +
          ENNReal.ofReal (1 / (t : ℝ)) *
            ((∑ i : Fin (k + 1),
                min (2 * (T i).numNodes + 1) t : ℕ) : ℝ≥0∞) := by
    intro T
    rw [← sum_vertexCount T]
    exact pointwise_tail_bound ht (fun i => 2 * (T i).numNodes + 1)
  have hcount_cast : (fun T : Fin (k + 1) → IncrementTree =>
      ((∑ i : Fin (k + 1), min (2 * (T i).numNodes + 1) t : ℕ) : ℝ≥0∞)) =
      fun T => ∑ i : Fin (k + 1),
        ((min (2 * (T i).numNodes + 1) t : ℕ) : ℝ≥0∞) := by
    funext T
    push_cast
    rfl
  rw [forestTail_eq_weightSum]
  calc
    forestWeightSum (k + 1) (fun T =>
        if t < 2 * forestSize T + (k + 1) then 1 else 0)
        ≤ forestWeightSum (k + 1) (fun T =>
            (∑ i : Fin (k + 1),
                (if t < 2 * (T i).numNodes + 1 then (1 : ℝ≥0∞) else 0)) +
              ENNReal.ofReal (1 / (t : ℝ)) *
                ((∑ i : Fin (k + 1),
                    min (2 * (T i).numNodes + 1) t : ℕ) : ℝ≥0∞)) := by
          unfold forestWeightSum
          apply ENNReal.tsum_le_tsum
          intro T
          exact mul_le_mul_of_nonneg_left (hpoint T) zero_le
    _ = forestWeightSum (k + 1) (fun T =>
            ∑ i : Fin (k + 1),
              (if t < 2 * (T i).numNodes + 1 then (1 : ℝ≥0∞) else 0)) +
          ENNReal.ofReal (1 / (t : ℝ)) *
            forestWeightSum (k + 1) (fun T =>
              ((∑ i : Fin (k + 1),
                  min (2 * (T i).numNodes + 1) t : ℕ) : ℝ≥0∞)) := by
          rw [forestWeightSum_add, forestWeightSum_mul_left]
    _ = (∑ i : Fin (k + 1), treeTail t) +
          ENNReal.ofReal (1 / (t : ℝ)) *
            forestWeightSum (k + 1) (fun T =>
              ∑ i : Fin (k + 1),
                ((min (2 * (T i).numNodes + 1) t : ℕ) : ℝ≥0∞)) := by
          rw [hcount_cast]
          congr 1
          rw [forestWeightSum_finset_sum (k + 1) Finset.univ]
          apply Finset.sum_congr rfl
          intro i hi
          have hcoord := forestWeightSum_coord k i (fun S : IncrementTree =>
            if t < 2 * S.numNodes + 1 then (1 : ℝ≥0∞) else 0)
          rw [hcoord, forestMass_eq_one, mul_one]
          rfl
    _ = (k + 1 : ℕ) * treeTail t +
          ENNReal.ofReal (1 / (t : ℝ)) *
            (∑ i : Fin (k + 1), treeMinSum t) := by
          congr 1
          · simp [Finset.sum_const, nsmul_eq_mul]
          · congr 1
            rw [forestWeightSum_finset_sum (k + 1) Finset.univ]
            apply Finset.sum_congr rfl
            intro i hi
            have hcoord := forestWeightSum_coord k i (fun S : IncrementTree =>
              ((min (2 * S.numNodes + 1) t : ℕ) : ℝ≥0∞))
            rw [hcoord, forestMass_eq_one, mul_one]
            rfl
    _ = ((k + 1 : ℕ) : ℝ≥0∞) * treeTail t +
          ENNReal.ofReal (1 / (t : ℝ)) *
            (((k + 1 : ℕ) : ℝ≥0∞) * treeMinSum t) := by
          congr 1
          simp [Finset.sum_const, nsmul_eq_mul]

private lemma forestTail_bound (k t : ℕ) (ht : 1 ≤ t) :
    forestTail (k + 1) t ≤
      ENNReal.ofReal (20 * ((k + 1 : ℕ) : ℝ) / Real.sqrt (t : ℝ)) := by
  have htpos : (0 : ℝ) < (t : ℝ) := by positivity
  have hsqrtpos : 0 < Real.sqrt (t : ℝ) := by positivity
  have hkR_nonneg : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by positivity
  have hcoord := forestTail_le_coord k t ht
  have htmin : treeMinSum t ≤ ENNReal.ofReal (10 * Real.sqrt (t : ℝ)) := by
    rw [treeMinSum_eq t]
    exact sum_treeTail_le t ht
  have h1 : ((k + 1 : ℕ) : ℝ≥0∞) * treeTail t ≤
      ENNReal.ofReal (((k + 1 : ℕ) : ℝ) * (4 / Real.sqrt (t : ℝ))) := by
    calc
      ((k + 1 : ℕ) : ℝ≥0∞) * treeTail t
          ≤ ((k + 1 : ℕ) : ℝ≥0∞) *
              ENNReal.ofReal (4 / Real.sqrt (t : ℝ)) :=
            mul_le_mul_of_nonneg_left (treeTail_le t ht) (by positivity)
      _ = ENNReal.ofReal (((k + 1 : ℕ) : ℝ) * (4 / Real.sqrt (t : ℝ))) := by
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  have h2 : ENNReal.ofReal (1 / (t : ℝ)) *
        (((k + 1 : ℕ) : ℝ≥0∞) * treeMinSum t) ≤
      ENNReal.ofReal ((((k + 1 : ℕ) : ℝ) * 10) / Real.sqrt (t : ℝ)) := by
    calc
      ENNReal.ofReal (1 / (t : ℝ)) * (((k + 1 : ℕ) : ℝ≥0∞) * treeMinSum t)
          ≤ ENNReal.ofReal (1 / (t : ℝ)) *
              (((k + 1 : ℕ) : ℝ≥0∞) *
                ENNReal.ofReal (10 * Real.sqrt (t : ℝ))) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul_of_nonneg_left htmin (by positivity)
      _ = ENNReal.ofReal ((1 / (t : ℝ)) *
            (((k + 1 : ℕ) : ℝ) * (10 * Real.sqrt (t : ℝ)))) := by
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
            rw [← ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal ((((k + 1 : ℕ) : ℝ) * 10) / Real.sqrt (t : ℝ)) := by
            congr 1
            have hsq : Real.sqrt (t : ℝ) ^ 2 = (t : ℝ) := Real.sq_sqrt (by positivity)
            field_simp [htpos.ne', hsqrtpos.ne']
            exact hsq
  have hab : (((k + 1 : ℕ) : ℝ) * (4 / Real.sqrt (t : ℝ)) +
        ((((k + 1 : ℕ) : ℝ) * 10) / Real.sqrt (t : ℝ))) =
      (((k + 1 : ℕ) : ℝ) * 14) / Real.sqrt (t : ℝ) := by
    field_simp [hsqrtpos.ne']
    ring
  have hle : ((((k + 1 : ℕ) : ℝ) * 14) / Real.sqrt (t : ℝ)) ≤
      20 * ((k + 1 : ℕ) : ℝ) / Real.sqrt (t : ℝ) := by
    rw [div_le_div_iff_of_pos_right hsqrtpos]
    nlinarith
  calc
    forestTail (k + 1) t
        ≤ ((k + 1 : ℕ) : ℝ≥0∞) * treeTail t +
            ENNReal.ofReal (1 / (t : ℝ)) *
              (((k + 1 : ℕ) : ℝ≥0∞) * treeMinSum t) := hcoord
    _ ≤ ENNReal.ofReal (((k + 1 : ℕ) : ℝ) * (4 / Real.sqrt (t : ℝ))) +
          ENNReal.ofReal ((((k + 1 : ℕ) : ℝ) * 10) / Real.sqrt (t : ℝ)) :=
        add_le_add h1 h2
    _ = ENNReal.ofReal ((((k + 1 : ℕ) : ℝ) * 14) / Real.sqrt (t : ℝ)) := by
        rw [← ENNReal.ofReal_add
          (by positivity) (by positivity), hab]
    _ ≤ ENNReal.ofReal (20 * ((k + 1 : ℕ) : ℝ) / Real.sqrt (t : ℝ)) :=
        ENNReal.ofReal_le_ofReal hle

/-- The probability that `k` independent trees have more than `t` corners is at most a constant
times `k / √t`. -/
theorem exists_tsum_forest_corners_le : ∃ C : ℝ, 0 < C ∧ ∀ (k t : ℕ), 1 ≤ t →
    ∑' T : Fin k → IncrementTree,
        (if t < 2 * forestSize T + k then ∏ i, (T i).weight else 0) ≤
      ENNReal.ofReal (C * k / √t) := by
  refine ⟨20, by norm_num, ?_⟩
  intro k t ht
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · change forestTail 0 t ≤ ENNReal.ofReal (20 * (0 : ℕ) / Real.sqrt (t : ℝ))
    have hzero : forestTail 0 t = 0 := by
      unfold forestTail
      apply ENNReal.tsum_eq_zero.2
      intro T
      have hfs : forestSize T = 0 := by simp [forestSize]
      have hnot : ¬ (t < 2 * forestSize T + 0) := by rw [hfs]; omega
      simp only [hnot, ite_false]
    rw [hzero]
    simp
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    change forestTail (k' + 1) t ≤
      ENNReal.ofReal (20 * ((k' + 1 : ℕ) : ℝ) / Real.sqrt (t : ℝ))
    exact forestTail_bound k' t ht

end BrownianMap.IncrementTree

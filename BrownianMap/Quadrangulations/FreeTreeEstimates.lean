/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Quadrangulations.FreeTree
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Combinatorics.Enumerative.Catalan.Tree

/-!
# Estimates for the critical geometric tree with uniform increments

Mass identities and moment estimates for the critical geometric tree with independent uniform
increments in `-1`, `0`, `1` coded by `BinaryTree SignType`.
-/

@[expose] public section

open scoped ENNReal
open Filter Topology

namespace BrownianMap.IncrementTree

private def incrementTreeEquiv :
    IncrementTree ≃ Unit ⊕ (SignType × IncrementTree × IncrementTree) where
  toFun
    | .nil => Sum.inl ()
    | .node ε t s => Sum.inr (ε, t, s)
  invFun
    | Sum.inl () => .nil
    | Sum.inr (ε, t, s) => .node ε t s
  left_inv T := by cases T <;> rfl
  right_inv x := by rcases x with (⟨⟩ | ⟨ε, t, s⟩) <;> rfl

private theorem tsum_incrementTree (F : IncrementTree → ℝ≥0∞) :
    ∑' T : IncrementTree, F T =
      F .nil + ∑' ε : SignType, ∑' t : IncrementTree, ∑' s : IncrementTree, F (.node ε t s) := by
  have h1 : ∑' T : IncrementTree, F T =
      ∑' x : Unit ⊕ (SignType × IncrementTree × IncrementTree), F (incrementTreeEquiv.symm x) := by
    rw [← Equiv.tsum_eq incrementTreeEquiv.symm F]
  rw [h1]
  let G : Unit ⊕ (SignType × IncrementTree × IncrementTree) → ℝ≥0∞ :=
    fun x => F (incrementTreeEquiv.symm x)
  have hleft : HasSum (G ∘ Sum.inl) (F (incrementTreeEquiv.symm (Sum.inl ()))) := by
    have h := ENNReal.summable.hasSum (f := G ∘ Sum.inl)
    simpa [tsum_eq_single () (fun _ h => absurd rfl h)] using h
  have hright : HasSum (G ∘ Sum.inr)
      (∑' x : SignType × IncrementTree × IncrementTree, G (Sum.inr x)) :=
    ENNReal.summable.hasSum
  have hsum : HasSum G
      (F (incrementTreeEquiv.symm (Sum.inl ())) +
        ∑' x : SignType × IncrementTree × IncrementTree, G (Sum.inr x)) :=
    hleft.sum hright
  have h2 :
      ∑' x : Unit ⊕ (SignType × IncrementTree × IncrementTree),
        F (incrementTreeEquiv.symm x) =
      F (incrementTreeEquiv.symm (Sum.inl ())) +
        ∑' x : SignType × IncrementTree × IncrementTree, G (Sum.inr x) := hsum.tsum_eq
  rw [h2]
  simp only [incrementTreeEquiv]
  congr 1
  rw [ENNReal.tsum_prod']
  apply tsum_congr
  intro ε
  rw [ENNReal.tsum_prod']
  rfl

private theorem tsum_eq_iSup_htrunc (F : IncrementTree → ℝ≥0∞) :
    ∑' T : IncrementTree, F T =
      ⨆ N : ℕ, ∑' T : IncrementTree, (if T.height ≤ N then F T else 0) := by
  conv_lhs => rw [ENNReal.tsum_eq_iSup_sum]
  apply le_antisymm
  · apply iSup_le
    intro s
    let N : ℕ := s.sup (fun T => T.height)
    have hN : ∀ T ∈ s, T.height ≤ N := fun T hT => Finset.le_sup hT
    calc ∑ a ∈ s, F a = ∑ a ∈ s, (if a.height ≤ N then F a else 0) := by
          apply Finset.sum_congr rfl
          intro a ha
          exact (ite_eq_left (hN a ha)).symm
      _ ≤ ∑' T : IncrementTree, (if T.height ≤ N then F T else 0) := ENNReal.sum_le_tsum s
      _ ≤ ⨆ N : ℕ, ∑' T : IncrementTree, (if T.height ≤ N then F T else 0) :=
          le_iSup (fun N : ℕ => ∑' T : IncrementTree, (if T.height ≤ N then F T else 0)) N
  · apply iSup_le
    intro N
    rw [← ENNReal.tsum_eq_iSup_sum]
    apply ENNReal.tsum_le_tsum
    intro T
    split_ifs with h
    · exact le_rfl
    · exact zero_le

private theorem three_mul_inv_six : (3 : ℝ≥0∞) * 6⁻¹ = 2⁻¹ := by
  rw [show (3 : ℝ≥0∞) = ((3 : NNReal) : ℝ≥0∞) by norm_num,
    show (2 : ℝ≥0∞) = ((2 : NNReal) : ℝ≥0∞) by norm_num,
    show (6 : ℝ≥0∞) = ((6 : NNReal) : ℝ≥0∞) by norm_num,
    ← ENNReal.coe_inv (show (6 : NNReal) ≠ 0 by norm_num),
    ← ENNReal.coe_inv (show (2 : NNReal) ≠ 0 by norm_num),
    ← ENNReal.coe_mul]
  norm_num

private theorem half_add_half : (2⁻¹ : ℝ≥0∞) + 2⁻¹ = 1 := by
  rw [show (2 : ℝ≥0∞) = ((2 : NNReal) : ℝ≥0∞) by norm_num,
    show (1 : ℝ≥0∞) = ((1 : NNReal) : ℝ≥0∞) by norm_num,
    ← ENNReal.coe_inv (show (2 : NNReal) ≠ 0 by norm_num),
    ← ENNReal.coe_add]
  norm_num

private noncomputable def W (N : ℕ) : ℝ≥0∞ :=
  ∑' T : IncrementTree, if T.height ≤ N then weight T else 0

private theorem W_zero : W 0 = 2⁻¹ := by
  rw [show W 0 = ∑' T : IncrementTree, (if T.height ≤ 0 then weight T else 0) from rfl]
  rw [tsum_incrementTree]
  have hnil :
      (if (BinaryTree.nil : IncrementTree).height ≤ 0 then weight BinaryTree.nil else 0) =
        2⁻¹ := by
    simp [weight_nil]
  rw [hnil]
  have hnode : ∀ (ε : SignType) (t s : IncrementTree),
      (if (BinaryTree.node ε t s).height ≤ 0 then weight (BinaryTree.node ε t s) else 0) = 0 := by
    intro ε t s
    have h : ¬ (BinaryTree.node ε t s).height ≤ 0 := by
      simp [BinaryTree.height]
    exact ite_eq_right h
  simp_rw [hnode]
  simp

private theorem W_succ (N : ℕ) : W (N + 1) = 2⁻¹ + 2⁻¹ * (W N * W N) := by
  rw [show W (N + 1) = ∑' T : IncrementTree, (if T.height ≤ N + 1 then weight T else 0) from rfl]
  rw [tsum_incrementTree]
  have hnil :
      (if (BinaryTree.nil : IncrementTree).height ≤ N + 1 then weight BinaryTree.nil else 0) =
        2⁻¹ := by
    rw [ite_eq_left (by simp [BinaryTree.height])]
    exact weight_nil
  rw [hnil]
  congr 1
  have hnode : ∀ (ε : SignType) (t s : IncrementTree),
      (if (BinaryTree.node ε t s).height ≤ N + 1 then weight (BinaryTree.node ε t s) else 0) =
        6⁻¹ * ((if t.height ≤ N then weight t else 0) *
          (if s.height ≤ N then weight s else 0)) := by
    intro ε t s
    have hcond : (BinaryTree.node ε t s).height ≤ N + 1 ↔ t.height ≤ N ∧ s.height ≤ N := by
      simp [BinaryTree.height]
    by_cases ht : t.height ≤ N <;> by_cases hs : s.height ≤ N
    · rw [ite_eq_left (hcond.mpr ⟨ht, hs⟩), ite_eq_left ht, ite_eq_left hs, weight_node]
    · rw [ite_eq_right (fun h => hs (hcond.mp h).2), ite_eq_left ht, ite_eq_right hs]
      simp
    · rw [ite_eq_right (fun h => ht (hcond.mp h).1), ite_eq_right ht, ite_eq_left hs]
      simp
    · rw [ite_eq_right (fun h => ht (hcond.mp h).1), ite_eq_right ht, ite_eq_right hs]
      simp
  simp_rw [hnode]
  have step1 : ∀ (ε : SignType),
      ∑' t : IncrementTree, ∑' s : IncrementTree,
        6⁻¹ * ((if t.height ≤ N then weight t else 0) * (if s.height ≤ N then weight s else 0)) =
      6⁻¹ * (W N * W N) := by
    intro ε
    simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    rfl
  rw [tsum_congr step1]
  rw [tsum_fintype]
  have hc : (Finset.univ : Finset SignType).card = 3 := by
    rw [SignType.univ_eq]; decide
  rw [Finset.sum_const, hc, nsmul_eq_mul]
  rw [← mul_assoc]
  rw [show (↑(3 : ℕ) : ℝ≥0∞) = (3 : ℝ≥0∞) by norm_num]
  rw [three_mul_inv_six]

private theorem W_le_one : ∀ N : ℕ, W N ≤ 1
  | 0 => by rw [W_zero]; norm_num
  | N + 1 => by
      rw [W_succ]
      have hN := W_le_one N
      have hsq : W N * W N ≤ 1 := by
        calc W N * W N ≤ 1 * 1 := by gcongr
          _ = 1 := by norm_num
      calc 2⁻¹ + 2⁻¹ * (W N * W N) ≤ 2⁻¹ + 2⁻¹ * 1 := by gcongr
        _ = 1 := by rw [mul_one, half_add_half]

/-- The number of increment trees with `n` edges is `3 ^ n` times the `n`-th Catalan number. -/
private def nodeEquiv (n : ℕ) :
    {T : IncrementTree // T.numNodes = n + 1} ≃
      Σ i : Fin (n + 1), SignType ×
        {t : IncrementTree // t.numNodes = i.1} ×
        {s : IncrementTree // s.numNodes = n - i.1} where
  toFun T :=
    match T with
    | ⟨.nil, h⟩ => by simp at h
    | ⟨.node ε t s, h⟩ =>
      have hts : t.numNodes + s.numNodes = n := by simpa using h
      let i : Fin (n + 1) := ⟨t.numNodes, by omega⟩
      have hs : s.numNodes = n - i.1 := by
        dsimp [i]; omega
      ⟨i, ε, ⟨t, rfl⟩, ⟨s, hs⟩⟩
  invFun x :=
    match x with
    | ⟨i, ε, ⟨t, ht⟩, ⟨s, hs⟩⟩ =>
      ⟨.node ε t s, by rw [BinaryTree.numNodes, ht, hs]; omega⟩
  left_inv T := by
    rcases T with ⟨T, hT⟩
    cases T with
    | nil => simp at hT
    | node ε t s => rfl
  right_inv x := by
    rcases x with ⟨i, ε, ⟨t, ht⟩, ⟨s, hs⟩⟩
    rcases i with ⟨k, hk⟩
    dsimp only at ht hs ⊢
    subst ht
    rfl

private def zeroEquiv : {T : IncrementTree // T.numNodes = 0} ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨.nil, rfl⟩
  left_inv T := by
    rcases T with ⟨T, hT⟩
    cases T with
    | nil => rfl
    | node ε t s => simp at hT
  right_inv _ := rfl

@[instance_reducible]
private noncomputable def incFintype (n : ℕ) : Fintype {T : IncrementTree // T.numNodes = n} := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => exact Fintype.ofEquiv Unit zeroEquiv.symm
    | succ m =>
      haveI hfib : ∀ i : Fin (m + 1),
          Fintype (SignType × {t : IncrementTree // t.numNodes = i.1} ×
            {s : IncrementTree // s.numNodes = m - i.1}) := by
        intro i
        letI := ih i.1 i.2
        letI := ih (m - i.1) (by omega)
        infer_instance
      exact Fintype.ofEquiv _ (nodeEquiv m).symm

private theorem card_numNodes_succ (n : ℕ) :
    Nat.card {T : IncrementTree // T.numNodes = n + 1} =
      3 * ∑ i : Fin (n + 1),
        Nat.card {t : IncrementTree // t.numNodes = i.1} *
        Nat.card {s : IncrementTree // s.numNodes = n - i.1} := by
  rw [Nat.card_congr (nodeEquiv n)]
  let _ : ∀ i : Fin (n + 1), Finite (SignType ×
      {t : IncrementTree // t.numNodes = i.1} ×
      {s : IncrementTree // s.numNodes = n - i.1}) := by
    intro i
    let _ := incFintype i.1
    let _ := incFintype (n - i.1)
    infer_instance
  rw [Nat.card_sigma]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.card_prod, Nat.card_prod]
  have h3 : Nat.card SignType = 3 := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ, SignType.univ_eq]
    decide
  rw [h3]

/-- The number of increment trees with `n` edges is `3 ^ n` times the `n`-th Catalan number. -/
theorem card_numNodes_eq (n : ℕ) :
    Nat.card {T : IncrementTree // T.numNodes = n} = 3 ^ n * catalan n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
      rw [Nat.card_congr zeroEquiv]
      simp [catalan_zero]
    | succ m =>
      rw [card_numNodes_succ m]
      have hsum : ∑ i : Fin (m + 1),
          Nat.card {t : IncrementTree // t.numNodes = i.1} *
          Nat.card {s : IncrementTree // s.numNodes = m - i.1} =
        ∑ i : Fin (m + 1),
          (3 ^ i.1 * catalan i.1) * (3 ^ (m - i.1) * catalan (m - i.1)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [ih i.1 i.2, ih (m - i.1) (by omega)]
      rw [hsum]
      calc 3 * ∑ i : Fin (m + 1), (3 ^ i.1 * catalan i.1) * (3 ^ (m - i.1) * catalan (m - i.1))
          = ∑ i : Fin (m + 1),
              3 * ((3 ^ i.1 * 3 ^ (m - i.1)) * (catalan i.1 * catalan (m - i.1))) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro i _
              ring
        _ = ∑ i : Fin (m + 1), 3 * (3 ^ m * (catalan i.1 * catalan (m - i.1))) := by
              apply Finset.sum_congr rfl
              intro i _
              have hi : i.1 ≤ m := Nat.le_of_lt_succ i.2
              have hpow : 3 ^ i.1 * 3 ^ (m - i.1) = 3 ^ m := by
                rw [← pow_add, Nat.add_sub_of_le hi]
              rw [hpow]
        _ = 3 ^ (m + 1) * ∑ i : Fin (m + 1), catalan i.1 * catalan (m - i.1) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro i _
              rw [pow_succ]
              ring
        _ = 3 ^ (m + 1) * catalan (m + 1) := by
              rw [← catalan_succ]

/-- The total weight of all finite increment trees is `1`. -/
theorem tsum_weight : ∑' T : IncrementTree, T.weight = 1 := by
  let S : ℝ≥0∞ := ∑' T : IncrementTree, T.weight
  have hS_le_one : S ≤ 1 := by
    calc S = ∑' T : IncrementTree, T.weight := rfl
      _ = ⨆ N : ℕ, W N := by
            rw [tsum_eq_iSup_htrunc]
            rfl
      _ ≤ 1 := by apply iSup_le; exact W_le_one
  have hS_fin : S ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hS_le_one
  have hS_rec : S = 2⁻¹ + 2⁻¹ * (S * S) := by
    calc S = ∑' T : IncrementTree, T.weight := rfl
      _ = weight .nil + ∑' ε : SignType, ∑' t : IncrementTree, ∑' s : IncrementTree,
            weight (.node ε t s) := tsum_incrementTree weight
      _ = 2⁻¹ + ∑' ε : SignType, ∑' t : IncrementTree, ∑' s : IncrementTree,
            6⁻¹ * (weight t * weight s) := by
            rw [weight_nil]; simp_rw [weight_node]
      _ = 2⁻¹ + ∑' ε : SignType, 6⁻¹ * (S * S) := by
            congr 1
            apply tsum_congr
            intro ε
            simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
            rfl
      _ = 2⁻¹ + 2⁻¹ * (S * S) := by
            rw [tsum_fintype]
            have hc : (Finset.univ : Finset SignType).card = 3 := by
              rw [SignType.univ_eq]; decide
            rw [Finset.sum_const, hc, nsmul_eq_mul]
            rw [← mul_assoc]
            rw [show (↑(3 : ℕ) : ℝ≥0∞) = (3 : ℝ≥0∞) by norm_num]
            rw [three_mul_inv_six]
  have hrec_real : S.toReal = 1 / 2 + (1 / 2) * (S.toReal * S.toReal) := by
    have h2 : (2⁻¹ : ℝ≥0∞) ≠ ∞ := by simp
    have h3 : (2⁻¹ * (S * S) : ℝ≥0∞) ≠ ∞ := by
      exact ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top hS_fin hS_fin)
    calc S.toReal = (2⁻¹ + 2⁻¹ * (S * S)).toReal := congrArg ENNReal.toReal hS_rec
      _ = 1 / 2 + (1 / 2) * (S.toReal * S.toReal) := by
            rw [ENNReal.toReal_add h2 h3, ENNReal.toReal_mul, ENNReal.toReal_mul,
              ENNReal.toReal_inv]
            norm_num
  have hs_sq : (S.toReal - 1) ^ 2 = 0 := by nlinarith [hrec_real]
  have hs : S.toReal = 1 := by
    have h := sq_eq_zero_iff.mp hs_sq
    linarith
  change S = 1
  rw [← ENNReal.ofReal_toReal hS_fin, hs, ENNReal.ofReal_one]

/-- The law of the critical geometric tree with independent uniform increments. -/
noncomputable def law : PMF IncrementTree := ⟨weight, tsum_weight ▸ ENNReal.summable.hasSum⟩

private theorem two_inv_mul_three_inv : (2⁻¹ : ℝ≥0∞) * 3⁻¹ = 6⁻¹ := by
  rw [show (2 : ℝ≥0∞) = ((2 : NNReal) : ℝ≥0∞) by norm_num,
    show (3 : ℝ≥0∞) = ((3 : NNReal) : ℝ≥0∞) by norm_num,
    show (6 : ℝ≥0∞) = ((6 : NNReal) : ℝ≥0∞) by norm_num,
    ← ENNReal.coe_inv (show (2 : NNReal) ≠ 0 by norm_num),
    ← ENNReal.coe_inv (show (3 : NNReal) ≠ 0 by norm_num),
    ← ENNReal.coe_inv (show (6 : NNReal) ≠ 0 by norm_num),
    ← ENNReal.coe_mul]
  norm_num

private theorem two_mul_inv_two : (2 : ℝ≥0∞) * 2⁻¹ = 1 := by
  rw [show (2 : ℝ≥0∞) = ((2 : NNReal) : ℝ≥0∞) by norm_num,
    show (1 : ℝ≥0∞) = ((1 : NNReal) : ℝ≥0∞) by norm_num,
    ← ENNReal.coe_inv (show (2 : NNReal) ≠ 0 by norm_num),
    ← ENNReal.coe_mul]
  norm_num

private theorem half_eq_ofReal : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) by norm_num,
    ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
  norm_num

private theorem tsum_signType (G : ℤ → ℝ≥0∞) (x : ℤ) :
    ∑' ε : SignType, G (x + (ε : ℤ)) = G (x - 1) + G x + G (x + 1) := by
  rw [tsum_fintype, SignType.univ_eq]
  simp [Finset.sum_insert]
  rw [sub_eq_add_neg]
  ring

private theorem tsum_four_comm {α β γ δ : Type*} (F : α → β → γ → δ → ℝ≥0∞) :
    ∑' a, ∑' b, ∑' c, ∑' d, F a b c d =
      ∑' d, ∑' a, ∑' b, ∑' c, F a b c d := by
  calc ∑' a, ∑' b, ∑' c, ∑' d, F a b c d
      = ∑' a, ∑' b, ∑' d, ∑' c, F a b c d := by
          apply tsum_congr; intro a
          apply tsum_congr; intro b
          exact ENNReal.tsum_comm
    _ = ∑' a, ∑' d, ∑' b, ∑' c, F a b c d := by
          apply tsum_congr; intro a
          exact ENNReal.tsum_comm
    _ = ∑' d, ∑' a, ∑' b, ∑' c, F a b c d := by
          exact ENNReal.tsum_comm

private noncomputable def A (u : ℤ → ℝ≥0∞) (x : ℤ) : ℝ≥0∞ :=
  3⁻¹ * (u (x - 1) + u x + u (x + 1))

private noncomputable def M (p : ℕ) (r : ℤ) (N : ℕ) (x : ℤ) : ℝ≥0∞ :=
  ∑' T : IncrementTree,
    if T.height ≤ N then
      (if T.AllPos x then T.weight * (T.countLE x r : ℝ≥0∞) ^ p else 0)
    else 0

private theorem countLE_nil (x r : ℤ) :
    countLE (BinaryTree.nil : IncrementTree) x r = if x ≤ r then 1 else 0 := by
  unfold countLE
  change Multiset.countP (fun y : ℤ => y ≤ r) {x} = _
  rw [show ({x} : Multiset ℤ) = x ::ₘ 0 from rfl, Multiset.countP_cons, Multiset.countP_zero]
  by_cases h : x ≤ r <;> simp [h]

private theorem M_eq_zero_of_nonpos (p : ℕ) (r : ℤ) (N : ℕ) (x : ℤ) (hx : x ≤ 0) :
    M p r N x = 0 := by
  unfold M
  rw [ENNReal.tsum_eq_zero]
  intro T
  have hnot : ¬ T.AllPos x := by
    intro h
    have hmem : x ∈ T.vertexLabels x := T.self_mem_vertexLabels x
    have hpos := h x hmem
    omega
  split_ifs <;> simp

private theorem M_zero_eq (r : ℤ) (N : ℕ) (x : ℤ) :
    M 0 r N x = ∑' T : IncrementTree,
      if T.height ≤ N then (if T.AllPos x then T.weight else 0) else 0 := by
  unfold M
  apply tsum_congr
  intro T
  split_ifs <;> simp

private theorem M_factor (p j : ℕ) (r : ℤ) (N : ℕ) (x : ℤ) :
    ∑' ε : SignType, ∑' t : IncrementTree, ∑' s : IncrementTree,
      6⁻¹ * (Nat.choose p j : ℝ≥0∞) *
        ((if t.height ≤ N then (if t.AllPos (x + (ε : ℤ)) then
            t.weight * (t.countLE (x + (ε : ℤ)) r : ℝ≥0∞) ^ j else 0) else 0) *
         (if s.height ≤ N then (if s.AllPos x then
            s.weight * (s.countLE x r : ℝ≥0∞) ^ (p - j) else 0) else 0)) =
      2⁻¹ * (Nat.choose p j : ℝ≥0∞) * A (fun y => M j r N y) x * M (p - j) r N x := by
  have hstep : ∀ ε : SignType,
      ∑' t : IncrementTree, ∑' s : IncrementTree,
        6⁻¹ * (Nat.choose p j : ℝ≥0∞) *
          ((if t.height ≤ N then (if t.AllPos (x + (ε : ℤ)) then
              t.weight * (t.countLE (x + (ε : ℤ)) r : ℝ≥0∞) ^ j else 0) else 0) *
           (if s.height ≤ N then (if s.AllPos x then
              s.weight * (s.countLE x r : ℝ≥0∞) ^ (p - j) else 0) else 0)) =
        6⁻¹ * (Nat.choose p j : ℝ≥0∞) * M j r N (x + (ε : ℤ)) * M (p - j) r N x := by
    intro ε
    set At : IncrementTree → ℝ≥0∞ := fun t =>
      if t.height ≤ N then (if t.AllPos (x + (ε : ℤ)) then
        t.weight * (t.countLE (x + (ε : ℤ)) r : ℝ≥0∞) ^ j else 0) else 0
    set Bs : IncrementTree → ℝ≥0∞ := fun s =>
      if s.height ≤ N then (if s.AllPos x then
        s.weight * (s.countLE x r : ℝ≥0∞) ^ (p - j) else 0) else 0
    have hA : ∑' t : IncrementTree, At t = M j r N (x + (ε : ℤ)) := rfl
    have hB : ∑' s : IncrementTree, Bs s = M (p - j) r N x := rfl
    calc ∑' t : IncrementTree, ∑' s : IncrementTree,
            6⁻¹ * (Nat.choose p j : ℝ≥0∞) * (At t * Bs s)
        = ∑' t : IncrementTree, ∑' s : IncrementTree,
            (6⁻¹ * (Nat.choose p j : ℝ≥0∞) * At t) * Bs s := by
            apply tsum_congr; intro t; apply tsum_congr; intro s; ring
      _ = ∑' t : IncrementTree,
            (6⁻¹ * (Nat.choose p j : ℝ≥0∞) * At t) * (∑' s : IncrementTree, Bs s) := by
            apply tsum_congr; intro t; rw [ENNReal.tsum_mul_left]
      _ = (∑' t : IncrementTree, 6⁻¹ * (Nat.choose p j : ℝ≥0∞) * At t) *
            (∑' s : IncrementTree, Bs s) := by
            rw [ENNReal.tsum_mul_right]
      _ = (6⁻¹ * (Nat.choose p j : ℝ≥0∞) * (∑' t : IncrementTree, At t)) *
            (∑' s : IncrementTree, Bs s) := by
            congr 2
            rw [ENNReal.tsum_mul_left]
      _ = 6⁻¹ * (Nat.choose p j : ℝ≥0∞) * M j r N (x + (ε : ℤ)) * M (p - j) r N x := by
            rw [hA, hB]
  simp_rw [hstep]
  calc ∑' ε : SignType, 6⁻¹ * (Nat.choose p j : ℝ≥0∞) * M j r N (x + (ε : ℤ)) * M (p - j) r N x
      = ∑' ε : SignType,
          (6⁻¹ * (Nat.choose p j : ℝ≥0∞) * M (p - j) r N x) * M j r N (x + (ε : ℤ)) := by
          apply tsum_congr; intro ε; ring
    _ = (6⁻¹ * (Nat.choose p j : ℝ≥0∞) * M (p - j) r N x) *
          ∑' ε : SignType, M j r N (x + (ε : ℤ)) := by
          rw [ENNReal.tsum_mul_left]
    _ = (6⁻¹ * (Nat.choose p j : ℝ≥0∞) * M (p - j) r N x) *
          (M j r N (x - 1) + M j r N x + M j r N (x + 1)) := by
          rw [tsum_signType (fun y => M j r N y) x]
    _ = 2⁻¹ * (Nat.choose p j : ℝ≥0∞) * A (fun y => M j r N y) x * M (p - j) r N x := by
          unfold A
          rw [← two_inv_mul_three_inv]
          ring

private theorem M_succ (p : ℕ) (r : ℤ) (N : ℕ) (x : ℤ) :
    M p r (N + 1) x =
      (if 0 < x then 2⁻¹ * (if x ≤ r then 1 else 0) ^ p else 0) +
      2⁻¹ * ∑ j ∈ Finset.range (p + 1),
        (Nat.choose p j : ℝ≥0∞) * A (fun y => M j r N y) x * M (p - j) r N x := by
  rw [show M p r (N + 1) x = ∑' T : IncrementTree,
      (if T.height ≤ N + 1 then
        (if T.AllPos x then T.weight * (T.countLE x r : ℝ≥0∞) ^ p else 0) else 0) from rfl]
  rw [tsum_incrementTree]
  have hnil : (if (BinaryTree.nil : IncrementTree).height ≤ N + 1 then
        (if AllPos (BinaryTree.nil : IncrementTree) x then
          weight (BinaryTree.nil : IncrementTree) *
            (countLE (BinaryTree.nil : IncrementTree) x r : ℝ≥0∞) ^ p
        else 0)
      else 0) =
      (if 0 < x then 2⁻¹ * (if x ≤ r then 1 else 0) ^ p else 0) := by
    have hcond : (BinaryTree.nil : IncrementTree).height ≤ N + 1 := by simp [BinaryTree.height]
    rw [ite_eq_left hcond]
    simp only [allPos_nil]
    by_cases hx : 0 < x
    · simp only [hx, ite_true]
      rw [countLE_nil, weight_nil]
      split_ifs <;> simp
    · simp only [hx, ite_false]
  rw [hnil]
  congr 1
  have hnode : ∀ (ε : SignType) (t s : IncrementTree),
      (if (BinaryTree.node ε t s).height ≤ N + 1 then
        (if AllPos (BinaryTree.node ε t s) x then
          weight (BinaryTree.node ε t s) * (countLE (BinaryTree.node ε t s) x r : ℝ≥0∞) ^ p else 0)
      else 0) =
      ∑ j ∈ Finset.range (p + 1), 6⁻¹ * (Nat.choose p j : ℝ≥0∞) *
        ((if t.height ≤ N then (if t.AllPos (x + (ε : ℤ)) then
            t.weight * (t.countLE (x + (ε : ℤ)) r : ℝ≥0∞) ^ j else 0) else 0) *
         (if s.height ≤ N then (if s.AllPos x then
            s.weight * (s.countLE x r : ℝ≥0∞) ^ (p - j) else 0) else 0)) := by
    intro ε t s
    have hcond : (BinaryTree.node ε t s).height ≤ N + 1 ↔ t.height ≤ N ∧ s.height ≤ N := by
      simp [BinaryTree.height]
    have hL : (if (BinaryTree.node ε t s).height ≤ N + 1 then
        (if AllPos (BinaryTree.node ε t s) x then
          weight (BinaryTree.node ε t s) * (countLE (BinaryTree.node ε t s) x r : ℝ≥0∞) ^ p else 0)
      else 0) =
      if t.height ≤ N ∧ s.height ≤ N then
        (if t.AllPos (x + (ε : ℤ)) ∧ s.AllPos x then
          6⁻¹ * (t.weight * s.weight) *
            (((t.countLE (x + (ε : ℤ)) r : ℝ≥0∞) + (s.countLE x r : ℝ≥0∞)) ^ p) else 0)
      else 0 := by
      by_cases hts : t.height ≤ N ∧ s.height ≤ N
      · rw [ite_eq_left (hcond.mpr hts), ite_eq_left hts, weight_node]
        simp only [allPos_node]
        have hcl : (countLE (BinaryTree.node ε t s) x r : ℝ≥0∞) =
            (t.countLE (x + (ε : ℤ)) r : ℝ≥0∞) + (s.countLE x r : ℝ≥0∞) := by
          rw [countLE_node, Nat.cast_add]
        rw [hcl]
      · rw [ite_eq_right (fun h => hts (hcond.mp h)), ite_eq_right hts]
    rw [hL]
    classical
    by_cases hts : t.height ≤ N ∧ s.height ≤ N
    · rw [ite_eq_left hts]
      by_cases ha : t.AllPos (x + (ε : ℤ)) ∧ s.AllPos x
      · rw [ite_eq_left ha]
        simp only [hts.1, hts.2, ha.1, ha.2, ite_true]
        rw [add_pow]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      · rw [ite_eq_right ha]
        rw [Finset.sum_eq_zero]
        intro j _
        by_cases h1 : t.AllPos (x + (ε : ℤ))
        · have h2 : ¬ s.AllPos x := fun h2 => ha ⟨h1, h2⟩
          simp [hts.1, hts.2, h1, h2]
        · simp [hts.1, hts.2, h1]
    · rw [ite_eq_right hts]
      rw [Finset.sum_eq_zero]
      intro j _
      by_cases h1 : t.height ≤ N
      · have h2 : ¬ s.height ≤ N := fun h2 => hts ⟨h1, h2⟩
        simp [h1, h2]
      · simp [h1]
  simp_rw [hnode]
  have hrewrite : ∀ (ε : SignType) (t s : IncrementTree),
      (∑ j ∈ Finset.range (p + 1), 6⁻¹ * (Nat.choose p j : ℝ≥0∞) *
        ((if t.height ≤ N then (if t.AllPos (x + (ε : ℤ)) then
            t.weight * (t.countLE (x + (ε : ℤ)) r : ℝ≥0∞) ^ j else 0) else 0) *
         (if s.height ≤ N then (if s.AllPos x then
            s.weight * (s.countLE x r : ℝ≥0∞) ^ (p - j) else 0) else 0))) =
      ∑' j : {j : ℕ // j ∈ Finset.range (p + 1)},
        6⁻¹ * (Nat.choose p j.1 : ℝ≥0∞) *
        ((if t.height ≤ N then (if t.AllPos (x + (ε : ℤ)) then
            t.weight * (t.countLE (x + (ε : ℤ)) r : ℝ≥0∞) ^ j.1 else 0) else 0) *
         (if s.height ≤ N then (if s.AllPos x then
            s.weight * (s.countLE x r : ℝ≥0∞) ^ (p - j.1) else 0) else 0)) := by
    intro ε t s
    exact (Finset.tsum_subtype (Finset.range (p + 1)) (fun j =>
      6⁻¹ * (Nat.choose p j : ℝ≥0∞) *
        ((if t.height ≤ N then (if t.AllPos (x + (ε : ℤ)) then
            t.weight * (t.countLE (x + (ε : ℤ)) r : ℝ≥0∞) ^ j else 0) else 0) *
         (if s.height ≤ N then (if s.AllPos x then
            s.weight * (s.countLE x r : ℝ≥0∞) ^ (p - j) else 0) else 0)))).symm
  simp_rw [hrewrite]
  calc ∑' ε : SignType, ∑' t : IncrementTree, ∑' s : IncrementTree,
        ∑' j : {j : ℕ // j ∈ Finset.range (p + 1)},
          6⁻¹ * (Nat.choose p j.1 : ℝ≥0∞) *
            ((if t.height ≤ N then (if t.AllPos (x + (ε : ℤ)) then
                t.weight * (t.countLE (x + (ε : ℤ)) r : ℝ≥0∞) ^ j.1 else 0) else 0) *
             (if s.height ≤ N then (if s.AllPos x then
                s.weight * (s.countLE x r : ℝ≥0∞) ^ (p - j.1) else 0) else 0))
      = ∑' j : {j : ℕ // j ∈ Finset.range (p + 1)}, ∑' ε : SignType,
          ∑' t : IncrementTree, ∑' s : IncrementTree,
            6⁻¹ * (Nat.choose p j.1 : ℝ≥0∞) *
              ((if t.height ≤ N then (if t.AllPos (x + (ε : ℤ)) then
                  t.weight * (t.countLE (x + (ε : ℤ)) r : ℝ≥0∞) ^ j.1 else 0) else 0) *
               (if s.height ≤ N then (if s.AllPos x then
                  s.weight * (s.countLE x r : ℝ≥0∞) ^ (p - j.1) else 0) else 0)) := by
          exact tsum_four_comm (fun (ε : SignType) (t s : IncrementTree)
            (j : {j : ℕ // j ∈ Finset.range (p + 1)}) =>
            6⁻¹ * (Nat.choose p j.1 : ℝ≥0∞) *
              ((if t.height ≤ N then (if t.AllPos (x + (ε : ℤ)) then
                  t.weight * (t.countLE (x + (ε : ℤ)) r : ℝ≥0∞) ^ j.1 else 0) else 0) *
               (if s.height ≤ N then (if s.AllPos x then
                  s.weight * (s.countLE x r : ℝ≥0∞) ^ (p - j.1) else 0) else 0)))
    _ = ∑' j : {j : ℕ // j ∈ Finset.range (p + 1)},
          2⁻¹ * (Nat.choose p j.1 : ℝ≥0∞) * A (fun y => M j.1 r N y) x * M (p - j.1) r N x := by
          apply tsum_congr
          intro j
          exact M_factor p j.1 r N x
    _ = 2⁻¹ * ∑ j ∈ Finset.range (p + 1),
          (Nat.choose p j : ℝ≥0∞) * A (fun y => M j r N y) x * M (p - j) r N x := by
          have hsub := Finset.tsum_subtype (Finset.range (p + 1))
            (fun j : ℕ => 2⁻¹ * (Nat.choose p j : ℝ≥0∞) * A (fun y => M j r N y) x *
              M (p - j) r N x)
          rw [hsub]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring

private theorem M_two_succ (p : ℕ) (r : ℤ) (N : ℕ) (x : ℤ) :
    2 * M p r (N + 1) x =
      (if 0 < x then (if x ≤ r then (1 : ℝ≥0∞) else 0) ^ p else 0) +
      ∑ j ∈ Finset.range (p + 1),
        (Nat.choose p j : ℝ≥0∞) * A (fun y => M j r N y) x * M (p - j) r N x := by
  rw [M_succ, mul_add]
  congr 1
  · by_cases hx : 0 < x
    · simp only [hx, ite_true]
      rw [← mul_assoc, two_mul_inv_two, one_mul]
    · simp only [hx, ite_false, mul_zero]
  · rw [← mul_assoc, two_mul_inv_two, one_mul]

private theorem M_mono_height (p : ℕ) (r : ℤ) (x : ℤ) : Monotone (fun N => M p r N x) := by
  intro M' N hMN
  apply ENNReal.tsum_le_tsum
  intro T
  by_cases h : T.height ≤ M'
  · have h' : T.height ≤ N := le_trans h hMN
    simp only [h, h', ite_true]
    exact le_rfl
  · simp only [h, ite_false]
    exact zero_le

private noncomputable def f (x : ℤ) : ℝ :=
  (x : ℝ) * ((x : ℝ) + 3) / (((x : ℝ) + 1) * ((x : ℝ) + 2))

private noncomputable def h (r : ℕ) (x : ℤ) : ℝ :=
  1 / ((x : ℝ) + (r : ℝ) + 1) ^ 2

private noncomputable def Af (x : ℤ) : ℝ := (f (x - 1) + f x + f (x + 1)) / 3

private noncomputable def Ah (r : ℕ) (x : ℤ) : ℝ := (h r (x - 1) + h r x + h r (x + 1)) / 3

private theorem f_zero : f 0 = 0 := by simp [f]

private theorem f_nonneg {x : ℤ} (hx : 0 ≤ x) : 0 ≤ f x := by
  unfold f
  have hx0 : (0 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  positivity

private theorem f_lt_one {x : ℤ} (hx : 0 ≤ x) : f x < 1 := by
  unfold f
  have hx0 : (0 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  rw [div_lt_one (by positivity)]
  nlinarith

private theorem f_ge_half {x : ℤ} (hx : 1 ≤ x) : 1 / 2 ≤ f x := by
  unfold f
  have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith

private theorem f_ge_two_thirds {x : ℤ} (hx : 1 ≤ x) : 2 / 3 ≤ f x := by
  unfold f
  have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith

private theorem f_rec {x : ℤ} (hx : 1 ≤ x) : f x * (2 - Af x) = 1 := by
  unfold Af f
  have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hx0 : (x : ℝ) ≠ 0 := by linarith
  have hx1' : (x : ℝ) + 1 ≠ 0 := by linarith
  have hx2 : (x : ℝ) + 2 ≠ 0 := by linarith
  have hx3 : (x : ℝ) + 3 ≠ 0 := by linarith
  push_cast
  field_simp
  ring

private theorem h_pos (r : ℕ) (hr : 1 ≤ r) {x : ℤ} (hx : 0 ≤ x) : 0 < h r x := by
  unfold h
  have hx0 : (0 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  positivity

private theorem h_nonneg (r : ℕ) (x : ℤ) : 0 ≤ h r x := by
  unfold h; positivity

private theorem delta_h_le (r : ℕ) (hr : 1 ≤ r) {x : ℤ} (hx : 1 ≤ x) :
    h r (x - 1) + h r (x + 1) - 2 * h r x ≤ (6 / ((x : ℝ) + 1) ^ 2) * h r x := by
  have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  set z : ℝ := (x : ℝ) + (r : ℝ) + 1 with hz_def
  have hz3 : 3 ≤ z := by rw [hz_def]; linarith
  have hzm_pos : 0 < z - 1 := by linarith
  have hzp_pos : 0 < z + 1 := by linarith
  have hz_pos : 0 < z := by linarith
  have hm : h r (x - 1) = 1 / (z - 1) ^ 2 := by
    unfold h
    push_cast
    rw [show (x : ℝ) - 1 + (r : ℝ) + 1 = z - 1 by rw [hz_def]; ring]
  have hp : h r (x + 1) = 1 / (z + 1) ^ 2 := by
    unfold h
    push_cast
    rw [show (x : ℝ) + 1 + (r : ℝ) + 1 = z + 1 by rw [hz_def]; ring]
  have hx_eq : h r x = 1 / z ^ 2 := by
    unfold h
    rw [show (x : ℝ) + (r : ℝ) + 1 = z from hz_def.symm]
  have hdelta_eq : h r (x - 1) + h r (x + 1) - 2 * h r x =
      ((6 * z ^ 2 - 2) / ((z - 1) ^ 2 * (z + 1) ^ 2)) * h r x := by
    rw [hm, hp, hx_eq]
    field_simp
    ring
  have htarget : (6 * z ^ 2 - 2) / ((z - 1) ^ 2 * (z + 1) ^ 2) ≤ 6 / ((x : ℝ) + 1) ^ 2 := by
    have h1 : (6 * z ^ 2 - 2) / (z + 1) ^ 2 ≤ 6 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have h2 : 1 / (z - 1) ^ 2 ≤ 1 / ((x : ℝ) + 1) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hle : (x : ℝ) + 1 ≤ z - 1 := by rw [hz_def]; linarith
      nlinarith [sq_nonneg ((x : ℝ) + 1), sq_nonneg (z - 1)]
    calc (6 * z ^ 2 - 2) / ((z - 1) ^ 2 * (z + 1) ^ 2)
        = ((6 * z ^ 2 - 2) / (z + 1) ^ 2) * (1 / (z - 1) ^ 2) := by field_simp
      _ ≤ 6 * (1 / ((x : ℝ) + 1) ^ 2) := by gcongr
      _ = 6 / ((x : ℝ) + 1) ^ 2 := by ring
  rw [hdelta_eq, hx_eq]
  calc ((6 * z ^ 2 - 2) / ((z - 1) ^ 2 * (z + 1) ^ 2)) * (1 / z ^ 2)
      ≤ (6 / ((x : ℝ) + 1) ^ 2) * (1 / z ^ 2) := by
        exact mul_le_mul_of_nonneg_right htarget (by positivity)

private theorem Ah_le_two_h (r : ℕ) (hr : 1 ≤ r) {x : ℤ} (hx : 1 ≤ x) :
    Ah r x ≤ 2 * h r x := by
  have hd := delta_h_le r hr hx
  have hh := h_nonneg r x
  have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have h6 : 6 / ((x : ℝ) + 1) ^ 2 ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hd2 : h r (x - 1) + h r (x + 1) - 2 * h r x ≤ 2 * h r x := by
    calc h r (x - 1) + h r (x + 1) - 2 * h r x ≤ (6 / ((x : ℝ) + 1) ^ 2) * h r x := hd
      _ ≤ 2 * h r x := by gcongr
  unfold Ah
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 3)]
  nlinarith

private theorem f_inv_sq_ge {x : ℤ} (hx : 1 ≤ x) :
    (8 / ((x : ℝ) + 1) ^ 2 : ℝ) ≤ 3 * ((f x)⁻¹ ^ 2 - 1) := by
  set u : ℝ := 2 / (((x : ℝ) + 1) * ((x : ℝ) + 2)) with hu_def
  have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hden : 0 < ((x : ℝ) + 1) * ((x : ℝ) + 2) := by positivity
  have hu_pos : 0 < u := by positivity
  have hu_le : u ≤ 1 / 3 := by
    rw [hu_def, div_le_iff₀ hden]
    nlinarith
  have hfx : f x = 1 - u := by
    unfold f
    rw [hu_def]
    field_simp
    ring
  have hu1 : 1 - u ≠ 0 := by linarith
  have hstep1 : 2 * u ≤ (1 - u)⁻¹ ^ 2 - 1 := by
    have h1 : (1 - u)⁻¹ ^ 2 - 1 = (2 * u - u ^ 2) / (1 - u) ^ 2 := by
      rw [show (1 - u)⁻¹ ^ 2 = ((1 - u) ^ 2)⁻¹ by rw [inv_pow]]
      field_simp [hu1]
      ring
    rw [h1, le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg u) (show (0 : ℝ) ≤ 3 - 2 * u by linarith)]
  have hstep2 : 8 / ((x : ℝ) + 1) ^ 2 ≤ 6 * u := by
    rw [hu_def]
    field_simp
    nlinarith
  rw [hfx]
  nlinarith

private theorem barrier (r : ℕ) (hr : 1 ≤ r) {x : ℤ} (hx : 1 ≤ x) :
    (4 / 9 : ℝ) * (h r x) ^ 2 + Af x * h r x + f x * Ah r x ≤ 2 * h r x := by
  have hh : 0 < h r x := h_pos r hr (by omega)
  have hfpos : 0 < f x := lt_of_lt_of_le (by norm_num) (f_ge_half hx)
  have hrec := f_rec hx
  have hAf : 2 - Af x = (f x)⁻¹ := by
    have hfne : f x ≠ 0 := ne_of_gt hfpos
    field_simp [hfne]
    linarith [hrec]
  have hdelta := delta_h_le r hr hx
  have hfge := f_inv_sq_ge hx
  have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have h1 : 3 * ((f x)⁻¹ ^ 2 - 1) * h r x - (h r (x - 1) + h r (x + 1) - 2 * h r x) ≥
      2 * h r x / ((x : ℝ) + 1) ^ 2 := by
    have hle1 : (8 / ((x : ℝ) + 1) ^ 2) * h r x ≤ 3 * ((f x)⁻¹ ^ 2 - 1) * h r x := by
      exact mul_le_mul_of_nonneg_right hfge (le_of_lt hh)
    have h2 : (8 / ((x : ℝ) + 1) ^ 2) * h r x - (6 / ((x : ℝ) + 1) ^ 2) * h r x =
        2 * h r x / ((x : ℝ) + 1) ^ 2 := by ring
    nlinarith
  have hgap : (4 / 9) * (h r x) ^ 2 ≤ (2 - Af x) * h r x - f x * Ah r x := by
    have hident : (2 - Af x) * h r x - f x * Ah r x =
        (f x / 3) * (3 * ((f x)⁻¹ ^ 2 - 1) * h r x - (h r (x - 1) + h r (x + 1) - 2 * h r x)) := by
      rw [hAf]
      unfold Ah
      field_simp [ne_of_gt hfpos]
      ring
    rw [hident]
    have hhle : h r x ^ 2 ≤ h r x / ((x : ℝ) + 1) ^ 2 := by
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      have hle : h r x ≤ 1 / ((x : ℝ) + 1) ^ 2 := by
        unfold h
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg ((x : ℝ) + 1), sq_nonneg ((x : ℝ) + (r : ℝ) + 1)]
      calc h r x ^ 2 = h r x * h r x := by ring
        _ ≤ h r x * (1 / ((x : ℝ) + 1) ^ 2) := by exact mul_le_mul_of_nonneg_left hle (le_of_lt hh)
        _ = h r x / ((x : ℝ) + 1) ^ 2 := by ring
    have hf23 : (2 / 3 : ℝ) ≤ f x := f_ge_two_thirds hx
    have hinner : 2 * h r x / ((x : ℝ) + 1) ^ 2 ≤ 3 * ((f x)⁻¹ ^ 2 - 1) * h r x -
        (h r (x - 1) + h r (x + 1) - 2 * h r x) := h1
    have hmono : (f x / 3) * (2 * h r x / ((x : ℝ) + 1) ^ 2) ≤
        (f x / 3) * (3 * ((f x)⁻¹ ^ 2 - 1) * h r x -
          (h r (x - 1) + h r (x + 1) - 2 * h r x)) := by
      apply mul_le_mul_of_nonneg_left hinner (by positivity)
    have hlow : (4 / 9) * (h r x) ^ 2 ≤ (f x / 3) * (2 * h r x / ((x : ℝ) + 1) ^ 2) := by
      have hle1 : (4 / 9) * (h r x) ^ 2 ≤ (4 / 9) * (h r x / ((x : ℝ) + 1) ^ 2) :=
        mul_le_mul_of_nonneg_left hhle (by norm_num)
      have hle2 : (4 / 9) * (h r x / ((x : ℝ) + 1) ^ 2) ≤
          (f x / 3) * (2 * h r x / ((x : ℝ) + 1) ^ 2) := by
        have hpos : 0 ≤ h r x / ((x : ℝ) + 1) ^ 2 := by positivity
        have hfac : (4 / 9 : ℝ) ≤ (f x / 3) * 2 := by linarith
        calc (4 / 9) * (h r x / ((x : ℝ) + 1) ^ 2)
            ≤ ((f x / 3) * 2) * (h r x / ((x : ℝ) + 1) ^ 2) :=
              mul_le_mul_of_nonneg_right hfac hpos
          _ = (f x / 3) * (2 * h r x / ((x : ℝ) + 1) ^ 2) := by ring
      linarith
    linarith
  nlinarith

private theorem A_le_ofReal {u : ℤ → ℝ≥0∞} {g : ℤ → ℝ} {x : ℤ}
    (hm : u (x - 1) ≤ ENNReal.ofReal (g (x - 1)))
    (h0 : u x ≤ ENNReal.ofReal (g x))
    (hp : u (x + 1) ≤ ENNReal.ofReal (g (x + 1)))
    (hgm : 0 ≤ g (x - 1)) (hg : 0 ≤ g x) (hgp : 0 ≤ g (x + 1)) :
    A u x ≤ ENNReal.ofReal ((g (x - 1) + g x + g (x + 1)) / 3) := by
  unfold A
  have hsum : u (x - 1) + u x + u (x + 1) ≤
      ENNReal.ofReal (g (x - 1) + g x + g (x + 1)) := by
    have h1 : ENNReal.ofReal (g (x - 1) + g x) =
        ENNReal.ofReal (g (x - 1)) + ENNReal.ofReal (g x) :=
      ENNReal.ofReal_add hgm hg
    have h2 : ENNReal.ofReal (g (x - 1) + g x + g (x + 1)) =
        ENNReal.ofReal (g (x - 1) + g x) + ENNReal.ofReal (g (x + 1)) :=
      ENNReal.ofReal_add (add_nonneg hgm hg) hgp
    calc u (x - 1) + u x + u (x + 1)
        ≤ ENNReal.ofReal (g (x - 1)) + ENNReal.ofReal (g x) +
            ENNReal.ofReal (g (x + 1)) := by gcongr
      _ = ENNReal.ofReal (g (x - 1) + g x) + ENNReal.ofReal (g (x + 1)) := by rw [h1]
      _ = ENNReal.ofReal (g (x - 1) + g x + g (x + 1)) := by rw [h2]
  have h3 : (3 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 3) := by
    rw [show (3 : ℝ≥0∞) = ENNReal.ofReal (3 : ℝ) by norm_num,
      ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 3)]
    norm_num
  calc 3⁻¹ * (u (x - 1) + u x + u (x + 1))
      ≤ 3⁻¹ * ENNReal.ofReal (g (x - 1) + g x + g (x + 1)) := by gcongr
    _ = ENNReal.ofReal (1 / 3) * ENNReal.ofReal (g (x - 1) + g x + g (x + 1)) := by rw [h3]
    _ = ENNReal.ofReal ((1 / 3) * (g (x - 1) + g x + g (x + 1))) := by
          rw [← ENNReal.ofReal_mul (by norm_num)]
    _ = ENNReal.ofReal ((g (x - 1) + g x + g (x + 1)) / 3) := by ring_nf

private theorem M_zero_le_f (r : ℤ) (N : ℕ) {x : ℤ} (hx : 0 ≤ x) :
    M 0 r N x ≤ ENNReal.ofReal (f x) := by
  induction N generalizing x with
  | zero =>
    have hM0 : M 0 r 0 x = if 0 < x then 2⁻¹ else 0 := by
      unfold M
      rw [tsum_eq_single (BinaryTree.nil : IncrementTree)]
      · simp [allPos_nil, weight_nil]
      · intro T hT
        cases T with
        | nil => exact absurd rfl hT
        | node ε t s =>
          have h : ¬ (BinaryTree.node ε t s).height ≤ 0 := by simp [BinaryTree.height]
          exact ite_eq_right h
    rw [hM0]
    by_cases hx0 : 0 < x
    · simp only [hx0, ite_true]
      rw [half_eq_ofReal]
      exact ENNReal.ofReal_le_ofReal (f_ge_half (by omega))
    · simp only [hx0, ite_false]
      exact zero_le
  | succ N ih =>
    by_cases hx0 : x = 0
    · subst hx0
      rw [M_eq_zero_of_nonpos 0 r (N + 1) 0 (le_refl 0), f_zero, ENNReal.ofReal_zero]
    · have hx1 : 1 ≤ x := by omega
      have hMrec : 2 * M 0 r (N + 1) x = 1 + A (fun y => M 0 r N y) x * M 0 r N x := by
        rw [M_two_succ]
        have hfirst : (if (0 : ℤ) < x then (if x ≤ r then (1 : ℝ≥0∞) else 0) ^ 0 else 0) = 1 := by
          simp [show (0 : ℤ) < x by omega]
        rw [hfirst]
        congr 1
        rw [show Finset.range (0 + 1) = {0} by rfl]
        simp [A]
      have hAf_nonneg : 0 ≤ Af x := by
        unfold Af
        have h1 := f_nonneg (x := x - 1) (by omega)
        have h2 := f_nonneg (x := x) (by omega)
        have h3 := f_nonneg (x := x + 1) (by omega)
        positivity
      have hAle : A (fun y => M 0 r N y) x ≤ ENNReal.ofReal (Af x) := by
        exact A_le_ofReal (ih (by omega)) (ih hx) (ih (by omega))
          (f_nonneg (by omega)) (f_nonneg hx) (f_nonneg (by omega))
      have hMle : M 0 r N x ≤ ENNReal.ofReal (f x) := ih hx
      have h2 : 2 * M 0 r (N + 1) x ≤ 2 * ENNReal.ofReal (f x) := by
        calc 2 * M 0 r (N + 1) x = 1 + A (fun y => M 0 r N y) x * M 0 r N x := hMrec
          _ ≤ 1 + ENNReal.ofReal (Af x) * ENNReal.ofReal (f x) := by gcongr
          _ = 1 + ENNReal.ofReal (Af x * f x) := by
                rw [← ENNReal.ofReal_mul hAf_nonneg]
          _ = ENNReal.ofReal 1 + ENNReal.ofReal (Af x * f x) := by rw [ENNReal.ofReal_one]
          _ = ENNReal.ofReal (1 + Af x * f x) := by
                rw [ENNReal.ofReal_add (by norm_num) (mul_nonneg hAf_nonneg (f_nonneg hx))]
          _ = ENNReal.ofReal (2 * f x) := by
                congr 1
                have hrec := f_rec hx1
                nlinarith
          _ = 2 * ENNReal.ofReal (f x) := by
                rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
                norm_num
      exact (ENNReal.mul_le_mul_iff_right (a := (2 : ℝ≥0∞)) (by norm_num) (by norm_num)).mp h2

private theorem M_zero_le_one (r : ℤ) (N : ℕ) (x : ℤ) : M 0 r N x ≤ 1 := by
  by_cases hx : 0 ≤ x
  · calc M 0 r N x ≤ ENNReal.ofReal (f x) := M_zero_le_f r N hx
      _ ≤ 1 := by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (le_of_lt (f_lt_one hx))
  · push Not at hx
    rw [M_eq_zero_of_nonpos 0 r N x (le_of_lt hx)]
    exact zero_le

private theorem int_le_toNat (a : ℤ) : a ≤ (a.toNat : ℤ) := by
  cases a with
  | ofNat n => simp
  | negSucc n => simp [Int.toNat]; omega

private theorem allPos_iff {T : IncrementTree} {x : ℤ} :
    T.AllPos x ↔ ∀ z ∈ T.vertexLabels 0, 0 < z + x := by
  constructor
  · intro h z hz
    have hmap : T.vertexLabels x = (T.vertexLabels 0).map (· + x) := by
      simpa using vertexLabels_add T 0 x
    have hmem : z + x ∈ T.vertexLabels x := by
      rw [hmap]
      exact Multiset.mem_map.mpr ⟨z, hz, rfl⟩
    exact h _ hmem
  · intro h y hy
    have hmap : T.vertexLabels x = (T.vertexLabels 0).map (· + x) := by
      simpa using vertexLabels_add T 0 x
    rw [hmap] at hy
    rcases Multiset.mem_map.mp hy with ⟨z, hz, rfl⟩
    exact h z hz

private theorem allPos_mono {T : IncrementTree} {x y : ℤ} (hxy : x ≤ y) (h : T.AllPos x) :
    T.AllPos y := by
  rw [allPos_iff] at h ⊢
  intro z hz
  have := h z hz
  omega

private noncomputable def u (x : ℤ) : ℝ≥0∞ :=
  ∑' T : IncrementTree, if T.AllPos x then T.weight else 0

private theorem u_eq_iSup (x : ℤ) : u x = ⨆ N : ℕ, M 0 0 N x := by
  unfold u M
  rw [tsum_eq_iSup_htrunc]
  apply iSup_congr
  intro N
  apply tsum_congr
  intro T
  split_ifs <;> simp

private theorem u_zero : u 0 = 0 := by
  unfold u
  rw [ENNReal.tsum_eq_zero]
  intro T
  have hnot : ¬ T.AllPos 0 := by
    intro h
    have hmem : (0 : ℤ) ∈ T.vertexLabels 0 := T.self_mem_vertexLabels 0
    have hpos := h 0 hmem
    omega
  simp [hnot]

private theorem u_eq_zero_of_nonpos {x : ℤ} (hx : x ≤ 0) : u x = 0 := by
  unfold u
  rw [ENNReal.tsum_eq_zero]
  intro T
  have hnot : ¬ T.AllPos x := by
    intro h
    have hmem : x ∈ T.vertexLabels x := T.self_mem_vertexLabels x
    have hpos := h x hmem
    omega
  simp [hnot]

private theorem u_le_f {x : ℤ} (hx : 0 ≤ x) : u x ≤ ENNReal.ofReal (f x) := by
  rw [u_eq_iSup]
  apply iSup_le
  intro N
  exact M_zero_le_f 0 N hx

private theorem u_le_one (x : ℤ) : u x ≤ 1 := by
  by_cases hx : 0 ≤ x
  · calc u x ≤ ENNReal.ofReal (f x) := u_le_f hx
      _ ≤ 1 := by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (le_of_lt (f_lt_one hx))
  · push Not at hx
    rw [u_eq_zero_of_nonpos (le_of_lt hx)]
    exact zero_le

private noncomputable def posBound (T : IncrementTree) : ℕ :=
  let hne : (T.vertexLabels 0).toFinset.Nonempty :=
    ⟨0, by simp [T.self_mem_vertexLabels 0]⟩
  (1 - (T.vertexLabels 0).toFinset.min' hne).toNat

private theorem allPos_posBound (T : IncrementTree) : T.AllPos (posBound T : ℤ) := by
  rw [allPos_iff]
  intro z hz
  have hne : (T.vertexLabels 0).toFinset.Nonempty :=
    ⟨0, by simp [T.self_mem_vertexLabels 0]⟩
  have hmin : (T.vertexLabels 0).toFinset.min' hne ≤ z := by
    apply Finset.min'_le
    simpa using hz
  have hle : 1 - (T.vertexLabels 0).toFinset.min' hne ≤ ((posBound T : ℕ) : ℤ) := by
    unfold posBound
    exact int_le_toNat _
  omega

private theorem u_sup_one : (⨆ n : ℕ, u (n : ℤ)) = 1 := by
  apply le_antisymm
  · apply iSup_le
    intro n
    calc u (n : ℤ) ≤ ∑' T : IncrementTree, T.weight := by
          unfold u
          apply ENNReal.tsum_le_tsum
          intro T
          split_ifs <;> simp
      _ = 1 := tsum_weight
  · rw [← tsum_weight]
    conv_lhs => rw [ENNReal.tsum_eq_iSup_sum]
    apply iSup_le
    intro s
    let N : ℕ := s.sup posBound
    have hN : ∀ T ∈ s, T.AllPos (N : ℤ) := by
      intro T hT
      have hle : posBound T ≤ N := Finset.le_sup hT
      exact allPos_mono (by exact_mod_cast hle) (allPos_posBound T)
    calc ∑ T ∈ s, T.weight = ∑ T ∈ s, (if T.AllPos (N : ℤ) then T.weight else 0) := by
          apply Finset.sum_congr rfl
          intro T hT
          simp [hN T hT]
      _ ≤ ∑' T : IncrementTree, (if T.AllPos (N : ℤ) then T.weight else 0) := ENNReal.sum_le_tsum s
      _ = u (N : ℤ) := rfl
      _ ≤ ⨆ n : ℕ, u (n : ℤ) := le_iSup (fun n : ℕ => u (n : ℤ)) N

private theorem u_mono : Monotone u := by
  intro x y hxy
  unfold u
  apply ENNReal.tsum_le_tsum
  intro T
  by_cases h : T.AllPos x
  · have hy : T.AllPos y := allPos_mono hxy h
    simp [h, hy]
  · simp [h]

private theorem u_tendsto_one : Tendsto (fun n : ℕ => u (n : ℤ)) atTop (𝓝 1) := by
  have hmono : Monotone (fun n : ℕ => u (n : ℤ)) := fun m n hmn => u_mono (by exact_mod_cast hmn)
  have h := tendsto_atTop_iSup hmono
  rwa [u_sup_one] at h

private theorem ur_tendsto_one : Tendsto (fun n : ℕ => (u (n : ℤ)).toReal) atTop (𝓝 1) := by
  have h := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp u_tendsto_one
  simpa [Function.comp_def] using h

private theorem f_tendsto_one : Tendsto (fun n : ℕ => f (n : ℤ)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h2 : Tendsto (fun n : ℕ => 2 / ((n : ℝ) + 1) ^ 2) atTop (𝓝 0) := by
    have hsq := (h1.pow 2).const_mul 2
    have hfun : (fun n : ℕ => 2 * ((1 : ℝ) / ((n : ℝ) + 1)) ^ 2) =
        (fun n : ℕ => 2 / ((n : ℝ) + 1) ^ 2) := by
      funext n
      field_simp
    rw [hfun] at hsq
    simpa using hsq
  have hzero : Tendsto (fun n : ℕ => 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
    · intro n
      positivity
    · intro n
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hle : ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) * ((n : ℝ) + 2) := by nlinarith
      have hdiv := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2)
        (by positivity : (0 : ℝ) < ((n : ℝ) + 1) ^ 2) hle
      exact hdiv
  have hsub : Tendsto (fun n : ℕ => 1 - 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub hzero
  rw [sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards with n
  unfold f
  push_cast
  have h1n : (n : ℝ) + 1 ≠ 0 := by positivity
  have h2n : (n : ℝ) + 2 ≠ 0 := by positivity
  field_simp
  ring

private noncomputable def m (r : ℤ) (N : ℕ) (x : ℤ) : ℝ :=
  (M 0 r N x).toReal

private theorem M_zero_two_succ (r : ℤ) (N : ℕ) {x : ℤ} (hx : 1 ≤ x) :
    2 * M 0 r (N + 1) x = 1 + A (fun y => M 0 r N y) x * M 0 r N x := by
  have h := M_two_succ 0 r N x
  have h0 : (0 : ℤ) < x := by omega
  rw [h]
  have hfirst : (if (0 : ℤ) < x then (if x ≤ r then (1 : ℝ≥0∞) else 0) ^ 0 else 0) = 1 := by
    simp [h0]
  rw [hfirst]
  congr 1
  rw [show Finset.range (0 + 1) = {0} by rfl]
  simp [A]

private theorem m_two_succ (r : ℤ) (N : ℕ) {x : ℤ} (hx : 1 ≤ x) :
    2 * m r (N + 1) x = 1 + (m r N (x - 1) + m r N x + m r N (x + 1)) / 3 * m r N x := by
  have h := congrArg ENNReal.toReal (M_zero_two_succ r N hx)
  have hfin : ∀ y : ℤ, M 0 r N y ≠ ∞ :=
    fun y => ne_top_of_le_ne_top ENNReal.one_ne_top (M_zero_le_one r N y)
  have hAfin : A (fun y => M 0 r N y) x ≠ ∞ := by
    unfold A
    refine ENNReal.mul_ne_top (by simp) ?_
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hfin _, hfin _⟩, hfin _⟩
  have hsumfin : A (fun y => M 0 r N y) x * M 0 r N x ≠ ∞ :=
    ENNReal.mul_ne_top hAfin (hfin x)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h
  rw [ENNReal.toReal_add (by simp) hsumfin, ENNReal.toReal_one, ENNReal.toReal_mul] at h
  have hA : (A (fun y => M 0 r N y) x).toReal =
      (M 0 r N (x - 1)).toReal / 3 + (M 0 r N x).toReal / 3 + (M 0 r N (x + 1)).toReal / 3 := by
    unfold A
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hfin _, hfin _⟩) (hfin _)]
    rw [ENNReal.toReal_add (hfin _) (hfin _)]
    norm_num
    ring
  rw [hA] at h
  simp only [m]
  rw [h]
  ring

private theorem u_two_rec {x : ℤ} (hx : 1 ≤ x) :
    2 * (u x).toReal =
      1 + ((u (x - 1)).toReal + (u x).toReal + (u (x + 1)).toReal) / 3 * (u x).toReal := by
  have hlim : ∀ y : ℤ, Tendsto (fun N : ℕ => m 0 N y) atTop (𝓝 ((u y).toReal)) := by
    intro y
    have hmono : Monotone (fun N : ℕ => M 0 0 N y) := M_mono_height 0 0 y
    have hsup : u y = ⨆ N : ℕ, M 0 0 N y := u_eq_iSup y
    have htend : Tendsto (fun N : ℕ => M 0 0 N y) atTop (𝓝 (u y)) := by
      have := tendsto_atTop_iSup hmono
      rwa [← hsup] at this
    exact (ENNReal.tendsto_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (u_le_one y))).comp htend
  have hsucc : Tendsto (fun N : ℕ => N + 1) atTop atTop :=
    tendsto_atTop_mono (fun N : ℕ => Nat.le_succ N) tendsto_id
  have hshift : Tendsto (fun N : ℕ => m 0 (N + 1) x) atTop (𝓝 ((u x).toReal)) :=
    (hlim x).comp hsucc
  have hleft : Tendsto (fun N : ℕ => 2 * m 0 (N + 1) x) atTop (𝓝 (2 * (u x).toReal)) :=
    hshift.const_mul 2
  have hright : Tendsto (fun N : ℕ =>
      1 + (m 0 N (x - 1) + m 0 N x + m 0 N (x + 1)) / 3 * m 0 N x) atTop
      (𝓝 (1 + ((u (x - 1)).toReal + (u x).toReal + (u (x + 1)).toReal) / 3 * (u x).toReal)) :=
    (((hlim (x - 1)).add (hlim x)).add (hlim (x + 1))).div_const 3 |>.mul (hlim x) |>.const_add 1
  have hEq : (fun N : ℕ => 2 * m 0 (N + 1) x) =
      (fun N : ℕ => 1 + (m 0 N (x - 1) + m 0 N x + m 0 N (x + 1)) / 3 * m 0 N x) := by
    funext N
    exact m_two_succ 0 N hx
  rw [hEq] at hleft
  exact tendsto_nhds_unique hleft hright

private noncomputable def g (x : ℤ) : ℝ := f x - (u x).toReal

private theorem M_zero_height_zero (r : ℤ) (x : ℤ) : M 0 r 0 x = if 0 < x then 2⁻¹ else 0 := by
  unfold M
  rw [tsum_eq_single (BinaryTree.nil : IncrementTree)]
  · simp [allPos_nil, weight_nil]
  · intro T hT
    cases T with
    | nil => exact absurd rfl hT
    | node ε t s =>
      have h : ¬ (BinaryTree.node ε t s).height ≤ 0 := by simp [BinaryTree.height]
      exact ite_eq_right h

private theorem uR_pos {x : ℤ} (hx : 1 ≤ x) : 0 < (u x).toReal := by
  have hM0 : M 0 0 0 x = 2⁻¹ := by
    rw [M_zero_height_zero]
    simp [show (0 : ℤ) < x by omega]
  have hle : M 0 0 0 x ≤ u x := by
    rw [u_eq_iSup]
    exact le_iSup (fun N : ℕ => M 0 0 N x) 0
  have hfin : u x ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (u_le_one x)
  have hpos : (0 : ℝ) < (M 0 0 0 x).toReal := by
    rw [hM0, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    norm_num
  have := ENNReal.toReal_mono hfin hle
  linarith

private theorem g_nonneg {x : ℤ} (hx : 0 ≤ x) : 0 ≤ g x := by
  unfold g
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (u_le_f hx)
  rw [ENNReal.toReal_ofReal (f_nonneg hx)] at h
  linarith

private theorem g_zero : g 0 = 0 := by
  unfold g
  rw [f_zero, u_zero]
  norm_num

private theorem g_rec {x : ℤ} (hx : 1 ≤ x) :
    g x = (u x).toReal * f x * ((g (x - 1) + g x + g (x + 1)) / 3) := by
  have h1 : f x * (2 - (f (x - 1) + f x + f (x + 1)) / 3) = 1 := f_rec hx
  have h2 : (u x).toReal *
      (2 - ((u (x - 1)).toReal + (u x).toReal + (u (x + 1)).toReal) / 3) = 1 := by
    have h := u_two_rec hx
    nlinarith
  have h1' : f x * (6 - (f (x - 1) + f x + f (x + 1))) = 3 := by nlinarith [h1]
  have h2' : (u x).toReal * (6 - ((u (x - 1)).toReal + (u x).toReal + (u (x + 1)).toReal)) = 3 := by
    nlinarith [h2]
  have h1eq : f x * (f (x - 1) + f x + f (x + 1)) = 6 * f x - 3 := by nlinarith [h1']
  have h2eq : (u x).toReal * ((u (x - 1)).toReal + (u x).toReal + (u (x + 1)).toReal) =
      6 * (u x).toReal - 3 := by nlinarith [h2']
  have h3 : 3 * (f x - (u x).toReal) =
      (u x).toReal * f x * (f (x - 1) - (u (x - 1)).toReal + (f x - (u x).toReal) +
        (f (x + 1) - (u (x + 1)).toReal)) := by
    calc 3 * (f x - (u x).toReal)
        = (u x).toReal * (6 * f x - 3) - f x * (6 * (u x).toReal - 3) := by ring
      _ = (u x).toReal * (f x * (f (x - 1) + f x + f (x + 1))) -
            f x * ((u x).toReal * ((u (x - 1)).toReal + (u x).toReal + (u (x + 1)).toReal)) := by
            rw [h1eq, h2eq]
      _ = (u x).toReal * f x * (f (x - 1) - (u (x - 1)).toReal + (f x - (u x).toReal) +
            (f (x + 1) - (u (x + 1)).toReal)) := by ring
  unfold g
  nlinarith [h3]

private theorem g_tendsto_zero : Tendsto (fun n : ℕ => g (n : ℤ)) atTop (𝓝 0) := by
  have h := f_tendsto_one.sub ur_tendsto_one
  simpa [g, sub_self] using h

private theorem g_eq_zero {x : ℤ} (hx : 0 ≤ x) : g x = 0 := by
  by_contra hne
  have hpos : 0 < g x := lt_of_le_of_ne (g_nonneg hx) (Ne.symm hne)
  let n : ℕ := x.toNat
  have hxn : (n : ℤ) = x := by
    rw [show n = x.toNat from rfl]
    exact Int.toNat_of_nonneg hx
  have hnpos : 0 < g (n : ℤ) := by rw [hxn]; exact hpos
  have hg_tend : Tendsto (fun n : ℕ => g (n : ℤ)) atTop (𝓝 0) := g_tendsto_zero
  rw [Metric.tendsto_atTop] at hg_tend
  obtain ⟨K, hK⟩ := hg_tend (g (n : ℤ) / 2) (by linarith)
  have hn_lt_K : n < K := by
    by_contra h
    have hle : K ≤ n := le_of_not_gt h
    have hdist := hK n hle
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_of_lt hnpos)] at hdist
    linarith
  let s : Finset ℕ := Finset.range (K + 1)
  have hs_nonempty : s.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos K)⟩
  obtain ⟨k0, hk0_mem, hk0_max⟩ := Finset.exists_max_image s (fun k : ℕ => g (k : ℤ)) hs_nonempty
  have hM_le : ∀ y : ℤ, 0 ≤ y → g y ≤ g (k0 : ℤ) := by
    intro y hy
    let m : ℕ := y.toNat
    have hym : (m : ℤ) = y := by
      rw [show m = y.toNat from rfl]
      exact Int.toNat_of_nonneg hy
    by_cases hmK : m ≤ K
    · have hm_mem : m ∈ s := Finset.mem_range.mpr (Nat.lt_succ_of_le hmK)
      calc g y = g (m : ℤ) := by rw [hym]
        _ ≤ g (k0 : ℤ) := hk0_max m hm_mem
    · push Not at hmK
      have hm_ge_K : K ≤ m := le_of_lt hmK
      have hdist := hK m hm_ge_K
      have hgm_nonneg : 0 ≤ g (m : ℤ) := g_nonneg (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hgm_nonneg] at hdist
      have hle : g y < g (n : ℤ) / 2 := by rw [← hym]; exact hdist
      have hn_mem : n ∈ s := Finset.mem_range.mpr (Nat.lt_succ_of_lt hn_lt_K)
      have hle2 : g (n : ℤ) ≤ g (k0 : ℤ) := hk0_max n hn_mem
      linarith
  have hk0_ge1 : 1 ≤ k0 := by
    rcases Nat.eq_zero_or_pos k0 with hk0 | h
    · subst hk0
      have hn_le := hM_le (n : ℤ) (by omega)
      have h0 : g ((0 : ℕ) : ℤ) = 0 := by simpa using g_zero
      rw [h0] at hn_le
      linarith [hnpos, hn_le]
    · exact h
  have hMpos : 0 < g (k0 : ℤ) := by
    linarith [hnpos, hM_le (n : ℤ) (by omega)]
  have hk0_ge1_z : (1 : ℤ) ≤ (k0 : ℤ) := by exact_mod_cast hk0_ge1
  have hrec := g_rec (x := (k0 : ℤ)) hk0_ge1_z
  have hk0_nonneg : (0 : ℤ) ≤ (k0 : ℤ) := by omega
  have hub : (u (k0 : ℤ)).toReal ≤ f (k0 : ℤ) := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (u_le_f hk0_nonneg)
    rwa [ENNReal.toReal_ofReal (f_nonneg hk0_nonneg)] at h
  have hflt : f (k0 : ℤ) < 1 := f_lt_one hk0_nonneg
  have huf_lt : (u (k0 : ℤ)).toReal * f (k0 : ℤ) < 1 := by
    have hfpos : 0 < f (k0 : ℤ) := lt_of_lt_of_le (by norm_num) (f_ge_half hk0_ge1_z)
    have h1 : (u (k0 : ℤ)).toReal * f (k0 : ℤ) ≤ f (k0 : ℤ) * f (k0 : ℤ) :=
      mul_le_mul_of_nonneg_right hub (le_of_lt hfpos)
    have h2 : f (k0 : ℤ) * f (k0 : ℤ) < 1 := by
      nlinarith [f_nonneg hk0_nonneg]
    linarith
  have hgm_le : g ((k0 : ℤ) - 1) ≤ g (k0 : ℤ) := hM_le _ (by omega)
  have hgp_le : g ((k0 : ℤ) + 1) ≤ g (k0 : ℤ) := hM_le _ (by omega)
  have havg : (g ((k0 : ℤ) - 1) + g (k0 : ℤ) + g ((k0 : ℤ) + 1)) / 3 ≤ g (k0 : ℤ) := by
    nlinarith
  have hnonneg : 0 ≤ (u (k0 : ℤ)).toReal * f (k0 : ℤ) := by
    have h := uR_pos hk0_ge1_z
    have hfpos : 0 < f (k0 : ℤ) := lt_of_lt_of_le (by norm_num) (f_ge_half hk0_ge1_z)
    positivity
  have hmul_le : g (k0 : ℤ) ≤ (u (k0 : ℤ)).toReal * f (k0 : ℤ) * g (k0 : ℤ) := by
    calc g (k0 : ℤ) = (u (k0 : ℤ)).toReal * f (k0 : ℤ) *
          ((g ((k0 : ℤ) - 1) + g (k0 : ℤ) + g ((k0 : ℤ) + 1)) / 3) := hrec
      _ ≤ (u (k0 : ℤ)).toReal * f (k0 : ℤ) * g (k0 : ℤ) :=
          mul_le_mul_of_nonneg_left havg hnonneg
  have hmul_lt : (u (k0 : ℤ)).toReal * f (k0 : ℤ) * g (k0 : ℤ) < g (k0 : ℤ) := by
    nlinarith [hMpos, huf_lt, hnonneg]
  linarith

private theorem u_eq_f {x : ℤ} (hx : 0 ≤ x) : u x = ENNReal.ofReal (f x) := by
  have hle := u_le_f hx
  have hge : ENNReal.ofReal (f x) ≤ u x := by
    have hfin : u x ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (u_le_one x)
    have htoReal : (u x).toReal = f x := by
      have := g_eq_zero hx
      unfold g at this
      linarith
    rw [← ENNReal.ofReal_toReal hfin, htoReal]
  exact le_antisymm hle hge

/-- Probability that all labels are positive when the root has label `x`. -/
theorem tsum_weight_allPos (x : ℕ) :
    ∑' T : IncrementTree, (if T.AllPos x then T.weight else 0) =
      ENNReal.ofReal (x * (x + 3) / ((x + 1) * (x + 2))) := by
  have h := u_eq_f (x := (x : ℤ)) (by omega)
  unfold u at h
  rw [h]
  congr 1

/-- Probability that some label is nonpositive when the root has label `x`. -/
theorem tsum_weight_not_allPos (x : ℕ) :
    ∑' T : IncrementTree, (if T.AllPos x then 0 else T.weight) =
      ENNReal.ofReal (2 / ((x + 1) * (x + 2))) := by
  let a : ℝ≥0∞ := ENNReal.ofReal (x * (x + 3) / ((x + 1) * (x + 2)))
  let b : ℝ≥0∞ := ENNReal.ofReal (2 / ((x + 1) * (x + 2)))
  have hsplit : a + ∑' T : IncrementTree, (if T.AllPos (x : ℤ) then 0 else T.weight) = 1 := by
    have h1 : a + ∑' T : IncrementTree, (if T.AllPos (x : ℤ) then 0 else T.weight) =
        ∑' T : IncrementTree, ((if T.AllPos (x : ℤ) then T.weight else 0) +
          (if T.AllPos (x : ℤ) then 0 else T.weight)) := by
      rw [ENNReal.tsum_add]
      congr 1
      exact (tsum_weight_allPos x).symm
    rw [h1]
    calc ∑' T : IncrementTree, ((if T.AllPos (x : ℤ) then T.weight else 0) +
            (if T.AllPos (x : ℤ) then 0 else T.weight))
        = ∑' T : IncrementTree, T.weight := by
            apply tsum_congr; intro T; split_ifs <;> simp
      _ = 1 := tsum_weight
  have hsum : a + b = 1 := by
    dsimp [a, b]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    have hval : (x : ℝ) * ((x : ℝ) + 3) / (((x : ℝ) + 1) * ((x : ℝ) + 2)) +
        2 / (((x : ℝ) + 1) * ((x : ℝ) + 2)) = 1 := by
      have hx1 : (x : ℝ) + 1 ≠ 0 := by positivity
      have hx2 : (x : ℝ) + 2 ≠ 0 := by positivity
      have hx12 : ((x : ℝ) + 1) * ((x : ℝ) + 2) ≠ 0 := mul_ne_zero hx1 hx2
      field_simp [hx12]
      ring
    rw [hval, ENNReal.ofReal_one]
  have ha_ne_top : a ≠ ∞ := by
    dsimp [a]
    exact ENNReal.ofReal_ne_top
  exact (ENNReal.add_right_inj ha_ne_top).mp (hsplit.trans hsum.symm)

private def negInc : IncrementTree → IncrementTree
  | .nil => .nil
  | .node ε t s => .node (-ε) (negInc t) (negInc s)

private theorem negInc_involutive : Function.Involutive negInc := by
  intro T
  induction T with
  | nil => rfl
  | node ε t s iht ihs =>
    simp only [negInc, iht, ihs, neg_neg]

private theorem negInc_numNodes (T : IncrementTree) : (negInc T).numNodes = T.numNodes := by
  induction T with
  | nil => rfl
  | node ε t s iht ihs => simp [negInc, iht, ihs]

private theorem negInc_weight (T : IncrementTree) : weight (negInc T) = weight T := by
  simp [weight, negInc_numNodes]

private theorem negInc_vertexLabels (T : IncrementTree) (x : ℤ) :
    (negInc T).vertexLabels (-x) = (T.vertexLabels x).map (-·) := by
  induction T generalizing x with
  | nil => simp [negInc]
  | node ε t s iht ihs =>
    simp only [negInc, vertexLabels_node, Multiset.map_add]
    have h1 : -x + ((-ε : SignType) : ℤ) = -(x + (ε : ℤ)) := by
      cases ε <;> simp <;> ring
    rw [h1, iht (x + (ε : ℤ)), ihs x]

private theorem allPos_negInc_iff (T : IncrementTree) (d : ℤ) :
    (negInc T).AllPos d ↔ ∀ y ∈ T.vertexLabels 0, y < d := by
  rw [allPos_iff]
  have h0 : (negInc T).vertexLabels 0 = (T.vertexLabels 0).map (-·) := by
    simpa using negInc_vertexLabels T 0
  rw [h0]
  constructor
  · intro h y hy
    have := h (-y) (Multiset.mem_map.mpr ⟨y, hy, by ring⟩)
    omega
  · intro h z hz
    rcases Multiset.mem_map.mp hz with ⟨y, hy, rfl⟩
    have := h y hy
    omega

/-- Probability that some label is at least `d` when the root has label `0`. -/
theorem tsum_weight_not_lt (d : ℕ) :
    ∑' T : IncrementTree, (if ∀ y ∈ T.vertexLabels 0, y < d then 0 else T.weight) =
      ENNReal.ofReal (2 / ((d + 1) * (d + 2))) := by
  let e : IncrementTree ≃ IncrementTree := negInc_involutive.toPerm negInc
  have hsymm : ∑' T : IncrementTree, (if ∀ y ∈ T.vertexLabels 0, y < (d : ℤ) then 0 else T.weight) =
      ∑' T : IncrementTree, (if T.AllPos (d : ℤ) then 0 else T.weight) := by
    rw [← Equiv.tsum_eq e (fun T : IncrementTree => if T.AllPos (d : ℤ) then 0 else T.weight)]
    apply tsum_congr
    intro T
    have hiff : (negInc T).AllPos (d : ℤ) ↔ ∀ y ∈ T.vertexLabels 0, y < (d : ℤ) :=
      allPos_negInc_iff T (d : ℤ)
    have heT : e T = negInc T := rfl
    rw [heT, negInc_weight]
    by_cases h : (negInc T).AllPos (d : ℤ)
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
    · rw [ite_eq_right h, ite_eq_right (fun hc => h (hiff.mpr hc))]
  rw [hsymm, tsum_weight_not_allPos]

private noncomputable def Cconst : ℕ → ℝ
  | 0 => 0
  | n + 1 =>
      (9 / 4) * (81 + 2 * ∑ i : Fin n,
        (Nat.choose (n + 1) (i.1 + 1) : ℝ) * Cconst (i.1 + 1) * Cconst (n - i.1))
termination_by n => n
decreasing_by
  · have := i.2; omega
  · omega

private theorem Cconst_succ (n : ℕ) :
    Cconst (n + 1) = (9 / 4) * (81 + 2 * ∑ k ∈ Finset.range n,
      (Nat.choose (n + 1) (k + 1) : ℝ) * Cconst (k + 1) * Cconst (n - k)) := by
  rw [Cconst.eq_2]
  apply congrArg (fun x => (9 / 4) * (81 + 2 * x))
  exact Fin.sum_univ_eq_sum_range (fun k =>
    (Nat.choose (n + 1) (k + 1) : ℝ) * Cconst (k + 1) * Cconst (n - k)) n

private theorem Cconst_pos : ∀ p : ℕ, 1 ≤ p → 0 < Cconst p
  | 0, hp => by omega
  | n + 1, _ => by
      have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range n,
          (Nat.choose (n + 1) (k + 1) : ℝ) * Cconst (k + 1) * Cconst (n - k) := by
        apply Finset.sum_nonneg
        intro k hk
        have hklt : k < n := Finset.mem_range.mp hk
        have h1 : 0 < Cconst (k + 1) := Cconst_pos (k + 1) (by omega)
        have h2 : 0 < Cconst (n - k) := Cconst_pos (n - k) (by omega)
        positivity
      rw [Cconst_succ]
      positivity

private theorem Cconst_ge (p : ℕ) (hp : 1 ≤ p) : (729 / 4 : ℝ) ≤ Cconst p := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by omega⟩
  have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range n,
      (Nat.choose (n + 1) (k + 1) : ℝ) * Cconst (k + 1) * Cconst (n - k) := by
    apply Finset.sum_nonneg
    intro k hk
    have hklt : k < n := Finset.mem_range.mp hk
    have h1 : 0 < Cconst (k + 1) := Cconst_pos (k + 1) (by omega)
    have h2 : 0 < Cconst (n - k) := Cconst_pos (n - k) (by omega)
    positivity
  rw [Cconst_succ]
  nlinarith

private theorem Cconst_rel (p : ℕ) (hp : 1 ≤ p) :
    81 + 2 * ∑ k ∈ Finset.range (p - 1),
      (Nat.choose p (k + 1) : ℝ) * Cconst (k + 1) * Cconst (p - 1 - k) =
      (4 / 9) * Cconst p := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [Cconst_succ n]
  field_simp

private theorem Af_nonneg {x : ℤ} (hx : 1 ≤ x) : 0 ≤ Af x := by
  unfold Af
  have h1 := f_nonneg (x := x - 1) (by omega)
  have h2 := f_nonneg (x := x) (by omega)
  have h3 := f_nonneg (x := x + 1) (by omega)
  positivity

private theorem half_le_C_mul_h (p : ℕ) (hp : 1 ≤ p) (r : ℕ) (hr : 1 ≤ r)
    (x : ℤ) (hx1 : 1 ≤ x) (hxr : x ≤ (r : ℤ)) :
    (1 / 2 : ℝ) ≤ Cconst p * (r : ℝ) ^ (4 * p) * h r x := by
  have hC := Cconst_ge p hp
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hx1R : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx1
  have hxrR : (x : ℝ) ≤ (r : ℝ) := by exact_mod_cast hxr
  have hpos : 0 < ((x : ℝ) + (r : ℝ) + 1) ^ 2 := by positivity
  have hbound : (1 / 9 : ℝ) ≤ (r : ℝ) ^ (4 * p) * h r x := by
    unfold h
    rw [mul_one_div, le_div_iff₀ hpos]
    have hle1 : (x : ℝ) + (r : ℝ) + 1 ≤ 3 * (r : ℝ) := by linarith
    have hle2 : ((x : ℝ) + (r : ℝ) + 1) ^ 2 ≤ 9 * (r : ℝ) ^ 2 := by nlinarith
    have hpow : (r : ℝ) ^ 2 ≤ (r : ℝ) ^ (4 * p) := by
      apply pow_le_pow_right₀ hr1
      omega
    nlinarith
  have hmul : (729 / 4 : ℝ) * (1 / 9) ≤ Cconst p * ((r : ℝ) ^ (4 * p) * h r x) :=
    mul_le_mul hC hbound (by norm_num) (by linarith)
  nlinarith [hmul]

private theorem A_M_zero_le (r : ℕ) (N : ℕ) (x : ℤ) (hx : 1 ≤ x) :
    A (fun y => M 0 (r : ℤ) N y) x ≤ ENNReal.ofReal (Af x) := by
  have h := A_le_ofReal (u := fun y => M 0 (r : ℤ) N y) (g := f) (x := x)
    (M_zero_le_f (r : ℤ) N (by omega))
    (M_zero_le_f (r : ℤ) N (by omega))
    (M_zero_le_f (r : ℤ) N (by omega))
    (f_nonneg (by omega)) (f_nonneg (by omega)) (f_nonneg (by omega))
  have hrew : (f (x - 1) + f x + f (x + 1)) / 3 = Af x := rfl
  simpa [hrew] using h

private theorem A_M_le_two_h (p : ℕ) (_hp : 1 ≤ p)
    (ih : ∀ q < p, 1 ≤ q → ∀ (N : ℕ) (r : ℕ), 1 ≤ r → ∀ x : ℤ,
      M q (r : ℤ) N x ≤ ENNReal.ofReal (Cconst q * (r : ℝ) ^ (4 * q) * h r x))
    (j : ℕ) (hj1 : 1 ≤ j) (hjp : j < p) (N r : ℕ) (hr : 1 ≤ r) (x : ℤ) (hx : 1 ≤ x) :
    A (fun y => M j (r : ℤ) N y) x ≤
      ENNReal.ofReal (2 * Cconst j * (r : ℝ) ^ (4 * j) * h r x) := by
  have hCj : 0 < Cconst j := Cconst_pos j hj1
  have hfac : 0 ≤ Cconst j * (r : ℝ) ^ (4 * j) := mul_nonneg (le_of_lt hCj) (by positivity)
  have hle : A (fun y => M j (r : ℤ) N y) x ≤
      ENNReal.ofReal (Cconst j * (r : ℝ) ^ (4 * j) * Ah r x) := by
    have hAle := A_le_ofReal (u := fun y => M j (r : ℤ) N y)
      (g := fun y => Cconst j * (r : ℝ) ^ (4 * j) * h r y) (x := x)
      (ih j hjp hj1 N r hr (x - 1))
      (ih j hjp hj1 N r hr x)
      (ih j hjp hj1 N r hr (x + 1))
      (mul_nonneg hfac (h_nonneg r (x - 1)))
      (mul_nonneg hfac (h_nonneg r x))
      (mul_nonneg hfac (h_nonneg r (x + 1)))
    have hrew : (Cconst j * (r : ℝ) ^ (4 * j) * h r (x - 1) +
        Cconst j * (r : ℝ) ^ (4 * j) * h r x +
        Cconst j * (r : ℝ) ^ (4 * j) * h r (x + 1)) / 3 =
        Cconst j * (r : ℝ) ^ (4 * j) * Ah r x := by
      unfold Ah
      ring
    simpa [hrew] using hAle
  have hAh := Ah_le_two_h r hr hx
  calc A (fun y => M j (r : ℤ) N y) x
      ≤ ENNReal.ofReal (Cconst j * (r : ℝ) ^ (4 * j) * Ah r x) := hle
    _ ≤ ENNReal.ofReal (2 * Cconst j * (r : ℝ) ^ (4 * j) * h r x) := by
        apply ENNReal.ofReal_le_ofReal
        have hmul := mul_le_mul_of_nonneg_left hAh hfac
        nlinarith

private theorem sum_range_split (f : ℕ → ℝ≥0∞) (p : ℕ) (hp : 1 ≤ p) :
    ∑ j ∈ Finset.range (p + 1), f j =
      f 0 + (∑ k ∈ Finset.range (p - 1), f (k + 1)) + f p := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  rw [add_comm (∑ k ∈ Finset.range n, f (k + 1)) (f 0)]

private theorem bound_total (p : ℕ) (hp : 1 ≤ p) (r : ℕ) (hr : 1 ≤ r)
    (x : ℤ) (hx : 1 ≤ x) :
    81 * (r : ℝ) ^ (4 * p) * (h r x) ^ 2 +
    Af x * (Cconst p * (r : ℝ) ^ (4 * p) * h r x) +
    (∑ k ∈ Finset.range (p - 1),
      2 * (Nat.choose p (k + 1) : ℝ) * Cconst (k + 1) * Cconst (p - 1 - k) *
        (r : ℝ) ^ (4 * p) * (h r x) ^ 2) +
    Cconst p * (r : ℝ) ^ (4 * p) * Ah r x * f x ≤
    2 * Cconst p * (r : ℝ) ^ (4 * p) * h r x := by
  have hCrel := Cconst_rel p hp
  have hbar := barrier r hr hx
  have hsumfac : (∑ k ∈ Finset.range (p - 1),
      2 * (Nat.choose p (k + 1) : ℝ) * Cconst (k + 1) * Cconst (p - 1 - k) *
        (r : ℝ) ^ (4 * p) * (h r x) ^ 2) =
      2 * (∑ k ∈ Finset.range (p - 1),
        (Nat.choose p (k + 1) : ℝ) * Cconst (k + 1) * Cconst (p - 1 - k)) *
        (r : ℝ) ^ (4 * p) * (h r x) ^ 2 := by
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hsumfac]
  have hrearr : 81 * (r : ℝ) ^ (4 * p) * (h r x) ^ 2 +
      Af x * (Cconst p * (r : ℝ) ^ (4 * p) * h r x) +
      2 * (∑ k ∈ Finset.range (p - 1),
        (Nat.choose p (k + 1) : ℝ) * Cconst (k + 1) * Cconst (p - 1 - k)) *
        (r : ℝ) ^ (4 * p) * (h r x) ^ 2 +
      Cconst p * (r : ℝ) ^ (4 * p) * Ah r x * f x =
      (81 + 2 * (∑ k ∈ Finset.range (p - 1),
        (Nat.choose p (k + 1) : ℝ) * Cconst (k + 1) * Cconst (p - 1 - k))) *
        (r : ℝ) ^ (4 * p) * (h r x) ^ 2 +
      Af x * (Cconst p * (r : ℝ) ^ (4 * p) * h r x) +
      Cconst p * (r : ℝ) ^ (4 * p) * Ah r x * f x := by ring
  rw [hrearr, hCrel]
  have hH : (4 / 9) * Cconst p * (r : ℝ) ^ (4 * p) * (h r x) ^ 2 +
      Af x * (Cconst p * (r : ℝ) ^ (4 * p) * h r x) +
      Cconst p * (r : ℝ) ^ (4 * p) * Ah r x * f x =
      Cconst p * (r : ℝ) ^ (4 * p) * ((4 / 9) * (h r x) ^ 2 + Af x * h r x + f x * Ah r x) := by
    ring
  rw [hH]
  calc Cconst p * (r : ℝ) ^ (4 * p) * ((4 / 9) * (h r x) ^ 2 + Af x * h r x + f x * Ah r x)
      ≤ Cconst p * (r : ℝ) ^ (4 * p) * (2 * h r x) := by
          apply mul_le_mul_of_nonneg_left hbar
          exact mul_nonneg (le_of_lt (Cconst_pos p hp)) (by positivity)
    _ = 2 * Cconst p * (r : ℝ) ^ (4 * p) * h r x := by ring

private theorem M_bound (p : ℕ) :
    ∀ (_hp : 1 ≤ p) (N : ℕ) (r : ℕ), 1 ≤ r → ∀ x : ℤ,
      M p (r : ℤ) N x ≤
        ENNReal.ofReal (Cconst p * (r : ℝ) ^ (4 * p) * h r x) := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
    intro hp N r hr x
    induction N generalizing x with
    | zero =>
      by_cases hx0 : 0 ≤ x
      · by_cases hxeq : x = 0
        · subst hxeq
          rw [M_eq_zero_of_nonpos p (r : ℤ) 0 0 (le_refl 0)]
          exact zero_le
        · have hx1 : 1 ≤ x := by omega
          have hx0' : (0 : ℤ) < x := by omega
          have hM0 : M p (r : ℤ) 0 x = if x ≤ (r : ℤ) then 2⁻¹ else 0 := by
            unfold M
            rw [tsum_eq_single (BinaryTree.nil : IncrementTree)]
            · simp only [allPos_nil, hx0', ite_true, BinaryTree.height, zero_le, weight_nil]
              rw [countLE_nil]
              by_cases hxr : x ≤ (r : ℤ)
              · rw [ite_eq_left hxr, ite_eq_left hxr]
                simp
              · rw [ite_eq_right hxr, ite_eq_right hxr]
                have hp0 : p ≠ 0 := by omega
                simp [hp0]
            · intro T hT
              cases T with
              | nil => exact absurd rfl hT
              | node ε t s =>
                have h : ¬ (BinaryTree.node ε t s).height ≤ 0 := by simp [BinaryTree.height]
                exact ite_eq_right h
          rw [hM0]
          by_cases hxr : x ≤ (r : ℤ)
          · rw [ite_eq_left hxr, half_eq_ofReal]
            exact ENNReal.ofReal_le_ofReal (half_le_C_mul_h p hp r hr x hx1 hxr)
          · rw [ite_eq_right hxr]
            exact zero_le
      · push Not at hx0
        rw [M_eq_zero_of_nonpos p (r : ℤ) 0 x (le_of_lt hx0)]
        exact zero_le
    | succ N ihN =>
      by_cases hx0 : 0 ≤ x
      · by_cases hxeq : x = 0
        · subst hxeq
          rw [M_eq_zero_of_nonpos p (r : ℤ) (N + 1) 0 (le_refl 0)]
          exact zero_le
        · have hx1 : 1 ≤ x := by omega
          have hx0' : (0 : ℤ) < x := by omega
          have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
          have hx1R : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx1
          have hCpos : 0 < Cconst p := Cconst_pos p hp
          have hrp : 0 ≤ (r : ℝ) ^ (4 * p) := by positivity
          have hhx : 0 ≤ h r x := h_nonneg r x
          have hnil : (if (0 : ℤ) < x then (if x ≤ (r : ℤ) then (1 : ℝ≥0∞) else 0) ^ p else 0) ≤
              ENNReal.ofReal (81 * (r : ℝ) ^ (4 * p) * (h r x) ^ 2) := by
            rw [ite_eq_left hx0']
            by_cases hxr : x ≤ (r : ℤ)
            · rw [ite_eq_left hxr, one_pow, ← ENNReal.ofReal_one]
              apply ENNReal.ofReal_le_ofReal
              have hxrR : (x : ℝ) ≤ (r : ℝ) := by exact_mod_cast hxr
              have hpos : 0 < ((x : ℝ) + (r : ℝ) + 1) ^ 2 := by positivity
              have hle1 : (x : ℝ) + (r : ℝ) + 1 ≤ 3 * (r : ℝ) := by linarith
              have hle2 : ((x : ℝ) + (r : ℝ) + 1) ^ 4 ≤ 81 * (r : ℝ) ^ 4 := by
                have hsq : ((x : ℝ) + (r : ℝ) + 1) ^ 2 ≤ 9 * (r : ℝ) ^ 2 := by nlinarith
                have hsq' : (9 * (r : ℝ) ^ 2) ^ 2 = 81 * (r : ℝ) ^ 4 := by ring
                nlinarith [sq_nonneg (((x : ℝ) + (r : ℝ) + 1) ^ 2), sq_nonneg (9 * (r : ℝ) ^ 2)]
              have hpow : (r : ℝ) ^ 4 ≤ (r : ℝ) ^ (4 * p) := by
                apply pow_le_pow_right₀ hr1
                omega
              have hh_eq : h r x = 1 / ((x : ℝ) + (r : ℝ) + 1) ^ 2 := rfl
              rw [hh_eq]
              have hden : (0 : ℝ) < ((x : ℝ) + (r : ℝ) + 1) ^ 4 := by positivity
              have h1 : ((x : ℝ) + (r : ℝ) + 1) ^ 4 ≤ 81 * (r : ℝ) ^ (4 * p) := by
                have hsq : ((x : ℝ) + (r : ℝ) + 1) ^ 2 ≤ 9 * (r : ℝ) ^ 2 := by nlinarith
                have hpow : (r : ℝ) ^ 2 ≤ (r : ℝ) ^ (4 * p) := by
                  apply pow_le_pow_right₀ hr1
                  omega
                calc ((x : ℝ) + (r : ℝ) + 1) ^ 4 = (((x : ℝ) + (r : ℝ) + 1) ^ 2) ^ 2 := by ring
                  _ ≤ (9 * (r : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hsq 2
                  _ = 81 * (r : ℝ) ^ 4 := by ring
                  _ ≤ 81 * (r : ℝ) ^ (4 * p) := by nlinarith
              have hpow4 :
                  (((x : ℝ) + (r : ℝ) + 1) ^ 2) ^ 2 = ((x : ℝ) + (r : ℝ) + 1) ^ 4 := by ring
              rw [div_pow, one_pow, hpow4, mul_one_div]
              rw [le_div_iff₀ hden]
              linarith
            · rw [ite_eq_right hxr, zero_pow (by omega : p ≠ 0)]
              exact zero_le
          have h0_bound : (Nat.choose p 0 : ℝ≥0∞) * A (fun y => M 0 (r : ℤ) N y) x *
              M p (r : ℤ) N x ≤
              ENNReal.ofReal (Af x * (Cconst p * (r : ℝ) ^ (4 * p) * h r x)) := by
            simp only [Nat.choose_zero_right, Nat.cast_one, one_mul]
            have hAle := A_M_zero_le r N x hx1
            have hMle := ihN x
            have hAf := Af_nonneg (by omega)
            calc A (fun y => M 0 (r : ℤ) N y) x * M p (r : ℤ) N x
                ≤ ENNReal.ofReal (Af x) *
                    ENNReal.ofReal (Cconst p * (r : ℝ) ^ (4 * p) * h r x) := by
                    gcongr
              _ = ENNReal.ofReal (Af x * (Cconst p * (r : ℝ) ^ (4 * p) * h r x)) := by
                    rw [← ENNReal.ofReal_mul hAf]
          have hp_bound : (Nat.choose p p : ℝ≥0∞) * A (fun y => M p (r : ℤ) N y) x *
              M 0 (r : ℤ) N x ≤
              ENNReal.ofReal (Cconst p * (r : ℝ) ^ (4 * p) * Ah r x * f x) := by
            simp only [Nat.choose_self, Nat.cast_one, one_mul]
            have hA_Mp : A (fun y => M p (r : ℤ) N y) x ≤
                ENNReal.ofReal (Cconst p * (r : ℝ) ^ (4 * p) * Ah r x) := by
              have hAle := A_le_ofReal (u := fun y => M p (r : ℤ) N y)
                (g := fun y => Cconst p * (r : ℝ) ^ (4 * p) * h r y) (x := x)
                (ihN (x - 1)) (ihN x) (ihN (x + 1))
                (mul_nonneg (mul_nonneg (le_of_lt hCpos) hrp) (h_nonneg r (x - 1)))
                (mul_nonneg (mul_nonneg (le_of_lt hCpos) hrp) (h_nonneg r x))
                (mul_nonneg (mul_nonneg (le_of_lt hCpos) hrp) (h_nonneg r (x + 1)))
              have hrew : (Cconst p * (r : ℝ) ^ (4 * p) * h r (x - 1) +
                  Cconst p * (r : ℝ) ^ (4 * p) * h r x +
                  Cconst p * (r : ℝ) ^ (4 * p) * h r (x + 1)) / 3 =
                  Cconst p * (r : ℝ) ^ (4 * p) * Ah r x := by
                unfold Ah
                ring
              simpa [hrew] using hAle
            have hM0le := M_zero_le_f (r : ℤ) N (by omega)
            have hf := f_nonneg (by omega)
            calc A (fun y => M p (r : ℤ) N y) x * M 0 (r : ℤ) N x
                ≤ ENNReal.ofReal (Cconst p * (r : ℝ) ^ (4 * p) * Ah r x) *
                    ENNReal.ofReal (f x) := by gcongr
              _ = ENNReal.ofReal (Cconst p * (r : ℝ) ^ (4 * p) * Ah r x * f x) := by
                    rw [← ENNReal.ofReal_mul (by
                      have hAh := Ah r x
                      have := h_nonneg r (x - 1)
                      have := h_nonneg r x
                      have := h_nonneg r (x + 1)
                      unfold Ah
                      positivity)]
          have hint_bound : ∀ k ∈ Finset.range (p - 1),
              (Nat.choose p (k + 1) : ℝ≥0∞) * A (fun y => M (k + 1) (r : ℤ) N y) x *
                M (p - (k + 1)) (r : ℤ) N x ≤
              ENNReal.ofReal (2 * (Nat.choose p (k + 1) : ℝ) * Cconst (k + 1) *
                Cconst (p - 1 - k) * (r : ℝ) ^ (4 * p) * (h r x) ^ 2) := by
            intro k hk
            have hklt : k < p - 1 := Finset.mem_range.mp hk
            have hj1 : 1 ≤ k + 1 := by omega
            have hjp : k + 1 < p := by omega
            have hpj1 : 1 ≤ p - (k + 1) := by omega
            have hpjlt : p - (k + 1) < p := by omega
            have hAle := A_M_le_two_h p hp ih (k + 1) hj1 hjp N r hr x hx1
            have hMle := ih (p - (k + 1)) hpjlt hpj1 N r hr x
            have hC1 : 0 < Cconst (k + 1) := Cconst_pos (k + 1) hj1
            have hC2 : 0 < Cconst (p - (k + 1)) := Cconst_pos (p - (k + 1)) hpj1
            have hchoose :
                (Nat.choose p (k + 1) : ℝ≥0∞) =
                  ENNReal.ofReal (Nat.choose p (k + 1) : ℝ) := by
              rw [ENNReal.ofReal_natCast]
            rw [hchoose]
            calc ENNReal.ofReal (Nat.choose p (k + 1) : ℝ) *
                  A (fun y => M (k + 1) (r : ℤ) N y) x * M (p - (k + 1)) (r : ℤ) N x
                ≤ ENNReal.ofReal (Nat.choose p (k + 1) : ℝ) *
                    ENNReal.ofReal (2 * Cconst (k + 1) * (r : ℝ) ^ (4 * (k + 1)) * h r x) *
                    ENNReal.ofReal (Cconst (p - (k + 1)) * (r : ℝ) ^ (4 * (p - (k + 1))) *
                      h r x) := by
                    gcongr
              _ = ENNReal.ofReal (2 * (Nat.choose p (k + 1) : ℝ) * Cconst (k + 1) *
                    Cconst (p - (k + 1)) *
                      ((r : ℝ) ^ (4 * (k + 1)) * (r : ℝ) ^ (4 * (p - (k + 1)))) *
                    ((h r x) * h r x)) := by
                    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
                    congr 1
                    ring
              _ = ENNReal.ofReal (2 * (Nat.choose p (k + 1) : ℝ) * Cconst (k + 1) *
                    Cconst (p - 1 - k) * (r : ℝ) ^ (4 * p) * (h r x) ^ 2) := by
                    congr 1
                    have hsub : p - (k + 1) = p - 1 - k := by omega
                    have hpow : (r : ℝ) ^ (4 * (k + 1)) * (r : ℝ) ^ (4 * (p - (k + 1))) =
                        (r : ℝ) ^ (4 * p) := by
                      rw [← pow_add]
                      congr 1
                      omega
                    rw [hpow, hsub]
                    ring
          have hsplit := sum_range_split
            (fun j => (Nat.choose p j : ℝ≥0∞) * A (fun y => M j (r : ℤ) N y) x *
              M (p - j) (r : ℤ) N x)
            p hp
          have hstep : 2 * M p (r : ℤ) (N + 1) x ≤
              2 * ENNReal.ofReal (Cconst p * (r : ℝ) ^ (4 * p) * h r x) := by
            rw [M_two_succ p (r : ℤ) N x, hsplit]
            simp only [Nat.sub_zero, Nat.sub_self]
            let t_nil : ℝ := 81 * (r : ℝ) ^ (4 * p) * (h r x) ^ 2
            let t0 : ℝ := Af x * (Cconst p * (r : ℝ) ^ (4 * p) * h r x)
            let tk : ℕ → ℝ := fun k => 2 * (Nat.choose p (k + 1) : ℝ) * Cconst (k + 1) *
              Cconst (p - 1 - k) * (r : ℝ) ^ (4 * p) * (h r x) ^ 2
            let tp : ℝ := Cconst p * (r : ℝ) ^ (4 * p) * Ah r x * f x
            have htn_nonneg : 0 ≤ t_nil := by dsimp [t_nil]; positivity
            have ht0_nonneg : 0 ≤ t0 := by
              dsimp [t0]
              have hAf := Af_nonneg (by omega)
              positivity
            have htp_nonneg : 0 ≤ tp := by
              dsimp [tp]
              have hAh : 0 ≤ Ah r x := by
                unfold Ah
                have := h_nonneg r (x - 1)
                have := h_nonneg r x
                have := h_nonneg r (x + 1)
                positivity
              have hf := f_nonneg (by omega)
              positivity
            have htk_nonneg : ∀ k ∈ Finset.range (p - 1), 0 ≤ tk k := by
              intro k hk
              have hklt : k < p - 1 := Finset.mem_range.mp hk
              have hC1 : 0 < Cconst (k + 1) := Cconst_pos (k + 1) (by omega)
              have hC2 : 0 < Cconst (p - 1 - k) := Cconst_pos (p - 1 - k) (by omega)
              have := h_nonneg r x
              dsimp [tk]
              positivity
            have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range (p - 1), tk k :=
              Finset.sum_nonneg htk_nonneg
            have hsum_ofReal : (∑ k ∈ Finset.range (p - 1), ENNReal.ofReal (tk k)) =
                ENNReal.ofReal (∑ k ∈ Finset.range (p - 1), tk k) :=
              (ENNReal.ofReal_sum_of_nonneg htk_nonneg).symm
            have hsum_bound : (∑ k ∈ Finset.range (p - 1),
                (Nat.choose p (k + 1) : ℝ≥0∞) * A (fun y => M (k + 1) (r : ℤ) N y) x *
                  M (p - (k + 1)) (r : ℤ) N x) ≤
                ENNReal.ofReal (∑ k ∈ Finset.range (p - 1), tk k) := by
              rw [← hsum_ofReal]
              apply Finset.sum_le_sum
              intro k hk
              exact hint_bound k hk
            have hnil' : (if (0 : ℤ) < x then (if x ≤ (r : ℤ) then (1 : ℝ≥0∞) else 0) ^ p else 0) ≤
                ENNReal.ofReal t_nil := by simpa [t_nil] using hnil
            have h0' : (Nat.choose p 0 : ℝ≥0∞) * A (fun y => M 0 (r : ℤ) N y) x *
                M p (r : ℤ) N x ≤ ENNReal.ofReal t0 := by simpa [t0] using h0_bound
            have hp' : (Nat.choose p p : ℝ≥0∞) * A (fun y => M p (r : ℤ) N y) x *
                M 0 (r : ℤ) N x ≤ ENNReal.ofReal tp := by simpa [tp] using hp_bound
            calc (if (0 : ℤ) < x then (if x ≤ (r : ℤ) then (1 : ℝ≥0∞) else 0) ^ p else 0) +
                  (((Nat.choose p 0 : ℝ≥0∞) * A (fun y => M 0 (r : ℤ) N y) x *
                      M p (r : ℤ) N x) +
                    (∑ k ∈ Finset.range (p - 1),
                        (Nat.choose p (k + 1) : ℝ≥0∞) * A (fun y => M (k + 1) (r : ℤ) N y) x *
                          M (p - (k + 1)) (r : ℤ) N x) +
                      (Nat.choose p p : ℝ≥0∞) * A (fun y => M p (r : ℤ) N y) x *
                        M 0 (r : ℤ) N x)
                ≤ ENNReal.ofReal t_nil +
                    ((ENNReal.ofReal t0 + ENNReal.ofReal (∑ k ∈ Finset.range (p - 1), tk k)) +
                      ENNReal.ofReal tp) := by
                    gcongr
              _ = ENNReal.ofReal (t_nil + ((t0 + ∑ k ∈ Finset.range (p - 1), tk k) + tp)) := by
                    rw [← ENNReal.ofReal_add ht0_nonneg hsum_nonneg,
                      ← ENNReal.ofReal_add (add_nonneg ht0_nonneg hsum_nonneg) htp_nonneg,
                      ← ENNReal.ofReal_add htn_nonneg
                        (add_nonneg (add_nonneg ht0_nonneg hsum_nonneg) htp_nonneg)]
              _ ≤ ENNReal.ofReal (2 * Cconst p * (r : ℝ) ^ (4 * p) * h r x) := by
                    apply ENNReal.ofReal_le_ofReal
                    have htotal := bound_total p hp r hr x hx1
                    have hrearr : t_nil + ((t0 + ∑ k ∈ Finset.range (p - 1), tk k) + tp) =
                        t_nil + t0 + (∑ k ∈ Finset.range (p - 1), tk k) + tp := by ring
                    rw [hrearr]
                    exact htotal
              _ = 2 * ENNReal.ofReal (Cconst p * (r : ℝ) ^ (4 * p) * h r x) := by
                    rw [show 2 * Cconst p * (r : ℝ) ^ (4 * p) * h r x =
                        2 * (Cconst p * (r : ℝ) ^ (4 * p) * h r x) by ring]
                    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
                    norm_num
          exact (ENNReal.mul_le_mul_iff_right (a := (2 : ℝ≥0∞)) (by norm_num)
            (by norm_num)).mp hstep

      · push Not at hx0
        rw [M_eq_zero_of_nonpos p (r : ℤ) (N + 1) x (le_of_lt hx0)]
        exact zero_le

private theorem M_tsum_eq (p : ℕ) (r : ℤ) (x : ℤ) :
    ∑' T : IncrementTree,
      (if T.AllPos x then T.weight * (T.countLE x r : ℝ≥0∞) ^ p else 0) =
    ⨆ N : ℕ, M p r N x := by
  rw [tsum_eq_iSup_htrunc]
  rfl

/-- A uniform `p`-th moment bound for trees with root label `x`: summed over the trees whose labels
are all positive, the weight times the `p`-th power of the number of vertices with label at most `r`
is at most `C * r ^ (4 * p) / (x + r + 1) ^ 2`. -/
theorem exists_tsum_weight_mul_countLE_pow_le (p : ℕ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, 1 ≤ r → ∀ x : ℕ,
      ∑' T : IncrementTree, (if T.AllPos x then T.weight * (T.countLE x r : ℝ≥0∞) ^ p else 0) ≤
        ENNReal.ofReal (C * r ^ (4 * p) / (x + r + 1) ^ 2) := by
  refine ⟨Cconst p, Cconst_pos p hp, ?_⟩
  intro r hr x
  rw [M_tsum_eq p (r : ℤ) (x : ℤ)]
  apply iSup_le
  intro N
  have hm := M_bound p hp N r hr (x : ℤ)
  refine hm.trans (le_of_eq ?_)
  congr 1
  unfold h
  push_cast
  rw [mul_one_div]

private theorem countP_map_eq {α β : Type*} (f : α → β) (s : Multiset α) (p : β → Prop)
    [DecidablePred p] :
    (s.map f).countP p = s.countP (fun a => p (f a)) := by
  rw [Multiset.countP_eq_card_filter, Multiset.countP_eq_card_filter, Multiset.filter_map,
    Multiset.card_map]
  rfl

private theorem countP_mono {α : Type*} (s : Multiset α) {p q : α → Prop}
    [DecidablePred p] [DecidablePred q] (h : ∀ a ∈ s, p a → q a) :
    s.countP p ≤ s.countP q := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.countP_cons, Multiset.countP_cons]
    by_cases hp : p a
    · have hq := h a (Multiset.mem_cons_self _ _) hp
      simp only [hp, hq, ite_true]
      exact Nat.succ_le_succ (ih fun b hb => h b (Multiset.mem_cons_of_mem hb))
    · rw [ite_eq_right hp]
      exact (ih fun b hb => h b (Multiset.mem_cons_of_mem hb)).trans (Nat.le_add_right _ _)

private noncomputable def minLabel (T : IncrementTree) : ℤ :=
  let hne : (T.vertexLabels 0).toFinset.Nonempty :=
    ⟨0, by simp [T.self_mem_vertexLabels 0]⟩
  (T.vertexLabels 0).toFinset.min' hne

private theorem minLabel_le (T : IncrementTree) (y : ℤ) (hy : y ∈ T.vertexLabels 0) :
    minLabel T ≤ y := by
  unfold minLabel
  apply Finset.min'_le
  simpa using hy

private theorem minLabel_mem (T : IncrementTree) : minLabel T ∈ T.vertexLabels 0 := by
  unfold minLabel
  have hne : (T.vertexLabels 0).toFinset.Nonempty :=
    ⟨0, by simp [T.self_mem_vertexLabels 0]⟩
  have hmem := Finset.min'_mem (T.vertexLabels 0).toFinset hne
  simpa using hmem

private theorem minLabel_nonpos (T : IncrementTree) : minLabel T ≤ 0 := by
  have h := minLabel_le T 0 (T.self_mem_vertexLabels 0)
  simpa using h

private noncomputable def binIndex (r : ℕ) (T : IncrementTree) : ℕ :=
  (-(minLabel T)).toNat / r

private theorem binIndex_bounds (r : ℕ) (hr : 1 ≤ r) (T : IncrementTree) :
    (binIndex r T : ℤ) * (r : ℤ) ≤ -minLabel T ∧
      -minLabel T < ((binIndex r T : ℤ) + 1) * (r : ℤ) := by
  unfold binIndex
  let D := (-(minLabel T)).toNat
  have hD : (D : ℤ) = -minLabel T := by
    dsimp [D]
    exact Int.toNat_of_nonneg (by have := minLabel_nonpos T; omega)
  show ((D / r : ℕ) : ℤ) * (r : ℤ) ≤ -minLabel T ∧
      -minLabel T < (((D / r : ℕ) : ℤ) + 1) * (r : ℤ)
  rw [← hD]
  constructor
  · exact_mod_cast (Nat.div_mul_le_self D r)
  · have hmod := Nat.mod_lt D (by omega : 0 < r)
    have hdm := Nat.div_add_mod D r
    have h2 : D < (D / r + 1) * r := by nlinarith
    exact_mod_cast h2

private theorem bin_allPos (r : ℕ) (hr : 1 ≤ r) (T : IncrementTree) :
    T.AllPos (((binIndex r T : ℤ) + 1) * (r : ℤ)) := by
  rw [allPos_iff]
  intro z hz
  have hz' := minLabel_le T z hz
  have hbounds := binIndex_bounds r hr T
  have hpos : 0 < minLabel T + ((binIndex r T : ℤ) + 1) * (r : ℤ) := by
    have := hbounds.2; omega
  linarith

private theorem countNearMin_le_countLE (r : ℕ) (hr : 1 ≤ r) (T : IncrementTree) :
    T.countNearMin r ≤ T.countLE (((binIndex r T : ℤ) + 1) * (r : ℤ)) (2 * (r : ℤ)) := by
  unfold countNearMin countLE
  have hmap : T.vertexLabels (((binIndex r T : ℤ) + 1) * (r : ℤ)) =
      (T.vertexLabels 0).map (· + (((binIndex r T : ℤ) + 1) * (r : ℤ))) := by
    simpa using vertexLabels_add T 0 (((binIndex r T : ℤ) + 1) * (r : ℤ))
  rw [hmap, countP_map_eq]
  apply countP_mono
  intro y _ hy
  have hmin := hy (minLabel T) (minLabel_mem T)
  have hbounds := binIndex_bounds r hr T
  have he : ((binIndex r T : ℤ) + 1) * (r : ℤ) = (binIndex r T : ℤ) * (r : ℤ) + (r : ℤ) := by ring
  omega

private theorem one_div_mul_succ_diff (j : ℕ) :
    (1 : ℝ) / (((j : ℝ) + 1) * ((j : ℝ) + 2)) =
      1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2) := by
  have h1 : (j : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (j : ℝ) + 2 ≠ 0 := by positivity
  field_simp [h1, h2]
  ring

private theorem hasSum_one_div_mul_succ :
    HasSum (fun j : ℕ => (1 : ℝ) / (((j : ℝ) + 1) * ((j : ℝ) + 2))) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg
    (f := fun j : ℕ => (1 : ℝ) / (((j : ℝ) + 1) * ((j : ℝ) + 2))) (by intro j; positivity) 1]
  have htel : ∀ N : ℕ, ∑ j ∈ Finset.range N, (1 : ℝ) / (((j : ℝ) + 1) * ((j : ℝ) + 2)) =
      1 - 1 / ((N : ℝ) + 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, one_div_mul_succ_diff N]
      push_cast
      have h1n : (N : ℝ) + 1 ≠ 0 := by positivity
      have h2n : (N : ℝ) + 2 ≠ 0 := by positivity
      field_simp [h1n, h2n]
      ring
  have htend : Tendsto (fun N : ℕ => 1 - 1 / ((N : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
  rw [sub_zero] at htend
  refine htend.congr' ?_
  filter_upwards with N
  exact (htel N).symm

private theorem tsum_ofReal_one_div_mul_succ :
    ∑' j : ℕ, ENNReal.ofReal ((1 : ℝ) / (((j : ℝ) + 1) * ((j : ℝ) + 2))) = 1 := by
  have hf : ∀ j : ℕ, 0 ≤ (1 : ℝ) / (((j : ℝ) + 1) * ((j : ℝ) + 2)) := by intro j; positivity
  have hsum := hasSum_one_div_mul_succ
  have hsumm : Summable (fun j : ℕ => (1 : ℝ) / (((j : ℝ) + 1) * ((j : ℝ) + 2))) := hsum.summable
  rw [← ENNReal.ofReal_tsum_of_nonneg hf hsumm, hsum.tsum_eq, ENNReal.ofReal_one]

/-- A uniform `p`-th moment bound for the number of vertices within `r` of the minimum. -/
theorem exists_tsum_weight_mul_countNearMin_pow_le (p : ℕ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, 1 ≤ r →
      ∑' T : IncrementTree, T.weight * (T.countNearMin r : ℝ≥0∞) ^ p ≤
        ENNReal.ofReal (C * r ^ (4 * p - 2)) := by
  obtain ⟨C, hCpos, hCbound⟩ := exists_tsum_weight_mul_countLE_pow_le p hp
  refine ⟨C * 2 ^ (4 * p + 1), by positivity, ?_⟩
  intro r hr
  rw [← ENNReal.tsum_fiberwise
    (f := fun T : IncrementTree => T.weight * (T.countNearMin r : ℝ≥0∞) ^ p)
    (g := binIndex r)]
  have hstep : ∑' j : ℕ, ∑' T : binIndex r ⁻¹' {j},
      (T : IncrementTree).weight * ((T : IncrementTree).countNearMin r : ℝ≥0∞) ^ p ≤
      ∑' j : ℕ, ENNReal.ofReal (C * (2 * (r : ℝ)) ^ (4 * p) /
        ((((j : ℝ) + 1) * (r : ℝ)) + (2 * (r : ℝ)) + 1) ^ 2) := by
    apply ENNReal.tsum_le_tsum
    intro j
    let c : ℤ := ((j : ℤ) + 1) * (r : ℤ)
    have hc_eq : c = (((j + 1) * r : ℕ) : ℤ) := by simp [c]
    have hfiber : ∑' T : binIndex r ⁻¹' {j},
        (T : IncrementTree).weight * ((T : IncrementTree).countNearMin r : ℝ≥0∞) ^ p ≤
        ENNReal.ofReal (C * (2 * (r : ℝ)) ^ (4 * p) /
          ((((j : ℝ) + 1) * (r : ℝ)) + (2 * (r : ℝ)) + 1) ^ 2) := by
      calc ∑' T : binIndex r ⁻¹' {j},
          (T : IncrementTree).weight * ((T : IncrementTree).countNearMin r : ℝ≥0∞) ^ p
          ≤ ∑' T : binIndex r ⁻¹' {j},
              (if (T : IncrementTree).AllPos c then
                (T : IncrementTree).weight *
                  ((T : IncrementTree).countLE c (2 * (r : ℤ)) : ℝ≥0∞) ^ p else 0) := by
              apply ENNReal.tsum_le_tsum
              intro T
              have hj : binIndex r (T : IncrementTree) = j := T.2
              have hposT : (T : IncrementTree).AllPos c := by
                have h := bin_allPos r hr (T : IncrementTree)
                rwa [hj] at h
              have hcount := countNearMin_le_countLE r hr (T : IncrementTree)
              rw [hj] at hcount
              rw [ite_eq_left hposT]
              gcongr
        _ ≤ ∑' T : IncrementTree,
              (if T.AllPos c then T.weight * (T.countLE c (2 * (r : ℤ)) : ℝ≥0∞) ^ p else 0) := by
              rw [tsum_subtype (binIndex r ⁻¹' {j})
                (fun T : IncrementTree => if T.AllPos c then
                  T.weight * (T.countLE c (2 * (r : ℤ)) : ℝ≥0∞) ^ p else 0)]
              apply ENNReal.tsum_le_tsum
              intro T
              by_cases h : T ∈ (binIndex r ⁻¹' {j} : Set IncrementTree)
              · have hj : binIndex r T = j := h
                have hposT : T.AllPos c := by
                  have h' := bin_allPos r hr T
                  rwa [hj] at h'
                simp [h, hposT]
              · simp [h]
        _ ≤ ENNReal.ofReal (C * (2 * (r : ℝ)) ^ (4 * p) /
              ((((j : ℝ) + 1) * (r : ℝ)) + (2 * (r : ℝ)) + 1) ^ 2) := by
              have h2r : (((2 * r : ℕ) : ℤ)) = 2 * (r : ℤ) := by push_cast; ring
              have h2rR : ((2 * r : ℕ) : ℝ) = 2 * (r : ℝ) := by push_cast; ring
              have hjrR : ((((j + 1) * r : ℕ) : ℝ)) = ((j : ℝ) + 1) * (r : ℝ) := by
                push_cast; ring
              have h := hCbound (2 * r) (by omega) ((j + 1) * r)
              rwa [← hc_eq, h2r, h2rR, hjrR] at h
    exact hfiber
  have houter : ∑' j : ℕ, ENNReal.ofReal (C * (2 * (r : ℝ)) ^ (4 * p) /
        ((((j : ℝ) + 1) * (r : ℝ)) + (2 * (r : ℝ)) + 1) ^ 2) ≤
      ENNReal.ofReal (C * 2 ^ (4 * p + 1) * (r : ℝ) ^ (4 * p - 2)) := by
    calc ∑' j : ℕ, ENNReal.ofReal (C * (2 * (r : ℝ)) ^ (4 * p) /
          ((((j : ℝ) + 1) * (r : ℝ)) + (2 * (r : ℝ)) + 1) ^ 2)
        ≤ ∑' j : ℕ, ENNReal.ofReal (C * 2 ^ (4 * p + 1) * (r : ℝ) ^ (4 * p - 2) /
            (((j : ℝ) + 1) * ((j : ℝ) + 2))) := by
            apply ENNReal.tsum_le_tsum
            intro j
            apply ENNReal.ofReal_le_ofReal
            let D : ℝ := (((j : ℝ) + 1) * (r : ℝ)) + (2 * (r : ℝ)) + 1
            have hDpos : 0 < D := by dsimp [D]; positivity
            have hjrpos : 0 < ((j : ℝ) + 1) * (r : ℝ) := by positivity
            have hK : 0 ≤ C * 2 ^ (4 * p) * (r : ℝ) ^ (4 * p - 2) := by positivity
            have hpowr : (r : ℝ) ^ (4 * p) = (r : ℝ) ^ (4 * p - 2) * (r : ℝ) ^ 2 := by
              rw [← pow_add]
              congr 1
              omega
            have hfac : C * (2 * (r : ℝ)) ^ (4 * p) / D ^ 2 =
                (C * 2 ^ (4 * p) * (r : ℝ) ^ (4 * p - 2)) * ((r : ℝ) ^ 2 / D ^ 2) := by
              rw [mul_pow, hpowr]
              ring
            have h1 : (r : ℝ) ^ 2 / D ^ 2 ≤ 2 / (((j : ℝ) + 1) * ((j : ℝ) + 2)) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              have hD_ge : ((j : ℝ) + 1) * (r : ℝ) ≤ D := by
                dsimp [D]; linarith [show (0 : ℝ) ≤ 2 * (r : ℝ) + 1 by positivity]
              have hD2 : ((j : ℝ) + 1) ^ 2 * (r : ℝ) ^ 2 ≤ D ^ 2 := by
                nlinarith [hD_ge, hjrpos]
              nlinarith [hD2, sq_nonneg ((j : ℝ) + 1), sq_nonneg (r : ℝ)]
            rw [hfac]
            calc (C * 2 ^ (4 * p) * (r : ℝ) ^ (4 * p - 2)) * ((r : ℝ) ^ 2 / D ^ 2)
                ≤ (C * 2 ^ (4 * p) * (r : ℝ) ^ (4 * p - 2)) *
                    (2 / (((j : ℝ) + 1) * ((j : ℝ) + 2))) :=
                    mul_le_mul_of_nonneg_left h1 hK
              _ = C * 2 ^ (4 * p + 1) * (r : ℝ) ^ (4 * p - 2) /
                    (((j : ℝ) + 1) * ((j : ℝ) + 2)) := by
                    have h2 : (2 : ℝ) ^ (4 * p + 1) = 2 ^ (4 * p) * 2 := by rw [pow_succ]
                    rw [h2]
                    ring
      _ = ENNReal.ofReal (C * 2 ^ (4 * p + 1) * (r : ℝ) ^ (4 * p - 2)) := by
            let K : ℝ := C * 2 ^ (4 * p + 1) * (r : ℝ) ^ (4 * p - 2)
            have hK : 0 ≤ K := by dsimp [K]; positivity
            have hfun : ∀ j : ℕ, ENNReal.ofReal
                  (C * 2 ^ (4 * p + 1) * (r : ℝ) ^ (4 * p - 2) /
                    (((j : ℝ) + 1) * ((j : ℝ) + 2))) =
                ENNReal.ofReal K * ENNReal.ofReal
                  (1 / (((j : ℝ) + 1) * ((j : ℝ) + 2))) := by
              intro j
              dsimp [K]
              rw [← ENNReal.ofReal_mul hK]
              congr 1
              ring
            simp_rw [hfun]
            rw [ENNReal.tsum_mul_left, tsum_ofReal_one_div_mul_succ, mul_one]
  exact hstep.trans houter

end BrownianMap.IncrementTree

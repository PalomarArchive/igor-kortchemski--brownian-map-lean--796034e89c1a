/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Quadrangulations.FreeTree
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Order.Interval.Finset.Nat

/-!
# One trap

A uniform estimate on the number of vertices whose ancestral line stays inside an interval.
-/

@[expose] public section

open scoped ENNReal

namespace BrownianMap

namespace IncrementTree

/-- The number of vertices whose ancestral line, ends included, has labels in `(-q, q)`, when the
root has label `x`. -/
def trapCount (q : ℕ) : IncrementTree → ℤ → ℕ
  | .nil, x => if |x| < q then 1 else 0
  | .node ε t s, x => if |x| < q then trapCount q t (x + ε) + trapCount q s x else 0

/-- The number of vertices at height `h`. -/
private def levelCount : IncrementTree → ℕ → ℕ
  | .nil, 0 => 1
  | .nil, _ + 1 => 0
  | .node _ _ _, 0 => 1
  | .node _ t s, h + 1 => levelCount t h + levelCount s (h + 1)

/-- The number of vertices at height `h` whose ancestral line has labels in `(-q, q)`, when the root
has label `x`. -/
private def trappedLevelCount (q : ℕ) : IncrementTree → ℕ → ℤ → ℕ
  | .nil, 0, x => if |x| < q then 1 else 0
  | .nil, _ + 1, _ => 0
  | .node _ _ _, 0, x => if |x| < q then 1 else 0
  | .node ε t s, h + 1, x =>
      if |x| < q then trappedLevelCount q t h (x + ε) + trappedLevelCount q s (h + 1) x else 0

@[simp] private theorem levelCount_zero (T : IncrementTree) : levelCount T 0 = 1 := by
  cases T <;> rfl

@[simp] private theorem levelCount_succ_nil (h : ℕ) : levelCount .nil (h + 1) = 0 := rfl

@[simp] private theorem levelCount_succ_node (ε : SignType) (t s : IncrementTree) (h : ℕ) :
    levelCount (.node ε t s) (h + 1) = levelCount t h + levelCount s (h + 1) := rfl

@[simp] private theorem trappedLevelCount_zero (q : ℕ) (T : IncrementTree) (x : ℤ) :
    trappedLevelCount q T 0 x = if |x| < q then 1 else 0 := by
  cases T <;> rfl

@[simp] private theorem trappedLevelCount_succ_nil (q h : ℕ) (x : ℤ) :
    trappedLevelCount q .nil (h + 1) x = 0 := rfl

@[simp] private theorem trappedLevelCount_succ_node (q : ℕ) (ε : SignType) (t s : IncrementTree)
    (h : ℕ) (x : ℤ) :
    trappedLevelCount q (.node ε t s) (h + 1) x =
      if |x| < q then trappedLevelCount q t h (x + ε) + trappedLevelCount q s (h + 1) x
      else 0 := rfl

private theorem trappedLevelCount_le_levelCount (q : ℕ) (T : IncrementTree) (h : ℕ) (x : ℤ) :
    trappedLevelCount q T h x ≤ levelCount T h := by
  induction T generalizing h x with
  | nil =>
      cases h with
      | zero => simp only [trappedLevelCount_zero, levelCount_zero]; split_ifs <;> simp
      | succ h => simp
  | node ε t s iht ihs =>
      cases h with
      | zero => simp only [trappedLevelCount_zero, levelCount_zero]; split_ifs <;> simp
      | succ h =>
          simp only [trappedLevelCount_succ_node, levelCount_succ_node]
          split_ifs
          · exact add_le_add (iht h (x + ε)) (ihs (h + 1) x)
          · exact Nat.zero_le _

private theorem sum_trappedLevelCount_le_trapCount (q : ℕ) (T : IncrementTree) (x : ℤ) (H : ℕ) :
    ∑ h ∈ Finset.range H, trappedLevelCount q T h x ≤ trapCount q T x := by
  induction T generalizing x H with
  | nil =>
      cases H with
      | zero => simp
      | succ H =>
          simp only [Finset.sum_range_succ', trappedLevelCount_zero, trappedLevelCount_succ_nil,
            trapCount]
          split_ifs <;> simp
  | node ε t s iht ihs =>
      cases H with
      | zero => simp
      | succ H =>
          rw [Finset.sum_range_succ']
          simp only [trappedLevelCount_zero, trapCount]
          split_ifs with hx
          · simp only [trappedLevelCount_succ_node, ite_eq_left hx]
            have hsum : ∑ h ∈ Finset.range H,
                (trappedLevelCount q t h (x + ε) + trappedLevelCount q s (h + 1) x) =
                (∑ h ∈ Finset.range H, trappedLevelCount q t h (x + ε)) +
                  ∑ h ∈ Finset.range H, trappedLevelCount q s (h + 1) x :=
              Finset.sum_add_distrib
            rw [hsum]
            have hA : ∑ h ∈ Finset.range H, trappedLevelCount q t h (x + ε) ≤
                trapCount q t (x + ε) := iht (x + ε) H
            have hBraw := ihs x (H + 1)
            rw [Finset.sum_range_succ'] at hBraw
            simp only [trappedLevelCount_zero, ite_eq_left hx] at hBraw
            have hB : 1 + ∑ h ∈ Finset.range H, trappedLevelCount q s (h + 1) x ≤
                trapCount q s x := by
              rw [add_comm]
              exact hBraw
            omega
          · simp only [trappedLevelCount_succ_node, ite_eq_right hx]
            simp

private theorem levelCount_pos_of_le (T : IncrementTree) :
    ∀ {h k : ℕ}, k ≤ h → 0 < levelCount T h → 0 < levelCount T k := by
  induction T with
  | nil =>
      intro h k hk hpos
      cases h with
      | zero =>
          have hk0 : k = 0 := by omega
          subst hk0
          simp
      | succ h => simp at hpos
  | node ε t s iht ihs =>
      intro h k hk hpos
      cases k with
      | zero => simp
      | succ k =>
          cases h with
          | zero => omega
          | succ h =>
              have hk' : k ≤ h := Nat.le_of_succ_le_succ hk
              simp only [levelCount_succ_node] at hpos ⊢
              by_cases ht : 0 < levelCount t h
              · exact Nat.add_pos_left (iht hk' ht) _
              · have htz : levelCount t h = 0 := Nat.eq_zero_of_not_pos ht
                have hs : 0 < levelCount s (h + 1) := by omega
                have hspos : 0 < levelCount s (k + 1) := ihs (Nat.succ_le_succ hk') hs
                exact Nat.lt_of_lt_of_le hspos (Nat.le_add_left _ _)

private noncomputable def incrementTreeEquiv :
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
  have h2 : ∑' x : Unit ⊕ (SignType × IncrementTree × IncrementTree),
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

private noncomputable def W (N : ℕ) : ℝ≥0∞ :=
  ∑' T : IncrementTree, if T.height ≤ N then weight T else 0

private theorem W_zero : W 0 = 2⁻¹ := by
  rw [show W 0 = ∑' T : IncrementTree, (if T.height ≤ 0 then weight T else 0) from rfl]
  rw [tsum_incrementTree]
  have hnil : (if (BinaryTree.nil : IncrementTree).height ≤ 0 then weight BinaryTree.nil else 0) =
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
  have hnil : (if (BinaryTree.nil : IncrementTree).height ≤ N + 1 then weight BinaryTree.nil
      else 0) = 2⁻¹ := by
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
  have step1 : ∀ (_ε : SignType),
      ∑' t : IncrementTree, ∑' s : IncrementTree,
        6⁻¹ * ((if t.height ≤ N then weight t else 0) * (if s.height ≤ N then weight s else 0)) =
      6⁻¹ * (W N * W N) := by
    intro _ε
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

private theorem tsum_weight : ∑' T : IncrementTree, T.weight = 1 := by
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
      _ = 2⁻¹ + ∑' _ : SignType, 6⁻¹ * (S * S) := by
            congr 1
            apply tsum_congr
            intro _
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

private theorem tsum_weight_mul_split (F : IncrementTree → ℝ≥0∞) :
    ∑' T : IncrementTree, T.weight * F T =
      2⁻¹ * F .nil +
        6⁻¹ * ∑' ε : SignType, ∑' t : IncrementTree, ∑' s : IncrementTree,
          t.weight * (s.weight * F (.node ε t s)) := by
  rw [tsum_incrementTree (fun T => T.weight * F T)]
  simp only [weight_nil, weight_node]
  congr 1
  simp_rw [mul_assoc, ENNReal.tsum_mul_left]

private theorem sum_signType_const (a : ℝ≥0∞) :
    ∑ _ : SignType, a = 3 * a := by
  rw [Finset.sum_const]
  have hc : (Finset.univ : Finset SignType).card = 3 := by rw [SignType.univ_eq]; decide
  rw [hc, nsmul_eq_mul]
  norm_num

private theorem tsum_signType_const (a : ℝ≥0∞) :
    ∑' _ : SignType, a = 3 * a := by
  rw [tsum_fintype]
  exact sum_signType_const a

private theorem tsum_node_mul (A B : IncrementTree → ℝ≥0∞) :
    (∑' _ : SignType, ∑' t : IncrementTree, ∑' s : IncrementTree,
      t.weight * (s.weight * (A t * B s))) =
      3 * ((∑' t : IncrementTree, t.weight * A t) *
        (∑' s : IncrementTree, s.weight * B s)) := by
  have hinner : ∀ _ε : SignType,
      ∑' t : IncrementTree, ∑' s : IncrementTree, t.weight * (s.weight * (A t * B s)) =
        (∑' t : IncrementTree, t.weight * A t) * (∑' s : IncrementTree, s.weight * B s) := by
    intro _ε
    calc ∑' t : IncrementTree, ∑' s : IncrementTree, t.weight * (s.weight * (A t * B s))
        = ∑' t : IncrementTree, ∑' s : IncrementTree, (t.weight * A t) * (s.weight * B s) := by
            apply tsum_congr; intro t; apply tsum_congr; intro s; ring
      _ = ∑' t : IncrementTree, (t.weight * A t) * (∑' s : IncrementTree, s.weight * B s) := by
            apply tsum_congr; intro t; rw [ENNReal.tsum_mul_left]
      _ = (∑' t : IncrementTree, t.weight * A t) * (∑' s : IncrementTree, s.weight * B s) := by
            rw [ENNReal.tsum_mul_right]
  calc ∑' _ : SignType, ∑' t : IncrementTree, ∑' s : IncrementTree,
        t.weight * (s.weight * (A t * B s))
      = ∑' _ : SignType, (∑' t : IncrementTree, t.weight * A t) *
          (∑' s : IncrementTree, s.weight * B s) := tsum_congr hinner
    _ = 3 * ((∑' t : IncrementTree, t.weight * A t) *
          (∑' s : IncrementTree, s.weight * B s)) := tsum_signType_const _

private theorem tsum_node_add (A B : IncrementTree → ℝ≥0∞) :
    (∑' _ : SignType, ∑' t : IncrementTree, ∑' s : IncrementTree,
      t.weight * (s.weight * (A t + B s))) =
      3 * ((∑' t : IncrementTree, t.weight * A t) +
        (∑' s : IncrementTree, s.weight * B s)) := by
  have hinner : ∀ _ε : SignType,
      ∑' t : IncrementTree, ∑' s : IncrementTree, t.weight * (s.weight * (A t + B s)) =
        (∑' t : IncrementTree, t.weight * A t) + (∑' s : IncrementTree, s.weight * B s) := by
    intro _ε
    calc ∑' t : IncrementTree, ∑' s : IncrementTree, t.weight * (s.weight * (A t + B s))
        = ∑' t : IncrementTree, ∑' s : IncrementTree,
            ((t.weight * A t) * s.weight + t.weight * (s.weight * B s)) := by
            apply tsum_congr; intro t; apply tsum_congr; intro s; ring
      _ = ∑' t : IncrementTree,
            ((∑' s : IncrementTree, (t.weight * A t) * s.weight) +
              ∑' s : IncrementTree, t.weight * (s.weight * B s)) := by
            apply tsum_congr; intro t; rw [ENNReal.tsum_add]
      _ = ∑' t : IncrementTree,
            ((t.weight * A t) * (∑' s : IncrementTree, s.weight) +
              t.weight * (∑' s : IncrementTree, s.weight * B s)) := by
            apply tsum_congr; intro t
            rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
      _ = ∑' t : IncrementTree,
            ((t.weight * A t) * 1 + t.weight * (∑' s : IncrementTree, s.weight * B s)) := by
            rw [tsum_weight]
      _ = (∑' t : IncrementTree, t.weight * A t) +
            (∑' t : IncrementTree, t.weight) * (∑' s : IncrementTree, s.weight * B s) := by
            rw [ENNReal.tsum_add]
            congr 1
            · simp_rw [mul_one]
            · rw [ENNReal.tsum_mul_right]
      _ = (∑' t : IncrementTree, t.weight * A t) +
            (∑' s : IncrementTree, s.weight * B s) := by
            rw [tsum_weight, one_mul]
  calc ∑' _ : SignType, ∑' t : IncrementTree, ∑' s : IncrementTree,
        t.weight * (s.weight * (A t + B s))
      = ∑' _ : SignType, ((∑' t : IncrementTree, t.weight * A t) +
          (∑' s : IncrementTree, s.weight * B s)) := tsum_congr hinner
    _ = 3 * ((∑' t : IncrementTree, t.weight * A t) +
          (∑' s : IncrementTree, s.weight * B s)) := tsum_signType_const _

/-- The expectation of the number of vertices at height `h`. -/
private noncomputable def EX (h : ℕ) : ℝ≥0∞ :=
  ∑' T : IncrementTree, T.weight * (levelCount T h : ℝ≥0∞)

private theorem tsum_levelCount_succ (h : ℕ) :
    EX (h + 1) = 2⁻¹ * (EX h + EX (h + 1)) := by
  have hnode : ∀ (ε : SignType) (t s : IncrementTree),
      t.weight * (s.weight * (levelCount (.node ε t s) (h + 1) : ℝ≥0∞)) =
        t.weight * (s.weight * ((levelCount t h : ℝ≥0∞) + (levelCount s (h + 1) : ℝ≥0∞))) := by
    intro ε t s
    rw [levelCount_succ_node]
    norm_cast
  calc EX (h + 1) = 2⁻¹ * (levelCount .nil (h + 1) : ℝ≥0∞) +
          6⁻¹ * ∑' ε : SignType, ∑' t : IncrementTree, ∑' s : IncrementTree,
            t.weight * (s.weight * (levelCount (.node ε t s) (h + 1) : ℝ≥0∞)) :=
        tsum_weight_mul_split _
    _ = 6⁻¹ * ∑' ε : SignType, ∑' t : IncrementTree, ∑' s : IncrementTree,
            t.weight * (s.weight * ((levelCount t h : ℝ≥0∞) + (levelCount s (h + 1) : ℝ≥0∞))) := by
        simp_rw [levelCount_succ_nil, hnode]
        simp
    _ = 6⁻¹ * (3 * (EX h + EX (h + 1))) := by
        rw [tsum_node_add]
        rfl
    _ = 2⁻¹ * (EX h + EX (h + 1)) := by
        rw [← mul_assoc, mul_comm 6⁻¹ 3, three_mul_inv_six]

private def nodeOf (x : SignType × (IncrementTree × IncrementTree)) : IncrementTree :=
  BinaryTree.node x.1 x.2.1 x.2.2

private def treesLE : ℕ → Finset IncrementTree
  | 0 => {.nil}
  | N + 1 =>
      insert .nil (((Finset.univ : Finset SignType).product
        ((treesLE N).product (treesLE N))).image nodeOf)

private theorem mem_treesLE_of_numNodes_le (N : ℕ) :
    ∀ {T : IncrementTree}, T.numNodes ≤ N → T ∈ treesLE N := by
  induction N with
  | zero =>
      intro T hT
      have hT0 : T.numNodes = 0 := Nat.eq_zero_of_le_zero hT
      cases T with
      | nil => simp [treesLE]
      | node ε t s => simp [BinaryTree.numNodes] at hT0
  | succ N ih =>
      intro T hT
      cases T with
      | nil => simp [treesLE]
      | node ε t s =>
          simp only [BinaryTree.numNodes] at hT
          have ht : t.numNodes ≤ N := by omega
          have hs : s.numNodes ≤ N := by omega
          change BinaryTree.node ε t s ∈
            insert (BinaryTree.nil : IncrementTree)
              (((Finset.univ : Finset SignType).product
                ((treesLE N).product (treesLE N))).image nodeOf)
          rw [Finset.mem_insert, Finset.mem_image]
          right
          refine ⟨(ε, (t, s)), ?_, rfl⟩
          exact Finset.mk_mem_product (Finset.mem_univ _)
            (Finset.mk_mem_product (ih ht) (ih hs))

private theorem treesLE_subset (N : ℕ) : treesLE N ⊆ treesLE (N + 1) := by
  induction N with
  | zero =>
      intro T hT
      simp only [treesLE, Finset.mem_singleton] at hT
      subst hT
      simp [treesLE]
  | succ N ih =>
      intro T hT
      change T ∈ insert (BinaryTree.nil : IncrementTree)
        (((Finset.univ : Finset SignType).product
          ((treesLE N).product (treesLE N))).image nodeOf) at hT
      change T ∈ insert (BinaryTree.nil : IncrementTree)
        (((Finset.univ : Finset SignType).product
          ((treesLE (N + 1)).product (treesLE (N + 1)))).image nodeOf)
      rw [Finset.mem_insert, Finset.mem_image] at hT ⊢
      rcases hT with rfl | ⟨x, hx, rfl⟩
      · left; rfl
      · right
        refine ⟨x, ?_, rfl⟩
        have hx' := Finset.mem_product.mp hx
        have hx2 := Finset.mem_product.mp hx'.2
        exact Finset.mk_mem_product hx'.1
          (Finset.mk_mem_product (ih hx2.1) (ih hx2.2))

private theorem nodeOf_injective : Function.Injective nodeOf := by
  rintro ⟨ε, t, s⟩ ⟨ε', t', s'⟩ h
  simp only [nodeOf] at h
  injection h with hε ht hs
  subst hε
  subst ht
  subst hs
  rfl

private theorem tsum_eq_iSup_treesLE (f : IncrementTree → ℝ≥0∞) :
    ∑' T : IncrementTree, f T = ⨆ N : ℕ, ∑ T ∈ treesLE N, f T := by
  rw [ENNReal.tsum_eq_iSup_sum]
  apply le_antisymm
  · apply iSup_le
    intro s
    let N : ℕ := s.sup (fun T => T.numNodes)
    have hN : ∀ T ∈ s, T ∈ treesLE N := fun T hT =>
      mem_treesLE_of_numNodes_le N (Finset.le_sup hT)
    calc ∑ T ∈ s, f T ≤ ∑ T ∈ treesLE N, f T :=
          Finset.sum_le_sum_of_subset_of_nonneg hN (fun _ _ _ => zero_le)
      _ ≤ ⨆ N : ℕ, ∑ T ∈ treesLE N, f T :=
          le_iSup (fun N : ℕ => ∑ T ∈ treesLE N, f T) N
  · apply iSup_le
    intro N
    exact le_iSup (fun s : Finset IncrementTree => ∑ T ∈ s, f T) (treesLE N)

private theorem weight_ne_top (T : IncrementTree) : weight T ≠ ∞ := by
  rw [weight]
  exact ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top (by norm_num))

private theorem sum_weight_treesLE_le_one (N : ℕ) :
    ∑ T ∈ treesLE N, weight T ≤ 1 := by
  calc ∑ T ∈ treesLE N, weight T ≤ ∑' T : IncrementTree, weight T := ENNReal.sum_le_tsum (treesLE N)
    _ = 1 := tsum_weight

private noncomputable def EXtrunc (N h : ℕ) : ℝ≥0∞ :=
  ∑ T ∈ treesLE N, weight T * (levelCount T h : ℝ≥0∞)

private theorem EXtrunc_ne_top (N h : ℕ) : EXtrunc N h ≠ ∞ := by
  unfold EXtrunc
  rw [ENNReal.sum_ne_top]
  intro T _
  exact ENNReal.mul_ne_top (weight_ne_top T) (ENNReal.natCast_ne_top _)

private theorem EXtrunc_le_EX (N h : ℕ) : EXtrunc N h ≤ EX h := by
  unfold EXtrunc EX
  exact ENNReal.sum_le_tsum (treesLE N)

private theorem EXtrunc_le_succ (N h : ℕ) : EXtrunc N h ≤ EXtrunc (N + 1) h := by
  unfold EXtrunc
  exact Finset.sum_le_sum_of_subset_of_nonneg (treesLE_subset N) (fun _ _ _ => zero_le)

private theorem EXtrunc_zero (h : ℕ) : EXtrunc 0 (h + 1) = 0 := by
  unfold EXtrunc
  simp [treesLE, levelCount_succ_nil]

private theorem EXtrunc_succ_eq (N h : ℕ) :
    EXtrunc (N + 1) (h + 1) =
      6⁻¹ * ∑ _ : SignType, ∑ t ∈ treesLE N, ∑ s ∈ treesLE N,
        weight t * (weight s * ((levelCount t h : ℝ≥0∞) + (levelCount s (h + 1) : ℝ≥0∞))) := by
  have hnil0 : (BinaryTree.nil : IncrementTree) ∉
      ((Finset.univ : Finset SignType).product
        ((treesLE N).product (treesLE N))).image nodeOf := by
    simp [nodeOf]
  calc EXtrunc (N + 1) (h + 1)
      = ∑ T ∈ insert (BinaryTree.nil : IncrementTree)
          (((Finset.univ : Finset SignType).product
            ((treesLE N).product (treesLE N))).image nodeOf),
          weight T * (levelCount T (h + 1) : ℝ≥0∞) := rfl
    _ = weight (BinaryTree.nil : IncrementTree) * (levelCount .nil (h + 1) : ℝ≥0∞) +
          ∑ T ∈ (((Finset.univ : Finset SignType).product
            ((treesLE N).product (treesLE N))).image nodeOf),
            weight T * (levelCount T (h + 1) : ℝ≥0∞) := by
        rw [Finset.sum_insert hnil0]
    _ = ∑ x ∈ (Finset.univ : Finset SignType).product
            ((treesLE N).product (treesLE N)),
          weight (nodeOf x) * (levelCount (nodeOf x) (h + 1) : ℝ≥0∞) := by
        simp_rw [weight_nil, levelCount_succ_nil]
        simp only [Nat.cast_zero, mul_zero, zero_add]
        have hinj : Set.InjOn nodeOf
            ↑((Finset.univ : Finset SignType).product
              ((treesLE N).product (treesLE N))) :=
          fun x _ y _ hxy => nodeOf_injective hxy
        rw [Finset.sum_image hinj]
    _ = ∑ ε : SignType, ∑ t ∈ treesLE N, ∑ s ∈ treesLE N,
          weight (BinaryTree.node ε t s) *
            (levelCount (BinaryTree.node ε t s) (h + 1) : ℝ≥0∞) := by
        simp only [Finset.product_eq_sprod, Finset.sum_product, nodeOf]
    _ = ∑ _ : SignType, ∑ t ∈ treesLE N, ∑ s ∈ treesLE N,
          6⁻¹ * (weight t * (weight s * ((levelCount t h : ℝ≥0∞) +
            (levelCount s (h + 1) : ℝ≥0∞)))) := by
        apply Finset.sum_congr rfl
        intro _ _
        apply Finset.sum_congr rfl
        intro t _
        apply Finset.sum_congr rfl
        intro s _
        rw [weight_node, levelCount_succ_node]
        norm_cast
        ring
    _ = 6⁻¹ * ∑ _ : SignType, ∑ t ∈ treesLE N, ∑ s ∈ treesLE N,
          weight t * (weight s * ((levelCount t h : ℝ≥0∞) +
            (levelCount s (h + 1) : ℝ≥0∞))) := by
        simp only [Finset.mul_sum]

private theorem EXtrunc_succ_le (N h : ℕ) :
    EXtrunc (N + 1) (h + 1) ≤ 2⁻¹ * (EX h + EXtrunc (N + 1) (h + 1)) := by
  conv_lhs => rw [EXtrunc_succ_eq]
  let S : ℝ≥0∞ := ∑ _ : SignType, ∑ t ∈ treesLE N, ∑ s ∈ treesLE N,
    weight t * (weight s * ((levelCount t h : ℝ≥0∞) + (levelCount s (h + 1) : ℝ≥0∞)))
  change 6⁻¹ * S ≤ 2⁻¹ * (EX h + EXtrunc (N + 1) (h + 1))
  have hWA : ∑ T ∈ treesLE N, weight T ≤ 1 := sum_weight_treesLE_le_one N
  have hε : ∀ _ε : SignType,
      ∑ t ∈ treesLE N, ∑ s ∈ treesLE N,
        weight t * (weight s * ((levelCount t h : ℝ≥0∞) + (levelCount s (h + 1) : ℝ≥0∞))) ≤
      EX h + EXtrunc (N + 1) (h + 1) := by
    intro _ε
    have hsplit : ∑ t ∈ treesLE N, ∑ s ∈ treesLE N,
        weight t * (weight s * ((levelCount t h : ℝ≥0∞) + (levelCount s (h + 1) : ℝ≥0∞))) =
        EXtrunc N h * (∑ s ∈ treesLE N, weight s) +
          (∑ t ∈ treesLE N, weight t) * EXtrunc N (h + 1) := by
      unfold EXtrunc
      calc ∑ t ∈ treesLE N, ∑ s ∈ treesLE N,
            weight t * (weight s * ((levelCount t h : ℝ≥0∞) + (levelCount s (h + 1) : ℝ≥0∞)))
          = ∑ t ∈ treesLE N, ∑ s ∈ treesLE N,
              ((weight t * (levelCount t h : ℝ≥0∞)) * weight s +
                weight t * (weight s * (levelCount s (h + 1) : ℝ≥0∞))) := by
              apply Finset.sum_congr rfl; intro t _
              apply Finset.sum_congr rfl; intro s _
              ring
        _ = ∑ t ∈ treesLE N,
              ((∑ s ∈ treesLE N, (weight t * (levelCount t h : ℝ≥0∞)) * weight s) +
                ∑ s ∈ treesLE N, weight t * (weight s * (levelCount s (h + 1) : ℝ≥0∞))) := by
              apply Finset.sum_congr rfl; intro t _
              rw [Finset.sum_add_distrib]
        _ = ∑ t ∈ treesLE N,
              ((weight t * (levelCount t h : ℝ≥0∞)) * (∑ s ∈ treesLE N, weight s) +
                weight t * (∑ s ∈ treesLE N, weight s * (levelCount s (h + 1) : ℝ≥0∞))) := by
              apply Finset.sum_congr rfl; intro t _
              rw [← Finset.mul_sum, ← Finset.mul_sum]
        _ = (∑ t ∈ treesLE N, weight t * (levelCount t h : ℝ≥0∞)) *
              (∑ s ∈ treesLE N, weight s) +
            (∑ t ∈ treesLE N, weight t) *
              (∑ s ∈ treesLE N, weight s * (levelCount s (h + 1) : ℝ≥0∞)) := by
              rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
    rw [hsplit]
    have h1 : EXtrunc N h * (∑ s ∈ treesLE N, weight s) ≤ EX h := by
      calc EXtrunc N h * (∑ s ∈ treesLE N, weight s) ≤ EX h * 1 := by
            gcongr
            exact EXtrunc_le_EX N h
        _ = EX h := mul_one _
    have h2 : (∑ t ∈ treesLE N, weight t) * EXtrunc N (h + 1) ≤ EXtrunc (N + 1) (h + 1) := by
      calc (∑ t ∈ treesLE N, weight t) * EXtrunc N (h + 1) ≤ 1 * EXtrunc (N + 1) (h + 1) := by
            gcongr
            exact EXtrunc_le_succ N (h + 1)
        _ = EXtrunc (N + 1) (h + 1) := one_mul _
    exact add_le_add h1 h2
  have hsum : S ≤ 3 * (EX h + EXtrunc (N + 1) (h + 1)) := by
    calc S = ∑ _ : SignType, ∑ t ∈ treesLE N, ∑ s ∈ treesLE N,
          weight t * (weight s * ((levelCount t h : ℝ≥0∞) + (levelCount s (h + 1) : ℝ≥0∞))) := rfl
      _ ≤ ∑ _ : SignType, (EX h + EXtrunc (N + 1) (h + 1)) :=
          Finset.sum_le_sum (fun ε _ => hε ε)
      _ = 3 * (EX h + EXtrunc (N + 1) (h + 1)) := sum_signType_const _
  have hmain : 6⁻¹ * S ≤ 2⁻¹ * (EX h + EXtrunc (N + 1) (h + 1)) := by
    have hleft : 6⁻¹ * S ≤ 6⁻¹ * (3 * (EX h + EXtrunc (N + 1) (h + 1))) := by
      gcongr
    have hright : 6⁻¹ * (3 * (EX h + EXtrunc (N + 1) (h + 1))) =
        2⁻¹ * (EX h + EXtrunc (N + 1) (h + 1)) := by
      rw [← mul_assoc, mul_comm 6⁻¹ 3, three_mul_inv_six]
    exact hleft.trans_eq hright
  exact hmain

private theorem le_of_le_half_add {a x : ℝ≥0∞} (ha : a ≠ ∞) (hx : x ≠ ∞)
    (h : x ≤ 2⁻¹ * (a + x)) : x ≤ a := by
  have hfin : 2⁻¹ * (a + x) ≠ ∞ :=
    ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.mpr ⟨ha, hx⟩)
  have h' := ENNReal.toReal_mono hfin h
  rw [ENNReal.toReal_mul, ENNReal.toReal_add ha hx] at h'
  have hinv : (2⁻¹ : ℝ≥0∞).toReal = (1 / 2 : ℝ) := by
    rw [ENNReal.toReal_inv]
    norm_num
  rw [hinv] at h'
  have hxa : x.toReal ≤ a.toReal := by linarith
  rw [← ENNReal.ofReal_toReal hx, ← ENNReal.ofReal_toReal ha]
  exact ENNReal.ofReal_le_ofReal hxa

private theorem eq_of_eq_half_add {a x : ℝ≥0∞} (ha : a ≠ ∞) (hx : x ≠ ∞)
    (h : x = 2⁻¹ * (a + x)) : x = a := by
  have h' := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_mul, ENNReal.toReal_add ha hx] at h'
  have hinv : (2⁻¹ : ℝ≥0∞).toReal = (1 / 2 : ℝ) := by
    rw [ENNReal.toReal_inv]
    norm_num
  rw [hinv] at h'
  have hxa : x.toReal = a.toReal := by linarith
  rw [← ENNReal.ofReal_toReal hx, ← ENNReal.ofReal_toReal ha]
  exact congrArg ENNReal.ofReal hxa

private theorem EX_zero : EX 0 = 1 := by
  unfold EX
  simp only [levelCount_zero, Nat.cast_one, mul_one]
  exact tsum_weight

private theorem EX_trunc_le (h : ℕ) (hh : EX h = 1) (N : ℕ) :
    EXtrunc N (h + 1) ≤ EX h := by
  cases N with
  | zero =>
      rw [EXtrunc_zero]
      exact zero_le
  | succ N =>
      exact le_of_le_half_add (by rw [hh]; exact ENNReal.one_ne_top)
        (EXtrunc_ne_top (N + 1) (h + 1)) (EXtrunc_succ_le N h)

private theorem EX_succ_eq_one {h : ℕ} (hh : EX h = 1) : EX (h + 1) = 1 := by
  have hfin_h : EX h ≠ ∞ := by rw [hh]; exact ENNReal.one_ne_top
  have hle : EX (h + 1) ≤ EX h := by
    rw [show EX (h + 1) = ∑' T : IncrementTree,
        weight T * (levelCount T (h + 1) : ℝ≥0∞) from rfl]
    rw [tsum_eq_iSup_treesLE]
    apply iSup_le
    intro N
    exact EX_trunc_le h hh N
  have hfin : EX (h + 1) ≠ ∞ := ne_top_of_le_ne_top hfin_h hle
  have heq : EX (h + 1) = EX h :=
    eq_of_eq_half_add hfin_h hfin (tsum_levelCount_succ h)
  rw [heq, hh]

private theorem EX_eq_one (h : ℕ) : EX h = 1 := by
  induction h with
  | zero => exact EX_zero
  | succ h ih => exact EX_succ_eq_one ih

private theorem sum_weight_mul_weight_mul (A : Finset IncrementTree)
    (u v : IncrementTree → ℝ≥0∞) :
    ∑ t ∈ A, ∑ s ∈ A, weight t * (weight s * (u t * v s)) =
      (∑ t ∈ A, weight t * u t) * (∑ s ∈ A, weight s * v s) := by
  have hinner : ∀ t : IncrementTree,
      ∑ s ∈ A, weight t * (weight s * (u t * v s)) =
        (weight t * u t) * (∑ s ∈ A, weight s * v s) := by
    intro t
    calc ∑ s ∈ A, weight t * (weight s * (u t * v s))
        = ∑ s ∈ A, (weight t * u t) * (weight s * v s) := by
            apply Finset.sum_congr rfl; intro s _; ring
      _ = (weight t * u t) * (∑ s ∈ A, weight s * v s) := by
            rw [Finset.mul_sum]
  simp_rw [hinner]
  rw [Finset.sum_mul]

private theorem sum_node_product (A : Finset IncrementTree)
    (f₁ f₂ g₁ g₂ : IncrementTree → ℝ≥0∞) :
    ∑ t ∈ A, ∑ s ∈ A,
      weight t * (weight s * ((f₁ t + g₁ s) * (f₂ t + g₂ s))) =
    (∑ t ∈ A, weight t * (f₁ t * f₂ t)) * (∑ s ∈ A, weight s) +
    (∑ t ∈ A, weight t * f₁ t) * (∑ s ∈ A, weight s * g₂ s) +
    (∑ s ∈ A, weight s * g₁ s) * (∑ t ∈ A, weight t * f₂ t) +
    (∑ t ∈ A, weight t) * (∑ s ∈ A, weight s * (g₁ s * g₂ s)) := by
  have hterm : ∀ t s : IncrementTree,
      weight t * (weight s * ((f₁ t + g₁ s) * (f₂ t + g₂ s))) =
        weight t * (weight s * (f₁ t * f₂ t)) +
        weight t * (weight s * (f₁ t * g₂ s)) +
        weight t * (weight s * (g₁ s * f₂ t)) +
        weight t * (weight s * (g₁ s * g₂ s)) := by
    intro t s
    ring
  have h1 : ∑ t ∈ A, ∑ s ∈ A, weight t * (weight s * (f₁ t * f₂ t)) =
      (∑ t ∈ A, weight t * (f₁ t * f₂ t)) * (∑ s ∈ A, weight s) := by
    simpa using sum_weight_mul_weight_mul A (fun t => f₁ t * f₂ t) (fun _ => 1)
  have h2 : ∑ t ∈ A, ∑ s ∈ A, weight t * (weight s * (f₁ t * g₂ s)) =
      (∑ t ∈ A, weight t * f₁ t) * (∑ s ∈ A, weight s * g₂ s) :=
    sum_weight_mul_weight_mul A f₁ g₂
  have h3 : ∑ t ∈ A, ∑ s ∈ A, weight t * (weight s * (g₁ s * f₂ t)) =
      (∑ s ∈ A, weight s * g₁ s) * (∑ t ∈ A, weight t * f₂ t) := by
    calc ∑ t ∈ A, ∑ s ∈ A, weight t * (weight s * (g₁ s * f₂ t))
        = ∑ t ∈ A, ∑ s ∈ A, weight t * (weight s * (f₂ t * g₁ s)) := by
            apply Finset.sum_congr rfl; intro t _
            apply Finset.sum_congr rfl; intro s _
            ring
      _ = (∑ t ∈ A, weight t * f₂ t) * (∑ s ∈ A, weight s * g₁ s) :=
            sum_weight_mul_weight_mul A f₂ g₁
      _ = (∑ s ∈ A, weight s * g₁ s) * (∑ t ∈ A, weight t * f₂ t) := by ring
  have h4 : ∑ t ∈ A, ∑ s ∈ A, weight t * (weight s * (g₁ s * g₂ s)) =
      (∑ t ∈ A, weight t) * (∑ s ∈ A, weight s * (g₁ s * g₂ s)) := by
    simpa using sum_weight_mul_weight_mul A (fun _ => 1) (fun s => g₁ s * g₂ s)
  simp_rw [hterm]
  simp_rw [Finset.sum_add_distrib]
  rw [h1, h2, h3, h4]

private noncomputable def EXX (h h' : ℕ) : ℝ≥0∞ :=
  ∑' T : IncrementTree, weight T * ((levelCount T h : ℝ≥0∞) * (levelCount T h' : ℝ≥0∞))

private noncomputable def EXXtrunc (N h h' : ℕ) : ℝ≥0∞ :=
  ∑ T ∈ treesLE N, weight T * ((levelCount T h : ℝ≥0∞) * (levelCount T h' : ℝ≥0∞))

private theorem EXXtrunc_ne_top (N h h' : ℕ) : EXXtrunc N h h' ≠ ∞ := by
  unfold EXXtrunc
  rw [ENNReal.sum_ne_top]
  intro T _
  exact ENNReal.mul_ne_top (weight_ne_top T)
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _))

private theorem EXXtrunc_le_EXX (N h h' : ℕ) : EXXtrunc N h h' ≤ EXX h h' := by
  unfold EXXtrunc EXX
  exact ENNReal.sum_le_tsum (treesLE N)

private theorem EXXtrunc_le_succ (N h h' : ℕ) :
    EXXtrunc N h h' ≤ EXXtrunc (N + 1) h h' := by
  unfold EXXtrunc
  exact Finset.sum_le_sum_of_subset_of_nonneg (treesLE_subset N) (fun _ _ _ => zero_le)

private theorem EXXtrunc_zero (h h' : ℕ) : EXXtrunc 0 (h + 1) (h' + 1) = 0 := by
  unfold EXXtrunc
  simp [treesLE, levelCount_succ_nil]

private theorem EXXtrunc_succ_eq (N h h' : ℕ) :
    EXXtrunc (N + 1) (h + 1) (h' + 1) =
      6⁻¹ * ∑ _ : SignType, ∑ t ∈ treesLE N, ∑ s ∈ treesLE N,
        weight t * (weight s * (((levelCount t h : ℝ≥0∞) + (levelCount s (h + 1) : ℝ≥0∞)) *
          ((levelCount t h' : ℝ≥0∞) + (levelCount s (h' + 1) : ℝ≥0∞)))) := by
  have hnil0 : (BinaryTree.nil : IncrementTree) ∉
      ((Finset.univ : Finset SignType).product
        ((treesLE N).product (treesLE N))).image nodeOf := by
    simp [nodeOf]
  calc EXXtrunc (N + 1) (h + 1) (h' + 1)
      = ∑ T ∈ insert (BinaryTree.nil : IncrementTree)
          (((Finset.univ : Finset SignType).product
            ((treesLE N).product (treesLE N))).image nodeOf),
          weight T * ((levelCount T (h + 1) : ℝ≥0∞) * (levelCount T (h' + 1) : ℝ≥0∞)) := rfl
    _ = weight (BinaryTree.nil : IncrementTree) *
          ((levelCount .nil (h + 1) : ℝ≥0∞) * (levelCount .nil (h' + 1) : ℝ≥0∞)) +
          ∑ T ∈ (((Finset.univ : Finset SignType).product
            ((treesLE N).product (treesLE N))).image nodeOf),
            weight T * ((levelCount T (h + 1) : ℝ≥0∞) * (levelCount T (h' + 1) : ℝ≥0∞)) := by
        rw [Finset.sum_insert hnil0]
    _ = ∑ x ∈ (Finset.univ : Finset SignType).product
            ((treesLE N).product (treesLE N)),
          weight (nodeOf x) *
            ((levelCount (nodeOf x) (h + 1) : ℝ≥0∞) * (levelCount (nodeOf x) (h' + 1) : ℝ≥0∞)) := by
        simp_rw [weight_nil, levelCount_succ_nil]
        simp only [Nat.cast_zero, mul_zero, zero_add]
        have hinj : Set.InjOn nodeOf
            ↑((Finset.univ : Finset SignType).product
              ((treesLE N).product (treesLE N))) :=
          fun x _ y _ hxy => nodeOf_injective hxy
        rw [Finset.sum_image hinj]
    _ = ∑ ε : SignType, ∑ t ∈ treesLE N, ∑ s ∈ treesLE N,
          weight (BinaryTree.node ε t s) *
            ((levelCount (BinaryTree.node ε t s) (h + 1) : ℝ≥0∞) *
              (levelCount (BinaryTree.node ε t s) (h' + 1) : ℝ≥0∞)) := by
        simp only [Finset.product_eq_sprod, Finset.sum_product, nodeOf]
    _ = ∑ _ : SignType, ∑ t ∈ treesLE N, ∑ s ∈ treesLE N,
          6⁻¹ * (weight t * (weight s *
            (((levelCount t h : ℝ≥0∞) + (levelCount s (h + 1) : ℝ≥0∞)) *
              ((levelCount t h' : ℝ≥0∞) + (levelCount s (h' + 1) : ℝ≥0∞))))) := by
        apply Finset.sum_congr rfl
        intro _ _
        apply Finset.sum_congr rfl
        intro t _
        apply Finset.sum_congr rfl
        intro s _
        rw [weight_node, levelCount_succ_node, levelCount_succ_node]
        norm_cast
        ring
    _ = 6⁻¹ * ∑ _ : SignType, ∑ t ∈ treesLE N, ∑ s ∈ treesLE N,
          weight t * (weight s *
            (((levelCount t h : ℝ≥0∞) + (levelCount s (h + 1) : ℝ≥0∞)) *
              ((levelCount t h' : ℝ≥0∞) + (levelCount s (h' + 1) : ℝ≥0∞)))) := by
        simp only [Finset.mul_sum]

private theorem EXXtrunc_succ_le (N h h' : ℕ) :
    EXXtrunc (N + 1) (h + 1) (h' + 1) ≤
      2⁻¹ * (EXX h h' + 2 + EXXtrunc (N + 1) (h + 1) (h' + 1)) := by
  conv_lhs => rw [EXXtrunc_succ_eq]
  let S : ℝ≥0∞ := ∑ _ : SignType, ∑ t ∈ treesLE N, ∑ s ∈ treesLE N,
    weight t * (weight s *
      (((levelCount t h : ℝ≥0∞) + (levelCount s (h + 1) : ℝ≥0∞)) *
        ((levelCount t h' : ℝ≥0∞) + (levelCount s (h' + 1) : ℝ≥0∞))))
  change 6⁻¹ * S ≤ 2⁻¹ * (EXX h h' + 2 + EXXtrunc (N + 1) (h + 1) (h' + 1))
  have hWA : ∑ T ∈ treesLE N, weight T ≤ 1 := sum_weight_treesLE_le_one N
  have hε : ∀ _ε : SignType,
      ∑ t ∈ treesLE N, ∑ s ∈ treesLE N,
        weight t * (weight s *
          (((levelCount t h : ℝ≥0∞) + (levelCount s (h + 1) : ℝ≥0∞)) *
            ((levelCount t h' : ℝ≥0∞) + (levelCount s (h' + 1) : ℝ≥0∞)))) ≤
      EXX h h' + 2 + EXXtrunc (N + 1) (h + 1) (h' + 1) := by
    intro _ε
    rw [sum_node_product (treesLE N)
      (fun t => (levelCount t h : ℝ≥0∞)) (fun t => (levelCount t h' : ℝ≥0∞))
      (fun s => (levelCount s (h + 1) : ℝ≥0∞)) (fun s => (levelCount s (h' + 1) : ℝ≥0∞))]
    have h1 : (∑ t ∈ treesLE N, weight t * ((levelCount t h : ℝ≥0∞) * (levelCount t h' : ℝ≥0∞))) *
        (∑ s ∈ treesLE N, weight s) ≤ EXX h h' := by
      calc _ ≤ EXX h h' * 1 := by
            gcongr
            exact EXXtrunc_le_EXX N h h'
        _ = EXX h h' := mul_one _
    have h2 : (∑ t ∈ treesLE N, weight t * (levelCount t h : ℝ≥0∞)) *
        (∑ s ∈ treesLE N, weight s * (levelCount s (h' + 1) : ℝ≥0∞)) ≤ 1 := by
      calc (∑ t ∈ treesLE N, weight t * (levelCount t h : ℝ≥0∞)) *
            (∑ s ∈ treesLE N, weight s * (levelCount s (h' + 1) : ℝ≥0∞))
          ≤ EX h * EX (h' + 1) := by
            gcongr
            · exact EXtrunc_le_EX N h
            · exact EXtrunc_le_EX N (h' + 1)
        _ = 1 := by rw [EX_eq_one h, EX_eq_one (h' + 1), one_mul]
    have h3 : (∑ s ∈ treesLE N, weight s * (levelCount s (h + 1) : ℝ≥0∞)) *
        (∑ t ∈ treesLE N, weight t * (levelCount t h' : ℝ≥0∞)) ≤ 1 := by
      calc (∑ s ∈ treesLE N, weight s * (levelCount s (h + 1) : ℝ≥0∞)) *
            (∑ t ∈ treesLE N, weight t * (levelCount t h' : ℝ≥0∞))
          ≤ EX (h + 1) * EX h' := by
            gcongr
            · exact EXtrunc_le_EX N (h + 1)
            · exact EXtrunc_le_EX N h'
        _ = 1 := by rw [EX_eq_one (h + 1), EX_eq_one h', one_mul]
    have h4 : (∑ t ∈ treesLE N, weight t) *
        (∑ s ∈ treesLE N, weight s * ((levelCount s (h + 1) : ℝ≥0∞) *
          (levelCount s (h' + 1) : ℝ≥0∞))) ≤ EXXtrunc (N + 1) (h + 1) (h' + 1) := by
      calc _ ≤ 1 * EXXtrunc (N + 1) (h + 1) (h' + 1) := by
            gcongr
            exact EXXtrunc_le_succ N (h + 1) (h' + 1)
        _ = EXXtrunc (N + 1) (h + 1) (h' + 1) := one_mul _
    calc _ ≤ EXX h h' + 1 + 1 + EXXtrunc (N + 1) (h + 1) (h' + 1) :=
          add_le_add (add_le_add (add_le_add h1 h2) h3) h4
      _ = EXX h h' + 2 + EXXtrunc (N + 1) (h + 1) (h' + 1) := by ring
  have hsum : S ≤ 3 * (EXX h h' + 2 + EXXtrunc (N + 1) (h + 1) (h' + 1)) := by
    calc S = ∑ _ : SignType, ∑ t ∈ treesLE N, ∑ s ∈ treesLE N,
          weight t * (weight s *
            (((levelCount t h : ℝ≥0∞) + (levelCount s (h + 1) : ℝ≥0∞)) *
              ((levelCount t h' : ℝ≥0∞) + (levelCount s (h' + 1) : ℝ≥0∞)))) := rfl
      _ ≤ ∑ _ : SignType, (EXX h h' + 2 + EXXtrunc (N + 1) (h + 1) (h' + 1)) :=
          Finset.sum_le_sum (fun ε _ => hε ε)
      _ = 3 * (EXX h h' + 2 + EXXtrunc (N + 1) (h + 1) (h' + 1)) := sum_signType_const _
  have hmain : 6⁻¹ * S ≤ 2⁻¹ * (EXX h h' + 2 + EXXtrunc (N + 1) (h + 1) (h' + 1)) := by
    have hleft : 6⁻¹ * S ≤ 6⁻¹ * (3 * (EXX h h' + 2 + EXXtrunc (N + 1) (h + 1) (h' + 1))) := by
      gcongr
    have hright : 6⁻¹ * (3 * (EXX h h' + 2 + EXXtrunc (N + 1) (h + 1) (h' + 1))) =
        2⁻¹ * (EXX h h' + 2 + EXXtrunc (N + 1) (h + 1) (h' + 1)) := by
      rw [← mul_assoc, mul_comm 6⁻¹ 3, three_mul_inv_six]
    exact hleft.trans_eq hright
  exact hmain

private theorem EXX_symm (h h' : ℕ) : EXX h h' = EXX h' h := by
  unfold EXX
  apply tsum_congr
  intro T
  ring

private theorem EXX_zero (h' : ℕ) : EXX 0 h' = 1 := by
  unfold EXX
  have hfun : ∀ T : IncrementTree, weight T * ((levelCount T 0 : ℝ≥0∞) * (levelCount T h' : ℝ≥0∞)) =
      weight T * (levelCount T h' : ℝ≥0∞) := by
    intro T; rw [levelCount_zero]; norm_num
  simp_rw [hfun]
  exact EX_eq_one h'

private theorem EXX_trunc_bound {h h' : ℕ} (hfin : EXX h h' ≠ ∞) :
    ∀ N : ℕ, EXXtrunc N (h + 1) (h' + 1) ≤ EXX h h' + 2 := by
  intro N
  cases N with
  | zero =>
      rw [EXXtrunc_zero]
      exact zero_le
  | succ N =>
      exact le_of_le_half_add (by simp [hfin]) (EXXtrunc_ne_top (N + 1) (h + 1) (h' + 1))
        (EXXtrunc_succ_le N h h')

private theorem EXX_succ_le {h h' : ℕ} (hfin : EXX h h' ≠ ∞) :
    EXX (h + 1) (h' + 1) ≤ EXX h h' + 2 := by
  rw [show EXX (h + 1) (h' + 1) = ∑' T : IncrementTree,
      weight T * ((levelCount T (h + 1) : ℝ≥0∞) * (levelCount T (h' + 1) : ℝ≥0∞)) from rfl]
  rw [tsum_eq_iSup_treesLE]
  apply iSup_le
  intro N
  exact EXX_trunc_bound hfin N

private theorem one_add_two_mul_ne_top (h : ℕ) : 1 + 2 * (h : ℝ≥0∞) ≠ ∞ :=
  ENNReal.add_ne_top.mpr ⟨by simp, ENNReal.mul_ne_top (by norm_num) (ENNReal.natCast_ne_top h)⟩

private theorem EXX_le_of_le {h h' : ℕ} (hh : h ≤ h') :
    EXX h h' ≤ 1 + 2 * (h : ℝ≥0∞) := by
  induction h generalizing h' with
  | zero =>
      rw [EXX_zero h']
      norm_num
  | succ h ih =>
      cases h' with
      | zero => omega
      | succ h' =>
          have hle : h ≤ h' := Nat.le_of_succ_le_succ hh
          have hIH := ih hle
          have hfin : EXX h h' ≠ ∞ := ne_top_of_le_ne_top (one_add_two_mul_ne_top h) hIH
          have hstep := EXX_succ_le hfin
          calc EXX (h + 1) (h' + 1) ≤ EXX h h' + 2 := hstep
            _ ≤ (1 + 2 * (h : ℝ≥0∞)) + 2 := by gcongr
            _ = 1 + 2 * ((h + 1 : ℕ) : ℝ≥0∞) := by
                  rw [Nat.cast_add, Nat.cast_one]
                  ring

private theorem EXX_le (h h' : ℕ) :
    EXX h h' ≤ 1 + 2 * ((min h h' : ℕ) : ℝ≥0∞) := by
  rcases le_total h h' with hle | hle
  · rw [Nat.min_eq_left hle]
    exact EXX_le_of_le hle
  · rw [Nat.min_eq_right hle, EXX_symm]
    exact EXX_le_of_le hle

private noncomputable def zeroProb (h : ℕ) : ℝ≥0∞ :=
  ∑' T : IncrementTree, if levelCount T h = 0 then weight T else 0

private noncomputable def posProb (h : ℕ) : ℝ≥0∞ :=
  ∑' T : IncrementTree, if 0 < levelCount T h then weight T else 0

private theorem zeroProb_le_one (h : ℕ) : zeroProb h ≤ 1 := by
  calc zeroProb h ≤ ∑' T : IncrementTree, weight T :=
        ENNReal.tsum_le_tsum (fun T => by split_ifs <;> simp)
    _ = 1 := tsum_weight

private theorem posProb_le_one (h : ℕ) : posProb h ≤ 1 := by
  calc posProb h ≤ ∑' T : IncrementTree, weight T :=
        ENNReal.tsum_le_tsum (fun T => by split_ifs <;> simp)
    _ = 1 := tsum_weight

private theorem zeroProb_zero : zeroProb 0 = 0 := by
  unfold zeroProb
  simp [levelCount_zero]

private theorem zeroProb_add_posProb (h : ℕ) : zeroProb h + posProb h = 1 := by
  unfold zeroProb posProb
  rw [← ENNReal.tsum_add]
  calc ∑' T : IncrementTree,
        ((if levelCount T h = 0 then weight T else 0) +
          (if 0 < levelCount T h then weight T else 0))
      = ∑' T : IncrementTree, weight T := by
        apply tsum_congr
        intro T
        by_cases hz : levelCount T h = 0
        · simp [hz]
        · have hp : 0 < levelCount T h := Nat.pos_of_ne_zero hz
          simp [hz, hp]
    _ = 1 := tsum_weight

private theorem zeroProb_succ (h : ℕ) :
    zeroProb (h + 1) = 2⁻¹ + 2⁻¹ * zeroProb h * zeroProb (h + 1) := by
  have hnode : ∀ (ε : SignType) (t s : IncrementTree),
      (if levelCount (.node ε t s) (h + 1) = 0 then (1 : ℝ≥0∞) else 0) =
        (if levelCount t h = 0 then (1 : ℝ≥0∞) else 0) *
          (if levelCount s (h + 1) = 0 then (1 : ℝ≥0∞) else 0) := by
    intro ε t s
    rw [levelCount_succ_node]
    by_cases ht : levelCount t h = 0
    · by_cases hs : levelCount s (h + 1) = 0
      · simp [ht, hs]
      · simp [ht, hs]
    · by_cases hs : levelCount s (h + 1) = 0
      · simp [ht, hs]
      · simp [ht, hs]
  have hA : (∑' T : IncrementTree,
      weight T * (if levelCount T h = 0 then (1 : ℝ≥0∞) else 0)) = zeroProb h := by
    unfold zeroProb
    apply tsum_congr
    intro T
    by_cases hT : levelCount T h = 0 <;> simp [hT]
  have hB : (∑' T : IncrementTree,
      weight T * (if levelCount T (h + 1) = 0 then (1 : ℝ≥0∞) else 0)) = zeroProb (h + 1) := by
    unfold zeroProb
    apply tsum_congr
    intro T
    by_cases hT : levelCount T (h + 1) = 0 <;> simp [hT]
  calc zeroProb (h + 1)
      = ∑' T : IncrementTree,
          weight T * (if levelCount T (h + 1) = 0 then (1 : ℝ≥0∞) else 0) := by
        unfold zeroProb
        apply tsum_congr
        intro T
        by_cases hT : levelCount T (h + 1) = 0 <;> simp [hT]
    _ = 2⁻¹ * (if levelCount .nil (h + 1) = 0 then (1 : ℝ≥0∞) else 0) +
          6⁻¹ * ∑' ε : SignType, ∑' t : IncrementTree, ∑' s : IncrementTree,
            weight t * (weight s *
              (if levelCount (.node ε t s) (h + 1) = 0 then (1 : ℝ≥0∞) else 0)) :=
        tsum_weight_mul_split _
    _ = 2⁻¹ + 6⁻¹ * (3 * (zeroProb h * zeroProb (h + 1))) := by
        have hnil : (if levelCount .nil (h + 1) = 0 then (1 : ℝ≥0∞) else 0) = 1 := by
          simp [levelCount_succ_nil]
        rw [hnil, mul_one]
        congr 1
        simp_rw [hnode]
        rw [tsum_node_mul, hA, hB]
    _ = 2⁻¹ + 2⁻¹ * zeroProb h * zeroProb (h + 1) := by
        rw [← mul_assoc, mul_comm 6⁻¹ 3, three_mul_inv_six]
        ring

private theorem zeroProb_ne_top (h : ℕ) : zeroProb h ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (zeroProb_le_one h)

private theorem posProb_ne_top (h : ℕ) : posProb h ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (posProb_le_one h)

private theorem zeroProb_eq (h : ℕ) :
    zeroProb h = ENNReal.ofReal ((h : ℝ) / ((h : ℝ) + 1)) := by
  induction h with
  | zero =>
      rw [zeroProb_zero]
      norm_num
  | succ h ih =>
      have hz : zeroProb (h + 1) ≠ ∞ := zeroProb_ne_top (h + 1)
      have h2 : (2⁻¹ : ℝ≥0∞) ≠ ∞ := by simp
      have h3 : (2⁻¹ * zeroProb h * zeroProb (h + 1) : ℝ≥0∞) ≠ ∞ :=
        ENNReal.mul_ne_top (ENNReal.mul_ne_top h2 (zeroProb_ne_top h)) hz
      have hrec := zeroProb_succ h
      have hreal : (zeroProb (h + 1)).toReal =
          1 / 2 + (1 / 2) * (zeroProb h).toReal * (zeroProb (h + 1)).toReal := by
        calc (zeroProb (h + 1)).toReal =
            (2⁻¹ + 2⁻¹ * zeroProb h * zeroProb (h + 1)).toReal := congrArg ENNReal.toReal hrec
          _ = 1 / 2 + (1 / 2) * (zeroProb h).toReal * (zeroProb (h + 1)).toReal := by
              rw [ENNReal.toReal_add h2 h3, ENNReal.toReal_mul, ENNReal.toReal_mul,
                ENNReal.toReal_inv]
              norm_num
      have ihreal : (zeroProb h).toReal = (h : ℝ) / ((h : ℝ) + 1) := by
        rw [ih, ENNReal.toReal_ofReal (by positivity)]
      have hreal' : (zeroProb (h + 1)).toReal =
          ((h + 1 : ℕ) : ℝ) / (((h + 1 : ℕ) : ℝ) + 1) := by
        rw [ihreal] at hreal
        have hden1 : (h : ℝ) + 1 ≠ 0 := by positivity
        have hden2 : (h : ℝ) + 2 ≠ 0 := by positivity
        field_simp [hden1] at hreal
        norm_num
        field_simp [hden2]
        nlinarith [hreal]
      rw [← ENNReal.ofReal_toReal hz, hreal']

private theorem posProb_eq (h : ℕ) :
    posProb h = ENNReal.ofReal (1 / ((h : ℝ) + 1)) := by
  have hsum := congrArg ENNReal.toReal (zeroProb_add_posProb h)
  rw [ENNReal.toReal_add (zeroProb_ne_top h) (posProb_ne_top h), ENNReal.toReal_one] at hsum
  have h1 : (zeroProb h).toReal = (h : ℝ) / ((h : ℝ) + 1) := by
    rw [zeroProb_eq, ENNReal.toReal_ofReal (by positivity)]
  rw [h1] at hsum
  have hpos : (posProb h).toReal = 1 / ((h : ℝ) + 1) := by
    have hden : (h : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hden] at hsum ⊢
    nlinarith [hsum]
  rw [← ENNReal.ofReal_toReal (posProb_ne_top h), hpos]

private theorem sum_signType_shift {α : Type*} [AddCommMonoid α] (f : ℤ → α) (x : ℤ) :
    ∑ ε : SignType, f (x + ε) = f (x + (-1)) + f (x + 0) + f (x + 1) := by
  rw [SignType.univ_eq]
  simp
  ac_rfl

private theorem tsum_node_add_inner (A B : IncrementTree → ℝ≥0∞) :
    ∑' t : IncrementTree, ∑' s : IncrementTree,
      weight t * (weight s * (A t + B s)) =
      (∑' t : IncrementTree, weight t * A t) +
        (∑' s : IncrementTree, weight s * B s) := by
  calc ∑' t : IncrementTree, ∑' s : IncrementTree, weight t * (weight s * (A t + B s))
      = ∑' t : IncrementTree, ∑' s : IncrementTree,
          ((weight t * A t) * weight s + weight t * (weight s * B s)) := by
          apply tsum_congr; intro t; apply tsum_congr; intro s; ring
    _ = ∑' t : IncrementTree,
          ((∑' s : IncrementTree, (weight t * A t) * weight s) +
            ∑' s : IncrementTree, weight t * (weight s * B s)) := by
          apply tsum_congr; intro t; rw [ENNReal.tsum_add]
    _ = ∑' t : IncrementTree,
          ((weight t * A t) * (∑' s : IncrementTree, weight s) +
            weight t * (∑' s : IncrementTree, weight s * B s)) := by
          apply tsum_congr; intro t
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    _ = ∑' t : IncrementTree,
          ((weight t * A t) * 1 + weight t * (∑' s : IncrementTree, weight s * B s)) := by
          rw [tsum_weight]
    _ = (∑' t : IncrementTree, weight t * A t) +
          (∑' t : IncrementTree, weight t) * (∑' s : IncrementTree, weight s * B s) := by
          rw [ENNReal.tsum_add]
          congr 1
          · simp_rw [mul_one]
          · rw [ENNReal.tsum_mul_right]
    _ = (∑' t : IncrementTree, weight t * A t) +
          (∑' s : IncrementTree, weight s * B s) := by
          rw [tsum_weight, one_mul]

private noncomputable def EY (q h : ℕ) (x : ℤ) : ℝ≥0∞ :=
  ∑' T : IncrementTree, weight T * (trappedLevelCount q T h x : ℝ≥0∞)

private theorem EY_le_EX (q h : ℕ) (x : ℤ) : EY q h x ≤ EX h := by
  unfold EY EX
  apply ENNReal.tsum_le_tsum
  intro T
  have hle : (trappedLevelCount q T h x : ℝ≥0∞) ≤ (levelCount T h : ℝ≥0∞) :=
    Nat.cast_le.mpr (trappedLevelCount_le_levelCount q T h x)
  gcongr

private theorem EY_ne_top (q h : ℕ) (x : ℤ) : EY q h x ≠ ∞ := by
  apply ne_top_of_le_ne_top (b := EX h) _ (EY_le_EX q h x)
  rw [EX_eq_one h]
  exact ENNReal.one_ne_top

private theorem EY_zero (q : ℕ) (x : ℤ) :
    EY q 0 x = if |x| < (q : ℤ) then 1 else 0 := by
  unfold EY
  have hzero : ∀ T : IncrementTree, (trappedLevelCount q T 0 x : ℝ≥0∞) =
      if |x| < (q : ℤ) then 1 else 0 := by
    intro T
    rw [trappedLevelCount_zero]
    split_ifs <;> simp
  simp_rw [hzero]
  by_cases hx : |x| < (q : ℤ)
  · simp_rw [ite_eq_left hx, mul_one]
    exact tsum_weight
  · simp_rw [ite_eq_right hx, mul_zero]
    simp

private theorem eq_inv_three_of_eq {S B : ℝ≥0∞} (hS : S ≠ ∞) (hB : B ≠ ∞)
    (h : B = 6⁻¹ * S + 2⁻¹ * B) : B = 3⁻¹ * S := by
  have h1 : 6⁻¹ * S ≠ ∞ := ENNReal.mul_ne_top (by simp) hS
  have h2 : 2⁻¹ * B ≠ ∞ := ENNReal.mul_ne_top (by simp) hB
  have h' := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add h1 h2, ENNReal.toReal_mul, ENNReal.toReal_mul] at h'
  have hsix : (6⁻¹ : ℝ≥0∞).toReal = 1 / 6 := by rw [ENNReal.toReal_inv]; norm_num
  have htwo : (2⁻¹ : ℝ≥0∞).toReal = 1 / 2 := by rw [ENNReal.toReal_inv]; norm_num
  rw [hsix, htwo] at h'
  have hB' : B.toReal = (1 / 3) * S.toReal := by linarith
  have hthree_eq : (3⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 3) := by
    rw [show (1 / 3 : ℝ) = (3 : ℝ)⁻¹ by norm_num,
      ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 3)]
    norm_num
  rw [← ENNReal.ofReal_toReal hB, ← ENNReal.ofReal_toReal hS, hB', hthree_eq]
  rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 3)]

private theorem EY_succ_of_lt (q h : ℕ) {x : ℤ} (hx : |x| < (q : ℤ)) :
    EY q (h + 1) x = 3⁻¹ * ∑ ε : SignType, EY q h (x + ε) := by
  have hnode : ∀ (ε : SignType) (t s : IncrementTree),
      (trappedLevelCount q (.node ε t s) (h + 1) x : ℝ≥0∞) =
        (trappedLevelCount q t h (x + ε) : ℝ≥0∞) +
          (trappedLevelCount q s (h + 1) x : ℝ≥0∞) := by
    intro ε t s
    rw [trappedLevelCount_succ_node, ite_eq_left hx]
    norm_cast
  have hrec : EY q (h + 1) x =
      6⁻¹ * (∑ ε : SignType, EY q h (x + ε) + 3 * EY q (h + 1) x) := by
    calc EY q (h + 1) x
        = 2⁻¹ * (trappedLevelCount q .nil (h + 1) x : ℝ≥0∞) +
            6⁻¹ * ∑' ε : SignType, ∑' t : IncrementTree, ∑' s : IncrementTree,
              weight t * (weight s *
                (trappedLevelCount q (.node ε t s) (h + 1) x : ℝ≥0∞)) :=
            tsum_weight_mul_split _
      _ = 6⁻¹ * ∑' ε : SignType, ∑' t : IncrementTree, ∑' s : IncrementTree,
              weight t * (weight s * ((trappedLevelCount q t h (x + ε) : ℝ≥0∞) +
                (trappedLevelCount q s (h + 1) x : ℝ≥0∞))) := by
            simp_rw [trappedLevelCount_succ_nil, Nat.cast_zero, mul_zero, zero_add, hnode]
      _ = 6⁻¹ * ∑' ε : SignType, (EY q h (x + ε) + EY q (h + 1) x) := by
            congr 1
            apply tsum_congr
            intro ε
            rw [tsum_node_add_inner]
            rfl
      _ = 6⁻¹ * (∑ ε : SignType, EY q h (x + ε) + 3 * EY q (h + 1) x) := by
            congr 1
            rw [ENNReal.tsum_add, tsum_signType_const, tsum_fintype]
  have hSfin : (∑ ε : SignType, EY q h (x + ε)) ≠ ∞ := by
    rw [ENNReal.sum_ne_top]
    intro ε _
    exact EY_ne_top q h (x + ε)
  have hrec' : EY q (h + 1) x =
      6⁻¹ * (∑ ε : SignType, EY q h (x + ε)) + 2⁻¹ * EY q (h + 1) x := by
    calc EY q (h + 1) x
        = 6⁻¹ * (∑ ε : SignType, EY q h (x + ε) + 3 * EY q (h + 1) x) := hrec
      _ = 6⁻¹ * (∑ ε : SignType, EY q h (x + ε)) + 6⁻¹ * (3 * EY q (h + 1) x) := by
            rw [mul_add]
      _ = 6⁻¹ * (∑ ε : SignType, EY q h (x + ε)) + 2⁻¹ * EY q (h + 1) x := by
            rw [← mul_assoc, mul_comm 6⁻¹ 3, three_mul_inv_six]
  exact eq_inv_three_of_eq hSfin (EY_ne_top q (h + 1) x) hrec'

private noncomputable def potential (q h : ℕ) (x : ℤ) : ℝ :=
  1 - (((x : ℝ) ^ 2 + 2 * (h : ℝ) / 3) / ((q : ℝ) ^ 2))

private theorem ofReal_max_zero_eq (a : ℝ) :
    ENNReal.ofReal (max a 0) = ENNReal.ofReal a := by
  rcases le_total a 0 with ha | ha
  · rw [max_eq_right ha, ENNReal.ofReal_of_nonpos ha, ENNReal.ofReal_zero]
  · rw [max_eq_left ha]

private theorem ofReal_avg_le_avg_ofReal (a₁ a₂ a₃ : ℝ) :
    ENNReal.ofReal ((a₁ + a₂ + a₃) / 3) ≤
      3⁻¹ * (ENNReal.ofReal a₁ + ENNReal.ofReal a₂ + ENNReal.ofReal a₃) := by
  by_cases hle : (a₁ + a₂ + a₃) / 3 ≤ 0
  · rw [ENNReal.ofReal_of_nonpos hle]
    exact zero_le
  · have hsum_le : (a₁ + a₂ + a₃) / 3 ≤
        (max a₁ 0 + max a₂ 0 + max a₃ 0) / 3 := by
      have h1 : a₁ ≤ max a₁ 0 := le_max_left _ _
      have h2 : a₂ ≤ max a₂ 0 := le_max_left _ _
      have h3 : a₃ ≤ max a₃ 0 := le_max_left _ _
      linarith
    calc ENNReal.ofReal ((a₁ + a₂ + a₃) / 3)
        ≤ ENNReal.ofReal ((max a₁ 0 + max a₂ 0 + max a₃ 0) / 3) :=
          ENNReal.ofReal_le_ofReal hsum_le
      _ = ENNReal.ofReal (max a₁ 0 + max a₂ 0 + max a₃ 0) / ENNReal.ofReal 3 := by
          rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 3)]
      _ = 3⁻¹ * (ENNReal.ofReal a₁ + ENNReal.ofReal a₂ + ENNReal.ofReal a₃) := by
          have h1 : 0 ≤ max a₁ 0 := le_max_right _ _
          have h2 : 0 ≤ max a₂ 0 := le_max_right _ _
          have h3 : 0 ≤ max a₃ 0 := le_max_right _ _
          rw [ENNReal.ofReal_add (by linarith) (by linarith)]
          rw [ENNReal.ofReal_add h1 h2]
          rw [ofReal_max_zero_eq a₁, ofReal_max_zero_eq a₂, ofReal_max_zero_eq a₃]
          have h3real : (3 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
          rw [show ENNReal.ofReal 3 = 3 by rw [h3real]; norm_num]
          rw [div_eq_mul_inv, mul_comm]

private theorem sum_signType_potential (q h : ℕ) (x : ℤ) :
    ∑ ε : SignType, potential q h (x + ε) = 3 * potential q (h + 1) x := by
  rw [sum_signType_shift]
  unfold potential
  push_cast
  ring

private theorem potential_nonpos_of_not_lt (q h : ℕ) (hq : 0 < q) {x : ℤ}
    (hx : ¬ |x| < (q : ℤ)) : potential q h x ≤ 0 := by
  unfold potential
  have hxge : (q : ℤ) ≤ |x| := by omega
  have hxreal : (q : ℝ) ≤ |(x : ℝ)| := by
    have : ((q : ℤ) : ℝ) ≤ (|x| : ℤ) := by exact_mod_cast hxge
    simpa [Int.cast_abs] using this
  have hqreal : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hq2pos : (0 : ℝ) < (q : ℝ) ^ 2 := by positivity
  have hsq : (q : ℝ) ^ 2 ≤ (x : ℝ) ^ 2 :=
    (sq_le_sq).mpr (by simpa [abs_of_pos hqreal] using hxreal)
  have hnum : (q : ℝ) ^ 2 ≤ (x : ℝ) ^ 2 + 2 * (h : ℝ) / 3 := by
    have : 0 ≤ 2 * (h : ℝ) / 3 := by positivity
    linarith
  have hdiv : 1 ≤ ((x : ℝ) ^ 2 + 2 * (h : ℝ) / 3) / (q : ℝ) ^ 2 :=
    (le_div_iff₀ hq2pos).mpr (by simpa using hnum)
  linarith

private theorem EY_ge_potential (q : ℕ) (hq : 0 < q) (h : ℕ) (x : ℤ) :
    ENNReal.ofReal (potential q h x) ≤ EY q h x := by
  induction h generalizing x with
  | zero =>
      by_cases hx : |x| < (q : ℤ)
      · rw [EY_zero]
        rw [ite_eq_left hx]
        have hqreal : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
        have hq2pos : (0 : ℝ) < (q : ℝ) ^ 2 := by positivity
        have hle : potential q 0 x ≤ 1 := by
          unfold potential
          have hnonneg : 0 ≤ ((x : ℝ) ^ 2 + 2 * ((0 : ℕ) : ℝ) / 3) / (q : ℝ) ^ 2 := by
            positivity
          linarith
        calc ENNReal.ofReal (potential q 0 x) ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal hle
          _ = 1 := ENNReal.ofReal_one
      · rw [EY_zero, ite_eq_right hx]
        rw [ENNReal.ofReal_of_nonpos (potential_nonpos_of_not_lt q 0 hq hx)]
  | succ h ih =>
      by_cases hx : |x| < (q : ℤ)
      · have hsum_pot : potential q h (x + (-1)) + potential q h (x + 0) + potential q h (x + 1) =
            3 * potential q (h + 1) x := by
          have := sum_signType_potential q h x
          rw [sum_signType_shift] at this
          exact this
        have hsum_ineq : ENNReal.ofReal (potential q (h + 1) x) ≤
            3⁻¹ * (ENNReal.ofReal (potential q h (x + (-1))) +
              ENNReal.ofReal (potential q h (x + 0)) +
              ENNReal.ofReal (potential q h (x + 1))) := by
          rw [show potential q (h + 1) x =
              (potential q h (x + (-1)) + potential q h (x + 0) + potential q h (x + 1)) / 3 by
            rw [hsum_pot]; ring]
          exact ofReal_avg_le_avg_ofReal _ _ _
        calc ENNReal.ofReal (potential q (h + 1) x)
            ≤ 3⁻¹ * (ENNReal.ofReal (potential q h (x + (-1))) +
                ENNReal.ofReal (potential q h (x + 0)) +
                ENNReal.ofReal (potential q h (x + 1))) := hsum_ineq
          _ ≤ 3⁻¹ * (EY q h (x + (-1)) + EY q h (x + 0) + EY q h (x + 1)) := by
                gcongr
                · exact ih (x + (-1))
                · exact ih (x + 0)
                · exact ih (x + 1)
          _ = EY q (h + 1) x := by
                rw [EY_succ_of_lt q h hx]
                rw [sum_signType_shift (fun y => EY q h y) x]
      · rw [show EY q (h + 1) x = 0 by
            unfold EY
            have hzero : ∀ T : IncrementTree, (trappedLevelCount q T (h + 1) x : ℝ≥0∞) = 0 := by
              intro T
              cases T with
              | nil => simp
              | node ε t s => rw [trappedLevelCount_succ_node, ite_eq_right hx]; simp
            simp_rw [hzero, mul_zero]
            simp]
        rw [ENNReal.ofReal_of_nonpos (potential_nonpos_of_not_lt q (h + 1) hq hx)]

private theorem tsum_finset_sum {ι α : Type*} (s : Finset ι) (f : ι → α → ℝ≥0∞) :
    ∑' a : α, ∑ i ∈ s, f i a = ∑ i ∈ s, ∑' a : α, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      rw [ENNReal.tsum_add, ih]

private theorem weighted_cs_real {ι : Type*} (s : Finset ι) (w z e : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * z i * e i) ^ 2 ≤
      (∑ i ∈ s, w i * z i ^ 2) * (∑ i ∈ s, w i * e i ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s
    (fun i => Real.sqrt (w i) * z i) (fun i => Real.sqrt (w i) * e i)
  have h1 : ∑ i ∈ s, (Real.sqrt (w i) * z i) * (Real.sqrt (w i) * e i) =
      ∑ i ∈ s, w i * z i * e i := by
    apply Finset.sum_congr rfl
    intro i hi
    have hsqrt : Real.sqrt (w i) * Real.sqrt (w i) = w i :=
      Real.mul_self_sqrt (hw i hi)
    calc (Real.sqrt (w i) * z i) * (Real.sqrt (w i) * e i)
        = (Real.sqrt (w i) * Real.sqrt (w i)) * (z i * e i) := by ring
      _ = w i * (z i * e i) := by rw [hsqrt]
      _ = w i * z i * e i := by ring
  have h2 : ∑ i ∈ s, (Real.sqrt (w i) * z i) ^ 2 = ∑ i ∈ s, w i * z i ^ 2 := by
    apply Finset.sum_congr rfl
    intro i hi
    have hsqrt : Real.sqrt (w i) * Real.sqrt (w i) = w i :=
      Real.mul_self_sqrt (hw i hi)
    calc (Real.sqrt (w i) * z i) ^ 2
        = (Real.sqrt (w i) * Real.sqrt (w i)) * z i ^ 2 := by ring
      _ = w i * z i ^ 2 := by rw [hsqrt]
  have h3 : ∑ i ∈ s, (Real.sqrt (w i) * e i) ^ 2 = ∑ i ∈ s, w i * e i ^ 2 := by
    apply Finset.sum_congr rfl
    intro i hi
    have hsqrt : Real.sqrt (w i) * Real.sqrt (w i) = w i :=
      Real.mul_self_sqrt (hw i hi)
    calc (Real.sqrt (w i) * e i) ^ 2
        = (Real.sqrt (w i) * Real.sqrt (w i)) * e i ^ 2 := by ring
      _ = w i * e i ^ 2 := by rw [hsqrt]
  rw [h1, h2, h3] at h
  exact h

private theorem weighted_cs_finset (s : Finset IncrementTree)
    (w z e : IncrementTree → ℝ≥0∞)
    (hw : ∀ i ∈ s, w i ≠ ∞) (hz : ∀ i ∈ s, z i ≠ ∞) (he : ∀ i ∈ s, e i ≠ ∞) :
    (∑ i ∈ s, w i * z i * e i) ^ 2 ≤
      (∑ i ∈ s, w i * z i ^ 2) * (∑ i ∈ s, w i * e i ^ 2) := by
  let wr : IncrementTree → ℝ := fun i => (w i).toReal
  let zr : IncrementTree → ℝ := fun i => (z i).toReal
  let er : IncrementTree → ℝ := fun i => (e i).toReal
  have hwr0 : ∀ i, 0 ≤ wr i := fun i => ENNReal.toReal_nonneg
  have hzr0 : ∀ i, 0 ≤ zr i := fun i => ENNReal.toReal_nonneg
  have her0 : ∀ i, 0 ≤ er i := fun i => ENNReal.toReal_nonneg
  have hterm1 : ∀ i ∈ s, w i * z i * e i = ENNReal.ofReal (wr i * zr i * er i) := by
    intro i hi
    have hwi : w i = ENNReal.ofReal (wr i) := (ENNReal.ofReal_toReal (hw i hi)).symm
    have hzi : z i = ENNReal.ofReal (zr i) := (ENNReal.ofReal_toReal (hz i hi)).symm
    have hei : e i = ENNReal.ofReal (er i) := (ENNReal.ofReal_toReal (he i hi)).symm
    rw [hwi, hzi, hei]
    rw [← ENNReal.ofReal_mul (hwr0 i),
      ← ENNReal.ofReal_mul (mul_nonneg (hwr0 i) (hzr0 i))]
  have hterm2 : ∀ i ∈ s, w i * z i ^ 2 = ENNReal.ofReal (wr i * zr i ^ 2) := by
    intro i hi
    have hwi : w i = ENNReal.ofReal (wr i) := (ENNReal.ofReal_toReal (hw i hi)).symm
    have hzi : z i = ENNReal.ofReal (zr i) := (ENNReal.ofReal_toReal (hz i hi)).symm
    rw [hwi, hzi, sq]
    rw [← ENNReal.ofReal_mul (hzr0 i)]
    rw [← ENNReal.ofReal_mul (hwr0 i)]
    congr 1
    ring
  have hterm3 : ∀ i ∈ s, w i * e i ^ 2 = ENNReal.ofReal (wr i * er i ^ 2) := by
    intro i hi
    have hwi : w i = ENNReal.ofReal (wr i) := (ENNReal.ofReal_toReal (hw i hi)).symm
    have hei : e i = ENNReal.ofReal (er i) := (ENNReal.ofReal_toReal (he i hi)).symm
    rw [hwi, hei, sq]
    rw [← ENNReal.ofReal_mul (her0 i)]
    rw [← ENNReal.ofReal_mul (hwr0 i)]
    congr 1
    ring
  have hsum1 : ∑ i ∈ s, w i * z i * e i =
      ENNReal.ofReal (∑ i ∈ s, wr i * zr i * er i) := by
    calc ∑ i ∈ s, w i * z i * e i
        = ∑ i ∈ s, ENNReal.ofReal (wr i * zr i * er i) :=
          Finset.sum_congr rfl hterm1
      _ = ENNReal.ofReal (∑ i ∈ s, wr i * zr i * er i) := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => by
            have h1 := hwr0 i; have h2 := hzr0 i; have h3 := her0 i
            positivity)]
  have hsum2 : ∑ i ∈ s, w i * z i ^ 2 =
      ENNReal.ofReal (∑ i ∈ s, wr i * zr i ^ 2) := by
    calc ∑ i ∈ s, w i * z i ^ 2
        = ∑ i ∈ s, ENNReal.ofReal (wr i * zr i ^ 2) :=
          Finset.sum_congr rfl hterm2
      _ = ENNReal.ofReal (∑ i ∈ s, wr i * zr i ^ 2) := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => by
            have h1 := hwr0 i; have h2 := hzr0 i
            positivity)]
  have hsum3 : ∑ i ∈ s, w i * e i ^ 2 =
      ENNReal.ofReal (∑ i ∈ s, wr i * er i ^ 2) := by
    calc ∑ i ∈ s, w i * e i ^ 2
        = ∑ i ∈ s, ENNReal.ofReal (wr i * er i ^ 2) :=
          Finset.sum_congr rfl hterm3
      _ = ENNReal.ofReal (∑ i ∈ s, wr i * er i ^ 2) := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => by
            have h1 := hwr0 i; have h2 := her0 i
            positivity)]
  rw [hsum1, hsum2, hsum3]
  have hA : 0 ≤ ∑ i ∈ s, wr i * zr i * er i := by
    apply Finset.sum_nonneg; intro i _
    have h1 := hwr0 i; have h2 := hzr0 i; have h3 := her0 i
    positivity
  have hB : 0 ≤ ∑ i ∈ s, wr i * zr i ^ 2 := by
    apply Finset.sum_nonneg; intro i _
    have h1 := hwr0 i; have h2 := hzr0 i
    positivity
  have hC : 0 ≤ ∑ i ∈ s, wr i * er i ^ 2 := by
    apply Finset.sum_nonneg; intro i _
    have h1 := hwr0 i; have h2 := her0 i
    positivity
  have hreal := weighted_cs_real s wr zr er (fun i _ => hwr0 i)
  rw [← ENNReal.ofReal_pow hA 2, ← ENNReal.ofReal_mul hB]
  exact ENNReal.ofReal_le_ofReal hreal

private theorem sq_tsum_eq_iSup_finset (f : IncrementTree → ℝ≥0∞) :
    (∑' i : IncrementTree, f i) ^ 2 =
      ⨆ s : Finset IncrementTree, (∑ i ∈ s, f i) ^ 2 := by
  have hL : ∑' i : IncrementTree, f i =
      ⨆ s : Finset IncrementTree, ∑ i ∈ s, f i := ENNReal.tsum_eq_iSup_sum
  rw [hL]
  apply le_antisymm
  · rw [sq, ENNReal.iSup_mul]
    apply iSup_le
    intro s
    rw [ENNReal.mul_iSup]
    apply iSup_le
    intro t
    refine le_iSup_of_le (s ∪ t) ?_
    have hs : ∑ i ∈ s, f i ≤ ∑ i ∈ s ∪ t, f i :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun _ _ _ => zero_le)
    have ht : ∑ i ∈ t, f i ≤ ∑ i ∈ s ∪ t, f i :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right (fun _ _ _ => zero_le)
    calc (∑ i ∈ s, f i) * (∑ i ∈ t, f i)
        ≤ (∑ i ∈ s ∪ t, f i) * (∑ i ∈ s ∪ t, f i) := by gcongr
      _ = (∑ i ∈ s ∪ t, f i) ^ 2 := by ring
  · apply iSup_le
    intro s
    have hle : ∑ i ∈ s, f i ≤ ⨆ s : Finset IncrementTree, ∑ i ∈ s, f i :=
      le_iSup (fun s : Finset IncrementTree => ∑ i ∈ s, f i) s
    gcongr

private theorem weighted_cs_tsum (w z e : IncrementTree → ℝ≥0∞)
    (hw : ∀ i, w i ≠ ∞) (hz : ∀ i, z i ≠ ∞) (he : ∀ i, e i ≠ ∞) :
    (∑' i, w i * z i * e i) ^ 2 ≤
      (∑' i, w i * z i ^ 2) * (∑' i, w i * e i ^ 2) := by
  rw [show (∑' i, w i * z i * e i) ^ 2 =
      ⨆ s : Finset IncrementTree, (∑ i ∈ s, w i * z i * e i) ^ 2 from sq_tsum_eq_iSup_finset _]
  apply iSup_le
  intro s
  have hcs := weighted_cs_finset s w z e
    (fun i _ => hw i) (fun i _ => hz i) (fun i _ => he i)
  have hU : ∑ i ∈ s, w i * z i ^ 2 ≤ ∑' i, w i * z i ^ 2 := ENNReal.sum_le_tsum s
  have hV : ∑ i ∈ s, w i * e i ^ 2 ≤ ∑' i, w i * e i ^ 2 := ENNReal.sum_le_tsum s
  calc (∑ i ∈ s, w i * z i * e i) ^ 2
      ≤ (∑ i ∈ s, w i * z i ^ 2) * (∑ i ∈ s, w i * e i ^ 2) := hcs
    _ ≤ (∑' i, w i * z i ^ 2) * (∑' i, w i * e i ^ 2) := by gcongr

private theorem half_span_bounds (q : ℕ) (hq : 2 ≤ q) :
    q ^ 2 ≤ 2 * ((q ^ 2 + 1) / 2) ∧
    q ^ 2 ≤ 2 * (q ^ 2 + 1 - (q ^ 2 + 1) / 2) ∧
    4 * (q ^ 2 + 1 - (q ^ 2 + 1) / 2) ≤ 3 * q ^ 2 := by
  have hq2 : 4 ≤ q ^ 2 := by nlinarith
  have hdiv := Nat.div_add_mod (q ^ 2 + 1) 2
  have hmod := Nat.mod_lt (q ^ 2 + 1) (by norm_num : 0 < 2)
  omega

/-- With probability of order at least `q ^ (-2)`, of order `q ^ 4` vertices are joined to the root
by a line with labels in `(-q, q)`. -/
theorem exists_le_tsum_trapCount : ∃ κ : ℝ, 0 < κ ∧ ∃ c : ℝ, 0 < c ∧ ∀ q : ℕ, 2 ≤ q →
    ENNReal.ofReal (c / q ^ 2) ≤
      ∑' T : IncrementTree, (if κ * (q : ℝ) ^ 4 ≤ T.trapCount q 0 then T.weight else 0) := by
  refine ⟨1 / 24, by norm_num, 1 / 1728, by norm_num, ?_⟩
  intro q hq
  have hqpos : 0 < q := by omega
  let h0 : ℕ := (q ^ 2 + 1) / 2
  let H : Finset ℕ := Finset.Icc h0 (q ^ 2)
  let Z : IncrementTree → ℕ := fun T => ∑ h ∈ H, trappedLevelCount q T h 0
  let Znn : IncrementTree → ℝ≥0∞ := fun T => (Z T : ℝ≥0∞)
  let A : ℝ := (1 / 24 : ℝ) * (q : ℝ) ^ 4
  let e : IncrementTree → ℝ≥0∞ := fun T => if A ≤ (Z T : ℝ) then 1 else 0
  let EZ : ℝ≥0∞ := ∑' T : IncrementTree, weight T * Znn T
  let EZZ : ℝ≥0∞ := ∑' T : IncrementTree, weight T * (Znn T) ^ 2
  let Elow : ℝ≥0∞ := ∑' T : IncrementTree,
    if (Z T : ℝ) < A then weight T * Znn T else 0
  let Ehigh : ℝ≥0∞ := ∑' T : IncrementTree, weight T * Znn T * e T
  let PZ : ℝ≥0∞ := ∑' T : IncrementTree, weight T * e T
  let Ppos : ℝ≥0∞ := ∑' T : IncrementTree, if 0 < Z T then weight T else 0
  have hspan := half_span_bounds q hq
  have h0_nat : q ^ 2 ≤ 2 * h0 := by simpa [h0] using hspan.1
  have hcard_nat1 : q ^ 2 ≤ 2 * H.card := by
    have hcard : H.card = q ^ 2 + 1 - h0 := by
      dsimp [H, h0]
      rw [Nat.card_Icc]
    rw [hcard]
    simpa [h0] using hspan.2.1
  have hcard_nat2 : 4 * H.card ≤ 3 * q ^ 2 := by
    have hcard : H.card = q ^ 2 + 1 - h0 := by
      dsimp [H, h0]
      rw [Nat.card_Icc]
    rw [hcard]
    simpa [h0] using hspan.2.2
  have h0_real : (q : ℝ) ^ 2 / 2 ≤ (h0 : ℝ) := by
    have hcast : ((q ^ 2 : ℕ) : ℝ) ≤ ((2 * h0 : ℕ) : ℝ) := by exact_mod_cast h0_nat
    push_cast at hcast
    linarith
  have hcard_real_ge : (q : ℝ) ^ 2 / 2 ≤ (H.card : ℝ) := by
    have hcast : ((q ^ 2 : ℕ) : ℝ) ≤ ((2 * H.card : ℕ) : ℝ) := by exact_mod_cast hcard_nat1
    push_cast at hcast
    linarith
  have hcard_real_le : (H.card : ℝ) ≤ 3 * (q : ℝ) ^ 2 / 4 := by
    have hcast : ((4 * H.card : ℕ) : ℝ) ≤ ((3 * q ^ 2 : ℕ) : ℝ) := by exact_mod_cast hcard_nat2
    push_cast at hcast
    linarith
  have hZ_le_trap : ∀ T : IncrementTree, Z T ≤ trapCount q T 0 := by
    intro T
    have hsub : H ⊆ Finset.range (q ^ 2 + 1) := by
      intro h hh
      rw [Finset.mem_Icc] at hh
      rw [Finset.mem_range]
      omega
    have hsumle : ∑ h ∈ H, trappedLevelCount q T h 0 ≤
        ∑ h ∈ Finset.range (q ^ 2 + 1), trappedLevelCount q T h 0 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    exact hsumle.trans (sum_trappedLevelCount_le_trapCount q T 0 (q ^ 2 + 1))
  have hEY_lower : ∀ h ∈ H, ENNReal.ofReal (1 / 3 : ℝ) ≤ EY q h 0 := by
    intro h hh
    have hhle : h ≤ q ^ 2 := (Finset.mem_Icc.mp hh).2
    have hpot := EY_ge_potential q hqpos h 0
    have hge : (1 / 3 : ℝ) ≤ potential q h 0 := by
      unfold potential
      have hq2pos : (0 : ℝ) < (q : ℝ) ^ 2 := by positivity
      have hh' : (h : ℝ) ≤ (q : ℝ) ^ 2 := by exact_mod_cast hhle
      have hnum : 2 * (h : ℝ) / 3 ≤ (2 / 3) * (q : ℝ) ^ 2 := by nlinarith
      have hle_div : (2 * (h : ℝ) / 3) / (q : ℝ) ^ 2 ≤ 2 / 3 := by
        calc (2 * (h : ℝ) / 3) / (q : ℝ) ^ 2 ≤ ((2 / 3) * (q : ℝ) ^ 2) / (q : ℝ) ^ 2 :=
              div_le_div_of_nonneg_right hnum (le_of_lt hq2pos)
          _ = 2 / 3 := by field_simp
      have hzero : ((0 : ℤ) : ℝ) ^ 2 = 0 := by norm_num
      rw [hzero, zero_add]
      linarith
    exact (ENNReal.ofReal_le_ofReal hge).trans hpot
  have hZcast : ∀ T : IncrementTree, Znn T =
      ∑ h ∈ H, (trappedLevelCount q T h 0 : ℝ≥0∞) := by
    intro T
    dsimp [Znn, Z]
    norm_cast
  have hEZ_eq : EZ = ∑ h ∈ H, EY q h 0 := by
    dsimp [EZ]
    calc ∑' T : IncrementTree, weight T * Znn T
        = ∑' T : IncrementTree, weight T * ∑ h ∈ H, (trappedLevelCount q T h 0 : ℝ≥0∞) := by
            apply tsum_congr; intro T; rw [hZcast T]
      _ = ∑' T : IncrementTree, ∑ h ∈ H, weight T * (trappedLevelCount q T h 0 : ℝ≥0∞) := by
            apply tsum_congr; intro T; rw [Finset.mul_sum]
      _ = ∑ h ∈ H, ∑' T : IncrementTree, weight T * (trappedLevelCount q T h 0 : ℝ≥0∞) :=
            tsum_finset_sum H (fun h T => weight T * (trappedLevelCount q T h 0 : ℝ≥0∞))
      _ = ∑ h ∈ H, EY q h 0 := rfl
  have hEZ_lower : ENNReal.ofReal ((q : ℝ) ^ 2 / 6) ≤ EZ := by
    rw [hEZ_eq]
    calc ENNReal.ofReal ((q : ℝ) ^ 2 / 6)
        ≤ ENNReal.ofReal ((H.card : ℝ) / 3) := by
          apply ENNReal.ofReal_le_ofReal
          linarith
      _ = ∑ h ∈ H, ENNReal.ofReal (1 / 3 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          rw [show (H.card : ℝ) / 3 = (H.card : ℝ) * (1 / 3) by ring]
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg H.card)]
          rw [show (H.card : ℝ≥0∞) = ENNReal.ofReal (H.card : ℝ) by rw [ENNReal.ofReal_natCast]]
      _ ≤ ∑ h ∈ H, EY q h 0 := by
          apply Finset.sum_le_sum
          intro h hh
          exact hEY_lower h hh
  have hZ_sq_le : ∀ T : IncrementTree, (Znn T) ^ 2 ≤
      ∑ h ∈ H, ∑ h' ∈ H, ((levelCount T h : ℝ≥0∞) * (levelCount T h' : ℝ≥0∞)) := by
    intro T
    have hle_nat : Z T ≤ ∑ h ∈ H, levelCount T h := by
      dsimp [Z]
      apply Finset.sum_le_sum
      intro h hh
      exact trappedLevelCount_le_levelCount q T h 0
    have hle : Znn T ≤ ∑ h ∈ H, (levelCount T h : ℝ≥0∞) := by
      dsimp [Znn]
      rw [← Nat.cast_sum]
      exact Nat.cast_le.mpr hle_nat
    calc (Znn T) ^ 2 ≤ (∑ h ∈ H, (levelCount T h : ℝ≥0∞)) ^ 2 := by gcongr
      _ = (∑ h ∈ H, (levelCount T h : ℝ≥0∞)) *
            (∑ h' ∈ H, (levelCount T h' : ℝ≥0∞)) := by ring
      _ = ∑ h ∈ H, ∑ h' ∈ H, (levelCount T h : ℝ≥0∞) * (levelCount T h' : ℝ≥0∞) := by
          rw [Finset.sum_mul_sum]
  have hEZZ_le_sum : EZZ ≤ ∑ h ∈ H, ∑ h' ∈ H, EXX h h' := by
    dsimp [EZZ]
    calc ∑' T : IncrementTree, weight T * (Znn T) ^ 2
        ≤ ∑' T : IncrementTree, weight T *
            ∑ h ∈ H, ∑ h' ∈ H, ((levelCount T h : ℝ≥0∞) * (levelCount T h' : ℝ≥0∞)) := by
            apply ENNReal.tsum_le_tsum
            intro T
            gcongr
            exact hZ_sq_le T
      _ = ∑' T : IncrementTree, ∑ h ∈ H, ∑ h' ∈ H,
            weight T * ((levelCount T h : ℝ≥0∞) * (levelCount T h' : ℝ≥0∞)) := by
            apply tsum_congr; intro T
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro h _
            rw [Finset.mul_sum]
      _ = ∑ h ∈ H, ∑ h' ∈ H, EXX h h' := by
            rw [show ∑' T : IncrementTree, ∑ h ∈ H, ∑ h' ∈ H,
                weight T * ((levelCount T h : ℝ≥0∞) * (levelCount T h' : ℝ≥0∞)) =
              ∑ h ∈ H, ∑' T : IncrementTree, ∑ h' ∈ H,
                weight T * ((levelCount T h : ℝ≥0∞) * (levelCount T h' : ℝ≥0∞)) from
              tsum_finset_sum H (fun h T => ∑ h' ∈ H,
                weight T * ((levelCount T h : ℝ≥0∞) * (levelCount T h' : ℝ≥0∞)))]
            apply Finset.sum_congr rfl; intro h _
            rw [show ∑' T : IncrementTree, ∑ h' ∈ H,
                weight T * ((levelCount T h : ℝ≥0∞) * (levelCount T h' : ℝ≥0∞)) =
              ∑ h' ∈ H, ∑' T : IncrementTree,
                weight T * ((levelCount T h : ℝ≥0∞) * (levelCount T h' : ℝ≥0∞)) from
              tsum_finset_sum H (fun h' T =>
                weight T * ((levelCount T h : ℝ≥0∞) * (levelCount T h' : ℝ≥0∞)))]
            rfl
  have hEZZ_bound : EZZ ≤ ENNReal.ofReal (12 * (q : ℝ) ^ 6) := by
    have hconst : ∀ h ∈ H, ∀ h' ∈ H, EXX h h' ≤ 1 + 2 * (q ^ 2 : ℝ≥0∞) := by
      intro h hh h' hh'
      have hmin : ((min h h' : ℕ) : ℝ≥0∞) ≤ (q : ℝ≥0∞) ^ 2 := by
        rw [← Nat.cast_pow]
        exact Nat.cast_le.mpr (le_trans (Nat.min_le_left h h') (Finset.mem_Icc.mp hh).2)
      exact (EXX_le h h').trans (by gcongr)
    have hsum_bound : ∑ h ∈ H, ∑ h' ∈ H, EXX h h' ≤
        (H.card : ℝ≥0∞) ^ 2 * ((1 : ℝ≥0∞) + 2 * (q ^ 2 : ℝ≥0∞)) := by
      calc ∑ h ∈ H, ∑ h' ∈ H, EXX h h'
          ≤ ∑ h ∈ H, ∑ h' ∈ H, ((1 : ℝ≥0∞) + 2 * (q ^ 2 : ℝ≥0∞)) := by
            apply Finset.sum_le_sum; intro h hh
            apply Finset.sum_le_sum; intro h' hh'
            exact hconst h hh h' hh'
        _ = (H.card : ℝ≥0∞) ^ 2 * ((1 : ℝ≥0∞) + 2 * (q ^ 2 : ℝ≥0∞)) := by
            rw [Finset.sum_const, Finset.sum_const]
            simp only [nsmul_eq_mul]
            ring
    have hrhs_eq : (H.card : ℝ≥0∞) ^ 2 * ((1 : ℝ≥0∞) + 2 * (q ^ 2 : ℝ≥0∞)) =
        ENNReal.ofReal (((H.card : ℝ) ^ 2) * (1 + 2 * (q : ℝ) ^ 2)) := by
      have h11 : (H.card : ℝ≥0∞) = ENNReal.ofReal (H.card : ℝ) := by rw [ENNReal.ofReal_natCast]
      have hq2 : (q : ℝ≥0∞) ^ 2 = ENNReal.ofReal ((q : ℝ) ^ 2) := by
        rw [← ENNReal.ofReal_natCast q, ← ENNReal.ofReal_pow (Nat.cast_nonneg q)]
      have hc : (1 : ℝ≥0∞) + 2 * (q : ℝ≥0∞) ^ 2 =
          ENNReal.ofReal (1 + 2 * (q : ℝ) ^ 2) := by
        rw [hq2, ← ENNReal.ofReal_one, ← ENNReal.ofReal_ofNat 2]
        rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
        rw [← ENNReal.ofReal_add (by norm_num) (by positivity)]
      rw [hc, h11, ← ENNReal.ofReal_pow (Nat.cast_nonneg H.card) 2]
      rw [← ENNReal.ofReal_mul (sq_nonneg (H.card : ℝ))]
    have hreal : ((H.card : ℝ) ^ 2) * (1 + 2 * (q : ℝ) ^ 2) ≤ 12 * (q : ℝ) ^ 6 := by
      have h1 : ((H.card : ℝ) ^ 2) ≤ (3 * (q : ℝ) ^ 2 / 4) ^ 2 := by
        have hHge : 0 ≤ (H.card : ℝ) := Nat.cast_nonneg _
        gcongr
      have h2 : 1 + 2 * (q : ℝ) ^ 2 ≤ 3 * (q : ℝ) ^ 2 := by
        have : (2 : ℝ) ≤ q := by exact_mod_cast hq
        nlinarith
      have h3 : (3 * (q : ℝ) ^ 2 / 4) ^ 2 * (3 * (q : ℝ) ^ 2) ≤ 12 * (q : ℝ) ^ 6 := by
        have hq6 : 0 ≤ (q : ℝ) ^ 6 := by positivity
        have heq : (3 * (q : ℝ) ^ 2 / 4) ^ 2 * (3 * (q : ℝ) ^ 2) =
            (27 / 16) * (q : ℝ) ^ 6 := by ring
        rw [heq]
        nlinarith [hq6]
      calc ((H.card : ℝ) ^ 2) * (1 + 2 * (q : ℝ) ^ 2)
          ≤ (3 * (q : ℝ) ^ 2 / 4) ^ 2 * (3 * (q : ℝ) ^ 2) := by gcongr
        _ ≤ 12 * (q : ℝ) ^ 6 := h3
    calc EZZ ≤ ∑ h ∈ H, ∑ h' ∈ H, EXX h h' := hEZZ_le_sum
      _ ≤ (H.card : ℝ≥0∞) ^ 2 * ((1 : ℝ≥0∞) + 2 * (q ^ 2 : ℝ≥0∞)) := hsum_bound
      _ = ENNReal.ofReal (((H.card : ℝ) ^ 2) * (1 + 2 * (q : ℝ) ^ 2)) := hrhs_eq
      _ ≤ ENNReal.ofReal (12 * (q : ℝ) ^ 6) := ENNReal.ofReal_le_ofReal hreal
  have hZpos_imp : ∀ T : IncrementTree, 0 < Z T → 0 < levelCount T h0 := by
    intro T hZT
    have hex : ∃ h ∈ H, 0 < trappedLevelCount q T h 0 := by
      by_contra hno
      have hZzero : Z T = 0 := by
        dsimp [Z]
        apply Finset.sum_eq_zero
        intro h hh
        exact Nat.eq_zero_of_not_pos (fun hpos => hno ⟨h, hh, hpos⟩)
      omega
    obtain ⟨h, hh, hY⟩ := hex
    have hX : 0 < levelCount T h :=
      lt_of_lt_of_le hY (trappedLevelCount_le_levelCount q T h 0)
    exact levelCount_pos_of_le T (Finset.mem_Icc.mp hh).1 hX
  have hPpos_le_posProb : Ppos ≤ posProb h0 := by
    dsimp [Ppos]
    apply ENNReal.tsum_le_tsum
    intro T
    by_cases hZT : 0 < Z T
    · have hX : 0 < levelCount T h0 := hZpos_imp T hZT
      rw [ite_eq_left hZT, ite_eq_left hX]
    · rw [ite_eq_right hZT]
      exact zero_le
  have hPpos_bound : Ppos ≤ ENNReal.ofReal (2 / (q : ℝ) ^ 2) := by
    have hpos_bound_real : 1 / ((h0 : ℝ) + 1) ≤ 2 / (q : ℝ) ^ 2 := by
      have hq2pos : (0 : ℝ) < (q : ℝ) ^ 2 := by positivity
      have hden : (0 : ℝ) < (h0 : ℝ) + 1 := by positivity
      rw [div_le_div_iff₀ hden hq2pos]
      nlinarith [h0_real]
    calc Ppos ≤ posProb h0 := hPpos_le_posProb
      _ = ENNReal.ofReal (1 / ((h0 : ℝ) + 1)) := posProb_eq h0
      _ ≤ ENNReal.ofReal (2 / (q : ℝ) ^ 2) := ENNReal.ofReal_le_ofReal hpos_bound_real
  have hApos : 0 < A := by dsimp [A]; positivity
  have hElow_bound : Elow ≤ ENNReal.ofReal ((q : ℝ) ^ 2 / 12) := by
    have hpoint : ∀ T : IncrementTree,
        (if (Z T : ℝ) < A then weight T * Znn T else 0) ≤
          ENNReal.ofReal A * (if 0 < Z T then weight T else 0) := by
      intro T
      by_cases hZT0 : Z T = 0
      · dsimp [Znn]
        rw [hZT0]
        simp
      · have hpos : 0 < Z T := Nat.pos_of_ne_zero hZT0
        by_cases hlt : (Z T : ℝ) < A
        · rw [ite_eq_left hlt, ite_eq_left hpos]
          have hcast : Znn T ≤ ENNReal.ofReal A := by
            dsimp [Znn]
            rw [← ENNReal.ofReal_natCast (Z T)]
            exact ENNReal.ofReal_le_ofReal (le_of_lt hlt)
          calc weight T * Znn T ≤ weight T * ENNReal.ofReal A := by gcongr
            _ = ENNReal.ofReal A * weight T := by rw [mul_comm]
        · rw [ite_eq_right hlt]
          exact zero_le
    calc Elow = ∑' T : IncrementTree,
            (if (Z T : ℝ) < A then weight T * Znn T else 0) := rfl
      _ ≤ ∑' T : IncrementTree,
            ENNReal.ofReal A * (if 0 < Z T then weight T else 0) := by
            apply ENNReal.tsum_le_tsum; intro T; exact hpoint T
      _ = ENNReal.ofReal A * Ppos := by
            rw [ENNReal.tsum_mul_left]
      _ ≤ ENNReal.ofReal A * ENNReal.ofReal (2 / (q : ℝ) ^ 2) := by gcongr
      _ = ENNReal.ofReal ((q : ℝ) ^ 2 / 12) := by
            rw [← ENNReal.ofReal_mul (le_of_lt hApos)]
            congr 1
            dsimp [A]
            have hqne : (q : ℝ) ≠ 0 := by positivity
            field_simp [hqne]
            ring
  have hEZ_split : EZ = Ehigh + Elow := by
    dsimp [EZ, Ehigh, Elow, e]
    rw [← ENNReal.tsum_add]
    apply tsum_congr
    intro T
    by_cases h : A ≤ (Z T : ℝ)
    · have hnot : ¬ (Z T : ℝ) < A := not_lt.mpr h
      rw [ite_eq_left h, ite_eq_right hnot]
      simp only [mul_one, add_zero]
    · have hlt : (Z T : ℝ) < A := lt_of_not_ge h
      rw [ite_eq_right h, ite_eq_left hlt]
      simp only [mul_zero, zero_add]
  have hEZ_ne_top : EZ ≠ ∞ := by
    rw [hEZ_eq]
    rw [ENNReal.sum_ne_top]
    intro h _
    exact ne_top_of_le_ne_top (by rw [EX_eq_one h]; exact ENNReal.one_ne_top) (EY_le_EX q h 0)
  have hEhigh_le_EZ : Ehigh ≤ EZ := by
    dsimp [Ehigh, EZ, e]
    apply ENNReal.tsum_le_tsum
    intro T
    split_ifs <;> simp
  have hElow_le_EZ : Elow ≤ EZ := by
    dsimp [Elow, EZ]
    apply ENNReal.tsum_le_tsum
    intro T
    split_ifs <;> simp
  have hEhigh_ne_top : Ehigh ≠ ∞ := ne_top_of_le_ne_top hEZ_ne_top hEhigh_le_EZ
  have hElow_ne_top : Elow ≠ ∞ := ne_top_of_le_ne_top hEZ_ne_top hElow_le_EZ
  have hPZ_le_one : PZ ≤ 1 := by
    dsimp [PZ]
    calc ∑' T : IncrementTree, weight T * e T
        ≤ ∑' T : IncrementTree, weight T := by
            apply ENNReal.tsum_le_tsum
            intro T
            dsimp [e]
            split_ifs <;> simp
      _ = 1 := tsum_weight
  have hPZ_ne_top : PZ ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hPZ_le_one
  have hEZZ_ne_top : EZZ ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hEZZ_bound
  have hElow_real : Elow.toReal ≤ (q : ℝ) ^ 2 / 12 := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hElow_bound
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  have hEhigh_real : (q : ℝ) ^ 2 / 12 ≤ Ehigh.toReal := by
    have hsum_fin : Ehigh + Elow ≠ ∞ := ENNReal.add_ne_top.mpr ⟨hEhigh_ne_top, hElow_ne_top⟩
    have hM : ENNReal.ofReal ((q : ℝ) ^ 2 / 6) ≤ Ehigh + Elow := by
      rw [← hEZ_split]; exact hEZ_lower
    have hM_real : (q : ℝ) ^ 2 / 6 ≤ Ehigh.toReal + Elow.toReal := by
      have := ENNReal.toReal_mono hsum_fin hM
      rwa [ENNReal.toReal_add hEhigh_ne_top hElow_ne_top,
        ENNReal.toReal_ofReal (by positivity)] at this
    linarith
  have hEhigh_ge : ENNReal.ofReal ((q : ℝ) ^ 2 / 12) ≤ Ehigh := by
    rw [← ENNReal.ofReal_toReal hEhigh_ne_top]
    exact ENNReal.ofReal_le_ofReal hEhigh_real
  have hCS : Ehigh ^ 2 ≤ EZZ * PZ := by
    have hcs := weighted_cs_tsum (fun T => weight T) Znn e
      (fun T => weight_ne_top T) (fun T => ENNReal.natCast_ne_top _) (fun T => by
        dsimp [e]; split_ifs <;> simp)
    have hcs' : Ehigh ^ 2 ≤ EZZ * (∑' T : IncrementTree, weight T * e T ^ 2) := by
      simpa [Ehigh, EZZ] using hcs
    have he2 : ∀ T : IncrementTree, e T ^ 2 = e T := by
      intro T; dsimp [e]; split_ifs <;> simp
    have hpe : (∑' T : IncrementTree, weight T * e T ^ 2) = PZ := by
      apply tsum_congr; intro T; rw [he2 T]
    rwa [hpe] at hcs'
  have hCS_real : (Ehigh.toReal) ^ 2 ≤ EZZ.toReal * PZ.toReal := by
    have hfin : EZZ * PZ ≠ ∞ := ENNReal.mul_ne_top hEZZ_ne_top hPZ_ne_top
    have h := ENNReal.toReal_mono hfin hCS
    rw [ENNReal.toReal_pow, ENNReal.toReal_mul] at h
    exact h
  have hEZZ_real : EZZ.toReal ≤ 12 * (q : ℝ) ^ 6 := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hEZZ_bound
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  have hPZ_lower : ENNReal.ofReal (1 / (1728 * (q : ℝ) ^ 2)) ≤ PZ := by
    have hsquare : ((q : ℝ) ^ 2 / 12) ^ 2 ≤ Ehigh.toReal ^ 2 := by
      have hnonneg : 0 ≤ (q : ℝ) ^ 2 / 12 := by positivity
      gcongr
    have hprod : ((q : ℝ) ^ 2 / 12) ^ 2 ≤ (12 * (q : ℝ) ^ 6) * PZ.toReal := by
      calc ((q : ℝ) ^ 2 / 12) ^ 2 ≤ Ehigh.toReal ^ 2 := hsquare
        _ ≤ EZZ.toReal * PZ.toReal := hCS_real
        _ ≤ (12 * (q : ℝ) ^ 6) * PZ.toReal := by gcongr
    have hqposreal : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqpos
    have hPZ_real_lower : 1 / (1728 * (q : ℝ) ^ 2) ≤ PZ.toReal := by
      have hden : (0 : ℝ) < 12 * (q : ℝ) ^ 6 := by positivity
      have hprod' : ((q : ℝ) ^ 2 / 12) ^ 2 ≤ PZ.toReal * (12 * (q : ℝ) ^ 6) := by
        rw [mul_comm]; exact hprod
      have hdiv := (div_le_iff₀ hden).mpr hprod'
      have heq : ((q : ℝ) ^ 2 / 12) ^ 2 / (12 * (q : ℝ) ^ 6) =
          1 / (1728 * (q : ℝ) ^ 2) := by
        have hq2ne : (q : ℝ) ^ 2 ≠ 0 := by positivity
        field_simp [hqposreal.ne', hq2ne]
        ring
      rwa [heq] at hdiv
    rw [← ENNReal.ofReal_toReal hPZ_ne_top]
    exact ENNReal.ofReal_le_ofReal hPZ_real_lower
  have hPZ_le_target : PZ ≤ ∑' T : IncrementTree,
      (if (1 / 24 : ℝ) * (q : ℝ) ^ 4 ≤ (T.trapCount q 0 : ℝ) then weight T else 0) := by
    dsimp [PZ, e]
    apply ENNReal.tsum_le_tsum
    intro T
    by_cases h : A ≤ (Z T : ℝ)
    · have hle : A ≤ (trapCount q T 0 : ℝ) := by
        have hcast : (Z T : ℝ) ≤ (trapCount q T 0 : ℝ) := by exact_mod_cast hZ_le_trap T
        exact le_trans h hcast
      rw [ite_eq_left h, ite_eq_left hle]
      simp
    · rw [ite_eq_right h]
      simp
  have hfinal_aux : ENNReal.ofReal ((1 / 1728 : ℝ) / (q : ℝ) ^ 2) ≤
      ∑' T : IncrementTree,
        (if (1 / 24 : ℝ) * (q : ℝ) ^ 4 ≤ (T.trapCount q 0 : ℝ) then weight T else 0) := by
    have h := hPZ_lower.trans hPZ_le_target
    have heq : (1 / 1728 : ℝ) / (q : ℝ) ^ 2 = 1 / (1728 * (q : ℝ) ^ 2) := by
      have hqne : (q : ℝ) ≠ 0 := by positivity
      field_simp [hqne]
    rwa [heq]
  simpa [A] using hfinal_aux

end IncrementTree

end BrownianMap

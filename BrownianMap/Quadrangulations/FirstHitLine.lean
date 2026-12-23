/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Quadrangulations.FreeTreeEstimates
public import BrownianMap.Quadrangulations.Trap
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# The first-hit line of a level and the vertices near it

For an increment tree whose root has label `x`, the first-hit line consists of the vertices whose
label is the first `0` on their ancestral line. `hitCount` counts these vertices and `hitProd` takes
a product over the subtrees they carry. The identity `tsum_hitCount_eq_hitProd` says that, given the
number of vertices on this line, the unordered family of the subtrees they carry is a family of
independent free trees. Two tail estimates follow: a small first-hit line combined with a descent
below the level is unlikely, and a large first-hit line combined with few vertices near the level is
very unlikely. -/

@[expose] public section

open scoped ENNReal

namespace BrownianMap

namespace IncrementTree

/-- The number of vertices whose label is the first `0` on their ancestral line, when the root has
label `x`. -/
def hitCount : IncrementTree → ℕ → ℕ
  | _, 0 => 1
  | .nil, _ + 1 => 0
  | .node ε t s, x + 1 => hitCount t ((x : ℤ) + 1 + ε).toNat + hitCount s (x + 1)

/-- The product of `f` over the subtrees of the vertices whose label is the first `0` on their
ancestral line. -/
noncomputable def hitProd (f : IncrementTree → ℝ≥0∞) : IncrementTree → ℕ → ℝ≥0∞
  | T, 0 => f T
  | .nil, _ + 1 => 1
  | .node ε t s, x + 1 => hitProd f t ((x : ℤ) + 1 + ε).toNat * hitProd f s (x + 1)

/-! ### Auxiliary results -/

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
      ∑' x : Unit ⊕ (SignType × IncrementTree × IncrementTree),
        F (incrementTreeEquiv.symm x) := by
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

private noncomputable def heightMass (N : ℕ) : ℝ≥0∞ :=
  ∑' T : IncrementTree, if T.height ≤ N then weight T else 0

private theorem heightMass_zero : heightMass 0 = 2⁻¹ := by
  rw [show heightMass 0 = ∑' T : IncrementTree,
    (if T.height ≤ 0 then weight T else 0) from rfl]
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

private theorem heightMass_succ (N : ℕ) :
    heightMass (N + 1) = 2⁻¹ + 2⁻¹ * (heightMass N * heightMass N) := by
  rw [show heightMass (N + 1) = ∑' T : IncrementTree,
    (if T.height ≤ N + 1 then weight T else 0) from rfl]
  rw [tsum_incrementTree]
  have hnil : (if (BinaryTree.nil : IncrementTree).height ≤ N + 1 then weight BinaryTree.nil
      else 0) =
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
      6⁻¹ * (heightMass N * heightMass N) := by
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

private theorem heightMass_le_one : ∀ N : ℕ, heightMass N ≤ 1
  | 0 => by rw [heightMass_zero]; norm_num
  | N + 1 => by
      rw [heightMass_succ]
      have hN := heightMass_le_one N
      have hsq : heightMass N * heightMass N ≤ 1 := by
        calc heightMass N * heightMass N ≤ 1 * 1 := by gcongr
          _ = 1 := by norm_num
      calc 2⁻¹ + 2⁻¹ * (heightMass N * heightMass N) ≤ 2⁻¹ + 2⁻¹ * 1 := by gcongr
        _ = 1 := by rw [mul_one, half_add_half]

private theorem weight_tsum_eq_one : ∑' T : IncrementTree, T.weight = 1 := by
  let S : ℝ≥0∞ := ∑' T : IncrementTree, T.weight
  have hS_le_one : S ≤ 1 := by
    calc S = ∑' T : IncrementTree, T.weight := rfl
      _ = ⨆ N : ℕ, heightMass N := by
            rw [tsum_eq_iSup_htrunc]
            rfl
      _ ≤ 1 := by apply iSup_le; exact heightMass_le_one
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

/-- The number of vertices of the tree cut at the first hits, when the root has label `x`. -/
private def prunedSize : IncrementTree → ℕ → ℕ
  | _, 0 => 0
  | .nil, _ + 1 => 0
  | .node ε t s, x + 1 =>
      1 + prunedSize t ((x : ℤ) + 1 + ε).toNat + prunedSize s (x + 1)

private noncomputable def weightHitProdSum (f : IncrementTree → ℝ≥0∞) (x M k : ℕ) : ℝ≥0∞ :=
  ∑' T : IncrementTree,
    if T.prunedSize x = M ∧ T.hitCount x = k then T.weight * hitProd f T x else 0

private noncomputable def weightSumPruned (x M k : ℕ) : ℝ≥0∞ :=
  ∑' T : IncrementTree,
    if T.prunedSize x = M ∧ T.hitCount x = k then T.weight else 0

private theorem hitCount_eq_zero_imp_hitProd_eq_one (f : IncrementTree → ℝ≥0∞) :
    ∀ (T : IncrementTree) (x : ℕ), T.hitCount x = 0 → hitProd f T x = 1 := by
  intro T
  induction T with
  | nil =>
    intro x hx
    cases x with
    | zero => simp [hitCount] at hx
    | succ x => simp [hitProd]
  | node ε t s iht ihs =>
    intro x hx
    cases x with
    | zero => simp [hitCount] at hx
    | succ x =>
      simp only [hitCount, Nat.add_eq_zero_iff] at hx
      simp [hitProd, iht _ hx.1, ihs _ hx.2]

private theorem prunedSize_succ_eq_zero_iff (T : IncrementTree) (x : ℕ) :
    T.prunedSize (x + 1) = 0 ↔ T = .nil := by
  cases T with
  | nil => simp [prunedSize]
  | node ε t s => simp [prunedSize]

private theorem hitCount_pos_iff_not_allPos (T : IncrementTree) (x : ℕ) :
    1 ≤ T.hitCount x ↔ ¬ T.AllPos x := by
  induction T generalizing x with
  | nil =>
    cases x with
    | zero => simp [hitCount, AllPos]
    | succ x => simp [hitCount, allPos_nil]
  | node ε t s iht ihs =>
    cases x with
    | zero =>
      have h0 : ¬ AllPos (.node ε t s) 0 := by
        intro h
        have hmem : (0 : ℤ) ∈ vertexLabels (.node ε t s) 0 := self_mem_vertexLabels _ 0
        have := h 0 hmem
        omega
      simp [hitCount, h0]
    | succ x =>
      have hcast : ((((x : ℤ) + 1 + ε).toNat : ℕ) : ℤ) = ((x + 1 : ℕ) : ℤ) + ε := by
        have hnonneg : 0 ≤ (x : ℤ) + 1 + ε := by
          cases ε <;> simp <;> omega
        rw [Int.toNat_of_nonneg hnonneg]
        push_cast
        ring
      have h1 : 1 ≤ hitCount t ((x : ℤ) + 1 + ε).toNat ↔
          ¬ AllPos t (((x + 1 : ℕ) : ℤ) + ε) := by
        rw [iht ((x : ℤ) + 1 + ε).toNat, hcast]
      have h2 : 1 ≤ hitCount s (x + 1) ↔ ¬ AllPos s (((x + 1 : ℕ) : ℤ)) :=
        ihs (x + 1)
      have hab : 1 ≤ hitCount t ((x : ℤ) + 1 + ε).toNat + hitCount s (x + 1) ↔
          1 ≤ hitCount t ((x : ℤ) + 1 + ε).toNat ∨ 1 ≤ hitCount s (x + 1) := by omega
      rw [hitCount, hab, h1, h2, allPos_node, not_and_or]

private theorem ite_one_mul_ite_one (P Q : Prop) [Decidable P] [Decidable Q] :
    ((if P then (1 : ℝ≥0∞) else 0) * (if Q then 1 else 0)) = if P ∧ Q then 1 else 0 := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

private theorem hitProd_allPos (s : ℕ) (T : IncrementTree) (x : ℕ) :
    hitProd (fun U => if U.AllPos (s : ℤ) then 1 else 0) T x =
      if T.AllPos ((x : ℤ) + (s : ℤ)) then 1 else 0 := by
  induction T generalizing x with
  | nil =>
    cases x with
    | zero => simp [hitProd]
    | succ x =>
      have hpos : 0 < ((x : ℤ) + 1 + (s : ℤ)) := by positivity
      simp [hitProd, allPos_nil, hpos]
  | node ε t s' iht ihs =>
    cases x with
    | zero => simp [hitProd]
    | succ x =>
      have hcast : ((((x : ℤ) + 1 + ε).toNat : ℕ) : ℤ) = (x : ℤ) + 1 + ε := by
        apply Int.toNat_of_nonneg
        cases ε <;> simp <;> omega
      rw [hitProd, iht, ihs, ite_one_mul_ite_one]
      have harg : ((((x : ℤ) + 1 + ε).toNat : ℕ) : ℤ) + (s : ℤ) =
          ((x + 1 : ℕ) : ℤ) + (s : ℤ) + ε := by
        rw [hcast]
        push_cast
        ring
      have hrewrite : AllPos t ((((x : ℤ) + 1 + ε).toNat : ℕ) + (s : ℤ)) ↔
          AllPos t (((x + 1 : ℕ) : ℤ) + (s : ℤ) + ε) := by
        rw [harg]
      simp only [hrewrite, allPos_node]

private theorem tsum_finset_sum {α β : Type*} (s : Finset α) (f : α → β → ℝ≥0∞) :
    ∑' b, ∑ a ∈ s, f a b = ∑ a ∈ s, ∑' b, f a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : ∀ b, ∑ x ∈ insert a s, f x b = f a b + ∑ x ∈ s, f x b :=
      fun b => Finset.sum_insert ha
    have h2 : ∑ x ∈ insert a s, ∑' b, f x b =
        (∑' b, f a b) + ∑ x ∈ s, ∑' b, f x b := Finset.sum_insert ha
    simp_rw [h1]
    rw [ENNReal.tsum_add, ih, h2]

private theorem sum_pair_split {α β : Type*} (F : α → ℝ≥0∞) (G : β → ℝ≥0∞)
    (p1 q1 : α → ℕ) (p2 q2 : β → ℕ) (M k : ℕ) :
    ∑' a : α, ∑' b : β,
      (if p1 a + p2 b = M ∧ q1 a + q2 b = k then F a * G b else 0) =
    ∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (k + 1),
      (∑' a : α, if p1 a = i ∧ q1 a = j then F a else 0) *
      (∑' b : β, if p2 b = M - i ∧ q2 b = k - j then G b else 0) := by
  have hpoint : ∀ (a : α) (b : β),
      (if p1 a + p2 b = M ∧ q1 a + q2 b = k then F a * G b else 0) =
      ∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (k + 1),
        (if p1 a = i ∧ q1 a = j ∧ p2 b = M - i ∧ q2 b = k - j then F a * G b else 0) := by
    intro a b
    by_cases h : p1 a + p2 b = M ∧ q1 a + q2 b = k
    · rw [ite_eq_left h]
      have hi : p1 a ∈ Finset.range (M + 1) := by
        rw [Finset.mem_range]
        omega
      have hj : q1 a ∈ Finset.range (k + 1) := by
        rw [Finset.mem_range]
        omega
      rw [Finset.sum_eq_single (p1 a)]
      · rw [Finset.sum_eq_single (q1 a)]
        · have h1 : p2 b = M - p1 a := by omega
          have h2 : q2 b = k - q1 a := by omega
          simp [h1, h2]
        · intro j hj' hjne
          have hne : q1 a ≠ j := fun h' => hjne h'.symm
          simp [hne]
        · intro hnot
          exact absurd hj hnot
      · intro i hi' hine
        have hne : p1 a ≠ i := fun h' => hine h'.symm
        simp [hne]
      · intro hnot
        exact absurd hi hnot
    · rw [ite_eq_right h]
      symm
      apply Finset.sum_eq_zero
      intro i hi
      apply Finset.sum_eq_zero
      intro j hj
      rw [ite_eq_right]
      intro hcon
      have hi_le : i ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      apply h
      constructor <;> omega
  simp_rw [hpoint]
  have h1 : ∀ a : α,
      (∑' b : β, ∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (k + 1),
        (if p1 a = i ∧ q1 a = j ∧ p2 b = M - i ∧ q2 b = k - j then F a * G b else 0)) =
      ∑ i ∈ Finset.range (M + 1), ∑' b : β, ∑ j ∈ Finset.range (k + 1),
        (if p1 a = i ∧ q1 a = j ∧ p2 b = M - i ∧ q2 b = k - j then F a * G b else 0) :=
    fun a => tsum_finset_sum (Finset.range (M + 1)) (fun i b => ∑ j ∈ Finset.range (k + 1),
      (if p1 a = i ∧ q1 a = j ∧ p2 b = M - i ∧ q2 b = k - j then F a * G b else 0))
  simp_rw [h1]
  rw [tsum_finset_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have h2 : ∀ a : α,
      (∑' b : β, ∑ j ∈ Finset.range (k + 1),
        (if p1 a = i ∧ q1 a = j ∧ p2 b = M - i ∧ q2 b = k - j then F a * G b else 0)) =
      ∑ j ∈ Finset.range (k + 1), ∑' b : β,
        (if p1 a = i ∧ q1 a = j ∧ p2 b = M - i ∧ q2 b = k - j then F a * G b else 0) :=
    fun a => tsum_finset_sum (Finset.range (k + 1)) (fun j b =>
      (if p1 a = i ∧ q1 a = j ∧ p2 b = M - i ∧ q2 b = k - j then F a * G b else 0))
  simp_rw [h2]
  rw [tsum_finset_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hfac : (∑' a : α, ∑' b : β,
      (if p1 a = i ∧ q1 a = j ∧ p2 b = M - i ∧ q2 b = k - j then F a * G b else 0)) =
      (∑' a : α, if p1 a = i ∧ q1 a = j then F a else 0) *
      (∑' b : β, if p2 b = M - i ∧ q2 b = k - j then G b else 0) := by
    rw [← ENNReal.tsum_mul_right]
    apply tsum_congr
    intro a
    rw [← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro b
    by_cases h1 : p1 a = i ∧ q1 a = j <;> by_cases h2 : p2 b = M - i ∧ q2 b = k - j <;>
      simp [h1, h2]
  exact hfac

private theorem prunedSize_node_cond (ε : SignType) (t s : IncrementTree) (x M k : ℕ) :
    (prunedSize (BinaryTree.node ε t s) (x + 1) = M + 1 ∧
        hitCount (BinaryTree.node ε t s) (x + 1) = k) ↔
      (t.prunedSize ((x : ℤ) + 1 + ε).toNat + s.prunedSize (x + 1) = M ∧
        t.hitCount ((x : ℤ) + 1 + ε).toNat + s.hitCount (x + 1) = k) := by
  simp only [prunedSize, hitCount]
  constructor <;> intro h <;> constructor <;> omega

private theorem weightSumPruned_node (x M k : ℕ) :
    weightSumPruned (x + 1) (M + 1) k =
      ∑' ε : SignType, 6⁻¹ *
        ∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (k + 1),
          weightSumPruned ((x : ℤ) + 1 + ε).toNat i j *
          weightSumPruned (x + 1) (M - i) (k - j) := by
  rw [weightSumPruned, tsum_incrementTree]
  have hnil : (if prunedSize (BinaryTree.nil : IncrementTree) (x + 1) = M + 1 ∧
      hitCount (BinaryTree.nil : IncrementTree) (x + 1) = k then
        weight (BinaryTree.nil : IncrementTree) else 0) = 0 :=
    ite_eq_right (by simp [prunedSize])
  rw [hnil, zero_add]
  have hterm : ∀ (ε : SignType) (t s : IncrementTree),
      (if prunedSize (BinaryTree.node ε t s) (x + 1) = M + 1 ∧
          hitCount (BinaryTree.node ε t s) (x + 1) = k then
            weight (BinaryTree.node ε t s) else 0) =
      (if t.prunedSize ((x : ℤ) + 1 + ε).toNat + s.prunedSize (x + 1) = M ∧
          t.hitCount ((x : ℤ) + 1 + ε).toNat + s.hitCount (x + 1) = k then
        6⁻¹ * (t.weight * s.weight) else 0) := by
    intro ε t s
    have hiff := prunedSize_node_cond ε t s x M k
    by_cases h : t.prunedSize ((x : ℤ) + 1 + ε).toNat + s.prunedSize (x + 1) = M ∧
        t.hitCount ((x : ℤ) + 1 + ε).toNat + s.hitCount (x + 1) = k
    · have h' : prunedSize (BinaryTree.node ε t s) (x + 1) = M + 1 ∧
          hitCount (BinaryTree.node ε t s) (x + 1) = k := hiff.mpr h
      rw [ite_eq_left h', ite_eq_left h, weight_node]
    · have h' : ¬ (prunedSize (BinaryTree.node ε t s) (x + 1) = M + 1 ∧
          hitCount (BinaryTree.node ε t s) (x + 1) = k) := fun hc => h (hiff.mp hc)
      rw [ite_eq_right h', ite_eq_right h]
  simp_rw [hterm]
  apply tsum_congr
  intro ε
  calc
    (∑' t : IncrementTree, ∑' s : IncrementTree,
        (if t.prunedSize ((x : ℤ) + 1 + ε).toNat + s.prunedSize (x + 1) = M ∧
            t.hitCount ((x : ℤ) + 1 + ε).toNat + s.hitCount (x + 1) = k then
          6⁻¹ * (t.weight * s.weight) else 0))
        = ∑' t : IncrementTree, ∑' s : IncrementTree,
            6⁻¹ * (if t.prunedSize ((x : ℤ) + 1 + ε).toNat + s.prunedSize (x + 1) = M ∧
              t.hitCount ((x : ℤ) + 1 + ε).toNat + s.hitCount (x + 1) = k then
              t.weight * s.weight else 0) := by
          apply tsum_congr; intro t
          apply tsum_congr; intro s
          by_cases h : t.prunedSize ((x : ℤ) + 1 + ε).toNat + s.prunedSize (x + 1) = M ∧
              t.hitCount ((x : ℤ) + 1 + ε).toNat + s.hitCount (x + 1) = k <;>
            simp [h]
    _ = 6⁻¹ * ∑' t : IncrementTree, ∑' s : IncrementTree,
          (if t.prunedSize ((x : ℤ) + 1 + ε).toNat + s.prunedSize (x + 1) = M ∧
            t.hitCount ((x : ℤ) + 1 + ε).toNat + s.hitCount (x + 1) = k then
            t.weight * s.weight else 0) := by
          simp_rw [ENNReal.tsum_mul_left]
    _ = 6⁻¹ * ∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (k + 1),
          (∑' t : IncrementTree,
            if t.prunedSize ((x : ℤ) + 1 + ε).toNat = i ∧
              t.hitCount ((x : ℤ) + 1 + ε).toNat = j then t.weight else 0) *
          (∑' s : IncrementTree,
            if s.prunedSize (x + 1) = M - i ∧ s.hitCount (x + 1) = k - j then s.weight else 0) := by
          congr 1
          exact sum_pair_split (fun t : IncrementTree => t.weight)
            (fun s : IncrementTree => s.weight)
            (fun t : IncrementTree => t.prunedSize ((x : ℤ) + 1 + ε).toNat)
            (fun t : IncrementTree => t.hitCount ((x : ℤ) + 1 + ε).toNat)
            (fun s : IncrementTree => s.prunedSize (x + 1))
            (fun s : IncrementTree => s.hitCount (x + 1)) M k
    _ = 6⁻¹ * ∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (k + 1),
          weightSumPruned ((x : ℤ) + 1 + ε).toNat i j *
          weightSumPruned (x + 1) (M - i) (k - j) := rfl

private theorem weightHitProdSum_node (f : IncrementTree → ℝ≥0∞) (x M k : ℕ) :
    weightHitProdSum f (x + 1) (M + 1) k =
      ∑' ε : SignType, 6⁻¹ *
        ∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (k + 1),
          weightHitProdSum f ((x : ℤ) + 1 + ε).toNat i j *
          weightHitProdSum f (x + 1) (M - i) (k - j) := by
  rw [weightHitProdSum, tsum_incrementTree]
  have hnil : (if prunedSize (BinaryTree.nil : IncrementTree) (x + 1) = M + 1 ∧
      hitCount (BinaryTree.nil : IncrementTree) (x + 1) = k then
        weight (BinaryTree.nil : IncrementTree) * hitProd f BinaryTree.nil (x + 1) else 0) = 0 :=
    ite_eq_right (by simp [prunedSize])
  rw [hnil, zero_add]
  have hterm : ∀ (ε : SignType) (t s : IncrementTree),
      (if prunedSize (BinaryTree.node ε t s) (x + 1) = M + 1 ∧
          hitCount (BinaryTree.node ε t s) (x + 1) = k then
            weight (BinaryTree.node ε t s) * hitProd f (BinaryTree.node ε t s) (x + 1) else 0) =
      (if t.prunedSize ((x : ℤ) + 1 + ε).toNat + s.prunedSize (x + 1) = M ∧
          t.hitCount ((x : ℤ) + 1 + ε).toNat + s.hitCount (x + 1) = k then
        6⁻¹ * ((t.weight * hitProd f t ((x : ℤ) + 1 + ε).toNat) *
          (s.weight * hitProd f s (x + 1))) else 0) := by
    intro ε t s
    have hiff := prunedSize_node_cond ε t s x M k
    by_cases h : t.prunedSize ((x : ℤ) + 1 + ε).toNat + s.prunedSize (x + 1) = M ∧
        t.hitCount ((x : ℤ) + 1 + ε).toNat + s.hitCount (x + 1) = k
    · have h' : prunedSize (BinaryTree.node ε t s) (x + 1) = M + 1 ∧
          hitCount (BinaryTree.node ε t s) (x + 1) = k := hiff.mpr h
      rw [ite_eq_left h', ite_eq_left h, weight_node, hitProd]
      ac_rfl
    · have h' : ¬ (prunedSize (BinaryTree.node ε t s) (x + 1) = M + 1 ∧
          hitCount (BinaryTree.node ε t s) (x + 1) = k) := fun hc => h (hiff.mp hc)
      rw [ite_eq_right h', ite_eq_right h]
  simp_rw [hterm]
  apply tsum_congr
  intro ε
  let F : IncrementTree → ℝ≥0∞ := fun t => t.weight * hitProd f t ((x : ℤ) + 1 + ε).toNat
  let G : IncrementTree → ℝ≥0∞ := fun s => s.weight * hitProd f s (x + 1)
  have hrew : (∑' t : IncrementTree, ∑' s : IncrementTree,
      (if t.prunedSize ((x : ℤ) + 1 + ε).toNat + s.prunedSize (x + 1) = M ∧
          t.hitCount ((x : ℤ) + 1 + ε).toNat + s.hitCount (x + 1) = k then
        6⁻¹ * ((t.weight * hitProd f t ((x : ℤ) + 1 + ε).toNat) *
          (s.weight * hitProd f s (x + 1))) else 0)) =
      ∑' t : IncrementTree, ∑' s : IncrementTree,
        6⁻¹ * (if t.prunedSize ((x : ℤ) + 1 + ε).toNat + s.prunedSize (x + 1) = M ∧
          t.hitCount ((x : ℤ) + 1 + ε).toNat + s.hitCount (x + 1) = k then
          F t * G s else 0) := by
        apply tsum_congr; intro t
        apply tsum_congr; intro s
        by_cases h : t.prunedSize ((x : ℤ) + 1 + ε).toNat + s.prunedSize (x + 1) = M ∧
            t.hitCount ((x : ℤ) + 1 + ε).toNat + s.hitCount (x + 1) = k <;>
          simp [h, F, G]
  calc
    (∑' t : IncrementTree, ∑' s : IncrementTree,
      (if t.prunedSize ((x : ℤ) + 1 + ε).toNat + s.prunedSize (x + 1) = M ∧
          t.hitCount ((x : ℤ) + 1 + ε).toNat + s.hitCount (x + 1) = k then
        6⁻¹ * ((t.weight * hitProd f t ((x : ℤ) + 1 + ε).toNat) *
          (s.weight * hitProd f s (x + 1))) else 0))
        = ∑' t : IncrementTree, ∑' s : IncrementTree,
            6⁻¹ * (if t.prunedSize ((x : ℤ) + 1 + ε).toNat + s.prunedSize (x + 1) = M ∧
              t.hitCount ((x : ℤ) + 1 + ε).toNat + s.hitCount (x + 1) = k then
              F t * G s else 0) := hrew
    _ = 6⁻¹ * ∑' t : IncrementTree, ∑' s : IncrementTree,
          (if t.prunedSize ((x : ℤ) + 1 + ε).toNat + s.prunedSize (x + 1) = M ∧
            t.hitCount ((x : ℤ) + 1 + ε).toNat + s.hitCount (x + 1) = k then
            F t * G s else 0) := by
          simp_rw [ENNReal.tsum_mul_left]
    _ = 6⁻¹ * ∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (k + 1),
          (∑' t : IncrementTree,
            if t.prunedSize ((x : ℤ) + 1 + ε).toNat = i ∧
              t.hitCount ((x : ℤ) + 1 + ε).toNat = j then F t else 0) *
          (∑' s : IncrementTree,
            if s.prunedSize (x + 1) = M - i ∧ s.hitCount (x + 1) = k - j then G s else 0) := by
          congr 1
          exact sum_pair_split F G
            (fun t => t.prunedSize ((x : ℤ) + 1 + ε).toNat)
            (fun t => t.hitCount ((x : ℤ) + 1 + ε).toNat)
            (fun s => s.prunedSize (x + 1)) (fun s => s.hitCount (x + 1)) M k
    _ = 6⁻¹ * ∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (k + 1),
          weightHitProdSum f ((x : ℤ) + 1 + ε).toNat i j *
          weightHitProdSum f (x + 1) (M - i) (k - j) := rfl

private theorem factor_E_pow_node {ι : Type*} (E : ℝ≥0∞) (M k : ℕ)
    (A B : ι → ℕ → ℕ → ℝ≥0∞) :
    (∑' ε : ι, 6⁻¹ * ∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (k + 1),
      (E ^ j * A ε i j) * (E ^ (k - j) * B ε i j)) =
    E ^ k * (∑' ε : ι, 6⁻¹ * ∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (k + 1),
      A ε i j * B ε i j) := by
  have hinner : ∀ (ε : ι) (i : ℕ), i ∈ Finset.range (M + 1) →
      (∑ j ∈ Finset.range (k + 1),
        (E ^ j * A ε i j) * (E ^ (k - j) * B ε i j)) =
      E ^ k * ∑ j ∈ Finset.range (k + 1), A ε i j * B ε i j := by
    intro ε i hi
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    calc (E ^ j * A ε i j) * (E ^ (k - j) * B ε i j)
        = (E ^ j * E ^ (k - j)) * (A ε i j * B ε i j) := by ac_rfl
      _ = E ^ k * (A ε i j * B ε i j) := by
            rw [← pow_add, Nat.add_sub_of_le hjle]
  have h1 : ∀ ε : ι,
      (∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (k + 1),
        (E ^ j * A ε i j) * (E ^ (k - j) * B ε i j)) =
      E ^ k * ∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (k + 1),
        A ε i j * B ε i j := by
    intro ε
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    exact hinner ε i hi
  simp_rw [h1]
  have h2 : ∀ ε : ι,
      6⁻¹ * (E ^ k * ∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (k + 1),
        A ε i j * B ε i j) =
      E ^ k * (6⁻¹ * ∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (k + 1),
        A ε i j * B ε i j) := by
    intro ε; ac_rfl
  simp_rw [h2]
  rw [ENNReal.tsum_mul_left]

private theorem weightHitProdSum_eq (f : IncrementTree → ℝ≥0∞) :
    ∀ M : ℕ, ∀ x k : ℕ,
      weightHitProdSum f x M k =
        (∑' T : IncrementTree, T.weight * f T) ^ k * weightSumPruned x M k := by
  intro M
  induction M using Nat.strongRecOn with
  | ind M ih =>
    intro x k
    match M with
    | 0 =>
      cases x with
      | zero =>
        by_cases hk : k = 1
        · subst k
          have hL : weightHitProdSum f 0 0 1 =
              ∑' T : IncrementTree, T.weight * f T := by
            simp [weightHitProdSum, prunedSize, hitCount, hitProd]
          have hR : weightSumPruned 0 0 1 = 1 := by
            simp [weightSumPruned, prunedSize, hitCount, weight_tsum_eq_one]
          rw [hL, hR, pow_one, mul_one]
        · have hk1 : (1 : ℕ) ≠ k := fun h => hk h.symm
          have hL : weightHitProdSum f 0 0 k = 0 := by
            simp [weightHitProdSum, prunedSize, hitCount, hk1]
          have hR : weightSumPruned 0 0 k = 0 := by
            simp [weightSumPruned, prunedSize, hitCount, hk1]
          rw [hL, hR, mul_zero]
      | succ x =>
        have hL : weightHitProdSum f (x + 1) 0 k = if k = 0 then 2⁻¹ else 0 := by
          rw [weightHitProdSum, tsum_eq_single (BinaryTree.nil : IncrementTree)]
          · by_cases hk : k = 0
            · have hk' : (0 : ℕ) = k := hk.symm
              have hcond : prunedSize (BinaryTree.nil : IncrementTree) (x + 1) = 0 ∧
                  hitCount (BinaryTree.nil : IncrementTree) (x + 1) = k := by
                simp [prunedSize, hitCount, hk']
              rw [ite_eq_left hcond, ite_eq_left hk]
              simp [hitProd, weight_nil]
            · have hk' : ¬ ((0 : ℕ) = k) := fun h => hk h.symm
              have hcond : ¬ (prunedSize (BinaryTree.nil : IncrementTree) (x + 1) = 0 ∧
                  hitCount (BinaryTree.nil : IncrementTree) (x + 1) = k) := by
                simp [prunedSize, hitCount, hk']
              rw [ite_eq_right hcond, ite_eq_right hk]
          · intro T hT
            have hne : prunedSize T (x + 1) ≠ 0 := by
              intro h
              exact hT ((prunedSize_succ_eq_zero_iff T x).mp h)
            simp [hne]
        have hR : weightSumPruned (x + 1) 0 k = if k = 0 then 2⁻¹ else 0 := by
          rw [weightSumPruned, tsum_eq_single (BinaryTree.nil : IncrementTree)]
          · by_cases hk : k = 0
            · have hk' : (0 : ℕ) = k := hk.symm
              have hcond : prunedSize (BinaryTree.nil : IncrementTree) (x + 1) = 0 ∧
                  hitCount (BinaryTree.nil : IncrementTree) (x + 1) = k := by
                simp [prunedSize, hitCount, hk']
              rw [ite_eq_left hcond, ite_eq_left hk]
              simp [weight_nil]
            · have hk' : ¬ ((0 : ℕ) = k) := fun h => hk h.symm
              have hcond : ¬ (prunedSize (BinaryTree.nil : IncrementTree) (x + 1) = 0 ∧
                  hitCount (BinaryTree.nil : IncrementTree) (x + 1) = k) := by
                simp [prunedSize, hitCount, hk']
              rw [ite_eq_right hcond, ite_eq_right hk]
          · intro T hT
            have hne : prunedSize T (x + 1) ≠ 0 := by
              intro h
              exact hT ((prunedSize_succ_eq_zero_iff T x).mp h)
            simp [hne]
        rw [hL, hR]
        by_cases hk : k = 0
        · subst k; simp
        · simp [hk]
    | M + 1 =>
      cases x with
      | zero =>
        have hL : weightHitProdSum f 0 (M + 1) k = 0 := by
          simp [weightHitProdSum, prunedSize]
        have hR : weightSumPruned 0 (M + 1) k = 0 := by
          simp [weightSumPruned, prunedSize]
        rw [hL, hR, mul_zero]
      | succ x =>
        let E : ℝ≥0∞ := ∑' T : IncrementTree, T.weight * f T
        change weightHitProdSum f (x + 1) (M + 1) k =
          E ^ k * weightSumPruned (x + 1) (M + 1) k
        rw [weightHitProdSum_node, weightSumPruned_node]
        have hinner : ∀ ε : SignType,
            (∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (k + 1),
              weightHitProdSum f ((x : ℤ) + 1 + ε).toNat i j *
              weightHitProdSum f (x + 1) (M - i) (k - j)) =
            (∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (k + 1),
              (E ^ j * weightSumPruned ((x : ℤ) + 1 + ε).toNat i j) *
              (E ^ (k - j) * weightSumPruned (x + 1) (M - i) (k - j))) := by
          intro ε
          apply Finset.sum_congr rfl
          intro i hi
          apply Finset.sum_congr rfl
          intro j hj
          have hi' : i < M + 1 := Finset.mem_range.mp hi
          have hM : M - i < M + 1 := by omega
          rw [ih i hi' ((x : ℤ) + 1 + ε).toNat j,
            ih (M - i) hM (x + 1) (k - j)]
        simp_rw [hinner]
        exact factor_E_pow_node (ι := SignType) E M k
          (fun (ε : SignType) (i j : ℕ) => weightSumPruned ((x : ℤ) + 1 + ε).toNat i j)
          (fun (_ε : SignType) (i j : ℕ) => weightSumPruned (x + 1) (M - i) (k - j))

private theorem tsum_eq_tsum_prunedSize (a : IncrementTree → ℝ≥0∞) (x k : ℕ) :
    (∑' T : IncrementTree, if T.hitCount x = k then a T else 0) =
    ∑' M : ℕ, ∑' T : IncrementTree,
      if T.prunedSize x = M ∧ T.hitCount x = k then a T else 0 := by
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro T
  by_cases hk : T.hitCount x = k
  · rw [tsum_eq_single (T.prunedSize x)]
    · simp [hk]
    · intro M hM
      have hne : T.prunedSize x ≠ M := fun h => hM h.symm
      simp [hne]
  · simp [hk]

/-- **First-hit line.** Given the number `k` of vertices of the first-hit line, the mean of the
product of `f` over their subtrees is the `k`-th power of the mean of `f` over the free trees: as an
unordered family, these subtrees are independent free trees. -/
theorem tsum_hitCount_eq_hitProd (f : IncrementTree → ℝ≥0∞) (x k : ℕ) :
    ∑' T : IncrementTree, (if T.hitCount x = k then T.weight * hitProd f T x else 0) =
      (∑' T : IncrementTree, T.weight * f T) ^ k *
        ∑' T : IncrementTree, if T.hitCount x = k then T.weight else 0 := by
  calc
    ∑' T : IncrementTree, (if T.hitCount x = k then T.weight * hitProd f T x else 0)
        = ∑' M : ℕ, weightHitProdSum f x M k :=
          tsum_eq_tsum_prunedSize (fun T => T.weight * hitProd f T x) x k
    _ = ∑' M : ℕ, (∑' T : IncrementTree, T.weight * f T) ^ k * weightSumPruned x M k := by
          apply tsum_congr
          intro M
          exact weightHitProdSum_eq f M x k
    _ = (∑' T : IncrementTree, T.weight * f T) ^ k *
          ∑' M : ℕ, weightSumPruned x M k := by
          rw [ENNReal.tsum_mul_left]
    _ = (∑' T : IncrementTree, T.weight * f T) ^ k *
          ∑' T : IncrementTree, if T.hitCount x = k then T.weight else 0 := by
          congr 1
          dsimp only [weightSumPruned]
          exact (tsum_eq_tsum_prunedSize (fun T => T.weight) x k).symm

/-- The number of vertices `v` with `P (label of v) (least label on the ancestral line of v)`, when
the root has label `x` and `m` is the least label before the root. -/
def countLine (P : ℤ → ℤ → Prop) [∀ y m, Decidable (P y m)] : IncrementTree → ℤ → ℤ → ℕ
  | .nil, x, m => if P x (min m x) then 1 else 0
  | .node ε t s, x, m => countLine P t (x + ε) (min m x) + countLine P s x m

/-- The number of vertices of label less than `q` whose ancestral line has its least label in `(-q,
0]`. -/
def nearZeroCount (q : ℕ) (T : IncrementTree) (x : ℕ) : ℕ :=
  T.countLine (fun y m => -(q : ℤ) < m ∧ m ≤ 0 ∧ y < q) x x

private noncomputable def hitWeightSum (x k : ℕ) : ℝ≥0∞ :=
  ∑' T : IncrementTree, if T.hitCount x = k then T.weight else 0

private noncomputable def hitNotAllPosWeightSum (x s k : ℕ) : ℝ≥0∞ :=
  ∑' T : IncrementTree,
    if T.hitCount x = k ∧ ¬ T.AllPos ((x : ℤ) + (s : ℤ)) then T.weight else 0

private theorem hitWeightSum_le_one (x k : ℕ) : hitWeightSum x k ≤ 1 := by
  calc hitWeightSum x k = ∑' T : IncrementTree, (if T.hitCount x = k then T.weight else 0) := rfl
    _ ≤ ∑' T : IncrementTree, T.weight := by
          apply ENNReal.tsum_le_tsum
          intro T
          split_ifs <;> simp
    _ = 1 := weight_tsum_eq_one

private theorem hitWeightSum_eq_hitProd_add_hitNotAllPos (s x k : ℕ) :
    hitWeightSum x k =
      (∑' T : IncrementTree, if T.hitCount x = k then
        T.weight * hitProd (fun U => if U.AllPos (s : ℤ) then 1 else 0) T x else 0) +
      hitNotAllPosWeightSum x s k := by
  unfold hitWeightSum hitNotAllPosWeightSum
  rw [← ENNReal.tsum_add]
  apply tsum_congr
  intro T
  by_cases hk : T.hitCount x = k
  · rw [ite_eq_left hk]
    have hp := hitProd_allPos s T x
    by_cases hpos : T.AllPos ((x : ℤ) + (s : ℤ))
    · simp [hk, hp, hpos]
    · simp [hk, hp, hpos]
  · simp [hk]

private theorem one_sub_pow_le_mul {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    1 - (1 - p) ^ k ≤ k * p := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hnonneg : 0 ≤ 1 - p := by linarith
    have hpow_le : (1 - p) ^ k ≤ 1 := pow_le_one₀ hnonneg (by linarith)
    have hpow_succ : (1 - p) ^ (k + 1) = (1 - p) ^ k * (1 - p) := pow_succ _ _
    have hkey : 1 - (1 - p) ^ (k + 1) = (1 - (1 - p) ^ k) + (1 - p) ^ k * p := by
      rw [hpow_succ]; ring
    have hmul : (1 - p) ^ k * p ≤ 1 * p := mul_le_mul_of_nonneg_right hpow_le hp0
    rw [hkey]
    push_cast
    linarith

private theorem two_div_succ_mul_le_one (s : ℕ) (hs : 1 ≤ s) :
    2 / (((s : ℝ) + 1) * ((s : ℝ) + 2)) ≤ 1 := by
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  rw [div_le_one (by positivity)]
  nlinarith [hs']

private theorem two_div_succ_mul_le (s : ℕ) (hs : 1 ≤ s) :
    2 / (((s : ℝ) + 1) * ((s : ℝ) + 2)) ≤ 2 / (s : ℝ) ^ 2 := by
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hden1 : (0 : ℝ) < ((s : ℝ) + 1) * ((s : ℝ) + 2) := by positivity
  have hden2 : (0 : ℝ) < (s : ℝ) ^ 2 := by positivity
  rw [div_le_div_iff₀ hden1 hden2]
  nlinarith [hs']

private theorem hitNotAllPosWeightSum_le
    (hnot : ∀ y : ℕ, ∑' T : IncrementTree, (if T.AllPos (y : ℤ) then 0 else T.weight) =
      ENNReal.ofReal (2 / (((y : ℝ) + 1) * ((y : ℝ) + 2))))
    (s x k : ℕ) (hs : 1 ≤ s) :
    hitNotAllPosWeightSum x s k ≤
      ENNReal.ofReal ((k : ℝ) * (2 / (((s : ℝ) + 1) * ((s : ℝ) + 2)))) * hitWeightSum x k := by
  let f : IncrementTree → ℝ≥0∞ := fun U => if U.AllPos (s : ℤ) then 1 else 0
  let E : ℝ≥0∞ := ∑' T : IncrementTree, T.weight * f T
  let pR : ℝ := 2 / (((s : ℝ) + 1) * ((s : ℝ) + 2))
  let p : ℝ≥0∞ := ENNReal.ofReal pR
  have hpR0 : 0 ≤ pR := by positivity
  have hpR1 : pR ≤ 1 := two_div_succ_mul_le_one s hs
  have hE_add : E + p = 1 := by
    have hsplit : E + (∑' T : IncrementTree, if T.AllPos (s : ℤ) then 0 else T.weight) = 1 := by
      rw [← ENNReal.tsum_add, ← weight_tsum_eq_one]
      apply tsum_congr
      intro T
      by_cases h : T.AllPos (s : ℤ) <;> simp [f, h]
    rw [hnot s] at hsplit
    simpa [p, pR] using hsplit
  have hE_le : E ≤ 1 := by
    rw [← hE_add]
    exact le_self_add
  have hE_eq : E = ENNReal.ofReal (1 - pR) := by
    have hp_ne : p ≠ ∞ := by simp [p]
    have hsub : E = 1 - p := ENNReal.eq_sub_of_add_eq hp_ne hE_add
    rw [hsub]
    calc (1 : ℝ≥0∞) - p = ENNReal.ofReal 1 - ENNReal.ofReal pR := by rw [ENNReal.ofReal_one]
      _ = ENNReal.ofReal (1 - pR) := (ENNReal.ofReal_sub 1 hpR0).symm
  have hPk_le : hitWeightSum x k ≤ 1 := hitWeightSum_le_one x k
  have hPk_ne : hitWeightSum x k ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hPk_le
  have hEpow_le : E ^ k ≤ 1 := by
    calc E ^ k ≤ 1 ^ k := pow_le_pow_left' hE_le k
      _ = 1 := one_pow k
  have hEpow_ne : E ^ k ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hEpow_le
  have hP_eq : hitWeightSum x k =
      E ^ k * hitWeightSum x k + hitNotAllPosWeightSum x s k := by
    calc hitWeightSum x k
        = (∑' T : IncrementTree, if T.hitCount x = k then
            T.weight * hitProd f T x else 0) + hitNotAllPosWeightSum x s k :=
            hitWeightSum_eq_hitProd_add_hitNotAllPos s x k
      _ = E ^ k * hitWeightSum x k + hitNotAllPosWeightSum x s k := by
            rw [tsum_hitCount_eq_hitProd f x k]
            rfl
  have hSk_sub : hitNotAllPosWeightSum x s k =
      hitWeightSum x k - E ^ k * hitWeightSum x k := by
    have hcomm : hitWeightSum x k =
        hitNotAllPosWeightSum x s k + E ^ k * hitWeightSum x k := by
      calc hitWeightSum x k =
          E ^ k * hitWeightSum x k + hitNotAllPosWeightSum x s k := hP_eq
        _ = hitNotAllPosWeightSum x s k + E ^ k * hitWeightSum x k := add_comm _ _
    exact (ENNReal.sub_eq_of_eq_add (ENNReal.mul_ne_top hEpow_ne hPk_ne) hcomm).symm
  have hSk_eq : hitNotAllPosWeightSum x s k =
      (1 - E ^ k) * hitWeightSum x k := by
    rw [hSk_sub, ENNReal.sub_mul (fun _ _ => hPk_ne), one_mul]
  rw [hSk_eq]
  have hEpow_eq : E ^ k = ENNReal.ofReal ((1 - pR) ^ k) := by
    rw [hE_eq, ← ENNReal.ofReal_pow (by linarith)]
  have h1_sub : (1 : ℝ≥0∞) - E ^ k = ENNReal.ofReal (1 - (1 - pR) ^ k) := by
    rw [hEpow_eq, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_sub 1 (pow_nonneg (by linarith) k)).symm
  have hbern : 1 - (1 - pR) ^ k ≤ k * pR := one_sub_pow_le_mul hpR0 hpR1 k
  have h1_le : 1 - E ^ k ≤ ENNReal.ofReal ((k : ℝ) * pR) := by
    rw [h1_sub]
    exact ENNReal.ofReal_le_ofReal hbern
  calc (1 - E ^ k) * hitWeightSum x k
      ≤ ENNReal.ofReal ((k : ℝ) * pR) * hitWeightSum x k :=
        mul_le_mul_left h1_le (hitWeightSum x k)
    _ = ENNReal.ofReal ((k : ℝ) * (2 / (((s : ℝ) + 1) * ((s : ℝ) + 2)))) *
          hitWeightSum x k := rfl

private theorem sum_Icc_indicator (h N : ℕ) (a : ℝ≥0∞) (P : Prop) [Decidable P] :
    (if 1 ≤ h ∧ h ≤ N ∧ P then a else 0) =
    ∑ k ∈ Finset.Icc 1 N, (if h = k ∧ P then a else 0) := by
  by_cases hh : 1 ≤ h ∧ h ≤ N
  · by_cases hP : P
    · have hmem : h ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr hh
      have hcond : 1 ≤ h ∧ h ≤ N ∧ P := ⟨hh.1, hh.2, hP⟩
      rw [ite_eq_left hcond]
      rw [Finset.sum_eq_single h]
      · simp [hP]
      · intro k hk hne
        have : h ≠ k := Ne.symm hne
        simp [this]
      · intro hnot
        exact absurd hmem hnot
    · have hcond : ¬ (1 ≤ h ∧ h ≤ N ∧ P) := fun hc => hP hc.2.2
      rw [ite_eq_right hcond, Finset.sum_eq_zero]
      intro k hk
      simp [hP]
  · have hcond : ¬ (1 ≤ h ∧ h ≤ N ∧ P) := fun hc => hh ⟨hc.1, hc.2.1⟩
    rw [ite_eq_right hcond, Finset.sum_eq_zero]
    intro k hk
    have hne : h ≠ k := by
      intro heq
      exact hh (by
        have hk' := Finset.mem_Icc.mp hk
        rw [heq]
        exact hk')
    simp [hne]

private theorem sum_Icc_hitWeightSum (x N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, hitWeightSum x k =
    ∑' T : IncrementTree, (if 1 ≤ T.hitCount x ∧ T.hitCount x ≤ N then T.weight else 0) := by
  unfold hitWeightSum
  rw [← tsum_finset_sum (Finset.Icc 1 N) (fun k (T : IncrementTree) =>
    if T.hitCount x = k then T.weight else 0)]
  apply tsum_congr
  intro T
  have h := sum_Icc_indicator (T.hitCount x) N T.weight True
  simp only [and_true] at h
  exact h.symm

private theorem tsum_hitCount_le_descent_le_of_not_allPos
    (hnot : ∀ y : ℕ, ∑' T : IncrementTree, (if T.AllPos (y : ℤ) then 0 else T.weight) =
      ENNReal.ofReal (2 / (((y : ℝ) + 1) * ((y : ℝ) + 2))))
    (x s N : ℕ) (hx : 1 ≤ x) (hs : 1 ≤ s) :
    ∑' T : IncrementTree,
      (if 1 ≤ T.hitCount x ∧ T.hitCount x ≤ N ∧ ¬ T.AllPos (x + s) then T.weight else 0) ≤
      ENNReal.ofReal (4 * N / (x ^ 2 * s ^ 2)) := by
  have hLHS_eq : (∑' T : IncrementTree,
      (if 1 ≤ T.hitCount x ∧ T.hitCount x ≤ N ∧ ¬ T.AllPos ((x : ℤ) + (s : ℤ)) then
        T.weight else 0)) =
      ∑ k ∈ Finset.Icc 1 N, hitNotAllPosWeightSum x s k := by
    unfold hitNotAllPosWeightSum
    rw [← tsum_finset_sum (Finset.Icc 1 N) (fun k (T : IncrementTree) =>
      if T.hitCount x = k ∧ ¬ T.AllPos ((x : ℤ) + (s : ℤ)) then T.weight else 0)]
    apply tsum_congr
    intro T
    exact sum_Icc_indicator (T.hitCount x) N T.weight
      (¬ T.AllPos ((x : ℤ) + (s : ℤ)))
  rw [show (∑' T : IncrementTree,
      (if 1 ≤ T.hitCount x ∧ T.hitCount x ≤ N ∧ ¬ T.AllPos (x + s) then T.weight else 0)) =
      ∑' T : IncrementTree,
      (if 1 ≤ T.hitCount x ∧ T.hitCount x ≤ N ∧ ¬ T.AllPos ((x : ℤ) + (s : ℤ)) then
        T.weight else 0) from rfl]
  rw [hLHS_eq]
  calc ∑ k ∈ Finset.Icc 1 N, hitNotAllPosWeightSum x s k
      ≤ ∑ k ∈ Finset.Icc 1 N,
          ENNReal.ofReal ((k : ℝ) * (2 / (((s : ℝ) + 1) * ((s : ℝ) + 2)))) *
            hitWeightSum x k := by
            apply Finset.sum_le_sum
            intro k hk
            exact hitNotAllPosWeightSum_le hnot s x k hs
    _ ≤ ∑ k ∈ Finset.Icc 1 N,
          ENNReal.ofReal ((N : ℝ) * (2 / (((s : ℝ) + 1) * ((s : ℝ) + 2)))) *
            hitWeightSum x k := by
            apply Finset.sum_le_sum
            intro k hk
            have hk_le : k ≤ N := (Finset.mem_Icc.mp hk).2
            have hk' : (k : ℝ) ≤ N := by exact_mod_cast hk_le
            have hp0 : 0 ≤ 2 / (((s : ℝ) + 1) * ((s : ℝ) + 2)) := by positivity
            have hreal : (k : ℝ) * (2 / (((s : ℝ) + 1) * ((s : ℝ) + 2))) ≤
                (N : ℝ) * (2 / (((s : ℝ) + 1) * ((s : ℝ) + 2))) :=
              mul_le_mul_of_nonneg_right hk' hp0
            exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hreal) (hitWeightSum x k)
    _ = ENNReal.ofReal ((N : ℝ) * (2 / (((s : ℝ) + 1) * ((s : ℝ) + 2)))) *
          ∑ k ∈ Finset.Icc 1 N, hitWeightSum x k := by
            rw [Finset.mul_sum]
    _ ≤ ENNReal.ofReal ((N : ℝ) * (2 / (((s : ℝ) + 1) * ((s : ℝ) + 2)))) *
          ENNReal.ofReal (2 / (((x : ℝ) + 1) * ((x : ℝ) + 2))) := by
            apply mul_le_mul_right
            calc ∑ k ∈ Finset.Icc 1 N, hitWeightSum x k
                = ∑' T : IncrementTree,
                    (if 1 ≤ T.hitCount x ∧ T.hitCount x ≤ N then T.weight else 0) :=
                    sum_Icc_hitWeightSum x N
              _ ≤ ∑' T : IncrementTree, (if T.AllPos (x : ℤ) then 0 else T.weight) := by
                    apply ENNReal.tsum_le_tsum
                    intro T
                    by_cases hh : 1 ≤ T.hitCount x ∧ T.hitCount x ≤ N
                    · have hnotpos : ¬ T.AllPos (x : ℤ) :=
                        (hitCount_pos_iff_not_allPos T x).mp hh.1
                      rw [ite_eq_left hh, ite_eq_right hnotpos]
                    · rw [ite_eq_right hh]
                      exact zero_le
              _ = ENNReal.ofReal (2 / (((x : ℝ) + 1) * ((x : ℝ) + 2))) := hnot x
    _ ≤ ENNReal.ofReal (4 * N / (x ^ 2 * s ^ 2)) := by
          have hA0 : 0 ≤ (N : ℝ) * (2 / (((s : ℝ) + 1) * ((s : ℝ) + 2))) := by positivity
          rw [← ENNReal.ofReal_mul hA0]
          apply ENNReal.ofReal_le_ofReal
          have hx' : (1 : ℝ) ≤ x := by exact_mod_cast hx
          have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
          have hps : 2 / (((s : ℝ) + 1) * ((s : ℝ) + 2)) ≤ 2 / (s : ℝ) ^ 2 :=
            two_div_succ_mul_le s hs
          have hpx : 2 / (((x : ℝ) + 1) * ((x : ℝ) + 2)) ≤ 2 / (x : ℝ) ^ 2 :=
            two_div_succ_mul_le x hx
          have hps0 : 0 ≤ 2 / (s : ℝ) ^ 2 := by positivity
          have hpx0 : 0 ≤ 2 / (x : ℝ) ^ 2 := by positivity
          have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
          calc (N : ℝ) * (2 / (((s : ℝ) + 1) * ((s : ℝ) + 2))) *
                (2 / (((x : ℝ) + 1) * ((x : ℝ) + 2)))
              ≤ (N : ℝ) * (2 / (s : ℝ) ^ 2) * (2 / (x : ℝ) ^ 2) := by
                  gcongr
            _ = 4 * N / (x ^ 2 * s ^ 2) := by
                  field_simp
                  ring

private theorem trapCount_le_countLine (q : ℕ) (T : IncrementTree) (y m : ℤ)
    (hm1 : -(q : ℤ) < m) (hm2 : m ≤ 0) :
    trapCount q T y ≤
      T.countLine (fun y m => -(q : ℤ) < m ∧ m ≤ 0 ∧ y < q) y m := by
  induction T generalizing y m with
  | nil =>
    by_cases hy : |y| < (q : ℤ)
    · have hyl : -(q : ℤ) < y := (abs_lt.mp hy).1
      have hyu : y < (q : ℤ) := (abs_lt.mp hy).2
      have hmin1 : -(q : ℤ) < min m y := lt_min hm1 hyl
      have hmin2 : min m y ≤ 0 := (min_le_left m y).trans hm2
      have hP : -(q : ℤ) < min m y ∧ min m y ≤ 0 ∧ y < (q : ℤ) := ⟨hmin1, hmin2, hyu⟩
      rw [trapCount, countLine, ite_eq_left hy, ite_eq_left hP]
    · rw [trapCount, countLine, ite_eq_right hy]
      exact zero_le
  | node ε t s iht ihs =>
    by_cases hy : |y| < (q : ℤ)
    · have hyl : -(q : ℤ) < y := (abs_lt.mp hy).1
      have hmin1 : -(q : ℤ) < min m y := lt_min hm1 hyl
      have hmin2 : min m y ≤ 0 := (min_le_left m y).trans hm2
      have h1 := iht (y + ε) (min m y) hmin1 hmin2
      have h2 := ihs y m hm1 hm2
      rw [trapCount, countLine, ite_eq_left hy]
      exact add_le_add h1 h2
    · rw [trapCount, countLine, ite_eq_right hy]
      exact zero_le

private theorem countLine_zero_level_eq (q : ℕ) (T : IncrementTree) (m : ℤ) (hm : 0 ≤ m) :
    T.countLine (fun y m => -(q : ℤ) < m ∧ m ≤ 0 ∧ y < q) 0 m =
      T.countLine (fun y m => -(q : ℤ) < m ∧ m ≤ 0 ∧ y < q) 0 0 := by
  induction T generalizing m with
  | nil =>
    simp [countLine, min_eq_right hm]
  | node ε t s iht ihs =>
    have hmin : min m (0 : ℤ) = 0 := min_eq_right hm
    have hmin0 : min (0 : ℤ) 0 = 0 := min_self 0
    simp only [countLine, hmin, hmin0, zero_add]
    rw [ihs m hm]

private def firstHitTrapSum (q : ℕ) : IncrementTree → ℕ → ℕ
  | T, 0 => trapCount q T 0
  | .nil, _ + 1 => 0
  | .node ε t s, x + 1 =>
      firstHitTrapSum q t ((x : ℤ) + 1 + ε).toNat + firstHitTrapSum q s (x + 1)

private theorem toNat_cast_signType (x : ℕ) (ε : SignType) :
    ((((x : ℤ) + 1 + (ε : ℤ)).toNat : ℕ) : ℤ) = ((x + 1 : ℕ) : ℤ) + (ε : ℤ) := by
  have hnonneg : 0 ≤ (x : ℤ) + 1 + (ε : ℤ) := by cases ε <;> simp <;> omega
  rw [Int.toNat_of_nonneg hnonneg]
  push_cast
  ring

private theorem firstHitTrapSum_le_countLine_zero (q : ℕ) (hq : 1 ≤ q) (T : IncrementTree) :
    ∀ (y : ℕ) (m : ℤ), 0 ≤ m →
      firstHitTrapSum q T y ≤
        T.countLine (fun y m => -(q : ℤ) < m ∧ m ≤ 0 ∧ y < q) (y : ℤ) m := by
  induction T with
  | nil =>
    intro y m hm
    cases y with
    | zero =>
      have hq0 : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
      have hqneg : -(q : ℤ) < 0 := by omega
      have hmin : min m 0 = 0 := min_eq_right hm
      have hP : -(q : ℤ) < (0 : ℤ) ∧ (0 : ℤ) ≤ 0 ∧ (0 : ℤ) < q :=
        ⟨hqneg, le_rfl, hq0⟩
      have habs : |(0 : ℤ)| < (q : ℤ) := by simpa using hq0
      rw [firstHitTrapSum, trapCount, countLine, ite_eq_left habs]
      simp only [Nat.cast_zero, hmin]
      rw [ite_eq_left hP]
    | succ y =>
      simp [firstHitTrapSum]
  | node ε t s iht ihs =>
    intro y m hm
    cases y with
    | zero =>
      have hq0 : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
      have hqneg : -(q : ℤ) < 0 := by omega
      have hmin : min m 0 = 0 := min_eq_right hm
      have habs : |(0 : ℤ)| < (q : ℤ) := by simpa using hq0
      have hm0 : -(q : ℤ) < (0 : ℤ) := hqneg
      have h1 := trapCount_le_countLine q t ε 0 hm0 le_rfl
      have h2 := trapCount_le_countLine q s 0 0 hm0 le_rfl
      have h3 := countLine_zero_level_eq q s m hm
      rw [firstHitTrapSum, trapCount, countLine, ite_eq_left habs]
      simp only [Nat.cast_zero, zero_add, hmin]
      rw [h3]
      exact add_le_add h1 h2
    | succ y =>
      have hm' : 0 ≤ min m ((y + 1 : ℕ) : ℤ) := le_min hm (by positivity)
      have h1 := iht ((y : ℤ) + 1 + ε).toNat (min m ((y + 1 : ℕ) : ℤ)) hm'
      have h2 := ihs (y + 1) m hm
      rw [firstHitTrapSum, countLine, ← toNat_cast_signType y ε]
      exact add_le_add h1 h2

private theorem firstHitTrapSum_le_nearZeroCount (q : ℕ) (hq : 1 ≤ q) (T : IncrementTree) (x : ℕ) :
    firstHitTrapSum q T x ≤ T.nearZeroCount q x := by
  exact firstHitTrapSum_le_countLine_zero q hq T x (x : ℤ) (by positivity)

private noncomputable def hitBigCount (q : ℕ) (κ : ℝ) : IncrementTree → ℕ → ℕ
  | T, 0 => if κ * (q : ℝ) ^ 4 ≤ (trapCount q T 0 : ℝ) then 1 else 0
  | .nil, _ + 1 => 0
  | .node ε t s, x + 1 =>
      hitBigCount q κ t ((x : ℤ) + 1 + ε).toNat + hitBigCount q κ s (x + 1)

private noncomputable def bigTrapF (q : ℕ) (κ : ℝ) : IncrementTree → ℝ≥0∞ :=
  fun T => if κ * (q : ℝ) ^ 4 ≤ (trapCount q T 0 : ℝ) then
    ENNReal.ofReal (Real.exp (-1)) else 1

private theorem hitProd_bigTrapF (q : ℕ) (κ : ℝ) (T : IncrementTree) (x : ℕ) :
    hitProd (bigTrapF q κ) T x =
      ENNReal.ofReal (Real.exp (-(hitBigCount q κ T x : ℝ))) := by
  induction T generalizing x with
  | nil =>
    cases x with
    | zero =>
      by_cases h : κ * (q : ℝ) ^ 4 ≤ (trapCount q BinaryTree.nil 0 : ℝ)
      · simp [hitProd, hitBigCount, bigTrapF, h]
      · simp [hitProd, hitBigCount, bigTrapF, h]
    | succ x => simp [hitProd, hitBigCount]
  | node ε t s iht ihs =>
    cases x with
    | zero =>
      by_cases h : κ * (q : ℝ) ^ 4 ≤ (trapCount q (BinaryTree.node ε t s) 0 : ℝ)
      · simp [hitProd, hitBigCount, bigTrapF, h]
      · simp [hitProd, hitBigCount, bigTrapF, h]
    | succ x =>
      rw [hitProd, iht, ihs, hitBigCount]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      congr 1
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring

private theorem hitBigCount_mul_le_firstHitTrapSum (q : ℕ) (κ : ℝ) (T : IncrementTree) (x : ℕ) :
    (hitBigCount q κ T x : ℝ) * (κ * (q : ℝ) ^ 4) ≤ (firstHitTrapSum q T x : ℝ) := by
  induction T generalizing x with
  | nil =>
    cases x with
    | zero =>
      by_cases h : κ * (q : ℝ) ^ 4 ≤ (trapCount q BinaryTree.nil 0 : ℝ)
      · simp [hitBigCount, firstHitTrapSum, h]
      · simp [hitBigCount, firstHitTrapSum, h]
    | succ x => simp [hitBigCount, firstHitTrapSum]
  | node ε t s iht ihs =>
    cases x with
    | zero =>
      by_cases h : κ * (q : ℝ) ^ 4 ≤ (trapCount q (BinaryTree.node ε t s) 0 : ℝ)
      · simp [hitBigCount, firstHitTrapSum, h]
      · simp [hitBigCount, firstHitTrapSum, h]
    | succ x =>
      rw [hitBigCount, firstHitTrapSum]
      push_cast
      rw [add_mul]
      exact add_le_add (iht ((x : ℤ) + 1 + ε).toNat) (ihs (x + 1))

private theorem hitBigCount_lt_of_nearZeroCount
    (q : ℕ) (hq : 1 ≤ q) (κ c : ℝ) (hκ : 0 < κ) (N x : ℕ) (T : IncrementTree)
    (h : (T.nearZeroCount q x : ℝ) < c * N * (q : ℝ) ^ 2) :
    (hitBigCount q κ T x : ℝ) < c * N / (κ * (q : ℝ) ^ 2) := by
  have h1 := hitBigCount_mul_le_firstHitTrapSum q κ T x
  have h2 : (firstHitTrapSum q T x : ℝ) ≤ (T.nearZeroCount q x : ℝ) := by
    exact_mod_cast firstHitTrapSum_le_nearZeroCount q hq T x
  have h3 : (hitBigCount q κ T x : ℝ) * (κ * (q : ℝ) ^ 4) <
      c * N * (q : ℝ) ^ 2 := lt_of_le_of_lt (le_trans h1 h2) h
  have hq2_pos : (0 : ℝ) < (q : ℝ) ^ 2 := by positivity
  have hκq : (0 : ℝ) < κ * (q : ℝ) ^ 2 := by positivity
  have h3' : (hitBigCount q κ T x : ℝ) * (κ * (q : ℝ) ^ 2) * (q : ℝ) ^ 2 <
      (c * N) * (q : ℝ) ^ 2 := by
    calc (hitBigCount q κ T x : ℝ) * (κ * (q : ℝ) ^ 2) * (q : ℝ) ^ 2
        = (hitBigCount q κ T x : ℝ) * (κ * (q : ℝ) ^ 4) := by ring
      _ < c * N * (q : ℝ) ^ 2 := h3
      _ = (c * N) * (q : ℝ) ^ 2 := by ring
  have h4 : (hitBigCount q κ T x : ℝ) * (κ * (q : ℝ) ^ 2) < c * N :=
    (mul_lt_mul_iff_left₀ hq2_pos).mp h3'
  rw [lt_div_iff₀ hκq]
  exact h4

private theorem hitProd_bigTrapF_ge_of_nearZeroCount
    (q : ℕ) (hq : 1 ≤ q) (κ c : ℝ) (hκ : 0 < κ) (N x : ℕ) (T : IncrementTree)
    (h : (T.nearZeroCount q x : ℝ) < c * N * (q : ℝ) ^ 2) :
    ENNReal.ofReal (Real.exp (-(c * N / (κ * (q : ℝ) ^ 2)))) ≤
      hitProd (bigTrapF q κ) T x := by
  rw [hitProd_bigTrapF q κ T x]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have hb := hitBigCount_lt_of_nearZeroCount q hq κ c hκ N x T h
  linarith

private theorem ofReal_exp_mul_exp_neg (a : ℝ) :
    ENNReal.ofReal (Real.exp a) * ENNReal.ofReal (Real.exp (-a)) = 1 := by
  rw [← ENNReal.ofReal_mul (Real.exp_pos a).le, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
    ENNReal.ofReal_one]

private theorem E_bigTrapF_le (q : ℕ) (κ c₁ : ℝ) (_hκ : 0 < κ) (hc₁ : 0 < c₁)
    (hq : 1 ≤ q)
    (htrap_q : ENNReal.ofReal (c₁ / q ^ 2) ≤
      ∑' T : IncrementTree, (if κ * (q : ℝ) ^ 4 ≤ (trapCount q T 0 : ℝ) then T.weight else 0)) :
    (∑' T : IncrementTree, T.weight * bigTrapF q κ T) ≤
      ENNReal.ofReal (Real.exp (-((1 - Real.exp (-1)) * c₁ / q ^ 2))) := by
  let L : ℝ≥0∞ := ∑' T : IncrementTree,
    (if κ * (q : ℝ) ^ 4 ≤ (trapCount q T 0 : ℝ) then T.weight else 0)
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have he_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have he_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have hew_le : ENNReal.ofReal (Real.exp (-1)) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (le_of_lt he_lt)
  have hsum : (∑' T : IncrementTree, T.weight * bigTrapF q κ T) +
      (1 - ENNReal.ofReal (Real.exp (-1))) * L = 1 := by
    have hL : (1 - ENNReal.ofReal (Real.exp (-1))) * L = ∑' T : IncrementTree,
        (1 - ENNReal.ofReal (Real.exp (-1))) *
          (if κ * (q : ℝ) ^ 4 ≤ (trapCount q T 0 : ℝ) then T.weight else 0) := by
      dsimp only [L]
      rw [ENNReal.tsum_mul_left]
    rw [hL, ← ENNReal.tsum_add]
    have hpt : ∀ T : IncrementTree,
        T.weight * bigTrapF q κ T +
          (1 - ENNReal.ofReal (Real.exp (-1))) *
            (if κ * (q : ℝ) ^ 4 ≤ (trapCount q T 0 : ℝ) then T.weight else 0) =
        T.weight := by
      intro T
      by_cases hbig : κ * (q : ℝ) ^ 4 ≤ (trapCount q T 0 : ℝ)
      · simp only [bigTrapF, hbig, ite_true]
        rw [mul_comm T.weight (ENNReal.ofReal (Real.exp (-1))), ← add_mul,
          add_tsub_cancel_of_le hew_le, one_mul]
      · simp [bigTrapF, hbig]
    trans ∑' T : IncrementTree, T.weight
    · exact tsum_congr hpt
    · exact weight_tsum_eq_one
  have hle : (∑' T : IncrementTree, T.weight * bigTrapF q κ T) +
      (1 - ENNReal.ofReal (Real.exp (-1))) * ENNReal.ofReal (c₁ / q ^ 2) ≤ 1 := by
    calc (∑' T : IncrementTree, T.weight * bigTrapF q κ T) +
          (1 - ENNReal.ofReal (Real.exp (-1))) * ENNReal.ofReal (c₁ / q ^ 2)
        ≤ (∑' T : IncrementTree, T.weight * bigTrapF q κ T) +
            (1 - ENNReal.ofReal (Real.exp (-1))) * L := by
            exact add_le_add le_rfl (mul_le_mul_right htrap_q (1 - ENNReal.ofReal (Real.exp (-1))))
      _ = 1 := hsum
  have hE_le : (∑' T : IncrementTree, T.weight * bigTrapF q κ T) ≤
      1 - (1 - ENNReal.ofReal (Real.exp (-1))) * ENNReal.ofReal (c₁ / q ^ 2) :=
    ENNReal.le_sub_of_add_le_right
      (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top) hle
  have h1ew : (1 : ℝ≥0∞) - ENNReal.ofReal (Real.exp (-1)) =
      ENNReal.ofReal (1 - Real.exp (-1)) := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_sub 1 he_pos.le).symm
  have hprod : (1 - ENNReal.ofReal (Real.exp (-1))) * ENNReal.ofReal (c₁ / q ^ 2) =
      ENNReal.ofReal ((1 - Real.exp (-1)) * c₁ / q ^ 2) := by
    rw [h1ew, ← ENNReal.ofReal_mul (by linarith : 0 ≤ 1 - Real.exp (-1))]
    congr 1
    ring
  have hsub : (1 : ℝ≥0∞) - ENNReal.ofReal ((1 - Real.exp (-1)) * c₁ / q ^ 2) =
      ENNReal.ofReal (1 - (1 - Real.exp (-1)) * c₁ / q ^ 2) := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_sub 1 (by positivity)).symm
  have hexp : 1 - (1 - Real.exp (-1)) * c₁ / q ^ 2 ≤
      Real.exp (-((1 - Real.exp (-1)) * c₁ / q ^ 2)) := by
    have h := Real.add_one_le_exp (-((1 - Real.exp (-1)) * c₁ / q ^ 2))
    linarith
  calc (∑' T : IncrementTree, T.weight * bigTrapF q κ T)
      ≤ 1 - (1 - ENNReal.ofReal (Real.exp (-1))) * ENNReal.ofReal (c₁ / q ^ 2) := hE_le
    _ = 1 - ENNReal.ofReal ((1 - Real.exp (-1)) * c₁ / q ^ 2) := by rw [hprod]
    _ = ENNReal.ofReal (1 - (1 - Real.exp (-1)) * c₁ / q ^ 2) := hsub
    _ ≤ ENNReal.ofReal (Real.exp (-((1 - Real.exp (-1)) * c₁ / q ^ 2))) :=
          ENNReal.ofReal_le_ofReal hexp

private theorem pow_E_bigTrapF_le (q : ℕ) (κ c₁ : ℝ) (hκ : 0 < κ) (hc₁ : 0 < c₁)
    (hq : 1 ≤ q)
    (htrap_q : ENNReal.ofReal (c₁ / q ^ 2) ≤
      ∑' T : IncrementTree, (if κ * (q : ℝ) ^ 4 ≤ (trapCount q T 0 : ℝ) then T.weight else 0))
    (k : ℕ) :
    (∑' T : IncrementTree, T.weight * bigTrapF q κ T) ^ k ≤
      ENNReal.ofReal (Real.exp (-((1 - Real.exp (-1)) * c₁ * k / q ^ 2))) := by
  have hE := E_bigTrapF_le q κ c₁ hκ hc₁ hq htrap_q
  calc (∑' T : IncrementTree, T.weight * bigTrapF q κ T) ^ k
      ≤ (ENNReal.ofReal (Real.exp (-((1 - Real.exp (-1)) * c₁ / q ^ 2)))) ^ k :=
        pow_le_pow_left' hE k
    _ = ENNReal.ofReal ((Real.exp (-((1 - Real.exp (-1)) * c₁ / q ^ 2))) ^ k) :=
        (ENNReal.ofReal_pow (Real.exp_pos _).le k).symm
    _ = ENNReal.ofReal (Real.exp (-((1 - Real.exp (-1)) * c₁ * k / q ^ 2))) := by
        congr 1
        rw [← Real.exp_nat_mul]
        congr 1
        ring

private theorem hitNotNearZeroWeightSum_le
    (q : ℕ) (hq : 2 ≤ q) (κ c₁ : ℝ) (hκ : 0 < κ) (hc₁ : 0 < c₁)
    (htrap_q : ENNReal.ofReal (c₁ / q ^ 2) ≤
      ∑' T : IncrementTree, (if κ * (q : ℝ) ^ 4 ≤ (trapCount q T 0 : ℝ) then T.weight else 0))
    (c : ℝ) (hc_pos : 0 < c)
    (hc_le_d : c ≤ (1 - Real.exp (-1)) * c₁ / 4)
    (hc_le_dκ : c ≤ (1 - Real.exp (-1)) * c₁ * κ / 4)
    (x N k : ℕ) (hkN : N < k) :
    (∑' T : IncrementTree,
      (if T.hitCount x = k ∧ (T.nearZeroCount q x : ℝ) < c * N * q ^ 2 then T.weight else 0)) ≤
    ENNReal.ofReal (Real.exp (-(c * N / q ^ 2))) * hitWeightSum x k := by
  let d : ℝ := (1 - Real.exp (-1)) * c₁
  have hq1 : 1 ≤ q := le_trans (by norm_num) hq
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hd_pos : 0 < d := by
    have he_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    dsimp [d]
    nlinarith
  let a : ℝ := c * N / (κ * (q : ℝ) ^ 2)
  let f : IncrementTree → ℝ≥0∞ := bigTrapF q κ
  -- pointwise Markov inequality
  have hpoint : ∀ T : IncrementTree,
      (if T.hitCount x = k ∧ (T.nearZeroCount q x : ℝ) < c * N * q ^ 2 then T.weight else 0) ≤
      ENNReal.ofReal (Real.exp a) *
        (if T.hitCount x = k then T.weight * hitProd f T x else 0) := by
    intro T
    by_cases hk : T.hitCount x = k
    · by_cases hn : (T.nearZeroCount q x : ℝ) < c * N * q ^ 2
      · have hcond : T.hitCount x = k ∧ (T.nearZeroCount q x : ℝ) < c * N * q ^ 2 := ⟨hk, hn⟩
        rw [ite_eq_left hcond, ite_eq_left hk]
        have hprod : ENNReal.ofReal (Real.exp (-a)) ≤ hitProd f T x := by
          change ENNReal.ofReal (Real.exp (-(c * N / (κ * (q : ℝ) ^ 2)))) ≤
            hitProd (bigTrapF q κ) T x
          exact hitProd_bigTrapF_ge_of_nearZeroCount q hq1 κ c hκ N x T hn
        calc T.weight
            = (ENNReal.ofReal (Real.exp a) * ENNReal.ofReal (Real.exp (-a))) * T.weight := by
                rw [ofReal_exp_mul_exp_neg a, one_mul]
          _ = ENNReal.ofReal (Real.exp a) *
                (T.weight * ENNReal.ofReal (Real.exp (-a))) := by ac_rfl
          _ ≤ ENNReal.ofReal (Real.exp a) * (T.weight * hitProd f T x) := by
                exact mul_le_mul_right (mul_le_mul_right hprod T.weight) _
      · have hcond : ¬ (T.hitCount x = k ∧ (T.nearZeroCount q x : ℝ) < c * N * q ^ 2) :=
          fun hc => hn hc.2
        rw [ite_eq_right hcond]
        exact zero_le
    · rw [ite_eq_right (fun h => hk h.1), ite_eq_right hk]
      simp
  -- sum the pointwise inequality
  have hS_le : (∑' T : IncrementTree,
      (if T.hitCount x = k ∧ (T.nearZeroCount q x : ℝ) < c * N * q ^ 2 then T.weight else 0)) ≤
      ENNReal.ofReal (Real.exp a) *
        (∑' T : IncrementTree, if T.hitCount x = k then T.weight * hitProd f T x else 0) := by
    rw [← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum hpoint
  -- theorem 1 for f
  have h1 := tsum_hitCount_eq_hitProd f x k
  -- E^k bound
  have hEpow := pow_E_bigTrapF_le q κ c₁ hκ hc₁ hq1 htrap_q k
  -- exponent inequality
  have hc_div : c / κ ≤ d / 4 := by
    rw [div_le_iff₀ hκ]
    calc c ≤ d * κ / 4 := hc_le_dκ
      _ = d / 4 * κ := by ring
  have hsum_c : c / κ + c ≤ d / 2 := by
    have hc4 : c ≤ d / 4 := hc_le_d
    linarith
  have hNk : (N : ℝ) ≤ k := by exact_mod_cast (le_of_lt hkN)
  have hkey : (c / κ + c) * (N : ℝ) ≤ d * (k : ℝ) := by
    calc (c / κ + c) * (N : ℝ) ≤ (d / 2) * (N : ℝ) :=
          mul_le_mul_of_nonneg_right hsum_c (Nat.cast_nonneg N)
      _ ≤ (d / 2) * (k : ℝ) :=
          mul_le_mul_of_nonneg_left hNk (by linarith)
      _ ≤ d * (k : ℝ) := by
          have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          nlinarith [hd_pos, hk0]
  have hmain : c * (N : ℝ) / κ - d * (k : ℝ) ≤ -(c * (N : ℝ)) := by
    have h1' : c * (N : ℝ) / κ + c * (N : ℝ) ≤ d * (k : ℝ) := by
      calc c * (N : ℝ) / κ + c * (N : ℝ) = (c / κ + c) * (N : ℝ) := by ring
        _ ≤ d * (k : ℝ) := hkey
    linarith
  have hq2_pos : (0 : ℝ) < (q : ℝ) ^ 2 := by positivity
  have hexp_le : c * (N : ℝ) / (κ * (q : ℝ) ^ 2) + -(d * (k : ℝ) / (q : ℝ) ^ 2) ≤
      -(c * (N : ℝ) / (q : ℝ) ^ 2) := by
    calc c * (N : ℝ) / (κ * (q : ℝ) ^ 2) + -(d * (k : ℝ) / (q : ℝ) ^ 2)
        = (c * (N : ℝ) / κ - d * (k : ℝ)) / (q : ℝ) ^ 2 := by
            field_simp
            ring
      _ ≤ (-(c * (N : ℝ))) / (q : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right hmain (le_of_lt hq2_pos)
      _ = -(c * (N : ℝ) / (q : ℝ) ^ 2) := by ring
  have hmul_exp : ENNReal.ofReal (Real.exp a) *
        ENNReal.ofReal (Real.exp (-(d * (k : ℝ) / (q : ℝ) ^ 2))) =
      ENNReal.ofReal (Real.exp (a + -(d * (k : ℝ) / (q : ℝ) ^ 2))) := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos a).le, ← Real.exp_add]
  have hexp_bound : ENNReal.ofReal (Real.exp a) *
        ENNReal.ofReal (Real.exp (-(d * (k : ℝ) / (q : ℝ) ^ 2))) ≤
      ENNReal.ofReal (Real.exp (-(c * (N : ℝ) / (q : ℝ) ^ 2))) := by
    rw [hmul_exp]
    apply ENNReal.ofReal_le_ofReal
    exact Real.exp_le_exp.mpr (by simpa [a, d] using hexp_le)
  calc (∑' T : IncrementTree,
        (if T.hitCount x = k ∧ (T.nearZeroCount q x : ℝ) < c * N * q ^ 2 then T.weight else 0))
      ≤ ENNReal.ofReal (Real.exp a) *
          (∑' T : IncrementTree, if T.hitCount x = k then T.weight * hitProd f T x else 0) := hS_le
    _ = ENNReal.ofReal (Real.exp a) *
          ((∑' T : IncrementTree, T.weight * f T) ^ k * hitWeightSum x k) := by
          rw [h1]
          rfl
    _ ≤ ENNReal.ofReal (Real.exp a) *
          (ENNReal.ofReal (Real.exp (-(d * (k : ℝ) / (q : ℝ) ^ 2))) * hitWeightSum x k) := by
          apply mul_le_mul_right
          exact mul_le_mul_left (by simpa [d] using hEpow) (hitWeightSum x k)
    _ = (ENNReal.ofReal (Real.exp a) *
          ENNReal.ofReal (Real.exp (-(d * (k : ℝ) / (q : ℝ) ^ 2)))) * hitWeightSum x k := by
          ac_rfl
    _ ≤ ENNReal.ofReal (Real.exp (-(c * (N : ℝ) / (q : ℝ) ^ 2))) * hitWeightSum x k :=
          mul_le_mul_left hexp_bound (hitWeightSum x k)

private theorem tsum_event_eq_tsum_hitCount (x q N : ℕ) (c : ℝ) :
    (∑' T : IncrementTree,
      (if N < T.hitCount x ∧ (T.nearZeroCount q x : ℝ) < c * N * q ^ 2 then T.weight else 0)) =
    ∑' k : ℕ, ∑' T : IncrementTree,
      (if N < k ∧ T.hitCount x = k ∧ (T.nearZeroCount q x : ℝ) < c * N * q ^ 2 then
        T.weight else 0) := by
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro T
  by_cases hN : N < T.hitCount x
  · by_cases hn : (T.nearZeroCount q x : ℝ) < c * N * q ^ 2
    · have hcond : N < T.hitCount x ∧ (T.nearZeroCount q x : ℝ) < c * N * q ^ 2 := ⟨hN, hn⟩
      rw [ite_eq_left hcond, tsum_eq_single (T.hitCount x)]
      · simp [hN, hn]
      · intro k hk
        have hne : T.hitCount x ≠ k := fun h => hk h.symm
        simp [hne]
    · have hzero : ∀ k : ℕ,
          (if N < k ∧ T.hitCount x = k ∧ (T.nearZeroCount q x : ℝ) < c * N * q ^ 2 then
            T.weight else 0) = 0 := by
        intro k; simp [hn]
      have hlhs : (if N < T.hitCount x ∧ (T.nearZeroCount q x : ℝ) < c * N * q ^ 2 then
          T.weight else 0) = 0 := by simp [hn]
      rw [hlhs]
      simp only [hzero, tsum_zero]
  · have hzero : ∀ k : ℕ,
        (if N < k ∧ T.hitCount x = k ∧ (T.nearZeroCount q x : ℝ) < c * N * q ^ 2 then
          T.weight else 0) = 0 := by
      intro k
      by_cases hk : T.hitCount x = k
      · have hNk : ¬ N < k := by omega
        simp [hk, hNk]
      · simp [hk]
    have hlhs : (if N < T.hitCount x ∧ (T.nearZeroCount q x : ℝ) < c * N * q ^ 2 then
        T.weight else 0) = 0 := by simp [hN]
    rw [hlhs]
    simp only [hzero, tsum_zero]

private theorem exists_tsum_lt_hitCount_nearZeroCount_le_of_inputs
    (hnot : ∀ y : ℕ, ∑' T : IncrementTree, (if T.AllPos (y : ℤ) then 0 else T.weight) =
      ENNReal.ofReal (2 / (((y : ℝ) + 1) * ((y : ℝ) + 2))))
    (htrap : ∃ κ : ℝ, 0 < κ ∧ ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ q : ℕ, 2 ≤ q →
      ENNReal.ofReal (c₁ / q ^ 2) ≤
        ∑' T : IncrementTree,
          (if κ * (q : ℝ) ^ 4 ≤ (trapCount q T 0 : ℝ) then T.weight else 0)) :
    ∃ c : ℝ, 0 < c ∧ ∀ x q N : ℕ, 1 ≤ x → 2 ≤ q →
      ∑' T : IncrementTree,
        (if N < T.hitCount x ∧ (T.nearZeroCount q x : ℝ) < c * N * q ^ 2 then T.weight else 0) ≤
      ENNReal.ofReal (2 / x ^ 2 * Real.exp (-(c * N / q ^ 2))) := by
  obtain ⟨κ, hκ, c₁, hc₁, htrap⟩ := htrap
  let d : ℝ := (1 - Real.exp (-1)) * c₁
  let c : ℝ := min (d / 4) (d * κ / 4)
  have he_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hd_pos : 0 < d := by
    dsimp [d]
    nlinarith
  have hc_pos : 0 < c := by
    dsimp [c]
    exact lt_min (by positivity) (by positivity)
  refine ⟨c, hc_pos, ?_⟩
  intro x q N hx hq
  have htrap_q := htrap q hq
  have hc_le_d : c ≤ d / 4 := min_le_left _ _
  have hc_le_dκ : c ≤ d * κ / 4 := min_le_right _ _
  rw [tsum_event_eq_tsum_hitCount x q N c]
  have hterm : ∀ k : ℕ,
      (∑' T : IncrementTree,
        (if N < k ∧ T.hitCount x = k ∧ (T.nearZeroCount q x : ℝ) < c * N * q ^ 2 then
          T.weight else 0)) ≤
      (if N < k then ENNReal.ofReal (Real.exp (-(c * N / q ^ 2))) * hitWeightSum x k else 0) := by
    intro k
    by_cases hNk : N < k
    · rw [ite_eq_left hNk]
      have hinner : (∑' T : IncrementTree,
          (if N < k ∧ T.hitCount x = k ∧ (T.nearZeroCount q x : ℝ) < c * N * q ^ 2 then
            T.weight else 0)) =
          (∑' T : IncrementTree,
          (if T.hitCount x = k ∧ (T.nearZeroCount q x : ℝ) < c * N * q ^ 2 then
            T.weight else 0)) := by
        apply tsum_congr
        intro T
        simp [hNk]
      rw [hinner]
      exact hitNotNearZeroWeightSum_le q hq κ c₁ hκ hc₁ htrap_q c hc_pos hc_le_d hc_le_dκ x N k hNk
    · rw [ite_eq_right hNk]
      have hz : (∑' T : IncrementTree,
          (if N < k ∧ T.hitCount x = k ∧ (T.nearZeroCount q x : ℝ) < c * N * q ^ 2 then
            T.weight else 0)) = 0 := by
        rw [ENNReal.tsum_eq_zero]
        intro T
        simp [hNk]
      rw [hz]
  have hstep : (∑' k : ℕ,
        ∑' T : IncrementTree,
          (if N < k ∧ T.hitCount x = k ∧ (T.nearZeroCount q x : ℝ) < c * N * q ^ 2 then
            T.weight else 0)) ≤
      ∑' k : ℕ, (if N < k then
        ENNReal.ofReal (Real.exp (-(c * N / q ^ 2))) * hitWeightSum x k else 0) :=
    ENNReal.tsum_le_tsum hterm
  have hconst : (∑' k : ℕ, (if N < k then
        ENNReal.ofReal (Real.exp (-(c * N / q ^ 2))) * hitWeightSum x k else 0)) =
      ENNReal.ofReal (Real.exp (-(c * N / q ^ 2))) *
        ∑' k : ℕ, (if N < k then hitWeightSum x k else 0) := by
    have hrew : (∑' k : ℕ, (if N < k then
          ENNReal.ofReal (Real.exp (-(c * N / q ^ 2))) * hitWeightSum x k else 0)) =
        ∑' k : ℕ, ENNReal.ofReal (Real.exp (-(c * N / q ^ 2))) *
          (if N < k then hitWeightSum x k else 0) := by
      apply tsum_congr
      intro k
      by_cases hk : N < k <;> simp [hk]
    rw [hrew, ENNReal.tsum_mul_left]
  have hstep1 : (∑' k : ℕ, (if N < k then hitWeightSum x k else 0)) ≤
      ∑' k : ℕ, (if 1 ≤ k then hitWeightSum x k else 0) := by
    apply ENNReal.tsum_le_tsum
    intro k
    by_cases hNk : N < k
    · have h1k : 1 ≤ k := by omega
      simp [hNk, h1k]
    · simp [hNk]
  have hstep2 : (∑' k : ℕ, (if 1 ≤ k then hitWeightSum x k else 0)) =
      ∑' T : IncrementTree, (if T.AllPos (x : ℤ) then 0 else T.weight) := by
    have hrew : (∑' k : ℕ, (if 1 ≤ k then hitWeightSum x k else 0)) =
        ∑' k : ℕ, ∑' T : IncrementTree,
          (if 1 ≤ k ∧ T.hitCount x = k then T.weight else 0) := by
      apply tsum_congr
      intro k
      by_cases hk : 1 ≤ k
      · simp only [hk, ite_true]
        unfold hitWeightSum
        apply tsum_congr
        intro T
        simp
      · simp [hk]
    rw [hrew, ENNReal.tsum_comm]
    apply tsum_congr
    intro T
    by_cases hh : 1 ≤ T.hitCount x
    · have hnotpos : ¬ T.AllPos (x : ℤ) := (hitCount_pos_iff_not_allPos T x).mp hh
      rw [tsum_eq_single (T.hitCount x)]
      · simp [hh, hnotpos]
      · intro k hk
        have hne : T.hitCount x ≠ k := fun h => hk h.symm
        simp [hne]
    · have hpos : T.AllPos (x : ℤ) := by
        by_contra hnp
        exact hh ((hitCount_pos_iff_not_allPos T x).mpr hnp)
      have hz : (∑' k : ℕ, (if 1 ≤ k ∧ T.hitCount x = k then T.weight else 0)) = 0 := by
        rw [ENNReal.tsum_eq_zero]
        intro k
        by_cases hk : T.hitCount x = k
        · have h1k : ¬ 1 ≤ k := by omega
          simp [hk, h1k]
        · simp [hk]
      rw [hz]
      simp [hpos]
  have hstep3 : (∑' T : IncrementTree, (if T.AllPos (x : ℤ) then 0 else T.weight)) ≤
      ENNReal.ofReal (2 / x ^ 2) := by
    rw [hnot x]
    apply ENNReal.ofReal_le_ofReal
    exact two_div_succ_mul_le x hx
  calc (∑' k : ℕ, ∑' T : IncrementTree,
          (if N < k ∧ T.hitCount x = k ∧ (T.nearZeroCount q x : ℝ) < c * N * q ^ 2 then
            T.weight else 0))
      ≤ ∑' k : ℕ, (if N < k then
          ENNReal.ofReal (Real.exp (-(c * N / q ^ 2))) * hitWeightSum x k else 0) := hstep
    _ = ENNReal.ofReal (Real.exp (-(c * N / q ^ 2))) *
          ∑' k : ℕ, (if N < k then hitWeightSum x k else 0) := hconst
    _ ≤ ENNReal.ofReal (Real.exp (-(c * N / q ^ 2))) *
          ∑' k : ℕ, (if 1 ≤ k then hitWeightSum x k else 0) :=
          mul_le_mul_right hstep1 _
    _ = ENNReal.ofReal (Real.exp (-(c * N / q ^ 2))) *
          ∑' T : IncrementTree, (if T.AllPos (x : ℤ) then 0 else T.weight) := by
          rw [hstep2]
    _ ≤ ENNReal.ofReal (Real.exp (-(c * N / q ^ 2))) * ENNReal.ofReal (2 / x ^ 2) :=
          mul_le_mul_right hstep3 _
    _ = ENNReal.ofReal (2 / x ^ 2 * Real.exp (-(c * N / q ^ 2))) := by
          rw [mul_comm, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 / x ^ 2)]

/-- Few vertices on the first-hit line and a descent `s` below the level are together unlikely. -/
theorem tsum_hitCount_le_descent_le (x s N : ℕ) (hx : 1 ≤ x) (hs : 1 ≤ s) :
    ∑' T : IncrementTree,
        (if 1 ≤ T.hitCount x ∧ T.hitCount x ≤ N ∧ ¬ T.AllPos (x + s) then T.weight else 0) ≤
      ENNReal.ofReal (4 * N / (x ^ 2 * s ^ 2)) :=
  tsum_hitCount_le_descent_le_of_not_allPos tsum_weight_not_allPos x s N hx hs

/-- Many vertices on the first-hit line and few vertices near the level are together very
unlikely. -/
theorem exists_tsum_lt_hitCount_nearZeroCount_le : ∃ c : ℝ, 0 < c ∧ ∀ x q N : ℕ, 1 ≤ x → 2 ≤ q →
    ∑' T : IncrementTree,
        (if N < T.hitCount x ∧ (T.nearZeroCount q x : ℝ) < c * N * q ^ 2 then T.weight else 0) ≤
      ENNReal.ofReal (2 / x ^ 2 * Real.exp (-(c * N / q ^ 2))) :=
  exists_tsum_lt_hitCount_nearZeroCount_le_of_inputs tsum_weight_not_allPos
    exists_le_tsum_trapCount

end IncrementTree

end BrownianMap

/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Quadrangulations.Reroot
public import BrownianMap.Quadrangulations.UniformIncrementTree
public import BrownianMap.Probability.SignSums
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Algebra.BigOperators.Field

/-!
# The labels of a uniform tree given its contour

We prove moment bounds and a Gaussian approximation for the contour labels of a uniform plane
tree with increments in `-1`, `0`, `1`, conditioned on the contour heights.
-/

@[expose] public section

open MeasureTheory Finset
open scoped ENNReal

namespace BrownianMap

namespace IncrementTree

/-- The least height along the contour between the times `i` and `j` (for `i`, `j` at most twice the
number of edges). -/
def minHeight (T : IncrementTree) (i j : ℕ) : ℕ :=
  (uIcc i j).inf' nonempty_uIcc fun k => (T.contourHeights 0).getD k 0

/-- The distance in the tree between the vertices visited at the times `i` and `j` (for `i`, `j` at
most twice the number of edges). -/
def cornerDist (T : IncrementTree) (i j : ℕ) : ℕ :=
  (T.contourHeights 0).getD i 0 + (T.contourHeights 0).getD j 0 - 2 * T.minHeight i j

/-- The quadratic form `∑ w i * w j * m i j`, where `m i j` is the height of the last common
ancestor of the vertices visited at the times `i` and `j`. Up to the factor `2 / 3`, this is the
variance of the sum of the labels with coefficients `w`, given the tree. -/
def heightForm (T : IncrementTree) (w : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range (2 * T.numNodes + 1), ∑ j ∈ range (2 * T.numNodes + 1), w i * w j * T.minHeight i j

private theorem mem_uIcc_nat_iff (i j k : ℕ) :
    k ∈ uIcc i j ↔ (i ≤ k ∧ k ≤ j) ∨ (j ≤ k ∧ k ≤ i) := by
  simp only [Finset.mem_uIcc, Nat.min_def, Nat.max_def]
  split_ifs <;> omega

private theorem minHeight_le_getD (T : IncrementTree) {i j k : ℕ} (hk : k ∈ uIcc i j) :
    T.minHeight i j ≤ (T.contourHeights 0).getD k 0 :=
  Finset.inf'_le _ hk

private theorem exists_minHeight_eq (T : IncrementTree) (i j : ℕ) :
    ∃ k ∈ uIcc i j, T.minHeight i j = (T.contourHeights 0).getD k 0 := by
  obtain ⟨k, hk, hle⟩ :=
    (Finset.inf'_le_iff (f := fun k => (T.contourHeights 0).getD k 0) nonempty_uIcc).1 le_rfl
  exact ⟨k, hk, le_antisymm (minHeight_le_getD T hk) hle⟩

private theorem minHeight_comm (T : IncrementTree) (i j : ℕ) :
    T.minHeight i j = T.minHeight j i := by
  simp only [minHeight, Finset.uIcc_comm]

private theorem minHeight_self (T : IncrementTree) (i : ℕ) :
    T.minHeight i i = (T.contourHeights 0).getD i 0 := by
  apply le_antisymm
  · exact minHeight_le_getD T (by simp)
  · refine Finset.le_inf' nonempty_uIcc _ ?_
    intro b hb
    have hb' := (mem_uIcc_nat_iff i i b).1 hb
    have hbi : b = i := by rcases hb' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    rw [hbi]

private theorem getD_contourHeights_zero (T : IncrementTree) :
    (T.contourHeights 0).getD 0 0 = 0 := by
  cases T <;> simp [contourHeights]

private theorem minHeight_zero_left (T : IncrementTree) (j : ℕ) : T.minHeight 0 j = 0 := by
  apply le_antisymm
  · calc T.minHeight 0 j ≤ (T.contourHeights 0).getD 0 0 :=
          minHeight_le_getD T (by simp)
      _ = 0 := getD_contourHeights_zero T
  · exact Nat.zero_le _

private theorem minHeight_zero_right (T : IncrementTree) (i : ℕ) : T.minHeight i 0 = 0 := by
  rw [minHeight_comm]
  exact minHeight_zero_left T i

private theorem contourHeights_add (T : IncrementTree) (h c : ℕ) :
    T.contourHeights (h + c) = (T.contourHeights h).map (· + c) := by
  induction T generalizing h with
  | nil => simp [contourHeights]
  | node ε t s iht ihs =>
    change (h + c) :: (contourHeights t (h + c + 1) ++ contourHeights s (h + c)) =
      (h :: (contourHeights t (h + 1) ++ contourHeights s h)).map (· + c)
    simp only [List.map_cons, List.map_append]
    have h1 : h + c + 1 = (h + 1) + c := by omega
    rw [h1, iht, ihs]

private theorem contourHeights_node_zero (ε : SignType) (t s : IncrementTree) :
    contourHeights (BinaryTree.node ε t s) 0 =
      0 :: ((t.contourHeights 0).map (· + 1) ++ s.contourHeights 0) := by
  change 0 :: (t.contourHeights (0 + 1) ++ s.contourHeights 0) = _
  rw [zero_add, contourHeights_add t 0 1]

private theorem getD_contourHeights_node_t (ε : SignType) (t s : IncrementTree) {i : ℕ}
    (hi1 : 1 ≤ i) (hip : i < 2 * t.numNodes + 2) :
    (contourHeights (BinaryTree.node ε t s) 0).getD i 0 =
      (t.contourHeights 0).getD (i - 1) 0 + 1 := by
  rw [contourHeights_node_zero]
  have hi : i = (i - 1) + 1 := by omega
  conv_lhs => rw [hi]
  rw [List.getD_cons_succ]
  have hlen : ((t.contourHeights 0).map (· + 1)).length = 2 * t.numNodes + 1 := by
    rw [List.length_map, length_contourHeights]
  have hlt : i - 1 < ((t.contourHeights 0).map (· + 1)).length := by omega
  rw [List.getD_append _ _ _ _ hlt]
  have hlt' : i - 1 < (t.contourHeights 0).length := by
    rw [length_contourHeights]; omega
  rw [List.getD_eq_getElem (l := (t.contourHeights 0).map (· + 1)) (d := 0) (n := i - 1) hlt]
  rw [List.getD_eq_getElem (l := t.contourHeights 0) (d := 0) (n := i - 1) hlt']
  simp

private theorem getD_contourHeights_node_s (ε : SignType) (t s : IncrementTree) {i : ℕ}
    (hip : 2 * t.numNodes + 2 ≤ i) :
    (contourHeights (BinaryTree.node ε t s) 0).getD i 0 =
      (s.contourHeights 0).getD (i - (2 * t.numNodes + 2)) 0 := by
  rw [contourHeights_node_zero]
  have hi : i = (i - 1) + 1 := by omega
  conv_lhs => rw [hi]
  rw [List.getD_cons_succ]
  have hlen : ((t.contourHeights 0).map (· + 1)).length = 2 * t.numNodes + 1 := by
    rw [List.length_map, length_contourHeights]
  have hge : ((t.contourHeights 0).map (· + 1)).length ≤ i - 1 := by omega
  rw [List.getD_append_right _ _ _ _ hge]
  congr 1
  omega

private theorem minHeight_node_t_t (ε : SignType) (t s : IncrementTree) {i j : ℕ}
    (hi1 : 1 ≤ i) (hip : i < 2 * t.numNodes + 2)
    (hj1 : 1 ≤ j) (hjp : j < 2 * t.numNodes + 2) :
    minHeight (BinaryTree.node ε t s) i j = t.minHeight (i - 1) (j - 1) + 1 := by
  apply le_antisymm
  · obtain ⟨k, hk, hkmin⟩ := exists_minHeight_eq t (i - 1) (j - 1)
    have hkd := (mem_uIcc_nat_iff (i - 1) (j - 1) k).1 hk
    have hk' : k + 1 ∈ uIcc i j := by
      rw [mem_uIcc_nat_iff]
      rcases hkd with ⟨a, b⟩ | ⟨a, b⟩
      · left; omega
      · right; omega
    calc minHeight (BinaryTree.node ε t s) i j
        ≤ (contourHeights (BinaryTree.node ε t s) 0).getD (k + 1) 0 :=
          minHeight_le_getD _ hk'
      _ = (t.contourHeights 0).getD k 0 + 1 := by
            have h := getD_contourHeights_node_t ε t s (i := k + 1) (by omega) (by omega)
            rw [show k + 1 - 1 = k by omega] at h
            exact h
      _ = t.minHeight (i - 1) (j - 1) + 1 := by rw [← hkmin]
  · obtain ⟨k, hk, hkmin⟩ := exists_minHeight_eq (BinaryTree.node ε t s) i j
    have hkd := (mem_uIcc_nat_iff i j k).1 hk
    have hk1 : 1 ≤ k := by rcases hkd with ⟨a, b⟩ | ⟨a, b⟩ <;> omega
    have hkp : k < 2 * t.numNodes + 2 := by rcases hkd with ⟨a, b⟩ | ⟨a, b⟩ <;> omega
    have hkm : k - 1 ∈ uIcc (i - 1) (j - 1) := by
      rw [mem_uIcc_nat_iff]
      rcases hkd with ⟨a, b⟩ | ⟨a, b⟩
      · left; omega
      · right; omega
    calc t.minHeight (i - 1) (j - 1) + 1
        ≤ (t.contourHeights 0).getD (k - 1) 0 + 1 := by
          gcongr
          exact minHeight_le_getD t hkm
      _ = (contourHeights (BinaryTree.node ε t s) 0).getD k 0 := by
          rw [getD_contourHeights_node_t ε t s hk1 hkp]
      _ = minHeight (BinaryTree.node ε t s) i j := hkmin.symm

private theorem minHeight_node_s_s (ε : SignType) (t s : IncrementTree) {i j : ℕ}
    (hip : 2 * t.numNodes + 2 ≤ i) (hjp : 2 * t.numNodes + 2 ≤ j) :
    minHeight (BinaryTree.node ε t s) i j =
      s.minHeight (i - (2 * t.numNodes + 2)) (j - (2 * t.numNodes + 2)) := by
  apply le_antisymm
  · obtain ⟨k, hk, hkmin⟩ := exists_minHeight_eq s (i - (2 * t.numNodes + 2))
      (j - (2 * t.numNodes + 2))
    have hkd := (mem_uIcc_nat_iff (i - (2 * t.numNodes + 2))
      (j - (2 * t.numNodes + 2)) k).1 hk
    have hk' : k + (2 * t.numNodes + 2) ∈ uIcc i j := by
      rw [mem_uIcc_nat_iff]
      rcases hkd with ⟨a, b⟩ | ⟨a, b⟩
      · left; omega
      · right; omega
    calc minHeight (BinaryTree.node ε t s) i j
        ≤ (contourHeights (BinaryTree.node ε t s) 0).getD (k + (2 * t.numNodes + 2)) 0 :=
          minHeight_le_getD _ hk'
      _ = (s.contourHeights 0).getD k 0 := by
            have h := getD_contourHeights_node_s ε t s
              (i := k + (2 * t.numNodes + 2)) (by omega)
            rw [show k + (2 * t.numNodes + 2) - (2 * t.numNodes + 2) = k by omega] at h
            exact h
      _ = s.minHeight (i - (2 * t.numNodes + 2)) (j - (2 * t.numNodes + 2)) := by
            rw [← hkmin]
  · obtain ⟨k, hk, hkmin⟩ := exists_minHeight_eq (BinaryTree.node ε t s) i j
    have hkd := (mem_uIcc_nat_iff i j k).1 hk
    have hkp : 2 * t.numNodes + 2 ≤ k := by rcases hkd with ⟨a, b⟩ | ⟨a, b⟩ <;> omega
    have hkm : k - (2 * t.numNodes + 2) ∈
        uIcc (i - (2 * t.numNodes + 2)) (j - (2 * t.numNodes + 2)) := by
      rw [mem_uIcc_nat_iff]
      rcases hkd with ⟨a, b⟩ | ⟨a, b⟩
      · left; omega
      · right; omega
    calc s.minHeight (i - (2 * t.numNodes + 2)) (j - (2 * t.numNodes + 2))
        ≤ (s.contourHeights 0).getD (k - (2 * t.numNodes + 2)) 0 :=
          minHeight_le_getD s hkm
      _ = (contourHeights (BinaryTree.node ε t s) 0).getD k 0 := by
          rw [getD_contourHeights_node_s ε t s hkp]
      _ = minHeight (BinaryTree.node ε t s) i j := hkmin.symm

private theorem minHeight_node_cross (ε : SignType) (t s : IncrementTree) {i j : ℕ}
    (hip : i < 2 * t.numNodes + 2) (hjp : 2 * t.numNodes + 2 ≤ j) :
    minHeight (BinaryTree.node ε t s) i j = 0 := by
  have hp : 2 * t.numNodes + 2 ∈ uIcc i j := by
    rw [mem_uIcc_nat_iff]
    left
    omega
  apply le_antisymm
  · calc minHeight (BinaryTree.node ε t s) i j
        ≤ (contourHeights (BinaryTree.node ε t s) 0).getD (2 * t.numNodes + 2) 0 :=
          minHeight_le_getD _ hp
      _ = (s.contourHeights 0).getD 0 0 := by
          have h := getD_contourHeights_node_s ε t s (i := 2 * t.numNodes + 2) le_rfl
          rw [Nat.sub_self] at h
          exact h
      _ = 0 := getD_contourHeights_zero s
  · exact Nat.zero_le _

private theorem minHeight_node_s_t (ε : SignType) (t s : IncrementTree) {i j : ℕ}
    (hip : 2 * t.numNodes + 2 ≤ i) (hjp : j < 2 * t.numNodes + 2) :
    minHeight (BinaryTree.node ε t s) i j = 0 := by
  rw [minHeight_comm]
  exact minHeight_node_cross ε t s hjp hip

private theorem heightForm_node (ε : SignType) (t s : IncrementTree) (w : ℕ → ℝ) :
    heightForm (BinaryTree.node ε t s) w =
      heightForm t (fun k => w (k + 1)) +
      heightForm s (fun k => w (k + 2 * t.numNodes + 2)) +
      (∑ k ∈ range (2 * t.numNodes + 1), w (k + 1)) ^ 2 := by
  let p := 2 * t.numNodes + 2
  let q := 2 * s.numNodes + 1
  have htot : 2 * (BinaryTree.node ε t s).numNodes + 1 = p + q := by
    simp only [BinaryTree.numNodes]; omega
  have hmain : (∑ i ∈ range (p + q), ∑ j ∈ range (p + q),
        w i * w j * minHeight (BinaryTree.node ε t s) i j) =
      (∑ a ∈ range (2 * t.numNodes + 1), ∑ b ∈ range (2 * t.numNodes + 1),
        w (a + 1) * w (b + 1) * t.minHeight a b) +
      (∑ a ∈ range q, ∑ c ∈ range q, w (a + p) * w (c + p) * s.minHeight a c) +
      (∑ k ∈ range (2 * t.numNodes + 1), w (k + 1)) ^ 2 := by
    let F : ℕ → ℕ → ℝ := fun i j => w i * w j * minHeight (BinaryTree.node ε t s) i j
    have hzero_i : ∀ j, F 0 j = 0 := by
      intro j
      simp [F, minHeight_zero_left]
    have hzero_j : ∀ i, F i 0 = 0 := by
      intro i
      simp [F, minHeight_zero_right]
    have hpart1 : (∑ i ∈ range p, ∑ j ∈ range (p + q), F i j) =
        ∑ a ∈ range (2 * t.numNodes + 1),
          (∑ b ∈ range (2 * t.numNodes + 1), F (a + 1) (b + 1)) := by
      change (∑ i ∈ range ((2 * t.numNodes + 1) + 1), ∑ j ∈ range (p + q), F i j) = _
      rw [Finset.sum_range_succ']
      have h0 : (∑ j ∈ range (p + q), F 0 j) = 0 := by
        apply Finset.sum_eq_zero; intro j _; exact hzero_i j
      rw [h0, add_zero]
      refine Finset.sum_congr rfl ?_
      intro a ha
      rw [Finset.sum_range_add]
      change (∑ j ∈ range ((2 * t.numNodes + 1) + 1), F (a + 1) j) +
        (∑ j ∈ range q, F (a + 1) (p + j)) = _
      rw [Finset.sum_range_succ']
      have h0' : F (a + 1) 0 = 0 := hzero_j (a + 1)
      rw [h0', add_zero]
      have hcross : ∀ c ∈ range q, F (a + 1) (p + c) = 0 := by
        intro c _
        rw [mem_range] at ha
        have h := minHeight_node_cross ε t s (i := a + 1) (j := p + c)
          (by omega) (by omega)
        simp [F, h]
      rw [Finset.sum_eq_zero hcross, add_zero]
    have hpart2 : (∑ i ∈ range q, ∑ j ∈ range (p + q), F (p + i) j) =
        ∑ a ∈ range q, ∑ c ∈ range q, F (p + a) (p + c) := by
      refine Finset.sum_congr rfl ?_
      intro a _
      rw [Finset.sum_range_add]
      change (∑ j ∈ range ((2 * t.numNodes + 1) + 1), F (p + a) j) +
        (∑ j ∈ range q, F (p + a) (p + j)) = _
      rw [Finset.sum_range_succ']
      have h0' : F (p + a) 0 = 0 := hzero_j (p + a)
      rw [h0', add_zero]
      have hcross : ∀ b ∈ range (2 * t.numNodes + 1), F (p + a) (b + 1) = 0 := by
        intro b hb
        rw [mem_range] at hb
        have h := minHeight_node_s_t ε t s (i := p + a) (j := b + 1)
          (by omega) (by omega)
        simp [F, h]
      rw [Finset.sum_eq_zero hcross, zero_add]
    have hout : (∑ i ∈ range (p + q), ∑ j ∈ range (p + q), F i j) =
        (∑ i ∈ range p, ∑ j ∈ range (p + q), F i j) +
        (∑ i ∈ range q, ∑ j ∈ range (p + q), F (p + i) j) := by
      rw [Finset.sum_range_add]
    rw [hout, hpart1, hpart2]
    have hFtt : ∀ a ∈ range (2 * t.numNodes + 1),
        ∀ b ∈ range (2 * t.numNodes + 1), F (a + 1) (b + 1) =
        w (a + 1) * w (b + 1) * (t.minHeight a b + 1) := by
      intro a ha b hb
      rw [mem_range] at ha hb
      simp only [F]
      rw [minHeight_node_t_t ε t s (i := a + 1) (j := b + 1)
        (by omega) (by omega) (by omega) (by omega)]
      have ha' : a + 1 - 1 = a := by omega
      have hb' : b + 1 - 1 = b := by omega
      rw [ha', hb']
      push_cast
      ring
    have hFss : ∀ a c, F (p + a) (p + c) =
        w (a + p) * w (c + p) * s.minHeight a c := by
      intro a c
      simp only [F]
      rw [minHeight_node_s_s ε t s (i := p + a) (j := p + c) (by omega) (by omega)]
      have ha : p + a - p = a := by omega
      have hc : p + c - p = c := by omega
      rw [ha, hc, Nat.add_comm p a, Nat.add_comm p c]
    rw [Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => hFtt a ha b hb]
    simp only [hFss]
    have hTT : (∑ a ∈ range (2 * t.numNodes + 1),
        ∑ b ∈ range (2 * t.numNodes + 1), w (a + 1) * w (b + 1) * (t.minHeight a b + 1)) =
        (∑ a ∈ range (2 * t.numNodes + 1),
          ∑ b ∈ range (2 * t.numNodes + 1), w (a + 1) * w (b + 1) * t.minHeight a b) +
        (∑ k ∈ range (2 * t.numNodes + 1), w (k + 1)) ^ 2 := by
      have hsplit : ∀ a b, w (a + 1) * w (b + 1) * (t.minHeight a b + 1) =
          w (a + 1) * w (b + 1) * t.minHeight a b + w (a + 1) * w (b + 1) := by
        intro a b; ring
      simp only [hsplit, Finset.sum_add_distrib]
      congr 1
      rw [sq, Finset.sum_mul_sum]
    rw [hTT]
    ring
  simp only [heightForm]
  rw [htot]
  exact hmain

-- Shape/sign decomposition

@[reducible]
private def EdgeType : BinaryTree Unit → Type
  | .nil => PEmpty
  | .node _ t s => PUnit ⊕ EdgeType t ⊕ EdgeType s

@[instance_reducible]
private def edgeFintype : (S : BinaryTree Unit) → Fintype (EdgeType S)
  | .nil => inferInstanceAs (Fintype PEmpty)
  | .node _ t s =>
      letI := edgeFintype t
      letI := edgeFintype s
      inferInstanceAs (Fintype (PUnit ⊕ EdgeType t ⊕ EdgeType s))

private instance instFintypeEdgeType (S : BinaryTree Unit) :
    Fintype (EdgeType S) :=
  edgeFintype S

@[instance_reducible]
private def edgeDecidableEq : (S : BinaryTree Unit) → DecidableEq (EdgeType S)
  | .nil => inferInstanceAs (DecidableEq PEmpty)
  | .node _ t s =>
      letI := edgeDecidableEq t
      letI := edgeDecidableEq s
      inferInstanceAs (DecidableEq (PUnit ⊕ EdgeType t ⊕ EdgeType s))

private instance instDecidableEqEdgeType (S : BinaryTree Unit) : DecidableEq (EdgeType S) :=
  edgeDecidableEq S

private def treeShape : IncrementTree → BinaryTree Unit
  | .nil => .nil
  | .node _ t s => .node () (treeShape t) (treeShape s)

private theorem numNodes_treeShape (T : IncrementTree) :
    (treeShape T).numNodes = T.numNodes := by
  induction T with
  | nil => rfl
  | node ε t s iht ihs =>
    simp [treeShape, BinaryTree.numNodes, iht, ihs]

private def ofSigns : (S : BinaryTree Unit) → (EdgeType S → SignType) → IncrementTree
  | .nil, _ => .nil
  | .node () t s, f =>
      .node (f (Sum.inl PUnit.unit))
        (ofSigns t fun e => f (Sum.inr (Sum.inl e)))
        (ofSigns s fun e => f (Sum.inr (Sum.inr e)))

private theorem numNodes_ofSigns (S : BinaryTree Unit) (f : EdgeType S → SignType) :
    (ofSigns S f).numNodes = S.numNodes := by
  induction S with
  | nil => rfl
  | node _ t s iht ihs =>
    simp [ofSigns, BinaryTree.numNodes, iht, ihs]

private theorem treeShape_ofSigns (S : BinaryTree Unit) (f : EdgeType S → SignType) :
    treeShape (ofSigns S f) = S := by
  induction S with
  | nil => rfl
  | node _ t s iht ihs =>
    simp [ofSigns, treeShape, iht, ihs]

private def nodeEquiv (t s : BinaryTree Unit) :
    {T : IncrementTree // treeShape T = .node () t s} ≃
      SignType × {T1 : IncrementTree // treeShape T1 = t} ×
        {T2 : IncrementTree // treeShape T2 = s} where
  toFun T :=
    match T with
    | ⟨.nil, h⟩ => absurd h (by simp [treeShape])
    | ⟨.node ε T1 T2, h⟩ =>
        have h' := BinaryTree.node.inj (show
          BinaryTree.node () (treeShape T1) (treeShape T2) =
            BinaryTree.node () t s from h)
        ⟨ε, ⟨T1, h'.2.1⟩, ⟨T2, h'.2.2⟩⟩
  invFun p := ⟨.node p.1 p.2.1.1 p.2.2.1,
    by simp [treeShape, p.2.1.2, p.2.2.2]⟩
  left_inv T := by
    rcases T with ⟨T, h⟩
    cases T with
    | nil => simp [treeShape] at h
    | node ε T1 T2 => exact Subtype.ext rfl
  right_inv p := by
    rcases p with ⟨ε, ⟨T1, h1⟩, ⟨T2, h2⟩⟩
    rfl

private def nilShapeEquiv : {T : IncrementTree // treeShape T = .nil} ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨.nil, rfl⟩
  left_inv T := by
    rcases T with ⟨T, h⟩
    cases T with
    | nil => rfl
    | node _ _ _ => simp [treeShape] at h
  right_inv _ := rfl

private theorem shapeFinite : (S : BinaryTree Unit) → Finite {T : IncrementTree // treeShape T = S}
  | .nil => Finite.of_equiv Unit nilShapeEquiv.symm
  | .node _ t s =>
      haveI := shapeFinite t
      haveI := shapeFinite s
      Finite.of_equiv (SignType × {T1 : IncrementTree // treeShape T1 = t} ×
        {T2 : IncrementTree // treeShape T2 = s}) (nodeEquiv t s).symm

private noncomputable instance instFintypeTreeOfShape (S : BinaryTree Unit) :
    Fintype {T : IncrementTree // treeShape T = S} := by
  haveI := shapeFinite S
  exact Fintype.ofFinite _

private def zeroShapeEquiv : {S : BinaryTree Unit // S.numNodes = 0} ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨.nil, rfl⟩
  left_inv S := by
    rcases S with ⟨S, h⟩
    cases S with
    | nil => rfl
    | node _ _ _ => simp [BinaryTree.numNodes] at h
  right_inv _ := rfl

private def shapeNumNodesEquiv (n : ℕ) :
    {S : BinaryTree Unit // S.numNodes = n + 1} ≃
      Σ i : Fin (n + 1), {t : BinaryTree Unit // t.numNodes = i.1} ×
        {s : BinaryTree Unit // s.numNodes = n - i.1} where
  toFun S :=
    match S with
    | ⟨.nil, h⟩ => by simp [BinaryTree.numNodes] at h
    | ⟨.node () t s, h⟩ =>
        have hts : t.numNodes + s.numNodes = n := by
          simp only [BinaryTree.numNodes] at h; omega
        let i : Fin (n + 1) := ⟨t.numNodes, by omega⟩
        have hs : s.numNodes = n - i.1 := by dsimp [i]; omega
        ⟨i, ⟨t, rfl⟩, ⟨s, hs⟩⟩
  invFun x :=
    match x with
    | ⟨i, ⟨t, ht⟩, ⟨s, hs⟩⟩ =>
        ⟨.node () t s, by simp only [BinaryTree.numNodes, ht, hs]; omega⟩
  left_inv S := by
    rcases S with ⟨S, hS⟩
    cases S with
    | nil => simp [BinaryTree.numNodes] at hS
    | node _ t s => rfl
  right_inv x := by
    rcases x with ⟨⟨k, hk⟩, ⟨t, ht⟩, ⟨s, hs⟩⟩
    dsimp only at ht hs ⊢
    subst ht
    rfl

@[instance_reducible]
private noncomputable def shapeNumNodesFintype (n : ℕ) :
    Fintype {S : BinaryTree Unit // S.numNodes = n} := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => exact Fintype.ofEquiv Unit zeroShapeEquiv.symm
    | succ m =>
      haveI hfib : ∀ i : Fin (m + 1),
          Fintype ({t : BinaryTree Unit // t.numNodes = i.1} ×
            {s : BinaryTree Unit // s.numNodes = m - i.1}) := by
        intro i
        letI := ih i.1 i.2
        letI := ih (m - i.1) (by omega)
        infer_instance
      exact Fintype.ofEquiv _ (shapeNumNodesEquiv m).symm

private noncomputable instance instFintypeShapeNumNodes (n : ℕ) :
    Fintype {S : BinaryTree Unit // S.numNodes = n} := shapeNumNodesFintype n

private noncomputable instance instFintypeIncrementTreeWithEdges (n : ℕ) :
    Fintype (IncrementTreeWithEdges n) := by
  haveI := IncrementTreeWithEdges.instFinite n
  exact Fintype.ofFinite _

private def piSumEquiv (t s : BinaryTree Unit) :
    ((PUnit ⊕ EdgeType t ⊕ EdgeType s) → SignType) ≃
      SignType × (EdgeType t → SignType) × (EdgeType s → SignType) where
  toFun f := (f (Sum.inl PUnit.unit),
    (fun e => f (Sum.inr (Sum.inl e))), (fun e => f (Sum.inr (Sum.inr e))))
  invFun p := fun x =>
    match x with
    | Sum.inl _ => p.1
    | Sum.inr (Sum.inl e) => p.2.1 e
    | Sum.inr (Sum.inr e) => p.2.2 e
  left_inv f := by
    funext x
    rcases x with u | (e | e)
    · cases u; rfl
    · rfl
    · rfl
  right_inv p := by
    rcases p with ⟨ε, f_t, f_s⟩
    rfl

private theorem sum_shape_eq_sum_signs (S : BinaryTree Unit) {M : Type*} [AddCommMonoid M]
    (F : IncrementTree → M) :
    ∑ T : {T : IncrementTree // treeShape T = S}, F T.1 =
      ∑ f : EdgeType S → SignType, F (ofSigns S f) := by
  induction S generalizing F with
  | nil =>
    let e0 : {T : IncrementTree // treeShape T = .nil} ≃ Unit := nilShapeEquiv
    let e2 : (EdgeType .nil → SignType) ≃ Unit := {
      toFun := fun _ => ()
      invFun := fun _ => fun x => PEmpty.elim x
      left_inv := fun f => by funext x; exact PEmpty.elim x
      right_inv := fun _ => rfl }
    rw [Fintype.sum_equiv e0 (fun T => F T.1) (fun _ : Unit => F .nil) (fun T => by
      rcases T with ⟨T, h⟩
      cases T with
      | nil => rfl
      | node _ _ _ => simp [treeShape] at h)]
    rw [Fintype.sum_equiv e2 (fun f => F (ofSigns .nil f)) (fun _ : Unit => F .nil)
      (fun f => rfl)]
  | node _ t s iht ihs =>
    calc
      ∑ T : {T : IncrementTree // treeShape T = .node () t s}, F T.1
          = ∑ p : SignType × {T1 : IncrementTree // treeShape T1 = t} ×
              {T2 : IncrementTree // treeShape T2 = s},
              F (.node p.1 p.2.1.1 p.2.2.1) := by
            refine Fintype.sum_equiv (nodeEquiv t s) _ _ ?_
            intro T
            rcases T with ⟨T, h⟩
            cases T with
            | nil => simp [treeShape] at h
            | node ε T1 T2 => rfl
      _ = ∑ ε : SignType, ∑ T1 : {T1 : IncrementTree // treeShape T1 = t},
            ∑ T2 : {T2 : IncrementTree // treeShape T2 = s},
              F (.node ε T1.1 T2.1) := by
            simp only [Fintype.sum_prod_type]
      _ = ∑ ε : SignType, ∑ f_t : EdgeType t → SignType,
            ∑ T2 : {T2 : IncrementTree // treeShape T2 = s},
              F (.node ε (ofSigns t f_t) T2.1) := by
            refine Finset.sum_congr rfl fun ε _ => ?_
            exact iht (fun T1 => ∑ T2 : {T2 : IncrementTree // treeShape T2 = s},
              F (.node ε T1 T2.1))
      _ = ∑ ε : SignType, ∑ f_t : EdgeType t → SignType,
            ∑ f_s : EdgeType s → SignType,
              F (.node ε (ofSigns t f_t) (ofSigns s f_s)) := by
            refine Finset.sum_congr rfl fun ε _ =>
              Finset.sum_congr rfl fun f_t _ => ?_
            exact ihs (fun T2 => F (.node ε (ofSigns t f_t) T2))
      _ = ∑ f : EdgeType (.node () t s) → SignType,
            F (ofSigns (.node () t s) f) := by
            change (∑ ε : SignType, ∑ f_t : EdgeType t → SignType,
              ∑ f_s : EdgeType s → SignType,
                F (.node ε (ofSigns t f_t) (ofSigns s f_s))) =
              ∑ f : (PUnit ⊕ EdgeType t ⊕ EdgeType s) → SignType,
                F (ofSigns (.node () t s) f)
            have h := Fintype.sum_equiv (piSumEquiv t s)
              (fun f : (PUnit ⊕ EdgeType t ⊕ EdgeType s) → SignType =>
                F (ofSigns (.node () t s) f))
              (fun p : SignType × (EdgeType t → SignType) × (EdgeType s → SignType) =>
                F (.node p.1 (ofSigns t p.2.1) (ofSigns s p.2.2)))
              (fun f => rfl)
            simpa only [Fintype.sum_prod_type] using h.symm

private theorem sum_incrementTreeWithEdges_eq_sum_shapes {M : Type*} [AddCommMonoid M]
    (n : ℕ) (F : IncrementTree → M) :
    ∑ T : IncrementTreeWithEdges n, F T.1 =
      ∑ S : {S : BinaryTree Unit // S.numNodes = n},
        ∑ f : EdgeType S.1 → SignType, F (ofSigns S.1 f) := by
  let e : IncrementTreeWithEdges n ≃
      Σ S : {S : BinaryTree Unit // S.numNodes = n},
        {T : IncrementTree // treeShape T = S.1} := {
    toFun T := ⟨⟨treeShape T.1, by rw [numNodes_treeShape]; exact T.2⟩, ⟨T.1, rfl⟩⟩
    invFun p := ⟨p.2.1, by rw [← numNodes_treeShape p.2.1, p.2.2, p.1.2]⟩
    left_inv T := Subtype.ext rfl
    right_inv p := by
      rcases p with ⟨⟨S, hS⟩, ⟨T, hT⟩⟩
      cases hT
      rfl
  }
  rw [Fintype.sum_equiv e (fun T : IncrementTreeWithEdges n => F T.1)
    (fun p : Σ S : {S : BinaryTree Unit // S.numNodes = n},
      {T : IncrementTree // treeShape T = S.1} => F p.2.1) (fun T => rfl)]
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun S _ => sum_shape_eq_sum_signs S.1 F

-- Edge weights and linear form

private def edgeWeight : (S : BinaryTree Unit) → (ℕ → ℝ) → EdgeType S → ℝ
  | .nil, _, e => nomatch e
  | .node () t _, w, Sum.inl _ =>
      ∑ j ∈ range (2 * t.numNodes + 1), w (j + 1)
  | .node () t _, w, Sum.inr (Sum.inl e) =>
      edgeWeight t (fun j => w (j + 1)) e
  | .node () t s, w, Sum.inr (Sum.inr e) =>
      edgeWeight s (fun j => w (j + 2 * t.numNodes + 2)) e

private theorem edgeWeight_node_inl (t s : BinaryTree Unit) (w : ℕ → ℝ) (u : PUnit) :
    edgeWeight (.node () t s) w (Sum.inl u) =
      ∑ j ∈ range (2 * t.numNodes + 1), w (j + 1) := by cases u; rfl

private theorem edgeWeight_node_inl_inr (t s : BinaryTree Unit) (w : ℕ → ℝ) (e : EdgeType t) :
    edgeWeight (.node () t s) w (Sum.inr (Sum.inl e)) =
      edgeWeight t (fun j => w (j + 1)) e := rfl

private theorem edgeWeight_node_inr_inr (t s : BinaryTree Unit) (w : ℕ → ℝ) (e : EdgeType s) :
    edgeWeight (.node () t s) w (Sum.inr (Sum.inr e)) =
      edgeWeight s (fun j => w (j + 2 * t.numNodes + 2)) e := rfl

private theorem contourLabels_add (T : IncrementTree) (x a : ℤ) :
    T.contourLabels (x + a) = (T.contourLabels x).map (· + a) := by
  induction T generalizing x with
  | nil => simp [contourLabels]
  | node ε t s iht ihs =>
    change (x + a) :: (contourLabels t (x + a + (ε : ℤ)) ++ contourLabels s (x + a)) =
      (x :: (contourLabels t (x + (ε : ℤ)) ++ contourLabels s x)).map (· + a)
    simp only [List.map_cons, List.map_append]
    have h1 : x + a + (ε : ℤ) = (x + (ε : ℤ)) + a := by ring
    rw [h1, iht, ihs]

private theorem getD_contourLabels_add (T : IncrementTree) (x a : ℤ) {k : ℕ}
    (hk : k ≤ 2 * T.numNodes) :
    (T.contourLabels (x + a)).getD k 0 = (T.contourLabels x).getD k 0 + a := by
  rw [contourLabels_add]
  have hlt : k < (T.contourLabels x).length := by rw [length_contourLabels]; omega
  have hlt' : k < ((T.contourLabels x).map (· + a)).length := by
    rw [List.length_map]; exact hlt
  rw [List.getD_eq_getElem (l := (T.contourLabels x).map (· + a)) (d := 0) (n := k) hlt']
  rw [List.getD_eq_getElem (l := T.contourLabels x) (d := 0) (n := k) hlt]
  simp

private theorem getD_contourLabels_node_t (ε : SignType) (t s : IncrementTree) {k : ℕ}
    (hk1 : 1 ≤ k) (hkp : k < 2 * t.numNodes + 2) :
    (contourLabels (BinaryTree.node ε t s) 0).getD k 0 =
      (t.contourLabels ε).getD (k - 1) 0 := by
  have hdef : contourLabels (BinaryTree.node ε t s) 0 =
      0 :: (contourLabels t (0 + (ε : ℤ)) ++ contourLabels s 0) := rfl
  rw [hdef]
  have hk : k = (k - 1) + 1 := by omega
  conv_lhs => rw [hk]
  rw [List.getD_cons_succ]
  simp only [zero_add]
  have hlen : (contourLabels t (ε : ℤ)).length = 2 * t.numNodes + 1 := by
    rw [length_contourLabels]
  have hlt : k - 1 < (contourLabels t (ε : ℤ)).length := by omega
  rw [List.getD_append _ _ _ _ hlt]

private theorem getD_contourLabels_node_s (ε : SignType) (t s : IncrementTree) {k : ℕ}
    (hkp : 2 * t.numNodes + 2 ≤ k) :
    (contourLabels (BinaryTree.node ε t s) 0).getD k 0 =
      (s.contourLabels 0).getD (k - (2 * t.numNodes + 2)) 0 := by
  have hdef : contourLabels (BinaryTree.node ε t s) 0 =
      0 :: (contourLabels t (0 + (ε : ℤ)) ++ contourLabels s 0) := rfl
  rw [hdef]
  have hk : k = (k - 1) + 1 := by omega
  conv_lhs => rw [hk]
  rw [List.getD_cons_succ]
  simp only [zero_add]
  have hlen : (contourLabels t (ε : ℤ)).length = 2 * t.numNodes + 1 := by
    rw [length_contourLabels]
  have hge : (contourLabels t (ε : ℤ)).length ≤ k - 1 := by omega
  rw [List.getD_append_right _ _ _ _ hge]
  congr 1
  omega

private theorem heightForm_eq_sum_edgeWeight (T : IncrementTree) (w : ℕ → ℝ) :
    T.heightForm w = ∑ e : EdgeType (treeShape T), (edgeWeight (treeShape T) w e) ^ 2 := by
  induction T generalizing w with
  | nil =>
    rw [heightForm]
    simp only [BinaryTree.numNodes, mul_zero, zero_add, range_one, Finset.sum_singleton]
    rw [minHeight_self, getD_contourHeights_zero]
    simp only [Nat.cast_zero, mul_zero]
    change (0 : ℝ) = ∑ e : EdgeType .nil, (edgeWeight .nil w e) ^ 2
    simp [edgeWeight]
  | node ε t s iht ihs =>
    rw [heightForm_node]
    change heightForm t (fun k => w (k + 1)) +
      heightForm s (fun k => w (k + 2 * t.numNodes + 2)) +
      (∑ k ∈ range (2 * t.numNodes + 1), w (k + 1)) ^ 2 =
      ∑ e : PUnit ⊕ EdgeType (treeShape t) ⊕ EdgeType (treeShape s),
        (edgeWeight (.node () (treeShape t) (treeShape s)) w e) ^ 2
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique]
    simp only [edgeWeight_node_inl, edgeWeight_node_inl_inr, edgeWeight_node_inr_inr]
    rw [numNodes_treeShape t]
    rw [← iht (fun k => w (k + 1)), ← ihs (fun k => w (k + 2 * t.numNodes + 2))]
    ring

private theorem sum_labels_eq_sum_edgeWeight (S : BinaryTree Unit)
    (f : EdgeType S → SignType) (w : ℕ → ℝ) :
    ∑ j ∈ range (2 * S.numNodes + 1),
        w j * (((ofSigns S f).contourLabels 0).getD j 0 : ℝ) =
      ∑ e : EdgeType S, (f e : ℝ) * edgeWeight S w e := by
  induction S generalizing w with
  | nil =>
    simp only [ofSigns, BinaryTree.numNodes, mul_zero, zero_add, range_one,
      Finset.sum_singleton]
    rw [getD_contourLabels_zero]
    simp [edgeWeight]
  | node _ t s iht ihs =>
    let ε : SignType := f (Sum.inl PUnit.unit)
    let f_t : EdgeType t → SignType := fun e => f (Sum.inr (Sum.inl e))
    let f_s : EdgeType s → SignType := fun e => f (Sum.inr (Sum.inr e))
    let T_t := ofSigns t f_t
    let T_s := ofSigns s f_s
    have hof : ofSigns (.node () t s) f = BinaryTree.node ε T_t T_s := rfl
    rw [hof]
    let p := 2 * t.numNodes + 2
    let q := 2 * s.numNodes + 1
    have htot : 2 * (BinaryTree.node () t s).numNodes + 1 = p + q := by
      simp only [BinaryTree.numNodes]; omega
    rw [htot, Finset.sum_range_add]
    have hpart1 : (∑ j ∈ range p, w j *
        (((contourLabels (BinaryTree.node ε T_t T_s) 0).getD j 0 : ℤ) : ℝ)) =
        (∑ k ∈ range (2 * t.numNodes + 1),
          w (k + 1) * (((T_t.contourLabels 0).getD k 0 : ℤ) : ℝ)) +
        (ε : ℝ) * (∑ k ∈ range (2 * t.numNodes + 1), w (k + 1)) := by
      change (∑ j ∈ range ((2 * t.numNodes + 1) + 1), w j *
        (((contourLabels (BinaryTree.node ε T_t T_s) 0).getD j 0 : ℤ) : ℝ)) = _
      rw [Finset.sum_range_succ']
      have h0 : w 0 * (((contourLabels (BinaryTree.node ε T_t T_s) 0).getD 0 0 : ℤ) : ℝ) = 0 := by
        rw [getD_contourLabels_zero]
        simp
      rw [h0, add_zero]
      have hterm : ∀ k ∈ range (2 * t.numNodes + 1),
          w (k + 1) * (((contourLabels (BinaryTree.node ε T_t T_s) 0).getD (k + 1) 0 : ℤ) : ℝ) =
          w (k + 1) * (((T_t.contourLabels 0).getD k 0 : ℤ) : ℝ) + w (k + 1) * (ε : ℝ) := by
        intro k hk
        rw [mem_range] at hk
        have hTt : T_t.numNodes = t.numNodes := numNodes_ofSigns t f_t
        have hkt : (contourLabels (BinaryTree.node ε T_t T_s) 0).getD (k + 1) 0 =
            (T_t.contourLabels ε).getD k 0 := by
          have h := getD_contourLabels_node_t ε T_t T_s (k := k + 1) (by omega)
            (by rw [hTt]; omega)
          rwa [show k + 1 - 1 = k by omega] at h
        have hkadd : (T_t.contourLabels ε).getD k 0 = (T_t.contourLabels 0).getD k 0 + (ε : ℤ) := by
          have h := getD_contourLabels_add T_t 0 (ε : ℤ) (k := k) (by rw [hTt]; omega)
          rwa [zero_add] at h
        rw [hkt, hkadd]
        push_cast
        ring
      rw [Finset.sum_congr rfl hterm]
      rw [Finset.sum_add_distrib]
      congr 1
      rw [← Finset.sum_mul, mul_comm]
    have hpart2 : (∑ j ∈ range q, w (p + j) *
        (((contourLabels (BinaryTree.node ε T_t T_s) 0).getD (p + j) 0 : ℤ) : ℝ)) =
        ∑ k ∈ range q, w (p + k) * (((T_s.contourLabels 0).getD k 0 : ℤ) : ℝ) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hTt : T_t.numNodes = t.numNodes := numNodes_ofSigns t f_t
      have h := getD_contourLabels_node_s ε T_t T_s (k := p + k) (by rw [hTt]; omega)
      rw [show p + k - (2 * T_t.numNodes + 2) = k by rw [hTt]; omega] at h
      rw [h]
    rw [hpart1, hpart2]
    have ht := iht f_t (fun k => w (k + 1))
    have hs := ihs f_s (fun k => w (p + k))
    rw [ht, hs]
    change (∑ e : EdgeType t, (f_t e : ℝ) * edgeWeight t (fun k => w (k + 1)) e) +
        (ε : ℝ) * (∑ k ∈ range (2 * t.numNodes + 1), w (k + 1)) +
        (∑ e : EdgeType s, (f_s e : ℝ) * edgeWeight s (fun k => w (p + k)) e) =
      ∑ e : EdgeType (.node () t s), (f e : ℝ) * edgeWeight (.node () t s) w e
    change (∑ e : EdgeType t, (f_t e : ℝ) * edgeWeight t (fun k => w (k + 1)) e) +
        (ε : ℝ) * (∑ k ∈ range (2 * t.numNodes + 1), w (k + 1)) +
        (∑ e : EdgeType s, (f_s e : ℝ) * edgeWeight s (fun k => w (p + k)) e) =
      ∑ e : PUnit ⊕ EdgeType t ⊕ EdgeType s,
        (f e : ℝ) * edgeWeight (.node () t s) w e
    conv_rhs => rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique]
    simp only [edgeWeight_node_inl, edgeWeight_node_inl_inr, edgeWeight_node_inr_inr]
    have hε : f (Sum.inl default) = ε := rfl
    simp only [hε, f_t, f_s]
    have hfs : (fun j : ℕ => w (j + 2 * t.numNodes + 2)) = (fun k : ℕ => w (p + k)) := by
      funext j; congr 1; simp [p]; omega
    rw [hfs]
    abel

/-- The height form is nonnegative. -/
theorem heightForm_nonneg (T : IncrementTree) (w : ℕ → ℝ) : 0 ≤ T.heightForm w := by
  rw [heightForm_eq_sum_edgeWeight]
  exact Finset.sum_nonneg fun e _ => sq_nonneg _

private theorem card_edgeType (S : BinaryTree Unit) :
    Fintype.card (EdgeType S) = S.numNodes := by
  induction S with
  | nil => simp [EdgeType]
  | node _ t s iht ihs =>
    simp [EdgeType, BinaryTree.numNodes, iht, ihs]
    omega

private def shapeHeights : BinaryTree Unit → ℕ → List ℕ
  | .nil, h => [h]
  | .node _ t s, h => h :: (shapeHeights t (h + 1) ++ shapeHeights s h)

private theorem contourHeights_ofSigns (S : BinaryTree Unit)
    (f : EdgeType S → SignType) (h : ℕ) :
    (ofSigns S f).contourHeights h = shapeHeights S h := by
  induction S generalizing h with
  | nil => rfl
  | node _ t s iht ihs =>
    change h :: ((ofSigns t (fun e => f (Sum.inr (Sum.inl e)))).contourHeights (h + 1) ++
      (ofSigns s (fun e => f (Sum.inr (Sum.inr e)))).contourHeights h) =
      h :: (shapeHeights t (h + 1) ++ shapeHeights s h)
    rw [iht, ihs]

private def shapeMinHeight (S : BinaryTree Unit) (i j : ℕ) : ℕ :=
  (uIcc i j).inf' nonempty_uIcc fun k => (shapeHeights S 0).getD k 0

private def shapeCornerDist (S : BinaryTree Unit) (i j : ℕ) : ℕ :=
  (shapeHeights S 0).getD i 0 + (shapeHeights S 0).getD j 0 - 2 * shapeMinHeight S i j

private theorem minHeight_ofSigns (S : BinaryTree Unit) (f : EdgeType S → SignType) (i j : ℕ) :
    (ofSigns S f).minHeight i j = shapeMinHeight S i j := by
  simp [minHeight, shapeMinHeight, contourHeights_ofSigns]

private theorem cornerDist_ofSigns (S : BinaryTree Unit) (f : EdgeType S → SignType) (i j : ℕ) :
    (ofSigns S f).cornerDist i j = shapeCornerDist S i j := by
  simp [cornerDist, shapeCornerDist, minHeight_ofSigns, contourHeights_ofSigns]

private theorem two_minHeight_le (T : IncrementTree) (i j : ℕ) :
    2 * T.minHeight i j ≤ (T.contourHeights 0).getD i 0 +
      (T.contourHeights 0).getD j 0 := by
  have h1 := minHeight_le_getD T (i := i) (j := j) (k := i) (by simp)
  have h2 := minHeight_le_getD T (i := i) (j := j) (k := j) (by simp)
  omega

private theorem cornerDist_eq_sub (T : IncrementTree) (i j : ℕ) :
    (T.cornerDist i j : ℝ) = ((T.contourHeights 0).getD i 0 : ℝ) +
      ((T.contourHeights 0).getD j 0 : ℝ) - 2 * (T.minHeight i j : ℝ) := by
  unfold cornerDist
  have hle := two_minHeight_le T i j
  rw [Nat.cast_sub hle]
  push_cast
  ring

private def edgeCorners : (S : BinaryTree Unit) → EdgeType S → Finset ℕ
  | .nil, e => nomatch e
  | .node () t _, Sum.inl _ => (range (2 * t.numNodes + 1)).image (· + 1)
  | .node () t _, Sum.inr (Sum.inl e) => (edgeCorners t e).image (· + 1)
  | .node () t s, Sum.inr (Sum.inr e) =>
      (edgeCorners s e).image (· + (2 * t.numNodes + 2))

private theorem edgeWeight_eq_sum_corners (S : BinaryTree Unit) (w : ℕ → ℝ)
    (e : EdgeType S) :
    edgeWeight S w e = ∑ x ∈ edgeCorners S e, w x := by
  induction S generalizing w with
  | nil => exact nomatch e
  | node _ t s iht ihs =>
    rcases e with ⟨⟩ | ⟨e | e⟩
    · simp only [edgeWeight, edgeCorners]
      rw [Finset.sum_image]
      intro x _ y _ hxy
      dsimp only at hxy
      omega
    · simp only [edgeWeight, edgeCorners]
      rw [Finset.sum_image]
      · exact iht (fun j => w (j + 1)) e
      · intro x _ y _ hxy
        dsimp only at hxy
        omega
    · simp only [edgeWeight, edgeCorners]
      rw [Finset.sum_image]
      · exact ihs (fun j => w (j + 2 * t.numNodes + 2)) e
      · intro x _ y _ hxy
        dsimp only at hxy
        omega

private theorem edgeWeight_sub (S : BinaryTree Unit) (w v : ℕ → ℝ) (e : EdgeType S) :
    edgeWeight S (fun x => w x - v x) e = edgeWeight S w e - edgeWeight S v e := by
  simp only [edgeWeight_eq_sum_corners, Finset.sum_sub_distrib]

private theorem edgeWeight_indicator_eq_zero_or_one (S : BinaryTree Unit) (i : ℕ)
    (e : EdgeType S) :
    edgeWeight S (fun x => if x = i then (1 : ℝ) else 0) e = 0 ∨
      edgeWeight S (fun x => if x = i then (1 : ℝ) else 0) e = 1 := by
  rw [edgeWeight_eq_sum_corners]
  by_cases hi : i ∈ edgeCorners S e
  · right
    rw [Finset.sum_eq_single i]
    · simp
    · intro x _ hxi
      simp [hxi]
    · intro h
      exact absurd hi h
  · left
    rw [Finset.sum_eq_zero]
    simp [hi]

private theorem edgeWeight_sub_delta_abs_le_one (S : BinaryTree Unit) (i j : ℕ)
    (e : EdgeType S) :
    |edgeWeight S (fun x => (if x = i then (1 : ℝ) else 0) -
      (if x = j then (1 : ℝ) else 0)) e| ≤ 1 := by
  rw [edgeWeight_sub]
  rcases edgeWeight_indicator_eq_zero_or_one S i e with h1 | h1 <;>
    rcases edgeWeight_indicator_eq_zero_or_one S j e with h2 | h2 <;>
    simp [h1, h2]

private theorem edgeWeight_sub_delta_sq (S : BinaryTree Unit) (i j : ℕ) (e : EdgeType S) :
    (edgeWeight S (fun x => (if x = i then (1 : ℝ) else 0) -
      (if x = j then (1 : ℝ) else 0)) e) ^ 2 =
      if edgeWeight S (fun x => (if x = i then (1 : ℝ) else 0) -
        (if x = j then (1 : ℝ) else 0)) e ≠ 0 then (1 : ℝ) else 0 := by
  rw [edgeWeight_sub]
  rcases edgeWeight_indicator_eq_zero_or_one S i e with h1 | h1 <;>
    rcases edgeWeight_indicator_eq_zero_or_one S j e with h2 | h2 <;>
    simp [h1, h2]

private theorem sum_delta_delta {R k l : ℕ} (hk : k < R) (hl : l < R)
    (f : ℕ → ℕ → ℝ) :
    ∑ a ∈ range R, ∑ b ∈ range R,
        (if a = k then (1 : ℝ) else 0) * (if b = l then (1 : ℝ) else 0) * f a b = f k l := by
  rw [Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single l]
    · simp
    · intro b _ hbl
      simp [hbl]
    · intro hmem
      exact absurd (Finset.mem_range.2 hl) hmem
  · intro a _ hak
    simp [hak]
  · intro hmem
    exact absurd (Finset.mem_range.2 hk) hmem

private theorem heightForm_sub_delta (T : IncrementTree) (i j : ℕ)
    (hi : i ≤ 2 * T.numNodes) (hj : j ≤ 2 * T.numNodes) :
    T.heightForm (fun x => (if x = i then (1 : ℝ) else 0) -
      (if x = j then (1 : ℝ) else 0)) = (T.cornerDist i j : ℝ) := by
  set R := 2 * T.numNodes + 1
  have hik : i < R := by omega
  have hjk : j < R := by omega
  rw [heightForm]
  have hsum : ∀ a b : ℕ,
      ((if a = i then (1 : ℝ) else 0) - (if a = j then (1 : ℝ) else 0)) *
        ((if b = i then (1 : ℝ) else 0) - (if b = j then (1 : ℝ) else 0)) *
        (T.minHeight a b : ℝ) =
      (if a = i then (1 : ℝ) else 0) * (if b = i then (1 : ℝ) else 0) *
        (T.minHeight a b : ℝ) -
      (if a = i then (1 : ℝ) else 0) * (if b = j then (1 : ℝ) else 0) *
        (T.minHeight a b : ℝ) -
      (if a = j then (1 : ℝ) else 0) * (if b = i then (1 : ℝ) else 0) *
        (T.minHeight a b : ℝ) +
      (if a = j then (1 : ℝ) else 0) * (if b = j then (1 : ℝ) else 0) *
        (T.minHeight a b : ℝ) := by
    intro a b; ring
  simp only [hsum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [sum_delta_delta hik hik (fun a b => (T.minHeight a b : ℝ)),
    sum_delta_delta hik hjk (fun a b => (T.minHeight a b : ℝ)),
    sum_delta_delta hjk hik (fun a b => (T.minHeight a b : ℝ)),
    sum_delta_delta hjk hjk (fun a b => (T.minHeight a b : ℝ))]
  rw [minHeight_self T i, minHeight_self T j]
  have hcomm : T.minHeight j i = T.minHeight i j := minHeight_comm T j i
  rw [hcomm]
  rw [cornerDist_eq_sub]
  ring

private theorem integral_uniformLaw_eq_smul_inv {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (f : α → E) :
    ∫ a, f a ∂(uniformLaw α : Measure α) = (Fintype.card α : ℝ)⁻¹ • ∑ a, f a := by
  rw [MeasureTheory.integral_fintype (Integrable.of_finite)]
  have hsing_enn : ∀ a : α,
      (uniformLaw α : Measure α) {a} = (Fintype.card α : ℝ≥0∞)⁻¹ := by
    intro a
    have hF : Fintype.ofFinite α = ‹Fintype α› := Subsingleton.elim _ _
    change @Measure.uniformOfFinset α _ (@Finset.univ α (Fintype.ofFinite α)) {a} = _
    rw [hF, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ a), Finset.card_univ]
  have hsing : ∀ a : α, Measure.real (uniformLaw α : Measure α) {a} = (Fintype.card α : ℝ)⁻¹ := by
    intro a
    rw [measureReal_def, hsing_enn a]
    simp [ENNReal.toReal_inv]
  simp_rw [hsing, ← Finset.smul_sum]

private theorem sum_sub_delta_labels (T : IncrementTree) {i j : ℕ}
    (hi : i ≤ 2 * T.numNodes) (hj : j ≤ 2 * T.numNodes) :
    ∑ x ∈ range (2 * T.numNodes + 1),
        ((if x = i then (1 : ℝ) else 0) - (if x = j then (1 : ℝ) else 0)) *
          (((T.contourLabels 0).getD x 0 : ℤ) : ℝ) =
      (((T.contourLabels 0).getD i 0 - (T.contourLabels 0).getD j 0 : ℤ) : ℝ) := by
  set R := 2 * T.numNodes + 1
  have hik : i < R := by omega
  have hjk : j < R := by omega
  have hsum : ∀ x : ℕ,
      ((if x = i then (1 : ℝ) else 0) - (if x = j then (1 : ℝ) else 0)) *
        (((T.contourLabels 0).getD x 0 : ℤ) : ℝ) =
      (if x = i then (1 : ℝ) else 0) * (((T.contourLabels 0).getD x 0 : ℤ) : ℝ) -
      (if x = j then (1 : ℝ) else 0) * (((T.contourLabels 0).getD x 0 : ℤ) : ℝ) := by
    intro x; ring
  simp only [hsum, Finset.sum_sub_distrib]
  have hone : ∀ k : ℕ, k < R →
      (∑ x ∈ range R, (if x = k then (1 : ℝ) else 0) *
        (((T.contourLabels 0).getD x 0 : ℤ) : ℝ)) =
        (((T.contourLabels 0).getD k 0 : ℤ) : ℝ) := by
    intro k hk
    rw [Finset.sum_eq_single k]
    · simp
    · intro x _ hxk
      simp [hxk]
    · intro hmem
      exact absurd (Finset.mem_range.2 hk) hmem
  rw [hone i hik, hone j hjk]
  push_cast
  ring

private theorem sum_signs_label_sub_pow_le (q : ℕ) {K : ℝ}
    (hK : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (s : Finset ι) (a : ι → ℝ),
      (∀ i, |a i| ≤ 1) →
      ∑ ε : ι → SignType, (∑ i ∈ s, a i * (ε i : ℝ)) ^ (2 * q) ≤
        K * (s.card : ℝ) ^ q * 3 ^ Fintype.card ι)
    (S : BinaryTree Unit) (i j : ℕ)
    (hi : i ≤ 2 * S.numNodes) (hj : j ≤ 2 * S.numNodes) :
    ∑ f : EdgeType S → SignType,
        ((((ofSigns S f).contourLabels 0).getD i 0 -
          ((ofSigns S f).contourLabels 0).getD j 0 : ℤ) : ℝ) ^ (2 * q) ≤
      K * (shapeCornerDist S i j : ℝ) ^ q * 3 ^ S.numNodes := by
  let w : ℕ → ℝ := fun x => (if x = i then (1 : ℝ) else 0) - (if x = j then (1 : ℝ) else 0)
  let u : EdgeType S → ℝ := edgeWeight S w
  have hlabel : ∀ f : EdgeType S → SignType,
      ((((ofSigns S f).contourLabels 0).getD i 0 -
        ((ofSigns S f).contourLabels 0).getD j 0 : ℤ) : ℝ) =
      ∑ e : EdgeType S, u e * (f e : ℝ) := by
    intro f
    have hnum : (ofSigns S f).numNodes = S.numNodes := numNodes_ofSigns S f
    rw [← sum_sub_delta_labels (ofSigns S f) (by rw [hnum]; exact hi) (by rw [hnum]; exact hj)]
    rw [hnum, sum_labels_eq_sum_edgeWeight S f w]
    refine Finset.sum_congr rfl fun e _ => ?_
    dsimp only [u]
    ring
  let s : Finset (EdgeType S) := Finset.univ.filter (fun e => u e ≠ 0)
  have hfilter : ∀ f : EdgeType S → SignType,
      ∑ e ∈ s, u e * (f e : ℝ) = ∑ e : EdgeType S, u e * (f e : ℝ) := by
    intro f
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro e _ he
    have hue : u e = 0 := by
      by_contra h
      exact he (Finset.mem_filter.2 ⟨Finset.mem_univ e, h⟩)
    simp [hue]
  have hsum_eq : (∑ f : EdgeType S → SignType,
      ((((ofSigns S f).contourLabels 0).getD i 0 -
        ((ofSigns S f).contourLabels 0).getD j 0 : ℤ) : ℝ) ^ (2 * q)) =
      ∑ f : EdgeType S → SignType, (∑ e ∈ s, u e * (f e : ℝ)) ^ (2 * q) := by
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [hlabel f, ← hfilter f]
  rw [hsum_eq]
  have hbound := hK (EdgeType S) s u (fun e => edgeWeight_sub_delta_abs_le_one S i j e)
  have hcard : (s.card : ℝ) = (shapeCornerDist S i j : ℝ) := by
    have hcard0 : s.card = ∑ e : EdgeType S, if u e ≠ 0 then (1 : ℕ) else 0 := by
      rw [show s = Finset.univ.filter (fun e => u e ≠ 0) from rfl, Finset.card_filter]
    have hsum_sq : (∑ e : EdgeType S, (u e) ^ 2) = (shapeCornerDist S i j : ℝ) := by
      let f₀ : EdgeType S → SignType := fun _ => 0
      have hnum : (ofSigns S f₀).numNodes = S.numNodes := numNodes_ofSigns S f₀
      calc (∑ e : EdgeType S, (u e) ^ 2)
          = (ofSigns S f₀).heightForm w := by
              rw [heightForm_eq_sum_edgeWeight (ofSigns S f₀) w, treeShape_ofSigns]
        _ = ((ofSigns S f₀).cornerDist i j : ℝ) :=
              heightForm_sub_delta (ofSigns S f₀) i j (by rw [hnum]; exact hi)
                (by rw [hnum]; exact hj)
        _ = (shapeCornerDist S i j : ℝ) := by rw [cornerDist_ofSigns]
    rw [hcard0]
    push_cast
    rw [← hsum_sq]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [edgeWeight_sub_delta_sq]
  calc ∑ f : EdgeType S → SignType, (∑ e ∈ s, u e * (f e : ℝ)) ^ (2 * q)
      ≤ K * (s.card : ℝ) ^ q * 3 ^ Fintype.card (EdgeType S) := hbound
    _ = K * (shapeCornerDist S i j : ℝ) ^ q * 3 ^ S.numNodes := by
        rw [hcard, card_edgeType]

private theorem card_shape_fun (S : BinaryTree Unit) :
    (Fintype.card (EdgeType S → SignType) : ℝ) = (3 : ℝ) ^ S.numNodes := by
  rw [Fintype.card_fun]
  have h3 : Fintype.card SignType = 3 := by decide
  rw [h3, card_edgeType]
  push_cast
  rfl

private theorem sum_shape_signs_const (S : BinaryTree Unit) (c : ℝ) :
    ∑ _f : EdgeType S → SignType, c = (3 : ℝ) ^ S.numNodes * c := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_shape_fun]

private theorem exists_integral_label_sub_pow_le_aux (q : ℕ) {K : ℝ}
    (hK : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (s : Finset ι) (a : ι → ℝ),
      (∀ i, |a i| ≤ 1) →
      ∑ ε : ι → SignType, (∑ i ∈ s, a i * (ε i : ℝ)) ^ (2 * q) ≤
        K * (s.card : ℝ) ^ q * 3 ^ Fintype.card ι)
    (n : ℕ) (G : List ℕ → ℝ) (hG : ∀ H, 0 ≤ G H) (i : ℕ) (hi : i ≤ 2 * n)
    (j : ℕ) (hj : j ≤ 2 * n) :
    ∫ T : IncrementTreeWithEdges n, G (T.1.contourHeights 0) *
        (((T.1.contourLabels 0).getD i 0 - (T.1.contourLabels 0).getD j 0 : ℤ) : ℝ) ^
          (2 * q) ∂(uniformLaw (IncrementTreeWithEdges n) : Measure _) ≤
      K * ∫ T : IncrementTreeWithEdges n, G (T.1.contourHeights 0) *
        (T.1.cornerDist i j : ℝ) ^ q ∂(uniformLaw (IncrementTreeWithEdges n) : Measure _) := by
  rw [integral_uniformLaw_eq_smul_inv, integral_uniformLaw_eq_smul_inv]
  simp only [smul_eq_mul]
  rw [mul_left_comm K]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Nat.cast_nonneg _))
  let FL : IncrementTree → ℝ := fun T => G (T.contourHeights 0) *
    (((T.contourLabels 0).getD i 0 - (T.contourLabels 0).getD j 0 : ℤ) : ℝ) ^ (2 * q)
  let FR : IncrementTree → ℝ := fun T => G (T.contourHeights 0) *
    (T.cornerDist i j : ℝ) ^ q
  change ∑ a : IncrementTreeWithEdges n, FL a.1 ≤
    K * ∑ a : IncrementTreeWithEdges n, FR a.1
  rw [sum_incrementTreeWithEdges_eq_sum_shapes n FL,
    sum_incrementTreeWithEdges_eq_sum_shapes n FR]
  have hconst : ∀ S : {S : BinaryTree Unit // S.numNodes = n},
      (∑ f : EdgeType S.1 → SignType,
        G ((ofSigns S.1 f).contourHeights 0) *
          ((ofSigns S.1 f).cornerDist i j : ℝ) ^ q) =
      (3 : ℝ) ^ n * (G (shapeHeights S.1 0) *
        (shapeCornerDist S.1 i j : ℝ) ^ q) := by
    intro S
    have hterm : ∀ f : EdgeType S.1 → SignType,
        G ((ofSigns S.1 f).contourHeights 0) *
          ((ofSigns S.1 f).cornerDist i j : ℝ) ^ q =
        G (shapeHeights S.1 0) * (shapeCornerDist S.1 i j : ℝ) ^ q := by
      intro f
      rw [contourHeights_ofSigns, cornerDist_ofSigns]
    simp_rw [hterm]
    rw [sum_shape_signs_const S.1, S.2]
  have hLHS_bound : ∀ S : {S : BinaryTree Unit // S.numNodes = n},
      (∑ f : EdgeType S.1 → SignType,
        G ((ofSigns S.1 f).contourHeights 0) *
          ((((ofSigns S.1 f).contourLabels 0).getD i 0 -
            ((ofSigns S.1 f).contourLabels 0).getD j 0 : ℤ) : ℝ) ^ (2 * q)) ≤
      K * 3 ^ n * (G (shapeHeights S.1 0) * (shapeCornerDist S.1 i j : ℝ) ^ q) := by
    intro S
    have hSnum : S.1.numNodes = n := S.2
    have hiS : i ≤ 2 * S.1.numNodes := by omega
    have hjS : j ≤ 2 * S.1.numNodes := by omega
    have hshape := sum_signs_label_sub_pow_le q hK S.1 i j hiS hjS
    have hfac : (∑ f : EdgeType S.1 → SignType,
        G ((ofSigns S.1 f).contourHeights 0) *
          ((((ofSigns S.1 f).contourLabels 0).getD i 0 -
            ((ofSigns S.1 f).contourLabels 0).getD j 0 : ℤ) : ℝ) ^ (2 * q)) =
        G (shapeHeights S.1 0) * ∑ f : EdgeType S.1 → SignType,
          ((((ofSigns S.1 f).contourLabels 0).getD i 0 -
            ((ofSigns S.1 f).contourLabels 0).getD j 0 : ℤ) : ℝ) ^ (2 * q) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [contourHeights_ofSigns]
    rw [hfac]
    have hGnn : 0 ≤ G (shapeHeights S.1 0) := hG _
    calc G (shapeHeights S.1 0) * ∑ f : EdgeType S.1 → SignType,
          ((((ofSigns S.1 f).contourLabels 0).getD i 0 -
            ((ofSigns S.1 f).contourLabels 0).getD j 0 : ℤ) : ℝ) ^ (2 * q)
        ≤ G (shapeHeights S.1 0) *
            (K * (shapeCornerDist S.1 i j : ℝ) ^ q * 3 ^ S.1.numNodes) :=
            mul_le_mul_of_nonneg_left hshape hGnn
      _ = K * 3 ^ n * (G (shapeHeights S.1 0) * (shapeCornerDist S.1 i j : ℝ) ^ q) := by
            rw [hSnum]; ring
  calc ∑ S : {S : BinaryTree Unit // S.numNodes = n},
        ∑ f : EdgeType S.1 → SignType,
          G ((ofSigns S.1 f).contourHeights 0) *
            ((((ofSigns S.1 f).contourLabels 0).getD i 0 -
              ((ofSigns S.1 f).contourLabels 0).getD j 0 : ℤ) : ℝ) ^ (2 * q)
      ≤ ∑ S : {S : BinaryTree Unit // S.numNodes = n},
          K * 3 ^ n * (G (shapeHeights S.1 0) *
            (shapeCornerDist S.1 i j : ℝ) ^ q) :=
          Finset.sum_le_sum fun S _ => hLHS_bound S
    _ = K * ∑ S : {S : BinaryTree Unit // S.numNodes = n},
          (3 : ℝ) ^ n * (G (shapeHeights S.1 0) *
            (shapeCornerDist S.1 i j : ℝ) ^ q) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun S _ => ?_
          ring
    _ = K * ∑ S : {S : BinaryTree Unit // S.numNodes = n},
          ∑ f : EdgeType S.1 → SignType,
            G ((ofSigns S.1 f).contourHeights 0) *
              ((ofSigns S.1 f).cornerDist i j : ℝ) ^ q := by
          congr 1
          exact Finset.sum_congr rfl fun S _ => (hconst S).symm

private noncomputable def phi (x : ℝ) : ℂ := (((1 + 2 * Real.cos x) / 3 : ℝ) : ℂ)

private theorem sum_signType_exp (x : ℝ) :
    ∑ t : SignType, Complex.exp (Complex.I * (((t : ℝ) * x : ℝ) : ℂ)) = 3 * phi x := by
  have huniv : (Finset.univ : Finset SignType) = {0, -1, 1} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [SignType.coe_zero, SignType.coe_neg_one, SignType.coe_one, zero_mul, neg_one_mul,
    one_mul, Complex.ofReal_zero, Complex.ofReal_neg, mul_zero, Complex.exp_zero]
  rw [show Complex.I * (-x : ℂ) = (-x : ℂ) * Complex.I by ring]
  rw [show Complex.I * (x : ℂ) = (x : ℂ) * Complex.I by ring]
  rw [show (-x : ℂ) = ((-x : ℝ) : ℂ) by exact (Complex.ofReal_neg x).symm]
  rw [show (x : ℂ) = ((x : ℝ) : ℂ) by rfl]
  rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
  rw [Real.cos_neg, Real.sin_neg]
  unfold phi
  push_cast
  ring

private theorem norm_phi_le_one (x : ℝ) : ‖phi x‖ ≤ 1 := by
  unfold phi
  rw [Complex.norm_real, Real.norm_eq_abs]
  have hcos : -1 ≤ Real.cos x ∧ Real.cos x ≤ 1 := by
    simpa [abs_le] using Real.abs_cos_le_one x
  rw [abs_le]
  constructor <;> nlinarith

private theorem norm_exp_neg_sq_le_one (x : ℝ) :
    ‖Complex.exp (-((x ^ 2 / 3 : ℝ)) : ℂ)‖ ≤ 1 := by
  rw [show Complex.exp (-((x ^ 2 / 3 : ℝ)) : ℂ) =
    Complex.exp ((-(x ^ 2 / 3) : ℝ) : ℂ) by congr 1; push_cast; ring]
  rw [Complex.norm_exp_ofReal, Real.exp_le_one_iff, neg_nonpos]
  positivity

private theorem norm_phi_sub_exp_le (x : ℝ) :
    ‖phi x - Complex.exp (-((x ^ 2 / 3 : ℝ)) : ℂ)‖ ≤ 2 * x ^ 4 := by
  by_cases hx : |x| ≤ 1
  · let y : ℝ := -(x ^ 2 / 3)
    have hx2 : x ^ 2 ≤ 1 := by
      have h := sq_abs x
      nlinarith [abs_nonneg x]
    have hy : |y| ≤ 1 := by
      have hy_eq : |y| = x ^ 2 / 3 := by
        have h3 : |(3 : ℝ)| = 3 := by norm_num
        simp only [y, abs_neg, abs_div, abs_pow, h3, sq_abs]
      rw [hy_eq]
      nlinarith [sq_nonneg x]
    have hcos := Real.cos_bound hx
    have hexp := Real.exp_bound (x := y) hy (n := 2) (by norm_num)
    have hsum_exp : (∑ m ∈ Finset.range 2, y ^ m / (m.factorial : ℝ)) = 1 + y := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num
    rw [hsum_exp] at hexp
    norm_num at hexp
    have hcos_abs : |Real.cos x - (1 - x ^ 2 / 2)| ≤ |x| ^ 4 * (5 / 96) := hcos
    have hstep1 : ‖phi x - (((1 + y : ℝ)) : ℂ)‖ ≤ (5 / 144) * x ^ 4 := by
      have hphi : phi x - ((1 + y : ℝ) : ℂ) =
          (((2 / 3) * (Real.cos x - (1 - x ^ 2 / 2)) : ℝ) : ℂ) := by
        unfold phi
        have hy' : y = -(x ^ 2 / 3) := rfl
        rw [hy']
        push_cast
        ring
      rw [hphi, Complex.norm_real, Real.norm_eq_abs]
      have h2 : |2 / 3 * (Real.cos x - (1 - x ^ 2 / 2))| =
          (2 / 3) * |Real.cos x - (1 - x ^ 2 / 2)| := by
        rw [abs_mul]
        norm_num
      rw [h2]
      calc (2 / 3) * |Real.cos x - (1 - x ^ 2 / 2)|
          ≤ (2 / 3) * (|x| ^ 4 * (5 / 96)) := by gcongr
        _ ≤ (5 / 144) * x ^ 4 := by
            have habs4 : |x| ^ 4 = x ^ 4 := by
              rw [show |x| ^ 4 = (|x| ^ 2) ^ 2 by ring, sq_abs]
              ring
            rw [habs4]
            ring_nf
            exact le_rfl
    have hstep2 : ‖((1 + y : ℝ) : ℂ) - Complex.exp (-((x ^ 2 / 3 : ℝ)) : ℂ)‖ ≤
        (1 / 12) * x ^ 4 := by
      have harg : (-((x ^ 2 / 3 : ℝ)) : ℂ) = ((y : ℝ) : ℂ) := by
        simp only [y]; push_cast; ring
      rw [harg, ← Complex.ofReal_exp, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
      have h1 : |(1 + y) - Real.exp y| ≤ |y| ^ 2 * (3 / 4) := by
        rw [abs_sub_comm]
        simpa using hexp
      have hy_eq : |y| = x ^ 2 / 3 := by
        have h3 : |(3 : ℝ)| = 3 := by norm_num
        simp only [y, abs_neg, abs_div, abs_pow, h3, sq_abs]
      have h2 : |y| ^ 2 = x ^ 4 / 9 := by
        rw [hy_eq]
        ring
      rw [h2] at h1
      calc |(1 + y) - Real.exp y| ≤ (x ^ 4 / 9) * (3 / 4) := h1
        _ = (1 / 12) * x ^ 4 := by ring
    have htri : ‖phi x - Complex.exp (-((x ^ 2 / 3 : ℝ)) : ℂ)‖ ≤
        ‖phi x - (((1 + y : ℝ)) : ℂ)‖ +
          ‖((1 + y : ℝ) : ℂ) - Complex.exp (-((x ^ 2 / 3 : ℝ)) : ℂ)‖ := by
      calc ‖phi x - Complex.exp (-((x ^ 2 / 3 : ℝ)) : ℂ)‖
          = ‖(phi x - ((1 + y : ℝ) : ℂ)) +
              (((1 + y : ℝ) : ℂ) - Complex.exp (-((x ^ 2 / 3 : ℝ)) : ℂ))‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
    calc ‖phi x - Complex.exp (-((x ^ 2 / 3 : ℝ)) : ℂ)‖
        ≤ (5 / 144) * x ^ 4 + (1 / 12) * x ^ 4 := htri.trans (add_le_add hstep1 hstep2)
      _ ≤ 2 * x ^ 4 := by
          have hx4 : 0 ≤ x ^ 4 := by positivity
          nlinarith
  · have hx1 : 1 ≤ |x| := le_of_not_ge hx
    have hx4 : 1 ≤ x ^ 4 := by
      have h1 : 1 ≤ |x| ^ 4 := by
        calc (1 : ℝ) = 1 ^ 4 := by norm_num
          _ ≤ |x| ^ 4 := by gcongr
      have habs4 : |x| ^ 4 = x ^ 4 := by
        rw [show |x| ^ 4 = (|x| ^ 2) ^ 2 by ring, sq_abs]
        ring
      rwa [habs4] at h1
    calc ‖phi x - Complex.exp (-((x ^ 2 / 3 : ℝ)) : ℂ)‖
        ≤ ‖phi x‖ + ‖Complex.exp (-((x ^ 2 / 3 : ℝ)) : ℂ)‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add (norm_phi_le_one x) (norm_exp_neg_sq_le_one x)
      _ = 2 := by norm_num
      _ ≤ 2 * x ^ 4 := by nlinarith

private theorem norm_prod_le_one {ι : Type*} (s : Finset ι) (b : ι → ℂ)
    (hb : ∀ i ∈ s, ‖b i‖ ≤ 1) : ‖∏ i ∈ s, b i‖ ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj]
    have hbj : ‖b j‖ ≤ 1 := hb j (Finset.mem_insert_self _ _)
    have hbs : ‖∏ i ∈ s, b i‖ ≤ 1 := ih fun i hi => hb i (Finset.mem_insert_of_mem hi)
    calc ‖b j * ∏ i ∈ s, b i‖ = ‖b j‖ * ‖∏ i ∈ s, b i‖ := norm_mul _ _
      _ ≤ 1 * 1 := mul_le_mul hbj hbs (norm_nonneg _) zero_le_one
      _ = 1 := by norm_num

private theorem norm_prod_sub_prod_le {ι : Type*} (s : Finset ι) (a b : ι → ℂ)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ 1) (hb : ∀ i ∈ s, ‖b i‖ ≤ 1) :
    ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ ∑ i ∈ s, ‖a i - b i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    have haj : ‖a j‖ ≤ 1 := ha j (Finset.mem_insert_self _ _)
    have hbs : ‖∏ i ∈ s, b i‖ ≤ 1 :=
      norm_prod_le_one s b fun i hi => hb i (Finset.mem_insert_of_mem hi)
    have ih' := ih (fun i hi => ha i (Finset.mem_insert_of_mem hi))
      (fun i hi => hb i (Finset.mem_insert_of_mem hi))
    have hsplit : a j * ∏ i ∈ s, a i - b j * ∏ i ∈ s, b i =
        a j * (∏ i ∈ s, a i - ∏ i ∈ s, b i) + (a j - b j) * ∏ i ∈ s, b i := by
      ring
    rw [hsplit]
    calc ‖a j * (∏ i ∈ s, a i - ∏ i ∈ s, b i) +
          (a j - b j) * ∏ i ∈ s, b i‖
        ≤ ‖a j * (∏ i ∈ s, a i - ∏ i ∈ s, b i)‖ +
            ‖(a j - b j) * ∏ i ∈ s, b i‖ := norm_add_le _ _
      _ = ‖a j‖ * ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ +
            ‖a j - b j‖ * ‖∏ i ∈ s, b i‖ := by rw [norm_mul, norm_mul]
      _ ≤ 1 * (∑ i ∈ s, ‖a i - b i‖) + ‖a j - b j‖ * 1 := by
          gcongr
      _ = ‖a j - b j‖ + ∑ i ∈ s, ‖a i - b i‖ := by ring

private theorem edgeCorners_subset_range (S : BinaryTree Unit) (e : EdgeType S) :
    edgeCorners S e ⊆ range (2 * S.numNodes + 1) := by
  induction S with
  | nil => exact nomatch e
  | node _ t s iht ihs =>
    rcases e with ⟨⟩ | ⟨e | e⟩
    · intro x hx
      simp only [edgeCorners, Finset.mem_image, mem_range] at hx ⊢
      rcases hx with ⟨j, hj, rfl⟩
      simp only [BinaryTree.numNodes]
      omega
    · intro x hx
      simp only [edgeCorners, Finset.mem_image, mem_range] at hx ⊢
      rcases hx with ⟨y, hy, rfl⟩
      have hy' := iht e hy
      simp only [mem_range] at hy'
      simp only [BinaryTree.numNodes]
      omega
    · intro x hx
      simp only [edgeCorners, Finset.mem_image, mem_range] at hx ⊢
      rcases hx with ⟨y, hy, rfl⟩
      have hy' := ihs e hy
      simp only [mem_range] at hy'
      simp only [BinaryTree.numNodes]
      omega

private theorem edgeWeight_abs_le_sum_abs (S : BinaryTree Unit) (w : ℕ → ℝ)
    (e : EdgeType S) :
    |edgeWeight S w e| ≤ ∑ i ∈ range (2 * S.numNodes + 1), |w i| := by
  rw [edgeWeight_eq_sum_corners]
  calc |∑ x ∈ edgeCorners S e, w x| ≤ ∑ x ∈ edgeCorners S e, |w x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ range (2 * S.numNodes + 1), |w x| :=
        Finset.sum_le_sum_of_subset_of_nonneg (edgeCorners_subset_range S e)
          (fun _ _ _ => abs_nonneg _)

private theorem edgeWeight_pow_four_sum_le (S : BinaryTree Unit) (w : ℕ → ℝ) :
    ∑ e : EdgeType S, (edgeWeight S w e) ^ 4 ≤
      (∑ i ∈ range (2 * S.numNodes + 1), |w i|) ^ 2 *
        ∑ e : EdgeType S, (edgeWeight S w e) ^ 2 := by
  have hW : 0 ≤ ∑ i ∈ range (2 * S.numNodes + 1), |w i| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  calc ∑ e : EdgeType S, (edgeWeight S w e) ^ 4
      = ∑ e : EdgeType S, (edgeWeight S w e) ^ 2 * (edgeWeight S w e) ^ 2 := by
          refine Finset.sum_congr rfl fun e _ => ?_
          ring
    _ ≤ ∑ e : EdgeType S, (edgeWeight S w e) ^ 2 *
          (∑ i ∈ range (2 * S.numNodes + 1), |w i|) ^ 2 := by
          refine Finset.sum_le_sum fun e _ => ?_
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          have h := edgeWeight_abs_le_sum_abs S w e
          have hsq : |edgeWeight S w e| ^ 2 ≤
              (∑ i ∈ range (2 * S.numNodes + 1), |w i|) ^ 2 := by
            gcongr
          rw [sq_abs] at hsq
          exact hsq
    _ = (∑ i ∈ range (2 * S.numNodes + 1), |w i|) ^ 2 *
          ∑ e : EdgeType S, (edgeWeight S w e) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => ?_
          ring

private theorem heightForm_ofSigns (S : BinaryTree Unit) (f : EdgeType S → SignType)
    (w : ℕ → ℝ) :
    (ofSigns S f).heightForm w = ∑ e : EdgeType S, (edgeWeight S w e) ^ 2 := by
  rw [heightForm_eq_sum_edgeWeight (ofSigns S f) w, treeShape_ofSigns]

private theorem sum_shape_signs_const_complex (S : BinaryTree Unit) (c : ℂ) :
    ∑ _f : EdgeType S → SignType, c = (3 : ℂ) ^ S.numNodes * c := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card (EdgeType S → SignType) : ℂ) = (3 : ℂ) ^ S.numNodes := by
    have h := card_shape_fun S
    norm_cast at h ⊢
  rw [hcard]

private theorem sum_signs_cexp_prod_phi (S : BinaryTree Unit) (w : ℕ → ℝ) :
    ∑ f : EdgeType S → SignType,
        ∏ e : EdgeType S,
          Complex.exp (Complex.I * (((edgeWeight S w e * (f e : ℝ) : ℝ) : ℂ))) =
      (3 : ℂ) ^ S.numNodes * ∏ e : EdgeType S, phi (edgeWeight S w e) := by
  have hprod := Fintype.prod_sum (fun (e : EdgeType S) (t : SignType) =>
    Complex.exp (Complex.I * (((edgeWeight S w e * (t : ℝ) : ℝ) : ℂ))))
  rw [← hprod]
  have hsum : ∀ e : EdgeType S,
      (∑ t : SignType, Complex.exp (Complex.I * (((edgeWeight S w e * (t : ℝ) : ℝ) : ℂ)))) =
        3 * phi (edgeWeight S w e) := by
    intro e
    have hmul : ∀ t : SignType,
        Complex.exp (Complex.I * (((edgeWeight S w e * (t : ℝ) : ℝ) : ℂ))) =
        Complex.exp (Complex.I * ((((t : ℝ) * edgeWeight S w e : ℝ) : ℂ))) := by
      intro t; congr 1; congr 1; congr 1; ring
    simp_rw [hmul]
    exact sum_signType_exp (edgeWeight S w e)
  simp_rw [hsum]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, card_edgeType]

private theorem prod_exp_neg_sq_eq (S : BinaryTree Unit) (w : ℕ → ℝ) :
    ∏ e : EdgeType S, Complex.exp (-((edgeWeight S w e) ^ 2 / 3 : ℝ) : ℂ) =
      (Real.exp (-((∑ e : EdgeType S, (edgeWeight S w e) ^ 2) / 3)) : ℂ) := by
  have harg : ∀ e : EdgeType S,
      Complex.exp (-((edgeWeight S w e) ^ 2 / 3 : ℝ) : ℂ) =
      Complex.exp ((-((edgeWeight S w e) ^ 2) / 3 : ℝ) : ℂ) := by
    intro e; congr 1; push_cast; ring
  simp_rw [harg]
  rw [← Complex.exp_sum]
  have hcast : (∑ e : EdgeType S, ((-((edgeWeight S w e) ^ 2) / 3 : ℝ) : ℂ)) =
      ((∑ e : EdgeType S, -((edgeWeight S w e) ^ 2) / 3 : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcast, ← Complex.ofReal_exp]
  congr 1
  rw [← Finset.sum_div, Finset.sum_neg_distrib, neg_div]

private theorem sum_signs_cexp_eq (S : BinaryTree Unit) (f : EdgeType S → SignType)
    (w : ℕ → ℝ) :
    Complex.exp (Complex.I * ((∑ i ∈ range (2 * S.numNodes + 1),
        w i * ((ofSigns S f).contourLabels 0).getD i 0 : ℝ) : ℂ)) =
      ∏ e : EdgeType S,
        Complex.exp (Complex.I * (((edgeWeight S w e * (f e : ℝ) : ℝ) : ℂ))) := by
  have hsum : (∑ i ∈ range (2 * S.numNodes + 1),
      w i * ((ofSigns S f).contourLabels 0).getD i 0) =
      ∑ e : EdgeType S, edgeWeight S w e * (f e : ℝ) := by
    rw [sum_labels_eq_sum_edgeWeight S f w]
    refine Finset.sum_congr rfl fun e _ => ?_
    ring
  rw [hsum]
  have hcast : ((∑ e : EdgeType S, edgeWeight S w e * (f e : ℝ) : ℝ) : ℂ) =
      ∑ e : EdgeType S, (((edgeWeight S w e * (f e : ℝ) : ℝ) : ℂ)) := by
    push_cast
    rfl
  rw [hcast, Finset.mul_sum, Complex.exp_sum]

private theorem shape_cexp_bound (S : BinaryTree Unit) (G : List ℕ → ℂ) (B : ℝ)
    (hG : ∀ H, ‖G H‖ ≤ B) (w : ℕ → ℝ) :
    ‖(∑ f : EdgeType S → SignType,
          G ((ofSigns S f).contourHeights 0) *
            Complex.exp (Complex.I * ((∑ i ∈ range (2 * S.numNodes + 1),
              w i * ((ofSigns S f).contourLabels 0).getD i 0 : ℝ) : ℂ))) -
        (∑ f : EdgeType S → SignType,
          G ((ofSigns S f).contourHeights 0) *
            (Real.exp (-((ofSigns S f).heightForm w / 3)) : ℂ))‖ ≤
      2 * B * (∑ i ∈ range (2 * S.numNodes + 1), |w i|) ^ 2 *
        (3 : ℝ) ^ S.numNodes * ∑ e : EdgeType S, (edgeWeight S w e) ^ 2 := by
  let u : EdgeType S → ℝ := edgeWeight S w
  let H : List ℕ := shapeHeights S 0
  let W : ℝ := ∑ i ∈ range (2 * S.numNodes + 1), |w i|
  let V : ℝ := ∑ e : EdgeType S, (u e) ^ 2
  have hA : (∑ f : EdgeType S → SignType,
      G ((ofSigns S f).contourHeights 0) *
        Complex.exp (Complex.I * ((∑ i ∈ range (2 * S.numNodes + 1),
          w i * ((ofSigns S f).contourLabels 0).getD i 0 : ℝ) : ℂ))) =
      (3 : ℂ) ^ S.numNodes * G H * ∏ e : EdgeType S, phi (u e) := by
    have hfac : (∑ f : EdgeType S → SignType,
        G ((ofSigns S f).contourHeights 0) *
          Complex.exp (Complex.I * ((∑ i ∈ range (2 * S.numNodes + 1),
            w i * ((ofSigns S f).contourLabels 0).getD i 0 : ℝ) : ℂ))) =
        G H * ∑ f : EdgeType S → SignType,
          ∏ e : EdgeType S,
            Complex.exp (Complex.I * (((u e * (f e : ℝ) : ℝ) : ℂ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [contourHeights_ofSigns, sum_signs_cexp_eq S f w]
    rw [hfac, sum_signs_cexp_prod_phi S w]
    ring
  have hB : (∑ f : EdgeType S → SignType,
      G ((ofSigns S f).contourHeights 0) *
        (Real.exp (-((ofSigns S f).heightForm w / 3)) : ℂ)) =
      (3 : ℂ) ^ S.numNodes * G H * (Real.exp (-(V / 3)) : ℂ) := by
    have hterm : ∀ f : EdgeType S → SignType,
        G ((ofSigns S f).contourHeights 0) *
          (Real.exp (-((ofSigns S f).heightForm w / 3)) : ℂ) =
        G H * (Real.exp (-(V / 3)) : ℂ) := by
      intro f
      rw [contourHeights_ofSigns, heightForm_ofSigns]
    simp_rw [hterm]
    rw [sum_shape_signs_const_complex S]
    ring
  have hdiff : (∑ f : EdgeType S → SignType,
        G ((ofSigns S f).contourHeights 0) *
          Complex.exp (Complex.I * ((∑ i ∈ range (2 * S.numNodes + 1),
            w i * ((ofSigns S f).contourLabels 0).getD i 0 : ℝ) : ℂ))) -
      (∑ f : EdgeType S → SignType,
        G ((ofSigns S f).contourHeights 0) *
          (Real.exp (-((ofSigns S f).heightForm w / 3)) : ℂ)) =
      (3 : ℂ) ^ S.numNodes * G H *
        (∏ e : EdgeType S, phi (u e) -
          ∏ e : EdgeType S, Complex.exp (-((u e) ^ 2 / 3 : ℝ) : ℂ)) := by
    rw [hA, hB, ← prod_exp_neg_sq_eq S w]
    ring
  have hnorm3 : ‖(3 : ℂ) ^ S.numNodes‖ = (3 : ℝ) ^ S.numNodes := by
    rw [norm_pow]
    congr 1
    rw [show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hDelta : ‖∏ e : EdgeType S, phi (u e) -
      ∏ e : EdgeType S, Complex.exp (-((u e) ^ 2 / 3 : ℝ) : ℂ)‖ ≤
      2 * W ^ 2 * V := by
    calc ‖∏ e : EdgeType S, phi (u e) -
          ∏ e : EdgeType S, Complex.exp (-((u e) ^ 2 / 3 : ℝ) : ℂ)‖
        ≤ ∑ e : EdgeType S,
            ‖phi (u e) - Complex.exp (-((u e) ^ 2 / 3 : ℝ) : ℂ)‖ :=
          norm_prod_sub_prod_le Finset.univ (fun e => phi (u e))
            (fun e => Complex.exp (-((u e) ^ 2 / 3 : ℝ) : ℂ))
            (fun e _ => norm_phi_le_one (u e))
            (fun e _ => norm_exp_neg_sq_le_one (u e))
      _ ≤ ∑ e : EdgeType S, 2 * (u e) ^ 4 := by
          refine Finset.sum_le_sum fun e _ => ?_
          exact norm_phi_sub_exp_le (u e)
      _ = 2 * ∑ e : EdgeType S, (u e) ^ 4 := by
          rw [Finset.mul_sum]
      _ ≤ 2 * (W ^ 2 * V) := by
          have h4 := edgeWeight_pow_four_sum_le S w
          dsimp only [W, V, u]
          gcongr
      _ = 2 * W ^ 2 * V := by ring
  have hBnonneg : 0 ≤ B := le_trans (norm_nonneg (G [])) (hG [])
  have hVnonneg : 0 ≤ V := Finset.sum_nonneg fun e _ => sq_nonneg _
  have hDelta_nonneg : 0 ≤ 2 * W ^ 2 * V := by
    exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg W)) hVnonneg
  have hprod_le : ‖G H‖ * ‖∏ e : EdgeType S, phi (u e) -
      ∏ e : EdgeType S, Complex.exp (-((u e) ^ 2 / 3 : ℝ) : ℂ)‖ ≤
      B * (2 * W ^ 2 * V) :=
    mul_le_mul (hG H) hDelta (norm_nonneg _) hBnonneg
  rw [hdiff]
  calc ‖(3 : ℂ) ^ S.numNodes * G H *
        (∏ e : EdgeType S, phi (u e) -
          ∏ e : EdgeType S, Complex.exp (-((u e) ^ 2 / 3 : ℝ) : ℂ))‖
      = (3 : ℝ) ^ S.numNodes * (‖G H‖ *
          ‖∏ e : EdgeType S, phi (u e) -
            ∏ e : EdgeType S, Complex.exp (-((u e) ^ 2 / 3 : ℝ) : ℂ)‖) := by
          rw [norm_mul, norm_mul, hnorm3]
          ring
    _ ≤ (3 : ℝ) ^ S.numNodes * (B * (2 * W ^ 2 * V)) :=
          mul_le_mul_of_nonneg_left hprod_le (pow_nonneg (by norm_num) _)
    _ = 2 * B * W ^ 2 * (3 : ℝ) ^ S.numNodes * V := by ring

private theorem exists_norm_integral_cexp_labels_sub_le_aux :
    ∀ (n : ℕ) (G : List ℕ → ℂ) (B : ℝ) (w : ℕ → ℝ), (∀ H, ‖G H‖ ≤ B) →
    ‖(∫ T : IncrementTreeWithEdges n, G (T.1.contourHeights 0) *
          Complex.exp (Complex.I * ((∑ i ∈ range (2 * n + 1),
            w i * ((T.1.contourLabels 0).getD i 0 : ℤ) : ℝ) : ℂ)) ∂
            (uniformLaw (IncrementTreeWithEdges n) : Measure _)) -
        ∫ T : IncrementTreeWithEdges n, G (T.1.contourHeights 0) *
          (Real.exp (-(T.1.heightForm w / 3)) : ℂ) ∂
            (uniformLaw (IncrementTreeWithEdges n) : Measure _)‖ ≤
      2 * B * (∑ i ∈ range (2 * n + 1), |w i|) ^ 2 *
        ∫ T : IncrementTreeWithEdges n, T.1.heightForm w ∂
          (uniformLaw (IncrementTreeWithEdges n) : Measure _) := by
  intro n G B w hG
  let W : ℝ := ∑ i ∈ range (2 * n + 1), |w i|
  let F1 : IncrementTree → ℂ := fun T => G (T.contourHeights 0) *
    Complex.exp (Complex.I * ((∑ i ∈ range (2 * n + 1),
      w i * (T.contourLabels 0).getD i 0 : ℝ) : ℂ))
  let F2 : IncrementTree → ℂ := fun T => G (T.contourHeights 0) *
    (Real.exp (-(T.heightForm w / 3)) : ℂ)
  let F3 : IncrementTree → ℝ := fun T => T.heightForm w
  have hsum : ‖(∑ T : IncrementTreeWithEdges n, F1 T.1) -
      (∑ T : IncrementTreeWithEdges n, F2 T.1)‖ ≤
      2 * B * W ^ 2 * (∑ T : IncrementTreeWithEdges n, F3 T.1) := by
    rw [sum_incrementTreeWithEdges_eq_sum_shapes n F1,
      sum_incrementTreeWithEdges_eq_sum_shapes n F2,
      sum_incrementTreeWithEdges_eq_sum_shapes n F3]
    rw [← Finset.sum_sub_distrib]
    have hbound : ∀ S : {S : BinaryTree Unit // S.numNodes = n},
        ‖(∑ f : EdgeType S.1 → SignType, F1 (ofSigns S.1 f)) -
          (∑ f : EdgeType S.1 → SignType, F2 (ofSigns S.1 f))‖ ≤
        2 * B * W ^ 2 * (3 : ℝ) ^ n * ∑ e : EdgeType S.1, (edgeWeight S.1 w e) ^ 2 := by
      intro S
      have h := shape_cexp_bound S.1 G B hG w
      have hW : (∑ i ∈ range (2 * S.1.numNodes + 1), |w i|) = W := by
        dsimp only [W]; rw [S.2]
      rw [hW] at h
      have h2 : 2 * n + 1 = 2 * S.1.numNodes + 1 := by rw [S.2]
      have h3 : (3 : ℝ) ^ n = (3 : ℝ) ^ S.1.numNodes := by rw [S.2]
      dsimp only [F1, F2]
      rw [h2, h3]
      exact h
    calc ‖∑ S : {S : BinaryTree Unit // S.numNodes = n},
          ((∑ f : EdgeType S.1 → SignType, F1 (ofSigns S.1 f)) -
            (∑ f : EdgeType S.1 → SignType, F2 (ofSigns S.1 f)))‖
        ≤ ∑ S : {S : BinaryTree Unit // S.numNodes = n},
            ‖(∑ f : EdgeType S.1 → SignType, F1 (ofSigns S.1 f)) -
              (∑ f : EdgeType S.1 → SignType, F2 (ofSigns S.1 f))‖ :=
            norm_sum_le _ _
      _ ≤ ∑ S : {S : BinaryTree Unit // S.numNodes = n},
            2 * B * W ^ 2 * (3 : ℝ) ^ n *
              ∑ e : EdgeType S.1, (edgeWeight S.1 w e) ^ 2 :=
            Finset.sum_le_sum fun S _ => hbound S
      _ = 2 * B * W ^ 2 * ∑ S : {S : BinaryTree Unit // S.numNodes = n},
            (3 : ℝ) ^ n * ∑ e : EdgeType S.1, (edgeWeight S.1 w e) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun S _ => ?_
            ring
      _ = 2 * B * W ^ 2 * ∑ S : {S : BinaryTree Unit // S.numNodes = n},
            ∑ f : EdgeType S.1 → SignType, F3 (ofSigns S.1 f) := by
            congr 1
            refine Finset.sum_congr rfl fun S _ => ?_
            have hterm : ∀ f : EdgeType S.1 → SignType,
                F3 (ofSigns S.1 f) =
                  ∑ e : EdgeType S.1, (edgeWeight S.1 w e) ^ 2 := by
              intro f
              exact heightForm_ofSigns S.1 f w
            simp_rw [hterm]
            rw [sum_shape_signs_const S.1]
            rw [S.2]
  rw [integral_uniformLaw_eq_smul_inv, integral_uniformLaw_eq_smul_inv,
    integral_uniformLaw_eq_smul_inv]
  change ‖(Fintype.card (IncrementTreeWithEdges n) : ℝ)⁻¹ •
      (∑ T : IncrementTreeWithEdges n, F1 T.1) -
    (Fintype.card (IncrementTreeWithEdges n) : ℝ)⁻¹ •
      (∑ T : IncrementTreeWithEdges n, F2 T.1)‖ ≤
    2 * B * W ^ 2 * ((Fintype.card (IncrementTreeWithEdges n) : ℝ)⁻¹ •
      ∑ T : IncrementTreeWithEdges n, F3 T.1)
  rw [← smul_sub, norm_smul]
  have hcard_pos : (0 : ℝ) < Fintype.card (IncrementTreeWithEdges n) := by
    exact_mod_cast Fintype.card_pos_iff.mpr inferInstance
  have hc_pos : 0 < (Fintype.card (IncrementTreeWithEdges n) : ℝ)⁻¹ := inv_pos.mpr hcard_pos
  rw [Real.norm_eq_abs, abs_of_pos hc_pos]
  rw [smul_eq_mul]
  rw [show 2 * B * W ^ 2 * ((Fintype.card (IncrementTreeWithEdges n) : ℝ)⁻¹ *
      ∑ T : IncrementTreeWithEdges n, F3 T.1) =
    (Fintype.card (IncrementTreeWithEdges n) : ℝ)⁻¹ *
      (2 * B * W ^ 2 * ∑ T : IncrementTreeWithEdges n, F3 T.1) by ring]
  exact mul_le_mul_of_nonneg_left hsum (le_of_lt hc_pos)

/-- **Characteristic function of the labels given the contour.** It is close to that of a centred
Gaussian vector with covariance `2 / 3` times the heights of the last common ancestors. -/
theorem exists_norm_integral_cexp_labels_sub_le : ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (G : List ℕ → ℂ) (B : ℝ) (w : ℕ → ℝ), (∀ H, ‖G H‖ ≤ B) →
    ‖(∫ T : IncrementTreeWithEdges n, G (T.1.contourHeights 0) *
          Complex.exp (Complex.I * ((∑ i ∈ range (2 * n + 1),
            w i * ((T.1.contourLabels 0).getD i 0 : ℤ) : ℝ) : ℂ)) ∂
            (uniformLaw (IncrementTreeWithEdges n) : Measure _)) -
        ∫ T : IncrementTreeWithEdges n, G (T.1.contourHeights 0) *
          (Real.exp (-(T.1.heightForm w / 3)) : ℂ) ∂
            (uniformLaw (IncrementTreeWithEdges n) : Measure _)‖ ≤
      C * B * (∑ i ∈ range (2 * n + 1), |w i|) ^ 2 *
        ∫ T : IncrementTreeWithEdges n, T.1.heightForm w ∂
          (uniformLaw (IncrementTreeWithEdges n) : Measure _) :=
  ⟨2, by norm_num, exists_norm_integral_cexp_labels_sub_le_aux⟩

/-- **Moments of the label increments given the contour.** They are bounded by the powers of the
distance in the tree. -/
theorem exists_integral_label_sub_pow_le (q : ℕ) : ∃ K : ℝ, 0 < K ∧
    ∀ (n : ℕ) (G : List ℕ → ℝ), (∀ H, 0 ≤ G H) → ∀ i ≤ 2 * n, ∀ j ≤ 2 * n,
      ∫ T : IncrementTreeWithEdges n, G (T.1.contourHeights 0) *
          (((T.1.contourLabels 0).getD i 0 - (T.1.contourLabels 0).getD j 0 : ℤ) : ℝ) ^
            (2 * q) ∂(uniformLaw (IncrementTreeWithEdges n) : Measure _) ≤
        K * ∫ T : IncrementTreeWithEdges n, G (T.1.contourHeights 0) *
          (T.1.cornerDist i j : ℝ) ^ q ∂(uniformLaw (IncrementTreeWithEdges n) : Measure _) := by
  obtain ⟨K₀, hK₀⟩ := exists_sum_signType_pow_le q
  refine ⟨max K₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro n G hG i hi j hj
  have hK : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (s : Finset ι) (a : ι → ℝ),
      (∀ i, |a i| ≤ 1) →
      ∑ ε : ι → SignType, (∑ i ∈ s, a i * (ε i : ℝ)) ^ (2 * q) ≤
        max K₀ 1 * (s.card : ℝ) ^ q * 3 ^ Fintype.card ι := by
    intro ι _ _ s a ha
    have hnonneg : 0 ≤ (s.card : ℝ) ^ q * 3 ^ Fintype.card ι := by positivity
    calc ∑ ε : ι → SignType, (∑ i ∈ s, a i * (ε i : ℝ)) ^ (2 * q)
        ≤ K₀ * ((s.card : ℝ) ^ q * 3 ^ Fintype.card ι) := by
            rw [← mul_assoc]; exact hK₀ ι s a ha
      _ ≤ max K₀ 1 * ((s.card : ℝ) ^ q * 3 ^ Fintype.card ι) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hnonneg
      _ = max K₀ 1 * (s.card : ℝ) ^ q * 3 ^ Fintype.card ι := by ring
  exact exists_integral_label_sub_pow_le_aux q hK n G hG i hi j hj

end IncrementTree

end BrownianMap

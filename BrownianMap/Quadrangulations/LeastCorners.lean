/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Quadrangulations.Reroot
public import BrownianMap.Quadrangulations.FreeTreeEstimates
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.List.GetD
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.MeanInequalities

/-!
# The number of corners of least label, and positive trees

We bound the number of sets of least corners of uniform increment trees by inserting leaves at
these corners, and compare the mean over rerooted trees with the mean over positive trees.
-/

@[expose] public section

open scoped ENNReal

namespace BrownianMap

namespace IncrementTree

/-! ### Insertion of leaves -/

private def ins (A : ℕ → Bool) : IncrementTree → IncrementTree
  | .nil => if A 0 then .node (-1) .nil .nil else .nil
  | .node ε t s =>
      let u := .node ε (ins (fun i => A (i + 1)) t)
                      (ins (fun i => A (i + 2 * t.numNodes + 2)) s)
      if A 0 then .node (-1) .nil u else u

private theorem ins_nil_of_false (A : ℕ → Bool) (hA : A 0 = false) :
    ins A (BinaryTree.nil : IncrementTree) = BinaryTree.nil := by
  simp only [ins, hA, Bool.false_eq_true, ite_false]

private theorem ins_nil_of_true (A : ℕ → Bool) (hA : A 0 = true) :
    ins A (BinaryTree.nil : IncrementTree) = BinaryTree.node (-1) .nil .nil := by
  simp only [ins, hA, ite_true]

private theorem ins_node_of_false (A : ℕ → Bool) (ε : SignType) (t s : IncrementTree)
    (hA : A 0 = false) :
    ins A (BinaryTree.node ε t s) =
      BinaryTree.node ε (ins (fun i => A (i + 1)) t)
        (ins (fun i => A (i + 2 * t.numNodes + 2)) s) := by
  simp only [ins, hA, Bool.false_eq_true, ite_false]

private theorem ins_node_of_true (A : ℕ → Bool) (ε : SignType) (t s : IncrementTree)
    (hA : A 0 = true) :
    ins A (BinaryTree.node ε t s) =
      BinaryTree.node (-1) .nil
        (BinaryTree.node ε (ins (fun i => A (i + 1)) t)
          (ins (fun i => A (i + 2 * t.numNodes + 2)) s)) := by
  simp only [ins, hA, ite_true]

private def prune (m : ℤ) : IncrementTree → ℤ → IncrementTree
  | .nil, _ => .nil
  | .node ε t s, x =>
      if x + (ε : ℤ) = m then prune m s x
      else .node ε (prune m t (x + (ε : ℤ))) (prune m s x)

private theorem sum_range_succ_add (m n : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ Finset.range (1 + m + n), f i =
      f 0 + (∑ j ∈ Finset.range m, f (j + 1)) + ∑ k ∈ Finset.range n, f (m + 1 + k) := by
  rw [Finset.sum_range_add]
  rw [Finset.sum_range_add]
  simp only [Finset.sum_range_one]
  have h1 : ∀ j ∈ Finset.range m, f (1 + j) = f (j + 1) := by
    intro j _; rw [add_comm]
  have h2 : ∀ k ∈ Finset.range n, f (1 + m + k) = f (m + 1 + k) := by
    intro k _; congr 1; omega
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]

private theorem numNodes_ins (A : ℕ → Bool) (T : IncrementTree) :
    (ins A T).numNodes =
      T.numNodes + ((Finset.range (2 * T.numNodes + 1)).filter (fun i => A i = true)).card := by
  induction T generalizing A with
  | nil =>
    have hcard0 : ((Finset.range 1).filter (fun i => A i = true)).card = if A 0 then 1 else 0 := by
      rw [Finset.range_one, Finset.filter_singleton]
      cases A 0 <;> simp
    show (ins A (BinaryTree.nil : IncrementTree)).numNodes =
      0 + ((Finset.range 1).filter (fun i => A i = true)).card
    rw [hcard0]
    cases h : A 0
    · rw [ins_nil_of_false A h]; simp [BinaryTree.numNodes]
    · rw [ins_nil_of_true A h]; simp [BinaryTree.numNodes]
  | node ε t s iht ihs =>
    set At : ℕ → Bool := fun i => A (i + 1) with hAt
    set As : ℕ → Bool := fun i => A (i + 2 * t.numNodes + 2) with hAs
    have hcard : ((Finset.range (2 * (BinaryTree.node ε t s).numNodes + 1)).filter
        (fun i => A i = true)).card =
        (if A 0 then 1 else 0) +
          ((Finset.range (2 * t.numNodes + 1)).filter (fun i => At i = true)).card +
          ((Finset.range (2 * s.numNodes + 1)).filter (fun i => As i = true)).card := by
      simp only [Finset.card_filter]
      have hlen : 2 * (BinaryTree.node ε t s).numNodes + 1 =
          1 + (2 * t.numNodes + 1) + (2 * s.numNodes + 1) := by
        show 2 * (t.numNodes + s.numNodes + 1) + 1 =
          1 + (2 * t.numNodes + 1) + (2 * s.numNodes + 1)
        omega
      rw [hlen]
      rw [sum_range_succ_add (2 * t.numNodes + 1) (2 * s.numNodes + 1)
        (fun i => if A i then (1 : ℕ) else 0)]
      have h1 : ∀ j ∈ Finset.range (2 * t.numNodes + 1),
          (if At j = true then (1 : ℕ) else 0) = (if A (j + 1) then (1 : ℕ) else 0) := by
        intro j _; rfl
      have h2 : ∀ k ∈ Finset.range (2 * s.numNodes + 1),
          (if As k = true then (1 : ℕ) else 0) =
            (if A (2 * t.numNodes + 1 + 1 + k) then (1 : ℕ) else 0) := by
        intro k _
        have hk : k + 2 * t.numNodes + 2 = 2 * t.numNodes + 1 + 1 + k := by omega
        have hval : As k = A (2 * t.numNodes + 1 + 1 + k) := by
          dsimp [As]; rw [hk]
        exact congrArg (fun b : Bool => if b then (1 : ℕ) else 0) hval
      rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]
    have hu : (BinaryTree.node ε (ins At t) (ins As s)).numNodes =
        1 + t.numNodes + s.numNodes +
          ((Finset.range (2 * t.numNodes + 1)).filter (fun i => At i = true)).card +
          ((Finset.range (2 * s.numNodes + 1)).filter (fun i => As i = true)).card := by
      show (ins At t).numNodes + (ins As s).numNodes + 1 =
        1 + t.numNodes + s.numNodes +
          ((Finset.range (2 * t.numNodes + 1)).filter (fun i => At i = true)).card +
          ((Finset.range (2 * s.numNodes + 1)).filter (fun i => As i = true)).card
      rw [iht At, ihs As]
      omega
    simp only [ins]
    rw [hcard]
    cases hA : A 0
    · show (BinaryTree.node ε (ins At t) (ins As s)).numNodes =
        (BinaryTree.node ε t s).numNodes + (0 + _ + _)
      rw [hu, BinaryTree.numNodes]
      omega
    · have hleft : (BinaryTree.node (-1) (BinaryTree.nil : IncrementTree)
          (BinaryTree.node ε (ins At t) (ins As s))).numNodes =
          1 + (BinaryTree.node ε (ins At t) (ins As s)).numNodes := by
        show (BinaryTree.nil : IncrementTree).numNodes +
          (BinaryTree.node ε (ins At t) (ins As s)).numNodes + 1 = _
        rw [show (BinaryTree.nil : IncrementTree).numNodes = 0 by rfl]
        omega
      show (BinaryTree.node (-1) (BinaryTree.nil : IncrementTree)
          (BinaryTree.node ε (ins At t) (ins As s))).numNodes =
        (BinaryTree.node ε t s).numNodes + (1 + _ + _)
      rw [hleft, hu, BinaryTree.numNodes]
      omega

private theorem getD_contourLabels_node_t (ε : SignType) (t s : IncrementTree) (x : ℤ) {j : ℕ}
    (hj : j < (contourLabels t (x + (ε : ℤ))).length) :
    (contourLabels (BinaryTree.node ε t s) x).getD (j + 1) x =
      (contourLabels t (x + (ε : ℤ))).getD j (x + (ε : ℤ)) := by
  rw [show contourLabels (BinaryTree.node ε t s) x =
      x :: (contourLabels t (x + (ε : ℤ)) ++ contourLabels s x) from rfl]
  rw [List.getD_cons_succ]
  rw [List.getD_append _ _ _ _ hj]
  rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hj]

private theorem getD_contourLabels_node_s (ε : SignType) (t s : IncrementTree) (x : ℤ) (j : ℕ) :
    (contourLabels (BinaryTree.node ε t s) x).getD (2 * t.numNodes + 2 + j) x =
      (contourLabels s x).getD j x := by
  rw [show contourLabels (BinaryTree.node ε t s) x =
      x :: (contourLabels t (x + (ε : ℤ)) ++ contourLabels s x) from rfl]
  have hidx : 2 * t.numNodes + 2 + j = (2 * t.numNodes + 1 + j) + 1 := by omega
  rw [hidx, List.getD_cons_succ]
  have hlen : (contourLabels t (x + (ε : ℤ))).length = 2 * t.numNodes + 1 :=
    length_contourLabels t _
  have hge : (contourLabels t (x + (ε : ℤ))).length ≤ 2 * t.numNodes + 1 + j := by
    rw [hlen]; omega
  rw [List.getD_append_right _ _ _ _ hge]
  have hsub : 2 * t.numNodes + 1 + j - (contourLabels t (x + (ε : ℤ))).length = j := by
    rw [hlen]; omega
  rw [hsub]

private theorem add_incr_mem_vertexLabels (ε : SignType) (t s : IncrementTree) (x : ℤ) :
    x + (ε : ℤ) ∈ vertexLabels (BinaryTree.node ε t s) x := by
  rw [vertexLabels_node]
  exact Multiset.mem_add.2 (Or.inl (self_mem_vertexLabels t _))

private theorem prune_node_eq (ε : SignType) (t s : IncrementTree) (x m : ℤ)
    (h : x + (ε : ℤ) = m) :
    prune m (BinaryTree.node ε t s) x = prune m s x := by
  simp [prune, h]

private theorem prune_node_of_ne (ε : SignType) (t s : IncrementTree) (x m : ℤ)
    (h : x + (ε : ℤ) ≠ m) :
    prune m (BinaryTree.node ε t s) x =
      BinaryTree.node ε (prune m t (x + (ε : ℤ))) (prune m s x) := by
  simp [prune, h]

private theorem prune_ins (A : ℕ → Bool) (T : IncrementTree) (x m : ℤ)
    (hpos : ∀ y ∈ T.vertexLabels x, m < y)
    (hcorner : ∀ i ≤ 2 * T.numNodes, A i = true →
      (T.contourLabels x).getD i x = m + 1) :
    prune m (ins A T) x = T := by
  induction T generalizing A x with
  | nil =>
    cases hA : A 0
    · rw [ins_nil_of_false A hA]
      rfl
    · have hx : x = m + 1 := by
        have := hcorner 0 (by omega) hA
        simpa [contourLabels] using this
      have hx' : x + ((-1 : SignType) : ℤ) = m := by
        rw [hx, SignType.coe_neg_one]; omega
      rw [ins_nil_of_true A hA, prune_node_eq (-1) .nil .nil x m hx']
      rfl
  | node ε t s iht ihs =>
    set At : ℕ → Bool := fun i => A (i + 1) with hAt
    set As : ℕ → Bool := fun i => A (i + 2 * t.numNodes + 2) with hAs
    have hinc : m < x + (ε : ℤ) := hpos (x + (ε : ℤ)) (add_incr_mem_vertexLabels ε t s x)
    have hne : x + (ε : ℤ) ≠ m := by omega
    have hpos_t : ∀ y ∈ vertexLabels t (x + (ε : ℤ)), m < y := by
      intro y hy
      exact hpos y (by rw [vertexLabels_node]; exact Multiset.mem_add.2 (Or.inl hy))
    have hpos_s : ∀ y ∈ vertexLabels s x, m < y := by
      intro y hy
      exact hpos y (by rw [vertexLabels_node]; exact Multiset.mem_add.2 (Or.inr hy))
    have hcorner_t : ∀ j ≤ 2 * t.numNodes, At j = true →
        (contourLabels t (x + (ε : ℤ))).getD j (x + (ε : ℤ)) = m + 1 := by
      intro j hj hAj
      have hAj' : A (j + 1) = true := hAj
      have hle : j + 1 ≤ 2 * (BinaryTree.node ε t s).numNodes := by
        simp only [BinaryTree.numNodes]; omega
      have h := hcorner (j + 1) hle hAj'
      have hjlen : j < (contourLabels t (x + (ε : ℤ))).length := by
        rw [length_contourLabels]; omega
      rw [getD_contourLabels_node_t ε t s x hjlen] at h
      exact h
    have hcorner_s : ∀ j ≤ 2 * s.numNodes, As j = true →
        (contourLabels s x).getD j x = m + 1 := by
      intro j hj hAj
      have hAj' : A (j + 2 * t.numNodes + 2) = true := hAj
      have hle : j + 2 * t.numNodes + 2 ≤ 2 * (BinaryTree.node ε t s).numNodes := by
        simp only [BinaryTree.numNodes]; omega
      have h := hcorner (j + 2 * t.numNodes + 2) hle hAj'
      rw [show j + 2 * t.numNodes + 2 = 2 * t.numNodes + 2 + j by omega] at h
      rw [getD_contourLabels_node_s ε t s x j] at h
      exact h
    have hpr_t : prune m (ins At t) (x + (ε : ℤ)) = t :=
      iht (A := At) (x := x + (ε : ℤ)) hpos_t hcorner_t
    have hpr_s : prune m (ins As s) x = s := ihs (A := As) (x := x) hpos_s hcorner_s
    have hpr_u : prune m (BinaryTree.node ε (ins At t) (ins As s)) x =
        BinaryTree.node ε t s := by
      rw [prune_node_of_ne ε (ins At t) (ins As s) x m hne, hpr_t, hpr_s]
    cases hA : A 0
    · have hinsA : ins A (BinaryTree.node ε t s) =
          BinaryTree.node ε (ins At t) (ins As s) := by
        simpa [hAt, hAs] using ins_node_of_false A ε t s hA
      rw [hinsA]
      exact hpr_u
    · have hx : x = m + 1 := by
        have := hcorner 0 (by omega) hA
        simpa [contourLabels] using this
      have hx' : x + ((-1 : SignType) : ℤ) = m := by
        rw [hx, SignType.coe_neg_one]; omega
      have hinsA : ins A (BinaryTree.node ε t s) =
          BinaryTree.node (-1) .nil (BinaryTree.node ε (ins At t) (ins As s)) := by
        simpa [hAt, hAs] using ins_node_of_true A ε t s hA
      rw [hinsA, prune_node_eq (-1) .nil _ x m hx']
      exact hpr_u

private theorem ins_ne_nil (A : ℕ → Bool) {T : IncrementTree} (hT : T ≠ .nil) :
    ins A T ≠ .nil := by
  cases T with
  | nil => exact absurd rfl hT
  | node ε t s =>
    cases hA : A 0
    · rw [ins_node_of_false A ε t s hA]; simp
    · rw [ins_node_of_true A ε t s hA]; simp

private theorem mem_vertexLabels_ins_of_mem (A : ℕ → Bool) (T : IncrementTree) (x y : ℤ)
    (hy : y ∈ T.vertexLabels x) : y ∈ (ins A T).vertexLabels x := by
  induction T generalizing A x with
  | nil =>
    rw [vertexLabels_nil, Multiset.mem_singleton] at hy
    rw [hy]
    cases hA : A 0
    · rw [ins_nil_of_false A hA, vertexLabels_nil]
      exact Multiset.mem_singleton_self x
    · rw [ins_nil_of_true A hA, vertexLabels_node, vertexLabels_nil, vertexLabels_nil]
      exact Multiset.mem_add.2 (Or.inr (Multiset.mem_singleton_self x))
  | node ε t s iht ihs =>
    rw [vertexLabels_node, Multiset.mem_add] at hy
    rcases hy with ht | hs
    · have h := iht (A := fun i => A (i + 1)) (x := x + (ε : ℤ)) ht
      have hmem : y ∈ vertexLabels (BinaryTree.node ε (ins (fun i => A (i + 1)) t)
          (ins (fun i => A (i + 2 * t.numNodes + 2)) s)) x := by
        rw [vertexLabels_node]
        exact Multiset.mem_add.2 (Or.inl h)
      cases hA : A 0
      · rw [ins_node_of_false A ε t s hA]
        exact hmem
      · rw [ins_node_of_true A ε t s hA, vertexLabels_node]
        exact Multiset.mem_add.2 (Or.inr hmem)
    · have h := ihs (A := fun i => A (i + 2 * t.numNodes + 2)) (x := x) hs
      have hmem : y ∈ vertexLabels (BinaryTree.node ε (ins (fun i => A (i + 1)) t)
          (ins (fun i => A (i + 2 * t.numNodes + 2)) s)) x := by
        rw [vertexLabels_node]
        exact Multiset.mem_add.2 (Or.inr h)
      cases hA : A 0
      · rw [ins_node_of_false A ε t s hA]
        exact hmem
      · rw [ins_node_of_true A ε t s hA, vertexLabels_node]
        exact Multiset.mem_add.2 (Or.inr hmem)

private theorem mem_vertexLabels_ins_of_corner (A : ℕ → Bool) (T : IncrementTree) (x : ℤ)
    {i : ℕ} (hi : i ≤ 2 * T.numNodes) (hA : A i = true) :
    (T.contourLabels x).getD i x - 1 ∈ (ins A T).vertexLabels x := by
  induction T generalizing A x i with
  | nil =>
    simp only [BinaryTree.numNodes] at hi
    have hi0 : i = 0 := by omega
    subst hi0
    have hget : (contourLabels (BinaryTree.nil : IncrementTree) x).getD 0 x = x := rfl
    rw [hget, ins_nil_of_true A hA, vertexLabels_node, vertexLabels_nil, vertexLabels_nil]
    have h : x - 1 = x + ((-1 : SignType) : ℤ) := by
      rw [SignType.coe_neg_one]; omega
    rw [h]
    exact Multiset.mem_add.2 (Or.inl (Multiset.mem_singleton_self _))
  | node ε t s iht ihs =>
    cases i with
    | zero =>
      have hget : (contourLabels (BinaryTree.node ε t s) x).getD 0 x = x := rfl
      rw [hget, ins_node_of_true A ε t s hA, vertexLabels_node, vertexLabels_nil]
      have h : x - 1 = x + ((-1 : SignType) : ℤ) := by
        rw [SignType.coe_neg_one]; omega
      rw [h]
      exact Multiset.mem_add.2 (Or.inl (Multiset.mem_singleton_self _))
    | succ i' =>
      by_cases h1 : i' + 1 ≤ 2 * t.numNodes + 1
      · have hle : i' ≤ 2 * t.numNodes := by omega
        have hAj : A (i' + 1) = true := hA
        have hjlen : i' < (contourLabels t (x + (ε : ℤ))).length := by
          rw [length_contourLabels]; omega
        have hget := getD_contourLabels_node_t ε t s x hjlen
        have hsub : (contourLabels (BinaryTree.node ε t s) x).getD (i' + 1) x - 1 =
            (contourLabels t (x + (ε : ℤ))).getD i' (x + (ε : ℤ)) - 1 := by
          rw [hget]
        rw [hsub]
        have hmem := iht (A := fun i => A (i + 1)) (x := x + (ε : ℤ)) (i := i') hle hAj
        have hmemu : (contourLabels t (x + (ε : ℤ))).getD i' (x + (ε : ℤ)) - 1 ∈
            vertexLabels (BinaryTree.node ε (ins (fun i => A (i + 1)) t)
              (ins (fun i => A (i + 2 * t.numNodes + 2)) s)) x := by
          rw [vertexLabels_node]
          exact Multiset.mem_add.2 (Or.inl hmem)
        cases hA0 : A 0
        · rw [ins_node_of_false A ε t s hA0]
          exact hmemu
        · rw [ins_node_of_true A ε t s hA0, vertexLabels_node]
          exact Multiset.mem_add.2 (Or.inr hmemu)
      · have hge : 2 * t.numNodes + 2 ≤ i' + 1 := by omega
        set j := i' - (2 * t.numNodes + 1) with hj
        have hij : i' + 1 = 2 * t.numNodes + 2 + j := by omega
        have hjle : j ≤ 2 * s.numNodes := by
          have hhi : i' + 1 ≤ 2 * (t.numNodes + s.numNodes + 1) := by
            simpa only [BinaryTree.numNodes] using hi
          have hgt : 2 * t.numNodes + 1 ≤ i' := by omega
          rw [hj]
          omega
        have hAj : A (2 * t.numNodes + 2 + j) = true := by rw [← hij]; exact hA
        have hget := getD_contourLabels_node_s ε t s x j
        have hsub : (contourLabels (BinaryTree.node ε t s) x).getD (i' + 1) x - 1 =
            (contourLabels s x).getD j x - 1 := by
          rw [hij, hget]
        rw [hsub]
        have hAj' : A (j + 2 * t.numNodes + 2) = true := by
          rw [show j + 2 * t.numNodes + 2 = 2 * t.numNodes + 2 + j by omega]
          exact hAj
        have hmem := ihs (A := fun i => A (i + 2 * t.numNodes + 2)) (x := x) (i := j)
          hjle hAj'
        have hmemu : (contourLabels s x).getD j x - 1 ∈
            vertexLabels (BinaryTree.node ε (ins (fun i => A (i + 1)) t)
              (ins (fun i => A (i + 2 * t.numNodes + 2)) s)) x := by
          rw [vertexLabels_node]
          exact Multiset.mem_add.2 (Or.inr hmem)
        cases hA0 : A 0
        · rw [ins_node_of_false A ε t s hA0]
          exact hmemu
        · rw [ins_node_of_true A ε t s hA0, vertexLabels_node]
          exact Multiset.mem_add.2 (Or.inr hmemu)

private theorem mem_vertexLabels_ins_cases (A : ℕ → Bool) (T : IncrementTree) (x y : ℤ)
    (hy : y ∈ (ins A T).vertexLabels x) :
    y ∈ T.vertexLabels x ∨
      ∃ i ≤ 2 * T.numNodes, A i = true ∧ y = (T.contourLabels x).getD i x - 1 := by
  induction T generalizing A x with
  | nil =>
    cases hA : A 0
    · rw [ins_nil_of_false A hA, vertexLabels_nil, Multiset.mem_singleton] at hy
      exact Or.inl (by rw [vertexLabels_nil, Multiset.mem_singleton]; exact hy)
    · rw [ins_nil_of_true A hA] at hy
      simp only [vertexLabels_node, vertexLabels_nil, Multiset.mem_add,
        Multiset.mem_singleton] at hy
      rcases hy with h | h
      · refine Or.inr ⟨0, by omega, hA, ?_⟩
        rw [h]
        rw [show (contourLabels (BinaryTree.nil : IncrementTree) x).getD 0 x = x from rfl]
        rw [SignType.coe_neg_one]; omega
      · exact Or.inl (by rw [vertexLabels_nil, Multiset.mem_singleton]; exact h)
  | node ε t s iht ihs =>
    have hu : vertexLabels (BinaryTree.node ε (ins (fun i => A (i + 1)) t)
        (ins (fun i => A (i + 2 * t.numNodes + 2)) s)) x =
        vertexLabels (ins (fun i => A (i + 1)) t) (x + (ε : ℤ)) +
          vertexLabels (ins (fun i => A (i + 2 * t.numNodes + 2)) s) x := by
      rw [vertexLabels_node]
    have hyu : y ∈ vertexLabels (BinaryTree.node ε (ins (fun i => A (i + 1)) t)
        (ins (fun i => A (i + 2 * t.numNodes + 2)) s)) x ∨
        (A 0 = true ∧ y = x - 1) := by
      cases hA0 : A 0
      · rw [ins_node_of_false A ε t s hA0] at hy
        left
        exact hy
      · rw [ins_node_of_true A ε t s hA0] at hy
        have hnodeV : vertexLabels (BinaryTree.node (-1) (BinaryTree.nil : IncrementTree)
            (BinaryTree.node ε (ins (fun i => A (i + 1)) t)
              (ins (fun i => A (i + 2 * t.numNodes + 2)) s))) x =
            {x + ((-1 : SignType) : ℤ)} +
              vertexLabels (BinaryTree.node ε (ins (fun i => A (i + 1)) t)
                (ins (fun i => A (i + 2 * t.numNodes + 2)) s)) x := by
          rw [vertexLabels_node, vertexLabels_nil]
        rw [hnodeV] at hy
        simp only [Multiset.mem_add, Multiset.mem_singleton] at hy
        rcases hy with h | h
        · right
          refine ⟨rfl, ?_⟩
          rw [h, SignType.coe_neg_one]; omega
        · left
          exact h
    rcases hyu with hyu | ⟨hA0, rfl⟩
    · rw [hu, Multiset.mem_add] at hyu
      rcases hyu with ht | hs
      · rcases iht (A := fun i => A (i + 1)) (x := x + (ε : ℤ)) ht with
          hmem | ⟨j, hj, hAj, hyj⟩
        · left
          rw [vertexLabels_node]
          exact Multiset.mem_add.2 (Or.inl hmem)
        · right
          have hjle : j + 1 ≤ 2 * (BinaryTree.node ε t s).numNodes := by
            simp only [BinaryTree.numNodes]; omega
          have hjlen : j < (contourLabels t (x + (ε : ℤ))).length := by
            rw [length_contourLabels]; omega
          have hget := getD_contourLabels_node_t ε t s x hjlen
          refine ⟨j + 1, hjle, hAj, ?_⟩
          rw [hget]
          exact hyj
      · rcases ihs (A := fun i => A (i + 2 * t.numNodes + 2)) (x := x) hs with
          hmem | ⟨j, hj, hAj, hyj⟩
        · left
          rw [vertexLabels_node]
          exact Multiset.mem_add.2 (Or.inr hmem)
        · right
          have hle : 2 * t.numNodes + 2 + j ≤ 2 * (BinaryTree.node ε t s).numNodes := by
            simp only [BinaryTree.numNodes]; omega
          have hget := getD_contourLabels_node_s ε t s x j
          have hAj' : A (2 * t.numNodes + 2 + j) = true := by
            rw [show 2 * t.numNodes + 2 + j = j + 2 * t.numNodes + 2 by omega]
            exact hAj
          refine ⟨2 * t.numNodes + 2 + j, hle, hAj', ?_⟩
          rw [hget]
          exact hyj
    · right
      refine ⟨0, by omega, hA0, ?_⟩
      rfl

private theorem ins_min_le (A : ℕ → Bool) (T : IncrementTree) (x m : ℤ)
    (hpos : ∀ y ∈ T.vertexLabels x, m < y)
    (hcorner : ∀ i ≤ 2 * T.numNodes, A i = true →
      (T.contourLabels x).getD i x = m + 1) :
    ∀ y ∈ (ins A T).vertexLabels x, m ≤ y := by
  intro y hy
  rcases mem_vertexLabels_ins_cases A T x y hy with hyT | ⟨i, hi, hAi, rfl⟩
  · exact le_of_lt (hpos y hyT)
  · rw [hcorner i hi hAi]; omega

private theorem ins_min_mem (A : ℕ → Bool) (T : IncrementTree) (x m : ℤ)
    (hcorner : ∀ i ≤ 2 * T.numNodes, A i = true →
      (T.contourLabels x).getD i x = m + 1)
    {i : ℕ} (hi : i ≤ 2 * T.numNodes) (hAi : A i = true) :
    m ∈ (ins A T).vertexLabels x := by
  have h := mem_vertexLabels_ins_of_corner A T x hi hAi
  rw [hcorner i hi hAi] at h
  simpa using h

private theorem ins_injective_subtree (T : IncrementTree) (x m : ℤ) (A B : ℕ → Bool)
    (hpos : ∀ y ∈ T.vertexLabels x, m < y)
    (hA : ∀ i ≤ 2 * T.numNodes, A i = true →
      (T.contourLabels x).getD i x = m + 1)
    (hB : ∀ i ≤ 2 * T.numNodes, B i = true →
      (T.contourLabels x).getD i x = m + 1)
    (hins : ins A T = ins B T) :
    ∀ i ≤ 2 * T.numNodes, A i = B i := by
  induction T generalizing A B x with
  | nil =>
    intro i hi
    simp only [BinaryTree.numNodes] at hi
    have hi0 : i = 0 := by omega
    subst hi0
    cases hA0 : A 0 <;> cases hB0 : B 0
    · rfl
    · exfalso
      rw [ins_nil_of_false A hA0, ins_nil_of_true B hB0] at hins
      cases hins
    · exfalso
      rw [ins_nil_of_true A hA0, ins_nil_of_false B hB0] at hins
      cases hins
    · rfl
  | node ε t s iht ihs =>
    set At : ℕ → Bool := fun i => A (i + 1) with hAt
    set As : ℕ → Bool := fun i => A (i + 2 * t.numNodes + 2) with hAs
    set Bt : ℕ → Bool := fun i => B (i + 1) with hBt
    set Bs : ℕ → Bool := fun i => B (i + 2 * t.numNodes + 2) with hBs
    have hinc : m < x + (ε : ℤ) := hpos (x + (ε : ℤ)) (add_incr_mem_vertexLabels ε t s x)
    have h0 : A 0 = B 0 := by
      by_contra hne
      have hcases : (A 0 = true ∧ B 0 = false) ∨ (A 0 = false ∧ B 0 = true) := by
        cases hA0 : A 0 <;> cases hB0 : B 0
        · exfalso; exact hne (by rw [hA0, hB0])
        · exact Or.inr ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exfalso; exact hne (by rw [hA0, hB0])
      rcases hcases with ⟨hA0, hB0⟩ | ⟨hA0, hB0⟩
      · have hx : x = m + 1 := by
          have := hA 0 (by omega) hA0
          simpa [contourLabels] using this
        have hnode : BinaryTree.node (-1) (BinaryTree.nil : IncrementTree)
            (BinaryTree.node ε (ins (fun i => A (i + 1)) t)
              (ins (fun i => A (i + 2 * t.numNodes + 2)) s)) =
            BinaryTree.node ε (ins (fun i => B (i + 1)) t)
              (ins (fun i => B (i + 2 * t.numNodes + 2)) s) := by
          rw [← ins_node_of_true A ε t s hA0, ← ins_node_of_false B ε t s hB0]
          exact hins
        have hε : -1 = ε := (BinaryTree.node.inj hnode).1
        have hnil : (BinaryTree.nil : IncrementTree) = ins (fun i => B (i + 1)) t :=
          (BinaryTree.node.inj hnode).2.1
        have ht : t = .nil := by
          by_contra ht
          exact ins_ne_nil (fun i => B (i + 1)) ht hnil.symm
        rw [hx, ← hε, SignType.coe_neg_one] at hinc
        omega
      · have hx : x = m + 1 := by
          have := hB 0 (by omega) hB0
          simpa [contourLabels] using this
        have hnode : BinaryTree.node (-1) (BinaryTree.nil : IncrementTree)
            (BinaryTree.node ε (ins (fun i => B (i + 1)) t)
              (ins (fun i => B (i + 2 * t.numNodes + 2)) s)) =
            BinaryTree.node ε (ins (fun i => A (i + 1)) t)
              (ins (fun i => A (i + 2 * t.numNodes + 2)) s) := by
          rw [← ins_node_of_true B ε t s hB0, ← ins_node_of_false A ε t s hA0]
          exact hins.symm
        have hε : -1 = ε := (BinaryTree.node.inj hnode).1
        have hnil : (BinaryTree.nil : IncrementTree) = ins (fun i => A (i + 1)) t :=
          (BinaryTree.node.inj hnode).2.1
        have ht : t = .nil := by
          by_contra ht
          exact ins_ne_nil (fun i => A (i + 1)) ht hnil.symm
        rw [hx, ← hε, SignType.coe_neg_one] at hinc
        omega
    have hu_eq : BinaryTree.node ε (ins At t) (ins As s) =
        BinaryTree.node ε (ins Bt t) (ins Bs s) := by
      cases hA0 : A 0
      · have hB0 : B 0 = false := by rw [← h0]; exact hA0
        rw [ins_node_of_false A ε t s hA0, ins_node_of_false B ε t s hB0] at hins
        simpa [hAt, hAs, hBt, hBs] using hins
      · have hB0 : B 0 = true := by rw [← h0]; exact hA0
        rw [ins_node_of_true A ε t s hA0, ins_node_of_true B ε t s hB0] at hins
        have hnode : BinaryTree.node (-1) (BinaryTree.nil : IncrementTree)
            (BinaryTree.node ε (ins (fun i => A (i + 1)) t)
              (ins (fun i => A (i + 2 * t.numNodes + 2)) s)) =
            BinaryTree.node (-1) (BinaryTree.nil : IncrementTree)
              (BinaryTree.node ε (ins (fun i => B (i + 1)) t)
                (ins (fun i => B (i + 2 * t.numNodes + 2)) s)) := hins
        have hsub := (BinaryTree.node.inj hnode).2.2
        simpa [hAt, hAs, hBt, hBs] using hsub
    have hins_t : ins At t = ins Bt t := (BinaryTree.node.inj hu_eq).2.1
    have hins_s : ins As s = ins Bs s := (BinaryTree.node.inj hu_eq).2.2
    have hpos_t : ∀ y ∈ vertexLabels t (x + (ε : ℤ)), m < y := by
      intro y hy
      exact hpos y (by rw [vertexLabels_node]; exact Multiset.mem_add.2 (Or.inl hy))
    have hpos_s : ∀ y ∈ vertexLabels s x, m < y := by
      intro y hy
      exact hpos y (by rw [vertexLabels_node]; exact Multiset.mem_add.2 (Or.inr hy))
    have hAt_c : ∀ j ≤ 2 * t.numNodes, At j = true →
        (contourLabels t (x + (ε : ℤ))).getD j (x + (ε : ℤ)) = m + 1 := by
      intro j hj hAj
      have hAj' : A (j + 1) = true := hAj
      have hle : j + 1 ≤ 2 * (BinaryTree.node ε t s).numNodes := by
        simp only [BinaryTree.numNodes]; omega
      have h := hA (j + 1) hle hAj'
      have hjlen : j < (contourLabels t (x + (ε : ℤ))).length := by
        rw [length_contourLabels]; omega
      rw [getD_contourLabels_node_t ε t s x hjlen] at h
      exact h
    have hBt_c : ∀ j ≤ 2 * t.numNodes, Bt j = true →
        (contourLabels t (x + (ε : ℤ))).getD j (x + (ε : ℤ)) = m + 1 := by
      intro j hj hBj
      have hBj' : B (j + 1) = true := hBj
      have hle : j + 1 ≤ 2 * (BinaryTree.node ε t s).numNodes := by
        simp only [BinaryTree.numNodes]; omega
      have h := hB (j + 1) hle hBj'
      have hjlen : j < (contourLabels t (x + (ε : ℤ))).length := by
        rw [length_contourLabels]; omega
      rw [getD_contourLabels_node_t ε t s x hjlen] at h
      exact h
    have hAs_c : ∀ j ≤ 2 * s.numNodes, As j = true →
        (contourLabels s x).getD j x = m + 1 := by
      intro j hj hAj
      have hAj' : A (j + 2 * t.numNodes + 2) = true := hAj
      have hle : j + 2 * t.numNodes + 2 ≤ 2 * (BinaryTree.node ε t s).numNodes := by
        simp only [BinaryTree.numNodes]; omega
      have h := hA (j + 2 * t.numNodes + 2) hle hAj'
      rw [show j + 2 * t.numNodes + 2 = 2 * t.numNodes + 2 + j by omega] at h
      rw [getD_contourLabels_node_s ε t s x j] at h
      exact h
    have hBs_c : ∀ j ≤ 2 * s.numNodes, Bs j = true →
        (contourLabels s x).getD j x = m + 1 := by
      intro j hj hBj
      have hBj' : B (j + 2 * t.numNodes + 2) = true := hBj
      have hle : j + 2 * t.numNodes + 2 ≤ 2 * (BinaryTree.node ε t s).numNodes := by
        simp only [BinaryTree.numNodes]; omega
      have h := hB (j + 2 * t.numNodes + 2) hle hBj'
      rw [show j + 2 * t.numNodes + 2 = 2 * t.numNodes + 2 + j by omega] at h
      rw [getD_contourLabels_node_s ε t s x j] at h
      exact h
    have hsub_t := iht (A := At) (B := Bt) (x := x + (ε : ℤ)) hpos_t hAt_c hBt_c hins_t
    have hsub_s := ihs (A := As) (B := Bs) (x := x) hpos_s hAs_c hBs_c hins_s
    intro i hi
    cases i with
    | zero => exact h0
    | succ i' =>
      by_cases h1 : i' + 1 ≤ 2 * t.numNodes + 1
      · have hjle : i' ≤ 2 * t.numNodes := by omega
        have := hsub_t i' hjle
        simpa [hAt, hBt] using this
      · have hjle : i' - (2 * t.numNodes + 1) ≤ 2 * s.numNodes := by
          have hhi : i' + 1 ≤ 2 * (t.numNodes + s.numNodes + 1) := by
            simpa only [BinaryTree.numNodes] using hi
          omega
        have := hsub_s (i' - (2 * t.numNodes + 1)) hjle
        have hidx : (i' - (2 * t.numNodes + 1)) + 2 * t.numNodes + 2 = i' + 1 := by omega
        have hAs_eq : As (i' - (2 * t.numNodes + 1)) = A (i' + 1) := by
          rw [hAs]
          dsimp only
          rw [hidx]
        have hBs_eq : Bs (i' - (2 * t.numNodes + 1)) = B (i' + 1) := by
          rw [hBs]
          dsimp only
          rw [hidx]
        rw [← hAs_eq, ← hBs_eq]
        exact this

private theorem ins_empty (T : IncrementTree) : ins (fun _ => false) T = T := by
  induction T with
  | nil => exact ins_nil_of_false (fun _ : ℕ => false) rfl
  | node ε t s iht ihs =>
    rw [ins_node_of_false (fun _ : ℕ => false) ε t s rfl]
    simp only [iht, ihs]

/-! ### Counting sets of least corners -/

private theorem card_numNodes_ne_zero (n : ℕ) :
    Nat.card {T : IncrementTree // T.numNodes = n} ≠ 0 := by
  rw [card_numNodes_eq]
  have hc : 0 < catalan n := by
    rw [catalan_eq_centralBinom_div]
    exact Nat.div_pos (Nat.le_of_dvd (Nat.centralBinom_pos n) (Nat.succ_dvd_centralBinom n))
      (Nat.succ_pos n)
  positivity

private instance instFiniteNumNodes (n : ℕ) : Finite {T : IncrementTree // T.numNodes = n} :=
  Nat.finite_of_card_ne_zero (card_numNodes_ne_zero n)

private noncomputable instance instFintypeNumNodes (n : ℕ) :
    Fintype {T : IncrementTree // T.numNodes = n} := Fintype.ofFinite _

private theorem tsum_numNodes_eq_card (n : ℕ) (F : IncrementTree → ℝ≥0∞) :
    ∑' T : IncrementTree, (if T.numNodes = n then F T else 0) =
      ∑ T : {T : IncrementTree // T.numNodes = n}, F T.1 := by
  let g : IncrementTree → ℝ≥0∞ := fun T => if T.numNodes = n then F T else 0
  have hsupp : Function.support g ⊆ {T : IncrementTree | T.numNodes = n} := by
    intro T hT
    by_contra h
    exact hT (ite_eq_right h)
  calc
    ∑' T : IncrementTree, (if T.numNodes = n then F T else 0)
        = ∑' T : {T : IncrementTree // T.numNodes = n}, g T.1 :=
          (tsum_subtype_eq_of_support_subset hsupp).symm
    _ = ∑' T : {T : IncrementTree // T.numNodes = n}, F T.1 := by
          apply tsum_congr
          intro T
          simp only [g, T.2, ite_true]
    _ = ∑ T : {T : IncrementTree // T.numNodes = n}, F T.1 := by
          rw [tsum_fintype]

private theorem getD_mem_vertexLabels (T : IncrementTree) (x : ℤ) {i : ℕ}
    (hi : i < (T.contourLabels x).length) :
    (T.contourLabels x).getD i x ∈ T.vertexLabels x := by
  apply (mem_contourLabels_iff T x _).1
  rw [List.getD_eq_getElem _ _ hi]
  exact List.mem_iff_getElem.2 ⟨i, hi, rfl⟩

open scoped Classical in
private abbrev MinCornerPairs (n k : ℕ) : Type :=
  {p : IncrementTree × Finset ℕ //
    p.1.numNodes = n ∧
      p.2 ∈ ((Finset.range (2 * n)).filter p.1.IsMinCorner).powersetCard k}

open scoped Classical in
private noncomputable def minCornerPairsEquiv (n k : ℕ) :
    MinCornerPairs n k ≃
      Σ T : {T : IncrementTree // T.numNodes = n},
        {S : Finset ℕ // S ∈ ((Finset.range (2 * n)).filter T.1.IsMinCorner).powersetCard k} where
  toFun p := ⟨⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩⟩
  invFun q := ⟨(q.1.1, q.2.1), q.1.2, q.2.2⟩
  left_inv p := by rcases p with ⟨⟨T, S⟩, hT, hS⟩; rfl
  right_inv q := by rcases q with ⟨⟨T, hT⟩, ⟨S, hS⟩⟩; rfl

open scoped Classical in
private theorem card_minCornerPairs (n k : ℕ) :
    Nat.card (MinCornerPairs n k) =
      ∑ T : {T : IncrementTree // T.numNodes = n}, T.1.minCorners.choose k := by
  classical
  rw [Nat.card_congr (minCornerPairsEquiv n k), Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro T _
  set t : Finset (Finset ℕ) :=
    ((Finset.range (2 * n)).filter T.1.IsMinCorner).powersetCard k
  have h1 : Nat.card {S : Finset ℕ // S ∈ t} = t.card := by
    simp
  rw [h1, Finset.card_powersetCard]
  congr 1
  rw [minCorners, T.2]

open scoped Classical in
private theorem tsum_choose_minCorners_eq_card (n k : ℕ) :
    ∑' T : IncrementTree, (if T.numNodes = n then ((T.minCorners.choose k : ℕ) : ℝ≥0∞) else 0)
      = (Nat.card (MinCornerPairs n k) : ℝ≥0∞) := by
  classical
  rw [tsum_numNodes_eq_card, card_minCornerPairs, Nat.cast_sum]

open scoped Classical in
private noncomputable def insMap (n k : ℕ) :
    MinCornerPairs n k → {U : IncrementTree // U.numNodes = n + k} := by
  classical
  intro p
  rcases p with ⟨⟨T, S⟩, hT, hS⟩
  let A : ℕ → Bool := fun i => decide (i ∈ S)
  have hSsub : S ⊆ Finset.range (2 * n) := by
    intro i hi
    exact (Finset.mem_filter.1 ((Finset.mem_powersetCard.1 hS).1 hi)).1
  have hScard : S.card = k := (Finset.mem_powersetCard.1 hS).2
  have hfilter : (Finset.range (2 * n + 1)).filter (fun i => A i = true) = S := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, A, decide_eq_true_iff]
    constructor
    · rintro ⟨_, hi⟩; exact hi
    · intro hi
      have hi' : i < 2 * n := Finset.mem_range.1 (hSsub hi)
      exact ⟨by omega, hi⟩
  have hU : (ins A T).numNodes = n + k := by
    rw [numNodes_ins, hT, hfilter, hScard]
  exact ⟨ins A T, hU⟩

open scoped Classical in
private theorem insMap_injective (n k : ℕ) : Function.Injective (insMap n k) := by
  classical
  rintro ⟨⟨T, S⟩, hT, hS⟩ ⟨⟨T', S'⟩, hT', hS'⟩ heq
  dsimp only [insMap] at heq
  have hins : ins (fun i => decide (i ∈ S)) T = ins (fun i => decide (i ∈ S')) T' := by
    simpa using congrArg Subtype.val heq
  have hSsub : S ⊆ Finset.range (2 * n) := by
    intro i hi
    exact (Finset.mem_filter.1 ((Finset.mem_powersetCard.1 hS).1 hi)).1
  have hS'sub : S' ⊆ Finset.range (2 * n) := by
    intro i hi
    exact (Finset.mem_filter.1 ((Finset.mem_powersetCard.1 hS').1 hi)).1
  have hScard : S.card = k := (Finset.mem_powersetCard.1 hS).2
  have hS'card : S'.card = k := (Finset.mem_powersetCard.1 hS').2
  by_cases hk : k = 0
  · have hSempty : S = ∅ := Finset.card_eq_zero.1 (by rw [hScard]; exact hk)
    have hS'empty : S' = ∅ := Finset.card_eq_zero.1 (by rw [hS'card]; exact hk)
    have hAempty : (fun i => decide (i ∈ S)) = fun _ => false := by
      funext i; rw [hSempty]; simp
    have hBempty : (fun i => decide (i ∈ S')) = fun _ => false := by
      funext i; rw [hS'empty]; simp
    have hTT' : T = T' := by
      calc
        T = ins (fun _ => false) T := (ins_empty T).symm
        _ = ins (fun i => decide (i ∈ S)) T := by rw [hAempty]
        _ = ins (fun i => decide (i ∈ S')) T' := hins
        _ = ins (fun _ => false) T' := by rw [hBempty]
        _ = T' := ins_empty T'
    have hSS : S = S' := hSempty.trans hS'empty.symm
    exact Subtype.ext (Prod.ext hTT' hSS)
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
    obtain ⟨i0, hi0⟩ := Finset.card_pos.1 (by rw [hScard]; exact hkpos)
    obtain ⟨i0', hi0'⟩ := Finset.card_pos.1 (by rw [hS'card]; exact hkpos)
    have hi0_f : i0 ∈ (Finset.range (2 * n)).filter T.IsMinCorner :=
      (Finset.mem_powersetCard.1 hS).1 hi0
    have hi0'_f : i0' ∈ (Finset.range (2 * n)).filter T'.IsMinCorner :=
      (Finset.mem_powersetCard.1 hS').1 hi0'
    have hi0_lt : i0 < 2 * T.numNodes := by
      rw [hT]; exact (Finset.mem_filter.1 hi0_f).1 |> Finset.mem_range.1
    have hi0'_lt : i0' < 2 * T'.numNodes := by
      rw [hT']; exact (Finset.mem_filter.1 hi0'_f).1 |> Finset.mem_range.1
    have hi0_min : T.IsMinCorner i0 := (Finset.mem_filter.1 hi0_f).2
    have hi0'_min : T'.IsMinCorner i0' := (Finset.mem_filter.1 hi0'_f).2
    set c : ℤ := (T.contourLabels 0).getD i0 0 with hc
    set c' : ℤ := (T'.contourLabels 0).getD i0' 0 with hc'
    set m : ℤ := c - 1 with hm
    set m' : ℤ := c' - 1 with hm'
    have hc_mem : c ∈ T.vertexLabels 0 := by
      apply getD_mem_vertexLabels T 0
      rw [length_contourLabels]; omega
    have hc'_mem : c' ∈ T'.vertexLabels 0 := by
      apply getD_mem_vertexLabels T' 0
      rw [length_contourLabels]; omega
    have hpos_T : ∀ y ∈ T.vertexLabels 0, m < y := by
      intro y hy
      have hle : c ≤ y := hi0_min.2 y hy
      omega
    have hpos_T' : ∀ y ∈ T'.vertexLabels 0, m' < y := by
      intro y hy
      have hle : c' ≤ y := hi0'_min.2 y hy
      omega
    have hcorner_A : ∀ i ≤ 2 * T.numNodes, (fun i => decide (i ∈ S)) i = true →
        (T.contourLabels 0).getD i 0 = m + 1 := by
      intro i hi hAi
      have hiS : i ∈ S := by simpa using hAi
      have hi_f : i ∈ (Finset.range (2 * n)).filter T.IsMinCorner :=
        (Finset.mem_powersetCard.1 hS).1 hiS
      have hi_lt : i < 2 * T.numNodes := by
        rw [hT]; exact Finset.mem_range.1 (Finset.mem_filter.1 hi_f).1
      have hi_min : T.IsMinCorner i := (Finset.mem_filter.1 hi_f).2
      have hi_mem : (T.contourLabels 0).getD i 0 ∈ T.vertexLabels 0 := by
        apply getD_mem_vertexLabels T 0
        rw [length_contourLabels]; omega
      have hle1 : (T.contourLabels 0).getD i 0 ≤ c := hi_min.2 c hc_mem
      have hle2 : c ≤ (T.contourLabels 0).getD i 0 := hi0_min.2 _ hi_mem
      have heq : (T.contourLabels 0).getD i 0 = c := le_antisymm hle1 hle2
      omega
    have hcorner_B : ∀ i ≤ 2 * T'.numNodes, (fun i => decide (i ∈ S')) i = true →
        (T'.contourLabels 0).getD i 0 = m' + 1 := by
      intro i hi hBi
      have hiS : i ∈ S' := by simpa using hBi
      have hi_f : i ∈ (Finset.range (2 * n)).filter T'.IsMinCorner :=
        (Finset.mem_powersetCard.1 hS').1 hiS
      have hi_lt : i < 2 * T'.numNodes := by
        rw [hT']; exact Finset.mem_range.1 (Finset.mem_filter.1 hi_f).1
      have hi_min : T'.IsMinCorner i := (Finset.mem_filter.1 hi_f).2
      have hi_mem : (T'.contourLabels 0).getD i 0 ∈ T'.vertexLabels 0 := by
        apply getD_mem_vertexLabels T' 0
        rw [length_contourLabels]; omega
      have hle1 : (T'.contourLabels 0).getD i 0 ≤ c' := hi_min.2 c' hc'_mem
      have hle2 : c' ≤ (T'.contourLabels 0).getD i 0 := hi0'_min.2 _ hi_mem
      have heq : (T'.contourLabels 0).getD i 0 = c' := le_antisymm hle1 hle2
      omega
    have hi0_le : i0 ≤ 2 * T.numNodes := by omega
    have hi0'_le : i0' ≤ 2 * T'.numNodes := by omega
    have hA0 : (fun i => decide (i ∈ S)) i0 = true := by simpa using hi0
    have hB0 : (fun i => decide (i ∈ S')) i0' = true := by simpa using hi0'
    have hmin_U_m : ∀ y ∈ (ins (fun i => decide (i ∈ S)) T).vertexLabels 0, m ≤ y :=
      ins_min_le _ T 0 m hpos_T hcorner_A
    have hmin_U_m' : ∀ y ∈ (ins (fun i => decide (i ∈ S')) T').vertexLabels 0, m' ≤ y :=
      ins_min_le _ T' 0 m' hpos_T' hcorner_B
    have hmem_U_m : m ∈ (ins (fun i => decide (i ∈ S)) T).vertexLabels 0 :=
      ins_min_mem _ T 0 m hcorner_A hi0_le hA0
    have hmem_U_m' : m' ∈ (ins (fun i => decide (i ∈ S')) T').vertexLabels 0 :=
      ins_min_mem _ T' 0 m' hcorner_B hi0'_le hB0
    have hmm' : m = m' := by
      have h1 : m ≤ m' := hmin_U_m m' (by rw [hins]; exact hmem_U_m')
      have h2 : m' ≤ m := hmin_U_m' m (by rw [← hins]; exact hmem_U_m)
      omega
    have hpr1 : prune m (ins (fun i => decide (i ∈ S)) T) 0 = T :=
      prune_ins _ T 0 m hpos_T hcorner_A
    have hpr2 : prune m' (ins (fun i => decide (i ∈ S')) T') 0 = T' :=
      prune_ins _ T' 0 m' hpos_T' hcorner_B
    have hTT' : T = T' := by
      calc
        T = prune m (ins (fun i => decide (i ∈ S)) T) 0 := hpr1.symm
        _ = prune m (ins (fun i => decide (i ∈ S')) T') 0 := by rw [hins]
        _ = prune m' (ins (fun i => decide (i ∈ S')) T') 0 := by rw [hmm']
        _ = T' := hpr2
    have hins' : ins (fun i => decide (i ∈ S)) T = ins (fun i => decide (i ∈ S')) T := by
      rwa [← hTT'] at hins
    have hcorner_B' : ∀ i ≤ 2 * T.numNodes, (fun i => decide (i ∈ S')) i = true →
        (T.contourLabels 0).getD i 0 = m + 1 := by
      intro i hi hBi
      have hi' : i ≤ 2 * T'.numNodes := by rwa [hTT'] at hi
      have h := hcorner_B i hi' hBi
      rw [← hTT', ← hmm'] at h
      exact h
    have hAB := ins_injective_subtree T 0 m (fun i => decide (i ∈ S))
      (fun i => decide (i ∈ S')) hpos_T hcorner_A hcorner_B' hins'
    have hSS : S = S' := by
      ext i
      by_cases hi : i < 2 * n
      · have hle : i ≤ 2 * T.numNodes := by rw [hT]; omega
        have h := hAB i hle
        simpa using h
      · have hiS : i ∉ S := fun h => hi (Finset.mem_range.1 (hSsub h))
        have hiS' : i ∉ S' := fun h => hi (Finset.mem_range.1 (hS'sub h))
        simp [hiS, hiS']
    apply Subtype.ext
    exact Prod.ext hTT' hSS

/-- **Insertion of leaves.** The sum of the numbers of sets of `k` corners of least label is at
most the number of trees with `k` more edges. -/
theorem tsum_choose_minCorners_le (n k : ℕ) :
    ∑' T : IncrementTree, (if T.numNodes = n then ((T.minCorners.choose k : ℕ) : ℝ≥0∞) else 0)
      ≤ 3 ^ (n + k) * catalan (n + k) := by
  classical
  rw [tsum_choose_minCorners_eq_card]
  have hcard : Nat.card (MinCornerPairs n k) ≤
      Nat.card {U : IncrementTree // U.numNodes = n + k} :=
    Nat.card_le_card_of_injective (insMap n k) (insMap_injective n k)
  calc
    (Nat.card (MinCornerPairs n k) : ℝ≥0∞)
        ≤ (Nat.card {U : IncrementTree // U.numNodes = n + k} : ℝ≥0∞) := by
          exact_mod_cast hcard
    _ = (3 ^ (n + k) * catalan (n + k) : ℕ) := by rw [card_numNodes_eq]
    _ = 3 ^ (n + k) * catalan (n + k) := by
          push_cast
          ring

open scoped Classical in
/-- The mean of `F` for a uniform tree with `n` edges, rerooted at a uniform corner of least
label. It is `0` for `n = 0`, where there is no corner. -/
noncomputable def rerootedMean (n : ℕ) (F : IncrementTree → ℝ≥0∞) : ℝ≥0∞ :=
  (∑' T : IncrementTree, if T.numNodes = n then
    (T.minCorners : ℝ≥0∞)⁻¹ *
      ∑ k ∈ (Finset.range (2 * n)).filter T.IsMinCorner, F (shift^[k] T) else 0) /
    (3 ^ n * catalan n)

/-- The mean of `F` for a uniform tree with `n` edges whose labels are positive when the root
has label `1`. -/
noncomputable def positiveMean (n : ℕ) (F : IncrementTree → ℝ≥0∞) : ℝ≥0∞ :=
  (∑' T : IncrementTree, if T.numNodes = n ∧ T.AllPos 1 then F T else 0) /
    ∑' T : IncrementTree, if T.numNodes = n ∧ T.AllPos 1 then 1 else 0

private noncomputable def numTrees (n : ℕ) : ℝ≥0∞ := (3 : ℝ≥0∞) ^ n * catalan n
private theorem numTrees_eq_natCast (n : ℕ) :
    numTrees n = ((3 ^ n * catalan n : ℕ) : ℝ≥0∞) := by
  simp [numTrees, Nat.cast_pow, Nat.cast_mul]

private theorem numTrees_eq_card (n : ℕ) :
    numTrees n = (Nat.card {T : IncrementTree // T.numNodes = n} : ℝ≥0∞) := by
  rw [card_numNodes_eq, numTrees_eq_natCast]

private theorem catalan_pos (n : ℕ) : 0 < catalan n := by
  rw [catalan_eq_centralBinom_div]
  exact Nat.div_pos (Nat.le_of_dvd (Nat.centralBinom_pos n) (Nat.succ_dvd_centralBinom n))
    (Nat.succ_pos n)

private theorem numTrees_pos (n : ℕ) : 0 < numTrees n := by
  rw [numTrees_eq_natCast]
  have hc : 0 < catalan n := catalan_pos n
  positivity

private theorem numTrees_ne_zero (n : ℕ) : numTrees n ≠ 0 := ne_of_gt (numTrees_pos n)

private theorem numTrees_ne_top (n : ℕ) : numTrees n ≠ ∞ := by
  rw [numTrees_eq_natCast]
  exact ENNReal.natCast_ne_top _

private theorem catalan_succ_le_four_mul (n : ℕ) : catalan (n + 1) ≤ 4 * catalan n := by
  have h1 := Nat.succ_mul_centralBinom_succ n
  rw [show Nat.centralBinom (n + 1) = (n + 1 + 1) * catalan (n + 1) from
      (succ_mul_catalan_eq_centralBinom (n + 1)).symm,
    show Nat.centralBinom n = (n + 1) * catalan n from
      (succ_mul_catalan_eq_centralBinom n).symm] at h1
  have hcancel : (n + 2) * catalan (n + 1) = 2 * (2 * n + 1) * catalan n := by
    have h1' : (n + 1) * ((n + 2) * catalan (n + 1)) =
        (n + 1) * (2 * (2 * n + 1) * catalan n) := by
      calc
        (n + 1) * ((n + 2) * catalan (n + 1))
            = (n + 1) * ((n + 1 + 1) * catalan (n + 1)) := by norm_num
        _ = (n + 1) * (2 * (2 * n + 1) * catalan n) := by
              rw [h1]
              ring_nf
    exact Nat.mul_left_cancel (Nat.succ_pos n) h1'
  have hle : (n + 2) * catalan (n + 1) ≤ (n + 2) * (4 * catalan n) := by
    rw [hcancel]
    calc
      2 * (2 * n + 1) * catalan n ≤ 4 * (n + 2) * catalan n :=
        Nat.mul_le_mul_right (catalan n) (by omega)
      _ = (n + 2) * (4 * catalan n) := by ring
  exact (Nat.mul_le_mul_left_iff (Nat.succ_pos (n + 1))).1 hle

open scoped Classical in
private noncomputable def posTrees (n : ℕ) : Finset {T : IncrementTree // T.numNodes = n} :=
  Finset.univ.filter (fun T => T.1.AllPos 1)

open scoped Classical in
private theorem tsum_pos_eq_sum (n : ℕ) (F : IncrementTree → ℝ≥0∞) :
    ∑' T : IncrementTree, (if T.numNodes = n ∧ T.AllPos 1 then F T else 0) =
      ∑ T ∈ posTrees n, F T.1 := by
  classical
  have hfun : ∀ T : IncrementTree,
      (if T.numNodes = n ∧ T.AllPos 1 then F T else 0) =
        (if T.numNodes = n then (if T.AllPos 1 then F T else 0) else 0) := by
    intro T
    by_cases h : T.numNodes = n <;> by_cases hpos : T.AllPos 1 <;> simp [h, hpos]
  simp_rw [hfun]
  rw [tsum_numNodes_eq_card, ← Finset.sum_filter]
  unfold posTrees
  apply Finset.sum_congr rfl
  intro T _
  simp

private noncomputable def posCount (n : ℕ) : ℝ≥0∞ :=
  ∑' T : IncrementTree, if T.numNodes = n ∧ T.AllPos 1 then 1 else 0

private theorem posCount_eq_card (n : ℕ) :
    posCount n = ((posTrees n).card : ℝ≥0∞) := by
  classical
  unfold posCount
  rw [tsum_pos_eq_sum n (fun _ => (1 : ℝ≥0∞))]
  simp [Finset.sum_const]

private theorem posCount_ne_top (n : ℕ) : posCount n ≠ ∞ := by
  rw [posCount_eq_card]
  exact ENNReal.natCast_ne_top _

private noncomputable def posSum (n : ℕ) (F : IncrementTree → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' T : IncrementTree, if T.numNodes = n ∧ T.AllPos 1 then
    F T / (T.minCorners : ℝ≥0∞) else 0

open scoped Classical in
private theorem rerootedMean_eq_Q (n : ℕ) (F : IncrementTree → ℝ≥0∞) :
    rerootedMean n F = ((2 * n : ℕ) : ℝ≥0∞) * posSum n F / numTrees n := by
  classical
  unfold rerootedMean numTrees
  set S : ℝ≥0∞ := ∑' T : IncrementTree, if T.numNodes = n then
    (T.minCorners : ℝ≥0∞)⁻¹ *
      ∑ k ∈ (Finset.range (2 * n)).filter T.IsMinCorner, F (shift^[k] T) else 0 with hS
  have hL : (∑' T : IncrementTree,
      (if T.numNodes = n then
        ∑ k ∈ (Finset.range (2 * n)).filter T.IsMinCorner,
          F (shift^[k] T) / ((shift^[k] T).minCorners : ℝ≥0∞) else 0)) = S := by
    apply tsum_congr
    intro T
    by_cases hTn : T.numNodes = n
    · simp only [hTn, ite_true]
      have hterm : ∀ k ∈ (Finset.range (2 * n)).filter T.IsMinCorner,
          F (shift^[k] T) / ((shift^[k] T).minCorners : ℝ≥0∞) =
            F (shift^[k] T) / (T.minCorners : ℝ≥0∞) := by
        intro k _; rw [minCorners_iterate_shift T k]
      rw [Finset.sum_congr rfl hterm, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [ENNReal.div_eq_inv_mul]
    · simp [hTn]
  have htsum := tsum_sum_isMinCorner_eq n (fun T => F T / (T.minCorners : ℝ≥0∞))
  have hnum : S = ((2 * n : ℕ) : ℝ≥0∞) * posSum n F := by
    rw [← hL, htsum]
    unfold posSum
    rw [Nat.cast_mul]
    norm_num
  rw [hnum]

open scoped Classical in
private theorem Q_M_eq_P (n : ℕ) (hn : 1 ≤ n) :
    posSum n (fun T => (T.minCorners : ℝ≥0∞)) = posCount n := by
  classical
  unfold posSum posCount
  apply tsum_congr
  intro T
  by_cases h : T.numNodes = n ∧ T.AllPos 1
  · rw [ite_eq_left h, ite_eq_left h]
    have hM : 1 ≤ T.minCorners := one_le_minCorners T (by omega)
    have hM0 : (T.minCorners : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt (by omega : 0 < T.minCorners))
    have hMtop : (T.minCorners : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
    exact ENNReal.div_self hM0 hMtop
  · rw [ite_eq_right h, ite_eq_right h]

open scoped Classical in
private theorem sum_minCorners_eq (n : ℕ) :
    (∑' T : IncrementTree, if T.numNodes = n then (T.minCorners : ℝ≥0∞) else 0) =
      ((2 * n : ℕ) : ℝ≥0∞) * posCount n := by
  classical
  have h := tsum_sum_isMinCorner_eq n (fun _ => (1 : ℝ≥0∞))
  have hL : (∑' T : IncrementTree, if T.numNodes = n then
      ∑ k ∈ (Finset.range (2 * n)).filter T.IsMinCorner, (1 : ℝ≥0∞) else 0) =
      ∑' T : IncrementTree, if T.numNodes = n then (T.minCorners : ℝ≥0∞) else 0 := by
    apply tsum_congr
    intro T
    by_cases hTn : T.numNodes = n
    · simp only [hTn, ite_true]
      have hsum : (∑ k ∈ (Finset.range (2 * n)).filter T.IsMinCorner, (1 : ℝ≥0∞)) =
          (T.minCorners : ℝ≥0∞) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        have hcard : ((Finset.range (2 * n)).filter T.IsMinCorner).card = T.minCorners := by
          rw [minCorners, hTn]
        norm_num [hcard]
      rw [hsum]
    · simp [hTn]
  rw [← hL, h]
  simp [posCount, Nat.cast_mul]

open scoped Classical in
private theorem numTrees_le_sum_minCorners (n : ℕ) (hn : 1 ≤ n) :
    numTrees n ≤
      ∑' T : IncrementTree, (if T.numNodes = n then (T.minCorners : ℝ≥0∞) else 0) := by
  classical
  rw [tsum_numNodes_eq_card, numTrees_eq_card]
  have hcard : (∑ _T : {T : IncrementTree // T.numNodes = n}, (1 : ℝ≥0∞)) =
      (Nat.card {T : IncrementTree // T.numNodes = n} : ℝ≥0∞) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, ← Nat.card_eq_fintype_card]
  rw [← hcard]
  apply Finset.sum_le_sum
  intro T _
  have hM : 1 ≤ T.1.minCorners := one_le_minCorners T.1 (by rw [T.2]; exact hn)
  exact_mod_cast hM

open scoped Classical in
private theorem rerootedMean_minCorners_ge_one (n : ℕ) (hn : 1 ≤ n) :
    1 ≤ rerootedMean n (fun T => (T.minCorners : ℝ≥0∞)) := by
  classical
  have hm : rerootedMean n (fun T => (T.minCorners : ℝ≥0∞)) =
      ((2 * n : ℕ) : ℝ≥0∞) * posCount n / numTrees n := by
    rw [rerootedMean_eq_Q, Q_M_eq_P n hn]
  have hsum : ((2 * n : ℕ) : ℝ≥0∞) * posCount n =
      ∑' T : IncrementTree, (if T.numNodes = n then (T.minCorners : ℝ≥0∞) else 0) :=
    (sum_minCorners_eq n).symm
  rw [hm, hsum]
  calc
    1 = numTrees n / numTrees n :=
        (ENNReal.div_self (numTrees_ne_zero n) (numTrees_ne_top n)).symm
    _ ≤ (∑' T : IncrementTree, if T.numNodes = n then (T.minCorners : ℝ≥0∞) else 0) /
          numTrees n := ENNReal.div_le_div_right (numTrees_le_sum_minCorners n hn) _

open scoped Classical in
private theorem posCount_ne_zero (n : ℕ) (hn : 1 ≤ n) : posCount n ≠ 0 := by
  classical
  intro hP
  have hm : rerootedMean n (fun T => (T.minCorners : ℝ≥0∞)) =
      ((2 * n : ℕ) : ℝ≥0∞) * posCount n / numTrees n := by
    rw [rerootedMean_eq_Q, Q_M_eq_P n hn]
  have hge := rerootedMean_minCorners_ge_one n hn
  rw [hm, hP] at hge
  simp at hge

open scoped Classical in
private theorem rerootedMean_minCorners_le_twelve (n : ℕ) (hn : 1 ≤ n) :
    rerootedMean n (fun T => (T.minCorners : ℝ≥0∞)) ≤ 12 := by
  classical
  have hm : rerootedMean n (fun T => (T.minCorners : ℝ≥0∞)) =
      (∑' T : IncrementTree, (if T.numNodes = n then (T.minCorners : ℝ≥0∞) else 0)) /
        numTrees n := by
    rw [rerootedMean_eq_Q, Q_M_eq_P n hn, ← sum_minCorners_eq n]
  rw [hm]
  have hb := tsum_choose_minCorners_le n 1
  have hb' : (∑' T : IncrementTree, (if T.numNodes = n then (T.minCorners : ℝ≥0∞) else 0))
      ≤ (3 : ℝ≥0∞) ^ (n + 1) * catalan (n + 1) := by
    simpa [Nat.choose_one_right] using hb
  calc
    (∑' T : IncrementTree, (if T.numNodes = n then (T.minCorners : ℝ≥0∞) else 0)) /
        numTrees n
        ≤ ((3 : ℝ≥0∞) ^ (n + 1) * catalan (n + 1)) / numTrees n :=
          ENNReal.div_le_div_right hb' _
    _ = ((3 : ℝ≥0∞) ^ n * (3 * catalan (n + 1))) / ((3 : ℝ≥0∞) ^ n * catalan n) := by
          rw [numTrees, pow_succ]
          congr 1
          rw [mul_assoc]
    _ = (3 * catalan (n + 1)) / catalan n := by
          have h3n0 : (3 : ℝ≥0∞) ^ n ≠ 0 := ENNReal.pow_ne_zero (by norm_num) n
          have h3ntop : (3 : ℝ≥0∞) ^ n ≠ ∞ := ENNReal.pow_ne_top (by norm_num)
          rw [ENNReal.mul_div_mul_left (3 * catalan (n + 1)) (catalan n) h3n0 h3ntop]
    _ ≤ (3 * (4 * catalan n)) / catalan n := by
          apply ENNReal.div_le_div_right
          have hle : (catalan (n + 1) : ℝ≥0∞) ≤ (4 : ℝ≥0∞) * catalan n := by
            exact_mod_cast catalan_succ_le_four_mul n
          exact mul_le_mul_right hle 3
    _ = 12 := by
          have hc0 : (catalan n : ℝ≥0∞) ≠ 0 := by
            exact_mod_cast (Nat.ne_of_gt (catalan_pos n))
          have hctop : (catalan n : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
          rw [show (3 : ℝ≥0∞) * (4 * catalan n) = 12 * catalan n by ring]
          rw [ENNReal.div_eq_inv_mul]
          calc
            (catalan n : ℝ≥0∞)⁻¹ * (12 * catalan n) =
                12 * ((catalan n : ℝ≥0∞)⁻¹ * catalan n) := by ring
            _ = 12 * 1 := by rw [ENNReal.inv_mul_cancel hc0 hctop]
            _ = 12 := mul_one 12

open scoped Classical in
private theorem rerootedMean_eq_m1_mul_Q_div_P (n : ℕ) (hn : 1 ≤ n) (F : IncrementTree → ℝ≥0∞) :
    rerootedMean n F = rerootedMean n (fun T => (T.minCorners : ℝ≥0∞)) *
      (posSum n F / posCount n) := by
  classical
  rw [rerootedMean_eq_Q, rerootedMean_eq_Q, Q_M_eq_P n hn]
  have hP0 : posCount n ≠ 0 := posCount_ne_zero n hn
  have hPtop : posCount n ≠ ∞ := posCount_ne_top n
  rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
  calc
    (numTrees n)⁻¹ * (((2 * n : ℕ) : ℝ≥0∞) * posSum n F)
        = ((2 * n : ℕ) : ℝ≥0∞) * (numTrees n)⁻¹ * posSum n F := by ring
    _ = ((2 * n : ℕ) : ℝ≥0∞) * (numTrees n)⁻¹ * posSum n F *
          (posCount n * (posCount n)⁻¹) := by
          rw [ENNReal.mul_inv_cancel hP0 hPtop, mul_one]
    _ = (numTrees n)⁻¹ * (((2 * n : ℕ) : ℝ≥0∞) * posCount n) *
          ((posCount n)⁻¹ * posSum n F) := by ring

open scoped Classical in
private theorem Q_le_posSum (n : ℕ) (hn : 1 ≤ n) (F : IncrementTree → ℝ≥0∞) :
    posSum n F ≤ ∑ T ∈ posTrees n, F T.1 := by
  classical
  unfold posSum
  rw [tsum_pos_eq_sum n (fun T => F T / (T.minCorners : ℝ≥0∞))]
  apply Finset.sum_le_sum
  intro T hT
  have hTnum : T.1.numNodes = n := T.2
  have hM : 1 ≤ T.1.minCorners := one_le_minCorners T.1 (by omega)
  have hM0 : (T.1.minCorners : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (by omega : 0 < T.1.minCorners))
  have hMtop : (T.1.minCorners : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have hinv : (T.1.minCorners : ℝ≥0∞)⁻¹ ≤ 1 :=
    ENNReal.inv_le_one.2 (by exact_mod_cast hM)
  calc
    F T.1 / (T.1.minCorners : ℝ≥0∞) = F T.1 * (T.1.minCorners : ℝ≥0∞)⁻¹ := by
      rw [ENNReal.div_eq_inv_mul, mul_comm]
    _ ≤ F T.1 * 1 := mul_le_mul_right hinv _
    _ = F T.1 := mul_one _

open scoped Classical in
private theorem positiveMean_eq_sum_div (n : ℕ) (F : IncrementTree → ℝ≥0∞) :
    positiveMean n F = (∑ T ∈ posTrees n, F T.1) / posCount n := by
  classical
  unfold positiveMean
  rw [tsum_pos_eq_sum n F]
  rfl

/-- **Rerooting at the minimum and positive trees.** For `n ≥ 1`, the mean of `F` over the trees
rerooted at a corner of least label is at most `12` times its mean over the positive trees. -/
theorem rerootedMean_le (n : ℕ) (hn : 1 ≤ n) (F : IncrementTree → ℝ≥0∞) :
    rerootedMean n F ≤ 12 * positiveMean n F := by
  classical
  have hQle := Q_le_posSum n hn F
  have hdiv : posSum n F / posCount n ≤ positiveMean n F := by
    rw [positiveMean_eq_sum_div n F]
    exact ENNReal.div_le_div_right hQle _
  calc
    rerootedMean n F
        = rerootedMean n (fun T => (T.minCorners : ℝ≥0∞)) *
            (posSum n F / posCount n) := rerootedMean_eq_m1_mul_Q_div_P n hn F
    _ ≤ rerootedMean n (fun T => (T.minCorners : ℝ≥0∞)) * positiveMean n F :=
          mul_le_mul_right hdiv _
    _ ≤ 12 * positiveMean n F :=
          mul_le_mul_left (rerootedMean_minCorners_le_twelve n hn) _

private theorem sq_eq_two_mul_choose_two_add (m : ℕ) :
    m ^ 2 = 2 * m.choose 2 + m := by
  have h := Nat.choose_succ_right_eq m 1
  rw [Nat.choose_one_right] at h
  have h2 : 2 * m.choose 2 = m * (m - 1) := by
    simpa [mul_comm] using h
  rw [h2, pow_two]
  cases m with
  | zero => simp
  | succ k =>
    simp only [Nat.succ_sub_one]
    ring

open scoped Classical in
private theorem sum_minCorners_sq_eq (n : ℕ) :
    (∑' T : IncrementTree, if T.numNodes = n then (T.minCorners : ℝ≥0∞) ^ 2 else 0) =
      2 * (∑' T : IncrementTree, if T.numNodes = n then
        ((T.minCorners.choose 2 : ℕ) : ℝ≥0∞) else 0) +
      ∑' T : IncrementTree, if T.numNodes = n then (T.minCorners : ℝ≥0∞) else 0 := by
  classical
  rw [tsum_numNodes_eq_card, tsum_numNodes_eq_card, tsum_numNodes_eq_card]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro T _
  have h := sq_eq_two_mul_choose_two_add T.1.minCorners
  have hcast : (T.1.minCorners : ℝ≥0∞) ^ 2 =
      2 * ((T.1.minCorners.choose 2 : ℕ) : ℝ≥0∞) + (T.1.minCorners : ℝ≥0∞) := by
    have h' : ((T.1.minCorners ^ 2 : ℕ) : ℝ≥0∞) =
        ((2 * T.1.minCorners.choose 2 + T.1.minCorners : ℕ) : ℝ≥0∞) := congrArg _ h
    simpa [Nat.cast_pow, Nat.cast_add, Nat.cast_mul] using h'
  exact hcast

open scoped Classical in
private theorem Q_M2_eq_posSum (n : ℕ) (hn : 1 ≤ n) :
    posSum n (fun T => (T.minCorners : ℝ≥0∞) ^ 2) =
      ∑ T ∈ posTrees n, (T.1.minCorners : ℝ≥0∞) := by
  classical
  unfold posSum
  rw [tsum_pos_eq_sum n (fun T => ((T.minCorners : ℝ≥0∞) ^ 2) / (T.minCorners : ℝ≥0∞))]
  apply Finset.sum_congr rfl
  intro T hT
  have hTnum : T.1.numNodes = n := T.2
  have hM : 1 ≤ T.1.minCorners := one_le_minCorners T.1 (by omega)
  have hM0 : (T.1.minCorners : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (by omega : 0 < T.1.minCorners))
  have hMtop : (T.1.minCorners : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  calc
    ((T.1.minCorners : ℝ≥0∞) ^ 2) / (T.1.minCorners : ℝ≥0∞)
        = (T.1.minCorners : ℝ≥0∞)⁻¹ * ((T.1.minCorners : ℝ≥0∞) * (T.1.minCorners : ℝ≥0∞)) := by
          rw [pow_two, ENNReal.div_eq_inv_mul]
    _ = (T.1.minCorners : ℝ≥0∞) * ((T.1.minCorners : ℝ≥0∞)⁻¹ * (T.1.minCorners : ℝ≥0∞)) := by
          ring
    _ = (T.1.minCorners : ℝ≥0∞) * 1 := by rw [ENNReal.inv_mul_cancel hM0 hMtop]
    _ = (T.1.minCorners : ℝ≥0∞) := mul_one _

open scoped Classical in
private theorem rerootedMean_minCorners_pow (n : ℕ) (hn : 1 ≤ n) (j : ℕ) :
    rerootedMean n (fun T => (T.minCorners : ℝ≥0∞) ^ j) =
      (∑' T : IncrementTree, if T.numNodes = n then (T.minCorners : ℝ≥0∞) ^ j else 0) /
        numTrees n := by
  classical
  unfold rerootedMean numTrees
  rw [tsum_numNodes_eq_card, tsum_numNodes_eq_card]
  congr 1
  apply Finset.sum_congr rfl
  intro T _
  have hM : 1 ≤ T.1.minCorners := one_le_minCorners T.1 (by omega)
  have hM0 : (T.1.minCorners : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (by omega : 0 < T.1.minCorners))
  have hMtop : (T.1.minCorners : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have hsum : (∑ k ∈ (Finset.range (2 * n)).filter T.1.IsMinCorner,
      (((shift^[k] T.1).minCorners : ℝ≥0∞) ^ j)) =
      (T.1.minCorners : ℝ≥0∞) ^ j * (T.1.minCorners : ℝ≥0∞) := by
    have hterm : ∀ k ∈ (Finset.range (2 * n)).filter T.1.IsMinCorner,
        (((shift^[k] T.1).minCorners : ℝ≥0∞) ^ j) = (T.1.minCorners : ℝ≥0∞) ^ j := by
      intro k _
      rw [minCorners_iterate_shift T.1 k]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.range (2 * n)).filter T.1.IsMinCorner).card = T.1.minCorners := by
      rw [minCorners, T.2]
    rw [hcard, mul_comm]
  rw [hsum]
  calc
    (T.1.minCorners : ℝ≥0∞)⁻¹ *
        ((T.1.minCorners : ℝ≥0∞) ^ j * (T.1.minCorners : ℝ≥0∞))
        = (T.1.minCorners : ℝ≥0∞) ^ j *
            ((T.1.minCorners : ℝ≥0∞)⁻¹ * (T.1.minCorners : ℝ≥0∞)) := by ring
    _ = (T.1.minCorners : ℝ≥0∞) ^ j * 1 := by rw [ENNReal.inv_mul_cancel hM0 hMtop]
    _ = (T.1.minCorners : ℝ≥0∞) ^ j := mul_one _

open scoped Classical in
private theorem choose_two_div_numTrees_le_144 (n : ℕ) :
    (∑' T : IncrementTree, if T.numNodes = n then
      ((T.minCorners.choose 2 : ℕ) : ℝ≥0∞) else 0) / numTrees n ≤ 144 := by
  classical
  have hb := tsum_choose_minCorners_le n 2
  calc
    (∑' T : IncrementTree, if T.numNodes = n then
        ((T.minCorners.choose 2 : ℕ) : ℝ≥0∞) else 0) / numTrees n
        ≤ ((3 : ℝ≥0∞) ^ (n + 2) * catalan (n + 2)) / numTrees n :=
          ENNReal.div_le_div_right hb _
    _ = ((3 : ℝ≥0∞) ^ n * (9 * catalan (n + 2))) / ((3 : ℝ≥0∞) ^ n * catalan n) := by
          rw [numTrees, show n + 2 = n + 1 + 1 by omega, pow_succ, pow_succ]
          congr 1
          ring
    _ = (9 * catalan (n + 2)) / catalan n := by
          have h3n0 : (3 : ℝ≥0∞) ^ n ≠ 0 := ENNReal.pow_ne_zero (by norm_num) n
          have h3ntop : (3 : ℝ≥0∞) ^ n ≠ ∞ := ENNReal.pow_ne_top (by norm_num)
          rw [ENNReal.mul_div_mul_left (9 * catalan (n + 2)) (catalan n) h3n0 h3ntop]
    _ ≤ (9 * (16 * catalan n)) / catalan n := by
          apply ENNReal.div_le_div_right
          have h16 : (catalan (n + 2) : ℝ≥0∞) ≤ 16 * catalan n := by
            have h1 : (catalan (n + 2) : ℝ≥0∞) ≤ (4 : ℝ≥0∞) * catalan (n + 1) := by
              exact_mod_cast catalan_succ_le_four_mul (n + 1)
            have h2 : (catalan (n + 1) : ℝ≥0∞) ≤ (4 : ℝ≥0∞) * catalan n := by
              exact_mod_cast catalan_succ_le_four_mul n
            calc
              (catalan (n + 2) : ℝ≥0∞) ≤ 4 * catalan (n + 1) := h1
              _ ≤ 4 * (4 * catalan n) := mul_le_mul_right h2 4
              _ = 16 * catalan n := by ring
          exact mul_le_mul_right h16 9
    _ = 144 := by
          have hc0 : (catalan n : ℝ≥0∞) ≠ 0 := by
            exact_mod_cast (Nat.ne_of_gt (catalan_pos n))
          have hctop : (catalan n : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
          rw [show (9 : ℝ≥0∞) * (16 * catalan n) = 144 * catalan n by ring]
          rw [ENNReal.div_eq_inv_mul]
          calc
            (catalan n : ℝ≥0∞)⁻¹ * (144 * catalan n) =
                144 * ((catalan n : ℝ≥0∞)⁻¹ * catalan n) := by ring
            _ = 144 * 1 := by rw [ENNReal.inv_mul_cancel hc0 hctop]
            _ = 144 := mul_one 144

open scoped Classical in
private theorem holder_positive (n : ℕ) (hn : 1 ≤ n) (F : IncrementTree → ℝ≥0∞) :
    (∑ T ∈ posTrees n, F T.1) ≤
      (∑ T ∈ posTrees n, (F T.1) ^ 2 / (T.1.minCorners : ℝ≥0∞)) ^ (1 / 2 : ℝ) *
      (∑ T ∈ posTrees n, (T.1.minCorners : ℝ≥0∞)) ^ (1 / 2 : ℝ) := by
  classical
  let f : {T : IncrementTree // T.numNodes = n} → ℝ≥0∞ :=
    fun T => F T.1 / ((T.1.minCorners : ℝ≥0∞) ^ (1 / 2 : ℝ))
  let g : {T : IncrementTree // T.numNodes = n} → ℝ≥0∞ :=
    fun T => (T.1.minCorners : ℝ≥0∞) ^ (1 / 2 : ℝ)
  have hpq : Real.HolderConjugate (2 : ℝ) (2 : ℝ) :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hholder := ENNReal.inner_le_Lp_mul_Lq (posTrees n) f g hpq
  have hfg : ∀ T ∈ posTrees n, f T * g T = F T.1 := by
    intro T _
    have hM : 1 ≤ T.1.minCorners := one_le_minCorners T.1 (by rw [T.2]; exact hn)
    have hM0 : (T.1.minCorners : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt (by omega : 0 < T.1.minCorners))
    have hMtop : (T.1.minCorners : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
    have hpow0 : (T.1.minCorners : ℝ≥0∞) ^ (1 / 2 : ℝ) ≠ 0 := by
      intro h
      exact hM0 ((ENNReal.rpow_eq_zero_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).1 h)
    have hpowtop : (T.1.minCorners : ℝ≥0∞) ^ (1 / 2 : ℝ) ≠ ∞ :=
      ENNReal.rpow_ne_top_of_ne_zero hM0 hMtop
    dsimp [f, g]
    exact ENNReal.div_mul_cancel hpow0 hpowtop
  have hf2 : ∀ T ∈ posTrees n, f T ^ (2 : ℝ) =
      (F T.1) ^ 2 / (T.1.minCorners : ℝ≥0∞) := by
    intro T _
    have hMtop : (T.1.minCorners : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
    dsimp [f]
    rw [ENNReal.div_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
    have hpow : ((T.1.minCorners : ℝ≥0∞) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) =
        (T.1.minCorners : ℝ≥0∞) := by
      rw [← ENNReal.rpow_mul]
      have hhalf : (1 / 2 : ℝ) * 2 = 1 := by norm_num
      rw [hhalf, ENNReal.rpow_one]
    rw [hpow]
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
  have hg2 : ∀ T ∈ posTrees n, g T ^ (2 : ℝ) =
      (T.1.minCorners : ℝ≥0∞) := by
    intro T _
    dsimp [g]
    rw [← ENNReal.rpow_mul]
    have hhalf : (1 / 2 : ℝ) * 2 = 1 := by norm_num
    rw [hhalf, ENNReal.rpow_one]
  calc
    (∑ T ∈ posTrees n, F T.1)
        = ∑ T ∈ posTrees n, f T * g T := by
          apply Finset.sum_congr rfl
          intro T hT
          rw [hfg T hT]
    _ ≤ (∑ T ∈ posTrees n, f T ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
          (∑ T ∈ posTrees n, g T ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := hholder
    _ = (∑ T ∈ posTrees n, (F T.1) ^ 2 / (T.1.minCorners : ℝ≥0∞)) ^ (1 / 2 : ℝ) *
          (∑ T ∈ posTrees n, (T.1.minCorners : ℝ≥0∞)) ^ (1 / 2 : ℝ) := by
          congr 1
          · congr 1
            apply Finset.sum_congr rfl
            intro T hT
            rw [hf2 T hT]
          · congr 1
            apply Finset.sum_congr rfl
            intro T hT
            rw [hg2 T hT]

/-- **Positive trees and rerooting at the minimum.** For `n ≥ 1`, the mean of `F` over the
positive trees is at most `17` times the square root of the mean of `F ^ 2` over the trees
rerooted at a corner of least label. -/
theorem positiveMean_le (n : ℕ) (hn : 1 ≤ n) (F : IncrementTree → ℝ≥0∞) :
    positiveMean n F ≤ 17 * rerootedMean n (fun T => F T ^ 2) ^ (1 / 2 : ℝ) := by
  classical
  set M : IncrementTree → ℝ≥0∞ := fun T => (T.minCorners : ℝ≥0∞) with hM
  set m1 : ℝ≥0∞ := rerootedMean n M with hm1def
  set m2 : ℝ≥0∞ := rerootedMean n (fun T => M T ^ 2) with hm2def
  set P : ℝ≥0∞ := posCount n with hPdef
  set N : ℝ≥0∞ := numTrees n with hNdef
  set S1 : ℝ≥0∞ := ∑' T : IncrementTree, if T.numNodes = n then M T else 0 with hS1def
  set S2 : ℝ≥0∞ := ∑' T : IncrementTree, if T.numNodes = n then M T ^ 2 else 0 with hS2def
  set X : ℝ≥0∞ := ∑' T : IncrementTree, if T.numNodes = n then
    ((T.minCorners.choose 2 : ℕ) : ℝ≥0∞) else 0 with hXdef
  have hP0 : P ≠ 0 := by rw [hPdef]; exact posCount_ne_zero n hn
  have hPtop : P ≠ ∞ := by rw [hPdef]; exact posCount_ne_top n
  have hN0 : N ≠ 0 := by rw [hNdef]; exact numTrees_ne_zero n
  have hNtop : N ≠ ∞ := by rw [hNdef]; exact numTrees_ne_top n
  have hm1_ge : 1 ≤ m1 := by rw [hm1def]; exact rerootedMean_minCorners_ge_one n hn
  have hm1_le : m1 ≤ 12 := by rw [hm1def]; exact rerootedMean_minCorners_le_twelve n hn
  have hm1_0 : m1 ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hm1_ge)
  have hm1_top : m1 ≠ ∞ := ne_top_of_le_ne_top (by norm_num : (12 : ℝ≥0∞) ≠ ∞) hm1_le
  have h2n0 : ((2 * n : ℕ) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (by omega : 0 < 2 * n))
  have h2ntop : ((2 * n : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  set c : ℝ≥0∞ := N / ((2 * n : ℕ) : ℝ≥0∞) with hcdef
  have hcpos : 0 < c := by
    rw [hcdef]
    exact ENNReal.div_pos hN0 h2ntop
  have hc0 : c ≠ 0 := ne_of_gt hcpos
  have hctop : c ≠ ∞ := by
    rw [hcdef]
    exact ENNReal.div_ne_top hNtop h2n0
  have hc2n : c * (((2 * n : ℕ) : ℝ≥0∞) / N) = 1 := by
    rw [hcdef, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
    calc
      ((2 * n : ℕ) : ℝ≥0∞)⁻¹ * N * (N⁻¹ * ((2 * n : ℕ) : ℝ≥0∞))
          = (N * N⁻¹) * (((2 * n : ℕ) : ℝ≥0∞)⁻¹ * ((2 * n : ℕ) : ℝ≥0∞)) := by ring
      _ = 1 * 1 := by rw [ENNReal.mul_inv_cancel hN0 hNtop, ENNReal.inv_mul_cancel h2n0 h2ntop]
      _ = 1 := mul_one 1
  have hm1 : m1 = S1 / N := by
    rw [hm1def, hS1def, hNdef, hM]
    simpa only [pow_one] using rerootedMean_minCorners_pow n hn 1
  have hm2 : m2 = S2 / N := by
    rw [hm2def, hS2def, hNdef]
    simpa [hM] using rerootedMean_minCorners_pow n hn 2
  have hS1_eq : S1 = ((2 * n : ℕ) : ℝ≥0∞) * P := by
    rw [hS1def, hPdef]
    simpa [hM] using sum_minCorners_eq n
  have hS2_eq : S2 = 2 * X + S1 := by
    rw [hS2def, hXdef, hS1def]
    simpa [hM] using sum_minCorners_sq_eq n
  have hm1_mul : m1 = (((2 * n : ℕ) : ℝ≥0∞) / N) * P := by
    rw [hm1, hS1_eq, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
    ring
  have hP_eq : P = c * m1 := by
    calc
      P = 1 * P := (one_mul P).symm
      _ = (c * (((2 * n : ℕ) : ℝ≥0∞) / N)) * P := by rw [hc2n]
      _ = c * ((((2 * n : ℕ) : ℝ≥0∞) / N) * P) := by ring
      _ = c * m1 := by rw [← hm1_mul]
  have hQ_eq : posSum n (fun T => F T ^ 2) = c * rerootedMean n (fun T => F T ^ 2) := by
    rw [rerootedMean_eq_Q]
    have hrearr : ((2 * n : ℕ) : ℝ≥0∞) * posSum n (fun T => F T ^ 2) / N =
        (((2 * n : ℕ) : ℝ≥0∞) / N) * posSum n (fun T => F T ^ 2) := by
      rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
      ring
    rw [hrearr, ← mul_assoc, hc2n, one_mul]
  have hR_eq : (∑ T ∈ posTrees n, M T.1) = c * m2 := by
    rw [hM, hm2def]
    rw [← Q_M2_eq_posSum n hn]
    rw [rerootedMean_eq_Q]
    have hrearr : ((2 * n : ℕ) : ℝ≥0∞) * posSum n (fun T => (T.minCorners : ℝ≥0∞) ^ 2) / N =
        (((2 * n : ℕ) : ℝ≥0∞) / N) * posSum n (fun T => (T.minCorners : ℝ≥0∞) ^ 2) := by
      rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
      ring
    rw [hrearr, ← mul_assoc, hc2n, one_mul]
  have hm2_eq2 : m2 = 2 * (X / N) + m1 := by
    rw [hm2, hS2_eq, hm1, hS1_eq]
    rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
    ring
  have hX_le : X / N ≤ 144 := by
    rw [hXdef, hNdef]
    exact choose_two_div_numTrees_le_144 n
  have hm2_le : m2 ≤ 288 + m1 := by
    calc
      m2 = 2 * (X / N) + m1 := hm2_eq2
      _ ≤ 2 * 144 + m1 := by
            gcongr
      _ = 288 + m1 := by norm_num
  have hm2_div : m2 / m1 ^ 2 ≤ 289 := by
    have hmul_inv : m1 * (m1 ^ 2)⁻¹ = m1⁻¹ := by
      rw [pow_two, ENNReal.mul_inv (Or.inl hm1_0) (Or.inl hm1_top)]
      rw [← mul_assoc, ENNReal.mul_inv_cancel hm1_0 hm1_top, one_mul]
    have hm1_inv_le : m1⁻¹ ≤ 1 := ENNReal.inv_le_one.2 hm1_ge
    have hm1sq_inv_le : (m1 ^ 2)⁻¹ ≤ 1 := by
      rw [ENNReal.inv_le_one]
      calc
        1 ≤ m1 := hm1_ge
        _ = m1 ^ 1 := (pow_one m1).symm
        _ ≤ m1 ^ 2 := by
              exact pow_le_pow_right₀ hm1_ge (by norm_num : (1 : ℕ) ≤ 2)
    calc
      m2 / m1 ^ 2 ≤ (288 + m1) / m1 ^ 2 := ENNReal.div_le_div_right hm2_le _
      _ = 288 * (m1 ^ 2)⁻¹ + m1⁻¹ := by
            rw [ENNReal.div_eq_inv_mul]
            calc
              (m1 ^ 2)⁻¹ * (288 + m1) = (m1 ^ 2)⁻¹ * 288 + (m1 ^ 2)⁻¹ * m1 := by ring
              _ = 288 * (m1 ^ 2)⁻¹ + m1 * (m1 ^ 2)⁻¹ := by ring
              _ = 288 * (m1 ^ 2)⁻¹ + m1⁻¹ := by rw [hmul_inv]
      _ ≤ 288 * 1 + 1 := by
            gcongr
      _ = 289 := by norm_num
  have hholder := holder_positive n hn F
  have hQf2 : posSum n (fun T => F T ^ 2) =
      ∑ T ∈ posTrees n, (F T.1) ^ 2 / (T.1.minCorners : ℝ≥0∞) := by
    unfold posSum
    rw [tsum_pos_eq_sum n (fun T => (F T) ^ 2 / (T.minCorners : ℝ≥0∞))]
  have hS_le : (∑ T ∈ posTrees n, F T.1) ≤
      (posSum n (fun T => F T ^ 2)) ^ (1 / 2 : ℝ) *
        (∑ T ∈ posTrees n, M T.1) ^ (1 / 2 : ℝ) := by
    rw [hQf2]
    simpa [hM] using hholder
  have hS_le' : (∑ T ∈ posTrees n, F T.1) ≤
      (c * rerootedMean n (fun T => F T ^ 2)) ^ (1 / 2 : ℝ) * (c * m2) ^ (1 / 2 : ℝ) := by
    calc
      (∑ T ∈ posTrees n, F T.1)
          ≤ (posSum n (fun T => F T ^ 2)) ^ (1 / 2 : ℝ) *
              (∑ T ∈ posTrees n, M T.1) ^ (1 / 2 : ℝ) := hS_le
      _ = (c * rerootedMean n (fun T => F T ^ 2)) ^ (1 / 2 : ℝ) *
              (c * m2) ^ (1 / 2 : ℝ) := by rw [hQ_eq, hR_eq]
  have hpos_le : positiveMean n F ≤
      ((c * rerootedMean n (fun T => F T ^ 2)) ^ (1 / 2 : ℝ) *
        (c * m2) ^ (1 / 2 : ℝ)) / (c * m1) := by
    rw [positiveMean_eq_sum_div n F]
    have hP' : posCount n = c * m1 := by rw [← hPdef]; exact hP_eq
    rw [hP']
    exact ENNReal.div_le_div_right hS_le' _
  have hpow_c : c ^ (1 / 2 : ℝ) * c ^ (1 / 2 : ℝ) = c := by
    rw [← ENNReal.rpow_add (1 / 2) (1 / 2) hc0 hctop]
    norm_num
  calc
    positiveMean n F
        ≤ ((c * rerootedMean n (fun T => F T ^ 2)) ^ (1 / 2 : ℝ) *
            (c * m2) ^ (1 / 2 : ℝ)) / (c * m1) := hpos_le
    _ = (c * (rerootedMean n (fun T => F T ^ 2) ^ (1 / 2 : ℝ) * m2 ^ (1 / 2 : ℝ))) /
          (c * m1) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
            ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          congr 1
          calc
            (c ^ (1 / 2 : ℝ) * rerootedMean n (fun T => F T ^ 2) ^ (1 / 2 : ℝ)) *
                (c ^ (1 / 2 : ℝ) * m2 ^ (1 / 2 : ℝ))
                = (c ^ (1 / 2 : ℝ) * c ^ (1 / 2 : ℝ)) *
                    (rerootedMean n (fun T => F T ^ 2) ^ (1 / 2 : ℝ) * m2 ^ (1 / 2 : ℝ)) := by
                  ring
            _ = c * (rerootedMean n (fun T => F T ^ 2) ^ (1 / 2 : ℝ) * m2 ^ (1 / 2 : ℝ)) := by
                  rw [hpow_c]
    _ = (rerootedMean n (fun T => F T ^ 2) ^ (1 / 2 : ℝ) * m2 ^ (1 / 2 : ℝ)) / m1 := by
          rw [ENNReal.mul_div_mul_left _ _ hc0 hctop]
    _ = rerootedMean n (fun T => F T ^ 2) ^ (1 / 2 : ℝ) * (m2 ^ (1 / 2 : ℝ) / m1) := by
          rw [mul_div_assoc]
    _ = rerootedMean n (fun T => F T ^ 2) ^ (1 / 2 : ℝ) * (m2 / m1 ^ 2) ^ (1 / 2 : ℝ) := by
          congr 1
          rw [ENNReal.div_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          have hsq : (m1 ^ 2) ^ (1 / 2 : ℝ) = m1 := by
            rw [← ENNReal.rpow_natCast m1 2, ← ENNReal.rpow_mul]
            have hhalf : ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
            rw [hhalf, ENNReal.rpow_one]
          rw [hsq]
    _ ≤ rerootedMean n (fun T => F T ^ 2) ^ (1 / 2 : ℝ) * 17 := by
          have h := ENNReal.rpow_le_rpow hm2_div (by norm_num : (0 : ℝ) ≤ 1 / 2)
          have h17 : (289 : ℝ≥0∞) ^ (1 / 2 : ℝ) = 17 := by
            have h2 : (17 : ℝ≥0∞) ^ (2 : ℝ) = 289 := by
              rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
              norm_num
            calc
              (289 : ℝ≥0∞) ^ (1 / 2 : ℝ) = ((17 : ℝ≥0∞) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
                rw [h2]
              _ = (17 : ℝ≥0∞) ^ ((2 : ℝ) * (1 / 2)) := by rw [ENNReal.rpow_mul]
              _ = (17 : ℝ≥0∞) ^ (1 : ℝ) := by
                    rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num]
              _ = 17 := ENNReal.rpow_one 17
          rw [← h17]
          exact mul_le_mul_right h _
    _ = 17 * rerootedMean n (fun T => F T ^ 2) ^ (1 / 2 : ℝ) := by rw [mul_comm]

end IncrementTree

end BrownianMap

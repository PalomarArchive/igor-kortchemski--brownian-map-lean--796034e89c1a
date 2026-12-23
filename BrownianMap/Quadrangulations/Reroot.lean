/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Quadrangulations.FirstHit
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Order.Interval.Set.UnorderedInterval
public import Mathlib.Data.List.GetD

/-!
# Rerooting a labelled plane tree along its contour

We move the root of a finite plane tree with increments by one corner along its contour, and record
the effect on its contour labels, contour heights, weights and uniform measure. We also count the
corners attaining the least label.
-/

@[expose] public section

open scoped ENNReal

namespace BrownianMap.IncrementTree

/-- The tree with its root moved by one corner along the contour: the new root is the first child
of the old one, which becomes its last child. -/
def shift : IncrementTree → IncrementTree
  | .nil => .nil
  | .node ε t s => join t (.node (-ε) s .nil)

/-- The heights read along the contour, corner by corner, when the root has height `h`. -/
def contourHeights : IncrementTree → ℕ → List ℕ
  | .nil, h => [h]
  | .node _ t s, h => h :: (contourHeights t (h + 1) ++ contourHeights s h)

/-- The number of corners of a tree with `n` edges is `2 n + 1`. -/
theorem length_contourHeights (T : IncrementTree) (h : ℕ) :
    (T.contourHeights h).length = 2 * T.numNodes + 1 := by
  induction T generalizing h with
  | nil => simp [contourHeights]
  | node ε t s iht ihs =>
    rw [contourHeights]
    simp only [List.length_cons, List.length_append, iht, ihs, BinaryTree.numNodes]
    omega

/-- Joining with `nil` on the right leaves a tree unchanged. -/
private theorem join_nil (T : IncrementTree) : join T .nil = T := by
  induction T with
  | nil => rfl
  | node ε t s iht ihs => simp [join, ihs]

/-- The operation `join` is associative. -/
private theorem join_assoc (P Q R : IncrementTree) :
    join (join P Q) R = join P (join Q R) := by
  induction P with
  | nil => rfl
  | node ε t s iht ihs =>
    simp only [join]
    rw [ihs]

/-- Rerooting preserves the number of edges of a tree. -/
theorem numNodes_shift (T : IncrementTree) : T.shift.numNodes = T.numNodes := by
  cases T with
  | nil => rfl
  | node ε t s =>
    simp only [shift, numNodes_join, BinaryTree.numNodes]
    omega

/-- Rerooting preserves the weight of a tree. -/
theorem weight_shift (T : IncrementTree) : T.shift.weight = T.weight := by
  rw [weight, weight, numNodes_shift]

/-- Iterating `numNodes_shift`. -/
private theorem numNodes_iterate_shift (T : IncrementTree) (k : ℕ) :
    (shift^[k] T).numNodes = T.numNodes := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', numNodes_shift, ih]

/-- When the root has moved around the first children, they are the last ones. -/
theorem iterate_shift_join (P Q : IncrementTree) :
    shift^[2 * P.numNodes] (join P Q) = join Q P := by
  induction P generalizing Q with
  | nil => rw [show join .nil Q = Q from rfl, join_nil]; rfl
  | node ε t s iht ihs =>
    have htot : 2 * (BinaryTree.node ε t s).numNodes =
        2 * s.numNodes + (1 + (2 * t.numNodes + 1)) := by
      simp only [BinaryTree.numNodes]
      omega
    set X : IncrementTree := BinaryTree.node (-ε) (join s Q) .nil
    have h1 : shift (join (BinaryTree.node ε t s) Q) = join t X := by
      simp only [join, shift, X]
    have h3 : shift (join X t) =
        join (join s Q) (BinaryTree.node ε t .nil) := by
      simp only [join, shift, X, neg_neg]
    have h4 : shift^[2 * s.numNodes]
        (join (join s Q) (BinaryTree.node ε t .nil)) =
        join (join Q (BinaryTree.node ε t .nil)) s := by
      rw [join_assoc]
      exact ihs (join Q (BinaryTree.node ε t .nil))
    calc
      shift^[2 * (BinaryTree.node ε t s).numNodes] (join (BinaryTree.node ε t s) Q)
          = shift^[2 * s.numNodes + (1 + (2 * t.numNodes + 1))]
              (join (BinaryTree.node ε t s) Q) := by rw [htot]
      _ = shift^[2 * s.numNodes] (shift^[1 + (2 * t.numNodes + 1)]
              (join (BinaryTree.node ε t s) Q)) := by
            rw [Function.iterate_add_apply]
      _ = shift^[2 * s.numNodes] (shift (shift^[2 * t.numNodes + 1]
              (join (BinaryTree.node ε t s) Q))) := by
            rw [Function.iterate_add_apply, Function.iterate_one]
      _ = shift^[2 * s.numNodes] (shift (shift^[2 * t.numNodes]
              (shift (join (BinaryTree.node ε t s) Q)))) := by
            rw [Function.iterate_add_apply, Function.iterate_one]
      _ = shift^[2 * s.numNodes] (shift (shift^[2 * t.numNodes]
              (join t X))) := by rw [h1]
      _ = shift^[2 * s.numNodes] (shift (join X t)) := by rw [iht X]
      _ = shift^[2 * s.numNodes]
              (join (join s Q) (BinaryTree.node ε t .nil)) := by rw [h3]
      _ = join (join Q (BinaryTree.node ε t .nil)) s := h4
      _ = join Q (BinaryTree.node ε t s) := by
            rw [join_assoc]
            simp only [join]

/-- Moving the root around its full contour returns the tree. -/
theorem iterate_shift_two_mul_numNodes (T : IncrementTree) :
    shift^[2 * T.numNodes] T = T := by
  have h := iterate_shift_join T .nil
  simpa only [join, join_nil] using h

/-- The inverse of `shift`, defined by moving the root backwards by one corner. -/
private def shiftInv (T : IncrementTree) : IncrementTree :=
  if T = .nil then .nil else shift^[2 * T.numNodes - 1] T

/-- `shift` and `shiftInv` are mutual inverses. -/
private theorem shift_shiftInv (T : IncrementTree) : shift (shiftInv T) = T := by
  by_cases hT : T = .nil
  · subst hT
    rfl
  · have hn : 1 ≤ T.numNodes := by
      cases T with
      | nil => exact absurd rfl hT
      | node ε t s => simp
    have hsub : 2 * T.numNodes - 1 + 1 = 2 * T.numNodes := by omega
    have hiter : shift (shift^[2 * T.numNodes - 1] T) =
        shift^[2 * T.numNodes] T := by
      rw [← Function.iterate_succ_apply' shift (2 * T.numNodes - 1) T]
      congr 1
    simp only [shiftInv, hT, ite_false]
    rw [hiter, iterate_shift_two_mul_numNodes]

/-- `shiftInv` is a left inverse of `shift`. -/
private theorem shiftInv_shift (T : IncrementTree) : shiftInv (shift T) = T := by
  by_cases hT : T = .nil
  · subst hT
    rfl
  · have hn : 1 ≤ T.numNodes := by
      cases T with
      | nil => exact absurd rfl hT
      | node ε t s => simp
    have hne : shift T ≠ .nil := by
      intro h
      have h0 : (shift T).numNodes = 0 := by rw [h]; rfl
      rw [numNodes_shift] at h0
      omega
    have hiter : shift^[2 * (shift T).numNodes - 1] (shift T) =
        shift^[2 * T.numNodes] T := by
      rw [← Function.iterate_succ_apply shift (2 * (shift T).numNodes - 1) T]
      congr 1
      rw [numNodes_shift]
      omega
    simp only [shiftInv, hne, ite_false]
    rw [hiter, iterate_shift_two_mul_numNodes]

/-- Moving the root by one corner is a bijection of the set of increment trees. -/
theorem bijective_shift : Function.Bijective shift := by
  refine ⟨fun A B h => ?_, fun T => ⟨shiftInv T, shift_shiftInv T⟩⟩
  rw [← shiftInv_shift A, ← shiftInv_shift B, h]

/-- The contour of a tree is never empty. -/
private theorem contourLabels_ne_nil (T : IncrementTree) (x : ℤ) :
    T.contourLabels x ≠ [] := by
  cases T with
  | nil => simp [contourLabels]
  | node ε t s => simp [contourLabels]

/-- Removing the head of a nonempty list leaves the last element unchanged. -/
private theorem getLast?_cons_of_ne_nil {α : Type*} (a : α) {l : List α} (h : l ≠ []) :
    (a :: l).getLast? = l.getLast? := by
  cases l with
  | nil => exact absurd rfl h
  | cons b bs => rfl

/-- The last label of the contour of a tree is the label of its root. -/
private theorem getLast?_contourLabels (T : IncrementTree) (x : ℤ) :
    (T.contourLabels x).getLast? = some x := by
  induction T generalizing x with
  | nil => simp [contourLabels]
  | node ε t s iht ihs =>
    change (x :: (contourLabels t (x + ε) ++ contourLabels s x)).getLast? = some x
    have hs : contourLabels s x ≠ [] := contourLabels_ne_nil s x
    have htail : contourLabels t (x + ε) ++ contourLabels s x ≠ [] :=
      List.append_ne_nil_of_right_ne_nil _ hs
    rw [getLast?_cons_of_ne_nil x htail, List.getLast?_append]
    simp [ihs]

/-- The last label of the contour of a tree is the label of its root. -/
private theorem getLast_contourLabels (T : IncrementTree) (x : ℤ)
    (h : T.contourLabels x ≠ []) : (T.contourLabels x).getLast h = x := by
  have hx := getLast?_contourLabels T x
  rw [List.getLast?_eq_some_getLast h] at hx
  exact Option.some.inj hx

/-- Appending a root label after the contour without its last entry. -/
private theorem dropLast_contourLabels_cons (T : IncrementTree) (x : ℤ) (rest : List ℤ) :
    (T.contourLabels x).dropLast ++ (x :: rest) = T.contourLabels x ++ rest := by
  have hne : T.contourLabels x ≠ [] := contourLabels_ne_nil T x
  have hlast : (T.contourLabels x).getLast hne = x := getLast_contourLabels T x hne
  calc
    (T.contourLabels x).dropLast ++ (x :: rest)
        = (T.contourLabels x).dropLast ++ ([x] ++ rest) := rfl
    _ = ((T.contourLabels x).dropLast ++ [x]) ++ rest := by rw [List.append_assoc]
    _ = ((T.contourLabels x).dropLast ++ [(T.contourLabels x).getLast hne]) ++ rest := by
          rw [hlast]
    _ = T.contourLabels x ++ rest := by rw [List.dropLast_append_getLast hne]

/-- Translating the root label translates the contour labels. -/
private theorem contourLabels_add (T : IncrementTree) (x a : ℤ) :
    T.contourLabels (x + a) = (T.contourLabels x).map (· + a) := by
  induction T generalizing x with
  | nil => simp [contourLabels]
  | node ε t s iht ihs =>
    change (x + a) :: (contourLabels t (x + a + ε) ++ contourLabels s (x + a)) =
      ((x :: (contourLabels t (x + ε) ++ contourLabels s x)).map (· + a))
    have hxε : x + a + (ε : ℤ) = x + ε + a := by ring
    simp only [List.map_cons, List.map_append, hxε, iht, ihs]

/-- The first stored contour label is the root label. -/
private theorem getD_contourLabels_zero_self (T : IncrementTree) (x : ℤ) :
    (T.contourLabels x).getD 0 0 = x := getD_contourLabels_zero T x 0

/-- The last contour label is the root label. -/
private theorem getD_contourLabels_last (T : IncrementTree) (x : ℤ) :
    (T.contourLabels x).getD (2 * T.numNodes) x = x := by
  induction T generalizing x with
  | nil => simp [contourLabels]
  | node ε t s iht ihs =>
    change (x :: (contourLabels t (x + ε) ++ contourLabels s x)).getD
      (2 * (t.numNodes + s.numNodes + 1)) x = x
    have hpos : 2 * (t.numNodes + s.numNodes + 1) =
        (2 * (t.numNodes + s.numNodes + 1) - 1) + 1 := by omega
    rw [hpos, List.getD_cons_succ]
    have hlenA : (contourLabels t (x + ε)).length = 2 * t.numNodes + 1 :=
      length_contourLabels t (x + ε)
    have hle : (contourLabels t (x + ε)).length ≤
        2 * (t.numNodes + s.numNodes + 1) - 1 := by
      rw [hlenA]; omega
    rw [List.getD_append_right _ _ _ _ hle]
    have hidx2 : 2 * (t.numNodes + s.numNodes + 1) - 1 -
        (contourLabels t (x + ε)).length = 2 * s.numNodes := by
      rw [hlenA]; omega
    rw [hidx2]
    exact ihs x

/-- Reading a contour at an index modulo its number of corners. -/
private theorem getD_contourLabels_mod (T : IncrementTree)
    (j : ℕ) (hj : j ≤ 2 * T.numNodes) :
    (T.contourLabels 0).getD (j % (2 * T.numNodes)) 0 =
      (T.contourLabels 0).getD j 0 := by
  by_cases hjm : j < 2 * T.numNodes
  · rw [Nat.mod_eq_of_lt hjm]
  · have hjeq : j = 2 * T.numNodes := by omega
    subst hjeq
    rw [Nat.mod_self, getD_contourLabels_zero_self, getD_contourLabels_last]

/-- The contour at time one relative to a root label. -/
private theorem getD_one_contourLabels_add (T : IncrementTree) (x : ℤ) :
    (T.contourLabels x).getD 1 x = x + (T.contourLabels 0).getD 1 0 := by
  have h := contourLabels_add T 0 x
  rw [zero_add] at h
  rw [h]
  have hmap := List.getD_map (l := T.contourLabels 0) (n := 1)
    (f := fun z : ℤ => z + x) (d := 0)
  simp only [zero_add] at hmap
  rw [hmap, add_comm]

/-- The second contour label of a root node is its first child label. -/
private theorem contourLabels_node_getD_one (ε : SignType) (t s : IncrementTree) (x : ℤ) :
    (contourLabels (BinaryTree.node ε t s) x).getD 1 x = x + ε := by
  change (x :: (contourLabels t (x + ε) ++ contourLabels s x)).getD 1 x = x + ε
  rw [show (1 : ℕ) = 0 + 1 from rfl, List.getD_cons_succ]
  have hne : 0 < (contourLabels t (x + ε)).length := by
    rw [length_contourLabels]; positivity
  rw [List.getD_append _ _ _ _ hne]
  exact getD_contourLabels_zero t (x + ε) x

/-- Rerooting by one corner rotates the contour labels and translates them. -/
theorem contourLabels_shift (T : IncrementTree) (x : ℤ) :
    T.shift.contourLabels ((T.contourLabels x).getD 1 x) =
      (T.contourLabels x).tail ++ [(T.contourLabels x).getD 1 x] := by
  cases T with
  | nil => simp [shift, contourLabels]
  | node ε t s =>
    have h1 : (contourLabels (BinaryTree.node ε t s) x).getD 1 x = x + ε :=
      contourLabels_node_getD_one ε t s x
    have hX : contourLabels (BinaryTree.node (-ε) s .nil) (x + ε) =
        (x + ε) :: (contourLabels s x ++ [x + ε]) := by
      simp [contourLabels]
    have htail : (contourLabels (BinaryTree.node ε t s) x).tail =
        contourLabels t (x + ε) ++ contourLabels s x := rfl
    rw [h1, htail]
    simp only [shift]
    rw [contourLabels_join, hX, dropLast_contourLabels_cons, List.append_assoc]

/-- The contour labels of the rerooted tree, with root label `0`. -/
private theorem contourLabels_shift_zero (T : IncrementTree) :
    T.shift.contourLabels 0 =
      ((T.contourLabels 0).tail ++ [(T.contourLabels 0).getD 1 0]).map
        (fun z => z - (T.contourLabels 0).getD 1 0) := by
  have h := contourLabels_add T.shift ((T.contourLabels 0).getD 1 0)
    (-(T.contourLabels 0).getD 1 0)
  rw [add_neg_cancel, contourLabels_shift] at h
  simpa [sub_eq_add_neg] using h

/-- Indexing a cyclic rotation of a list with a repeated last element. -/
private theorem getD_tail_append_singleton_map (L : List ℤ) (m : ℕ) (r : ℤ)
    (hm : 2 ≤ m) (hlen : L.length = m + 1) (h0 : L.getD 0 0 = 0)
    (hlast : L.getD m 0 = 0) (hr : L.getD 1 0 = r) (j : ℕ) (hj : j ≤ m) :
    ((L.tail ++ [r]).map (fun z => z - r)).getD j 0 =
      L.getD ((1 + j) % m) 0 - L.getD 1 0 := by
  have htail_len : L.tail.length = m := by
    rw [List.length_tail, hlen]
    omega
  have hmapped_len : ((L.tail ++ [r]).map (fun z => z - r)).length = m + 1 := by
    rw [List.length_map, List.length_append, htail_len]
    rfl
  by_cases hjm : j < m
  · have hmap_lt : j < ((L.tail ++ [r]).map (fun z => z - r)).length := by
      rw [hmapped_len]; omega
    rw [List.getD_eq_getElem (l := (L.tail ++ [r]).map (fun z => z - r)) (d := 0)
      (n := j) hmap_lt, List.getElem_map]
    have htail_lt : j < (L.tail ++ [r]).length := by
      rw [List.length_append, htail_len]; simp; omega
    have htail_j : j < L.tail.length := by rw [htail_len]; exact hjm
    rw [List.getElem_append_left (as := L.tail) (bs := [r]) htail_j]
    rw [List.getElem_tail htail_j]
    have hLj : L.getD (j + 1) 0 = L[j + 1]'(by omega) :=
      List.getD_eq_getElem L 0 (n := j + 1) (by omega)
    by_cases hstep : j + 1 < m
    · have hmod : (1 + j) % m = j + 1 := by
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      rw [hmod, hLj, hr]
    · have hjeq : j + 1 = m := by omega
      have hLm : L[j + 1]'(by omega) = 0 := by
        rw [← hLj, hjeq, hlast]
      have hmod : (1 + j) % m = 0 := by
        rw [show 1 + j = m by omega, Nat.mod_self]
      rw [hmod, h0, hLm, hr]
  · have hjeq : j = m := by omega
    subst j
    have hmap_lt : m < ((L.tail ++ [r]).map (fun z => z - r)).length := by
      rw [hmapped_len]; omega
    rw [List.getD_eq_getElem (l := (L.tail ++ [r]).map (fun z => z - r)) (d := 0)
      (n := m) hmap_lt, List.getElem_map]
    have htail_lt : m < (L.tail ++ [r]).length := by
      rw [List.length_append, htail_len]; simp
    have happend : (L.tail ++ [r])[m]'htail_lt = r := by
      have h₁ : L.tail.length ≤ m := by rw [htail_len]
      rw [List.getElem_append_right h₁]
      simp
    rw [happend]
    have hmod : (1 + m) % m = 1 := by
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod, hr]

/-- Reading the contour labels after one rerooting. -/
private theorem getD_contourLabels_shift (T : IncrementTree) (hT : 1 ≤ T.numNodes)
    (j : ℕ) (hj : j ≤ 2 * T.numNodes) :
    (T.shift.contourLabels 0).getD j 0 =
      (T.contourLabels 0).getD ((1 + j) % (2 * T.numNodes)) 0 -
        (T.contourLabels 0).getD 1 0 := by
  rw [contourLabels_shift_zero]
  exact getD_tail_append_singleton_map (T.contourLabels 0) (2 * T.numNodes)
    ((T.contourLabels 0).getD 1 0) (by omega)
    (length_contourLabels T 0) (getD_contourLabels_zero_self T 0)
    (getD_contourLabels_last T 0) rfl j hj

/-- The contour labels of the rerooted tree are shifted cyclically, and translated so that the new
root has label `0`. -/
theorem getD_contourLabels_iterate_shift (T : IncrementTree) (hT : 1 ≤ T.numNodes)
    (k j : ℕ) (hj : j ≤ 2 * T.numNodes) :
    ((shift^[k] T).contourLabels 0).getD j 0 =
      (T.contourLabels 0).getD ((k + j) % (2 * T.numNodes)) 0 -
        (T.contourLabels 0).getD (k % (2 * T.numNodes)) 0 := by
  induction k generalizing j with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Nat.zero_add, Nat.zero_mod,
      getD_contourLabels_zero_self]
    rw [sub_zero]
    exact (getD_contourLabels_mod T j hj).symm
  | succ k ih =>
    have hU : (shift^[k] T).numNodes = T.numNodes := numNodes_iterate_shift T k
    have hUpos : 1 ≤ (shift^[k] T).numNodes := by rw [hU]; exact hT
    have hj' : j ≤ 2 * (shift^[k] T).numNodes := by rw [hU]; exact hj
    rw [Function.iterate_succ_apply']
    rw [getD_contourLabels_shift (shift^[k] T) hUpos j hj', hU]
    have hm : 0 < 2 * T.numNodes := by omega
    have hmod_le : (1 + j) % (2 * T.numNodes) ≤ 2 * T.numNodes :=
      Nat.le_of_lt (Nat.mod_lt _ hm)
    rw [ih ((1 + j) % (2 * T.numNodes)) hmod_le, ih 1 (by omega)]
    have hmod : (k + (1 + j) % (2 * T.numNodes)) % (2 * T.numNodes) =
        (k + 1 + j) % (2 * T.numNodes) := by
      rw [Nat.add_mod_mod]
      congr 1
      omega
    rw [hmod]
    ring

/-- Cancelling a common singleton addition in multisets. -/
private theorem multiset_add_singleton_cancel {α : Type*} [DecidableEq α]
    (s t : Multiset α) (a : α) (h : s + {a} = t + {a}) : s = t := by
  rw [Multiset.ext]
  intro y
  have hy := congrArg (fun M => Multiset.count y M) h
  simp only [Multiset.count_add, Multiset.count_singleton] at hy
  by_cases hya : y = a <;> simp [hya] at hy ⊢ <;> omega

/-- Rerooting keeps the multiset of vertex labels. -/
theorem vertexLabels_shift (T : IncrementTree) (x : ℤ) :
    T.shift.vertexLabels ((T.contourLabels x).getD 1 x) = T.vertexLabels x := by
  cases T with
  | nil => simp [shift, contourLabels]
  | node ε t s =>
    have h1 : (contourLabels (BinaryTree.node ε t s) x).getD 1 x = x + ε :=
      contourLabels_node_getD_one ε t s x
    have hX : vertexLabels (BinaryTree.node (-ε) s .nil) (x + ε) =
        vertexLabels s x + {x + ε} := by
      simp [vertexLabels_node]
    have hjoin := vertexLabels_join t (BinaryTree.node (-ε) s .nil) (x + ε)
    rw [hX] at hjoin
    rw [← Multiset.singleton_add] at hjoin
    rw [Multiset.add_comm {x + ε}] at hjoin
    have hEq : vertexLabels (join t (BinaryTree.node (-ε) s .nil)) (x + ε) + {x + ε} =
        (vertexLabels t (x + ε) + vertexLabels s x) + {x + ε} := by
      rw [hjoin, Multiset.add_assoc]
    rw [h1]
    simp only [shift]
    change vertexLabels (join t (BinaryTree.node (-ε) s .nil)) (x + ε) =
      vertexLabels t (x + ε) + vertexLabels s x
    exact multiset_add_singleton_cancel _ _ (x + ε) hEq

/-- For each `k`, moving the root by `k` corners preserves the uniform measure on the trees with `n`
edges. -/
theorem tsum_numNodes_eq_iterate_shift (n k : ℕ) (F : IncrementTree → ℝ≥0∞) :
    ∑' T : IncrementTree, (if T.numNodes = n then F (shift^[k] T) else 0) =
      ∑' T : IncrementTree, if T.numNodes = n then F T else 0 := by
  let e : IncrementTree ≃ IncrementTree :=
    Equiv.ofBijective (shift^[k]) (bijective_shift.iterate k)
  have hfun : ∀ T : IncrementTree,
      (if T.numNodes = n then F (shift^[k] T) else 0) =
        (if (shift^[k] T).numNodes = n then F (shift^[k] T) else 0) := by
    intro T
    rw [numNodes_iterate_shift]
  simp_rw [hfun]
  exact e.tsum_eq (fun T : IncrementTree => if T.numNodes = n then F T else 0)

/-- Iterated rerooting translates the vertex labels by the label of the new root. -/
private theorem vertexLabels_iterate_shift (T : IncrementTree) (hT : 1 ≤ T.numNodes)
    (k : ℕ) (a : ℤ) :
    (shift^[k] T).vertexLabels a =
      (T.vertexLabels 0).map (fun y =>
        y - (T.contourLabels 0).getD (k % (2 * T.numNodes)) 0 + a) := by
  induction k generalizing a with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Nat.zero_mod, getD_contourLabels_zero_self]
    simpa using vertexLabels_add T 0 a
  | succ k ih =>
    set U := shift^[k] T
    set m := 2 * T.numNodes
    set r := (T.contourLabels 0).getD (k % m) 0
    set r' := (T.contourLabels 0).getD ((k + 1) % m) 0
    set d := (U.contourLabels 0).getD 1 0
    have hnum : U.numNodes = T.numNodes := numNodes_iterate_shift T k
    have hm : 0 < m := by omega
    have hd : d = r' - r := by
      have h := getD_contourLabels_iterate_shift T hT k 1 (by omega)
      simpa [d, r, r', m, U] using h
    have hx : (U.contourLabels (a - d)).getD 1 (a - d) = a := by
      rw [getD_one_contourLabels_add]
      change (a - d) + d = a
      ring
    rw [Function.iterate_succ_apply']
    calc
      (shift U).vertexLabels a = U.vertexLabels (a - d) := by
        have h := vertexLabels_shift U (a - d)
        rwa [hx] at h
      _ = (T.vertexLabels 0).map (fun y => y - r + (a - d)) := ih (a - d)
      _ = (T.vertexLabels 0).map (fun y => y - r' + a) := by
        congr 1
        funext y
        rw [hd]
        ring

/-- The time `k` is less than `2 n` and the corner at time `k` has the least label. -/
def IsMinCorner (T : IncrementTree) (k : ℕ) : Prop :=
  k < 2 * T.numNodes ∧ ∀ y ∈ T.vertexLabels 0, (T.contourLabels 0).getD k 0 ≤ y

open scoped Classical in
/-- The number of times `k < 2 n` whose corner has the least label (`0` for the tree with no
edge). -/
noncomputable def minCorners (T : IncrementTree) : ℕ :=
  ((Finset.range (2 * T.numNodes)).filter T.IsMinCorner).card

/-- A corner is a least corner after rerooting exactly when the shifted corner is. -/
private theorem isMinCorner_iterate_shift (T : IncrementTree) (hT : 1 ≤ T.numNodes)
    (k j : ℕ) (hj : j < 2 * T.numNodes) :
    (shift^[k] T).IsMinCorner j ↔ T.IsMinCorner ((k + j) % (2 * T.numNodes)) := by
  have hm : 0 < 2 * T.numNodes := by omega
  have hnum : (shift^[k] T).numNodes = T.numNodes := numNodes_iterate_shift T k
  have hj' : j < 2 * (shift^[k] T).numNodes := by rw [hnum]; exact hj
  have hmod : (k + j) % (2 * T.numNodes) < 2 * T.numNodes := Nat.mod_lt _ hm
  unfold IsMinCorner
  constructor
  · rintro ⟨_, hmin⟩
    refine ⟨hmod, ?_⟩
    intro y hy
    have hmemy : y - (T.contourLabels 0).getD (k % (2 * T.numNodes)) 0 ∈
        (shift^[k] T).vertexLabels 0 := by
      rw [vertexLabels_iterate_shift T hT k 0]
      exact Multiset.mem_map.2 ⟨y, hy, by ring⟩
    have hle := hmin (y - (T.contourLabels 0).getD (k % (2 * T.numNodes)) 0) hmemy
    rw [getD_contourLabels_iterate_shift T hT k j (by omega)] at hle
    omega
  · rintro ⟨_, hmin⟩
    refine ⟨hj', ?_⟩
    intro z hz
    rw [vertexLabels_iterate_shift T hT k 0] at hz
    rcases Multiset.mem_map.1 hz with ⟨y, hy, rfl⟩
    rw [getD_contourLabels_iterate_shift T hT k j (by omega)]
    have hle := hmin y hy
    omega

/-- Every nonempty increment tree has a corner of least label. -/
private theorem exists_min_corner (T : IncrementTree) (hT : 1 ≤ T.numNodes) :
    ∃ k < 2 * T.numNodes, ∀ y ∈ T.vertexLabels 0,
      (T.contourLabels 0).getD k 0 ≤ y := by
  set m := 2 * T.numNodes
  have hm : 0 < m := by omega
  let f : ℕ → ℤ := fun i => (T.contourLabels 0).getD i 0
  obtain ⟨k, hk_mem, hk_min⟩ :=
    Finset.exists_min_image (Finset.range m) f (Finset.nonempty_range_iff.mpr (by omega))
  refine ⟨k, Finset.mem_range.1 hk_mem, ?_⟩
  intro y hy
  have hy_contour : y ∈ T.contourLabels 0 := (mem_contourLabels_iff T 0 y).2 hy
  rw [List.mem_iff_getElem] at hy_contour
  rcases hy_contour with ⟨i, hi_len, hi_get⟩
  have hlen : (T.contourLabels 0).length = m + 1 := length_contourLabels T 0
  by_cases him : i < m
  · have hi_range : i ∈ Finset.range m := Finset.mem_range.2 him
    have hfi : f i = y := by
      dsimp [f]
      rw [List.getD_eq_getElem (l := T.contourLabels 0) (d := 0) (n := i) hi_len]
      exact hi_get
    calc f k ≤ f i := hk_min i hi_range
      _ = y := hfi
  · have hieq : i = m := by omega
    subst i
    have hlast0 : (T.contourLabels 0).getD m 0 = 0 := by
      simpa [m] using getD_contourLabels_last T 0
    have hy0 : y = 0 := by
      rw [← hi_get]
      have h1 : (T.contourLabels 0).getD m 0 =
          (T.contourLabels 0)[m]'(by omega) :=
        List.getD_eq_getElem (l := T.contourLabels 0) (d := 0) (n := m) (by omega)
      rw [← h1]
      exact hlast0
    have h0_range : 0 ∈ Finset.range m := Finset.mem_range.2 hm
    have hf0 : f 0 = 0 := by
      dsimp [f]
      exact getD_contourLabels_zero_self T 0
    calc f k ≤ f 0 := hk_min 0 h0_range
      _ = 0 := hf0
      _ = y := hy0.symm

/-- Every tree with at least one edge has a corner of least label. -/
theorem one_le_minCorners (T : IncrementTree) (hT : 1 ≤ T.numNodes) :
    1 ≤ T.minCorners := by
  classical
  obtain ⟨k, hk, hmin⟩ := exists_min_corner T hT
  rw [minCorners]
  exact Finset.card_pos.2 ⟨k, Finset.mem_filter.2 ⟨Finset.mem_range.2 hk, ⟨hk, hmin⟩⟩⟩

/-- The number of corners of least label is invariant under rerooting. -/
theorem minCorners_iterate_shift (T : IncrementTree) (k : ℕ) :
    (shift^[k] T).minCorners = T.minCorners := by
  classical
  have hnum : (shift^[k] T).numNodes = T.numNodes := numNodes_iterate_shift T k
  rw [minCorners, minCorners, hnum]
  set m := 2 * T.numNodes with hm_def
  by_cases hzero : m = 0
  · rw [hzero]
    simp
  · have hmpos : 0 < m := Nat.pos_of_ne_zero hzero
    have hT : 1 ≤ T.numNodes := by omega
    apply Finset.card_bij (fun j _ => (k + j) % m)
    · intro j hj
      rcases Finset.mem_filter.1 hj with ⟨hj_range, hj_min⟩
      have hj_lt : j < m := Finset.mem_range.1 hj_range
      have hmod_lt : (k + j) % m < m := Nat.mod_lt _ hmpos
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 hmod_lt,
        (isMinCorner_iterate_shift T hT k j hj_lt).1 hj_min⟩
    · intro j1 hj1 j2 hj2 heq
      have hj1_lt : j1 < m := Finset.mem_range.1 (Finset.mem_filter.1 hj1).1
      have hj2_lt : j2 < m := Finset.mem_range.1 (Finset.mem_filter.1 hj2).1
      have hmodEq : (k + j1) ≡ (k + j2) [MOD m] := heq
      have hjEq : j1 ≡ j2 [MOD m] := Nat.ModEq.add_left_cancel' k hmodEq
      exact Nat.ModEq.eq_of_lt_of_lt hjEq hj1_lt hj2_lt
    · intro i hi
      rcases Finset.mem_filter.1 hi with ⟨hi_range, hi_min⟩
      have hi_lt : i < m := Finset.mem_range.1 hi_range
      let j := (i + m - k % m) % m
      have hj_lt : j < m := Nat.mod_lt _ hmpos
      have hkj : (k + j) % m = i := by
        rw [Nat.add_mod]
        have hj_mod : j % m = j := Nat.mod_eq_of_lt hj_lt
        rw [hj_mod]
        dsimp [j]
        rw [Nat.add_mod_mod]
        have hcalc : k % m + (i + m - k % m) = i + m := by
          have := Nat.mod_lt k hmpos
          omega
        rw [hcalc, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt hi_lt
      refine ⟨j, Finset.mem_filter.2 ⟨Finset.mem_range.2 hj_lt, ?_⟩, hkj⟩
      exact (isMinCorner_iterate_shift T hT k j hj_lt).2 (by rwa [hkj])

/-- Rerooted at a corner, a tree with root label `1` has positive labels if and only if this corner
has the least label. -/
theorem allPos_one_iterate_shift_iff (T : IncrementTree) (k : ℕ)
    (hk : k < 2 * T.numNodes) :
    (shift^[k] T).AllPos 1 ↔ T.IsMinCorner k := by
  have hT : 1 ≤ T.numNodes := by omega
  have hkm : k % (2 * T.numNodes) = k := Nat.mod_eq_of_lt hk
  constructor
  · intro hpos
    refine ⟨hk, ?_⟩
    intro y hy
    rw [AllPos, vertexLabels_iterate_shift T hT k 1] at hpos
    have hmem : y - (T.contourLabels 0).getD (k % (2 * T.numNodes)) 0 + 1 ∈
        (T.vertexLabels 0).map (fun y =>
          y - (T.contourLabels 0).getD (k % (2 * T.numNodes)) 0 + 1) :=
      Multiset.mem_map.2 ⟨y, hy, rfl⟩
    have hle := hpos _ hmem
    rw [hkm] at hle
    omega
  · rintro ⟨_, hmin⟩
    rw [AllPos, vertexLabels_iterate_shift T hT k 1]
    intro z hz
    rcases Multiset.mem_map.1 hz with ⟨y, hy, rfl⟩
    have hle := hmin y hy
    rw [hkm]
    omega

open scoped Classical in
/-- **Trees with a marked corner of least label.** Rerooting at this corner gives the trees with
root label `1` and positive labels, with a marked corner. -/
theorem tsum_sum_isMinCorner_eq (n : ℕ) (F : IncrementTree → ℝ≥0∞) :
    ∑' T : IncrementTree,
        (if T.numNodes = n then
          ∑ k ∈ (Finset.range (2 * n)).filter T.IsMinCorner, F (shift^[k] T) else 0) =
      2 * n * ∑' T : IncrementTree, if T.numNodes = n ∧ T.AllPos 1 then F T else 0 := by
  have hterm : ∀ T : IncrementTree,
      (if T.numNodes = n then
        ∑ k ∈ (Finset.range (2 * n)).filter T.IsMinCorner, F (shift^[k] T) else 0) =
      ∑ k ∈ Finset.range (2 * n),
        (if T.numNodes = n ∧ T.IsMinCorner k then F (shift^[k] T) else 0) := by
    intro T
    rw [Finset.sum_filter]
    by_cases h : T.numNodes = n <;> simp [h]
  simp_rw [hterm]
  rw [Summable.tsum_finsetSum (s := Finset.range (2 * n))
    (f := fun k T => if T.numNodes = n ∧ T.IsMinCorner k then F (shift^[k] T) else 0)
    (fun _ _ => ENNReal.summable)]
  have hk : ∀ k ∈ Finset.range (2 * n),
      ∑' T : IncrementTree,
        (if T.numNodes = n ∧ T.IsMinCorner k then F (shift^[k] T) else 0) =
      ∑' T : IncrementTree, if T.numNodes = n ∧ T.AllPos 1 then F T else 0 := by
    intro k hk
    have hklt : k < 2 * n := Finset.mem_range.1 hk
    have hfun : ∀ T : IncrementTree,
        (if T.numNodes = n ∧ T.IsMinCorner k then F (shift^[k] T) else 0) =
        (if T.numNodes = n then
          (if (shift^[k] T).AllPos 1 then F (shift^[k] T) else 0) else 0) := by
      intro T
      by_cases hTn : T.numNodes = n
      · have hk2 : k < 2 * T.numNodes := by rw [hTn]; exact hklt
        have hiff := allPos_one_iterate_shift_iff T k hk2
        by_cases hmin : T.IsMinCorner k
        · have hpos := hiff.2 hmin
          simp [hTn, hmin, hpos]
        · have hpos : ¬ (shift^[k] T).AllPos 1 := fun hp => hmin (hiff.1 hp)
          simp [hTn, hmin, hpos]
      · simp [hTn]
    simp_rw [hfun]
    rw [tsum_numNodes_eq_iterate_shift n k
      (fun T => if T.AllPos 1 then F T else 0)]
    apply tsum_congr
    intro T
    by_cases hTn : T.numNodes = n <;> simp [hTn]
  rw [Finset.sum_congr rfl hk]
  rw [Finset.sum_const]
  simp [nsmul_eq_mul]

/-- The minimum of the heights of a list on an unordered interval of indices. -/
private noncomputable def intervalMin (H : List ℕ) (a b : ℕ) : ℕ :=
  Finset.min' ((Finset.Icc (min a b) (max a b)).image (fun i => H.getD i 0))
    (Finset.Nonempty.image ⟨min a b, Finset.mem_Icc.2 ⟨le_rfl, min_le_max⟩⟩ _)

/-- The interval minimum is attained on the interval. -/
private theorem intervalMin_mem (H : List ℕ) (a b : ℕ) :
    ∃ i ∈ Set.uIcc a b, H.getD i 0 = intervalMin H a b := by
  unfold intervalMin
  set s := (Finset.Icc (min a b) (max a b)).image (fun i => H.getD i 0)
  have hs : s.Nonempty :=
    Finset.Nonempty.image ⟨min a b, Finset.mem_Icc.2 ⟨le_rfl, min_le_max⟩⟩ _
  rcases Finset.mem_image.1 (Finset.min'_mem s hs) with ⟨i, hi, hfi⟩
  refine ⟨i, ?_, hfi⟩
  rcases Finset.mem_Icc.1 hi with ⟨h1, h2⟩
  rw [Set.uIcc]
  exact ⟨h1, h2⟩

/-- The interval minimum is at most every height on the interval. -/
private theorem intervalMin_le (H : List ℕ) (a b i : ℕ) (hi : i ∈ Set.uIcc a b) :
    intervalMin H a b ≤ H.getD i 0 := by
  unfold intervalMin
  apply Finset.min'_le
  apply Finset.mem_image.2
  refine ⟨i, ?_, rfl⟩
  rw [Set.uIcc] at hi
  exact Finset.mem_Icc.2 hi

/-- The distance between two corners of an increment tree, defined recursively from the root
decomposition. -/
private def cornerDist : IncrementTree → ℕ → ℕ → ℕ
  | .nil, _, _ => 0
  | .node _ t s, a, b =>
    let p := 2 * t.numNodes + 2
    if a = 0 then
      if b = 0 then 0
      else if b < p then 1 + (contourHeights t 0).getD (b - 1) 0
      else (contourHeights s 0).getD (b - p) 0
    else if a < p then
      if b = 0 then 1 + (contourHeights t 0).getD (a - 1) 0
      else if b < p then cornerDist t (a - 1) (b - 1)
      else 1 + (contourHeights t 0).getD (a - 1) 0 + (contourHeights s 0).getD (b - p) 0
    else
      if b = 0 then (contourHeights s 0).getD (a - p) 0
      else if b < p then
        1 + (contourHeights t 0).getD (b - 1) 0 + (contourHeights s 0).getD (a - p) 0
      else cornerDist s (a - p) (b - p)

/-- Translating the root height translates the contour heights. -/
private theorem contourHeights_add (T : IncrementTree) (h c : ℕ) :
    contourHeights T (h + c) = (contourHeights T h).map (· + c) := by
  induction T generalizing h with
  | nil => simp [contourHeights]
  | node ε t s iht ihs =>
    change (h + c) :: (contourHeights t (h + c + 1) ++ contourHeights s (h + c)) =
      (h :: (contourHeights t (h + 1) ++ contourHeights s h)).map (· + c)
    simp only [List.map_cons, List.map_append]
    have h1 : h + c + 1 = (h + 1) + c := by omega
    rw [h1, iht, ihs]

/-- The contour heights of `node ε t s`, when the root has height `0`. -/
private theorem contourHeights_node_zero (ε : SignType) (t s : IncrementTree) :
    contourHeights (BinaryTree.node ε t s) 0 =
      0 :: ((contourHeights t 0).map (· + 1) ++ contourHeights s 0) := by
  change 0 :: (contourHeights t (0 + 1) ++ contourHeights s 0) = _
  rw [zero_add, contourHeights_add t 0 1]

/-- Joining two trees halves the last height of the first and concatenates the second. -/
private theorem contourHeights_join (P Q : IncrementTree) (h : ℕ) :
    contourHeights (join P Q) h =
      (contourHeights P h).dropLast ++ contourHeights Q h := by
  induction P with
  | nil => simp [join, contourHeights]
  | node ε t s iht ihs =>
    change h :: (contourHeights t (h + 1) ++ contourHeights (join s Q) h) =
      (h :: (contourHeights t (h + 1) ++ contourHeights s h)).dropLast ++ contourHeights Q h
    have hs_ne : contourHeights s h ≠ [] := by
      intro hnil
      have hlen := length_contourHeights s h
      rw [hnil] at hlen
      simp at hlen
    have htail : contourHeights t (h + 1) ++ contourHeights s h ≠ [] :=
      List.append_ne_nil_of_right_ne_nil _ hs_ne
    rw [List.dropLast_cons_of_ne_nil htail, List.dropLast_append_of_ne_nil hs_ne, ihs]
    simp [List.append_assoc]

/-- The first contour height is zero. -/
private theorem getD_contourHeights_zero (T : IncrementTree) :
    (contourHeights T 0).getD 0 0 = 0 := by
  cases T <;> simp [contourHeights]

/-- The last contour height is zero. -/
private theorem getD_contourHeights_last (T : IncrementTree) :
    (contourHeights T 0).getD (2 * T.numNodes) 0 = 0 := by
  induction T with
  | nil => simp [contourHeights]
  | node ε t s iht ihs =>
    rw [contourHeights_node_zero]
    change (0 :: ((contourHeights t 0).map (· + 1) ++ contourHeights s 0)).getD
      (2 * (t.numNodes + s.numNodes + 1)) 0 = 0
    have hpos : 2 * (t.numNodes + s.numNodes + 1) =
        (2 * (t.numNodes + s.numNodes + 1) - 1) + 1 := by omega
    rw [hpos, List.getD_cons_succ]
    have hlen_map : ((contourHeights t 0).map (· + 1)).length =
        2 * t.numNodes + 1 := by
      simp [length_contourHeights]
    have hle : ((contourHeights t 0).map (· + 1)).length ≤
        2 * (t.numNodes + s.numNodes + 1) - 1 := by
      rw [hlen_map]; omega
    rw [List.getD_append_right _ _ _ _ hle]
    have hidx : 2 * (t.numNodes + s.numNodes + 1) - 1 -
        ((contourHeights t 0).map (· + 1)).length = 2 * s.numNodes := by
      rw [hlen_map]; omega
    rw [hidx]
    exact ihs

/-- Contour heights at a corner in the first child subtree. -/
private theorem getD_contourHeights_node_t (ε : SignType) (t s : IncrementTree) {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ 2 * t.numNodes + 1) :
    (contourHeights (BinaryTree.node ε t s) 0).getD i 0 =
      (contourHeights t 0).getD (i - 1) 0 + 1 := by
  rw [contourHeights_node_zero]
  have hi_eq : i = (i - 1) + 1 := by omega
  have hL : (0 :: ((contourHeights t 0).map (· + 1) ++ contourHeights s 0)).getD i 0 =
      ((contourHeights t 0).map (· + 1) ++ contourHeights s 0).getD (i - 1) 0 := by
    conv_lhs => rw [hi_eq]
    rw [List.getD_cons_succ]
  rw [hL]
  have hlt : i - 1 < (contourHeights t 0).length := by
    rw [length_contourHeights]; omega
  have hlen_map : ((contourHeights t 0).map (· + 1)).length =
      2 * t.numNodes + 1 := by
    simp [length_contourHeights]
  have hlt_map : i - 1 < ((contourHeights t 0).map (· + 1)).length := by
    rw [hlen_map]; omega
  rw [List.getD_append _ _ _ _ hlt_map]
  rw [List.getD_eq_getElem (l := (contourHeights t 0).map (· + 1)) (d := 0)
    (n := i - 1) hlt_map]
  rw [List.getElem_map, ← List.getD_eq_getElem (l := contourHeights t 0) (d := 0)
    (n := i - 1) hlt]

/-- Contour heights at a corner in the remaining-child subtree. -/
private theorem getD_contourHeights_node_s (ε : SignType) (t s : IncrementTree) {i : ℕ}
    (hi1 : 2 * t.numNodes + 2 ≤ i)
    (_hi2 : i ≤ 2 * (t.numNodes + s.numNodes + 1)) :
    (contourHeights (BinaryTree.node ε t s) 0).getD i 0 =
      (contourHeights s 0).getD (i - (2 * t.numNodes + 2)) 0 := by
  rw [contourHeights_node_zero]
  have hi_eq : i = (i - 1) + 1 := by omega
  have hL : (0 :: ((contourHeights t 0).map (· + 1) ++ contourHeights s 0)).getD i 0 =
      ((contourHeights t 0).map (· + 1) ++ contourHeights s 0).getD (i - 1) 0 := by
    conv_lhs => rw [hi_eq]
    rw [List.getD_cons_succ]
  rw [hL]
  have hlen_map : ((contourHeights t 0).map (· + 1)).length =
      2 * t.numNodes + 1 := by
    simp [length_contourHeights]
  have hle : ((contourHeights t 0).map (· + 1)).length ≤ i - 1 := by
    rw [hlen_map]; omega
  rw [List.getD_append_right _ _ _ _ hle]
  have hidx : i - 1 - ((contourHeights t 0).map (· + 1)).length =
      i - (2 * t.numNodes + 2) := by
    rw [hlen_map]; omega
  rw [hidx]

/-- Subtracting an offset from an unordered interval of natural numbers. -/
private theorem sub_mem_uIcc {a b i off : ℕ} (ha : off ≤ a) (hb : off ≤ b)
    (hi : i ∈ Set.uIcc a b) : i - off ∈ Set.uIcc (a - off) (b - off) := by
  rw [Set.mem_uIcc] at hi ⊢
  omega

/-- Adding an offset to an unordered interval of natural numbers. -/
private theorem add_mem_uIcc {a b j off : ℕ}
    (hj : j ∈ Set.uIcc a b) : j + off ∈ Set.uIcc (a + off) (b + off) := by
  rw [Set.mem_uIcc] at hj ⊢
  omega

/-- Shifting an interval of list indices shifts its minimum. -/
private theorem intervalMin_part (H1 H2 : List ℕ) (c off a b : ℕ)
    (ha : off ≤ a) (hb : off ≤ b)
    (hH : ∀ i ∈ Set.uIcc a b, H1.getD i 0 = H2.getD (i - off) 0 + c)
    (hH' : ∀ j ∈ Set.uIcc (a - off) (b - off),
      H2.getD j 0 + c = H1.getD (j + off) 0) :
    intervalMin H1 a b = intervalMin H2 (a - off) (b - off) + c := by
  apply le_antisymm
  · obtain ⟨j, hj, hHj⟩ := intervalMin_mem H2 (a - off) (b - off)
    have hj' : j + off ∈ Set.uIcc a b := by
      have h := add_mem_uIcc (a := a - off) (b := b - off) (off := off) hj
      have ha' : a - off + off = a := by omega
      have hb' : b - off + off = b := by omega
      rwa [ha', hb'] at h
    have hle := intervalMin_le H1 a b (j + off) hj'
    calc
      intervalMin H1 a b ≤ H1.getD (j + off) 0 := hle
      _ = intervalMin H2 (a - off) (b - off) + c := by rw [← hH' j hj, hHj]
  · obtain ⟨i, hi, hHi⟩ := intervalMin_mem H1 a b
    have hi' : i - off ∈ Set.uIcc (a - off) (b - off) := sub_mem_uIcc ha hb hi
    have hle := intervalMin_le H2 (a - off) (b - off) (i - off) hi'
    calc
      intervalMin H2 (a - off) (b - off) + c
          ≤ H2.getD (i - off) 0 + c := Nat.add_le_add_right hle c
      _ = H1.getD i 0 := by rw [hH i hi]
      _ = intervalMin H1 a b := hHi

/-- The interval minimum is zero when a zero height lies on the interval. -/
private theorem intervalMin_eq_zero_at (H : List ℕ) (a b i : ℕ)
    (hi : i ∈ Set.uIcc a b) (hH : H.getD i 0 = 0) : intervalMin H a b = 0 := by
  apply Nat.eq_zero_of_le_zero
  have h := intervalMin_le H a b i hi
  rwa [hH] at h

/-- Reduction of `cornerDist` at the root and the root of the first subtree. -/
private theorem cornerDist_node_zero_zero (ε : SignType) (t s : IncrementTree) :
    cornerDist (BinaryTree.node ε t s) 0 0 = 0 := by
  simp [cornerDist]

/-- Reduction of `cornerDist` from the root to the first child subtree. -/
private theorem cornerDist_node_zero_t (ε : SignType) (t s : IncrementTree) {b : ℕ}
    (hb0 : b ≠ 0) (hbp : b < 2 * t.numNodes + 2) :
    cornerDist (BinaryTree.node ε t s) 0 b =
      1 + (contourHeights t 0).getD (b - 1) 0 := by
  simp [cornerDist, hb0, hbp]

/-- Reduction of `cornerDist` from the root to the remaining-child subtree. -/
private theorem cornerDist_node_zero_s (ε : SignType) (t s : IncrementTree) {b : ℕ}
    (hb0 : b ≠ 0) (hbp : ¬ b < 2 * t.numNodes + 2) :
    cornerDist (BinaryTree.node ε t s) 0 b =
      (contourHeights s 0).getD (b - (2 * t.numNodes + 2)) 0 := by
  simp [cornerDist, hb0, hbp]

/-- Reduction of `cornerDist` from the first child subtree to the root. -/
private theorem cornerDist_node_t_zero (ε : SignType) (t s : IncrementTree) {a : ℕ}
    (ha0 : a ≠ 0) (hap : a < 2 * t.numNodes + 2) :
    cornerDist (BinaryTree.node ε t s) a 0 =
      1 + (contourHeights t 0).getD (a - 1) 0 := by
  simp [cornerDist, ha0, hap]

/-- Reduction of `cornerDist` from the remaining-child subtree to the root. -/
private theorem cornerDist_node_s_zero (ε : SignType) (t s : IncrementTree) {a : ℕ}
    (ha0 : a ≠ 0) (hap : ¬ a < 2 * t.numNodes + 2) :
    cornerDist (BinaryTree.node ε t s) a 0 =
      (contourHeights s 0).getD (a - (2 * t.numNodes + 2)) 0 := by
  simp [cornerDist, ha0, hap]

/-- Reduction of `cornerDist` within the first child subtree. -/
private theorem cornerDist_node_t_t (ε : SignType) (t s : IncrementTree) {a b : ℕ}
    (ha0 : a ≠ 0) (hap : a < 2 * t.numNodes + 2)
    (hb0 : b ≠ 0) (hbp : b < 2 * t.numNodes + 2) :
    cornerDist (BinaryTree.node ε t s) a b = cornerDist t (a - 1) (b - 1) := by
  simp [cornerDist, ha0, hap, hb0, hbp]

/-- Reduction of `cornerDist` from the first child subtree to the remaining-child subtree. -/
private theorem cornerDist_node_t_s (ε : SignType) (t s : IncrementTree) {a b : ℕ}
    (ha0 : a ≠ 0) (hap : a < 2 * t.numNodes + 2)
    (hb0 : b ≠ 0) (hbp : ¬ b < 2 * t.numNodes + 2) :
    cornerDist (BinaryTree.node ε t s) a b =
      1 + (contourHeights t 0).getD (a - 1) 0 +
        (contourHeights s 0).getD (b - (2 * t.numNodes + 2)) 0 := by
  simp [cornerDist, ha0, hap, hb0, hbp]

/-- Reduction of `cornerDist` from the remaining-child subtree to the first child subtree. -/
private theorem cornerDist_node_s_t (ε : SignType) (t s : IncrementTree) {a b : ℕ}
    (ha0 : a ≠ 0) (hap : ¬ a < 2 * t.numNodes + 2)
    (hb0 : b ≠ 0) (hbp : b < 2 * t.numNodes + 2) :
    cornerDist (BinaryTree.node ε t s) a b =
      1 + (contourHeights t 0).getD (b - 1) 0 +
        (contourHeights s 0).getD (a - (2 * t.numNodes + 2)) 0 := by
  simp [cornerDist, ha0, hap, hb0, hbp]

/-- Reduction of `cornerDist` within the remaining-child subtree. -/
private theorem cornerDist_node_s_s (ε : SignType) (t s : IncrementTree) {a b : ℕ}
    (ha0 : a ≠ 0) (hap : ¬ a < 2 * t.numNodes + 2)
    (hb0 : b ≠ 0) (hbp : ¬ b < 2 * t.numNodes + 2) :
    cornerDist (BinaryTree.node ε t s) a b =
      cornerDist s (a - (2 * t.numNodes + 2)) (b - (2 * t.numNodes + 2)) := by
  simp [cornerDist, ha0, hap, hb0, hbp]

/-- Reading the contour heights of a join in the first factor. -/
private theorem getD_contourHeights_join_left (P Q : IncrementTree) {i : ℕ}
    (hi : i < 2 * P.numNodes) :
    (contourHeights (join P Q) 0).getD i 0 =
      (contourHeights P 0).getD i 0 := by
  rw [contourHeights_join]
  have hlen : (contourHeights P 0).dropLast.length = 2 * P.numNodes := by
    rw [List.length_dropLast, length_contourHeights]
    omega
  have hi' : i < (contourHeights P 0).dropLast.length := by rw [hlen]; exact hi
  rw [List.getD_append _ _ _ _ hi']
  have hi_len : i < (contourHeights P 0).length := by
    rw [length_contourHeights]; omega
  rw [List.getD_eq_getElem (l := (contourHeights P 0).dropLast) (d := 0) (n := i) hi']
  rw [List.getElem_dropLast]
  rw [← List.getD_eq_getElem (l := contourHeights P 0) (d := 0) (n := i) hi_len]

/-- Reading the contour heights of a join in the second factor. -/
private theorem getD_contourHeights_join_right (P Q : IncrementTree) {i : ℕ}
    (hi : 2 * P.numNodes ≤ i) :
    (contourHeights (join P Q) 0).getD i 0 =
      (contourHeights Q 0).getD (i - 2 * P.numNodes) 0 := by
  rw [contourHeights_join]
  have hlen : (contourHeights P 0).dropLast.length = 2 * P.numNodes := by
    rw [List.length_dropLast, length_contourHeights]
    omega
  rw [List.getD_append_right _ _ _ _ (by rwa [hlen])]
  congr 1
  omega

/-- The distance between corners computed recursively equals the contour-height formula. -/
private theorem cornerDist_eq_treeDist (T : IncrementTree) (a b : ℕ)
    (ha : a ≤ 2 * T.numNodes) (hb : b ≤ 2 * T.numNodes) :
    cornerDist T a b =
      (contourHeights T 0).getD a 0 + (contourHeights T 0).getD b 0 -
        2 * intervalMin (contourHeights T 0) a b := by
  induction T generalizing a b with
  | nil =>
    simp only [BinaryTree.numNodes] at ha hb
    have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    subst ha0
    subst hb0
    simp [cornerDist, contourHeights, intervalMin]
  | node ε t s iht ihs =>
    simp only [BinaryTree.numNodes] at ha hb
    let H := contourHeights (BinaryTree.node ε t s) 0
    let Ht := contourHeights t 0
    let Hs := contourHeights s 0
    change cornerDist (BinaryTree.node ε t s) a b =
      H.getD a 0 + H.getD b 0 - 2 * intervalMin H a b
    have hH0 : H.getD 0 0 = 0 := getD_contourHeights_zero _
    have hHp : H.getD (2 * t.numNodes + 2) 0 = 0 := by
      have h := getD_contourHeights_node_s ε t s (i := 2 * t.numNodes + 2) le_rfl (by omega)
      have hsub : 2 * t.numNodes + 2 - (2 * t.numNodes + 2) = 0 := by omega
      rw [hsub] at h
      rw [h, getD_contourHeights_zero]
    have hmin_t : ∀ a b : ℕ, 1 ≤ a → a ≤ 2 * t.numNodes + 1 →
        1 ≤ b → b ≤ 2 * t.numNodes + 1 →
        intervalMin H a b = intervalMin Ht (a - 1) (b - 1) + 1 := by
      intro a b ha1 ha2 hb1 hb2
      apply intervalMin_part H Ht 1 1 a b (by omega) (by omega)
      · intro i hi
        rw [Set.mem_uIcc] at hi
        have hi1 : 1 ≤ i := by omega
        have hi2 : i ≤ 2 * t.numNodes + 1 := by omega
        exact getD_contourHeights_node_t ε t s hi1 hi2
      · intro j hj
        rw [Set.mem_uIcc] at hj
        have hj1 : 1 ≤ j + 1 := by omega
        have hj2 : j + 1 ≤ 2 * t.numNodes + 1 := by omega
        have h := getD_contourHeights_node_t ε t s hj1 hj2
        have hsub : j + 1 - 1 = j := by omega
        rw [hsub] at h
        exact h.symm
    have hmin_s : ∀ a b : ℕ, 2 * t.numNodes + 2 ≤ a →
        a ≤ 2 * (t.numNodes + s.numNodes + 1) →
        2 * t.numNodes + 2 ≤ b → b ≤ 2 * (t.numNodes + s.numNodes + 1) →
        intervalMin H a b = intervalMin Hs (a - (2 * t.numNodes + 2))
          (b - (2 * t.numNodes + 2)) := by
      intro a b ha1 ha2 hb1 hb2
      apply intervalMin_part H Hs 0 (2 * t.numNodes + 2) a b ha1 hb1
      · intro i hi
        rw [Set.mem_uIcc] at hi
        have hi1 : 2 * t.numNodes + 2 ≤ i := by omega
        have hi2 : i ≤ 2 * (t.numNodes + s.numNodes + 1) := by omega
        simpa using getD_contourHeights_node_s ε t s hi1 hi2
      · intro j hj
        rw [Set.mem_uIcc] at hj
        have hj1 : 2 * t.numNodes + 2 ≤ j + (2 * t.numNodes + 2) := by omega
        have hj2 : j + (2 * t.numNodes + 2) ≤
            2 * (t.numNodes + s.numNodes + 1) := by omega
        have h := getD_contourHeights_node_s ε t s hj1 hj2
        have hsub : j + (2 * t.numNodes + 2) - (2 * t.numNodes + 2) = j := by omega
        rw [hsub] at h
        simpa using h.symm
    have hmin_zero : ∀ a b : ℕ, 2 * t.numNodes + 2 ∈ Set.uIcc a b →
        intervalMin H a b = 0 := by
      intro a b hmem
      exact intervalMin_eq_zero_at H a b _ hmem hHp
    have ht_eq : ∀ x : ℕ, 1 ≤ x → x ≤ 2 * t.numNodes + 1 →
        H.getD x 0 = Ht.getD (x - 1) 0 + 1 := by
      intro x hx1 hx2
      exact getD_contourHeights_node_t ε t s hx1 hx2
    have hs_eq : ∀ x : ℕ, 2 * t.numNodes + 2 ≤ x →
        x ≤ 2 * (t.numNodes + s.numNodes + 1) →
        H.getD x 0 = Hs.getD (x - (2 * t.numNodes + 2)) 0 := by
      intro x hx1 hx2
      exact getD_contourHeights_node_s ε t s hx1 hx2
    have hcorner_t : ∀ a b : ℕ, 1 ≤ a → a ≤ 2 * t.numNodes + 1 →
        1 ≤ b → b ≤ 2 * t.numNodes + 1 →
        cornerDist (BinaryTree.node ε t s) a b = cornerDist t (a - 1) (b - 1) := by
      intro a b ha1 ha2 hb1 hb2
      have ha0 : a ≠ 0 := by omega
      have hb0 : b ≠ 0 := by omega
      have hap : a < 2 * t.numNodes + 2 := by omega
      have hbp : b < 2 * t.numNodes + 2 := by omega
      exact cornerDist_node_t_t ε t s ha0 hap hb0 hbp
    have hcorner_s : ∀ a b : ℕ, 2 * t.numNodes + 2 ≤ a →
        a ≤ 2 * (t.numNodes + s.numNodes + 1) →
        2 * t.numNodes + 2 ≤ b → b ≤ 2 * (t.numNodes + s.numNodes + 1) →
        cornerDist (BinaryTree.node ε t s) a b =
          cornerDist s (a - (2 * t.numNodes + 2)) (b - (2 * t.numNodes + 2)) := by
      intro a b ha1 ha2 hb1 hb2
      have ha0 : a ≠ 0 := by omega
      have hb0 : b ≠ 0 := by omega
      have hap : ¬ a < 2 * t.numNodes + 2 := by omega
      have hbp : ¬ b < 2 * t.numNodes + 2 := by omega
      exact cornerDist_node_s_s ε t s ha0 hap hb0 hbp
    have hcorner_cross : ∀ a b : ℕ, 1 ≤ a → a ≤ 2 * t.numNodes + 1 →
        2 * t.numNodes + 2 ≤ b → b ≤ 2 * (t.numNodes + s.numNodes + 1) →
        cornerDist (BinaryTree.node ε t s) a b =
          1 + Ht.getD (a - 1) 0 + Hs.getD (b - (2 * t.numNodes + 2)) 0 := by
      intro a b ha1 ha2 hb1 hb2
      have ha0 : a ≠ 0 := by omega
      have hb0 : b ≠ 0 := by omega
      have hap : a < 2 * t.numNodes + 2 := by omega
      have hbp : ¬ b < 2 * t.numNodes + 2 := by omega
      exact cornerDist_node_t_s ε t s ha0 hap hb0 hbp
    -- main cases
    by_cases ha0 : a = 0
    · subst ha0
      by_cases hb0 : b = 0
      · subst hb0
        have hmin0 : intervalMin H 0 0 = 0 := by
          apply intervalMin_eq_zero_at H 0 0 0
          · simp
          · exact hH0
        rw [hH0, hmin0]
        simp [cornerDist]
      · by_cases hbt : b ≤ 2 * t.numNodes + 1
        · have hb1 : 1 ≤ b := by omega
          have hbH := ht_eq b hb1 hbt
          have hmin0 : intervalMin H 0 b = 0 := by
            apply intervalMin_eq_zero_at H 0 b 0
            · simp
            · exact hH0
          have hcorner : cornerDist (BinaryTree.node ε t s) 0 b =
              1 + Ht.getD (b - 1) 0 := by
            have hbp : b < 2 * t.numNodes + 2 := by omega
            exact cornerDist_node_zero_t ε t s hb0 hbp
          rw [hcorner, hbH, hmin0, hH0]
          omega
        · have hb1 : 2 * t.numNodes + 2 ≤ b := by omega
          have hbH := hs_eq b hb1 hb
          have hmin0 : intervalMin H 0 b = 0 := by
            apply intervalMin_eq_zero_at H 0 b 0
            · simp
            · exact hH0
          have hcorner : cornerDist (BinaryTree.node ε t s) 0 b =
              Hs.getD (b - (2 * t.numNodes + 2)) 0 := by
            have hbp : ¬ b < 2 * t.numNodes + 2 := by omega
            exact cornerDist_node_zero_s ε t s hb0 hbp
          rw [hcorner, hbH, hmin0, hH0]
          omega
    · by_cases hb0 : b = 0
      · subst hb0
        by_cases hat : a ≤ 2 * t.numNodes + 1
        · have ha1 : 1 ≤ a := by omega
          have haH := ht_eq a ha1 hat
          have hmin0 : intervalMin H a 0 = 0 := by
            apply intervalMin_eq_zero_at H a 0 0
            · simp
            · exact hH0
          have hcorner : cornerDist (BinaryTree.node ε t s) a 0 =
              1 + Ht.getD (a - 1) 0 := by
            have hap : a < 2 * t.numNodes + 2 := by omega
            exact cornerDist_node_t_zero ε t s ha0 hap
          rw [hcorner, haH, hmin0, hH0]
          omega
        · have ha1 : 2 * t.numNodes + 2 ≤ a := by omega
          have haH := hs_eq a ha1 ha
          have hmin0 : intervalMin H a 0 = 0 := by
            apply intervalMin_eq_zero_at H a 0 0
            · simp
            · exact hH0
          have hcorner : cornerDist (BinaryTree.node ε t s) a 0 =
              Hs.getD (a - (2 * t.numNodes + 2)) 0 := by
            have hap : ¬ a < 2 * t.numNodes + 2 := by omega
            exact cornerDist_node_s_zero ε t s ha0 hap
          rw [hcorner, haH, hmin0, hH0]
          omega
      · by_cases hat : a ≤ 2 * t.numNodes + 1
        · by_cases hbt : b ≤ 2 * t.numNodes + 1
          · have ha1 : 1 ≤ a := by omega
            have hb1 : 1 ≤ b := by omega
            have haH := ht_eq a ha1 hat
            have hbH := ht_eq b hb1 hbt
            have hmin := hmin_t a b ha1 hat hb1 hbt
            have hcorner := hcorner_t a b ha1 hat hb1 hbt
            have hih := iht (a - 1) (b - 1) (by omega) (by omega)
            rw [hcorner, haH, hbH, hmin, hih]
            dsimp only [H, Ht, Hs]
            omega
          · have ha1 : 1 ≤ a := by omega
            have hb1 : 2 * t.numNodes + 2 ≤ b := by omega
            have haH := ht_eq a ha1 hat
            have hbH := hs_eq b hb1 hb
            have hmin : intervalMin H a b = 0 := by
              apply hmin_zero a b
              rw [Set.mem_uIcc]
              omega
            have hcorner := hcorner_cross a b ha1 hat hb1 hb
            rw [hcorner, haH, hbH, hmin]
            dsimp only [H, Ht, Hs]
            omega
        · have ha1 : 2 * t.numNodes + 2 ≤ a := by omega
          by_cases hbt : b ≤ 2 * t.numNodes + 1
          · have hb1 : 1 ≤ b := by omega
            have haH := hs_eq a ha1 ha
            have hbH := ht_eq b hb1 hbt
            have hmin : intervalMin H a b = 0 := by
              apply hmin_zero a b
              rw [Set.mem_uIcc]
              omega
            have hcorner : cornerDist (BinaryTree.node ε t s) a b =
                1 + Ht.getD (b - 1) 0 + Hs.getD (a - (2 * t.numNodes + 2)) 0 := by
              have ha0' : a ≠ 0 := by omega
              have hb0' : b ≠ 0 := by omega
              have hap : ¬ a < 2 * t.numNodes + 2 := by omega
              have hbp : b < 2 * t.numNodes + 2 := by omega
              exact cornerDist_node_s_t ε t s ha0' hap hb0' hbp
            rw [hcorner, haH, hbH, hmin]
            dsimp only [H, Ht, Hs]
            omega
          · have hb1 : 2 * t.numNodes + 2 ≤ b := by omega
            have haH := hs_eq a ha1 ha
            have hbH := hs_eq b hb1 hb
            have hmin := hmin_s a b ha1 ha hb1 hb
            have hcorner := hcorner_s a b ha1 ha hb1 hb
            have hih := ihs (a - (2 * t.numNodes + 2))
              (b - (2 * t.numNodes + 2)) (by omega) (by omega)
            rw [hcorner, haH, hbH, hmin, hih]

/-- The recursive corner distance on a join is the join of the recursive corner distances. -/
private theorem cornerDist_join (P Q : IncrementTree) (a b : ℕ)
    (ha : a ≤ 2 * (join P Q).numNodes) (hb : b ≤ 2 * (join P Q).numNodes) :
    cornerDist (join P Q) a b =
      if a < 2 * P.numNodes then
        if b < 2 * P.numNodes then cornerDist P a b
        else (contourHeights P 0).getD a 0 + (contourHeights Q 0).getD (b - 2 * P.numNodes) 0
      else
        if b < 2 * P.numNodes then (contourHeights P 0).getD b 0 +
          (contourHeights Q 0).getD (a - 2 * P.numNodes) 0
        else cornerDist Q (a - 2 * P.numNodes) (b - 2 * P.numNodes) := by
  induction P generalizing a b with
  | nil => simp [join]
  | node ε t s _ ihs =>
    simp only [join, BinaryTree.numNodes, numNodes_join] at ha hb
    simp only [join] at ⊢
    by_cases ha0 : a = 0
    · subst a
      by_cases hb0 : b = 0
      · subst b
        simp [cornerDist_node_zero_zero]
      · by_cases hbt : b < 2 * t.numNodes + 2
        · rw [cornerDist_node_zero_t ε t (join s Q) hb0 hbt]
          rw [ite_eq_left (show _ by simp only [BinaryTree.numNodes]; omega),
            ite_eq_left (show _ by simp only [BinaryTree.numNodes]; omega),
            cornerDist_node_zero_t ε t s hb0 hbt]
        · by_cases hbP : b < 2 * (t.numNodes + s.numNodes + 1)
          · have hsub : b - (2 * t.numNodes + 2) < 2 * s.numNodes := by omega
            rw [cornerDist_node_zero_s ε t (join s Q) hb0 (by omega)]
            rw [getD_contourHeights_join_left s Q hsub]
            rw [ite_eq_left (show _ by simp only [BinaryTree.numNodes]; omega),
              ite_eq_left (show _ by simp only [BinaryTree.numNodes]; omega),
              cornerDist_node_zero_s ε t s hb0 (by omega)]
          · have hsub : 2 * s.numNodes ≤ b - (2 * t.numNodes + 2) := by omega
            have hsub2 : b - (2 * t.numNodes + 2) - 2 * s.numNodes =
                b - 2 * (BinaryTree.node ε t s).numNodes := by
              simp only [BinaryTree.numNodes]; omega
            rw [cornerDist_node_zero_s ε t (join s Q) hb0 (by omega)]
            rw [getD_contourHeights_join_right s Q hsub, hsub2]
            rw [ite_eq_left (show _ by simp only [BinaryTree.numNodes]; omega),
              ite_eq_right (show _ by simp only [BinaryTree.numNodes]; omega),
              getD_contourHeights_zero (BinaryTree.node ε t s), zero_add]
    · by_cases hb0 : b = 0
      · subst b
        by_cases hat : a < 2 * t.numNodes + 2
        · rw [cornerDist_node_t_zero ε t (join s Q) ha0 hat]
          rw [ite_eq_left (show _ by simp only [BinaryTree.numNodes]; omega),
            ite_eq_left (show _ by simp only [BinaryTree.numNodes]; omega),
            cornerDist_node_t_zero ε t s ha0 hat]
        · by_cases haP : a < 2 * (t.numNodes + s.numNodes + 1)
          · have hsub : a - (2 * t.numNodes + 2) < 2 * s.numNodes := by omega
            rw [cornerDist_node_s_zero ε t (join s Q) ha0 (by omega)]
            rw [getD_contourHeights_join_left s Q hsub]
            rw [ite_eq_left (show _ by simp only [BinaryTree.numNodes]; omega),
              ite_eq_left (show _ by simp only [BinaryTree.numNodes]; omega),
              cornerDist_node_s_zero ε t s ha0 (by omega)]
          · have hsub : 2 * s.numNodes ≤ a - (2 * t.numNodes + 2) := by omega
            have hsub2 : a - (2 * t.numNodes + 2) - 2 * s.numNodes =
                a - 2 * (BinaryTree.node ε t s).numNodes := by
              simp only [BinaryTree.numNodes]; omega
            rw [cornerDist_node_s_zero ε t (join s Q) ha0 (by omega)]
            rw [getD_contourHeights_join_right s Q hsub, hsub2]
            rw [ite_eq_right (show _ by simp only [BinaryTree.numNodes]; omega),
              ite_eq_left (show _ by simp only [BinaryTree.numNodes]; omega),
              getD_contourHeights_zero (BinaryTree.node ε t s), zero_add]
      · by_cases hat : a < 2 * t.numNodes + 2 <;>
          by_cases hbt : b < 2 * t.numNodes + 2
        · rw [cornerDist_node_t_t ε t (join s Q) ha0 hat hb0 hbt]
          rw [ite_eq_left (show _ by simp only [BinaryTree.numNodes]; omega),
            ite_eq_left (show _ by simp only [BinaryTree.numNodes]; omega),
            cornerDist_node_t_t ε t s ha0 hat hb0 hbt]
        · by_cases hbP : b < 2 * (t.numNodes + s.numNodes + 1)
          · have hsub : b - (2 * t.numNodes + 2) < 2 * s.numNodes := by omega
            rw [cornerDist_node_t_s ε t (join s Q) ha0 hat hb0 (by omega)]
            rw [getD_contourHeights_join_left s Q hsub]
            rw [ite_eq_left (show _ by simp only [BinaryTree.numNodes]; omega),
              ite_eq_left (show _ by simp only [BinaryTree.numNodes]; omega),
              cornerDist_node_t_s ε t s ha0 hat hb0 (by omega)]
          · have hsub : 2 * s.numNodes ≤ b - (2 * t.numNodes + 2) := by omega
            have hsub2 : b - (2 * t.numNodes + 2) - 2 * s.numNodes =
                b - 2 * (BinaryTree.node ε t s).numNodes := by
              simp only [BinaryTree.numNodes]; omega
            rw [cornerDist_node_t_s ε t (join s Q) ha0 hat hb0 (by omega)]
            rw [getD_contourHeights_join_right s Q hsub, hsub2]
            rw [ite_eq_left (show _ by simp only [BinaryTree.numNodes]; omega),
              ite_eq_right (show _ by simp only [BinaryTree.numNodes]; omega)]
            have hget : (contourHeights (BinaryTree.node ε t s) 0).getD a 0 =
                1 + (contourHeights t 0).getD (a - 1) 0 := by
              have h := getD_contourHeights_node_t ε t s (i := a) (by omega) (by omega)
              simpa [add_comm] using h
            rw [hget]
        · by_cases haP : a < 2 * (t.numNodes + s.numNodes + 1)
          · have hsub : a - (2 * t.numNodes + 2) < 2 * s.numNodes := by omega
            rw [cornerDist_node_s_t ε t (join s Q) ha0 (by omega) hb0 hbt]
            rw [getD_contourHeights_join_left s Q hsub]
            rw [ite_eq_left (show _ by simp only [BinaryTree.numNodes]; omega),
              ite_eq_left (show _ by simp only [BinaryTree.numNodes]; omega),
              cornerDist_node_s_t ε t s ha0 (by omega) hb0 hbt]
          · have hsub : 2 * s.numNodes ≤ a - (2 * t.numNodes + 2) := by omega
            have hsub2 : a - (2 * t.numNodes + 2) - 2 * s.numNodes =
                a - 2 * (BinaryTree.node ε t s).numNodes := by
              simp only [BinaryTree.numNodes]; omega
            rw [cornerDist_node_s_t ε t (join s Q) ha0 (by omega) hb0 hbt]
            rw [getD_contourHeights_join_right s Q hsub, hsub2]
            rw [ite_eq_right (show _ by simp only [BinaryTree.numNodes]; omega),
              ite_eq_left (show _ by simp only [BinaryTree.numNodes]; omega)]
            have hget : (contourHeights (BinaryTree.node ε t s) 0).getD b 0 =
                1 + (contourHeights t 0).getD (b - 1) 0 := by
              have h := getD_contourHeights_node_t ε t s (i := b) (by omega) (by omega)
              simpa [add_comm] using h
            rw [hget]
        · by_cases haP : a < 2 * (t.numNodes + s.numNodes + 1) <;>
            by_cases hbP : b < 2 * (t.numNodes + s.numNodes + 1)
          · have hsubA : a - (2 * t.numNodes + 2) < 2 * s.numNodes := by omega
            have hsubB : b - (2 * t.numNodes + 2) < 2 * s.numNodes := by omega
            rw [cornerDist_node_s_s ε t (join s Q) ha0 (by omega) hb0 (by omega)]
            have hih := ihs (a - (2 * t.numNodes + 2)) (b - (2 * t.numNodes + 2))
              (by rw [numNodes_join]; omega) (by rw [numNodes_join]; omega)
            simp only [ite_eq_left hsubA, ite_eq_left hsubB] at hih
            rw [hih,
              ite_eq_left (show _ by simp only [BinaryTree.numNodes]; omega),
              ite_eq_left (show _ by simp only [BinaryTree.numNodes]; omega),
              cornerDist_node_s_s ε t s ha0 (by omega) hb0 (by omega)]
          · have hsubA : a - (2 * t.numNodes + 2) < 2 * s.numNodes := by omega
            have hsubB : 2 * s.numNodes ≤ b - (2 * t.numNodes + 2) := by omega
            have hsubB2 : b - (2 * t.numNodes + 2) - 2 * s.numNodes =
                b - 2 * (BinaryTree.node ε t s).numNodes := by
              simp only [BinaryTree.numNodes]; omega
            rw [cornerDist_node_s_s ε t (join s Q) ha0 (by omega) hb0 (by omega)]
            have hih := ihs (a - (2 * t.numNodes + 2)) (b - (2 * t.numNodes + 2))
              (by rw [numNodes_join]; omega) (by rw [numNodes_join]; omega)
            simp only [ite_eq_left hsubA, ite_eq_right (not_lt.mpr hsubB), hsubB2] at hih
            rw [hih,
              ite_eq_left (show _ by simp only [BinaryTree.numNodes]; omega),
              ite_eq_right (show _ by simp only [BinaryTree.numNodes]; omega)]
            have hget : (contourHeights (BinaryTree.node ε t s) 0).getD a 0 =
                (contourHeights s 0).getD (a - (2 * t.numNodes + 2)) 0 := by
              have h := getD_contourHeights_node_s ε t s (i := a) (by omega) (by omega)
              exact h
            rw [hget]
          · have hsubA : 2 * s.numNodes ≤ a - (2 * t.numNodes + 2) := by omega
            have hsubB : b - (2 * t.numNodes + 2) < 2 * s.numNodes := by omega
            have hsubA2 : a - (2 * t.numNodes + 2) - 2 * s.numNodes =
                a - 2 * (BinaryTree.node ε t s).numNodes := by
              simp only [BinaryTree.numNodes]; omega
            rw [cornerDist_node_s_s ε t (join s Q) ha0 (by omega) hb0 (by omega)]
            have hih := ihs (a - (2 * t.numNodes + 2)) (b - (2 * t.numNodes + 2))
              (by rw [numNodes_join]; omega) (by rw [numNodes_join]; omega)
            simp only [ite_eq_right (not_lt.mpr hsubA), hsubA2, ite_eq_left hsubB] at hih
            rw [hih,
              ite_eq_right (show _ by simp only [BinaryTree.numNodes]; omega),
              ite_eq_left (show _ by simp only [BinaryTree.numNodes]; omega)]
            have hget : (contourHeights (BinaryTree.node ε t s) 0).getD b 0 =
                (contourHeights s 0).getD (b - (2 * t.numNodes + 2)) 0 := by
              have h := getD_contourHeights_node_s ε t s (i := b) (by omega) (by omega)
              exact h
            rw [hget]
          · have hsubA : 2 * s.numNodes ≤ a - (2 * t.numNodes + 2) := by omega
            have hsubB : 2 * s.numNodes ≤ b - (2 * t.numNodes + 2) := by omega
            have hsubA2 : a - (2 * t.numNodes + 2) - 2 * s.numNodes =
                a - 2 * (BinaryTree.node ε t s).numNodes := by
              simp only [BinaryTree.numNodes]; omega
            have hsubB2 : b - (2 * t.numNodes + 2) - 2 * s.numNodes =
                b - 2 * (BinaryTree.node ε t s).numNodes := by
              simp only [BinaryTree.numNodes]; omega
            rw [cornerDist_node_s_s ε t (join s Q) ha0 (by omega) hb0 (by omega)]
            have hih := ihs (a - (2 * t.numNodes + 2)) (b - (2 * t.numNodes + 2))
              (by rw [numNodes_join]; omega) (by rw [numNodes_join]; omega)
            simp only [ite_eq_right (not_lt.mpr hsubA),
              ite_eq_right (not_lt.mpr hsubB),
              hsubA2, hsubB2] at hih
            rw [hih, ite_eq_right (show _ by simp only [BinaryTree.numNodes]; omega),
              ite_eq_right (show _ by simp only [BinaryTree.numNodes]; omega)]

/-- The interval minimum is symmetric in its endpoints. -/
private theorem intervalMin_comm (H : List ℕ) (a b : ℕ) :
    intervalMin H a b = intervalMin H b a := by
  apply le_antisymm
  · obtain ⟨i, hi, hHi⟩ := intervalMin_mem H b a
    have hi' : i ∈ Set.uIcc a b := by rwa [Set.uIcc_comm] at hi
    have hle := intervalMin_le H a b i hi'
    rw [hHi] at hle
    exact hle
  · obtain ⟨i, hi, hHi⟩ := intervalMin_mem H a b
    have hi' : i ∈ Set.uIcc b a := by rwa [Set.uIcc_comm] at hi
    have hle := intervalMin_le H b a i hi'
    rw [hHi] at hle
    exact hle

/-- The recursive corner distance is symmetric. -/
private theorem cornerDist_comm (T : IncrementTree) (a b : ℕ)
    (ha : a ≤ 2 * T.numNodes) (hb : b ≤ 2 * T.numNodes) :
    cornerDist T a b = cornerDist T b a := by
  rw [cornerDist_eq_treeDist T a b ha hb, cornerDist_eq_treeDist T b a hb ha,
    intervalMin_comm]
  omega

/-- The corner distance from a corner to itself is zero. -/
private theorem cornerDist_self (T : IncrementTree) (a : ℕ)
    (ha : a ≤ 2 * T.numNodes) : cornerDist T a a = 0 := by
  rw [cornerDist_eq_treeDist T a a ha ha]
  have hmin : intervalMin (contourHeights T 0) a a = (contourHeights T 0).getD a 0 := by
    apply le_antisymm
    · simpa using intervalMin_le (contourHeights T 0) a a a (by simp)
    · obtain ⟨i, hi, hHi⟩ := intervalMin_mem (contourHeights T 0) a a
      rw [Set.mem_uIcc] at hi
      have hia : i = a := by omega
      rw [hia] at hHi
      omega
  rw [hmin]
  omega

/-- The distance from a corner to the root corner is its contour height. -/
private theorem cornerDist_to_root (T : IncrementTree) (a : ℕ)
    (ha : a ≤ 2 * T.numNodes) :
    cornerDist T a 0 = (contourHeights T 0).getD a 0 := by
  rw [cornerDist_eq_treeDist T a 0 ha (Nat.zero_le _)]
  have h0 : (contourHeights T 0).getD 0 0 = 0 := getD_contourHeights_zero T
  have hmin : intervalMin (contourHeights T 0) a 0 = 0 := by
    apply intervalMin_eq_zero_at _ a 0 0
    · simp
    · exact h0
  rw [hmin, h0]
  omega

/-- The distance from a corner to the final root corner is its contour height. -/
private theorem cornerDist_to_last (T : IncrementTree) (a : ℕ)
    (ha : a ≤ 2 * T.numNodes) :
    cornerDist T a (2 * T.numNodes) = (contourHeights T 0).getD a 0 := by
  rw [cornerDist_eq_treeDist T a (2 * T.numNodes) ha (le_refl _)]
  have hlast : (contourHeights T 0).getD (2 * T.numNodes) 0 = 0 :=
    getD_contourHeights_last T
  have hmin : intervalMin (contourHeights T 0) a (2 * T.numNodes) = 0 := by
    apply intervalMin_eq_zero_at _ a (2 * T.numNodes) (2 * T.numNodes)
    · simp
    · exact hlast
  rw [hmin, hlast]
  omega

/-- Rerooting shifts the corner indices by one. -/
private theorem cornerDist_shift (T : IncrementTree) (hT : 1 ≤ T.numNodes)
    (a b : ℕ) (ha : a ≤ 2 * T.numNodes) (hb : b ≤ 2 * T.numNodes) :
    cornerDist (shift T) a b =
      cornerDist T ((a + 1) % (2 * T.numNodes)) ((b + 1) % (2 * T.numNodes)) := by
  cases T with
  | nil => simp only [BinaryTree.numNodes] at hT; omega
  | node ε t s =>
    let X : IncrementTree := BinaryTree.node (-ε) s .nil
    simp only [BinaryTree.numNodes] at ha hb
    change cornerDist (join t X) a b =
      cornerDist (BinaryTree.node ε t s)
        ((a + 1) % (2 * (t.numNodes + s.numNodes + 1)))
        ((b + 1) % (2 * (t.numNodes + s.numNodes + 1)))
    generalize hM : 2 * (t.numNodes + s.numNodes + 1) = M at ha hb ⊢
    have hMge2 : 2 ≤ M := by omega
    have hXnum : X.numNodes = s.numNodes + 1 := by simp [X, BinaryTree.numNodes]
    have hMX : 2 * (join t X).numNodes = M := by
      rw [← hM]
      simp [numNodes_join, hXnum]
      omega
    have hX0 : (contourHeights X 0).getD 0 0 = 0 := getD_contourHeights_zero X
    have hXt : ∀ k : ℕ, 1 ≤ k → k ≤ 2 * s.numNodes + 1 →
        (contourHeights X 0).getD k 0 =
          (contourHeights s 0).getD (k - 1) 0 + 1 := by
      intro k hk1 hk2
      exact getD_contourHeights_node_t (-ε) s .nil hk1 hk2
    have hXlast : (contourHeights X 0).getD (2 * s.numNodes + 2) 0 = 0 := by
      have h := getD_contourHeights_node_s (-ε) s .nil (i := 2 * s.numNodes + 2)
        le_rfl (by omega)
      have hsub : 2 * s.numNodes + 2 - (2 * s.numNodes + 2) = 0 := by omega
      rw [hsub] at h
      rw [h, getD_contourHeights_zero .nil]
    have htlast : (contourHeights t 0).getD (2 * t.numNodes) 0 = 0 :=
      getD_contourHeights_last t
    have hmain : ∀ a b : ℕ, a ≤ b → a ≤ M → b ≤ M →
        cornerDist (join t X) a b =
          cornerDist (BinaryTree.node ε t s) ((a + 1) % M) ((b + 1) % M) := by
      intro a b hab ha hb
      have haJ : a ≤ 2 * (join t X).numNodes := by rw [hMX]; exact ha
      have hbJ : b ≤ 2 * (join t X).numNodes := by rw [hMX]; exact hb
      rw [cornerDist_join t X a b haJ hbJ]
      by_cases hbp : b < 2 * t.numNodes
      · have hap : a < 2 * t.numNodes := by omega
        rw [ite_eq_left (by omega), ite_eq_left (by omega)]
        have hma : (a + 1) % M = a + 1 := Nat.mod_eq_of_lt (by omega)
        have hmb : (b + 1) % M = b + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hma, hmb]
        rw [cornerDist_node_t_t ε t s (by omega) (by omega) (by omega) (by omega)]
        simp only [Nat.add_sub_cancel]
      · by_cases hap : a < 2 * t.numNodes
        · rw [ite_eq_left (by omega), ite_eq_right (by omega)]
          by_cases hbP0 : b = 2 * t.numNodes
          · have hsub : b - 2 * t.numNodes = 0 := by omega
            have hmb : (b + 1) % M = 2 * t.numNodes + 1 := by
              rw [show b + 1 = 2 * t.numNodes + 1 by omega]
              exact Nat.mod_eq_of_lt (by omega)
            rw [hsub, hX0, add_zero]
            rw [show (a + 1) % M = a + 1 from Nat.mod_eq_of_lt (by omega), hmb]
            rw [cornerDist_node_t_t ε t s (by omega) (by omega) (by omega) (by omega)]
            simp only [Nat.add_sub_cancel]
            rw [cornerDist_to_last t a (by omega)]
          · by_cases hbEnd : b = M
            · have hsub : b - 2 * t.numNodes = 2 * s.numNodes + 2 := by omega
              have hmb : (b + 1) % M = 1 := by
                rw [show b + 1 = 1 + M by omega, Nat.add_mod_right]
                exact Nat.mod_eq_of_lt (by omega)
              rw [hsub, hXlast, add_zero]
              rw [show (a + 1) % M = a + 1 from Nat.mod_eq_of_lt (by omega), hmb]
              rw [cornerDist_node_t_t ε t s (by omega) (by omega) (by omega) (by omega)]
              simp only [Nat.add_sub_cancel]
              rw [cornerDist_to_root t a (by omega)]
            · by_cases hbWrap : b = M - 1
              · have hsub : b - 2 * t.numNodes = 2 * s.numNodes + 1 := by omega
                have hXk : (contourHeights X 0).getD (2 * s.numNodes + 1) 0 = 1 := by
                  have h := hXt (2 * s.numNodes + 1) (by omega) le_rfl
                  have hsub' : 2 * s.numNodes + 1 - 1 = 2 * s.numNodes := by omega
                  rw [hsub', getD_contourHeights_last s] at h
                  omega
                have hmb : (b + 1) % M = 0 := by
                  rw [show b + 1 = M by omega, Nat.mod_self]
                rw [hsub, hXk]
                rw [show (a + 1) % M = a + 1 from Nat.mod_eq_of_lt (by omega), hmb]
                rw [cornerDist_node_t_zero ε t s (by omega) (by omega)]
                simp only [Nat.add_sub_cancel]
                omega
              · have hk1 : 1 ≤ b - 2 * t.numNodes := by omega
                have hk2 : b - 2 * t.numNodes ≤ 2 * s.numNodes := by omega
                have hXk := hXt (b - 2 * t.numNodes) hk1 (by omega)
                have hfa : (a + 1) % M = a + 1 := Nat.mod_eq_of_lt (by omega)
                have hfb : (b + 1) % M =
                    2 * t.numNodes + 2 + (b - 2 * t.numNodes - 1) := by
                  rw [Nat.mod_eq_of_lt (by omega)]
                  omega
                rw [hXk, hfa, hfb]
                rw [cornerDist_node_t_s ε t s (by omega) (by omega) (by omega) (by omega)]
                simp only [Nat.add_sub_cancel]
                have hsub : 2 * t.numNodes + 2 + (b - 2 * t.numNodes - 1) -
                    (2 * t.numNodes + 2) = b - 2 * t.numNodes - 1 := by omega
                rw [hsub]
                omega
        · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
          have ha2 : 2 * t.numNodes ≤ a := by omega
          have hb2 : 2 * t.numNodes ≤ b := by omega
          by_cases hkb0 : b = 2 * t.numNodes
          · have hka0 : a = 2 * t.numNodes := by omega
            have hfa : (a + 1) % M = 2 * t.numNodes + 1 := by
              rw [show a + 1 = 2 * t.numNodes + 1 by omega]
              exact Nat.mod_eq_of_lt (by omega)
            have hfb : (b + 1) % M = 2 * t.numNodes + 1 := by
              rw [show b + 1 = 2 * t.numNodes + 1 by omega]
              exact Nat.mod_eq_of_lt (by omega)
            rw [show a - 2 * t.numNodes = 0 by omega,
              show b - 2 * t.numNodes = 0 by omega, hfa, hfb]
            rw [cornerDist_self X 0 (Nat.zero_le _)]
            rw [cornerDist_self (BinaryTree.node ε t s) (2 * t.numNodes + 1)
              (by simp only [BinaryTree.numNodes]; omega)]
          · by_cases hkbEnd : b = M
            · have hkb : b - 2 * t.numNodes = 2 * s.numNodes + 2 := by omega
              have hfb : (b + 1) % M = 1 := by
                rw [show b + 1 = 1 + M by omega, Nat.add_mod_right]
                exact Nat.mod_eq_of_lt (by omega)
              have hka_le : a - 2 * t.numNodes ≤ 2 * s.numNodes + 2 := by omega
              by_cases hka0 : a = 2 * t.numNodes
              · have hfa : (a + 1) % M = 2 * t.numNodes + 1 := by
                  rw [show a + 1 = 2 * t.numNodes + 1 by omega]
                  exact Nat.mod_eq_of_lt (by omega)
                rw [show a - 2 * t.numNodes = 0 by omega, hkb, hfa, hfb]
                rw [cornerDist_node_zero_s (-ε) s .nil (by omega) (by omega)]
                rw [show 2 * s.numNodes + 2 - (2 * s.numNodes + 2) = 0 by omega,
                  getD_contourHeights_zero .nil]
                rw [cornerDist_node_t_t ε t s (by omega) (by omega) (by omega) (by omega)]
                simp only [Nat.add_sub_cancel]
                rw [cornerDist_to_root t (2 * t.numNodes) (le_refl _), htlast]
              · by_cases hkaMid : a - 2 * t.numNodes ≤ 2 * s.numNodes
                · have hka : 1 ≤ a - 2 * t.numNodes := by omega
                  have hfa : (a + 1) % M =
                      2 * t.numNodes + 2 + (a - 2 * t.numNodes - 1) := by
                    rw [Nat.mod_eq_of_lt (by omega)]
                    omega
                  rw [hkb, hfa, hfb]
                  rw [cornerDist_node_t_s (-ε) s .nil (by omega) (by omega)
                    (by omega) (by omega)]
                  rw [show 2 * s.numNodes + 2 - (2 * s.numNodes + 2) = 0 by omega,
                    getD_contourHeights_zero .nil, add_zero]
                  rw [cornerDist_node_s_t ε t s (by omega) (by omega) (by omega) (by omega)]
                  have hsub : 2 * t.numNodes + 2 + (a - 2 * t.numNodes - 1) -
                      (2 * t.numNodes + 2) = a - 2 * t.numNodes - 1 := by omega
                  rw [hsub, getD_contourHeights_zero t, add_zero]
                · by_cases hkaWrap : a = M - 1
                  · have hka : a - 2 * t.numNodes = 2 * s.numNodes + 1 := by omega
                    have hfa : (a + 1) % M = 0 := by
                      rw [show a + 1 = M by omega, Nat.mod_self]
                    rw [hka, hkb, hfa, hfb]
                    rw [cornerDist_node_t_s (-ε) s .nil (by omega) (by omega)
                      (by omega) (by omega)]
                    rw [show 2 * s.numNodes + 2 - (2 * s.numNodes + 2) = 0 by omega,
                      getD_contourHeights_zero .nil, add_zero,
                      show 2 * s.numNodes + 1 - 1 = 2 * s.numNodes by omega,
                      getD_contourHeights_last s]
                    rw [cornerDist_node_zero_t ε t s (by omega) (by omega),
                      getD_contourHeights_zero t]
                  · have hka : a = M := by omega
                    have hfa : (M + 1) % M = 1 := by
                      rw [show M + 1 = 1 + M by omega, Nat.add_mod_right]
                      exact Nat.mod_eq_of_lt (by omega)
                    rw [hka, hkb, hfa, hfb]
                    rw [cornerDist_node_s_s (-ε) s .nil (by omega) (by omega)
                      (by omega) (by omega)]
                    rw [show M - 2 * t.numNodes - (2 * s.numNodes + 2) = 0 by omega,
                      Nat.sub_self]
                    rw [show cornerDist BinaryTree.nil 0 0 = 0 from rfl]
                    rw [cornerDist_self (BinaryTree.node ε t s) 1
                      (by simp only [BinaryTree.numNodes]; omega)]
            · by_cases hkbWrap : b = M - 1
              · have hkb : b - 2 * t.numNodes = 2 * s.numNodes + 1 := by omega
                have hfb : (b + 1) % M = 0 := by
                  rw [show b + 1 = M by omega, Nat.mod_self]
                have hka_le : a - 2 * t.numNodes ≤ 2 * s.numNodes + 1 := by omega
                by_cases hka0 : a = 2 * t.numNodes
                · have hfa : (a + 1) % M = 2 * t.numNodes + 1 := by
                    rw [show a + 1 = 2 * t.numNodes + 1 by omega]
                    exact Nat.mod_eq_of_lt (by omega)
                  rw [show a - 2 * t.numNodes = 0 by omega, hkb, hfa, hfb]
                  rw [cornerDist_node_zero_t (-ε) s .nil (by omega) (by omega)]
                  rw [show 2 * s.numNodes + 1 - 1 = 2 * s.numNodes by omega,
                    getD_contourHeights_last s]
                  rw [cornerDist_node_t_zero ε t s (by omega) (by omega)]
                  simp only [Nat.add_sub_cancel]
                  rw [htlast]
                · by_cases hkaMid : a - 2 * t.numNodes ≤ 2 * s.numNodes
                  · have hka : 1 ≤ a - 2 * t.numNodes := by omega
                    have hfa : (a + 1) % M =
                        2 * t.numNodes + 2 + (a - 2 * t.numNodes - 1) := by
                      rw [Nat.mod_eq_of_lt (by omega)]
                      omega
                    rw [hkb, hfa, hfb]
                    rw [cornerDist_node_t_t (-ε) s .nil (by omega) (by omega)
                      (by omega) (by omega)]
                    simp only [Nat.add_sub_cancel]
                    rw [cornerDist_node_s_zero ε t s (by omega) (by omega)]
                    have hsub : 2 * t.numNodes + 2 + (a - 2 * t.numNodes - 1) -
                        (2 * t.numNodes + 2) = a - 2 * t.numNodes - 1 := by omega
                    rw [hsub, cornerDist_to_last s (a - 2 * t.numNodes - 1) (by omega)]
                  · have hka : a = M - 1 := by omega
                    have hfa : (a + 1) % M = 0 := by
                      rw [show a + 1 = M by omega, Nat.mod_self]
                    rw [show a - 2 * t.numNodes = 2 * s.numNodes + 1 by omega, hkb, hfa, hfb]
                    rw [cornerDist_self X (2 * s.numNodes + 1) (by rw [hXnum]; omega)]
                    rw [cornerDist_self (BinaryTree.node ε t s) 0 (Nat.zero_le _)]
              · -- middle: b ≤ M - 2 and b > 2*t.numNodes
                have hkb_pos : 1 ≤ b - 2 * t.numNodes := by omega
                have hkb_le : b - 2 * t.numNodes ≤ 2 * s.numNodes := by omega
                have hfb : (b + 1) % M =
                    2 * t.numNodes + 2 + (b - 2 * t.numNodes - 1) := by
                  rw [Nat.mod_eq_of_lt (by omega)]
                  omega
                by_cases hka0 : a = 2 * t.numNodes
                · have hfa : (a + 1) % M = 2 * t.numNodes + 1 := by
                    rw [show a + 1 = 2 * t.numNodes + 1 by omega]
                    exact Nat.mod_eq_of_lt (by omega)
                  rw [show a - 2 * t.numNodes = 0 by omega, hfa, hfb]
                  rw [cornerDist_node_zero_t (-ε) s .nil (by omega) (by omega)]
                  rw [cornerDist_node_t_s ε t s (by omega) (by omega) (by omega) (by omega)]
                  simp only [Nat.add_sub_cancel]
                  rw [htlast]
                  have hsub : 2 * t.numNodes + 2 + (b - 2 * t.numNodes - 1) -
                      (2 * t.numNodes + 2) = b - 2 * t.numNodes - 1 := by omega
                  rw [hsub]
                · have hka_lt : a - 2 * t.numNodes ≤ 2 * s.numNodes := by omega
                  have hka_pos : 1 ≤ a - 2 * t.numNodes := by omega
                  have hfa : (a + 1) % M =
                      2 * t.numNodes + 2 + (a - 2 * t.numNodes - 1) := by
                    rw [Nat.mod_eq_of_lt (by omega)]
                    omega
                  rw [hfa, hfb]
                  rw [cornerDist_node_t_t (-ε) s .nil (by omega) (by omega)
                    (by omega) (by omega)]
                  rw [cornerDist_node_s_s ε t s (by omega) (by omega) (by omega) (by omega)]
                  have hsubA : 2 * t.numNodes + 2 + (a - 2 * t.numNodes - 1) -
                      (2 * t.numNodes + 2) = a - 2 * t.numNodes - 1 := by omega
                  have hsubB : 2 * t.numNodes + 2 + (b - 2 * t.numNodes - 1) -
                      (2 * t.numNodes + 2) = b - 2 * t.numNodes - 1 := by omega
                  rw [hsubA, hsubB]
    by_cases hab : a ≤ b
    · exact hmain a b hab ha hb
    · have hba : b ≤ a := by omega
      have h1 := hmain b a hba (by omega) (by omega)
      have hcommU : cornerDist (join t X) a b = cornerDist (join t X) b a := by
        apply cornerDist_comm
        · rw [hMX]; exact ha
        · rw [hMX]; exact hb
      have hmodA : (a + 1) % M < M := Nat.mod_lt _ (by omega)
      have hmodB : (b + 1) % M < M := Nat.mod_lt _ (by omega)
      have hcommT : cornerDist (BinaryTree.node ε t s) ((b + 1) % M) ((a + 1) % M) =
          cornerDist (BinaryTree.node ε t s) ((a + 1) % M) ((b + 1) % M) := by
        apply cornerDist_comm
        · simp only [BinaryTree.numNodes]; omega
        · simp only [BinaryTree.numNodes]; omega
      rw [hcommU, h1, hcommT]

/-- Reducing a corner index modulo the number of corners. -/
private theorem cornerDist_mod_left (T : IncrementTree) (a b : ℕ)
    (ha : a ≤ 2 * T.numNodes) (hb : b ≤ 2 * T.numNodes) :
    cornerDist T (a % (2 * T.numNodes)) b = cornerDist T a b := by
  by_cases hlt : a < 2 * T.numNodes
  · rw [Nat.mod_eq_of_lt hlt]
  · have heq : a = 2 * T.numNodes := by omega
    subst heq
    rw [Nat.mod_self]
    rw [cornerDist_eq_treeDist T 0 b (Nat.zero_le _) hb,
      cornerDist_eq_treeDist T (2 * T.numNodes) b (le_refl _) hb]
    have h0 : (contourHeights T 0).getD 0 0 = 0 := getD_contourHeights_zero T
    have hlast : (contourHeights T 0).getD (2 * T.numNodes) 0 = 0 :=
      getD_contourHeights_last T
    have hmin0 : intervalMin (contourHeights T 0) 0 b = 0 := by
      apply intervalMin_eq_zero_at _ 0 b 0 (by simp) h0
    have hminm : intervalMin (contourHeights T 0) (2 * T.numNodes) b = 0 := by
      apply intervalMin_eq_zero_at _ (2 * T.numNodes) b (2 * T.numNodes) (by simp) hlast
    rw [hmin0, hminm, h0, hlast]

/-- Reducing a corner index modulo the number of corners, on the right. -/
private theorem cornerDist_mod_right (T : IncrementTree) (a b : ℕ)
    (ha : a ≤ 2 * T.numNodes) (hb : b ≤ 2 * T.numNodes) :
    cornerDist T a (b % (2 * T.numNodes)) = cornerDist T a b := by
  have hb' : b % (2 * T.numNodes) ≤ 2 * T.numNodes :=
    le_trans (Nat.mod_le b (2 * T.numNodes)) hb
  rw [cornerDist_comm T a (b % (2 * T.numNodes)) ha hb',
    cornerDist_mod_left T b a hb ha, cornerDist_comm T b a hb ha]

/-- The distance from the root corner is the contour height. -/
private theorem cornerDist_from_root (T : IncrementTree) (j : ℕ)
    (hj : j ≤ 2 * T.numNodes) :
    cornerDist T 0 j = (contourHeights T 0).getD j 0 := by
  rw [cornerDist_comm T 0 j (Nat.zero_le _) hj, cornerDist_to_root T j hj]

/-- A modular arithmetic identity for iterating a cyclic shift. -/
private theorem add_mod_succ (k a m : ℕ) :
    (k + (a + 1) % m) % m = (k + 1 + a) % m := by
  rw [Nat.add_mod_mod]
  congr 1
  omega

/-- Iterating the rerooting shifts corner distances by the number of steps. -/
private theorem cornerDist_iterate_shift (T : IncrementTree) (hT : 1 ≤ T.numNodes)
    (k a b : ℕ) (ha : a ≤ 2 * T.numNodes) (hb : b ≤ 2 * T.numNodes) :
    cornerDist (shift^[k] T) a b =
      cornerDist T ((k + a) % (2 * T.numNodes)) ((k + b) % (2 * T.numNodes)) := by
  induction k generalizing a b with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Nat.zero_add]
    have hb' : b % (2 * T.numNodes) ≤ 2 * T.numNodes :=
      le_trans (Nat.mod_le _ _) hb
    rw [cornerDist_mod_left T a (b % (2 * T.numNodes)) ha hb',
      cornerDist_mod_right T a b ha hb]
  | succ k ih =>
    have hnum : (shift^[k] T).numNodes = T.numNodes := numNodes_iterate_shift T k
    have hUpos : 1 ≤ (shift^[k] T).numNodes := by rw [hnum]; exact hT
    rw [Function.iterate_succ_apply']
    rw [cornerDist_shift (shift^[k] T) hUpos a b (by rw [hnum]; exact ha)
      (by rw [hnum]; exact hb), hnum]
    have hm : 0 < 2 * T.numNodes := by omega
    have ha' : (a + 1) % (2 * T.numNodes) ≤ 2 * T.numNodes :=
      Nat.le_of_lt (Nat.mod_lt _ hm)
    have hb' : (b + 1) % (2 * T.numNodes) ≤ 2 * T.numNodes :=
      Nat.le_of_lt (Nat.mod_lt _ hm)
    rw [ih ((a + 1) % (2 * T.numNodes)) ((b + 1) % (2 * T.numNodes)) ha' hb']
    rw [add_mod_succ k a (2 * T.numNodes), add_mod_succ k b (2 * T.numNodes)]

/-- The heights of the rerooted tree are the distances to the new root in the tree. -/
theorem exists_getD_contourHeights_iterate_shift (T : IncrementTree) (hT : 1 ≤ T.numNodes)
    (k j : ℕ) (hj : j ≤ 2 * T.numNodes) :
    ∃ i ∈ Set.uIcc (k % (2 * T.numNodes)) ((k + j) % (2 * T.numNodes)),
      (∀ i' ∈ Set.uIcc (k % (2 * T.numNodes)) ((k + j) % (2 * T.numNodes)),
        (T.contourHeights 0).getD i 0 ≤ (T.contourHeights 0).getD i' 0) ∧
      ((shift^[k] T).contourHeights 0).getD j 0 +
          2 * (T.contourHeights 0).getD i 0 =
        (T.contourHeights 0).getD (k % (2 * T.numNodes)) 0 +
          (T.contourHeights 0).getD ((k + j) % (2 * T.numNodes)) 0 := by
  have hm : 0 < 2 * T.numNodes := by omega
  have ha : k % (2 * T.numNodes) ≤ 2 * T.numNodes :=
    Nat.le_of_lt (Nat.mod_lt _ hm)
  have hb : (k + j) % (2 * T.numNodes) ≤ 2 * T.numNodes :=
    Nat.le_of_lt (Nat.mod_lt _ hm)
  have hU : (shift^[k] T).numNodes = T.numNodes := numNodes_iterate_shift T k
  have hjU : j ≤ 2 * (shift^[k] T).numNodes := by rw [hU]; exact hj
  have hheight : ((shift^[k] T).contourHeights 0).getD j 0 =
      cornerDist T (k % (2 * T.numNodes)) ((k + j) % (2 * T.numNodes)) := by
    rw [← cornerDist_from_root (shift^[k] T) j hjU]
    rw [cornerDist_iterate_shift T hT k 0 j (Nat.zero_le _) (by omega)]
    simp only [Nat.add_zero]
  have hdist := cornerDist_eq_treeDist T (k % (2 * T.numNodes))
    ((k + j) % (2 * T.numNodes)) ha hb
  obtain ⟨i, hi, hHi⟩ := intervalMin_mem (T.contourHeights 0)
    (k % (2 * T.numNodes)) ((k + j) % (2 * T.numNodes))
  refine ⟨i, hi, ?_, ?_⟩
  · intro i' hi'
    have hle := intervalMin_le (T.contourHeights 0)
      (k % (2 * T.numNodes)) ((k + j) % (2 * T.numNodes)) i' hi'
    rw [hHi]
    exact hle
  · rw [hheight, hdist, ← hHi]
    have hMa : intervalMin (T.contourHeights 0)
        (k % (2 * T.numNodes)) ((k + j) % (2 * T.numNodes)) ≤
        (T.contourHeights 0).getD (k % (2 * T.numNodes)) 0 :=
      intervalMin_le _ _ _ _ (by simp)
    have hMb : intervalMin (T.contourHeights 0)
        (k % (2 * T.numNodes)) ((k + j) % (2 * T.numNodes)) ≤
        (T.contourHeights 0).getD ((k + j) % (2 * T.numNodes)) 0 :=
      intervalMin_le _ _ _ _ (by simp)
    omega

end BrownianMap.IncrementTree

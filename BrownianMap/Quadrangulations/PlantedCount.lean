/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Quadrangulations.GraftContour
public import BrownianMap.Quadrangulations.UniformIncrementTree
public import BrownianMap.Quadrangulations.ForestSize

/-!
# Grafted parts of a tree: deletion, number, mean number

We prove that the weight is multiplicative under grafting, that a contour excursion between
two visits of a vertex determines a grafted tree, that a tree contains few large planted
parts, and bound the mean number of grafted parts of a given kind in a uniform increment
tree.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal Classical

namespace BrownianMap

namespace IncrementTree

private theorem contourHeights_add (T : IncrementTree) (h c : ℕ) :
    contourHeights T (h + c) = (contourHeights T h).map (· + c) := by
  induction T generalizing h with
  | nil => simp [contourHeights]
  | node ε t s iht ihs =>
    change (h + c) :: (contourHeights t (h + c + 1) ++ contourHeights s (h + c)) =
      (h :: (contourHeights t (h + 1) ++ contourHeights s h)).map (· + c)
    simp only [List.map_cons, List.map_append]
    rw [show h + c + 1 = (h + 1) + c by omega, iht, ihs]

private theorem join_nil (T : IncrementTree) : join T .nil = T := by
  induction T with
  | nil => rfl
  | node ε t s iht ihs => rw [join, ihs]

private theorem contourHeights_node_zero (ε : SignType) (t s : IncrementTree) :
    contourHeights (BinaryTree.node ε t s) 0 =
      0 :: ((contourHeights t 0).map (· + 1) ++ contourHeights s 0) := by
  change 0 :: (contourHeights t (0 + 1) ++ contourHeights s 0) = _
  rw [zero_add, contourHeights_add t 0 1]

private theorem getD_contourHeights_zero (T : IncrementTree) :
    (contourHeights T 0).getD 0 0 = 0 := by
  cases T <;> simp [contourHeights]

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
  have hlen_map : ((contourHeights t 0).map (· + 1)).length =
      2 * t.numNodes + 1 := by
    simp [length_contourHeights]
  have hlt_map : i - 1 < ((contourHeights t 0).map (· + 1)).length := by omega
  rw [List.getD_append _ _ _ _ hlt_map]
  rw [List.getD_eq_getElem (l := (contourHeights t 0).map (· + 1)) (d := 0)
    (n := i - 1) hlt_map]
  rw [List.getElem_map]
  have hlt : i - 1 < (contourHeights t 0).length := by
    rw [length_contourHeights]; omega
  rw [← List.getD_eq_getElem (l := contourHeights t 0) (d := 0) (n := i - 1) hlt]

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
  have hle : ((contourHeights t 0).map (· + 1)).length ≤ i - 1 := by omega
  rw [List.getD_append_right _ _ _ _ hle]
  have hidx : i - 1 - ((contourHeights t 0).map (· + 1)).length =
      i - (2 * t.numNodes + 2) := by
    rw [hlen_map]; omega
  rw [hidx]

private theorem getD_contourHeights_last (T : IncrementTree) :
    (T.contourHeights 0).getD (2 * T.numNodes) 0 = 0 := by
  induction T with
  | nil => simp [contourHeights]
  | node ε t s iht ihs =>
      have hge : 2 * t.numNodes + 2 ≤ 2 * (BinaryTree.node ε t s).numNodes := by
        simp only [BinaryTree.numNodes]; omega
      rw [getD_contourHeights_node_s ε t s (i := 2 * (BinaryTree.node ε t s).numNodes) hge
        (by simp only [BinaryTree.numNodes]; omega)]
      have hsub : 2 * (BinaryTree.node ε t s).numNodes - (2 * t.numNodes + 2) =
          2 * s.numNodes := by simp only [BinaryTree.numNodes]; omega
      rw [hsub, ihs]

private theorem eq_of_getD_eq {α : Type*} (l₁ l₂ : List α) (d : α)
    (hlen : l₁.length = l₂.length)
    (h : ∀ i, i < l₁.length → l₁.getD i d = l₂.getD i d) : l₁ = l₂ := by
  apply List.ext_getElem hlen
  intro i h1 h2
  have hi := h i h1
  rwa [List.getD_eq_getElem l₁ d h1, List.getD_eq_getElem l₂ d h2] at hi

private theorem contourLabels_add (T : IncrementTree) (x c : ℤ) :
    contourLabels T (x + c) = (contourLabels T x).map (· + c) := by
  induction T generalizing x with
  | nil => simp [contourLabels]
  | node ε t s iht ihs =>
    change (x + c) :: (contourLabels t (x + c + ε) ++ contourLabels s (x + c)) =
      (x :: (contourLabels t (x + ε) ++ contourLabels s x)).map (· + c)
    simp only [List.map_cons, List.map_append]
    rw [show x + c + (ε : ℤ) = (x + (ε : ℤ)) + c by ring, iht, ihs]

private theorem getD_contourLabels_head (T : IncrementTree) (x : ℤ) :
    (contourLabels T x).getD 0 0 = x := by
  cases T <;> simp [contourLabels]

private theorem getD_contourLabels_node_t (ε : SignType) (t s : IncrementTree) (x : ℤ) {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ 2 * t.numNodes + 1) :
    (contourLabels (BinaryTree.node ε t s) x).getD i 0 =
      (contourLabels t (x + (ε : ℤ))).getD (i - 1) 0 := by
  change (x :: (contourLabels t (x + (ε : ℤ)) ++ contourLabels s x)).getD i 0 = _
  have hi_eq : i = (i - 1) + 1 := by omega
  have hL : (x :: (contourLabels t (x + (ε : ℤ)) ++ contourLabels s x)).getD i 0 =
      (contourLabels t (x + (ε : ℤ)) ++ contourLabels s x).getD (i - 1) 0 := by
    conv_lhs => rw [hi_eq]
    rw [List.getD_cons_succ]
  rw [hL]
  have hlen : (contourLabels t (x + (ε : ℤ))).length = 2 * t.numNodes + 1 :=
    length_contourLabels t _
  have hlt : i - 1 < (contourLabels t (x + (ε : ℤ))).length := by omega
  rw [List.getD_append _ _ _ _ hlt]

private theorem getD_contourLabels_node_s (ε : SignType) (t s : IncrementTree) (x : ℤ) {i : ℕ}
    (hi1 : 2 * t.numNodes + 2 ≤ i)
    (_hi2 : i ≤ 2 * (t.numNodes + s.numNodes + 1)) :
    (contourLabels (BinaryTree.node ε t s) x).getD i 0 =
      (contourLabels s x).getD (i - (2 * t.numNodes + 2)) 0 := by
  change (x :: (contourLabels t (x + (ε : ℤ)) ++ contourLabels s x)).getD i 0 = _
  have hi_eq : i = (i - 1) + 1 := by omega
  have hL : (x :: (contourLabels t (x + (ε : ℤ)) ++ contourLabels s x)).getD i 0 =
      (contourLabels t (x + (ε : ℤ)) ++ contourLabels s x).getD (i - 1) 0 := by
    conv_lhs => rw [hi_eq]
    rw [List.getD_cons_succ]
  rw [hL]
  have hlen : (contourLabels t (x + (ε : ℤ))).length = 2 * t.numNodes + 1 :=
    length_contourLabels t _
  have hle : (contourLabels t (x + (ε : ℤ))).length ≤ i - 1 := by omega
  rw [List.getD_append_right _ _ _ _ hle]
  have hidx : i - 1 - (contourLabels t (x + (ε : ℤ))).length =
      i - (2 * t.numNodes + 2) := by rw [hlen]; omega
  rw [hidx]

private theorem getD_contourLabels_last (T : IncrementTree) :
    (contourLabels T 0).getD (2 * T.numNodes) 0 = 0 := by
  induction T with
  | nil => simp [contourLabels]
  | node ε t s iht ihs =>
      have hge : 2 * t.numNodes + 2 ≤ 2 * (BinaryTree.node ε t s).numNodes := by
        simp only [BinaryTree.numNodes]; omega
      rw [getD_contourLabels_node_s ε t s (x := 0)
        (i := 2 * (BinaryTree.node ε t s).numNodes) hge
        (by simp only [BinaryTree.numNodes]; omega)]
      have hsub : 2 * (BinaryTree.node ε t s).numNodes - (2 * t.numNodes + 2) =
          2 * s.numNodes := by simp only [BinaryTree.numNodes]; omega
      rw [hsub, ihs]

private theorem eq_of_contourHeights_contourLabels (T T' : IncrementTree)
    (hH : contourHeights T 0 = contourHeights T' 0)
    (hL : contourLabels T 0 = contourLabels T' 0) : T = T' := by
  induction T generalizing T' with
  | nil =>
      cases T' with
      | nil => rfl
      | node ε t s =>
          have hlen := congrArg List.length hH
          rw [length_contourHeights, length_contourHeights] at hlen
          simp only [BinaryTree.numNodes] at hlen
          omega
  | node ε t s iht ihs =>
      cases T' with
      | nil =>
          have hlen := congrArg List.length hH
          rw [length_contourHeights, length_contourHeights] at hlen
          simp only [BinaryTree.numNodes] at hlen
          omega
      | node ε' t' s' =>
          have hHcons : 0 :: ((contourHeights t 0).map (· + 1) ++ contourHeights s 0) =
              0 :: ((contourHeights t' 0).map (· + 1) ++ contourHeights s' 0) := by
            simpa [contourHeights_node_zero] using hH
          have hHtail := (List.cons.inj hHcons).2
          have hHget : ∀ i, (contourHeights (BinaryTree.node ε t s) 0).getD i 0 =
              (contourHeights (BinaryTree.node ε' t' s') 0).getD i 0 := by
            intro i
            rw [hH]
          have hposT : ∀ i, 1 ≤ i → i ≤ 2 * t.numNodes + 1 →
              0 < (contourHeights (BinaryTree.node ε t s) 0).getD i 0 := by
            intro i hi1 hi2
            rw [getD_contourHeights_node_t ε t s hi1 hi2]
            omega
          have hzeroT : (contourHeights (BinaryTree.node ε t s) 0).getD
              (2 * t.numNodes + 2) 0 = 0 := by
            rw [getD_contourHeights_node_s ε t s (i := 2 * t.numNodes + 2) le_rfl (by omega)]
            have hsub : 2 * t.numNodes + 2 - (2 * t.numNodes + 2) = 0 := by omega
            rw [hsub, getD_contourHeights_zero]
          have hposT' : ∀ i, 1 ≤ i → i ≤ 2 * t'.numNodes + 1 →
              0 < (contourHeights (BinaryTree.node ε' t' s') 0).getD i 0 := by
            intro i hi1 hi2
            rw [getD_contourHeights_node_t ε' t' s' hi1 hi2]
            omega
          have hzeroT' : (contourHeights (BinaryTree.node ε' t' s') 0).getD
              (2 * t'.numNodes + 2) 0 = 0 := by
            rw [getD_contourHeights_node_s ε' t' s' (i := 2 * t'.numNodes + 2) le_rfl (by omega)]
            have hsub : 2 * t'.numNodes + 2 - (2 * t'.numNodes + 2) = 0 := by omega
            rw [hsub, getD_contourHeights_zero]
          have htnum : t.numNodes = t'.numNodes := by
            by_contra hne
            rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
            · have hle : 2 * t.numNodes + 2 ≤ 2 * t'.numNodes + 1 := by omega
              have hp := hposT' (2 * t.numNodes + 2) (by omega) hle
              have hz := hzeroT
              rw [hHget] at hz
              omega
            · have hle : 2 * t'.numNodes + 2 ≤ 2 * t.numNodes + 1 := by omega
              have hp := hposT (2 * t'.numNodes + 2) (by omega) hle
              have hz := hzeroT'
              rw [← hHget] at hz
              omega
          have hlenH : ((contourHeights t 0).map (· + 1)).length =
              ((contourHeights t' 0).map (· + 1)).length := by
            simp [length_contourHeights, htnum]
          obtain ⟨hHtMapped, hHs⟩ := List.append_inj hHtail hlenH
          have hHt : contourHeights t 0 = contourHeights t' 0 :=
            (List.map_injective_iff.mpr (fun a b h => by omega)) hHtMapped
          have hεcoe : (ε : ℤ) = (ε' : ℤ) := by
            have h1 := congrArg (fun l : List ℤ => l.getD 1 0) hL
            rw [getD_contourLabels_node_t ε t s (x := 0) (i := 1) (by omega) (by omega),
              getD_contourLabels_node_t ε' t' s' (x := 0) (i := 1) (by omega) (by omega)] at h1
            simp only [Nat.sub_self, zero_add, getD_contourLabels_head] at h1
            exact h1
          have hε : ε = ε' := by
            cases ε <;> cases ε' <;> simp_all
          have hLcons : contourLabels t (0 + (ε : ℤ)) ++ contourLabels s 0 =
              contourLabels t' (0 + (ε' : ℤ)) ++ contourLabels s' 0 := by
            simpa [contourLabels] using hL
          have hlenL : (contourLabels t (0 + (ε : ℤ))).length =
              (contourLabels t' (0 + (ε' : ℤ))).length := by
            rw [length_contourLabels, length_contourLabels, htnum]
          obtain ⟨hLtMapped, hLs⟩ := List.append_inj hLcons hlenL
          have hLtShift : contourLabels t (ε : ℤ) = contourLabels t' (ε : ℤ) := by
            simpa [zero_add, hε] using hLtMapped
          have hLt : contourLabels t 0 = contourLabels t' 0 := by
            have hmap : (contourLabels t 0).map (· + (ε : ℤ)) =
                (contourLabels t' 0).map (· + (ε : ℤ)) := by
              rw [← contourLabels_add t 0 (ε : ℤ), ← contourLabels_add t' 0 (ε : ℤ)]
              simpa [zero_add] using hLtShift
            exact (List.map_injective_iff.mpr (fun a b h => by omega)) hmap
          have hteq : t = t' := iht t' hHt hLt
          have hseq : s = s' := ihs s' hHs hLs
          subst hteq
          subst hseq
          subst hε
          rfl

private theorem getD_contourHeights_graft_left (T₀ J : IncrementTree) {p i : ℕ}
    (hp : p ≤ 2 * T₀.numNodes) (hi : i ≤ p) :
    (contourHeights (graft T₀ p J) 0).getD i 0 =
      (contourHeights T₀ 0).getD i 0 := by
  by_cases hlt : i < p
  · rw [getD_contourHeights_graft T₀ J hp (by omega), ite_eq_left hlt]
  · have hip : i = p := by omega
    subst i
    rw [getD_contourHeights_graft T₀ J hp (by omega)]
    rw [ite_eq_right (by omega : ¬ p < p), ite_eq_left (by omega : p ≤ p + 2 * J.numNodes)]
    have hp0 : p - p = 0 := by omega
    rw [hp0, getD_contourHeights_zero, add_zero]

private theorem getD_contourHeights_graft_add (T₀ J : IncrementTree) {p i : ℕ}
    (hp : p ≤ 2 * T₀.numNodes) (hi : p ≤ i) (hi2 : i ≤ 2 * T₀.numNodes) :
    (contourHeights (graft T₀ p J) 0).getD (i + 2 * J.numNodes) 0 =
      (contourHeights T₀ 0).getD i 0 := by
  rw [getD_contourHeights_graft T₀ J hp (by omega)]
  by_cases hip : i = p
  · subst i
    rw [ite_eq_right (by omega : ¬ p + 2 * J.numNodes < p),
      ite_eq_left (by omega : p + 2 * J.numNodes ≤ p + 2 * J.numNodes)]
    have hsub : p + 2 * J.numNodes - p = 2 * J.numNodes := by omega
    rw [hsub, getD_contourHeights_last, add_zero]
  · have hgt : i + 2 * J.numNodes > p + 2 * J.numNodes := by omega
    rw [ite_eq_right (by omega : ¬ i + 2 * J.numNodes < p),
      ite_eq_right (by omega : ¬ i + 2 * J.numNodes ≤ p + 2 * J.numNodes)]
    have hsub : i + 2 * J.numNodes - 2 * J.numNodes = i := by omega
    rw [hsub]

private theorem getD_contourHeights_graft_mid (T₀ J : IncrementTree) {p i : ℕ}
    (hp : p ≤ 2 * T₀.numNodes) (hi : i ≤ 2 * J.numNodes) :
    (contourHeights (graft T₀ p J) 0).getD (p + i) 0 =
      (contourHeights (graft T₀ p J) 0).getD p 0 +
        (contourHeights J 0).getD i 0 := by
  have hp0 := getD_contourHeights_graft T₀ J hp (i := p) (by omega)
  have hpi := getD_contourHeights_graft T₀ J hp (i := p + i) (by omega)
  rw [hp0, hpi]
  rw [ite_eq_right (by omega : ¬ p < p), ite_eq_left (by omega : p ≤ p + 2 * J.numNodes)]
  rw [ite_eq_right (by omega : ¬ p + i < p),
    ite_eq_left (by omega : p + i ≤ p + 2 * J.numNodes)]
  have h1 : p - p = 0 := by omega
  have h2 : p + i - p = i := by omega
  rw [h1, h2, getD_contourHeights_zero, add_zero]

private theorem getD_contourLabels_graft_left (T₀ J : IncrementTree) {p i : ℕ}
    (hp : p ≤ 2 * T₀.numNodes) (hi : i ≤ p) :
    (contourLabels (graft T₀ p J) 0).getD i 0 =
      (contourLabels T₀ 0).getD i 0 := by
  by_cases hlt : i < p
  · rw [getD_contourLabels_graft T₀ J hp (by omega), ite_eq_left hlt]
  · have hip : i = p := by omega
    subst i
    rw [getD_contourLabels_graft T₀ J hp (by omega)]
    rw [ite_eq_right (by omega : ¬ p < p), ite_eq_left (by omega : p ≤ p + 2 * J.numNodes)]
    have hp0 : p - p = 0 := by omega
    rw [hp0, getD_contourLabels_zero, add_zero]

private theorem getD_contourLabels_graft_add (T₀ J : IncrementTree) {p i : ℕ}
    (hp : p ≤ 2 * T₀.numNodes) (hi : p ≤ i) (hi2 : i ≤ 2 * T₀.numNodes) :
    (contourLabels (graft T₀ p J) 0).getD (i + 2 * J.numNodes) 0 =
      (contourLabels T₀ 0).getD i 0 := by
  rw [getD_contourLabels_graft T₀ J hp (by omega)]
  by_cases hip : i = p
  · subst i
    rw [ite_eq_right (by omega : ¬ p + 2 * J.numNodes < p),
      ite_eq_left (by omega : p + 2 * J.numNodes ≤ p + 2 * J.numNodes)]
    have hsub : p + 2 * J.numNodes - p = 2 * J.numNodes := by omega
    rw [hsub, getD_contourLabels_last, add_zero]
  · have hgt : i + 2 * J.numNodes > p + 2 * J.numNodes := by omega
    rw [ite_eq_right (by omega : ¬ i + 2 * J.numNodes < p),
      ite_eq_right (by omega : ¬ i + 2 * J.numNodes ≤ p + 2 * J.numNodes)]
    have hsub : i + 2 * J.numNodes - 2 * J.numNodes = i := by omega
    rw [hsub]

private theorem getD_contourLabels_graft_mid (T₀ J : IncrementTree) {p i : ℕ}
    (hp : p ≤ 2 * T₀.numNodes) (hi : i ≤ 2 * J.numNodes) :
    (contourLabels (graft T₀ p J) 0).getD (p + i) 0 =
      (contourLabels (graft T₀ p J) 0).getD p 0 +
        (contourLabels J 0).getD i 0 := by
  have hp0 := getD_contourLabels_graft T₀ J hp (i := p) (by omega)
  have hpi := getD_contourLabels_graft T₀ J hp (i := p + i) (by omega)
  rw [hp0, hpi]
  rw [ite_eq_right (by omega : ¬ p < p), ite_eq_left (by omega : p ≤ p + 2 * J.numNodes)]
  rw [ite_eq_right (by omega : ¬ p + i < p),
    ite_eq_left (by omega : p + i ≤ p + 2 * J.numNodes)]
  have h1 : p - p = 0 := by omega
  have h2 : p + i - p = i := by omega
  rw [h1, h2, getD_contourLabels_zero, add_zero]

private theorem graft_injective {T₀ T₁ J J' : IncrementTree} {p : ℕ}
    (hp₀ : p ≤ 2 * T₀.numNodes) (hp₁ : p ≤ 2 * T₁.numNodes)
    (hJ : J.numNodes = J'.numNodes)
    (h : graft T₀ p J = graft T₁ p J') :
    T₀ = T₁ ∧ J = J' := by
  have hnum : T₀.numNodes + J.numNodes = T₁.numNodes + J'.numNodes := by
    have h1 := congrArg BinaryTree.numNodes h
    rwa [numNodes_graft, numNodes_graft] at h1
  have hTnum : T₀.numNodes = T₁.numNodes := by omega
  have hH : contourHeights T₀ 0 = contourHeights T₁ 0 := by
    apply eq_of_getD_eq _ _ 0
    · rw [length_contourHeights, length_contourHeights, hTnum]
    · intro i hiT₀
      have hi_bound : i ≤ 2 * T₀.numNodes := by
        rw [length_contourHeights] at hiT₀; omega
      by_cases hip : i ≤ p
      · have hl₀ := getD_contourHeights_graft_left T₀ J hp₀ hip
        have hl₁ := getD_contourHeights_graft_left T₁ J' hp₁ hip
        have heq := congrArg (fun T => (contourHeights T 0).getD i 0) h
        rw [hl₀, hl₁] at heq
        exact heq
      · have hgt : p < i := by omega
        have hr₀ := getD_contourHeights_graft_add T₀ J hp₀ (le_of_lt hgt) hi_bound
        have hr₁ := getD_contourHeights_graft_add T₁ J' hp₁ (le_of_lt hgt)
          (by omega)
        rw [← hJ] at hr₁
        have heq : (contourHeights (graft T₀ p J) 0).getD (i + 2 * J.numNodes) 0 =
            (contourHeights (graft T₁ p J') 0).getD (i + 2 * J.numNodes) 0 := by rw [h]
        rw [hr₀, hr₁] at heq
        exact heq
  have hL : contourLabels T₀ 0 = contourLabels T₁ 0 := by
    apply eq_of_getD_eq _ _ 0
    · rw [length_contourLabels, length_contourLabels, hTnum]
    · intro i hiT₀
      have hi_bound : i ≤ 2 * T₀.numNodes := by
        rw [length_contourLabels] at hiT₀; omega
      by_cases hip : i ≤ p
      · have hl₀ := getD_contourLabels_graft_left T₀ J hp₀ hip
        have hl₁ := getD_contourLabels_graft_left T₁ J' hp₁ hip
        have heq := congrArg (fun T => (contourLabels T 0).getD i 0) h
        rw [hl₀, hl₁] at heq
        exact heq
      · have hgt : p < i := by omega
        have hr₀ := getD_contourLabels_graft_add T₀ J hp₀ (le_of_lt hgt) hi_bound
        have hr₁ := getD_contourLabels_graft_add T₁ J' hp₁ (le_of_lt hgt)
          (by omega)
        rw [← hJ] at hr₁
        have heq : (contourLabels (graft T₀ p J) 0).getD (i + 2 * J.numNodes) 0 =
            (contourLabels (graft T₁ p J') 0).getD (i + 2 * J.numNodes) 0 := by rw [h]
        rw [hr₀, hr₁] at heq
        exact heq
  have hT₀T₁ : T₀ = T₁ := eq_of_contourHeights_contourLabels T₀ T₁ hH hL
  refine ⟨hT₀T₁, ?_⟩
  rw [hT₀T₁] at h
  have hH_J : contourHeights J 0 = contourHeights J' 0 := by
    apply eq_of_getD_eq _ _ 0
    · rw [length_contourHeights, length_contourHeights, hJ]
    · intro i hiJ
      have hiJ' : i ≤ 2 * J.numNodes := by
        rw [length_contourHeights] at hiJ; omega
      have hm₀ := getD_contourHeights_graft_mid T₁ J (i := i) hp₁ hiJ'
      have hm₁ := getD_contourHeights_graft_mid T₁ J' (i := i) hp₁ (by omega)
      have heq := congrArg (fun T => (contourHeights T 0).getD (p + i) 0) h
      have hpeq : (contourHeights (graft T₁ p J) 0).getD p 0 =
          (contourHeights (graft T₁ p J') 0).getD p 0 := by rw [h]
      rw [hm₀, hm₁, hpeq] at heq
      exact add_left_cancel heq
  have hL_J : contourLabels J 0 = contourLabels J' 0 := by
    apply eq_of_getD_eq _ _ 0
    · rw [length_contourLabels, length_contourLabels, hJ]
    · intro i hiJ
      have hiJ' : i ≤ 2 * J.numNodes := by
        rw [length_contourLabels] at hiJ; omega
      have hm₀ := getD_contourLabels_graft_mid T₁ J (i := i) hp₁ hiJ'
      have hm₁ := getD_contourLabels_graft_mid T₁ J' (i := i) hp₁ (by omega)
      have heq := congrArg (fun T => (contourLabels T 0).getD (p + i) 0) h
      have hpeq : (contourLabels (graft T₁ p J) 0).getD p 0 =
          (contourLabels (graft T₁ p J') 0).getD p 0 := by rw [h]
      rw [hm₀, hm₁, hpeq] at heq
      exact add_left_cancel heq
  exact eq_of_contourHeights_contourLabels J J' hH_J hL_J

/-- The tree is **planted**: its root has exactly one child. -/
def IsPlanted (T : IncrementTree) : Prop := ∃ (ε : SignType) (t : IncrementTree), T = .node ε t .nil

/-- The weight of a tree with a grafted tree. -/
theorem weight_graft (T : IncrementTree) (p : ℕ) (J : IncrementTree) :
    (graft T p J).weight = 2 * (T.weight * J.weight) := by
  induction T generalizing p with
  | nil =>
      cases p with
      | zero =>
          rw [graft, weight_join, weight_nil]
          rw [mul_comm J.weight (2⁻¹ : ℝ≥0∞)]
      | succ p =>
          rw [graft, weight_nil]
          rw [← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  | node ε t s iht ihs =>
      cases p with
      | zero =>
          rw [graft, weight_join]
          rw [mul_comm (weight J) (weight (BinaryTree.node ε t s : IncrementTree))]
      | succ p =>
          rw [graft]
          by_cases h : p ≤ 2 * t.numNodes
          · rw [ite_eq_left h, weight_node, iht, weight_node]
            ac_rfl
          · rw [ite_eq_right h, weight_node, ihs, weight_node]
            ac_rfl

/-- **Deletion of the part between two visits.** If the corners `a ≤ b` visit the same
vertex, then the tree is obtained by grafting at the corner `a` a tree with `(b - a) / 2`
edges. -/
theorem exists_eq_graft (T : IncrementTree) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ 2 * T.numNodes)
    (hH : (T.contourHeights 0).getD a 0 = (T.contourHeights 0).getD b 0)
    (hmin : ∀ i, a ≤ i → i ≤ b → (T.contourHeights 0).getD a 0 ≤ (T.contourHeights 0).getD i 0) :
    ∃ T₀ J : IncrementTree, T = graft T₀ a J ∧ a ≤ 2 * T₀.numNodes ∧ b = a + 2 * J.numNodes := by
  induction T generalizing a b with
  | nil =>
      have hb0 : b = 0 := by simp at hb; omega
      have ha0 : a = 0 := by omega
      subst ha0
      subst hb0
      exact ⟨.nil, .nil, rfl, by simp, by simp⟩
  | node ε t s iht ihs =>
      have hb_unfold : b ≤ 2 * (t.numNodes + s.numNodes + 1) := by
        simpa only [BinaryTree.numNodes] using hb
      by_cases ha0 : a = 0
      · subst ha0
        by_cases hb0 : b = 0
        · subst hb0
          refine ⟨BinaryTree.node ε t s, .nil, ?_, ?_, ?_⟩
          · rfl
          · omega
          · simp
        · have hb_ge : 2 * t.numNodes + 2 ≤ b := by
            by_contra h
            have hle : b ≤ 2 * t.numNodes + 1 := by omega
            by_cases hb1 : 1 ≤ b
            · have hpos : 0 < (contourHeights (BinaryTree.node ε t s) 0).getD b 0 := by
                rw [getD_contourHeights_node_t ε t s hb1 hle]
                omega
              rw [← hH, getD_contourHeights_zero] at hpos
              omega
            · omega
          have hb' : b - (2 * t.numNodes + 2) ≤ 2 * s.numNodes := by
            omega
          have hH_s : (contourHeights s 0).getD 0 0 =
              (contourHeights s 0).getD (b - (2 * t.numNodes + 2)) 0 := by
            rw [getD_contourHeights_zero]
            have hgb := getD_contourHeights_node_s ε t s (i := b) hb_ge
              (by omega)
            rw [← hgb, ← hH, getD_contourHeights_zero]
          have hmin_s : ∀ j, 0 ≤ j → j ≤ b - (2 * t.numNodes + 2) →
              (contourHeights s 0).getD 0 0 ≤ (contourHeights s 0).getD j 0 := by
            intro j _ hj
            rw [getD_contourHeights_zero]
            have hgj := getD_contourHeights_node_s ε t s (i := 2 * t.numNodes + 2 + j)
              (by omega) (by omega)
            have hle := hmin (2 * t.numNodes + 2 + j) (by omega)
              (by omega)
            rw [getD_contourHeights_zero, hgj] at hle
            have hsub : 2 * t.numNodes + 2 + j - (2 * t.numNodes + 2) = j := by omega
            rwa [hsub] at hle
          obtain ⟨s₀, J, hs, _, hbeq⟩ := ihs (a := 0) (b := b - (2 * t.numNodes + 2))
            (by omega) hb' hH_s hmin_s
          refine ⟨s₀, BinaryTree.node ε t J, ?_, ?_, ?_⟩
          · rw [graft]
            rw [hs]
            rw [show graft s₀ 0 J = join J s₀ from by rw [graft]]
            rfl
          · omega
          · have hb_eq : b = 2 * t.numNodes + 2 + (b - (2 * t.numNodes + 2)) := by omega
            rw [hb_eq, hbeq]
            simp only [BinaryTree.numNodes]
            omega
      · by_cases hain : a ≤ 2 * t.numNodes + 1
        · have ha1 : 1 ≤ a := by omega
          have hb_le : b ≤ 2 * t.numNodes + 1 := by
            by_contra h
            have hbge : 2 * t.numNodes + 2 ≤ b := by omega
            have hpos : 0 < (contourHeights (BinaryTree.node ε t s) 0).getD a 0 := by
              rw [getD_contourHeights_node_t ε t s ha1 hain]
              omega
            have hle := hmin (2 * t.numNodes + 2) (by omega) hbge
            have hz : (contourHeights (BinaryTree.node ε t s) 0).getD
                (2 * t.numNodes + 2) 0 = 0 := by
              rw [getD_contourHeights_node_s ε t s (i := 2 * t.numNodes + 2) le_rfl
                (by omega)]
              have hsub : 2 * t.numNodes + 2 - (2 * t.numNodes + 2) = 0 := by omega
              rw [hsub, getD_contourHeights_zero]
            rw [hz] at hle
            omega
          have hab' : a - 1 ≤ b - 1 := by omega
          have hb' : b - 1 ≤ 2 * t.numNodes := by omega
          have hH' : (contourHeights t 0).getD (a - 1) 0 =
              (contourHeights t 0).getD (b - 1) 0 := by
            have hta := getD_contourHeights_node_t ε t s (i := a) ha1 hain
            have htb := getD_contourHeights_node_t ε t s (i := b) (by omega) hb_le
            rw [hta, htb] at hH
            omega
          have hmin' : ∀ j, a - 1 ≤ j → j ≤ b - 1 →
              (contourHeights t 0).getD (a - 1) 0 ≤ (contourHeights t 0).getD j 0 := by
            intro j hj1 hj2
            have hjt := getD_contourHeights_node_t ε t s (i := j + 1) (by omega) (by omega)
            have ha_t := getD_contourHeights_node_t ε t s (i := a) ha1 hain
            have hle := hmin (j + 1) (by omega) (by omega)
            rw [ha_t, hjt] at hle
            have hsub : j + 1 - 1 = j := by omega
            rw [hsub] at hle
            omega
          obtain ⟨t₀, J, ht, htle, hbeq⟩ := iht (a := a - 1) (b := b - 1)
            hab' hb' hH' hmin'
          refine ⟨BinaryTree.node ε t₀ s, J, ?_, ?_, ?_⟩
          · have ha_eq : a = (a - 1) + 1 := by omega
            rw [ha_eq, graft, ite_eq_left htle, ← ht]
          · simp only [BinaryTree.numNodes]; omega
          · omega
        · have ha_ge : 2 * t.numNodes + 2 ≤ a := by omega
          have hab2 : a - (2 * t.numNodes + 2) ≤ b - (2 * t.numNodes + 2) := by omega
          have hb2 : b - (2 * t.numNodes + 2) ≤ 2 * s.numNodes := by
            simp only [BinaryTree.numNodes] at hb; omega
          have hHa := getD_contourHeights_node_s ε t s (i := a) ha_ge
            (by omega)
          have hHb := getD_contourHeights_node_s ε t s (i := b) (by omega)
            (by omega)
          have hH2 : (contourHeights s 0).getD (a - (2 * t.numNodes + 2)) 0 =
              (contourHeights s 0).getD (b - (2 * t.numNodes + 2)) 0 := by
            rw [← hHa, ← hHb]
            exact hH
          have hmin2 : ∀ j, a - (2 * t.numNodes + 2) ≤ j →
              j ≤ b - (2 * t.numNodes + 2) →
              (contourHeights s 0).getD (a - (2 * t.numNodes + 2)) 0 ≤
                (contourHeights s 0).getD j 0 := by
            intro j hj1 hj2
            have hle := hmin (2 * t.numNodes + 2 + j) (by omega) (by omega)
            have hgj := getD_contourHeights_node_s ε t s (i := 2 * t.numNodes + 2 + j)
              (by omega) (by omega)
            rw [hHa, hgj] at hle
            have hsub : 2 * t.numNodes + 2 + j - (2 * t.numNodes + 2) = j := by omega
            rwa [hsub] at hle
          obtain ⟨s₀, J, hs, hsle, hbeq⟩ := ihs (a := a - (2 * t.numNodes + 2))
            (b := b - (2 * t.numNodes + 2)) hab2 hb2 hH2 hmin2
          refine ⟨BinaryTree.node ε t s₀, J, ?_, ?_, ?_⟩
          · have ha_eq : a = (a - 1) + 1 := by omega
            rw [ha_eq, graft]
            have hnot : ¬ (a - 1 ≤ 2 * t.numNodes) := by omega
            rw [ite_eq_right hnot]
            have hsub : a - 1 - 2 * t.numNodes - 1 = a - (2 * t.numNodes + 2) := by omega
            rw [hsub, ← hs]
          · simp only [BinaryTree.numNodes]; omega
          · omega

/-- A tree is planted if and only if it has an edge and its contour does not visit the root
between its two ends. -/
theorem isPlanted_iff (J : IncrementTree) :
    J.IsPlanted ↔ 1 ≤ J.numNodes ∧
      ∀ i, 0 < i → i < 2 * J.numNodes → 0 < (J.contourHeights 0).getD i 0 := by
  constructor
  · rintro ⟨ε, t, rfl⟩
    constructor
    · simp only [BinaryTree.numNodes]; omega
    · intro i hi0 hi2
      by_cases hi1 : i ≤ 2 * t.numNodes + 1
      · rw [getD_contourHeights_node_t ε t .nil hi0 hi1]
        omega
      · have h2 : 2 * (BinaryTree.node ε t .nil).numNodes = 2 * t.numNodes + 2 := by
          simp only [BinaryTree.numNodes]; omega
        omega
  · rintro ⟨hpos, hH⟩
    cases J with
    | nil => simp at hpos
    | node ε t s =>
        by_cases hs : s = .nil
        · refine ⟨ε, t, ?_⟩; rw [hs]
        · exfalso
          have hsnum : 1 ≤ s.numNodes := by
            cases s with
            | nil => exact absurd rfl hs
            | node δ u v => simp only [BinaryTree.numNodes]; omega
          have hi0 : 0 < 2 * t.numNodes + 2 := by omega
          have hi2 : 2 * t.numNodes + 2 < 2 * (BinaryTree.node ε t s).numNodes := by
            simp only [BinaryTree.numNodes]; omega
          have hz := hH (2 * t.numNodes + 2) hi0 hi2
          have hval : (contourHeights (BinaryTree.node ε t s) 0).getD
              (2 * t.numNodes + 2) 0 = 0 := by
            rw [getD_contourHeights_node_s ε t s (i := 2 * t.numNodes + 2) le_rfl
              (by omega)]
            have hsub : 2 * t.numNodes + 2 - (2 * t.numNodes + 2) = 0 := by omega
            rw [hsub, getD_contourHeights_zero]
          rw [hval] at hz
          omega

private theorem div_add_one_mul_gt (p : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    p < k * (p / k + 1) := by
  have hkpos : 0 < k := by omega
  have hmod := Nat.div_add_mod p k
  have hlt := Nat.mod_lt p hkpos
  rw [Nat.mul_add, Nat.mul_one]
  omega

private theorem div_add_one_mul_le (p k : ℕ) :
    k * (p / k + 1) ≤ p + k := by
  have hmod := Nat.div_add_mod p k
  rw [Nat.mul_add, Nat.mul_one]
  omega

private theorem graft_height_eq_right (T₀ J : IncrementTree) {p : ℕ}
    (hp : p ≤ 2 * T₀.numNodes) :
    (contourHeights (graft T₀ p J) 0).getD p 0 =
      (contourHeights (graft T₀ p J) 0).getD (p + 2 * J.numNodes) 0 := by
  have h1 := getD_contourHeights_graft T₀ J hp (i := p) (by omega)
  have h2 := getD_contourHeights_graft T₀ J hp (i := p + 2 * J.numNodes) (by omega)
  rw [h1, h2]
  rw [ite_eq_right (by omega : ¬ p < p),
    ite_eq_left (by omega : p ≤ p + 2 * J.numNodes)]
  rw [ite_eq_right (by omega : ¬ p + 2 * J.numNodes < p),
    ite_eq_left (by omega : p + 2 * J.numNodes ≤ p + 2 * J.numNodes)]
  have hp0 : p - p = 0 := by omega
  have hp1 : p + 2 * J.numNodes - p = 2 * J.numNodes := by omega
  rw [hp0, hp1, getD_contourHeights_zero, getD_contourHeights_last, add_zero]

private theorem graft_height_lt_of_isPlanted {T₀ J : IncrementTree} {p i : ℕ}
    (hp : p ≤ 2 * T₀.numNodes) (hJp : J.IsPlanted)
    (hi1 : p < i) (hi2 : i < p + 2 * J.numNodes) :
    (contourHeights (graft T₀ p J) 0).getD p 0 <
      (contourHeights (graft T₀ p J) 0).getD i 0 := by
  have hJpos := ((isPlanted_iff J).mp hJp).2
  have hmid : 0 < (contourHeights J 0).getD (i - p) 0 := by
    exact hJpos (i - p) (by omega) (by omega)
  have h1 := getD_contourHeights_graft T₀ J hp (i := p) (by omega)
  have h2 := getD_contourHeights_graft T₀ J hp (i := i) (by omega)
  rw [h1, h2]
  rw [ite_eq_right (by omega : ¬ p < p),
    ite_eq_left (by omega : p ≤ p + 2 * J.numNodes)]
  rw [ite_eq_right (by omega : ¬ i < p),
    ite_eq_left (by omega : i ≤ p + 2 * J.numNodes)]
  have hp0 : p - p = 0 := by omega
  rw [hp0, getD_contourHeights_zero, add_zero]
  omega

/-- **A tree contains few large planted parts.** If the heights of `T` are at most `h`, then
`T` is obtained in at most `(2 * n / k) * (h + 1)` ways by grafting a planted tree with at
least `k` edges, where `n` is the number of edges of `T`. -/
theorem encard_graft_isPlanted_le (T : IncrementTree) {k h : ℕ} (hk : 1 ≤ k)
    (hh : ∀ i, (T.contourHeights 0).getD i 0 ≤ h) :
    {x : IncrementTree × ℕ × IncrementTree | x.2.1 ≤ 2 * x.1.numNodes ∧
      x.2.2.IsPlanted ∧ k ≤ x.2.2.numNodes ∧ T = graft x.1 x.2.1 x.2.2}.encard ≤
      ((2 * T.numNodes / k * (h + 1) : ℕ) : ℕ∞) := by
  let S : Set (IncrementTree × ℕ × IncrementTree) := {x |
    x.2.1 ≤ 2 * x.1.numNodes ∧ x.2.2.IsPlanted ∧ k ≤ x.2.2.numNodes ∧
      T = graft x.1 x.2.1 x.2.2}
  let N : ℕ := 2 * T.numNodes / k
  let f : IncrementTree × ℕ × IncrementTree → ℕ × ℕ := fun x =>
    (x.2.1 / k, (contourHeights T 0).getD x.2.1 0)
  have hmaps : Set.MapsTo f S {y : ℕ × ℕ | y.1 < N ∧ y.2 < h + 1} := by
    rintro ⟨T₀, p, J⟩ hx
    rcases hx with ⟨hp, hplant, hkJ, hTeq⟩
    dsimp only at hp hplant hkJ hTeq
    refine ⟨?_, ?_⟩
    · have hkpos : 0 < k := by omega
      have hqgt := div_add_one_mul_gt p hk
      have hqle := div_add_one_mul_le p k
      have hqbound : k * (p / k + 1) < 2 * T.numNodes := by
        have hnum : T.numNodes = T₀.numNodes + J.numNodes := by
          rw [hTeq, numNodes_graft]
        omega
      have hjle : p / k + 1 ≤ N := by
        rw [show N = 2 * T.numNodes / k from rfl]
        rw [Nat.le_div_iff_mul_le hkpos]
        have hcomm : (p / k + 1) * k = k * (p / k + 1) := Nat.mul_comm _ _
        omega
      change p / k < N
      omega
    · exact lt_of_le_of_lt (hh p) (by omega)
  have hinj : Set.InjOn f S := by
    rintro ⟨T₀₁, p₁, J₁⟩ hx₁ ⟨T₀₂, p₂, J₂⟩ hx₂ hfeq
    rcases hx₁ with ⟨hp₁, hplant₁, hkJ₁, hTeq₁⟩
    rcases hx₂ with ⟨hp₂, hplant₂, hkJ₂, hTeq₂⟩
    dsimp only at hp₁ hplant₁ hkJ₁ hTeq₁ hp₂ hplant₂ hkJ₂ hTeq₂
    simp only [f, Prod.mk.injEq] at hfeq
    obtain ⟨hdiv, hheight⟩ := hfeq
    have hkpos : 0 < k := by omega
    have hqgt₁ := div_add_one_mul_gt p₁ hk
    have hqgt₂ := div_add_one_mul_gt p₂ hk
    have hqle₁ := div_add_one_mul_le p₁ k
    have hqle₂ := div_add_one_mul_le p₂ k
    have hqlt₁ : k * (p₁ / k + 1) < p₁ + 2 * J₁.numNodes := by
      have h2 : 2 * k ≤ 2 * J₁.numNodes := by omega
      omega
    have hqlt₂ : k * (p₂ / k + 1) < p₂ + 2 * J₂.numNodes := by
      have h2 : 2 * k ≤ 2 * J₂.numNodes := by omega
      omega
    have hq_same : k * (p₁ / k + 1) = k * (p₂ / k + 1) := by rw [hdiv]
    have hqgt₂' : p₂ < k * (p₁ / k + 1) := by rwa [hq_same]
    have hqlt₂' : k * (p₁ / k + 1) < p₂ + 2 * J₂.numNodes := by rwa [hq_same]
    have hbound₁ : p₁ + 2 * J₁.numNodes ≤ 2 * T.numNodes := by
      have hnum : T.numNodes = T₀₁.numNodes + J₁.numNodes := by
        rw [hTeq₁, numNodes_graft]
      omega
    have hbound₂ : p₂ + 2 * J₂.numNodes ≤ 2 * T.numNodes := by
      have hnum : T.numNodes = T₀₂.numNodes + J₂.numNodes := by
        rw [hTeq₂, numNodes_graft]
      omega
    have hstrict₁ : ∀ i, p₁ < i → i < p₁ + 2 * J₁.numNodes →
        (contourHeights T 0).getD p₁ 0 < (contourHeights T 0).getD i 0 := by
      intro i hi1 hi2
      rw [hTeq₁]
      exact graft_height_lt_of_isPlanted hp₁ hplant₁ hi1 hi2
    have hstrict₂ : ∀ i, p₂ < i → i < p₂ + 2 * J₂.numNodes →
        (contourHeights T 0).getD p₂ 0 < (contourHeights T 0).getD i 0 := by
      intro i hi1 hi2
      rw [hTeq₂]
      exact graft_height_lt_of_isPlanted hp₂ hplant₂ hi1 hi2
    have hright₁ : (contourHeights T 0).getD (p₁ + 2 * J₁.numNodes) 0 =
        (contourHeights T 0).getD p₁ 0 := by
      rw [hTeq₁]
      exact (graft_height_eq_right T₀₁ J₁ hp₁).symm
    have hright₂ : (contourHeights T 0).getD (p₂ + 2 * J₂.numNodes) 0 =
        (contourHeights T 0).getD p₂ 0 := by
      rw [hTeq₂]
      exact (graft_height_eq_right T₀₂ J₂ hp₂).symm
    have hp_le : p₂ ≤ p₁ := by
      by_contra h
      have hlt : p₁ < p₂ := by omega
      have hlt2 : p₂ < p₁ + 2 * J₁.numNodes := by omega
      have hs := hstrict₁ p₂ hlt hlt2
      omega
    have hp_ge : p₁ ≤ p₂ := by
      by_contra h
      have hlt : p₂ < p₁ := by omega
      have hlt2 : p₁ < p₂ + 2 * J₂.numNodes := by omega
      have hs := hstrict₂ p₁ hlt hlt2
      omega
    have hp_eq : p₁ = p₂ := le_antisymm hp_ge hp_le
    subst p₂
    have hleft_le_right : p₁ + 2 * J₁.numNodes ≤ p₁ + 2 * J₂.numNodes := by
      by_contra h
      have hlt : p₁ + 2 * J₂.numNodes < p₁ + 2 * J₁.numNodes := by omega
      have hq_pos : p₁ < p₁ + 2 * J₂.numNodes := by omega
      have hs := hstrict₁ (p₁ + 2 * J₂.numNodes) hq_pos hlt
      omega
    have hright_le_left : p₁ + 2 * J₂.numNodes ≤ p₁ + 2 * J₁.numNodes := by
      by_contra h
      have hlt : p₁ + 2 * J₁.numNodes < p₁ + 2 * J₂.numNodes := by omega
      have hq_pos : p₁ < p₁ + 2 * J₁.numNodes := by omega
      have hs := hstrict₂ (p₁ + 2 * J₁.numNodes) hq_pos hlt
      omega
    have hJnum : J₁.numNodes = J₂.numNodes := by omega
    have hgraft_eq : graft T₀₁ p₁ J₁ = graft T₀₂ p₁ J₂ := by
      rw [← hTeq₁, hTeq₂]
    obtain ⟨hT₀, hJ⟩ := graft_injective hp₁ hp₂ hJnum hgraft_eq
    subst hT₀
    subst hJ
    rfl
  have hbounds := Set.encard_le_encard_of_injOn hmaps hinj
  have htarget : ({y : ℕ × ℕ | y.1 < N ∧ y.2 < h + 1} : Set (ℕ × ℕ)).encard =
      ((2 * T.numNodes / k * (h + 1) : ℕ) : ℕ∞) := by
    have hset : {y : ℕ × ℕ | y.1 < N ∧ y.2 < h + 1} =
        {i : ℕ | i < N} ×ˢ {i : ℕ | i < h + 1} := by
      ext y
      simp
    rw [hset, Set.encard_prod, Set.Nat.encard_range, Set.Nat.encard_range]
    simp only [N]
    norm_cast
  exact hbounds.trans_eq htarget

end IncrementTree

private theorem encard_toENNReal_eq_tsum {α : Type*} (s : Set α) :
    ((s.encard : ℕ∞) : ℝ≥0∞) = ∑' a : α, if a ∈ s then 1 else 0 := by
  classical
  calc
    ((s.encard : ℕ∞) : ℝ≥0∞) = ∑' _ : s, (1 : ℝ≥0∞) := (ENNReal.tsum_set_one s).symm
    _ = ∑' a : α, s.indicator (fun _ : α => (1 : ℝ≥0∞)) a :=
          tsum_subtype s (fun _ : α => (1 : ℝ≥0∞))
    _ = ∑' a : α, if a ∈ s then 1 else 0 := by
          refine tsum_congr fun a => ?_
          rw [Set.indicator]

private theorem tsum_ite_le_mul (r : ℕ) (c : ℝ≥0∞) :
    (∑' p : ℕ, if p ≤ 2 * r then c else 0) = ((2 * r + 1 : ℕ) : ℝ≥0∞) * c := by
  rw [tsum_eq_sum (s := Finset.range (2 * r + 1))]
  · rw [Finset.sum_congr rfl (fun p hp => by
      rw [ite_eq_left (by rw [Finset.mem_range] at hp; omega)])]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · intro p hp
    rw [Finset.mem_range, not_lt] at hp
    rw [ite_eq_right (by omega)]

private theorem tsum_weight_encard_eq (m : ℕ) (K : Set IncrementTree) :
    (∑' T : IncrementTree, if T.numNodes = m then
      T.weight * (({x : IncrementTree × ℕ × IncrementTree |
        x.2.1 ≤ 2 * x.1.numNodes ∧ x.2.2 ∈ K ∧
          T = IncrementTree.graft x.1 x.2.1 x.2.2}.encard : ℕ∞) : ℝ≥0∞)
      else 0) =
    ∑' J : IncrementTree, if J ∈ K ∧ J.numNodes ≤ m then
      ((2 * (2 * (m - J.numNodes) + 1) : ℕ) : ℝ≥0∞) *
        (∑' T₀ : IncrementTree,
          if T₀.numNodes = m - J.numNodes then T₀.weight else 0) *
        J.weight
      else 0 := by
  classical
  have h1 : ∀ T : IncrementTree,
      (if T.numNodes = m then
        T.weight * (({x : IncrementTree × ℕ × IncrementTree |
          x.2.1 ≤ 2 * x.1.numNodes ∧ x.2.2 ∈ K ∧
            T = IncrementTree.graft x.1 x.2.1 x.2.2}.encard : ℕ∞) : ℝ≥0∞)
        else 0) =
      ∑' x : IncrementTree × ℕ × IncrementTree,
        if T.numNodes = m ∧ x.2.1 ≤ 2 * x.1.numNodes ∧ x.2.2 ∈ K ∧
          T = IncrementTree.graft x.1 x.2.1 x.2.2
        then T.weight else 0 := by
    intro T
    rw [encard_toENNReal_eq_tsum]
    simp only [Set.mem_ofPred_eq]
    by_cases hT : T.numNodes = m
    · rw [ite_eq_left hT, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun x => ?_
      by_cases hC : x.2.1 ≤ 2 * x.1.numNodes ∧ x.2.2 ∈ K ∧
          T = IncrementTree.graft x.1 x.2.1 x.2.2
      · rw [ite_eq_left hC, mul_one, ite_eq_left ⟨hT, hC⟩]
      · rw [ite_eq_right hC, mul_zero, ite_eq_right (fun h => hC h.2)]
    · rw [ite_eq_right hT]
      symm
      rw [ENNReal.tsum_eq_zero]
      intro x
      rw [ite_eq_right (fun h => hT h.1)]
  calc
    (∑' T : IncrementTree, if T.numNodes = m then
        T.weight * (({x : IncrementTree × ℕ × IncrementTree |
          x.2.1 ≤ 2 * x.1.numNodes ∧ x.2.2 ∈ K ∧
            T = IncrementTree.graft x.1 x.2.1 x.2.2}.encard : ℕ∞) : ℝ≥0∞)
        else 0)
        = ∑' T : IncrementTree, ∑' x : IncrementTree × ℕ × IncrementTree,
            if T.numNodes = m ∧ x.2.1 ≤ 2 * x.1.numNodes ∧ x.2.2 ∈ K ∧
              T = IncrementTree.graft x.1 x.2.1 x.2.2
            then T.weight else 0 := by
          exact tsum_congr fun T => h1 T
    _ = ∑' x : IncrementTree × ℕ × IncrementTree, ∑' T : IncrementTree,
          if T.numNodes = m ∧ x.2.1 ≤ 2 * x.1.numNodes ∧ x.2.2 ∈ K ∧
            T = IncrementTree.graft x.1 x.2.1 x.2.2
          then T.weight else 0 := ENNReal.tsum_comm
    _ = ∑' x : IncrementTree × ℕ × IncrementTree,
          if x.2.1 ≤ 2 * x.1.numNodes ∧ x.2.2 ∈ K ∧
            x.1.numNodes + x.2.2.numNodes = m
          then 2 * (x.1.weight * x.2.2.weight) else 0 := by
        refine tsum_congr fun x => ?_
        let g := IncrementTree.graft x.1 x.2.1 x.2.2
        have hsingle :
            (∑' T : IncrementTree,
              if T.numNodes = m ∧ x.2.1 ≤ 2 * x.1.numNodes ∧ x.2.2 ∈ K ∧
                T = g then T.weight else 0)
            = if x.2.1 ≤ 2 * x.1.numNodes ∧ x.2.2 ∈ K ∧ g.numNodes = m
              then g.weight else 0 := by
          rw [tsum_eq_single g (fun T hT => by
            rw [ite_eq_right]
            rintro ⟨_, _, _, hTeq⟩
            exact hT hTeq)]
          by_cases hP : x.2.1 ≤ 2 * x.1.numNodes ∧ x.2.2 ∈ K ∧ g.numNodes = m
          · rw [ite_eq_left hP]
            rw [ite_eq_left ⟨hP.2.2, hP.1, hP.2.1, rfl⟩]
          · rw [ite_eq_right hP]
            rw [ite_eq_right]
            rintro ⟨hgm, hle, hK, _⟩
            exact hP ⟨hle, hK, hgm⟩
        rw [hsingle]
        have hgweight : g.weight = 2 * (x.1.weight * x.2.2.weight) :=
          IncrementTree.weight_graft x.1 x.2.1 x.2.2
        have hgnum : g.numNodes = x.1.numNodes + x.2.2.numNodes :=
          IncrementTree.numNodes_graft x.1 x.2.1 x.2.2
        by_cases hP : x.2.1 ≤ 2 * x.1.numNodes ∧ x.2.2 ∈ K ∧
            x.1.numNodes + x.2.2.numNodes = m
        · have hP' : x.2.1 ≤ 2 * x.1.numNodes ∧ x.2.2 ∈ K ∧ g.numNodes = m := by
            rw [hgnum]; exact hP
          rw [ite_eq_left hP, ite_eq_left hP', hgweight]
        · have hP' : ¬ (x.2.1 ≤ 2 * x.1.numNodes ∧ x.2.2 ∈ K ∧ g.numNodes = m) := by
            rw [hgnum]; exact hP
          rw [ite_eq_right hP, ite_eq_right hP']
    _ = ∑' (T₀ : IncrementTree) (p : ℕ) (J : IncrementTree),
          if p ≤ 2 * T₀.numNodes ∧ J ∈ K ∧ T₀.numNodes + J.numNodes = m
          then 2 * (T₀.weight * J.weight) else 0 := by
        rw [ENNReal.tsum_prod']
        refine tsum_congr fun T₀ => ?_
        exact ENNReal.tsum_prod'
    _ = ∑' J : IncrementTree, ∑' T₀ : IncrementTree, ∑' p : ℕ,
          if p ≤ 2 * T₀.numNodes ∧ J ∈ K ∧ T₀.numNodes + J.numNodes = m
          then 2 * (T₀.weight * J.weight) else 0 := by
        calc
          (∑' (T₀ : IncrementTree) (p : ℕ) (J : IncrementTree),
              if p ≤ 2 * T₀.numNodes ∧ J ∈ K ∧ T₀.numNodes + J.numNodes = m
              then 2 * (T₀.weight * J.weight) else 0)
              = ∑' T₀ : IncrementTree, ∑' J : IncrementTree, ∑' p : ℕ,
                  if p ≤ 2 * T₀.numNodes ∧ J ∈ K ∧ T₀.numNodes + J.numNodes = m
                  then 2 * (T₀.weight * J.weight) else 0 := by
                refine tsum_congr fun T₀ => ENNReal.tsum_comm
          _ = ∑' J : IncrementTree, ∑' T₀ : IncrementTree, ∑' p : ℕ,
                  if p ≤ 2 * T₀.numNodes ∧ J ∈ K ∧ T₀.numNodes + J.numNodes = m
                  then 2 * (T₀.weight * J.weight) else 0 := ENNReal.tsum_comm
    _ = ∑' J : IncrementTree, if J ∈ K ∧ J.numNodes ≤ m then
          ((2 * (2 * (m - J.numNodes) + 1) : ℕ) : ℝ≥0∞) *
            (∑' T₀ : IncrementTree,
              if T₀.numNodes = m - J.numNodes then T₀.weight else 0) *
            J.weight
          else 0 := by
        refine tsum_congr fun J => ?_
        by_cases hJK : J ∈ K ∧ J.numNodes ≤ m
        · rw [ite_eq_left hJK]
          set r := m - J.numNodes
          have hsumT :
              (∑' T₀ : IncrementTree, ∑' p : ℕ,
                if p ≤ 2 * T₀.numNodes ∧ J ∈ K ∧ T₀.numNodes + J.numNodes = m
                then 2 * (T₀.weight * J.weight) else 0)
              = ∑' T₀ : IncrementTree, if T₀.numNodes = r then
                  ((2 * (2 * r + 1) : ℕ) : ℝ≥0∞) * (T₀.weight * J.weight) else 0 := by
            refine tsum_congr fun T₀ => ?_
            by_cases hT : T₀.numNodes = r
            · have hcondT : T₀.numNodes + J.numNodes = m := by omega
              rw [ite_eq_left hT]
              have hp_eq :
                  (∑' p : ℕ, if p ≤ 2 * T₀.numNodes ∧ J ∈ K ∧
                      T₀.numNodes + J.numNodes = m
                    then 2 * (T₀.weight * J.weight) else 0)
                  = ∑' p : ℕ, if p ≤ 2 * r then
                      2 * (T₀.weight * J.weight) else 0 := by
                refine tsum_congr fun p => ?_
                by_cases hp : p ≤ 2 * r
                · have hp' : p ≤ 2 * T₀.numNodes := by omega
                  rw [ite_eq_left ⟨hp', hJK.1, hcondT⟩, ite_eq_left hp]
                · have hp' : ¬ p ≤ 2 * T₀.numNodes := by omega
                  rw [ite_eq_right (fun h => hp (by omega)), ite_eq_right hp]
              rw [hp_eq, tsum_ite_le_mul r (2 * (T₀.weight * J.weight))]
              push_cast
              ring
            · rw [ite_eq_right hT]
              rw [ENNReal.tsum_eq_zero]
              intro p
              rw [ite_eq_right]
              rintro ⟨_, _, hsum⟩
              omega
          rw [hsumT]
          set C : ℝ≥0∞ := ((2 * (2 * r + 1) : ℕ) : ℝ≥0∞)
          calc
            (∑' T₀ : IncrementTree, if T₀.numNodes = r then
                C * (T₀.weight * J.weight) else 0)
                = ∑' T₀ : IncrementTree,
                    (if T₀.numNodes = r then T₀.weight else 0) * (C * J.weight) := by
                  refine tsum_congr fun T₀ => ?_
                  by_cases hT : T₀.numNodes = r
                  · rw [ite_eq_left hT, ite_eq_left hT]
                    ring
                  · rw [ite_eq_right hT, ite_eq_right hT, zero_mul]
            _ = (∑' T₀ : IncrementTree,
                  if T₀.numNodes = r then T₀.weight else 0) * (C * J.weight) := by
                  rw [ENNReal.tsum_mul_right]
            _ = C * (∑' T₀ : IncrementTree,
                  if T₀.numNodes = r then T₀.weight else 0) * J.weight := by
                  ring
        · rw [ite_eq_right hJK]
          rw [ENNReal.tsum_eq_zero]
          intro T₀
          rw [ENNReal.tsum_eq_zero]
          intro p
          rw [ite_eq_right]
          rintro ⟨_, hKJ, hsum⟩
          exact hJK ⟨hKJ, by omega⟩

private lemma rpow_three_halves_eq {x : ℝ} (hx : 0 ≤ x) :
    x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  rw [Real.rpow_div_two_eq_sqrt 3 hx]
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, pow_two]
  have hsq : Real.sqrt x * Real.sqrt x = x := by
    rw [← pow_two, Real.sq_sqrt hx]
  rw [hsq]

private lemma graft_coeff_bound {r m : ℕ} {κ : ℝ} (hκ : 0 < κ) (hm : 1 ≤ m)
    (hr1 : 1 ≤ r) (hκm : κ * (m : ℝ) ≤ (r : ℝ)) :
    (2 * (r : ℝ) + 1) / (r : ℝ) ^ (3 / 2 : ℝ) ≤
      (24 / Real.sqrt κ) * (m : ℝ) * (1 / (8 * (m : ℝ) ^ (3 / 2 : ℝ))) := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hsrpos : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.mpr hrpos
  have hsmpos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hmpos
  have hsκpos : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ
  have hrpow : (r : ℝ) ^ (3 / 2 : ℝ) = (r : ℝ) * Real.sqrt (r : ℝ) :=
    rpow_three_halves_eq hrpos.le
  have hmpow : (m : ℝ) ^ (3 / 2 : ℝ) = (m : ℝ) * Real.sqrt (m : ℝ) :=
    rpow_three_halves_eq hmpos.le
  have h1 : (2 * (r : ℝ) + 1) / (r : ℝ) ^ (3 / 2 : ℝ) ≤ 3 / Real.sqrt (r : ℝ) := by
    rw [hrpow]
    have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
    have hnum : 2 * (r : ℝ) + 1 ≤ 3 * (r : ℝ) := by linarith
    calc
      (2 * (r : ℝ) + 1) / ((r : ℝ) * Real.sqrt (r : ℝ))
          ≤ (3 * (r : ℝ)) / ((r : ℝ) * Real.sqrt (r : ℝ)) := by gcongr
      _ = 3 / Real.sqrt (r : ℝ) := by field_simp [hrpos.ne', hsrpos.ne']
  have hsqrt_le : Real.sqrt (κ * (m : ℝ)) ≤ Real.sqrt (r : ℝ) := Real.sqrt_le_sqrt hκm
  have h2 : 3 / Real.sqrt (r : ℝ) ≤ 3 / (Real.sqrt κ * Real.sqrt (m : ℝ)) := by
    have hmul : Real.sqrt (κ * (m : ℝ)) = Real.sqrt κ * Real.sqrt (m : ℝ) :=
      Real.sqrt_mul hκ.le (m : ℝ)
    rw [← hmul]
    exact div_le_div_of_nonneg_left (by norm_num)
      (Real.sqrt_pos.mpr (mul_pos hκ hmpos)) hsqrt_le
  refine h1.trans (h2.trans ?_)
  have hRHS : (24 / Real.sqrt κ) * (m : ℝ) * (1 / (8 * (m : ℝ) ^ (3 / 2 : ℝ))) =
      3 / (Real.sqrt κ * Real.sqrt (m : ℝ)) := by
    rw [hmpow]
    field_simp [hsκpos.ne', hmpos.ne', hsmpos.ne']
    ring
  rw [hRHS]

/-- **Mean number of grafted parts of a given kind.** For a set `K` of trees with at most
`(1 - κ) m` edges, the mean number of ways to obtain a uniform tree with `m` edges by grafting
a tree of `K` is at most a constant times `m` times the weight of `K`. -/
theorem exists_lintegral_encard_graft_le {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (K : Set IncrementTree), 1 ≤ m →
      (∀ J ∈ K, (J.numNodes : ℝ) ≤ (1 - κ) * m) →
      ∫⁻ T, (({x : IncrementTree × ℕ × IncrementTree |
          x.2.1 ≤ 2 * x.1.numNodes ∧ x.2.2 ∈ K ∧
            T.1 = IncrementTree.graft x.1 x.2.1 x.2.2}.encard : ℕ∞) : ℝ≥0∞)
          ∂(uniformLaw (IncrementTreeWithEdges m) : Measure (IncrementTreeWithEdges m)) ≤
        ENNReal.ofReal (C * m) *
          ∑' J : IncrementTree, K.indicator IncrementTree.weight J := by
  refine ⟨24 / Real.sqrt κ, by positivity, ?_⟩
  intro m K hm hK
  classical
  let W : ℕ → ℝ≥0∞ := fun n =>
    ∑' T : IncrementTree, if T.numNodes = n then T.weight else 0
  let G : IncrementTree → ℝ≥0∞ := fun T =>
    (({x : IncrementTree × ℕ × IncrementTree |
        x.2.1 ≤ 2 * x.1.numNodes ∧ x.2.2 ∈ K ∧
          T = IncrementTree.graft x.1 x.2.1 x.2.2}.encard : ℕ∞) : ℝ≥0∞)
  change ∫⁻ T : IncrementTreeWithEdges m, G T.1
      ∂(uniformLaw (IncrementTreeWithEdges m) : Measure (IncrementTreeWithEdges m)) ≤ _
  rw [IncrementTreeWithEdges.lintegral_uniformLaw_eq m G]
  let Num : ℝ≥0∞ := ∑' T : IncrementTree,
    if T.numNodes = m then T.weight * G T else 0
  have hNumid : Num = ∑' J : IncrementTree, if J ∈ K ∧ J.numNodes ≤ m then
      ((2 * (2 * (m - J.numNodes) + 1) : ℕ) : ℝ≥0∞) * W (m - J.numNodes) * J.weight
      else 0 := by
    dsimp [Num, G, W]
    exact tsum_weight_encard_eq m K
  have hKlt : ∀ J ∈ K, J.numNodes < m := by
    intro J hJK
    have hle := hK J hJK
    have hκm : 0 < κ * (m : ℝ) := by
      have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
      positivity
    have hltR : (J.numNodes : ℝ) < (m : ℝ) := by
      have : (1 - κ) * (m : ℝ) = (m : ℝ) - κ * (m : ℝ) := by ring
      nlinarith
    exact_mod_cast hltR
  have hNumid' : Num = ∑' J : IncrementTree, if J ∈ K then
      ((2 * (2 * (m - J.numNodes) + 1) : ℕ) : ℝ≥0∞) * W (m - J.numNodes) * J.weight
      else 0 := by
    rw [hNumid]
    refine tsum_congr fun J => ?_
    by_cases hJK : J ∈ K
    · have hJm : J.numNodes ≤ m := le_of_lt (hKlt J hJK)
      rw [ite_eq_left ⟨hJK, hJm⟩, ite_eq_left hJK]
    · rw [ite_eq_right (fun h => hJK h.1), ite_eq_right hJK]
  let A : ℝ≥0∞ := ENNReal.ofReal ((24 / Real.sqrt κ) * (m : ℝ))
  have hpoint : ∀ J ∈ K,
      ((2 * (2 * (m - J.numNodes) + 1) : ℕ) : ℝ≥0∞) * W (m - J.numNodes) ≤
        A * W m := by
    intro J hJK
    set r := m - J.numNodes
    have hJlt : J.numNodes < m := hKlt J hJK
    have hr1 : 1 ≤ r := by omega
    have hκm : κ * (m : ℝ) ≤ (r : ℝ) := by
      have hle := hK J hJK
      have hcast : (r : ℝ) = (m : ℝ) - (J.numNodes : ℝ) := by
        dsimp [r]
        rw [Nat.cast_sub (le_of_lt hJlt)]
      rw [hcast]
      nlinarith
    have hWr_le : W r ≤ ENNReal.ofReal (1 / (2 * (r : ℝ) ^ (3 / 2 : ℝ))) := by
      dsimp [W]
      exact IncrementTree.tsum_numNodes_eq_le r hr1
    have hWm_ge : ENNReal.ofReal (1 / (8 * (m : ℝ) ^ (3 / 2 : ℝ))) ≤ W m := by
      dsimp [W]
      exact IncrementTree.le_tsum_numNodes_eq m hm
    have hcoeff_eq : ((2 * (2 * r + 1) : ℕ) : ℝ≥0∞) =
        ENNReal.ofReal (2 * (2 * (r : ℝ) + 1)) := by
      rw [← ENNReal.ofReal_natCast]
      congr 1
      push_cast
      ring
    have hprod_le : ((2 * (2 * r + 1) : ℕ) : ℝ≥0∞) * W r ≤
        A * ENNReal.ofReal (1 / (8 * (m : ℝ) ^ (3 / 2 : ℝ))) := by
      calc
        ((2 * (2 * r + 1) : ℕ) : ℝ≥0∞) * W r
            ≤ ((2 * (2 * r + 1) : ℕ) : ℝ≥0∞) *
                ENNReal.ofReal (1 / (2 * (r : ℝ) ^ (3 / 2 : ℝ))) :=
              mul_le_mul_right hWr_le _
        _ = ENNReal.ofReal ((2 * (2 * (r : ℝ) + 1)) *
                (1 / (2 * (r : ℝ) ^ (3 / 2 : ℝ)))) := by
              rw [hcoeff_eq, ← ENNReal.ofReal_mul (by positivity)]
        _ = ENNReal.ofReal ((2 * (r : ℝ) + 1) / (r : ℝ) ^ (3 / 2 : ℝ)) := by
              congr 1
              have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
              field_simp [hr0]
        _ ≤ ENNReal.ofReal ((24 / Real.sqrt κ) * (m : ℝ) *
                (1 / (8 * (m : ℝ) ^ (3 / 2 : ℝ)))) :=
              ENNReal.ofReal_le_ofReal (graft_coeff_bound hκ hm hr1 hκm)
        _ = A * ENNReal.ofReal (1 / (8 * (m : ℝ) ^ (3 / 2 : ℝ))) := by
              dsimp [A]
              rw [ENNReal.ofReal_mul (by positivity)]
    exact hprod_le.trans (mul_le_mul_right hWm_ge A)
  have hNum_le : Num ≤ (A * W m) *
      ∑' J : IncrementTree, K.indicator IncrementTree.weight J := by
    calc
      Num = ∑' J : IncrementTree, if J ∈ K then
            ((2 * (2 * (m - J.numNodes) + 1) : ℕ) : ℝ≥0∞) *
              W (m - J.numNodes) * J.weight
            else 0 := hNumid'
      _ ≤ ∑' J : IncrementTree, (A * W m) * K.indicator IncrementTree.weight J := by
            refine ENNReal.tsum_le_tsum fun J => ?_
            by_cases hJK : J ∈ K
            · rw [ite_eq_left hJK, Set.indicator_of_mem hJK]
              exact mul_le_mul_left (hpoint J hJK) J.weight
            · rw [ite_eq_right hJK, Set.indicator_of_notMem hJK]
              simp
      _ = (A * W m) * ∑' J : IncrementTree, K.indicator IncrementTree.weight J := by
            rw [ENNReal.tsum_mul_left]
  have hWpos : W m ≠ 0 := by
    have hlow : ENNReal.ofReal (1 / (8 * (m : ℝ) ^ (3 / 2 : ℝ))) ≤ W m := by
      dsimp [W]
      exact IncrementTree.le_tsum_numNodes_eq m hm
    have hpos : 0 < ENNReal.ofReal (1 / (8 * (m : ℝ) ^ (3 / 2 : ℝ))) := by
      apply ENNReal.ofReal_pos.mpr
      positivity
    exact ne_of_gt (lt_of_lt_of_le hpos hlow)
  have hWtop : W m ≠ ⊤ := by
    have hup : W m ≤ ENNReal.ofReal (1 / (2 * (m : ℝ) ^ (3 / 2 : ℝ))) := by
      dsimp [W]
      exact IncrementTree.tsum_numNodes_eq_le m hm
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hup
  rw [ENNReal.div_le_iff hWpos hWtop]
  calc
    Num ≤ (A * W m) * ∑' J : IncrementTree, K.indicator IncrementTree.weight J := hNum_le
    _ = (A * ∑' J : IncrementTree, K.indicator IncrementTree.weight J) * W m := by ring

end BrownianMap

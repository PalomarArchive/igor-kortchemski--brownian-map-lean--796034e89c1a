/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Quadrangulations.Graft
import all BrownianMap.Quadrangulations.SubtreeCorners

/-!
# Contour of a grafted tree, and decomposition at two corners

The contour heights and labels of `graft T p J` are those of `T` with those of `J`, shifted by the
value of `T` at `p`, inserted at the position `p`. Every tree with two corners is a grafted tree
whose grafted part contains both corners and whose root is visited between them.
-/

@[expose] public section

namespace BrownianMap

namespace IncrementTree

private theorem join_nil (T : IncrementTree) : join T .nil = T := by
  induction T with
  | nil => rfl
  | node ε t s iht ihs => simp [join, ihs]

private theorem contourHeights_ne_nil (T : IncrementTree) (h : ℕ) :
    T.contourHeights h ≠ [] := by
  cases T <;> simp [contourHeights]

private theorem contourHeights_join (P Q : IncrementTree) (h : ℕ) :
    contourHeights (join P Q) h =
      (contourHeights P h).dropLast ++ contourHeights Q h := by
  induction P with
  | nil => simp [join, contourHeights]
  | node ε t s iht ihs =>
      change h :: (contourHeights t (h + 1) ++ contourHeights (join s Q) h) =
        (h :: (contourHeights t (h + 1) ++ contourHeights s h)).dropLast ++
          contourHeights Q h
      have hs_ne : contourHeights s h ≠ [] := contourHeights_ne_nil s h
      have htail : contourHeights t (h + 1) ++ contourHeights s h ≠ [] :=
        List.append_ne_nil_of_right_ne_nil _ hs_ne
      rw [List.dropLast_cons_of_ne_nil htail,
        List.dropLast_append_of_ne_nil hs_ne, ihs]
      simp [List.append_assoc]

private theorem getD_contourHeights_join_left (P Q : IncrementTree) {i : ℕ}
    (hi : i < 2 * P.numNodes) :
    (contourHeights (join P Q) 0).getD i 0 =
      (contourHeights P 0).getD i 0 := by
  rw [contourHeights_join]
  have hlen : (contourHeights P 0).dropLast.length = 2 * P.numNodes := by
    rw [List.length_dropLast, length_contourHeights]
    omega
  have hi' : i < (contourHeights P 0).dropLast.length := by rwa [hlen]
  rw [List.getD_append _ _ _ _ hi']
  have hi_len : i < (contourHeights P 0).length := by
    rw [length_contourHeights]
    omega
  rw [List.getD_eq_getElem (l := (contourHeights P 0).dropLast) (d := 0) (n := i) hi']
  rw [List.getElem_dropLast]
  rw [← List.getD_eq_getElem (l := contourHeights P 0) (d := 0) (n := i) hi_len]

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

private theorem getD_contourLabels_join_left (P Q : IncrementTree) {i : ℕ}
    (hi : i < 2 * P.numNodes) :
    (contourLabels (join P Q) 0).getD i 0 =
      (contourLabels P 0).getD i 0 := by
  rw [contourLabels_join]
  have hlen : (contourLabels P 0).dropLast.length = 2 * P.numNodes := by
    rw [List.length_dropLast, length_contourLabels]
    omega
  have hi' : i < (contourLabels P 0).dropLast.length := by rwa [hlen]
  rw [List.getD_append _ _ _ _ hi']
  have hi_len : i < (contourLabels P 0).length := by
    rw [length_contourLabels]
    omega
  rw [List.getD_eq_getElem (l := (contourLabels P 0).dropLast) (d := 0) (n := i) hi']
  rw [List.getElem_dropLast]
  rw [← List.getD_eq_getElem (l := contourLabels P 0) (d := 0) (n := i) hi_len]

private theorem getD_contourLabels_join_right (P Q : IncrementTree) {i : ℕ}
    (hi : 2 * P.numNodes ≤ i) :
    (contourLabels (join P Q) 0).getD i 0 =
      (contourLabels Q 0).getD (i - 2 * P.numNodes) 0 := by
  rw [contourLabels_join]
  have hlen : (contourLabels P 0).dropLast.length = 2 * P.numNodes := by
    rw [List.length_dropLast, length_contourLabels]
    omega
  rw [List.getD_append_right _ _ _ _ (by rwa [hlen])]
  congr 1
  omega

private theorem getD_contourHeights_last (T : IncrementTree) :
    (T.contourHeights 0).getD (2 * T.numNodes) 0 = 0 := by
  induction T with
  | nil => simp [contourHeights]
  | node ε t s iht ihs =>
      have hge : 2 * t.numNodes + 2 ≤ 2 * (BinaryTree.node ε t s).numNodes := by
        simp only [BinaryTree.numNodes]
        omega
      rw [getD_contourHeights_node_s ε t s hge]
      have hsub : 2 * (BinaryTree.node ε t s).numNodes - (2 * t.numNodes + 2) =
          2 * s.numNodes := by
        simp only [BinaryTree.numNodes]
        omega
      rw [hsub]
      exact ihs

private theorem getD_contourLabels_last (T : IncrementTree) :
    (T.contourLabels 0).getD (2 * T.numNodes) 0 = 0 := by
  induction T with
  | nil => simp [contourLabels]
  | node ε t s iht ihs =>
      have hge : 2 * t.numNodes + 2 ≤ 2 * (BinaryTree.node ε t s).numNodes := by
        simp only [BinaryTree.numNodes]
        omega
      rw [getD_contourLabels_node_s ε t s hge]
      have hsub : 2 * (BinaryTree.node ε t s).numNodes - (2 * t.numNodes + 2) =
          2 * s.numNodes := by
        simp only [BinaryTree.numNodes]
        omega
      rw [hsub]
      exact ihs

/-- The number of edges of a tree with a grafted tree. -/
theorem numNodes_graft (T : IncrementTree) (p : ℕ) (J : IncrementTree) :
    (graft T p J).numNodes = T.numNodes + J.numNodes := by
  induction T generalizing p with
  | nil =>
      cases p with
      | zero =>
          rw [graft, numNodes_join]
          simp
      | succ p =>
          rw [graft]
          simp
  | node ε t s iht ihs =>
      cases p with
      | zero =>
          rw [graft, numNodes_join]
          omega
      | succ p =>
          rw [graft]
          by_cases h : p ≤ 2 * t.numNodes
          · rw [ite_eq_left h]
            simp only [BinaryTree.numNodes, iht]
            omega
          · rw [ite_eq_right h]
            simp only [BinaryTree.numNodes, ihs]
            omega

private theorem getD_contourHeights_graft_zero (T J : IncrementTree) {i : ℕ}
    (hi : i ≤ 2 * (T.numNodes + J.numNodes)) :
    ((graft T 0 J).contourHeights 0).getD i 0 =
      if i ≤ 2 * J.numNodes then (J.contourHeights 0).getD i 0
      else (T.contourHeights 0).getD (i - 2 * J.numNodes) 0 := by
  rw [show graft T 0 J = join J T from by rw [graft]]
  by_cases h : i < 2 * J.numNodes
  · rw [ite_eq_left (le_of_lt h), getD_contourHeights_join_left J T h]
  · by_cases h' : i = 2 * J.numNodes
    · subst h'
      rw [ite_eq_left le_rfl, getD_contourHeights_join_right J T le_rfl]
      have hsub : 2 * J.numNodes - 2 * J.numNodes = 0 := by omega
      rw [hsub, getD_contourHeights_zero, getD_contourHeights_last]
    · have hgt : 2 * J.numNodes < i := by omega
      rw [ite_eq_right (by omega : ¬ i ≤ 2 * J.numNodes),
        getD_contourHeights_join_right J T (le_of_lt hgt)]

/-- The contour heights of a tree with a grafted tree. -/
theorem getD_contourHeights_graft (T J : IncrementTree) {p : ℕ}
    (hp : p ≤ 2 * T.numNodes) {i : ℕ}
    (hi : i ≤ 2 * (T.numNodes + J.numNodes)) :
    ((graft T p J).contourHeights 0).getD i 0 =
      if i < p then (T.contourHeights 0).getD i 0
      else if i ≤ p + 2 * J.numNodes then
        (T.contourHeights 0).getD p 0 + (J.contourHeights 0).getD (i - p) 0
      else (T.contourHeights 0).getD (i - 2 * J.numNodes) 0 := by
  induction T generalizing p i with
  | nil =>
      have hp0 : p = 0 := by simp at hp; omega
      subst hp0
      have hi' : i ≤ 2 * J.numNodes := by simpa using hi
      rw [show graft .nil 0 J = J from by rw [graft, join_nil]]
      have hnil0 : (contourHeights .nil 0).getD 0 0 = 0 := by simp [contourHeights]
      rw [ite_eq_right (by omega : ¬ i < 0), ite_eq_left (by simpa using hi'),
        hnil0, Nat.sub_zero, zero_add]
  | node ε t s iht ihs =>
      cases p with
      | zero =>
          rw [getD_contourHeights_graft_zero (BinaryTree.node ε t s) J hi]
          have h0 : (contourHeights (BinaryTree.node ε t s) 0).getD 0 0 = 0 :=
            getD_contourHeights_zero _
          rw [ite_eq_right (by omega : ¬ i < 0)]
          by_cases hle : i ≤ 2 * J.numNodes
          · have hle' : i ≤ 0 + 2 * J.numNodes := by omega
            rw [ite_eq_left hle, ite_eq_left hle', h0, Nat.sub_zero, zero_add]
          · have hle' : ¬ i ≤ 0 + 2 * J.numNodes := by omega
            rw [ite_eq_right hle, ite_eq_right hle']
      | succ p =>
          by_cases hpt : p ≤ 2 * t.numNodes
          · have hgp : graft (BinaryTree.node ε t s) (p + 1) J =
                BinaryTree.node ε (graft t p J) s := by
              rw [graft]
              rw [ite_eq_left hpt]
            by_cases hi0 : i = 0
            · subst hi0
              rw [ite_eq_left (by omega : 0 < p + 1), hgp]
              simp only [getD_contourHeights_zero]
            · have hi1 : 1 ≤ i := by omega
              by_cases hle : i ≤ 2 * (graft t p J).numNodes + 1
              · rw [hgp, getD_contourHeights_node_t ε (graft t p J) s hi1 hle]
                have hisub : i - 1 ≤ 2 * (t.numNodes + J.numNodes) := by
                  rw [numNodes_graft] at hle
                  omega
                have hIH := iht (p := p) (hp := hpt) (i := i - 1) hisub
                rw [hIH]
                by_cases h1 : i - 1 < p
                · rw [ite_eq_left h1, ite_eq_left (by omega : i < p + 1)]
                  rw [getD_contourHeights_node_t ε t s hi1 (by omega)]
                · by_cases h2 : i - 1 ≤ p + 2 * J.numNodes
                  · rw [ite_eq_right h1, ite_eq_left h2,
                      ite_eq_right (by omega : ¬ i < p + 1),
                      ite_eq_left (by omega : i ≤ p + 1 + 2 * J.numNodes)]
                    rw [getD_contourHeights_node_t ε t s (by omega : 1 ≤ p + 1)
                      (by omega)]
                    have hidx : i - 1 - p = i - (p + 1) := by omega
                    have hp1 : p + 1 - 1 = p := by omega
                    rw [hidx, hp1]
                    omega
                  · rw [ite_eq_right h1, ite_eq_right h2,
                      ite_eq_right (by omega : ¬ i < p + 1),
                      ite_eq_right (by omega : ¬ i ≤ p + 1 + 2 * J.numNodes)]
                    have hidx1 : 1 ≤ i - 2 * J.numNodes := by omega
                    have hidx2 : i - 2 * J.numNodes ≤ 2 * t.numNodes + 1 := by
                      rw [numNodes_graft] at hle
                      omega
                    rw [getD_contourHeights_node_t ε t s hidx1 hidx2]
                    have hidx3 : i - 1 - 2 * J.numNodes = i - 2 * J.numNodes - 1 := by
                      omega
                    rw [hidx3]
              · have hge : 2 * (graft t p J).numNodes + 2 ≤ i := by omega
                rw [hgp, getD_contourHeights_node_s ε (graft t p J) s hge]
                have hp2nJ : p + 1 + 2 * J.numNodes < i := by
                  rw [numNodes_graft] at hge
                  omega
                rw [ite_eq_right (by omega : ¬ i < p + 1),
                  ite_eq_right (by omega : ¬ i ≤ p + 1 + 2 * J.numNodes)]
                have hidx2 : 2 * t.numNodes + 2 ≤ i - 2 * J.numNodes := by
                  rw [numNodes_graft] at hge
                  omega
                rw [getD_contourHeights_node_s ε t s hidx2]
                congr 1
                rw [numNodes_graft]
                omega
          · have hp_ge : 2 * t.numNodes + 1 ≤ p := by omega
            have hp'' : p - 2 * t.numNodes - 1 ≤ 2 * s.numNodes := by
              simp only [BinaryTree.numNodes] at hp
              omega
            have hgp : graft (BinaryTree.node ε t s) (p + 1) J =
                BinaryTree.node ε t (graft s (p - 2 * t.numNodes - 1) J) := by
              rw [graft]
              rw [ite_eq_right hpt]
            by_cases hi0 : i = 0
            · subst hi0
              rw [ite_eq_left (by omega : 0 < p + 1), hgp]
              simp only [getD_contourHeights_zero]
            · have hi1 : 1 ≤ i := by omega
              by_cases hle : i ≤ 2 * t.numNodes + 1
              · have hlt : i < p + 1 := by omega
                rw [ite_eq_left hlt, hgp,
                  getD_contourHeights_node_t ε t (graft s (p - 2 * t.numNodes - 1) J)
                    hi1 hle,
                  getD_contourHeights_node_t ε t s hi1 hle]
              · have hge : 2 * t.numNodes + 2 ≤ i := by omega
                have hi_j : i - (2 * t.numNodes + 2) ≤
                    2 * (s.numNodes + J.numNodes) := by
                  simp only [BinaryTree.numNodes] at hi
                  omega
                have hIH := ihs (p := p - 2 * t.numNodes - 1) (hp := hp'')
                  (i := i - (2 * t.numNodes + 2)) hi_j
                rw [hgp, getD_contourHeights_node_s ε t
                  (graft s (p - 2 * t.numNodes - 1) J) hge]
                rw [hIH]
                by_cases h1 : i - (2 * t.numNodes + 2) < p - 2 * t.numNodes - 1
                · rw [ite_eq_left h1, ite_eq_left (by omega : i < p + 1)]
                  rw [getD_contourHeights_node_s ε t s hge]
                · by_cases h2 : i - (2 * t.numNodes + 2) ≤
                      (p - 2 * t.numNodes - 1) + 2 * J.numNodes
                  · rw [ite_eq_right h1, ite_eq_left h2,
                      ite_eq_right (by omega : ¬ i < p + 1),
                      ite_eq_left (by omega : i ≤ p + 1 + 2 * J.numNodes)]
                    rw [getD_contourHeights_node_s ε t s (by omega : 2 * t.numNodes + 2 ≤ p + 1)]
                    have hidx : i - (2 * t.numNodes + 2) - (p - 2 * t.numNodes - 1) =
                        i - (p + 1) := by omega
                    have hidx2 : p + 1 - (2 * t.numNodes + 2) =
                        p - 2 * t.numNodes - 1 := by omega
                    rw [hidx, hidx2]
                  · rw [ite_eq_right h1, ite_eq_right h2,
                      ite_eq_right (by omega : ¬ i < p + 1),
                      ite_eq_right (by omega : ¬ i ≤ p + 1 + 2 * J.numNodes)]
                    have hidx2 : 2 * t.numNodes + 2 ≤ i - 2 * J.numNodes := by omega
                    rw [getD_contourHeights_node_s ε t s hidx2]
                    congr 1
                    omega

private theorem getD_contourLabels_graft_zero (T J : IncrementTree) {i : ℕ}
    (hi : i ≤ 2 * (T.numNodes + J.numNodes)) :
    ((graft T 0 J).contourLabels 0).getD i 0 =
      if i ≤ 2 * J.numNodes then (J.contourLabels 0).getD i 0
      else (T.contourLabels 0).getD (i - 2 * J.numNodes) 0 := by
  rw [show graft T 0 J = join J T from by rw [graft]]
  by_cases h : i < 2 * J.numNodes
  · rw [ite_eq_left (le_of_lt h), getD_contourLabels_join_left J T h]
  · by_cases h' : i = 2 * J.numNodes
    · subst h'
      rw [ite_eq_left le_rfl, getD_contourLabels_join_right J T le_rfl]
      have hsub : 2 * J.numNodes - 2 * J.numNodes = 0 := by omega
      rw [hsub, getD_contourLabels_zero, getD_contourLabels_last]
    · have hgt : 2 * J.numNodes < i := by omega
      rw [ite_eq_right (by omega : ¬ i ≤ 2 * J.numNodes),
        getD_contourLabels_join_right J T (le_of_lt hgt)]

/-- The contour labels of a tree with a grafted tree. -/
theorem getD_contourLabels_graft (T J : IncrementTree) {p : ℕ}
    (hp : p ≤ 2 * T.numNodes) {i : ℕ}
    (hi : i ≤ 2 * (T.numNodes + J.numNodes)) :
    ((graft T p J).contourLabels 0).getD i 0 =
      if i < p then (T.contourLabels 0).getD i 0
      else if i ≤ p + 2 * J.numNodes then
        (T.contourLabels 0).getD p 0 + (J.contourLabels 0).getD (i - p) 0
      else (T.contourLabels 0).getD (i - 2 * J.numNodes) 0 := by
  induction T generalizing p i with
  | nil =>
      have hp0 : p = 0 := by simp at hp; omega
      subst hp0
      have hi' : i ≤ 2 * J.numNodes := by simpa using hi
      rw [show graft .nil 0 J = J from by rw [graft, join_nil]]
      have hnil0 : (contourLabels .nil 0).getD 0 0 = 0 := by simp [contourLabels]
      rw [ite_eq_right (by omega : ¬ i < 0), ite_eq_left (by simpa using hi'),
        hnil0, Nat.sub_zero, zero_add]
  | node ε t s iht ihs =>
      cases p with
      | zero =>
          rw [getD_contourLabels_graft_zero (BinaryTree.node ε t s) J hi]
          have h0 : (contourLabels (BinaryTree.node ε t s) 0).getD 0 0 = 0 :=
            getD_contourLabels_zero _ 0 0
          rw [ite_eq_right (by omega : ¬ i < 0)]
          by_cases hle : i ≤ 2 * J.numNodes
          · have hle' : i ≤ 0 + 2 * J.numNodes := by omega
            rw [ite_eq_left hle, ite_eq_left hle', h0, Nat.sub_zero, zero_add]
          · have hle' : ¬ i ≤ 0 + 2 * J.numNodes := by omega
            rw [ite_eq_right hle, ite_eq_right hle']
      | succ p =>
          by_cases hpt : p ≤ 2 * t.numNodes
          · have hgp : graft (BinaryTree.node ε t s) (p + 1) J =
                BinaryTree.node ε (graft t p J) s := by
              rw [graft]
              rw [ite_eq_left hpt]
            by_cases hi0 : i = 0
            · subst hi0
              rw [ite_eq_left (by omega : 0 < p + 1), hgp]
              simp only [getD_contourLabels_zero]
            · have hi1 : 1 ≤ i := by omega
              by_cases hle : i ≤ 2 * (graft t p J).numNodes + 1
              · rw [hgp, getD_contourLabels_node_t ε (graft t p J) s hi1 (by omega)]
                have hisub : i - 1 ≤ 2 * (t.numNodes + J.numNodes) := by
                  rw [numNodes_graft] at hle
                  omega
                have hIH := iht (p := p) (hp := hpt) (i := i - 1) hisub
                rw [hIH]
                by_cases h1 : i - 1 < p
                · rw [ite_eq_left h1, ite_eq_left (by omega : i < p + 1),
                    getD_contourLabels_node_t ε t s hi1 (by omega)]
                · by_cases h2 : i - 1 ≤ p + 2 * J.numNodes
                  · rw [ite_eq_right h1, ite_eq_left h2,
                      ite_eq_right (by omega : ¬ i < p + 1),
                      ite_eq_left (by omega : i ≤ p + 1 + 2 * J.numNodes)]
                    rw [getD_contourLabels_node_t ε t s (by omega : 1 ≤ p + 1)
                      (by omega)]
                    have hidx : i - 1 - p = i - (p + 1) := by omega
                    have hp1 : p + 1 - 1 = p := by omega
                    rw [hidx, hp1]
                    ring
                  · rw [ite_eq_right h1, ite_eq_right h2,
                      ite_eq_right (by omega : ¬ i < p + 1),
                      ite_eq_right (by omega : ¬ i ≤ p + 1 + 2 * J.numNodes)]
                    have hidx1 : 1 ≤ i - 2 * J.numNodes := by omega
                    have hidx2 : i - 2 * J.numNodes < 2 * t.numNodes + 2 := by
                      rw [numNodes_graft] at hle
                      omega
                    rw [getD_contourLabels_node_t ε t s hidx1 hidx2]
                    have hidx3 : i - 1 - 2 * J.numNodes = i - 2 * J.numNodes - 1 := by
                      omega
                    rw [hidx3]
              · have hge : 2 * (graft t p J).numNodes + 2 ≤ i := by omega
                rw [hgp, getD_contourLabels_node_s ε (graft t p J) s hge]
                have hp2nJ : p + 1 + 2 * J.numNodes < i := by
                  rw [numNodes_graft] at hge
                  omega
                rw [ite_eq_right (by omega : ¬ i < p + 1),
                  ite_eq_right (by omega : ¬ i ≤ p + 1 + 2 * J.numNodes)]
                have hidx2 : 2 * t.numNodes + 2 ≤ i - 2 * J.numNodes := by
                  rw [numNodes_graft] at hge
                  omega
                rw [getD_contourLabels_node_s ε t s hidx2]
                congr 1
                rw [numNodes_graft]
                omega
          · have hp_ge : 2 * t.numNodes + 1 ≤ p := by omega
            have hp'' : p - 2 * t.numNodes - 1 ≤ 2 * s.numNodes := by
              simp only [BinaryTree.numNodes] at hp
              omega
            have hgp : graft (BinaryTree.node ε t s) (p + 1) J =
                BinaryTree.node ε t (graft s (p - 2 * t.numNodes - 1) J) := by
              rw [graft]
              rw [ite_eq_right hpt]
            by_cases hi0 : i = 0
            · subst hi0
              rw [ite_eq_left (by omega : 0 < p + 1), hgp]
              simp only [getD_contourLabels_zero]
            · have hi1 : 1 ≤ i := by omega
              by_cases hle : i ≤ 2 * t.numNodes + 1
              · have hlt : i < p + 1 := by omega
                rw [ite_eq_left hlt, hgp,
                  getD_contourLabels_node_t ε t (graft s (p - 2 * t.numNodes - 1) J)
                    hi1 (by omega),
                  getD_contourLabels_node_t ε t s hi1 (by omega)]
              · have hge : 2 * t.numNodes + 2 ≤ i := by omega
                have hi_j : i - (2 * t.numNodes + 2) ≤
                    2 * (s.numNodes + J.numNodes) := by
                  simp only [BinaryTree.numNodes] at hi
                  omega
                have hIH := ihs (p := p - 2 * t.numNodes - 1) (hp := hp'')
                  (i := i - (2 * t.numNodes + 2)) hi_j
                rw [hgp, getD_contourLabels_node_s ε t
                  (graft s (p - 2 * t.numNodes - 1) J) hge]
                rw [hIH]
                by_cases h1 : i - (2 * t.numNodes + 2) < p - 2 * t.numNodes - 1
                · rw [ite_eq_left h1, ite_eq_left (by omega : i < p + 1)]
                  rw [getD_contourLabels_node_s ε t s hge]
                · by_cases h2 : i - (2 * t.numNodes + 2) ≤
                      (p - 2 * t.numNodes - 1) + 2 * J.numNodes
                  · rw [ite_eq_right h1, ite_eq_left h2,
                      ite_eq_right (by omega : ¬ i < p + 1),
                      ite_eq_left (by omega : i ≤ p + 1 + 2 * J.numNodes)]
                    rw [getD_contourLabels_node_s ε t s (by omega : 2 * t.numNodes + 2 ≤ p + 1)]
                    have hidx : i - (2 * t.numNodes + 2) - (p - 2 * t.numNodes - 1) =
                        i - (p + 1) := by omega
                    have hidx2 : p + 1 - (2 * t.numNodes + 2) =
                        p - 2 * t.numNodes - 1 := by omega
                    rw [hidx, hidx2]
                  · rw [ite_eq_right h1, ite_eq_right h2,
                      ite_eq_right (by omega : ¬ i < p + 1),
                      ite_eq_right (by omega : ¬ i ≤ p + 1 + 2 * J.numNodes)]
                    have hidx2 : 2 * t.numNodes + 2 ≤ i - 2 * J.numNodes := by omega
                    rw [getD_contourLabels_node_s ε t s hidx2]
                    congr 1
                    omega

private theorem isGraftAt_self (T : IncrementTree) {k v b : ℕ}
    (hk : k ≤ 2 * T.numNodes) (hv : v ≤ 2 * T.numNodes)
    (hb : b ∈ Set.uIcc k v) (hzero : (T.contourHeights 0).getD b 0 = 0) :
    IsGraftAt T .nil T 0 b k v := by
  refine ⟨?_, ?_, ?_, ?_, hb, ?_⟩
  · rw [graft, join_nil]
  · simp
  · simp only [Set.mem_Icc, zero_add]
    exact ⟨Nat.zero_le k, hk⟩
  · simp only [Set.mem_Icc, zero_add]
    exact ⟨Nat.zero_le v, hv⟩
  · simpa using hzero

/-- **Decomposition of a tree at two corners.** Every tree with two corners `k` and `v` is obtained
by grafting a tree that contains `k` and `v` and whose root is visited between them. -/
theorem exists_isGraftAt (T : IncrementTree) {k v : ℕ}
    (hk : k ≤ 2 * T.numNodes) (hv : v ≤ 2 * T.numNodes) :
    ∃ (T₀ J : IncrementTree) (p b : ℕ), IsGraftAt T T₀ J p b k v := by
  induction T generalizing k v with
  | nil =>
      have hk0 : k = 0 := by simp at hk; omega
      have hv0 : v = 0 := by simp at hv; omega
      subst hk0
      subst hv0
      refine ⟨.nil, .nil, 0, 0, ?_⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [graft]
        rfl
      · simp
      · simp
      · simp
      · simp
      · simp [contourHeights]
  | node ε t s iht ihs =>
      simp only [BinaryTree.numNodes] at hk hv
      by_cases h1 : 1 ≤ k ∧ k ≤ 2 * t.numNodes + 1 ∧
          1 ≤ v ∧ v ≤ 2 * t.numNodes + 1
      · obtain ⟨hk1, hkt, hv1, hvt⟩ := h1
        have hk' : k - 1 ≤ 2 * t.numNodes := by omega
        have hv' : v - 1 ≤ 2 * t.numNodes := by omega
        obtain ⟨T₀, J, p, b, hI⟩ := iht (k := k - 1) (v := v - 1) hk' hv'
        refine ⟨BinaryTree.node ε T₀ s, J, p + 1, b + 1, ?_⟩
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hI.eq_graft, graft, ite_eq_left hI.le]
        · have hp : p ≤ 2 * T₀.numNodes := hI.le
          simp only [BinaryTree.numNodes]
          omega
        · have hkl := hI.left_mem
          simp only [Set.mem_Icc] at hkl ⊢
          omega
        · have hvr := hI.right_mem
          simp only [Set.mem_Icc] at hvr ⊢
          omega
        · have hbu := hI.mem_uIcc
          rw [Set.mem_uIcc] at hbu ⊢
          omega
        · have hp_ge : p ≤ b := by
            have hkl := hI.left_mem
            have hvr := hI.right_mem
            have hbu := hI.mem_uIcc
            simp only [Set.mem_Icc] at hkl hvr
            rw [Set.mem_uIcc] at hbu
            omega
          have hsub : b + 1 - (p + 1) = b - p := by omega
          rw [hsub]
          exact hI.height_eq_zero
      · by_cases h2 : 2 * t.numNodes + 2 ≤ k ∧ 2 * t.numNodes + 2 ≤ v
        · obtain ⟨hk2, hv2⟩ := h2
          have hk' : k - (2 * t.numNodes + 2) ≤ 2 * s.numNodes := by omega
          have hv' : v - (2 * t.numNodes + 2) ≤ 2 * s.numNodes := by omega
          obtain ⟨T₀, J, p, b, hI⟩ := ihs (k := k - (2 * t.numNodes + 2))
            (v := v - (2 * t.numNodes + 2)) hk' hv'
          refine ⟨BinaryTree.node ε t T₀, J, p + 2 * t.numNodes + 2,
            b + 2 * t.numNodes + 2, ?_⟩
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · have hpc : p + 2 * t.numNodes + 2 =
                (p + 2 * t.numNodes + 1) + 1 := by omega
            rw [hpc, graft,
              ite_eq_right (by omega : ¬ p + 2 * t.numNodes + 1 ≤ 2 * t.numNodes)]
            have hsub : p + 2 * t.numNodes + 1 - 2 * t.numNodes - 1 = p := by omega
            rw [hsub, ← hI.eq_graft]
          · have hp : p ≤ 2 * T₀.numNodes := hI.le
            simp only [BinaryTree.numNodes]
            omega
          · have hkl := hI.left_mem
            simp only [Set.mem_Icc] at hkl ⊢
            omega
          · have hvr := hI.right_mem
            simp only [Set.mem_Icc] at hvr ⊢
            omega
          · have hbu := hI.mem_uIcc
            rw [Set.mem_uIcc] at hbu ⊢
            omega
          · have hp_ge : p ≤ b := by
              have hkl := hI.left_mem
              have hvr := hI.right_mem
              have hbu := hI.mem_uIcc
              simp only [Set.mem_Icc] at hkl hvr
              rw [Set.mem_uIcc] at hbu
              omega
            have hsub : b + 2 * t.numNodes + 2 -
                (p + 2 * t.numNodes + 2) = b - p := by omega
            rw [hsub]
            exact hI.height_eq_zero
        · by_cases h0 : k = 0 ∨ v = 0
          · have hb : 0 ∈ Set.uIcc k v := by
              rw [Set.mem_uIcc]
              omega
            exact ⟨.nil, BinaryTree.node ε t s, 0, 0,
              isGraftAt_self _ hk hv hb (getD_contourHeights_zero _)⟩
          · have hkpos : 1 ≤ k := by omega
            have hvpos : 1 ≤ v := by omega
            have hb : 2 * t.numNodes + 2 ∈ Set.uIcc k v := by
              rw [Set.mem_uIcc]
              omega
            have hzero : (contourHeights (BinaryTree.node ε t s) 0).getD
                (2 * t.numNodes + 2) 0 = 0 := by
              rw [getD_contourHeights_node_s ε t s (by omega)]
              have hsub : 2 * t.numNodes + 2 - (2 * t.numNodes + 2) = 0 := by omega
              rw [hsub]
              exact getD_contourHeights_zero _
            exact ⟨.nil, BinaryTree.node ε t s, 0, 2 * t.numNodes + 2,
              isGraftAt_self _ hk hv hb hzero⟩

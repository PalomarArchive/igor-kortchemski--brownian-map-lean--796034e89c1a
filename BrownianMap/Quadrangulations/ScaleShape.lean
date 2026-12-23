/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Quadrangulations.Barrier
public import BrownianMap.Quadrangulations.CornerTable
public import BrownianMap.Quadrangulations.FirstHitLaw
public import BrownianMap.Quadrangulations.GoodScales
import BrownianMap.Quadrangulations.SameContour
import BrownianMap.Quadrangulations.TreeContour
import all BrownianMap.Quadrangulations.CornerTable
import all BrownianMap.Quadrangulations.FirstHitLaw
import all BrownianMap.Quadrangulations.Reroot
import all BrownianMap.Quadrangulations.SafeWitness

/-!
# The shape of a barrier from a good scale

A good scale along the ancestral line of the first visit of the least label gives a block of a
right barrier: the tree of the scale is a block, the heights and labels along the line up to the
first low state give the ancestor and the bounds, and the positions far from the first visit are
outside the block.
-/

@[expose] public section

namespace BrownianMap
open IncrementTree SpineChain

/-! ### The parts of the contour after the line -/

/-- The tree of the `j`-th part of the contour of the assembled tree, for `j ≤ l.length`: the
entry `j` of `ascent` if `j < l.length`, and the tree after the line at the root otherwise. -/
private def sideTree (l : List SpineStep) (x : ℤ) (A : IncrementTree) (j : ℕ) : IncrementTree :=
  if h : j < l.length then
    ((ascent l x A)[j]'(by rw [ascent_length]; exact h)).1
  else headAfter l A

/-- The `j`-th state of the line, read in `0 :: (ascent l x A).map Prod.snd`. -/
private def state (l : List SpineStep) (x : ℤ) (A : IncrementTree) (j : ℕ) : ℕ :=
  (0 :: (ascent l x A).map Prod.snd).getD j 0

/-- The position of the start of the `j`-th part of the contour of the assembled tree. -/
private def alpha (l : List SpineStep) (x : ℤ) (A : IncrementTree) : ℕ → ℕ
  | 0 => (exploredLabels l x).length
  | j + 1 => alpha l x A j + 2 * (sideTree l x A j).numNodes + 1

private lemma sideTree_eq_after (l : List SpineStep) (x : ℤ) (A : IncrementTree) {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j ≤ l.length) :
    sideTree l x A j = (l.get ⟨l.length - j, by omega⟩).after := by
  by_cases hlt : j < l.length
  · simp only [sideTree, hlt, ↓reduceDIte]
    have hget := get_ascent_eq_ofFn (l := l) (x := x) (R := A) j hlt
    rw [hget]
    have hjne : ¬ (j = 0) := by omega
    simp only [hjne, ↓reduceDIte]
  · have hjeq : j = l.length := by omega
    have hpos : 0 < l.length := by omega
    cases l with
    | nil => simp at hpos
    | cons b l'' =>
        subst hjeq
        have hnot : ¬ ((b :: l'').length < (b :: l'').length) := by simp
        simp only [sideTree, hnot, ↓reduceDIte]
        simp only [headAfter, List.length_cons, Nat.sub_self]
        exact congrArg (fun t : SpineStep => t.after)
          (List.getElem_cons_zero b l'' (by simp)).symm

private lemma sideTree_zero (l : List SpineStep) (x : ℤ) (A : IncrementTree) :
    sideTree l x A 0 = A := by
  cases l with
  | nil => rfl
  | cons a l' =>
      have h0 : 0 < (a :: l').length := by simp
      simp only [sideTree, h0, ↓reduceDIte]
      have hget := get_ascent_eq_ofFn (l := a :: l') (x := x) (R := A) 0 h0
      rw [hget]
      simp

private lemma sideTree_cons_le (a : SpineStep) (l' : List SpineStep) (x : ℤ)
    (A : IncrementTree) {j : ℕ} (hj : j ≤ l'.length) :
    sideTree (a :: l') x A j = sideTree l' (x + a.incr) A j := by
  by_cases hj0 : j = 0
  · subst hj0
    rw [sideTree_zero, sideTree_zero]
  · have hjpos : 1 ≤ j := by omega
    rw [sideTree_eq_after (a :: l') x A hjpos (by simp; omega),
      sideTree_eq_after l' (x + (a.incr : ℤ)) A hjpos hj]
    have hL : (a :: l').get ⟨(a :: l').length - j, by simp; omega⟩ =
        l'.get ⟨l'.length - j, by omega⟩ := by
      simp only [List.length_cons]
      have hidx : l'.length + 1 - j = (l'.length - j) + 1 := by omega
      simp only [hidx]
      exact List.getElem_cons_succ a l' (l'.length - j) (by simp; omega)
    rw [hL]

private lemma sideTree_cons_last (a : SpineStep) (l' : List SpineStep) (x : ℤ)
    (A : IncrementTree) :
    sideTree (a :: l') x A (l'.length + 1) = a.after := by
  rw [sideTree_eq_after (a :: l') x A (j := l'.length + 1) (by omega) (by simp)]
  have h0 : (a :: l').length - (l'.length + 1) = 0 := by simp
  simp only [h0]
  exact congrArg (fun t : SpineStep => t.after)
    (List.getElem_cons_zero a l' (by simp))

private lemma state_zero (l : List SpineStep) (x : ℤ) (A : IncrementTree) :
    state l x A 0 = 0 := by
  simp [state]

private lemma state_cons_le (a : SpineStep) (l' : List SpineStep) (x : ℤ)
    (A : IncrementTree) {j : ℕ} (hj : j ≤ l'.length) :
    state (a :: l') x A j = state l' (x + a.incr) A j := by
  have hcons : ascent (a :: l') x A =
      ascent l' (x + a.incr) A ++ [(headAfter l' A, x.toNat)] := by
    simp [ascent]
  have hlen : (ascent l' (x + a.incr) A).length = l'.length := ascent_length _ _ _
  simp only [state]
  rw [hcons, List.map_append, List.map_singleton]
  have hsplit : (0 :: (List.map Prod.snd (ascent l' (x + (a.incr : ℤ)) A) ++ [x.toNat])).getD j 0 =
      ((0 :: List.map Prod.snd (ascent l' (x + (a.incr : ℤ)) A)) ++ [x.toNat]).getD j 0 := rfl
  rw [hsplit, List.getD_append (0 :: List.map Prod.snd (ascent l' (x + (a.incr : ℤ)) A))
    [x.toNat] 0 j (by simp [hlen]; omega)]

private lemma state_cons_last (a : SpineStep) (l' : List SpineStep) (x : ℤ)
    (A : IncrementTree) :
    state (a :: l') x A (l'.length + 1) = x.toNat := by
  have hcons : ascent (a :: l') x A =
      ascent l' (x + a.incr) A ++ [(headAfter l' A, x.toNat)] := by
    simp [ascent]
  have hlen : (ascent l' (x + a.incr) A).length = l'.length := ascent_length _ _ _
  simp only [state]
  rw [hcons, List.map_append, List.map_singleton]
  have hsplit : (0 :: (List.map Prod.snd (ascent l' (x + (a.incr : ℤ)) A) ++ [x.toNat])).getD
      (l'.length + 1) 0 =
      ((0 :: List.map Prod.snd (ascent l' (x + (a.incr : ℤ)) A)) ++ [x.toNat]).getD (l'.length + 1)
          0 := rfl
  rw [hsplit, List.getD_append_right (0 :: List.map Prod.snd (ascent l' (x + (a.incr : ℤ)) A))
    [x.toNat] 0 (l'.length + 1) (by simp [hlen])]
  simp [hlen]

private lemma alpha_cons_le (a : SpineStep) (l' : List SpineStep) (x : ℤ)
    (A : IncrementTree) {j : ℕ} (hj : j ≤ l'.length) :
    alpha (a :: l') x A j = (a.before.contourLabels x).length + alpha l' (x + a.incr) A j := by
  induction j with
  | zero =>
      simp [alpha, exploredLabels]
  | succ j ih =>
      have hj' : j ≤ l'.length := by omega
      have hα : alpha (a :: l') x A j =
          (a.before.contourLabels x).length + alpha l' (x + a.incr) A j := ih hj'
      rw [alpha, hα, alpha]
      have hs : sideTree (a :: l') x A j = sideTree l' (x + a.incr) A j :=
        sideTree_cons_le a l' x A hj'
      rw [hs]
      ring

private lemma numNodes_assemble_cons (a : SpineStep) (l : List SpineStep) (A : IncrementTree) :
    (assemble (a :: l) A).numNodes =
      (assemble l A).numNodes + a.before.numNodes + a.after.numNodes + 1 := by
  simp only [assemble]
  rw [numNodes_join]
  simp only [BinaryTree.numNodes]
  omega

private lemma length_before_labels (a : SpineStep) (x : ℤ) :
    (a.before.contourLabels x).length = 2 * a.before.numNodes + 1 :=
  length_contourLabels a.before x

private lemma length_before_heights (a : SpineStep) (h : ℕ) :
    (a.before.contourHeights h).length = 2 * a.before.numNodes + 1 :=
  length_contourHeights a.before h

private lemma getD_map_add_nat (L : List ℕ) (c : ℕ) {p : ℕ} (hp : p < L.length) :
    (L.map (· + c)).getD p 0 = c + L.getD p 0 := by
  rw [List.getD_eq_getElem _ _ (by simpa using hp), List.getElem_map,
    List.getD_eq_getElem _ _ hp]
  omega

private lemma getD_map_add_int (L : List ℤ) (c : ℤ) (d : ℤ) {p : ℕ} (hp : p < L.length) :
    (L.map (· + c)).getD p d = L.getD p d + c := by
  rw [List.getD_eq_getElem _ _ (by simpa using hp), List.getElem_map,
    List.getD_eq_getElem _ _ hp]

private lemma getD_contourHeights_add (T : IncrementTree) (h : ℕ) {p : ℕ}
    (hp : p < (T.contourHeights 0).length) :
    (T.contourHeights h).getD p 0 = h + (T.contourHeights 0).getD p 0 := by
  have hc := contourHeights_add T 0 h
  simp only [zero_add] at hc
  rw [hc, getD_map_add_nat _ h hp]

private lemma getD_contourLabels_add (T : IncrementTree) (z : ℤ) {p : ℕ}
    (hp : p < (T.contourLabels 0).length) :
    (T.contourLabels z).getD p 0 = z + (T.contourLabels 0).getD p 0 := by
  have hc := contourLabels_add T 0 z
  simp only [zero_add] at hc
  rw [hc, getD_map_add_int _ z 0 (by simpa using hp)]
  ring

private lemma step1 (l : List SpineStep) (x : ℤ) (A : IncrementTree) (hl : IsFirstHit l x)
    (h : ℕ) (z : ℤ) :
    (∀ j ≤ l.length, ∀ p ≤ 2 * (sideTree l x A j).numNodes,
      alpha l x A j + p ≤ 2 * (assemble l A).numNodes ∧
      ((assemble l A).contourHeights h).getD (alpha l x A j + p) 0 =
        h + (l.length - j) + ((sideTree l x A j).contourHeights 0).getD p 0 ∧
      ((assemble l A).contourLabels z).getD (alpha l x A j + p) 0 =
        (z + (state l x A j : ℤ) - x) +
          ((sideTree l x A j).contourLabels 0).getD p 0) ∧
    alpha l x A l.length + 2 * (headAfter l A).numNodes =
      2 * (assemble l A).numNodes := by
  induction l generalizing x A h z with
  | nil =>
      have hx : x = 0 := by simpa [IsFirstHit] using hl
      refine ⟨?_, ?_⟩
      · intro j hj p hp
        have hj0 : j = 0 := Nat.le_zero.mp hj
        subst hj0
        simp only [sideTree_zero, state_zero, alpha, exploredLabels, List.length_nil,
          Nat.sub_zero, Nat.zero_add, assemble]
        have hp' : p ≤ 2 * A.numNodes := by simpa [sideTree_zero] using hp
        have hpLen : p < (A.contourHeights 0).length := by
          rw [length_contourHeights]; omega
        have hpLenL : p < (A.contourLabels 0).length := by
          rw [length_contourLabels]; omega
        refine ⟨by simpa [assemble] using hp', ?_, ?_⟩
        · rw [getD_contourHeights_add A h hpLen]
          omega
        · rw [getD_contourLabels_add A z hpLenL]
          subst hx
          ring
      · simp [assemble, headAfter, alpha, exploredLabels]
  | cons a l' ih =>
      rcases hl with ⟨hxpos, -, hl'⟩
      have hIH := ih (x + a.incr) A hl' (h + 1) (z + a.incr)
      rcases hIH with ⟨hIH, hIHiv⟩
      let shift : ℕ := (a.before.contourLabels x).length
      have hshiftN : shift = 2 * a.before.numNodes + 1 := length_before_labels a x
      have hshiftH : (a.before.contourHeights h).length = shift := by
        rw [length_before_heights, hshiftN]
      have hshiftL : (a.before.contourLabels z).length = shift := by
        rw [length_before_labels, hshiftN]
      refine ⟨?_, ?_⟩
      · intro j hj p hp
        simp only [List.length_cons] at hj
        rcases lt_or_eq_of_le hj with hlt | hjeq
        · -- j ≤ l'.length
          have hj' : j ≤ l'.length := by omega
          have hα : alpha (a :: l') x A j = shift + alpha l' (x + a.incr) A j :=
            alpha_cons_le a l' x A hj'
          have hs : sideTree (a :: l') x A j = sideTree l' (x + a.incr) A j :=
            sideTree_cons_le a l' x A hj'
          have hst : state (a :: l') x A j = state l' (x + a.incr) A j :=
            state_cons_le a l' x A hj'
          have hp' : p ≤ 2 * (sideTree l' (x + a.incr) A j).numNodes := by
            rw [← hs]; exact hp
          rcases hIH j hj' p hp' with ⟨hb, hH, hL⟩
          refine ⟨?_, ?_, ?_⟩
          · rw [hα, numNodes_assemble_cons, hshiftN]
            omega
          · rw [hα, hs, contourHeights_assemble_cons a l' A h]
            have hrLen : alpha l' (x + a.incr) A j + p <
                ((assemble l' A).contourHeights (h + 1)).length := by
              rw [length_contourHeights]; omega
            have hgroup : shift + (alpha l' (x + a.incr) A j + p) =
                shift + alpha l' (x + a.incr) A j + p := by omega
            rw [← hgroup]
            rw [List.getD_append_right (a.before.contourHeights h)
              ((assemble l' A).contourHeights (h + 1) ++ a.after.contourHeights h) 0
              (shift + (alpha l' (x + a.incr) A j + p)) (by omega)]
            rw [hshiftH, Nat.add_sub_cancel_left]
            rw [List.getD_append ((assemble l' A).contourHeights (h + 1))
              (a.after.contourHeights h) 0 (alpha l' (x + a.incr) A j + p) hrLen]
            rw [hH]
            simp only [List.length_cons]
            omega
          · rw [hα, hs, contourLabels_assemble_cons a l' A z, hst]
            have hrLen : alpha l' (x + a.incr) A j + p <
                ((assemble l' A).contourLabels (z + a.incr)).length := by
              rw [length_contourLabels]; omega
            have hgroup : shift + (alpha l' (x + a.incr) A j + p) =
                shift + alpha l' (x + a.incr) A j + p := by omega
            rw [← hgroup]
            rw [List.getD_append_right (a.before.contourLabels z)
              ((assemble l' A).contourLabels (z + a.incr) ++ a.after.contourLabels z) 0
              (shift + (alpha l' (x + a.incr) A j + p)) (by omega)]
            rw [hshiftL, Nat.add_sub_cancel_left]
            rw [List.getD_append ((assemble l' A).contourLabels (z + a.incr))
              (a.after.contourLabels z) 0 (alpha l' (x + a.incr) A j + p) hrLen]
            rw [hL]
            ring
        · -- j = l'.length + 1
          subst hjeq
          have hαtop : alpha (a :: l') x A (l'.length + 1) =
              shift + 2 * (assemble l' A).numNodes + 1 := by
            rw [alpha, alpha_cons_le a l' x A (le_refl l'.length)]
            have hs' : sideTree (a :: l') x A l'.length = headAfter l' A := by
              rw [sideTree_cons_le a l' x A (le_refl l'.length)]
              simp [sideTree]
            rw [hs']
            omega
          have hs : sideTree (a :: l') x A (l'.length + 1) = a.after :=
            sideTree_cons_last a l' x A
          have hst : state (a :: l') x A (l'.length + 1) = x.toNat :=
            state_cons_last a l' x A
          have hp' : p ≤ 2 * a.after.numNodes := by simpa [hs] using hp
          rw [hαtop, hs, hst]
          simp only [List.length_cons]
          refine ⟨?_, ?_, ?_⟩
          · rw [numNodes_assemble_cons, hshiftN]
            omega
          · rw [contourHeights_assemble_cons a l' A h, ← List.append_assoc]
            have hmidLen : ((assemble l' A).contourHeights (h + 1)).length =
                2 * (assemble l' A).numNodes + 1 := length_contourHeights _ _
            have hprefLen : (a.before.contourHeights h ++
                (assemble l' A).contourHeights (h + 1)).length =
                shift + (2 * (assemble l' A).numNodes + 1) := by
              rw [List.length_append, hshiftH, hmidLen]
            have hidx : shift + 2 * (assemble l' A).numNodes + 1 + p =
                (a.before.contourHeights h ++
                  (assemble l' A).contourHeights (h + 1)).length + p := by
              rw [hprefLen]; omega
            rw [hidx]
            rw [List.getD_append_right
              (a.before.contourHeights h ++ (assemble l' A).contourHeights (h + 1))
              (a.after.contourHeights h) 0
              ((a.before.contourHeights h ++
                (assemble l' A).contourHeights (h + 1)).length + p) (by omega)]
            rw [Nat.add_sub_cancel_left]
            have hpLen : p < (a.after.contourHeights 0).length := by
              rw [length_contourHeights]; omega
            rw [getD_contourHeights_add a.after h hpLen]
            omega
          · rw [contourLabels_assemble_cons a l' A z, ← List.append_assoc]
            have hmidLen : ((assemble l' A).contourLabels (z + a.incr)).length =
                2 * (assemble l' A).numNodes + 1 := length_contourLabels _ _
            have hprefLen : (a.before.contourLabels z ++
                (assemble l' A).contourLabels (z + a.incr)).length =
                shift + (2 * (assemble l' A).numNodes + 1) := by
              rw [List.length_append, hshiftL, hmidLen]
            have hidx : shift + 2 * (assemble l' A).numNodes + 1 + p =
                (a.before.contourLabels z ++
                  (assemble l' A).contourLabels (z + a.incr)).length + p := by
              rw [hprefLen]; omega
            rw [hidx]
            rw [List.getD_append_right
              (a.before.contourLabels z ++ (assemble l' A).contourLabels (z + a.incr))
              (a.after.contourLabels z) 0
              ((a.before.contourLabels z ++
                (assemble l' A).contourLabels (z + a.incr)).length + p) (by omega)]
            rw [Nat.add_sub_cancel_left]
            have hpLen : p < (a.after.contourLabels 0).length := by
              rw [length_contourLabels]; omega
            rw [getD_contourLabels_add a.after z hpLen]
            have hxnat : ((x.toNat : ℕ) : ℤ) = x := Int.toNat_of_nonneg hxpos.le
            rw [hxnat]
            ring
      · have hαtop : alpha (a :: l') x A (l'.length + 1) =
            shift + 2 * (assemble l' A).numNodes + 1 := by
          rw [alpha, alpha_cons_le a l' x A (le_refl l'.length)]
          have hs' : sideTree (a :: l') x A l'.length = headAfter l' A := by
            rw [sideTree_cons_le a l' x A (le_refl l'.length)]
            simp [sideTree]
          rw [hs']
          omega
        simp only [List.length_cons]
        rw [hαtop, headAfter, numNodes_assemble_cons, hshiftN]
        omega

private lemma alpha_lt_succ (l : List SpineStep) (x : ℤ) (A : IncrementTree) (j : ℕ) :
    alpha l x A j < alpha l x A (j + 1) := by
  rw [alpha]
  omega

private lemma alpha_le_of_le (l : List SpineStep) (x : ℤ) (A : IncrementTree) {j k : ℕ}
    (hjk : j ≤ k) : alpha l x A j ≤ alpha l x A k := by
  induction hjk with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (le_of_lt (alpha_lt_succ l x A _))

private lemma alpha_lt_of_lt (l : List SpineStep) (x : ℤ) (A : IncrementTree) {j k : ℕ}
    (hjk : j < k) : alpha l x A j < alpha l x A k := by
  have h1 := alpha_lt_succ l x A j
  have h2 := alpha_le_of_le l x A (Nat.succ_le_of_lt hjk)
  exact lt_of_lt_of_le h1 h2

private lemma height_alpha_zero (l : List SpineStep) (x : ℤ) (A : IncrementTree)
    (hl : IsFirstHit l x) :
    ((assemble l A).contourHeights 0).getD (alpha l x A 0) 0 = l.length := by
  have hstep := ((step1 l x A hl 0 0).1 0 (Nat.zero_le _) 0 (by simp)).2.1
  rw [Nat.add_zero, sideTree_zero, getD_contourHeights_zero] at hstep
  simpa using hstep

private lemma height_ge_alpha (l : List SpineStep) (x : ℤ) (A : IncrementTree)
    (hl : IsFirstHit l x) {j : ℕ} (hj : j ≤ l.length) :
    ∀ p, alpha l x A 0 ≤ p → p ≤ alpha l x A j →
      l.length - j ≤ ((assemble l A).contourHeights 0).getD p 0 := by
  induction j with
  | zero =>
      intro p h0 hp
      have hpeq : p = alpha l x A 0 := le_antisymm hp h0
      subst hpeq
      rw [height_alpha_zero l x A hl]
      omega
  | succ j ih =>
      intro p h0 hp
      by_cases hle : p ≤ alpha l x A j
      · have h := ih (by omega) p (by omega) hle
        omega
      · have hpj : alpha l x A j < p := by omega
        have hjn : j < l.length := by omega
        have hjle : j ≤ l.length := by omega
        have hbound : p - alpha l x A j ≤ 2 * (sideTree l x A j).numNodes + 1 := by
          rw [alpha] at hp
          omega
        by_cases hwithin : p - alpha l x A j ≤ 2 * (sideTree l x A j).numNodes
        · have hstep := ((step1 l x A hl 0 0).1 j hjle (p - alpha l x A j) hwithin).2.1
          have hp_eq : alpha l x A j + (p - alpha l x A j) = p := by omega
          rw [hp_eq] at hstep
          omega
        · have hpeq : p = alpha l x A (j + 1) := by
            rw [alpha] at hp ⊢
            omega
          subst hpeq
          have hstep := ((step1 l x A hl 0 0).1 (j + 1) (by omega) 0
            (by simp)).2.1
          rw [show alpha l x A (j + 1) + 0 = alpha l x A (j + 1) by omega] at hstep
          rw [hstep]
          have hroot : ((sideTree l x A (j + 1)).contourHeights 0).getD 0 0 = 0 :=
            getD_contourHeights_zero _
          rw [hroot]
          omega

private lemma height_step_disj (T : IncrementTree) {i : ℕ} (hi : i < 2 * T.numNodes) :
    (T.contourHeights 0).getD (i + 1) 0 = (T.contourHeights 0).getD i 0 + 1 ∨
      (T.contourHeights 0).getD i 0 = (T.contourHeights 0).getD (i + 1) 0 + 1 := by
  have h := height_step T i hi
  rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)] at h
  rcases h with h1 | h2
  · left
    omega
  · right
    omega

private lemma exists_height_between (H : ℕ → ℕ) : ∀ {a b k : ℕ}, a ≤ b →
    (∀ q, a ≤ q → q < b → H (q + 1) = H q + 1 ∨ H q = H (q + 1) + 1) →
    H a ≤ k → k ≤ H b → ∃ q, a ≤ q ∧ q ≤ b ∧ H q = k := by
  intro a b
  induction b with
  | zero =>
      intro k hab _ hlo hhi
      have ha0 : a = 0 := Nat.le_zero.mp hab
      subst ha0
      exact ⟨0, le_rfl, le_rfl, le_antisymm hlo hhi⟩
  | succ b ih =>
      intro k hab hstep hlo hhi
      rcases lt_or_eq_of_le hab with hlt | heq
      · have hab' : a ≤ b := by omega
        by_cases hle : k ≤ H b
        · obtain ⟨q, hq1, hq2, hq3⟩ :=
            ih (k := k) hab' (fun q h1 h2 => hstep q h1 (by omega)) hlo hle
          exact ⟨q, hq1, by omega, hq3⟩
        · have hltk : H b < k := Nat.lt_of_not_ge hle
          have hstepb := hstep b hab' (by omega)
          rcases hstepb with hup | hdown
          · have hk : H (b + 1) = k := by omega
            exact ⟨b + 1, by omega, le_rfl, hk⟩
          · omega
      · have hhi' : k ≤ H a := by rw [heq]; exact hhi
        exact ⟨a, le_rfl, by omega, le_antisymm hlo hhi'⟩

private lemma exists_last_height (T : IncrementTree) {s k : ℕ}
    (hsN : s ≤ 2 * T.numNodes)
    (hk : k ≤ (T.contourHeights 0).getD s 0) :
    ∃ π ≤ s, (T.contourHeights 0).getD π 0 = k ∧
      ∀ p, π < p → p ≤ s → k < (T.contourHeights 0).getD p 0 := by
  classical
  let H : ℕ → ℕ := fun p => (T.contourHeights 0).getD p 0
  have hH0 : H 0 = 0 := getD_contourHeights_zero T
  have hstep : ∀ q, 0 ≤ q → q < s →
      H (q + 1) = H q + 1 ∨ H q = H (q + 1) + 1 := by
    intro q _ hq
    exact height_step_disj T (by omega)
  obtain ⟨p, -, hp2, hp3⟩ :=
    exists_height_between H (a := 0) (b := s) (k := k) (Nat.zero_le _) hstep
      (by omega) hk
  let π := Nat.findGreatest (fun p => H p = k) s
  have hπH : H π = k :=
    Nat.findGreatest_spec (P := fun p => H p = k) (n := s) (m := p) hp2 hp3
  have hπs : π ≤ s := Nat.findGreatest_le s
  refine ⟨π, hπs, hπH, ?_⟩
  intro q hπq hqs
  have hqne : H q ≠ k :=
    Nat.findGreatest_is_greatest (P := fun p => H p = k) (k := q) hπq hqs
  rcases lt_or_ge (H q) k with hlt | hge
  · obtain ⟨r, hqr, hrs, hrk⟩ :=
      exists_height_between H (a := q) (b := s) (k := k) hqs
        (fun t ht1 ht2 => hstep t (by omega) ht2) (le_of_lt hlt) hk
    have hπr : π < r := by omega
    exact absurd hrk
      (Nat.findGreatest_is_greatest (P := fun p => H p = k) (k := r) hπr hrs)
  · exact lt_of_le_of_ne hge (Ne.symm hqne)

private lemma shallow_contourLabels (T : IncrementTree) {d : ℝ} (hT : Shallow d T) {p : ℕ}
    (hp : p ≤ 2 * T.numNodes) :
    -d < (((T.contourLabels 0).getD p 0 : ℤ) : ℝ) := by
  have hlen : p < (T.contourLabels 0).length := by
    rw [length_contourLabels]; omega
  have hmem : (T.contourLabels 0).getD p 0 ∈ T.contourLabels 0 := by
    rw [List.getD_eq_getElem _ _ hlen]
    exact List.getElem_mem hlen
  have hv : (T.contourLabels 0).getD p 0 ∈ T.vertexLabels 0 :=
    (mem_contourLabels_iff T 0 _).1 hmem
  exact hT _ hv

private lemma isDepth_contourLabels_ge (J : IncrementTree) {μ : ℕ}
    (h : IsDepth (cornerVertex J.plane) J.vertexLabel μ) (p : ℕ) :
    -(μ : ℤ) ≤ (J.contourLabels 0).getD p 0 := by
  unfold IsDepth at h
  have h0 : (J.contourLabels 0).getD 0 0 = 0 := getD_contourLabels_zero_self J 0
  have hleast := h.2 ⟨cornerVertex J.plane p, rfl⟩
  rw [vertexLabel_cornerVertex J 0, h0] at hleast
  rw [vertexLabel_cornerVertex J p] at hleast
  simpa using hleast

private lemma IsFirstPosition.unique {L : ℕ → ℤ} {y : ℤ} {s t : ℕ}
    (hs : IsFirstPosition L y s) (ht : IsFirstPosition L y t) : s = t := by
  rcases lt_trichotomy s t with h | h | h
  · have := ht.2 s h
    rw [hs.1] at this
    exact (lt_irrefl y this).elim
  · exact h
  · have := hs.2 t h
    rw [ht.1] at this
    exact (lt_irrefl y this).elim

private lemma upTo_prefix (b : ℕ) (q : List (IncrementTree × ℕ)) :
    ∃ rest, q = upTo b q ++ rest := by
  induction q with
  | nil => exact ⟨[], rfl⟩
  | cons p q ih =>
      rcases p with ⟨T, j⟩
      by_cases hj : j = b
      · refine ⟨q, ?_⟩
        rw [upTo, ite_eq_left hj]
        rfl
      · obtain ⟨rest, hrest⟩ := ih
        refine ⟨rest, ?_⟩
        conv_lhs => rw [hrest]
        rw [upTo, ite_eq_right hj]
        rfl

private lemma getD_eq_of_prefix {α : Type*} {l₁ l₂ : List α} (h : ∃ rest, l₂ = l₁ ++ rest)
    {j : ℕ} (hj : j < l₁.length) (d : α) : l₁.getD j d = l₂.getD j d := by
  rcases h with ⟨rest, rfl⟩
  exact (List.getD_append l₁ rest d j hj).symm

private lemma getElem_eq_of_prefix {α : Type*} {l₁ l₂ : List α} (h : ∃ rest, l₂ = l₁ ++ rest)
    {j : ℕ} (hj : j < l₁.length) (hj2 : j < l₂.length) : l₁[j] = l₂[j] := by
  rcases h with ⟨rest, rfl⟩
  exact (List.getElem_append_left hj).symm

private lemma contourLabels_zero_of_explored (l : List SpineStep) (x : ℤ) (A : IncrementTree)
    (hl : IsFirstHit l x) {p : ℕ} (hp : p < (exploredLabels l x).length) :
    ((assemble l A).contourLabels 0).getD p 0 = (exploredLabels l x).getD p 0 - x := by
  have hsum : x + (l.map fun a => (a.incr : ℤ)).sum = 0 := hl.add_sum_eq_zero
  have hcont := contourLabels_assemble l A x
  rw [hsum] at hcont
  have hshift : (assemble l A).contourLabels 0 =
      ((assemble l A).contourLabels x).map (· + (-x)) := by
    have h := contourLabels_add (assemble l A) x (-x)
    have hx : x + -x = 0 := by ring
    rwa [hx] at h
  have hpL : p < ((assemble l A).contourLabels x).length := by
    have := exploredLabels_length_lt_assemble l A x
    omega
  rw [hshift, getD_map_add_int _ (-x) 0 hpL]
  have hget : ((assemble l A).contourLabels x).getD p 0 = (exploredLabels l x).getD p 0 := by
    rw [hcont]
    exact List.getD_append (exploredLabels l x)
      (A.contourLabels 0 ++ unexploredLabels l x) 0 p hp
  rw [hget]
  ring

private lemma alpha_zero_firstPosition (l : List SpineStep) (x : ℤ) (A : IncrementTree)
    (hl : IsFirstHit l x) :
    IsFirstPosition (fun p => ((assemble l A).contourLabels 0).getD p 0)
      (-x) (alpha l x A 0) := by
  constructor
  · change ((assemble l A).contourLabels 0).getD (alpha l x A 0) 0 = -x
    have hstep := ((step1 l x A hl 0 0).1 0 (Nat.zero_le _) 0 (by simp)).2.2
    rw [Nat.add_zero, state_zero, sideTree_zero] at hstep
    rw [getD_contourLabels_zero_self A 0] at hstep
    rw [hstep]
    ring
  · intro p hp
    change -x < ((assemble l A).contourLabels 0).getD p 0
    have hlen : p < (exploredLabels l x).length := hp
    rw [contourLabels_zero_of_explored l x A hl hlen]
    have hmem : (exploredLabels l x).getD p 0 ∈ exploredLabels l x := by
      rw [List.getD_eq_getElem _ _ hlen]
      exact List.getElem_mem hlen
    have hpos := hl.pos_of_mem_exploredLabels _ hmem
    omega

private lemma step1_height_alpha (l : List SpineStep) (x : ℤ) (A : IncrementTree)
    (hl : IsFirstHit l x) {j : ℕ} (hj : j ≤ l.length) {q : ℕ}
    (hq : q ≤ 2 * (sideTree l x A j).numNodes) :
    ((assemble l A).contourHeights 0).getD (alpha l x A j + q) 0 =
      (l.length - j) + ((sideTree l x A j).contourHeights 0).getD q 0 := by
  have h := ((step1 l x A hl 0 0).1 j hj q hq).2.1
  simpa using h

private lemma step1_label_alpha (l : List SpineStep) (x : ℤ) (A : IncrementTree)
    (hl : IsFirstHit l x) {j : ℕ} (hj : j ≤ l.length) {q : ℕ}
    (hq : q ≤ 2 * (sideTree l x A j).numNodes) :
    ((assemble l A).contourLabels 0).getD (alpha l x A j + q) 0 =
      ((state l x A j : ℤ) - x) + ((sideTree l x A j).contourLabels 0).getD q 0 := by
  have h := ((step1 l x A hl 0 0).1 j hj q hq).2.2
  simpa using h

private lemma height_alpha (l : List SpineStep) (x : ℤ) (A : IncrementTree)
    (hl : IsFirstHit l x) {j : ℕ} (hj : j ≤ l.length) :
    ((assemble l A).contourHeights 0).getD (alpha l x A j) 0 = l.length - j := by
  have h := step1_height_alpha l x A hl hj (q := 0) (by simp)
  rw [Nat.add_zero] at h
  rw [getD_contourHeights_zero] at h
  exact h

private lemma label_alpha (l : List SpineStep) (x : ℤ) (A : IncrementTree)
    (hl : IsFirstHit l x) {j : ℕ} (hj : j ≤ l.length) :
    ((assemble l A).contourLabels 0).getD (alpha l x A j) 0 =
      (state l x A j : ℤ) - x := by
  have h := step1_label_alpha l x A hl hj (q := 0) (by simp)
  rw [Nat.add_zero] at h
  rw [getD_contourLabels_zero_self] at h
  simpa using h

private lemma exists_part_of_alpha (l : List SpineStep) (x : ℤ) (A : IncrementTree)
    {j p : ℕ} (hj : j ≤ l.length) (hp0 : alpha l x A 0 ≤ p) (hpj : p < alpha l x A j) :
    ∃ t < j, alpha l x A t ≤ p ∧
      p ≤ alpha l x A t + 2 * (sideTree l x A t).numNodes := by
  induction j with
  | zero => omega
  | succ j ih =>
      by_cases hlt : p < alpha l x A j
      · obtain ⟨t, htj, h1, h2⟩ := ih (by omega) hlt
        exact ⟨t, by omega, h1, h2⟩
      · have hge : alpha l x A j ≤ p := le_of_not_gt hlt
        rw [alpha] at hpj
        exact ⟨j, Nat.lt_succ_self j, hge, by omega⟩

private lemma isLabelledContour_vertexLabel (T : IncrementTree) :
    IsLabelledContour (cornerVertex T.plane) (2 * T.numNodes) T.vertexLabel := by
  have h := isLabelledContour_cornerVertex T.plane (abs_vertexLabel_step T)
  have hsize : T.plane.size = T.numNodes + 1 := size_plane T
  have hidx : 2 * (T.plane.size - 1) = 2 * T.numNodes := by omega
  rwa [hidx] at h

theorem exists_isRightBarrierShape {θ : BlockParam} {c q d w R : ℝ} (hR : 0 < R) (hq : 0 < q)
    (hβ₂ : 11 / 10 * q ≤ d - w - θ.β₂) (hβ₁ : d + w - θ.β₁ ≤ 13 / 10 * q)
    (hv : θ.v ≤ q / 20) (hc : c ≤ q / 20) (hdw : 3 * q ≤ d - w) (hD : d + w ≤ θ.D)
    {S : Set IncrementTree}
    (hS : ∀ J ∈ S, ∃ μ : ℕ,
      IsDepth (cornerVertex J.plane) J.vertexLabel μ ∧ |(μ : ℝ) - d * R| ≤ w * R)
    {r ε b s₀ s m : ℕ} {l : List SpineStep} {A : IncrementTree}
    (hl : IsFirstHit l r) (hgood : θ.GoodScale c R S (upTo b (ascent l r A)))
    (hbR : θ.D * R ≤ b) (hεR : (ε : ℝ) + 4 ≤ c * R)
    (hs : IsFirstPosition (fun p => ((assemble l A).contourLabels 0).getD p 0) (-r) s)
    (hrise : ∀ p, s₀ ≤ p → p ≤ s →
      ((((assemble l A).contourLabels 0).getD p 0 : ℤ) : ℝ) ≤ -r + θ.K * R)
    (hmb : ((assemble l A).contourLabels 0).getD m 0 ≤ -(r : ℤ) - b) :
    ∃ J ∈ S, ∃ B : BarrierData,
      IsRightBarrierShape (cornerVertex (assemble l A).plane) (assemble l A).vertexLabel
        (-r) ε s₀ s m B ∧
      B.low = ⌈q * R⌉₊ ∧ B.high = ⌊3 * q * R⌋₊ ∧ B.length = 2 * J.numNodes ∧
      (∀ p ≤ 2 * J.numNodes,
        ((assemble l A).contourHeights 0).getD (B.start + p) 0 =
            ((assemble l A).contourHeights 0).getD B.start 0 +
              (J.contourHeights 0).getD p 0 ∧
        ((assemble l A).contourLabels 0).getD (B.start + p) 0 =
            ((assemble l A).contourLabels 0).getD B.start 0 +
              (J.contourLabels 0).getD p 0) ∧
      ∀ t, IsFarPosition (fun p => ((assemble l A).contourHeights 0).getD p 0)
        (fun p => ((assemble l A).contourLabels 0).getD p 0) (-r + b) t s →
        ¬ (B.left < t ∧ t < B.right) := by
  classical
  let asc : List (IncrementTree × ℕ) := ascent l (r : ℤ) A
  let q' : List (IncrementTree × ℕ) := upTo b asc
  let sL : List ℕ := 0 :: q'.map Prod.snd
  let stL : List ℕ := 0 :: asc.map Prod.snd
  have hl' : IsFirstHit l (r : ℤ) := hl
  have hqpref : ∃ rest, asc = q' ++ rest := upTo_prefix b asc
  have hsPref : ∃ rest, stL = sL ++ rest := by
    rcases hqpref with ⟨rest, hEq⟩
    refine ⟨rest.map Prod.snd, ?_⟩
    change 0 :: asc.map Prod.snd = (0 :: q'.map Prod.snd) ++ rest.map Prod.snd
    rw [hEq, List.map_append]
    rfl
  have hstate_of_lt : ∀ {j : ℕ}, j < sL.length → sL.getD j 0 = state l (r : ℤ) A j := by
    intro j hj
    have h := getD_eq_of_prefix hsPref hj 0
    simpa [state, stL] using h
  have hq_len_le : q'.length ≤ asc.length := by
    rcases hqpref with ⟨rest, hEq⟩
    rw [hEq]
    simp
  have hq_len_le_n : q'.length ≤ l.length := by
    rw [← ascent_length l (r : ℤ) A]
    exact hq_len_le
  obtain ⟨i, hi, helig, hmem, hshallow⟩ := hgood
  have hiq : i < q'.length := hi
  have hi_n : i < l.length := lt_of_lt_of_le hiq hq_len_le_n
  have hi_l : i < l.length := hi_n
  have helig' := helig
  unfold BlockParam.Eligible at helig'
  rcases helig' with ⟨hiSlen, hXβ₁, hXβ₂, ⟨j₀, hj₀i, hXj₀⟩, h, hih, hhslen, hXh_lt_v, hX_le_U⟩
  have h_le_q' : h ≤ q'.length := by
    have hh := hhslen
    change h < (0 :: q'.map Prod.snd).length at hh
    simp only [List.length_cons, List.length_map] at hh
    omega
  have h_le_n : h ≤ l.length := le_trans h_le_q' hq_len_le_n
  have hj₀_n : j₀ < l.length := lt_trans hj₀i hi_n
  have hj₀_sL : j₀ < sL.length := lt_trans hj₀i hiSlen
  have hXi_eq : sL.getD i 0 = state l (r : ℤ) A i := hstate_of_lt hiSlen
  have hXh_eq : sL.getD h 0 = state l (r : ℤ) A h := hstate_of_lt hhslen
  have hXj₀_eq : sL.getD j₀ 0 = state l (r : ℤ) A j₀ := hstate_of_lt hj₀_sL
  have hXβ₁' : θ.β₁ * R < (sL.getD i 0 : ℝ) := hXβ₁
  have hXβ₂' : (sL.getD i 0 : ℝ) < θ.β₂ * R := hXβ₂
  have hXh_v' : (sL.getD h 0 : ℝ) < θ.v * R := hXh_lt_v
  have hXj₀' : θ.K * R < (sL.getD j₀ 0 : ℝ) := hXj₀
  have hXi_β₁ : θ.β₁ * R < (state l (r : ℤ) A i : ℝ) := by
    rw [← hXi_eq]; exact hXβ₁'
  have hXi_β₂ : (state l (r : ℤ) A i : ℝ) < θ.β₂ * R := by
    rw [← hXi_eq]; exact hXβ₂'
  have hXh_v : (state l (r : ℤ) A h : ℝ) < θ.v * R := by
    rw [← hXh_eq]; exact hXh_v'
  have hXj₀_K : θ.K * R < (state l (r : ℤ) A j₀ : ℝ) := by
    rw [← hXj₀_eq]; exact hXj₀'
  have hX_le_U' : ∀ j ≤ h, (state l (r : ℤ) A j : ℝ) ≤ θ.U * R := by
    intro j hj
    have hjs : j < sL.length := lt_of_le_of_lt hj hhslen
    rw [← hstate_of_lt hjs]
    exact hX_le_U j hj
  have hi_asc : i < asc.length := lt_of_lt_of_le hiq hq_len_le
  have hmemJ : (q'[i]'hiq).1 ∈ S := hmem
  let J : IncrementTree := (q'[i]'hiq).1
  have hJmem : J ∈ S := hmemJ
  have hJside : sideTree l (r : ℤ) A i = J := by
    have hget := getElem_eq_of_prefix hqpref hiq hi_asc
    have hJeq : (q'[i]'hiq).1 = sideTree l (r : ℤ) A i := by
      rw [hget]
      simp only [sideTree, hi_l, ↓reduceDIte]
      rfl
    exact hJeq.symm
  obtain ⟨μ, hdepthJ, hμclose⟩ := hS J hJmem
  let Xi : ℕ := state l (r : ℤ) A i
  let Xh : ℕ := state l (r : ℤ) A h
  let drop : ℕ := μ - Xi
  let low : ℕ := ⌈q * R⌉₊
  let high : ℕ := ⌊3 * q * R⌋₊
  let rise : ℕ := ⌊θ.v * R⌋₊
  have hμ_low : (d - w) * R ≤ (μ : ℝ) := by
    have h := (abs_le.mp hμclose).1
    linarith only [h]
  have hμ_high : (μ : ℝ) ≤ (d + w) * R := by
    have h := (abs_le.mp hμclose).2
    linarith only [h]
  have hX_lt_μ_real : (Xi : ℝ) < (μ : ℝ) := by
    have hβ₂R : (11 / 10 * q) * R ≤ (d - w - θ.β₂) * R :=
      mul_le_mul_of_nonneg_right hβ₂ hR.le
    have h1 : (Xi : ℝ) < (d - w) * R := by
      have h2 : (d - w - θ.β₂) * R = (d - w) * R - θ.β₂ * R := by ring
      have hpos : 0 < (11 / 10 * q) * R := mul_pos (mul_pos (by norm_num) hq) hR
      linarith only [hβ₂R, h2, hXi_β₂, hpos]
    linarith only [h1, hμ_low]
  have hX_lt_μ : Xi < μ := (Nat.cast_lt (α := ℝ)).mp hX_lt_μ_real
  have hdrop_cast : (drop : ℝ) = (μ : ℝ) - (Xi : ℝ) :=
    Nat.cast_sub (le_of_lt hX_lt_μ)
  have hXi_pos : 0 < Xi := by
    have hpos : (0 : ℝ) < (Xi : ℝ) := by
      have hK : 0 < θ.β₁ * R := mul_pos θ.β₁_pos hR
      linarith only [hK, hXi_β₁]
    have hpos' : ((0 : ℕ) : ℝ) < (Xi : ℝ) := by simpa using hpos
    exact (Nat.cast_lt (α := ℝ)).mp hpos'
  have hqR_pos : 0 < q * R := mul_pos hq hR
  have hdrop_low : (11 / 10 * q) * R ≤ (drop : ℝ) := by
    rw [hdrop_cast]
    have h1 : (11 / 10 * q) * R ≤ (d - w - θ.β₂) * R :=
      mul_le_mul_of_nonneg_right hβ₂ hR.le
    have h2 : (d - w - θ.β₂) * R = (d - w) * R - θ.β₂ * R := by ring
    linarith only [h1, h2, hμ_low, hXi_β₂]
  have hdrop_high : (drop : ℝ) ≤ (13 / 10 * q) * R := by
    rw [hdrop_cast]
    have h1 : (d + w - θ.β₁) * R ≤ (13 / 10 * q) * R :=
      mul_le_mul_of_nonneg_right hβ₁ hR.le
    have hXi_gt : θ.β₁ * R ≤ (Xi : ℝ) := le_of_lt hXi_β₁
    have h2 : (d + w - θ.β₁) * R = (d + w) * R - θ.β₁ * R := by ring
    linarith only [h1, h2, hμ_high, hXi_gt]
  have hlow_lt : (low : ℝ) < q * R + 1 := by
    simpa [low] using Nat.ceil_lt_add_one hqR_pos.le
  have hhigh_le : (high : ℝ) ≤ 3 * q * R := by
    have hnn : 0 ≤ 3 * q * R := by positivity
    simpa [high] using Nat.floor_le hnn
  have hhigh_gt : 3 * q * R - 1 < (high : ℝ) := by
    have h := Nat.lt_floor_add_one (3 * q * R)
    simp only [high]
    linarith only [h]
  have hrise_le : (rise : ℝ) ≤ θ.v * R := by
    have hnn : 0 ≤ θ.v * R := le_of_lt (mul_pos θ.v_pos hR)
    simpa [rise] using Nat.floor_le hnn
  have hXh_le_rise : Xh ≤ rise := by
    have hle : (Xh : ℝ) ≤ θ.v * R := le_of_lt hXh_v
    simpa [rise] using Nat.le_floor hle
  have hcR_le : c * R ≤ (q / 20) * R := mul_le_mul_of_nonneg_right hc hR.le
  have hε_le : (ε : ℝ) ≤ (q / 20) * R - 4 := by linarith only [hεR, hcR_le]
  have hcR_ge4 : 4 ≤ c * R := by linarith only [hεR]
  have hadd_low : ε + low ≤ drop := by
    have hreal : ((ε + low : ℕ) : ℝ) ≤ (drop : ℝ) := by
      push_cast
      have hq_nonneg : 0 ≤ q * R := le_of_lt hqR_pos
      linarith only [hε_le, hlow_lt, hdrop_low, hq_nonneg]
    exact_mod_cast hreal
  have hdrop_add : drop + ε ≤ high := by
    have hreal : ((drop + ε : ℕ) : ℝ) < (high : ℝ) := by
      push_cast
      have hq_nonneg : 0 ≤ q * R := le_of_lt hqR_pos
      linarith only [hdrop_high, hε_le, hhigh_gt, hq_nonneg]
    exact_mod_cast le_of_lt hreal
  have hhigh_depth : high ≤ μ := by
    have hreal : (high : ℝ) ≤ (μ : ℝ) := by
      have h1 : 3 * q * R ≤ (d - w) * R := mul_le_mul_of_nonneg_right hdw hR.le
      linarith only [hhigh_le, hμ_low, h1]
    exact_mod_cast hreal
  have htwo_drop : 2 * drop + rise + ε ≤ high := by
    have hreal : ((2 * drop + rise + ε : ℕ) : ℝ) < (high : ℝ) := by
      push_cast
      have hvR : θ.v * R ≤ (q / 20) * R := mul_le_mul_of_nonneg_right hv hR.le
      have hq_nonneg : 0 ≤ q * R := le_of_lt hqR_pos
      linarith only [hdrop_high, hrise_le, hvR, hε_le, hhigh_gt, hq_nonneg]
    exact_mod_cast le_of_lt hreal
  have hs_eq_alpha0 : s = alpha l (r : ℤ) A 0 := by
    apply IsFirstPosition.unique hs
    exact alpha_zero_firstPosition l (r : ℤ) A hl'
  have hHs : (((assemble l A).contourHeights 0).getD s 0) = l.length := by
    rw [hs_eq_alpha0]
    have h := height_alpha_zero l (r : ℤ) A hl'
    exact h
  have hα_n_add : alpha l (r : ℤ) A l.length + 2 * (headAfter l A).numNodes =
      2 * (assemble l A).numNodes := by
    have h := (step1 l (r : ℤ) A hl' 0 0).2
    exact h
  have hsN : s ≤ 2 * (assemble l A).numNodes := by
    rw [hs_eq_alpha0]
    have hα0_le : alpha l (r : ℤ) A 0 ≤ alpha l (r : ℤ) A l.length :=
        alpha_le_of_le l (r : ℤ) A (Nat.zero_le _)
    change alpha l (r : ℤ) A 0 ≤ 2 * (assemble l A).numNodes
    omega
  have hnh_le : l.length - h ≤ (((assemble l A).contourHeights 0).getD s 0) := by
    rw [hHs]
    omega
  obtain ⟨left, hleft_le_s, hleft_H, hleft_last⟩ :=
    exists_last_height (assemble l A) hsN (k := l.length - h) hnh_le
  have hleft_lt_s : left < s := by
    rcases lt_or_eq_of_le hleft_le_s with h | h
    · exact h
    · exfalso
      rw [h] at hleft_H
      omega
  have hside_eq_get' : ∀ t (ht : t < q'.length), (q'[t]'ht).1 = sideTree l (r : ℤ) A t := by
    intro t ht
    have ht_asc : t < asc.length := lt_of_lt_of_le ht hq_len_le
    have ht_l : t < l.length := by
      rw [← ascent_length l (r : ℤ) A]
      exact ht_asc
    rw [getElem_eq_of_prefix hqpref ht ht_asc]
    simp only [sideTree, ht_l, ↓reduceDIte]
    rfl
  have hshallow_apply : ∀ t, t < h → t ≠ i → Shallow (c * R) (sideTree l (r : ℤ) A t) := by
    intro t hth hti
    have ht_q' : t < q'.length := lt_of_lt_of_le hth h_le_q'
    rw [← hside_eq_get' t ht_q']
    apply hshallow t ht_q' hti
    intro k hkt
    have hk_h : k ≤ h := le_trans hkt (le_of_lt hth)
    have hk_sL : k < sL.length := lt_of_le_of_lt hk_h hhslen
    have hU := hX_le_U' k hk_h
    have hUD : θ.U * R < θ.D * R := mul_lt_mul_of_pos_right θ.U_lt_D hR
    change (sL.getD k 0 : ℝ) < θ.D * R
    rw [hstate_of_lt hk_sL]
    linarith only [hU, hUD]
  have hcR_le_drop : c * R ≤ (drop : ℝ) := by
    linarith only [hcR_le, hdrop_low, hqR_pos, hqR_pos]
  have hdrop_low_gt_cR : c * R < (drop : ℝ) - (low : ℝ) := by
    have hε0 : (0 : ℝ) ≤ ε := Nat.cast_nonneg _
    have h4 : (4 : ℝ) ≤ c * R := by linarith only [hεR, hε0]
    have h4' : (4 : ℝ) ≤ (q / 20) * R := le_trans h4 hcR_le
    have hqR_ge80 : 80 ≤ q * R := by
      have h := mul_le_mul_of_nonneg_right h4' (show (0 : ℝ) ≤ 20 by norm_num)
      linarith only [h]
    linarith only [hdrop_low, hlow_lt, hcR_le, hqR_ge80]
  have hlabel_ge_all : ∀ p ≤ alpha l (r : ℤ) A h,
      -(r : ℤ) - (drop : ℤ) ≤ (((assemble l A).contourLabels 0).getD p 0) := by
    intro p hp
    by_cases hp_s : p < s
    · have hps_expl : p < (exploredLabels l (r : ℤ)).length := by
        rw [hs_eq_alpha0] at hp_s
        exact hp_s
      have hLp := contourLabels_zero_of_explored l (r : ℤ) A hl' hps_expl
      have hmem_p : (exploredLabels l (r : ℤ)).getD p 0 ∈ exploredLabels l (r : ℤ) := by
        rw [List.getD_eq_getElem _ _ hps_expl]
        exact List.getElem_mem hps_expl
      have hpos := hl'.pos_of_mem_exploredLabels _ hmem_p
      have hLp' : (((assemble l A).contourLabels 0).getD p 0) =
          (exploredLabels l (r : ℤ)).getD p 0 - (r : ℤ) := by
        exact hLp
      rw [hLp']
      omega
    · have hsp : s ≤ p := le_of_not_gt hp_s
      by_cases hpeq : p = alpha l (r : ℤ) A h
      · subst hpeq
        have hLr : (((assemble l A).contourLabels 0).getD (alpha l (r : ℤ) A h) 0) =
            (state l (r : ℤ) A h : ℤ) - (r : ℤ) := by
          exact label_alpha l (r : ℤ) A hl' (j := h) h_le_n
        rw [hLr]
        have hstate_nonneg : (0 : ℤ) ≤ (state l (r : ℤ) A h : ℤ) := Nat.cast_nonneg _
        have hdrop_nonneg : (0 : ℤ) ≤ (drop : ℤ) := Nat.cast_nonneg _
        omega
      · have hp_lt : p < alpha l (r : ℤ) A h := lt_of_le_of_ne hp hpeq
        have hp0 : alpha l (r : ℤ) A 0 ≤ p := by rwa [← hs_eq_alpha0]
        obtain ⟨t, hth, htp1, htp2⟩ := exists_part_of_alpha l (r : ℤ) A h_le_n hp0 hp_lt
        let qpos := p - alpha l (r : ℤ) A t
        have hp_eq : alpha l (r : ℤ) A t + qpos = p := by omega
        have hqpos_le : qpos ≤ 2 * (sideTree l (r : ℤ) A t).numNodes := by omega
        have ht_asc : t < asc.length := lt_of_lt_of_le (lt_of_lt_of_le hth h_le_q') hq_len_le
        have ht_n : t < l.length := by
          rw [← ascent_length l (r : ℤ) A]
          exact ht_asc
        have hLp := step1_label_alpha l (r : ℤ) A hl' (j := t) (le_of_lt ht_n) (q := qpos) hqpos_le
        rw [← hp_eq, hLp]
        by_cases hti : t = i
        · subst t
          rw [hJside]
          have hJlabel := isDepth_contourLabels_ge J hdepthJ qpos
          have hdrop_int : (drop : ℤ) = (μ : ℤ) - (Xi : ℤ) :=
            Nat.cast_sub (le_of_lt hX_lt_μ)
          have hxr : (r : ℤ) = (r : ℤ) := rfl
          have hXi_def : (state l (r : ℤ) A i : ℤ) = (Xi : ℤ) := rfl
          rw [hxr, hXi_def, hdrop_int]
          omega
        · have hsh := hshallow_apply t hth hti
          have hJlabel_ge : -(drop : ℤ) ≤
              ((sideTree l (r : ℤ) A t).contourLabels 0).getD qpos 0 := by
            have hreal : (-(drop : ℤ) : ℝ) ≤
                ((((sideTree l (r : ℤ) A t).contourLabels 0).getD qpos 0 : ℤ) : ℝ) := by
              have hc := shallow_contourLabels (sideTree l (r : ℤ) A t) hsh hqpos_le
              have hcd : (c * R : ℝ) ≤ (drop : ℝ) := hcR_le_drop
              push_cast
              linarith only [hc, hcd]
            exact_mod_cast hreal
          have hxr : (r : ℤ) = (r : ℤ) := rfl
          have hstate_nonneg : (0 : ℤ) ≤ (state l (r : ℤ) A t : ℤ) := Nat.cast_nonneg _
          rw [hxr]
          omega
  -- The ancestor vertices before s₀
  obtain ⟨π₀, hπ₀_le_s, hπ₀_H, hπ₀_last⟩ :=
    exists_last_height (assemble l A) hsN (k := l.length - j₀) (by rw [hHs]; omega)
  have hπ₀_ge : ∀ p, π₀ ≤ p → p ≤ alpha l (r : ℤ) A j₀ → l.length - j₀ ≤
      (((assemble l A).contourHeights 0).getD p 0) := by
    intro p hp1 hp2
    by_cases hps : p ≤ s
    · rcases eq_or_lt_of_le hp1 with rfl | hlt
      · rw [hπ₀_H]
      · exact le_of_lt (hπ₀_last p hlt hps)
    · have hsp : s ≤ p := by omega
      have := height_ge_alpha l (r : ℤ) A hl' (j := j₀) (le_of_lt hj₀_n) p
        (by rwa [← hs_eq_alpha0]) hp2
      exact this
  have hαj₀_N : alpha l (r : ℤ) A j₀ ≤ 2 * (assemble l A).numNodes := by
    have h1 := alpha_le_of_le l (r : ℤ) A (Nat.zero_le j₀)
    have h2 := alpha_le_of_le l (r : ℤ) A (le_of_lt hj₀_n)
    omega
  have hπ₀_le_αj₀ : π₀ ≤ alpha l (r : ℤ) A j₀ :=
    le_trans hπ₀_le_s (by rw [hs_eq_alpha0]; exact alpha_le_of_le l (r : ℤ) A (Nat.zero_le j₀))
  have hπ₀_c : cornerVertex (assemble l A).plane π₀ =
      cornerVertex (assemble l A).plane (alpha l (r : ℤ) A j₀) := by
    rw [cornerVertex_eq_iff (assemble l A) hπ₀_le_αj₀ hαj₀_N]
    refine ⟨?_, ?_⟩
    · rw [hπ₀_H, height_alpha l (r : ℤ) A hl' (j := j₀) (le_of_lt hj₀_n)]
    · intro p hp1 hp2
      rw [hπ₀_H]
      exact hπ₀_ge p hp1 hp2
  have hαj₀_label : (((assemble l A).contourLabels 0).getD (alpha l (r : ℤ) A j₀) 0) =
      (state l (r : ℤ) A j₀ : ℤ) - (r : ℤ) := by
    exact label_alpha l (r : ℤ) A hl' (j := j₀) (le_of_lt hj₀_n)
  have hLπ₀_eq : (((assemble l A).contourLabels 0).getD π₀ 0) =
      (state l (r : ℤ) A j₀ : ℤ) - (r : ℤ) := by
    calc (((assemble l A).contourLabels 0).getD π₀ 0) =
        (assemble l A).vertexLabel (cornerVertex (assemble l A).plane π₀) :=
          (vertexLabel_cornerVertex (assemble l A) π₀).symm
      _ = (assemble l A).vertexLabel (cornerVertex (assemble l A).plane (alpha l (r : ℤ) A j₀)) :=
          by rw [hπ₀_c]
      _ = ((assemble l A).contourLabels 0).getD (alpha l (r : ℤ) A j₀) 0 :=
          vertexLabel_cornerVertex (assemble l A) (alpha l (r : ℤ) A j₀)
      _ = (state l (r : ℤ) A j₀ : ℤ) - (r : ℤ) := hαj₀_label
  have hπ₀_lt_s₀ : π₀ < s₀ := by
    by_contra hnot
    have hs₀_le : s₀ ≤ π₀ := le_of_not_gt hnot
    have hrise_le' := hrise π₀ hs₀_le hπ₀_le_s
    have hLπ₀_real : ((((assemble l A).contourLabels 0).getD π₀ 0) : ℝ) =
        (state l (r : ℤ) A j₀ : ℝ) - (r : ℝ) := by
      rw [hLπ₀_eq]
      push_cast
      rfl
    have hgt : -(r : ℝ) + θ.K * R < ((((assemble l A).contourLabels 0).getD π₀ 0) : ℝ) := by
      rw [hLπ₀_real]
      have hK := hXj₀_K
      linarith only [hK]
    linarith only [hrise_le', hgt]
  -- The visit of the root of the block before s₀
  have hπ₀_N : π₀ ≤ 2 * (assemble l A).numNodes := le_trans hπ₀_le_s hsN
  obtain ⟨π₁, hπ₁_le_π₀, hπ₁_H, hπ₁_last⟩ :=
    exists_last_height (assemble l A) hπ₀_N (k := l.length - i) (by rw [hπ₀_H]; omega)
  have hπ₁_le_s : π₁ ≤ s := le_trans hπ₁_le_π₀ hπ₀_le_s
  have hπ₁_lt_s₀ : π₁ < s₀ := lt_of_le_of_lt hπ₁_le_π₀ hπ₀_lt_s₀
  have hπ₀_ge_s : ∀ p, π₀ ≤ p → p ≤ s → l.length - j₀ ≤
      (((assemble l A).contourHeights 0).getD p 0) := by
    intro p hp1 hp2
    rcases eq_or_lt_of_le hp1 with rfl | hlt
    · rw [hπ₀_H]
    · exact le_of_lt (hπ₀_last p hlt hp2)
  have hπ₁_ge_s : ∀ p, π₁ ≤ p → p ≤ s → l.length - i ≤
      (((assemble l A).contourHeights 0).getD p 0) := by
    intro p hp1 hp2
    by_cases hpπ₀ : p ≤ π₀
    · rcases eq_or_lt_of_le hp1 with rfl | hlt
      · rw [hπ₁_H]
      · exact le_of_lt (hπ₁_last p hlt hpπ₀)
    · have hπ₀p : π₀ ≤ p := by omega
      have h := hπ₀_ge_s p hπ₀p hp2
      omega
  have hπ₁_ge_αi : ∀ p, π₁ ≤ p → p ≤ alpha l (r : ℤ) A i → l.length - i ≤
      (((assemble l A).contourHeights 0).getD p 0) := by
    intro p hp1 hp2
    by_cases hps : p ≤ s
    · exact hπ₁_ge_s p hp1 hps
    · have hsp : s ≤ p := by omega
      exact height_ge_alpha l (r : ℤ) A hl' (j := i) (le_of_lt hi_n) p
        (by rwa [← hs_eq_alpha0]) hp2
  have hαi_N : alpha l (r : ℤ) A i ≤ 2 * (assemble l A).numNodes := by
    have h1 := alpha_le_of_le l (r : ℤ) A (Nat.zero_le i)
    have h2 := alpha_le_of_le l (r : ℤ) A (le_of_lt hi_n)
    omega
  have hπ₁_c : cornerVertex (assemble l A).plane π₁ =
      cornerVertex (assemble l A).plane (alpha l (r : ℤ) A i) := by
    have hle : π₁ ≤ alpha l (r : ℤ) A i :=
      le_trans hπ₁_le_s (by rw [hs_eq_alpha0]; exact alpha_le_of_le l (r : ℤ) A (Nat.zero_le i))
    rw [cornerVertex_eq_iff (assemble l A) hle hαi_N]
    refine ⟨?_, ?_⟩
    · rw [hπ₁_H, height_alpha l (r : ℤ) A hl' (j := i) (le_of_lt hi_n)]
    · intro p hp1 hp2
      rw [hπ₁_H]
      exact hπ₁_ge_αi p hp1 hp2
  have hleft_lt_π₁ : left < π₁ := by
    by_contra hnot
    have hπ₁_left : π₁ ≤ left := le_of_not_gt hnot
    have hge := hπ₁_ge_s left hπ₁_left hleft_le_s
    omega
  have hleft_lt_s₀ : left < s₀ := lt_trans hleft_lt_π₁ hπ₁_lt_s₀
  -- The two visits of the ancestor
  have hright_N : alpha l (r : ℤ) A h ≤ 2 * (assemble l A).numNodes := by
    have h1 := alpha_le_of_le l (r : ℤ) A (Nat.zero_le h)
    have h2 := alpha_le_of_le l (r : ℤ) A h_le_n
    omega
  have hs_lt_right : s < alpha l (r : ℤ) A h := by
    rw [hs_eq_alpha0]
    exact alpha_lt_of_lt l (r : ℤ) A (by omega)
  have hleft_le_right : left ≤ alpha l (r : ℤ) A h := le_trans hleft_le_s (le_of_lt hs_lt_right)
  have hleft_ge_right : ∀ p, left ≤ p → p ≤ alpha l (r : ℤ) A h → l.length - h ≤
      (((assemble l A).contourHeights 0).getD p 0) := by
    intro p hp1 hp2
    by_cases hps : p ≤ s
    · rcases eq_or_lt_of_le hp1 with rfl | hlt
      · rw [hleft_H]
      · exact le_of_lt (hleft_last p hlt hps)
    · have hsp : s ≤ p := by omega
      exact height_ge_alpha l (r : ℤ) A hl' (j := h) h_le_n p
        (by rwa [← hs_eq_alpha0]) hp2
  have hleft_c_right : cornerVertex (assemble l A).plane left =
      cornerVertex (assemble l A).plane (alpha l (r : ℤ) A h) := by
    rw [cornerVertex_eq_iff (assemble l A) hleft_le_right hright_N]
    refine ⟨?_, ?_⟩
    · rw [hleft_H, height_alpha l (r : ℤ) A hl' (j := h) h_le_n]
    · intro p hp1 hp2
      rw [hleft_H]
      exact hleft_ge_right p hp1 hp2
  -- The block is closed
  have hstart_len_lt : alpha l (r : ℤ) A i + 2 * J.numNodes < alpha l (r : ℤ) A (i + 1) := by
    rw [alpha, ← hJside]
    omega
  have hstart_len_le_N : alpha l (r : ℤ) A i + 2 * J.numNodes ≤ 2 * (assemble l A).numNodes := by
    have h1 : alpha l (r : ℤ) A (i + 1) ≤ alpha l (r : ℤ) A l.length :=
        alpha_le_of_le l (r : ℤ) A (by omega)
    omega
  have hstart_lt_right : alpha l (r : ℤ) A i + 2 * J.numNodes < alpha l (r : ℤ) A h := by
    have h1 : alpha l (r : ℤ) A (i + 1) ≤ alpha l (r : ℤ) A h :=
        alpha_le_of_le l (r : ℤ) A (by omega)
    omega
  have hstart_eq : cornerVertex (assemble l A).plane (alpha l (r : ℤ) A i) =
      cornerVertex (assemble l A).plane (alpha l (r : ℤ) A i + 2 * J.numNodes) := by
    rw [cornerVertex_eq_iff (assemble l A) (i := alpha l (r : ℤ) A i) (j :=
        alpha l (r : ℤ) A i + 2 * J.numNodes) (by omega) hstart_len_le_N]
    have hform : ∀ q ≤ 2 * J.numNodes,
        (((assemble l A).contourHeights 0).getD (alpha l (r : ℤ) A i + q) 0) =
            (l.length - i) + (J.contourHeights 0).getD q 0 := by
      intro q hq
      have hq' : q ≤ 2 * (sideTree l (r : ℤ) A i).numNodes := by rwa [hJside]
      have h := step1_height_alpha l (r : ℤ) A hl' (j := i) (le_of_lt hi_n) (q := q) hq'
      simpa [hJside] using h
    refine ⟨?_, ?_⟩
    · rw [height_alpha l (r : ℤ) A hl' (j := i) (le_of_lt hi_n),
        hform (2 * J.numNodes) le_rfl, getD_contourHeights_last]
      omega
    · intro p hp1 hp2
      have hp'_le : p - alpha l (r : ℤ) A i ≤ 2 * J.numNodes := by omega
      have hp_eq : alpha l (r : ℤ) A i + (p - alpha l (r : ℤ) A i) = p := by omega
      rw [height_alpha l (r : ℤ) A hl' (j := i) (le_of_lt hi_n), ← hp_eq,
        hform (p - alpha l (r : ℤ) A i) hp'_le]
      omega
  -- The label at the root of the block
  have hLstart : (assemble l A).vertexLabel (cornerVertex (assemble l A).plane (alpha l (r : ℤ) A
      i)) =
      (state l (r : ℤ) A i : ℤ) - (r : ℤ) := by
    rw [vertexLabel_cornerVertex (assemble l A) (alpha l (r : ℤ) A i)]
    exact label_alpha l (r : ℤ) A hl' (j := i) (le_of_lt hi_n)
  have hlabel_start_eq : (assemble l A).vertexLabel (cornerVertex (assemble l A).plane (alpha l (r
      : ℤ) A i)) =
      -(r : ℤ) - (drop : ℤ) + (μ : ℤ) := by
    rw [hLstart]
    have hxr : (r : ℤ) = (r : ℤ) := rfl
    have hdrop_int : (drop : ℤ) = (μ : ℤ) - (Xi : ℤ) :=
      Nat.cast_sub (le_of_lt hX_lt_μ)
    have hXi_def : (state l (r : ℤ) A i : ℤ) = (Xi : ℤ) := rfl
    rw [hxr, hXi_def, hdrop_int]
    omega
  -- The label at the right visit
  have hright_label : (((assemble l A).contourLabels 0).getD (alpha l (r : ℤ) A h) 0) =
      (state l (r : ℤ) A h : ℤ) - (r : ℤ) := by
    exact label_alpha l (r : ℤ) A hl' (j := h) h_le_n
  have hlabel_right_le : (assemble l A).vertexLabel (cornerVertex (assemble l A).plane (alpha l (r
      : ℤ) A h)) ≤
      -(r : ℤ) + (rise : ℤ) := by
    rw [vertexLabel_cornerVertex (assemble l A) (alpha l (r : ℤ) A h), hright_label]
    have hxr : (r : ℤ) = (r : ℤ) := rfl
    rw [hxr]
    have hle : (state l (r : ℤ) A h : ℤ) ≤ (rise : ℤ) := by exact_mod_cast hXh_le_rise
    omega
  -- The labels before the block are high
  have hlt_label : ∀ p, s ≤ p → p ≤ alpha l (r : ℤ) A i →
      -(r : ℤ) - (drop : ℤ) + (low : ℤ) < (((assemble l A).contourLabels 0).getD p 0) := by
    intro p hsp hpi
    by_cases hpeq : p = alpha l (r : ℤ) A i
    · subst hpeq
      have hLr : (((assemble l A).contourLabels 0).getD (alpha l (r : ℤ) A i) 0) =
          (state l (r : ℤ) A i : ℤ) - (r : ℤ) := by
        exact label_alpha l (r : ℤ) A hl' (j := i) (le_of_lt hi_n)
      rw [hLr]
      have hlow_le_drop : low ≤ drop := by
        have h := hadd_low
        omega
      have hXi_pos_int : (0 : ℤ) < (Xi : ℤ) := by exact_mod_cast hXi_pos
      have hXi_def : (state l (r : ℤ) A i : ℤ) = (Xi : ℤ) := rfl
      rw [hXi_def]
      omega
    · have hp_lt : p < alpha l (r : ℤ) A i := lt_of_le_of_ne hpi hpeq
      have hp0 : alpha l (r : ℤ) A 0 ≤ p := by rwa [← hs_eq_alpha0]
      have hi_le_n : i ≤ l.length := le_of_lt hi_n
      obtain ⟨t, hti, htp1, htp2⟩ := exists_part_of_alpha l (r : ℤ) A hi_le_n hp0 hp_lt
      let qpos := p - alpha l (r : ℤ) A t
      have hp_eq : alpha l (r : ℤ) A t + qpos = p := by omega
      have hqpos_le : qpos ≤ 2 * (sideTree l (r : ℤ) A t).numNodes := by omega
      have ht_asc : t < asc.length := lt_of_lt_of_le (lt_trans hti hiq) hq_len_le
      have ht_n : t < l.length := by
        rw [← ascent_length l (r : ℤ) A]
        exact ht_asc
      have hLp := step1_label_alpha l (r : ℤ) A hl' (j := t) (le_of_lt ht_n) (q := qpos) hqpos_le
      rw [← hp_eq, hLp]
      have hsh := hshallow_apply t (lt_trans hti (by omega)) (by omega)
      have hJlabel_gt : ((low : ℤ) - (drop : ℤ)) <
          ((sideTree l (r : ℤ) A t).contourLabels 0).getD qpos 0 := by
        have hreal : (((low : ℤ) - (drop : ℤ) : ℤ) : ℝ) <
            ((((sideTree l (r : ℤ) A t).contourLabels 0).getD qpos 0 : ℤ) : ℝ) := by
          have hc := shallow_contourLabels (sideTree l (r : ℤ) A t) hsh hqpos_le
          have hcd := hdrop_low_gt_cR
          push_cast
          linarith only [hc, hcd]
        exact_mod_cast hreal
      have hxr : (r : ℤ) = (r : ℤ) := rfl
      have hstate_nonneg : (0 : ℤ) ≤ (state l (r : ℤ) A t : ℤ) := Nat.cast_nonneg _
      rw [hxr]
      omega
  -- The visit of the ancestor is before the least label
  have hright_le_m : alpha l (r : ℤ) A h ≤ m := by
    by_contra hnot
    have hm_lt : m < alpha l (r : ℤ) A h := lt_of_not_ge hnot
    have hle := hlabel_ge_all m (le_of_lt hm_lt)
    have hμ_le_b : (μ : ℝ) ≤ (b : ℝ) := by
      have h1 : (d + w) * R ≤ θ.D * R := mul_le_mul_of_nonneg_right hD hR.le
      have h2 : θ.D * R ≤ (b : ℝ) := by exact_mod_cast hbR
      linarith only [hμ_high, h1, h2]
    have hXi_pos_real : (0 : ℝ) < (Xi : ℝ) := by exact_mod_cast hXi_pos
    have hdrop_lt_b : drop < b := by
      have hreal : (drop : ℝ) < (b : ℝ) := by
        rw [hdrop_cast]
        linarith only [hμ_le_b, hXi_pos_real]
      exact (Nat.cast_lt (α := ℝ)).mp hreal
    have hdrop_lt_b_int : (drop : ℤ) < (b : ℤ) := by exact_mod_cast hdrop_lt_b
    omega
  -- The depth of the segment
  have hseg_lab : IsLabelledContour (contourSegment (cornerVertex (assemble l A).plane)
      (alpha l (r : ℤ) A i) (2 * J.numNodes)) (2 * J.numNodes)
      ((assemble l A).vertexLabel ∘ Subtype.val) := by
    have hTlab : IsLabelledContour (cornerVertex (assemble l A).plane) (2 *
        (assemble l A).numNodes) (assemble l A).vertexLabel :=
      isLabelledContour_vertexLabel (assemble l A)
    have hlast : cornerVertex (assemble l A).plane (alpha l (r : ℤ) A i) =
        cornerVertex (assemble l A).plane (alpha l (r : ℤ) A i + 2 * J.numNodes) := hstart_eq
    exact hTlab.isLabelledContour_contourSegment hstart_len_le_N hlast
  have hJlab : IsLabelledContour (cornerVertex J.plane) (2 * J.numNodes) J.vertexLabel :=
    isLabelledContour_vertexLabel J
  have hsame : IsSameContour (cornerVertex J.plane) J.vertexLabel
      (contourSegment (cornerVertex (assemble l A).plane) (alpha l (r : ℤ) A i) (2 * J.numNodes))
      ((assemble l A).vertexLabel ∘ Subtype.val) (2 * J.numNodes)
      (((assemble l A).contourLabels 0).getD (alpha l (r : ℤ) A i) 0) := by
    have hformH : ∀ q ≤ 2 * J.numNodes,
        (((assemble l A).contourHeights 0).getD (alpha l (r : ℤ) A i + q) 0) =
            (l.length - i) + (J.contourHeights 0).getD q 0 := by
      intro q hq
      have hq' : q ≤ 2 * (sideTree l (r : ℤ) A i).numNodes := by rwa [hJside]
      have h := step1_height_alpha l (r : ℤ) A hl' (j := i) (le_of_lt hi_n) (q := q) hq'
      simpa [hJside] using h
    have hformL : ∀ q ≤ 2 * J.numNodes,
        (((assemble l A).contourLabels 0).getD (alpha l (r : ℤ) A i + q) 0) =
          ((state l (r : ℤ) A i : ℤ) - (r : ℤ)) + (J.contourLabels 0).getD q 0 := by
      intro q hq
      have hq' : q ≤ 2 * (sideTree l (r : ℤ) A i).numNodes := by rwa [hJside]
      have h := step1_label_alpha l (r : ℤ) A hl' (j := i) (le_of_lt hi_n) (q := q) hq'
      simpa [hJside] using h
    refine ⟨?_, ?_⟩
    · intro p q hp hq
      have hseg_iff : contourSegment (cornerVertex (assemble l A).plane) (alpha l (r : ℤ) A i) (2 *
          J.numNodes) p =
          contourSegment (cornerVertex (assemble l A).plane) (alpha l (r : ℤ) A i) (2 * J.numNodes)
              q ↔
          cornerVertex (assemble l A).plane (alpha l (r : ℤ) A i + p) =
            cornerVertex (assemble l A).plane (alpha l (r : ℤ) A i + q) := by
        constructor
        · intro h
          have hv := congrArg Subtype.val h
          rwa [coe_contourSegment _ _ hp, coe_contourSegment _ _ hq] at hv
        · intro h
          apply Subtype.ext
          rw [coe_contourSegment _ _ hp, coe_contourSegment _ _ hq]
          exact h
      rw [hseg_iff]
      rcases le_total p q with hpq | hpq
      · have hJiff := cornerVertex_eq_iff J hpq hq
        have hTiff := cornerVertex_eq_iff (assemble l A)
          (by omega : alpha l (r : ℤ) A i + p ≤ alpha l (r : ℤ) A i + q)
          (by omega : alpha l (r : ℤ) A i + q ≤ 2 * (assemble l A).numNodes)
        rw [hJiff, hTiff]
        constructor
        · rintro ⟨hH, hmin⟩
          refine ⟨by rw [hformH p hp, hformH q hq]; omega, ?_⟩
          intro k hk1 hk2
          have hk_le : k - alpha l (r : ℤ) A i ≤ 2 * J.numNodes := by omega
          have hkeq : alpha l (r : ℤ) A i + (k - alpha l (r : ℤ) A i) = k := by omega
          rw [← hkeq, hformH p hp, hformH (k - alpha l (r : ℤ) A i) hk_le]
          have hmin' := hmin (k - alpha l (r : ℤ) A i) (by omega) (by omega)
          omega
        · rintro ⟨hH, hmin⟩
          refine ⟨by rw [hformH p hp, hformH q hq] at hH; omega, ?_⟩
          intro k hk1 hk2
          have hk_le : k ≤ 2 * J.numNodes := by omega
          have hmin' := hmin (alpha l (r : ℤ) A i + k) (by omega) (by omega)
          rw [hformH p hp, hformH k hk_le] at hmin'
          omega
      · have hJiff := cornerVertex_eq_iff J hpq hp
        have hTiff := cornerVertex_eq_iff (assemble l A)
          (by omega : alpha l (r : ℤ) A i + q ≤ alpha l (r : ℤ) A i + p)
          (by omega : alpha l (r : ℤ) A i + p ≤ 2 * (assemble l A).numNodes)
        rw [eq_comm (a := cornerVertex J.plane p) (b := cornerVertex J.plane q), hJiff,
          eq_comm (a := cornerVertex (assemble l A).plane (alpha l (r : ℤ) A i + p))
            (b := cornerVertex (assemble l A).plane (alpha l (r : ℤ) A i + q)), hTiff]
        constructor
        · rintro ⟨hH, hmin⟩
          refine ⟨by rw [hformH q hq, hformH p hp]; omega, ?_⟩
          intro k hk1 hk2
          have hk_le : k - alpha l (r : ℤ) A i ≤ 2 * J.numNodes := by omega
          have hkeq : alpha l (r : ℤ) A i + (k - alpha l (r : ℤ) A i) = k := by omega
          rw [← hkeq, hformH q hq, hformH (k - alpha l (r : ℤ) A i) hk_le]
          have hmin' := hmin (k - alpha l (r : ℤ) A i) (by omega) (by omega)
          omega
        · rintro ⟨hH, hmin⟩
          refine ⟨by rw [hformH q hq, hformH p hp] at hH; omega, ?_⟩
          intro k hk1 hk2
          have hk_le : k ≤ 2 * J.numNodes := by omega
          have hmin' := hmin (alpha l (r : ℤ) A i + k) (by omega) (by omega)
          rw [hformH q hq, hformH k hk_le] at hmin'
          omega
    · intro p hp
      have hLp := hformL p hp
      have hL0 : ((assemble l A).contourLabels 0).getD (alpha l (r : ℤ) A i) 0 =
          (state l (r : ℤ) A i : ℤ) - (r : ℤ) := by
        exact label_alpha l (r : ℤ) A hl' (j := i) (le_of_lt hi_n)
      rw [Function.comp_apply, coe_contourSegment _ _ hp]
      rw [vertexLabel_cornerVertex (assemble l A) (alpha l (r : ℤ) A i + p), hLp,
        vertexLabel_cornerVertex J p, hL0]
      ring
  have hdepth_seg : IsDepth
      (contourSegment (cornerVertex (assemble l A).plane) (alpha l (r : ℤ) A i) (2 * J.numNodes))
      ((assemble l A).vertexLabel ∘ Subtype.val) μ :=
    (IsSameContour.isDepth_iff hsame hJlab hseg_lab).2 hdepthJ
  -- The far positions
  have hfar : ∀ t, IsFarPosition (fun p => ((assemble l A).contourHeights 0).getD p 0) (fun p =>
      ((assemble l A).contourLabels 0).getD p 0) (-(r : ℤ) + (b : ℤ)) t s →
      ¬ (left < t ∧ t < alpha l (r : ℤ) A h) := by
    intro t hfar hbetween
    rcases hbetween with ⟨hleft_t, ht_right⟩
    rcases hfar with ⟨q, hq_interval, hq_min, hq_label⟩
    have hq_mem : q ∈ Set.uIcc t s := hq_interval
    rw [Set.mem_uIcc] at hq_mem
    have hq_left_right : left < q ∧ q < alpha l (r : ℤ) A h := by
      rcases hq_mem with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    have hq_le_s : q ≤ s ∨ s ≤ q := le_total q s
    have hq_le_n : (((assemble l A).contourHeights 0).getD q 0) ≤ l.length := by
      have hs_mem : s ∈ Set.uIcc q s := Set.right_mem_uIcc
      have hle := hq_min s hs_mem
      dsimp only at hle
      rw [hHs] at hle
      exact hle
    have hH_gt_right : ∀ p, s ≤ p → p < alpha l (r : ℤ) A h → l.length - h <
        (((assemble l A).contourHeights 0).getD p 0) := by
      intro p hsp hp
      by_cases hpeq : p = s
      · subst hpeq
        rw [hHs]
        omega
      · have hps : s < p := lt_of_le_of_ne hsp (Ne.symm hpeq)
        have hp0 : alpha l (r : ℤ) A 0 ≤ p := by rwa [← hs_eq_alpha0]
        obtain ⟨t', ht'h, htp1, htp2⟩ := exists_part_of_alpha l (r : ℤ) A h_le_n hp0 hp
        let qpos := p - alpha l (r : ℤ) A t'
        have hp_eq : alpha l (r : ℤ) A t' + qpos = p := by omega
        have hqpos_le : qpos ≤ 2 * (sideTree l (r : ℤ) A t').numNodes := by omega
        have ht'_n : t' < l.length := lt_of_lt_of_le ht'h h_le_n
        have h := step1_height_alpha l (r : ℤ) A hl' (j := t') (le_of_lt ht'_n) (q := qpos) hqpos_le
        rw [show p = alpha l (r : ℤ) A t' + qpos from hp_eq.symm, h]
        omega
    have hHq_gt : l.length - h < (((assemble l A).contourHeights 0).getD q 0) := by
      by_cases hqs : q ≤ s
      · by_cases hqeq : q = s
        · subst hqeq
          rw [hHs]
          omega
        · have hqlt : q < s := lt_of_le_of_ne hqs hqeq
          exact hleft_last q hq_left_right.1 hqs
            -- need left < q, and hleft_last requires left < q and q ≤ s
      · have hsq : s ≤ q := le_of_not_ge hqs
        have hqlt : q < alpha l (r : ℤ) A h := hq_left_right.2
        exact hH_gt_right q hsq hqlt
    let j := l.length - (((assemble l A).contourHeights 0).getD q 0)
    have hj_lt_h : j < h := by omega
    have hj_le_n : j ≤ l.length := by omega
    have hHq_eq : (((assemble l A).contourHeights 0).getD q 0) = l.length - j := by omega
    have hαj_H : (((assemble l A).contourHeights 0).getD (alpha l (r : ℤ) A j) 0) =
        l.length - j := by
      exact height_alpha l (r : ℤ) A hl' (j := j) hj_le_n
    have hq_ge_alpha : ∀ p, min q (alpha l (r : ℤ) A j) ≤ p → p ≤ max q (alpha l (r : ℤ) A j) →
        l.length - j ≤ (((assemble l A).contourHeights 0).getD p 0) := by
      intro p hp1 hp2
      rcases le_total q (alpha l (r : ℤ) A j) with hqle | hle
      · have hmn : min q (alpha l (r : ℤ) A j) = q := min_eq_left hqle
        have hmx : max q (alpha l (r : ℤ) A j) = alpha l (r : ℤ) A j := max_eq_right hqle
        rw [hmn] at hp1
        rw [hmx] at hp2
        by_cases hps : p ≤ s
        · have hp_uIcc : p ∈ Set.uIcc q s := by
            rw [Set.mem_uIcc]
            omega
          have hle := hq_min p hp_uIcc
          dsimp only at hle
          omega
        · have hsp : s ≤ p := by omega
          exact height_ge_alpha l (r : ℤ) A hl' (j := j) hj_le_n p
            (by rwa [← hs_eq_alpha0]) hp2
      · have hmn : min q (alpha l (r : ℤ) A j) = alpha l (r : ℤ) A j := min_eq_right hle
        have hmx : max q (alpha l (r : ℤ) A j) = q := max_eq_left hle
        rw [hmn] at hp1
        rw [hmx] at hp2
        have hsq : s ≤ q := by
          rw [hs_eq_alpha0]
          exact (alpha_le_of_le l (r : ℤ) A (Nat.zero_le j)).trans hle
        have hsp : s ≤ p := by
          rw [hs_eq_alpha0]
          exact (alpha_le_of_le l (r : ℤ) A (Nat.zero_le j)).trans hp1
        have hp_uIcc : p ∈ Set.uIcc q s := by
          rw [Set.mem_uIcc]
          omega
        have hle := hq_min p hp_uIcc
        dsimp only at hle
        omega
    have hq_c : cornerVertex (assemble l A).plane q =
        cornerVertex (assemble l A).plane (alpha l (r : ℤ) A j) := by
      rcases le_total q (alpha l (r : ℤ) A j) with hqle | hle
      · have hN : alpha l (r : ℤ) A j ≤ 2 * (assemble l A).numNodes := by
          have := alpha_le_of_le l (r : ℤ) A hj_le_n
          omega
        rw [cornerVertex_eq_iff (assemble l A) hqle hN]
        refine ⟨by rw [hHq_eq, hαj_H], ?_⟩
        intro p hp1 hp2
        rw [hHq_eq]
        have hp1' : min q (alpha l (r : ℤ) A j) ≤ p := by rwa [min_eq_left hqle]
        have hp2' : p ≤ max q (alpha l (r : ℤ) A j) := by rwa [max_eq_right hqle]
        exact hq_ge_alpha p hp1' hp2'
      · have hqN : q ≤ 2 * (assemble l A).numNodes :=
            le_of_lt (lt_of_lt_of_le hq_left_right.2 hright_N)
        rw [eq_comm, cornerVertex_eq_iff (assemble l A) hle hqN]
        refine ⟨by rw [hαj_H, hHq_eq], ?_⟩
        intro p hp1 hp2
        rw [hαj_H]
        have hp1' : min q (alpha l (r : ℤ) A j) ≤ p := by rwa [min_eq_right hle]
        have hp2' : p ≤ max q (alpha l (r : ℤ) A j) := by rwa [max_eq_left hle]
        exact hq_ge_alpha p hp1' hp2'
    -- Label of q
    have hLq : (((assemble l A).contourLabels 0).getD q 0) =
        (state l (r : ℤ) A j : ℤ) - (r : ℤ) := by
      calc (((assemble l A).contourLabels 0).getD q 0) =
          (assemble l A).vertexLabel (cornerVertex (assemble l A).plane q) :=
            (vertexLabel_cornerVertex (assemble l A) q).symm
        _ = (assemble l A).vertexLabel (cornerVertex (assemble l A).plane (alpha l (r : ℤ) A j)) :=
            by rw [hq_c]
        _ = ((assemble l A).contourLabels 0).getD (alpha l (r : ℤ) A j) 0 :=
            vertexLabel_cornerVertex (assemble l A) (alpha l (r : ℤ) A j)
        _ = (state l (r : ℤ) A j : ℤ) - (r : ℤ) :=
            label_alpha l (r : ℤ) A hl' (j := j) hj_le_n
    have hstatej_le_U := hX_le_U' j (le_of_lt hj_lt_h)
    have hUD : θ.U * R < θ.D * R := mul_lt_mul_of_pos_right θ.U_lt_D hR
    have hD_le_b : θ.D * R ≤ (b : ℝ) := by exact_mod_cast hbR
    have hstatej_lt_b : state l (r : ℤ) A j < b := by
      have hreal : (state l (r : ℤ) A j : ℝ) < (b : ℝ) :=
        lt_of_le_of_lt hstatej_le_U (lt_of_lt_of_le hUD hD_le_b)
      exact (Nat.cast_lt (α := ℝ)).mp hreal
    have hstatej_lt_b_int : (state l (r : ℤ) A j : ℤ) < (b : ℤ) := by exact_mod_cast hstatej_lt_b
    have hq_label' : -(r : ℤ) + (b : ℤ) ≤ ((assemble l A).contourLabels 0).getD q 0 := hq_label
    rw [hLq] at hq_label'
    omega
  -- Build the barrier
  refine ⟨J, hJmem, ?_⟩
  refine ⟨{ start := alpha l (r : ℤ) A i
            length := 2 * J.numNodes
            depth := μ
            drop := drop
            low := low
            high := high
            rise := rise
            left := left
            right := alpha l (r : ℤ) A h }, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, hleft_lt_s₀, ?_, hstart_lt_right, hright_le_m, hleft_c_right,
      hlabel_right_le, hstart_eq, ⟨π₁, hπ₁_lt_s₀, hπ₁_c⟩, hdepth_seg,
      hlabel_start_eq, ?_, ?_⟩
    · refine {
        add_low_le := hadd_low,
        drop_add_le := hdrop_add,
        high_le_depth := hhigh_depth,
        two_mul_drop_add_le := htwo_drop }
    · rw [hs_eq_alpha0]
      exact alpha_le_of_le l (r : ℤ) A (Nat.zero_le i)
    · intro p hp1 hp2
      rw [vertexLabel_cornerVertex (assemble l A) p]
      exact hlt_label p hp1 hp2
    · intro p hp1 hp2
      rw [vertexLabel_cornerVertex (assemble l A) p]
      exact hlabel_ge_all p hp2
  · rfl
  · rfl
  · rfl
  · intro p hp
    have hp' : p ≤ 2 * (sideTree l (r : ℤ) A i).numNodes := by rwa [hJside]
    have hHp := step1_height_alpha l (r : ℤ) A hl' (j := i) (le_of_lt hi_n) (q := p) hp'
    have hH0 := height_alpha l (r : ℤ) A hl' (j := i) (le_of_lt hi_n)
    have hLp := step1_label_alpha l (r : ℤ) A hl' (j := i) (le_of_lt hi_n) (q := p) hp'
    have hL0 := label_alpha l (r : ℤ) A hl' (j := i) (le_of_lt hi_n)
    rw [hJside] at hHp hLp
    constructor
    · rw [hHp, hH0]
    · rw [hLp, hL0]
  · intro t ht hbetween
    exact hfar t ht hbetween

end BrownianMap

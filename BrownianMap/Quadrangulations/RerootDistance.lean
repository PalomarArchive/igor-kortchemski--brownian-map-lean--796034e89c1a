/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Quadrangulations.CornerTable
public import BrownianMap.Quadrangulations.TreeContour
public import BrownianMap.Quadrangulations.LateralCrossing
public import BrownianMap.Quadrangulations.ContourComparison
public import BrownianMap.Quadrangulations.RootedLaw
public import BrownianMap.Snake.Mirror
public import BGW.ContinuumTrees.CodingReroot

/-!
# Rerooting a tree and rescaled distances

Rerooting a finite plane tree along its contour does not change the distances between its
corners, only cyclically shifts the corner indices. We define the set `distBase` of continuous
functions on the square taking the same values on opposite sides, a continuous retraction
`retractDist` onto it, the rerooting map `rerootDist` on distances, and prove its continuity
and exact action on the rescaled distances of a finite tree.
-/

@[expose] public section

open BGW.ContinuumTrees.Coding
open scoped unitInterval

namespace BrownianMap

namespace IncrementTree
private theorem numNodes_iterate_shift' (T : IncrementTree) (k : ℕ) :
    (shift^[k] T).numNodes = T.numNodes := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', numNodes_shift, ih]

private theorem contourHeights_succ (T : IncrementTree) (h : ℕ) :
    T.contourHeights (h + 1) = (T.contourHeights h).map Nat.succ := by
  induction T generalizing h with
  | nil => rfl
  | node ε t s iht ihs =>
    rw [contourHeights, contourHeights, List.map_cons, List.map_append,
      iht (h + 1), ihs h]

private theorem contourHeights_getD_end (T : IncrementTree) (h : ℕ) :
    (T.contourHeights h).getD (2 * T.numNodes) h = h := by
  induction T generalizing h with
  | nil => simp [contourHeights]
  | node ε t s iht ihs =>
    change (h :: (contourHeights t (h + 1) ++ contourHeights s h)).getD
      (2 * (t.numNodes + s.numNodes + 1)) h = h
    have hpos : 2 * (t.numNodes + s.numNodes + 1) =
        (2 * (t.numNodes + s.numNodes + 1) - 1) + 1 := by omega
    rw [hpos, List.getD_cons_succ]
    have hlenA : (contourHeights t (h + 1)).length = 2 * t.numNodes + 1 :=
      length_contourHeights t (h + 1)
    have hle : (contourHeights t (h + 1)).length ≤
        2 * (t.numNodes + s.numNodes + 1) - 1 := by
      rw [hlenA]; omega
    rw [List.getD_append_right _ _ _ _ hle]
    have hidx2 : 2 * (t.numNodes + s.numNodes + 1) - 1 -
        (contourHeights t (h + 1)).length = 2 * s.numNodes := by
      rw [hlenA]; omega
    rw [hidx2]
    exact ihs h

private theorem contourHeights_getD_last_zero (T : IncrementTree) :
    (T.contourHeights 0).getD (2 * T.numNodes) 0 = 0 := by
  simpa using contourHeights_getD_end T 0

private theorem contourHeights_join (P Q : IncrementTree) (h : ℕ) :
    (join P Q).contourHeights h = (P.contourHeights h).dropLast ++ Q.contourHeights h := by
  induction P generalizing h with
  | nil => simp [join, contourHeights]
  | node ε t s iht ihs =>
    change h :: (contourHeights t (h + 1) ++ contourHeights (join s Q) h) =
      (h :: (contourHeights t (h + 1) ++ contourHeights s h)).dropLast ++ contourHeights Q h
    have hs : contourHeights s h ≠ [] := by
      intro hnil
      have hlen := congrArg List.length hnil
      rw [length_contourHeights] at hlen
      simp at hlen
    rw [List.dropLast_cons_of_ne_nil (List.append_ne_nil_of_right_ne_nil _ hs),
      List.dropLast_append_of_ne_nil hs, ihs h, List.cons_append, List.append_assoc]

private theorem getD_map_succ_of_lt {L : List ℕ} {p : ℕ} (hp : p < L.length) :
    (L.map Nat.succ).getD p 0 = L.getD p 0 + 1 := by
  rw [List.getD_eq_getElem (l := L.map Nat.succ) (d := 0) (n := p) (by simpa using hp),
    List.getElem_map, List.getD_eq_getElem (l := L) (d := 0) (n := p) hp]

private theorem getD_contourHeights_node_left (ε : SignType) (t s : IncrementTree) {p : ℕ}
    (hp : p ≤ 2 * t.numNodes) :
    (contourHeights (BinaryTree.node ε t s) 0).getD (p + 1) 0 =
      (contourHeights t 0).getD p 0 + 1 := by
  change (0 :: (contourHeights t 1 ++ contourHeights s 0)).getD (p + 1) 0 = _
  rw [List.getD_cons_succ]
  have hlt : p < (contourHeights t 1).length := by
    rw [length_contourHeights]; omega
  have hlt0 : p < (contourHeights t 0).length := by
    rw [length_contourHeights]; omega
  rw [List.getD_append _ _ _ _ hlt, contourHeights_succ]
  exact getD_map_succ_of_lt hlt0

private theorem getD_contourHeights_node_right (ε : SignType) (t s : IncrementTree) (q : ℕ) :
    (contourHeights (BinaryTree.node ε t s) 0).getD (2 * t.numNodes + 2 + q) 0 =
      (contourHeights s 0).getD q 0 := by
  change (0 :: (contourHeights t 1 ++ contourHeights s 0)).getD
    (2 * t.numNodes + 2 + q) 0 = _
  rw [show 2 * t.numNodes + 2 + q = ((2 * t.numNodes + 1 + q) + 1) by omega,
    List.getD_cons_succ]
  have hlenA : (contourHeights t 1).length = 2 * t.numNodes + 1 :=
    length_contourHeights t 1
  have hge : (contourHeights t 1).length ≤ 2 * t.numNodes + 1 + q := by
    rw [hlenA]; omega
  rw [List.getD_append_right _ _ _ _ hge]
  have hidx : 2 * t.numNodes + 1 + q - (contourHeights t 1).length = q := by
    rw [hlenA]; omega
  rw [hidx]

private theorem getD_contourHeights_node_last (ε : SignType) (t s : IncrementTree) :
    (contourHeights (BinaryTree.node ε t s) 0).getD
      (2 * t.numNodes + 2 * s.numNodes + 2) 0 = 0 := by
  have hN : 2 * t.numNodes + 2 * s.numNodes + 2 =
      2 * (BinaryTree.node ε t s).numNodes := by
    simp [BinaryTree.numNodes]; omega
  rw [hN]
  exact contourHeights_getD_last_zero _

-- Heights of the shifted tree `join t (node (-ε) s nil)`

private theorem shifted_node_heights (ε : SignType) (t s : IncrementTree) :
    contourHeights (join t (BinaryTree.node (-ε) s .nil)) 0 =
      (contourHeights t 0).dropLast ++
        (0 :: ((contourHeights s 0).map Nat.succ ++ [0])) := by
  rw [contourHeights_join]
  congr 1
  change 0 :: (contourHeights s 1 ++ contourHeights .nil 0) = _
  rw [contourHeights_succ]
  rfl

private theorem getD_contourHeights_shift_left (ε : SignType) (t s : IncrementTree) {p : ℕ}
    (hp : p ≤ 2 * t.numNodes) :
    (contourHeights (join t (BinaryTree.node (-ε) s .nil)) 0).getD p 0 =
      (contourHeights t 0).getD p 0 := by
  rw [shifted_node_heights]
  have hlen : (contourHeights t 0).dropLast.length = 2 * t.numNodes := by
    rw [List.length_dropLast, length_contourHeights]; omega
  by_cases hlt : p < (contourHeights t 0).dropLast.length
  · rw [List.getD_append _ _ _ _ hlt]
    have hlen' : p < (contourHeights t 0).length := by
      rw [length_contourHeights]; omega
    rw [List.getD_eq_getElem (d := 0) (l := (contourHeights t 0).dropLast) (n := p) hlt,
      List.getD_eq_getElem (d := 0) (l := contourHeights t 0) (n := p) hlen',
      List.getElem_dropLast]
  · have hpeq : p = 2 * t.numNodes := by omega
    rw [hpeq]
    have hge : (contourHeights t 0).dropLast.length ≤ 2 * t.numNodes := by omega
    rw [List.getD_append_right _ _ _ _ hge, hlen]
    simp only [Nat.sub_self, List.getD_cons_zero]
    exact (contourHeights_getD_last_zero t).symm

private theorem getD_contourHeights_shift_right (ε : SignType) (t s : IncrementTree) {q : ℕ}
    (hq : q ≤ 2 * s.numNodes) :
    (contourHeights (join t (BinaryTree.node (-ε) s .nil)) 0).getD
      (2 * t.numNodes + 1 + q) 0 = (contourHeights s 0).getD q 0 + 1 := by
  rw [shifted_node_heights]
  have hlen : (contourHeights t 0).dropLast.length = 2 * t.numNodes := by
    rw [List.length_dropLast, length_contourHeights]; omega
  have hge : (contourHeights t 0).dropLast.length ≤ 2 * t.numNodes + 1 + q := by omega
  rw [List.getD_append_right _ _ _ _ hge, hlen]
  have hidx : 2 * t.numNodes + 1 + q - 2 * t.numNodes = q + 1 := by omega
  rw [hidx, List.getD_cons_succ]
  have hlt : q < ((contourHeights s 0).map Nat.succ).length := by
    rw [List.length_map, length_contourHeights]; omega
  rw [List.getD_append _ _ _ _ hlt]
  exact getD_map_succ_of_lt (by simpa using hlt)

private theorem getD_contourHeights_shift_last (ε : SignType) (t s : IncrementTree) :
    (contourHeights (join t (BinaryTree.node (-ε) s .nil)) 0).getD
      (2 * t.numNodes + 2 * s.numNodes + 2) 0 = 0 := by
  rw [shifted_node_heights]
  have hlen : (contourHeights t 0).dropLast.length = 2 * t.numNodes := by
    rw [List.length_dropLast, length_contourHeights]; omega
  have hge : (contourHeights t 0).dropLast.length ≤ 2 * t.numNodes + 2 * s.numNodes + 2 := by
    omega
  rw [List.getD_append_right _ _ _ _ hge, hlen]
  have hidx : 2 * t.numNodes + 2 * s.numNodes + 2 - 2 * t.numNodes =
      2 * s.numNodes + 2 := by omega
  rw [hidx]
  -- index b+2 in 0 :: (map ++ [0])
  have hsucc : 2 * s.numNodes + 2 = (2 * s.numNodes + 1) + 1 := by omega
  rw [hsucc, List.getD_cons_succ]
  have hlenmap : ((contourHeights s 0).map Nat.succ).length = 2 * s.numNodes + 1 := by
    rw [List.length_map, length_contourHeights]
  rw [List.getD_append_right _ _ _ _ (by omega)]
  have hidx2 : 2 * s.numNodes + 1 - ((contourHeights s 0).map Nat.succ).length = 0 := by
    rw [hlenmap]; omega
  rw [hidx2]
  simp

private theorem contourHeights_zero (T : IncrementTree) (h : ℕ) :
    (contourHeights T h).getD 0 0 = h := by
  cases T with
  | nil => rfl
  | node ε t s => rfl

private theorem vertexLabel_step (T : IncrementTree) (u : List ℕ) (i : ℕ)
    (h : T.plane.IsVertex (u ++ [i])) :
    |T.vertexLabel ⟨u ++ [i], h⟩ - T.vertexLabel ⟨u, h.prefix⟩| ≤ 1 := by
  simpa only [vertexLabel] using abs_labelAt_sub_le T 0 u i h

private theorem last_cornerVertex (T : IncrementTree) :
    cornerVertex T.plane (2 * T.numNodes) = cornerVertex T.plane 0 := by
  have hlc := isLabelledContour_cornerVertex T.plane (vertexLabel_step T)
  have hN : 2 * (T.plane.size - 1) = 2 * T.numNodes := by
    rw [size_plane T]; omega
  rw [hN] at hlc
  exact hlc.last

private theorem cornerVertex_mod (T : IncrementTree) {i : ℕ} (hi : i ≤ 2 * T.numNodes) :
    cornerVertex T.plane (i % (2 * T.numNodes)) = cornerVertex T.plane i := by
  by_cases hlt : i < 2 * T.numNodes
  · rw [Nat.mod_eq_of_lt hlt]
  · have hiN : i = 2 * T.numNodes := by omega
    rw [hiN, Nat.mod_self]
    exact (last_cornerVertex T).symm

-- Comparison of the visits after one rerooting.

private theorem cornerVertex_rotate_shift_one_iff (ε : SignType) (t s : IncrementTree) :
    let T : IncrementTree := BinaryTree.node ε t s
    let N := 2 * T.numNodes
    ∀ i j : ℕ, i ≤ N → j ≤ N →
      (cornerVertex T.plane ((1 + i) % N) = cornerVertex T.plane ((1 + j) % N) ↔
       cornerVertex (shift T).plane i = cornerVertex (shift T).plane j) := by
  intro T N
  set a := 2 * t.numNodes with ha_def
  set b := 2 * s.numNodes with hb_def
  have hTnum : T.numNodes = t.numNodes + s.numNodes + 1 := by
    dsimp [T]
  have hN : N = a + b + 2 := by
    dsimp [T, N, a, b]
    omega
  set T' : IncrementTree := join t (BinaryTree.node (-ε) s .nil) with hT'_def
  have hshiftT : shift T = T' := by
    dsimp [T, shift, T']
  have hT'num : T'.numNodes = T.numNodes := by
    rw [← hshiftT]; exact numNodes_shift T
  have hNpos : 1 < N := by omega
  have hTleft : ∀ p ≤ a, (contourHeights T 0).getD (p + 1) 0 =
      (contourHeights t 0).getD p 0 + 1 := fun p hp => getD_contourHeights_node_left ε t s hp
  have hTright : ∀ q, (contourHeights T 0).getD (a + 2 + q) 0 =
      (contourHeights s 0).getD q 0 := fun q => getD_contourHeights_node_right ε t s q
  have hSleft : ∀ p ≤ a, (contourHeights T' 0).getD p 0 =
      (contourHeights t 0).getD p 0 := fun p hp => getD_contourHeights_shift_left ε t s hp
  have hSright : ∀ q ≤ b, (contourHeights T' 0).getD (a + 1 + q) 0 =
      (contourHeights s 0).getD q 0 + 1 := fun q hq => getD_contourHeights_shift_right ε t s hq
  have hTlast : (contourHeights T 0).getD N 0 = 0 := by
    dsimp [N]
    exact contourHeights_getD_last_zero T
  have htlast : (contourHeights t 0).getD a 0 = 0 := by
    dsimp [a]; exact contourHeights_getD_last_zero t
  have hslast : (contourHeights s 0).getD b 0 = 0 := by
    dsimp [b]; exact contourHeights_getD_last_zero s
  have hTrot : ∀ p ≤ N - 1, cornerVertex T.plane ((1 + p) % N) =
      cornerVertex T.plane (p + 1) := by
    intro p hp
    by_cases hpa : p ≤ a
    · have hlt : 1 + p < N := by omega
      rw [Nat.mod_eq_of_lt hlt, show 1 + p = p + 1 by omega]
    · have hq : p - (a + 1) ≤ b := by omega
      have hp' : p = a + 1 + (p - (a + 1)) := by omega
      rw [hp', show 1 + (a + 1 + (p - (a + 1))) = a + 2 + (p - (a + 1)) by omega,
        show a + 1 + (p - (a + 1)) + 1 = a + 2 + (p - (a + 1)) by omega]
      by_cases hlt : a + 2 + (p - (a + 1)) < N
      · rw [Nat.mod_eq_of_lt hlt]
      · have heq : a + 2 + (p - (a + 1)) = N := by omega
        rw [heq, Nat.mod_self]
        exact (last_cornerVertex T).symm
  have hNm1 : (1 + (N - 1)) % N = 0 := by
    have : 1 + (N - 1) = N := by omega
    rw [this, Nat.mod_self]
  have hNN : (1 + N) % N = 1 := by
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt hNpos]
  have hlastT' : cornerVertex T'.plane N = cornerVertex T'.plane 0 := by
    rw [show N = 2 * T'.numNodes by rw [hT'num]]
    exact last_cornerVertex T'
  rw [hshiftT]
  intro i j hi hj
  have key : ∀ i j, i ≤ j → i ≤ N → j ≤ N →
      (cornerVertex T.plane ((1 + i) % N) = cornerVertex T.plane ((1 + j) % N) ↔
       cornerVertex T'.plane i = cornerVertex T'.plane j) := by
    intro i j hij hi hj
    by_cases hjN : j = N
    · subst hjN
      by_cases hi0 : i = 0
      · subst hi0
        have h0mod : (1 + 0) % N = 1 := by
          rw [show 1 + 0 = 1 by omega, Nat.mod_eq_of_lt hNpos]
        rw [h0mod, hNN, hlastT']
        simp
      · have hi1 : 1 ≤ i := by omega
        by_cases hiN : i = N
        · subst hiN
          simp
        · -- 1 ≤ i < N
          have hiNm1 : i ≤ N - 1 := by omega
          rw [hTrot i hiNm1, hNN]
          rw [hlastT']
          by_cases hia : i ≤ a
          · have hTcond : (cornerVertex T.plane (i + 1) = cornerVertex T.plane 1) ↔
                (contourHeights t 0).getD i 0 = 0 := by
              rw [eq_comm (a := cornerVertex T.plane (i + 1))
                (b := cornerVertex T.plane 1)]
              rw [cornerVertex_eq_iff T (by omega) (by omega)]
              constructor
              · rintro ⟨heq, _⟩
                rw [hTleft 0 (by omega), hTleft i hia, contourHeights_zero t] at heq
                omega
              · intro hi0
                refine ⟨?_, ?_⟩
                · rw [hTleft 0 (by omega), hTleft i hia, contourHeights_zero t, hi0]
                · intro k h1k hki
                  have hp : k - 1 ≤ a := by omega
                  have hkp : k = (k - 1) + 1 := by omega
                  rw [hkp, hTleft (k - 1) hp, hTleft 0 (by omega),
                    contourHeights_zero t]
                  omega
            have hScond : (cornerVertex T'.plane i = cornerVertex T'.plane 0) ↔
                (contourHeights t 0).getD i 0 = 0 := by
              rw [eq_comm (a := cornerVertex T'.plane i) (b := cornerVertex T'.plane 0)]
              rw [cornerVertex_eq_iff T' (Nat.zero_le i)
                (by rw [hT'num]; omega)]
              constructor
              · rintro ⟨heq, _⟩
                rw [hSleft 0 (by omega), hSleft i hia, contourHeights_zero t] at heq
                exact heq.symm
              · intro hi0
                refine ⟨?_, ?_⟩
                · rw [hSleft 0 (by omega), hSleft i hia, contourHeights_zero t, hi0]
                · intro k h0k hki
                  rw [hSleft 0 (by omega), hSleft k (le_trans hki hia),
                    contourHeights_zero t]
                  exact Nat.zero_le _
            exact hTcond.trans hScond.symm
          · -- a < i < N
            have hq : i - (a + 1) ≤ b := by omega
            have hi_eq : i = a + 1 + (i - (a + 1)) := by omega
            have hTfalse : ¬ (cornerVertex T.plane (i + 1) = cornerVertex T.plane 1) := by
              rw [eq_comm (a := cornerVertex T.plane (i + 1))
                (b := cornerVertex T.plane 1)]
              rw [cornerVertex_eq_iff T (by omega) (by omega)]
              rintro ⟨_, hmin⟩
              have h1 : (contourHeights T 0).getD 1 0 = 1 := by
                rw [hTleft 0 (by omega), contourHeights_zero t]
              have hminA := hmin (a + 2) (by omega) (by omega)
              have hA : (contourHeights T 0).getD (a + 2) 0 = 0 := by
                have := hTright 0
                rw [show a + 2 + 0 = a + 2 by omega] at this
                rw [this, contourHeights_zero s]
              rw [h1, hA] at hminA
              omega
            have hSfalse : ¬ (cornerVertex T'.plane i = cornerVertex T'.plane 0) := by
              rw [eq_comm (a := cornerVertex T'.plane i) (b := cornerVertex T'.plane 0)]
              rw [cornerVertex_eq_iff T' (Nat.zero_le i)
                (by rw [hT'num]; omega)]
              rintro ⟨heq, _⟩
              have h0 : (contourHeights T' 0).getD 0 0 = 0 := by
                rw [hSleft 0 (by omega), contourHeights_zero t]
              have hSi : (contourHeights T' 0).getD i 0 =
                  (contourHeights s 0).getD (i - (a + 1)) 0 + 1 := by
                have h1 := hSright (i - (a + 1)) hq
                rwa [show a + 1 + (i - (a + 1)) = i by omega] at h1
              rw [h0, hSi] at heq
              omega
            exact iff_of_false hTfalse hSfalse
    · by_cases hj1 : j = N - 1
      · subst hj1
        rcases eq_or_lt_of_le hij with rfl | hijlt
        · simp
        · have hiNm2 : i ≤ N - 2 := by omega
          rw [hTrot i (by omega), hNm1]
          have hlast0 : cornerVertex T.plane 0 = cornerVertex T.plane N :=
            (last_cornerVertex T).symm
          rw [hlast0]
          by_cases hia : i ≤ a
          · have hTfalse : ¬ (cornerVertex T.plane (i + 1) = cornerVertex T.plane N) := by
              rw [cornerVertex_eq_iff T (by omega) (by omega)]
              rintro ⟨heq, _⟩
              have h1 : (contourHeights T 0).getD (i + 1) 0 =
                  (contourHeights t 0).getD i 0 + 1 := hTleft i hia
              rw [h1, hTlast] at heq
              omega
            have hN1 : (contourHeights T' 0).getD (N - 1) 0 = 1 := by
              have hNm1a : N - 1 = a + 1 + b := by omega
              rw [hNm1a, hSright b le_rfl, hslast]
            have hSfalse : ¬ (cornerVertex T'.plane i = cornerVertex T'.plane (N - 1)) := by
              rw [cornerVertex_eq_iff T' hij (by rw [hT'num]; omega)]
              rintro ⟨heq, hmin⟩
              rw [hN1] at heq
              have ha0 : (contourHeights T' 0).getD a 0 = 0 := by
                rw [hSleft a le_rfl, htlast]
              have hminA := hmin a hia (by omega)
              rw [heq, ha0] at hminA
              omega
            exact iff_of_false hTfalse hSfalse
          · let q := i - (a + 1)
            have hiq : i = a + 1 + q := by omega
            have hq : q ≤ b := by omega
            have hTcond : (cornerVertex T.plane (i + 1) = cornerVertex T.plane N) ↔
                (contourHeights s 0).getD q 0 = 0 := by
              rw [cornerVertex_eq_iff T (by omega) (by omega)]
              constructor
              · rintro ⟨heq, _⟩
                rw [show i + 1 = a + 2 + q by omega, hTright q, hTlast] at heq
                exact heq
              · intro hq0
                refine ⟨?_, ?_⟩
                · rw [show i + 1 = a + 2 + q by omega, hTright q, hTlast, hq0]
                · intro k hik hkj
                  rw [show i + 1 = a + 2 + q by omega, hTright q, hq0,
                    show k = a + 2 + (k - (a + 2)) by omega,
                    hTright (k - (a + 2))]
                  exact Nat.zero_le _
            have hScond : (cornerVertex T'.plane i = cornerVertex T'.plane (N - 1)) ↔
                (contourHeights s 0).getD q 0 = 0 := by
              rw [hiq, show N - 1 = a + 1 + b by omega]
              rw [cornerVertex_eq_iff T' (by omega) (by rw [hT'num]; omega)]
              constructor
              · rintro ⟨heq, _⟩
                rw [hSright q hq, hSright b le_rfl,
                  contourHeights_getD_last_zero s] at heq
                omega
              · intro hq0
                refine ⟨?_, ?_⟩
                · rw [hSright q hq, hSright b le_rfl,
                    contourHeights_getD_last_zero s, hq0]
                · intro k hik hkj
                  have hkq : k - (a + 1) ≤ b := by omega
                  have hk_eq : k = a + 1 + (k - (a + 1)) := by omega
                  rw [hk_eq, hSright (k - (a + 1)) hkq,
                    hSright q hq, hq0]
                  omega
            exact hTcond.trans hScond.symm
      · -- j ≤ N - 2
        have hjle : j ≤ N - 2 := by omega
        rw [hTrot i (by omega), hTrot j (by omega)]
        by_cases hja : j ≤ a
        · -- both i, j ≤ a
          have hTcond : (cornerVertex T.plane (i + 1) = cornerVertex T.plane (j + 1)) ↔
              ((contourHeights t 0).getD i 0 = (contourHeights t 0).getD j 0 ∧
                ∀ p, i ≤ p → p ≤ j →
                  (contourHeights t 0).getD i 0 ≤ (contourHeights t 0).getD p 0) := by
            rw [cornerVertex_eq_iff T (by omega) (by omega)]
            constructor
            · rintro ⟨heq, hmin⟩
              refine ⟨?_, ?_⟩
              · rw [hTleft i (le_trans hij hja), hTleft j hja] at heq; omega
              · intro p hip hjp
                have h := hmin (p + 1) (by omega) (by omega)
                rw [hTleft i (le_trans hij hja), hTleft p (le_trans hjp hja)] at h
                omega
            · rintro ⟨heq, hmin⟩
              refine ⟨?_, ?_⟩
              · rw [hTleft i (le_trans hij hja), hTleft j hja]; omega
              · intro k hik hkj
                have hkp : k = (k - 1) + 1 := by omega
                have hpk : k - 1 ≤ a := by omega
                rw [hkp, hTleft (k - 1) hpk, hTleft i (le_trans hij hja)]
                have := hmin (k - 1) (by omega) (by omega)
                omega
          have hScond : (cornerVertex T'.plane i = cornerVertex T'.plane j) ↔
              ((contourHeights t 0).getD i 0 = (contourHeights t 0).getD j 0 ∧
                ∀ p, i ≤ p → p ≤ j →
                  (contourHeights t 0).getD i 0 ≤ (contourHeights t 0).getD p 0) := by
            rw [cornerVertex_eq_iff T' hij (by rw [hT'num]; omega)]
            constructor
            · rintro ⟨heq, hmin⟩
              refine ⟨?_, ?_⟩
              · rw [hSleft i (le_trans hij hja), hSleft j hja] at heq; exact heq
              · intro p hip hjp
                have h := hmin p hip hjp
                rw [hSleft i (le_trans hij hja), hSleft p (le_trans hjp hja)] at h
                exact h
            · rintro ⟨heq, hmin⟩
              refine ⟨?_, ?_⟩
              · rw [hSleft i (le_trans hij hja), hSleft j hja]; exact heq
              · intro k hik hkj
                rw [hSleft i (le_trans hij hja), hSleft k (le_trans hkj hja)]
                exact hmin k hik hkj
          exact hTcond.trans hScond.symm
        · by_cases hia : i ≤ a
          · -- i ≤ a < j
            have hTfalse : ¬ (cornerVertex T.plane (i + 1) = cornerVertex T.plane (j + 1)) := by
              rw [cornerVertex_eq_iff T (by omega) (by omega)]
              rintro ⟨_, hmin⟩
              have h1 : (contourHeights T 0).getD (i + 1) 0 =
                  (contourHeights t 0).getD i 0 + 1 := hTleft i hia
              have hminA := hmin (a + 2) (by omega) (by omega)
              have hA : (contourHeights T 0).getD (a + 2) 0 = 0 := by
                have := hTright 0
                rw [show a + 2 + 0 = a + 2 by omega] at this
                rw [this, contourHeights_zero s]
              rw [h1, hA] at hminA
              omega
            have hSfalse : ¬ (cornerVertex T'.plane i = cornerVertex T'.plane j) := by
              rw [cornerVertex_eq_iff T' hij (by rw [hT'num]; omega)]
              rintro ⟨heq, hmin⟩
              have hminA := hmin a hia (by omega)
              have ha0 : (contourHeights T' 0).getD a 0 = 0 := by
                rw [hSleft a le_rfl, htlast]
              have hSj : (contourHeights T' 0).getD j 0 =
                  (contourHeights s 0).getD (j - (a + 1)) 0 + 1 := by
                have h1 := hSright (j - (a + 1)) (by omega)
                rwa [show a + 1 + (j - (a + 1)) = j by omega] at h1
              rw [heq, ha0] at hminA
              rw [hSj] at hminA
              omega
            exact iff_of_false hTfalse hSfalse
          · -- a < i ≤ j ≤ N - 2
            have hqi : i - (a + 1) ≤ b := by omega
            have hqj : j - (a + 1) ≤ b := by omega
            have hi' : i = a + 1 + (i - (a + 1)) := by omega
            have hj' : j = a + 1 + (j - (a + 1)) := by omega
            have hTcond : (cornerVertex T.plane (i + 1) = cornerVertex T.plane (j + 1)) ↔
                ((contourHeights s 0).getD (i - (a + 1)) 0 =
                    (contourHeights s 0).getD (j - (a + 1)) 0 ∧
                  ∀ q, i - (a + 1) ≤ q → q ≤ j - (a + 1) →
                    (contourHeights s 0).getD (i - (a + 1)) 0 ≤
                      (contourHeights s 0).getD q 0) := by
              rw [cornerVertex_eq_iff T (by omega) (by omega)]
              constructor
              · rintro ⟨heq, hmin⟩
                have hi1 : i + 1 = a + 2 + (i - (a + 1)) := by omega
                have hj1 : j + 1 = a + 2 + (j - (a + 1)) := by omega
                rw [hi1, hTright (i - (a + 1)), hj1, hTright (j - (a + 1))] at heq
                refine ⟨heq, ?_⟩
                intro q hqi' hqj'
                have hminq := hmin (a + 2 + q) (by omega) (by omega)
                rw [hi1, hTright (i - (a + 1)), hTright q] at hminq
                exact hminq
              · rintro ⟨heq, hmin⟩
                have hi1 : i + 1 = a + 2 + (i - (a + 1)) := by omega
                have hj1 : j + 1 = a + 2 + (j - (a + 1)) := by omega
                refine ⟨?_, ?_⟩
                · rw [hi1, hTright (i - (a + 1)), hj1, hTright (j - (a + 1))]
                  exact heq
                · intro k hik hkj
                  have hkq : k - (a + 2) ≤ b := by omega
                  have hk_eq : k = a + 2 + (k - (a + 2)) := by omega
                  rw [hi1, hTright (i - (a + 1)), hk_eq, hTright (k - (a + 2))]
                  exact hmin (k - (a + 2)) (by omega) (by omega)
            have hScond : (cornerVertex T'.plane i = cornerVertex T'.plane j) ↔
                ((contourHeights s 0).getD (i - (a + 1)) 0 =
                    (contourHeights s 0).getD (j - (a + 1)) 0 ∧
                  ∀ q, i - (a + 1) ≤ q → q ≤ j - (a + 1) →
                    (contourHeights s 0).getD (i - (a + 1)) 0 ≤
                      (contourHeights s 0).getD q 0) := by
              rw [cornerVertex_eq_iff T' hij (by rw [hT'num]; omega)]
              constructor
              · rintro ⟨heq, hmin⟩
                rw [hi', hSright (i - (a + 1)) hqi, hj', hSright (j - (a + 1)) hqj] at heq
                refine ⟨by omega, ?_⟩
                intro q hqi' hqj'
                have hminq := hmin (a + 1 + q) (by omega) (by omega)
                rw [hi', hSright (i - (a + 1)) hqi, hSright q (by omega)] at hminq
                omega
              · rintro ⟨heq, hmin⟩
                refine ⟨?_, ?_⟩
                · rw [hi', hSright (i - (a + 1)) hqi, hj', hSright (j - (a + 1)) hqj]
                  omega
                · intro k hik hkj
                  have hkq : k - (a + 1) ≤ b := by omega
                  have hk_eq : k = a + 1 + (k - (a + 1)) := by omega
                  rw [hi', hSright (i - (a + 1)) hqi, hk_eq, hSright (k - (a + 1)) hkq]
                  have := hmin (k - (a + 1)) (by omega) (by omega)
                  omega
            exact hTcond.trans hScond.symm
  rcases le_total i j with hij | hji
  · exact key i j hij hi hj
  · rw [eq_comm (a := cornerVertex T.plane ((1 + i) % N)),
      eq_comm (a := cornerVertex T'.plane i)]
    exact key j i hji hj hi

private theorem mapDist_mod_left (T : IncrementTree) {i : ℕ} (hi : i ≤ 2 * T.numNodes)
    (j : ℕ) : T.mapDist (i % (2 * T.numNodes)) j = T.mapDist i j := by
  simp only [mapDist, cornerVertex_mod T hi]

private theorem mapDist_mod_right (T : IncrementTree) (i : ℕ) {j : ℕ}
    (hj : j ≤ 2 * T.numNodes) :
    T.mapDist i (j % (2 * T.numNodes)) = T.mapDist i j := by
  simp only [mapDist, cornerVertex_mod T hj]

private theorem mapDist_shift_one (T : IncrementTree) (hT : 1 ≤ T.numNodes)
    (i j : ℕ) (hi : i ≤ 2 * T.numNodes) (hj : j ≤ 2 * T.numNodes) :
    (shift T).mapDist i j =
      T.mapDist ((1 + i) % (2 * T.numNodes)) ((1 + j) % (2 * T.numNodes)) := by
  cases T with
  | nil => simp [BinaryTree.numNodes] at hT
  | node ε t s =>
    let T : IncrementTree := BinaryTree.node ε t s
    set N := 2 * T.numNodes with hNdef
    have hT' : 1 ≤ T.numNodes := hT
    have hNpos : 2 ≤ N := by dsimp [N]; omega
    have hposN : 0 < N := by omega
    let c : ℕ → T.plane.Vertex := fun p => cornerVertex T.plane ((1 + p) % N)
    let c' : ℕ → (shift T).plane.Vertex := fun p => cornerVertex (shift T).plane p
    let G := cornerGraph T.plane T.vertexLabel
    let G' := cornerGraph (shift T).plane (shift T).vertexLabel
    have hsize : 2 * (T.plane.size - 1) = N := by
      rw [size_plane T]; dsimp [N]
    have h : IsLabelledContour c N T.vertexLabel := by
      have hb := isLabelledContour_cornerVertex T.plane (vertexLabel_step T)
      rw [hsize] at hb
      exact hb.rotate hposN 1
    have hsize' : 2 * ((shift T).plane.size - 1) = N := by
      rw [size_plane (shift T)]
      have := numNodes_shift T
      dsimp [N]
      omega
    have h' : IsLabelledContour c' N (shift T).vertexLabel := by
      have hb := isLabelledContour_cornerVertex (shift T).plane (vertexLabel_step (shift T))
      rw [hsize'] at hb
      exact hb
    have hbaseG : IsCyclicCornerGraph (cornerVertex T.plane) N T.vertexLabel G := by
      rw [← hsize]
      exact (isCyclicCornerGraph_cornerVertex_iff (t := T.plane) (ℓ := T.vertexLabel)
        (G := G)).mpr (isCornerGraph_cornerGraph T.plane T.vertexLabel)
    have hG : IsCyclicCornerGraph c N T.vertexLabel G := by
      have hb : IsLabelledContour (cornerVertex T.plane) N T.vertexLabel := by
        have hb := isLabelledContour_cornerVertex T.plane (vertexLabel_step T)
        rwa [hsize] at hb
      exact (isCyclicCornerGraph_rotate_iff hb hposN 1).mpr hbaseG
    have hG' : IsCyclicCornerGraph c' N (shift T).vertexLabel G' := by
      rw [← hsize']
      exact (isCyclicCornerGraph_cornerVertex_iff (t := (shift T).plane)
        (ℓ := (shift T).vertexLabel) (G := G')).mpr
        (isCornerGraph_cornerGraph (shift T).plane (shift T).vertexLabel)
    have hcc : ∀ i ≤ N, ∀ j ≤ N, c i = c j ↔ c' i = c' j := by
      intro i hi j hj
      have h := cornerVertex_rotate_shift_one_iff ε t s i j
        (by simpa [T, N] using hi) (by simpa [T, N] using hj)
      simpa [T, N, c, c'] using h
    have hℓ : ∀ p ≤ N, (shift T).vertexLabel (c' p) =
        T.vertexLabel (c p) + (- T.vertexLabel (cornerVertex T.plane 1)) := by
      intro p hp
      rw [show c' p = cornerVertex (shift T).plane p from rfl,
        show c p = cornerVertex T.plane ((1 + p) % N) from rfl,
        vertexLabel_cornerVertex (shift T) p,
        vertexLabel_cornerVertex T ((1 + p) % N),
        vertexLabel_cornerVertex T 1]
      have hget := getD_contourLabels_iterate_shift T hT' 1 p (by simpa [N] using hp)
      rw [Function.iterate_one] at hget
      rw [hget]
      have h1mod : 1 % N = 1 := Nat.mod_eq_of_lt (by omega)
      rw [h1mod]
      ring
    have hdist := IsCyclicCornerGraph.dist_eq_dist (N := N)
      (c := c) (c' := c') (ℓ := T.vertexLabel) (ℓ' := (shift T).vertexLabel)
      (G := G) (G' := G') h h' hG hG' hcc hℓ hi hj
    simpa [mapDist, T, N, c, c', G, G'] using hdist

/-- **Rerooting a tree does not change the distances:** the distance between two corners of the
tree rerooted at its corner `k` is that of the corresponding corners of the tree. -/
theorem mapDist_iterate_shift (T : IncrementTree) (hT : 1 ≤ T.numNodes) (k : ℕ) {i j : ℕ}
    (hi : i ≤ 2 * T.numNodes) (hj : j ≤ 2 * T.numNodes) :
    (shift^[k] T).mapDist i j =
      T.mapDist ((k + i) % (2 * T.numNodes)) ((k + j) % (2 * T.numNodes)) := by
  induction k generalizing i j with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Nat.zero_add]
    rw [mapDist_mod_left T hi (j % (2 * T.numNodes)), mapDist_mod_right T i hj]
  | succ k ih =>
    have hnum : (shift^[k] T).numNodes = T.numNodes := numNodes_iterate_shift' T k
    have hUpos : 1 ≤ (shift^[k] T).numNodes := by rw [hnum]; exact hT
    have hiU : i ≤ 2 * (shift^[k] T).numNodes := by rw [hnum]; exact hi
    have hjU : j ≤ 2 * (shift^[k] T).numNodes := by rw [hnum]; exact hj
    rw [Function.iterate_succ_apply']
    rw [mapDist_shift_one (shift^[k] T) hUpos i j hiU hjU]
    rw [hnum]
    have hm : 0 < 2 * T.numNodes := by omega
    have hi' : (1 + i) % (2 * T.numNodes) ≤ 2 * T.numNodes :=
      Nat.le_of_lt (Nat.mod_lt _ hm)
    have hj' : (1 + j) % (2 * T.numNodes) ≤ 2 * T.numNodes :=
      Nat.le_of_lt (Nat.mod_lt _ hm)
    rw [ih hi' hj']
    have hadd : ∀ a, (k + (1 + a) % (2 * T.numNodes)) % (2 * T.numNodes) =
        (k + 1 + a) % (2 * T.numNodes) := by
      intro a
      rw [Nat.add_mod_mod]
      congr 1
      omega
    rw [hadd i, hadd j]

end IncrementTree

open IncrementTree

-- The base of distance functions

/-- The functions on the square that take the same values on each pair of opposite sides. -/
def distBase : Set C(I × I, ℝ) :=
  {D | ∀ t : I, D (0, t) = D (1, t) ∧ D (t, 0) = D (t, 1)}

/-- The set of functions with equal values on opposite sides is closed. -/
theorem isClosed_distBase : IsClosed distBase := by
  have h1 : IsClosed {D : C(I × I, ℝ) | ∀ t : I, D (0, t) = D (1, t)} := by
    have hset : {D : C(I × I, ℝ) | ∀ t : I, D (0, t) = D (1, t)} =
        ⋂ t : I, {D : C(I × I, ℝ) | D (0, t) = D (1, t)} := by
      ext D
      simp
    rw [hset]
    exact isClosed_iInter fun t =>
      isClosed_eq (continuous_eval_const (0, t)) (continuous_eval_const (1, t))
  have h2 : IsClosed {D : C(I × I, ℝ) | ∀ t : I, D (t, 0) = D (t, 1)} := by
    have hset : {D : C(I × I, ℝ) | ∀ t : I, D (t, 0) = D (t, 1)} =
        ⋂ t : I, {D : C(I × I, ℝ) | D (t, 0) = D (t, 1)} := by
      ext D
      simp
    rw [hset]
    exact isClosed_iInter fun t =>
      isClosed_eq (continuous_eval_const (t, 0)) (continuous_eval_const (t, 1))
  have h := h1.inter h2
  convert h using 1
  ext D
  simp [distBase, forall_and]

private lemma interpolate₂_zero_left (N : ℕ) (a : ℕ → ℕ → ℝ) (t : I) :
    interpolate₂ N a (0, t) =
      ∑ j ∈ Finset.range (N + 1), a 0 j * tent ((N : ℝ) * (t : ℝ) - j) := by
  change ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
      a i j * (tent ((N : ℝ) * ((0 : I) : ℝ) - i) * tent ((N : ℝ) * (t : ℝ) - j)) = _
  rw [Finset.sum_eq_single 0]
  · apply Finset.sum_congr rfl
    intro j _
    have h0 : (N : ℝ) * ((0 : I) : ℝ) - (0 : ℕ) = ((0 : ℕ) : ℝ) - (0 : ℕ) := by simp
    rw [h0, tent_natCast_sub]
    simp
  · intro i _ hne
    apply Finset.sum_eq_zero
    intro j _
    have hi' : (N : ℝ) * ((0 : I) : ℝ) - (i : ℝ) = ((0 : ℕ) : ℝ) - (i : ℝ) := by simp
    rw [hi', tent_natCast_sub]
    simp [Ne.symm hne]
  · intro h
    simp at h

private lemma interpolate₂_one_left (N : ℕ) (a : ℕ → ℕ → ℝ) (t : I) :
    interpolate₂ N a (1, t) =
      ∑ j ∈ Finset.range (N + 1), a N j * tent ((N : ℝ) * (t : ℝ) - j) := by
  change ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
      a i j * (tent ((N : ℝ) * ((1 : I) : ℝ) - i) * tent ((N : ℝ) * (t : ℝ) - j)) = _
  rw [Finset.sum_eq_single N]
  · apply Finset.sum_congr rfl
    intro j _
    have h0 : (N : ℝ) * ((1 : I) : ℝ) - (N : ℕ) = ((N : ℕ) : ℝ) - (N : ℕ) := by
      norm_num
    rw [h0, tent_natCast_sub]
    simp
  · intro i hi hne
    apply Finset.sum_eq_zero
    intro j _
    have hi' : (N : ℝ) * ((1 : I) : ℝ) - (i : ℝ) = ((N : ℕ) : ℝ) - (i : ℝ) := by
      norm_num
    rw [hi', tent_natCast_sub]
    simp [Ne.symm hne]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self N)) h

private lemma interpolate₂_zero_top (N : ℕ) (a : ℕ → ℕ → ℝ) (s : I) :
    interpolate₂ N a (s, 0) =
      ∑ i ∈ Finset.range (N + 1), a i 0 * tent ((N : ℝ) * (s : ℝ) - i) := by
  change ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
      a i j * (tent ((N : ℝ) * (s : ℝ) - i) * tent ((N : ℝ) * ((0 : I) : ℝ) - j)) = _
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single 0]
  · have h0 : (N : ℝ) * ((0 : I) : ℝ) - (0 : ℕ) = ((0 : ℕ) : ℝ) - (0 : ℕ) := by simp
    rw [h0, tent_natCast_sub]
    simp
  · intro j _ hne
    have hj' : (N : ℝ) * ((0 : I) : ℝ) - (j : ℝ) = ((0 : ℕ) : ℝ) - (j : ℝ) := by simp
    rw [hj', tent_natCast_sub]
    simp [Ne.symm hne]
  · intro h
    simp at h

private lemma interpolate₂_one_top (N : ℕ) (a : ℕ → ℕ → ℝ) (s : I) :
    interpolate₂ N a (s, 1) =
      ∑ i ∈ Finset.range (N + 1), a i N * tent ((N : ℝ) * (s : ℝ) - i) := by
  change ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
      a i j * (tent ((N : ℝ) * (s : ℝ) - i) * tent ((N : ℝ) * ((1 : I) : ℝ) - j)) = _
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single N]
  · have h0 : (N : ℝ) * ((1 : I) : ℝ) - (N : ℕ) = ((N : ℕ) : ℝ) - (N : ℕ) := by
      norm_num
    rw [h0, tent_natCast_sub]
    simp
  · intro j hj hne
    have hj' : (N : ℝ) * ((1 : I) : ℝ) - (j : ℝ) = ((N : ℕ) : ℝ) - (j : ℝ) := by
      norm_num
    rw [hj', tent_natCast_sub]
    simp [Ne.symm hne]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self N)) h

private lemma interpolate₂_eq_left {N : ℕ} (a : ℕ → ℕ → ℝ)
    (h : ∀ j ≤ N, a 0 j = a N j) (t : I) :
    interpolate₂ N a (0, t) = interpolate₂ N a (1, t) := by
  rw [interpolate₂_zero_left, interpolate₂_one_left]
  apply Finset.sum_congr rfl
  intro j hj
  rw [h j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]

private lemma interpolate₂_eq_top {N : ℕ} (a : ℕ → ℕ → ℝ)
    (h : ∀ i ≤ N, a i 0 = a i N) (s : I) :
    interpolate₂ N a (s, 0) = interpolate₂ N a (s, 1) := by
  rw [interpolate₂_zero_top, interpolate₂_one_top]
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]

/-- The rescaled distances of a tree agree at opposite sides of the square: the last corner is
the first one. -/
theorem IncrementTreeWithEdges.scaledDist_mem_distBase {n : ℕ}
    (T : IncrementTreeWithEdges n) : T.scaledDist ∈ distBase := by
  intro t
  have hleft : ∀ j ≤ 2 * n, T.1.mapDist 0 j = T.1.mapDist (2 * n) j := by
    intro j hj
    rw [show 2 * n = 2 * T.1.numNodes by rw [T.2]]
    rw [mapDist, mapDist, last_cornerVertex T.1]
  have htop : ∀ i ≤ 2 * n, T.1.mapDist i 0 = T.1.mapDist i (2 * n) := by
    intro i hi
    rw [show 2 * n = 2 * T.1.numNodes by rw [T.2]]
    rw [mapDist, mapDist, last_cornerVertex T.1]
  constructor
  · dsimp [IncrementTreeWithEdges.scaledDist]
    congr 1
    exact interpolate₂_eq_left (fun i j => (T.1.mapDist i j : ℝ))
      (by intro j hj; rw [hleft j hj]) t
  · dsimp [IncrementTreeWithEdges.scaledDist]
    congr 1
    exact interpolate₂_eq_top (fun i j => (T.1.mapDist i j : ℝ))
      (by intro i hi; rw [htop i hi]) t

/-- A continuous retraction of the continuous functions on the square onto `distBase`. -/
noncomputable def retractDist (D : C(I × I, ℝ)) : C(I × I, ℝ) :=
  let F : C(I × I, ℝ) :=
    ⟨fun x => D x - (x.1 : ℝ) * (D (1, x.2) - D (0, x.2)), by fun_prop⟩
  ⟨fun x => F x - (x.2 : ℝ) * (F (x.1, 1) - F (x.1, 0)), by fun_prop⟩

private lemma retractDist_apply (D : C(I × I, ℝ)) (x : I × I) :
    retractDist D x =
      (D x - (x.1 : ℝ) * (D (1, x.2) - D (0, x.2))) -
        (x.2 : ℝ) *
          ((D (x.1, 1) - (x.1 : ℝ) * (D (1, 1) - D (0, 1))) -
            (D (x.1, 0) - (x.1 : ℝ) * (D (1, 0) - D (0, 0)))) := rfl

/-- The retraction takes values in `distBase`. -/
theorem retractDist_mem (D : C(I × I, ℝ)) : retractDist D ∈ distBase := by
  intro t
  constructor
  · rw [retractDist_apply, retractDist_apply]
    norm_num
  · rw [retractDist_apply, retractDist_apply]
    norm_num

/-- The retraction fixes the functions in `distBase`. -/
theorem retractDist_eq_self {D : C(I × I, ℝ)} (hD : D ∈ distBase) :
    retractDist D = D := by
  ext x
  rw [retractDist_apply]
  have h1 : D (1, x.2) = D (0, x.2) := (hD x.2).1.symm
  have h11 : D (1, 1) = D (0, 1) := (hD 1).1.symm
  have h10 : D (1, 0) = D (0, 0) := (hD 0).1.symm
  have h2 : D (x.1, 1) = D (x.1, 0) := (hD x.1).2.symm
  rw [h1, h11, h10, h2]
  ring

/-- The retraction onto `distBase` is continuous. -/
theorem continuous_retractDist : Continuous retractDist := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have hform : Function.uncurry (fun D : C(I × I, ℝ) => retractDist D) =
      fun p : C(I × I, ℝ) × (I × I) =>
        (p.1 p.2 - (p.2.1 : ℝ) * (p.1 (1, p.2.2) - p.1 (0, p.2.2))) -
          (p.2.2 : ℝ) *
            ((p.1 (p.2.1, 1) - (p.2.1 : ℝ) * (p.1 (1, 1) - p.1 (0, 1))) -
              (p.1 (p.2.1, 0) - (p.2.1 : ℝ) * (p.1 (1, 0) - p.1 (0, 0)))) := by
    funext p
    exact retractDist_apply p.1 p.2
  rw [hform]
  have hE : Continuous (fun p : C(I × I, ℝ) × (I × I) => p.1 p.2) := continuous_eval
  have hE1 : Continuous (fun p : C(I × I, ℝ) × (I × I) => p.1 (1, p.2.2)) :=
    continuous_eval.comp (continuous_fst.prodMk
      (continuous_const.prodMk (continuous_snd.comp continuous_snd)))
  have hE0 : Continuous (fun p : C(I × I, ℝ) × (I × I) => p.1 (0, p.2.2)) :=
    continuous_eval.comp (continuous_fst.prodMk
      (continuous_const.prodMk (continuous_snd.comp continuous_snd)))
  have hEs1 : Continuous (fun p : C(I × I, ℝ) × (I × I) => p.1 (p.2.1, 1)) :=
    continuous_eval.comp (continuous_fst.prodMk
      ((continuous_fst.comp continuous_snd).prodMk continuous_const))
  have hE11 : Continuous (fun p : C(I × I, ℝ) × (I × I) => p.1 (1, 1)) :=
    (continuous_eval_const (1, 1)).comp continuous_fst
  have hE01 : Continuous (fun p : C(I × I, ℝ) × (I × I) => p.1 (0, 1)) :=
    (continuous_eval_const (0, 1)).comp continuous_fst
  have hEs0 : Continuous (fun p : C(I × I, ℝ) × (I × I) => p.1 (p.2.1, 0)) :=
    continuous_eval.comp (continuous_fst.prodMk
      ((continuous_fst.comp continuous_snd).prodMk continuous_const))
  have hE10 : Continuous (fun p : C(I × I, ℝ) × (I × I) => p.1 (1, 0)) :=
    (continuous_eval_const (1, 0)).comp continuous_fst
  have hE00 : Continuous (fun p : C(I × I, ℝ) × (I × I) => p.1 (0, 0)) :=
    (continuous_eval_const (0, 0)).comp continuous_fst
  have hs : Continuous (fun p : C(I × I, ℝ) × (I × I) => (p.2.1 : ℝ)) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  have ht : Continuous (fun p : C(I × I, ℝ) × (I × I) => (p.2.2 : ℝ)) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  exact (hE.sub (hs.mul (hE1.sub hE0))).sub
    (ht.mul ((hEs1.sub (hs.mul (hE11.sub hE01))).sub
      (hEs0.sub (hs.mul (hE10.sub hE00)))))

private lemma continuous_comp_circularShift₂_param {β : Type*} [TopologicalSpace β]
    (g : β → C(I × I, ℝ)) (hg : Continuous g) (hmem : ∀ b, g b ∈ distBase)
    (u : β → I) (hu : Continuous u) :
    Continuous fun z : β × (I × I) =>
      g z.1 (circularShift (u z.1) z.2.1, circularShift (u z.1) z.2.2) := by
  have hproj0 : Set.projIcc (0 : ℝ) 1 zero_le_one 0 = (0 : I) := by
    apply Subtype.ext; simp
  have hproj1 : Set.projIcc (0 : ℝ) 1 zero_le_one 1 = (1 : I) := by
    apply Subtype.ext; simp
  let G : β → ℝ → ℝ → ℝ := fun b r1 r2 =>
    g b (Set.projIcc (0 : ℝ) 1 zero_le_one r1, Set.projIcc (0 : ℝ) 1 zero_le_one r2)
  have hGcont : Continuous (fun z : β × (ℝ × ℝ) =>
      g z.1 (Set.projIcc (0 : ℝ) 1 zero_le_one z.2.1,
        Set.projIcc (0 : ℝ) 1 zero_le_one z.2.2)) := by
    have hpair : Continuous (fun z : β × (ℝ × ℝ) =>
        (g z.1, (Set.projIcc (0 : ℝ) 1 zero_le_one z.2.1,
          Set.projIcc (0 : ℝ) 1 zero_le_one z.2.2))) :=
      (hg.comp continuous_fst).prodMk
        ((continuous_projIcc.comp (continuous_fst.comp continuous_snd)).prodMk
          (continuous_projIcc.comp (continuous_snd.comp continuous_snd)))
    exact continuous_eval.comp hpair
  -- first application of `comp_fract`, on the second variable
  let f1 : β × (ℝ × I) → ℝ → ℝ := fun p r2 => G p.1 p.2.1 r2
  have h1cont : Continuous (Function.uncurry f1) := by
    have hpair : Continuous (fun z : (β × (ℝ × I)) × ℝ =>
        (g z.1.1, (Set.projIcc (0 : ℝ) 1 zero_le_one z.1.2.1,
          Set.projIcc (0 : ℝ) 1 zero_le_one z.2))) :=
      (hg.comp (continuous_fst.comp continuous_fst)).prodMk
        ((continuous_projIcc.comp
            (continuous_fst.comp (continuous_snd.comp continuous_fst))).prodMk
          (continuous_projIcc.comp continuous_snd))
    exact continuous_eval.comp hpair
  have h1per : ∀ p : β × (ℝ × I), f1 p 0 = f1 p 1 := by
    intro p
    simp only [f1, G, hproj0, hproj1]
    exact (hmem p.1 (Set.projIcc (0 : ℝ) 1 zero_le_one p.2.1)).2
  let s1 : β × (ℝ × I) → ℝ := fun p => (u p.1 : ℝ) + (p.2.2 : ℝ)
  have hs1 : Continuous s1 :=
    (continuous_subtype_val.comp (hu.comp continuous_fst)).add
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
  have hC1 : Continuous (fun p : β × (ℝ × I) => f1 p (Int.fract (s1 p))) :=
    h1cont.continuousOn.mono (Set.subset_univ _) |>.comp_fract hs1 h1per
  -- second application, on the first variable
  let f2 : β × (I × I) → ℝ → ℝ := fun p r1 =>
    f1 (p.1, (r1, p.2.2)) (Int.fract (s1 (p.1, (r1, p.2.2))))
  have h2cont : Continuous (Function.uncurry f2) := by
    have harg : Continuous (fun z : (β × (I × I)) × ℝ =>
        (z.1.1, (z.2, z.1.2.2))) :=
      (continuous_fst.comp continuous_fst).prodMk
        (continuous_snd.prodMk (continuous_snd.comp (continuous_snd.comp continuous_fst)))
    exact hC1.comp harg
  have h2per : ∀ p : β × (I × I), f2 p 0 = f2 p 1 := by
    intro p
    simp only [f2, f1, G, s1, hproj0, hproj1]
    exact (hmem p.1 (Set.projIcc (0 : ℝ) 1 zero_le_one
      (Int.fract ((u p.1 : ℝ) + (p.2.2 : ℝ))))).1
  let s2 : β × (I × I) → ℝ := fun p => (u p.1 : ℝ) + (p.2.1 : ℝ)
  have hs2 : Continuous s2 :=
    (continuous_subtype_val.comp (hu.comp continuous_fst)).add
      (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))
  have hC2 : Continuous (fun p : β × (I × I) => f2 p (Int.fract (s2 p))) :=
    h2cont.continuousOn.mono (Set.subset_univ _) |>.comp_fract hs2 h2per
  refine hC2.congr fun p => ?_
  simp only [f2, f1, G, s1, s2, circularShift]
  rw [Set.projIcc_of_mem zero_le_one (unitInterval.fract_mem _),
    Set.projIcc_of_mem zero_le_one (unitInterval.fract_mem _)]

/-- Continuity of a distance function read after a circular shift. -/
theorem continuous_comp_circularShift₂ (g : C(I × I, ℝ)) (hg : g ∈ distBase) (u : I) :
    Continuous (fun x : I × I => g (circularShift u x.1, circularShift u x.2)) := by
  have h := continuous_comp_circularShift₂_param (β := I)
    (fun _ : I => g) continuous_const (fun _ => hg) (fun _ => u) continuous_const
  have hemb : Continuous (fun x : I × I => ((0 : I), x)) :=
    (continuous_const : Continuous fun _ : I × I => (0 : I)).prodMk continuous_id
  exact h.comp hemb

/-- **The distances read from the time `u`**, in cyclic order. Outside `distBase` they are those of
the retraction. -/
noncomputable def rerootDist (u : I) (D : C(I × I, ℝ)) : C(I × I, ℝ) :=
  ⟨fun x => retractDist D (circularShift u x.1, circularShift u x.2),
    continuous_comp_circularShift₂ (retractDist D) (retractDist_mem D) u⟩

/-- On `distBase`, rerooting reads the distances after a circular shift. -/
theorem rerootDist_apply {D : C(I × I, ℝ)} (hD : D ∈ distBase) (u s t : I) :
    rerootDist u D (s, t) = D (circularShift u s, circularShift u t) := by
  change retractDist D (circularShift u s, circularShift u t) =
    D (circularShift u s, circularShift u t)
  rw [retractDist_eq_self hD]

/-- The distances read from the time `u` depend continuously on `u` and on the distances. -/
theorem continuous_rerootDist :
    Continuous fun x : I × C(I × I, ℝ) => rerootDist x.1 x.2 := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have h := continuous_comp_circularShift₂_param (β := I × C(I × I, ℝ))
    (fun b => retractDist b.2) (continuous_retractDist.comp continuous_snd)
    (fun b => retractDist_mem b.2) (fun b => b.1) continuous_fst
  change Continuous (fun z : (I × C(I × I, ℝ)) × (I × I) =>
    retractDist z.1.2 (circularShift z.1.1 z.2.1, circularShift z.1.1 z.2.2))
  exact h

-- Helpers for the rescaled distances

private noncomputable def gridTime (n : ℕ) (hn : 1 ≤ n) (i : ℕ) (hi : i ≤ 2 * n) : I :=
  ⟨(i : ℝ) / ((2 * n : ℕ) : ℝ), by
    constructor
    · exact div_nonneg (Nat.cast_nonneg i) (by positivity)
    · rw [div_le_one (by positivity)]
      exact_mod_cast hi⟩

private lemma gridTime_le_iff (n : ℕ) (hn : 1 ≤ n) {i : ℕ} (hi : i ≤ 2 * n) {s : I} :
    gridTime n hn i hi ≤ s ↔ (i : ℝ) ≤ ((2 * n : ℕ) : ℝ) * (s : ℝ) := by
  have hM : 0 < ((2 * n : ℕ) : ℝ) := by positivity
  constructor
  · intro h
    change (i : ℝ) / ((2 * n : ℕ) : ℝ) ≤ (s : ℝ) at h
    rw [div_le_iff₀ hM] at h
    linarith [mul_comm (s : ℝ) ((2 * n : ℕ) : ℝ)]
  · intro h
    change (i : ℝ) / ((2 * n : ℕ) : ℝ) ≤ (s : ℝ)
    rw [div_le_iff₀ hM]
    linarith [mul_comm (s : ℝ) ((2 * n : ℕ) : ℝ)]

private lemma le_gridTime_iff (n : ℕ) (hn : 1 ≤ n) {i : ℕ} (hi : i ≤ 2 * n) {s : I} :
    s ≤ gridTime n hn i hi ↔ ((2 * n : ℕ) : ℝ) * (s : ℝ) ≤ (i : ℝ) := by
  have hM : 0 < ((2 * n : ℕ) : ℝ) := by positivity
  constructor
  · intro h
    change (s : ℝ) ≤ (i : ℝ) / ((2 * n : ℕ) : ℝ) at h
    rw [le_div_iff₀ hM] at h
    linarith [mul_comm (s : ℝ) ((2 * n : ℕ) : ℝ)]
  · intro h
    change (s : ℝ) ≤ (i : ℝ) / ((2 * n : ℕ) : ℝ)
    rw [le_div_iff₀ hM]
    linarith [mul_comm (s : ℝ) ((2 * n : ℕ) : ℝ)]

private lemma u_eq_gridTime {n : ℕ} (hn : 1 ≤ n) {k : ℕ} (hk : k ≤ 2 * n) {u : I}
    (hu : ((2 * n : ℕ) : ℝ) * (u : ℝ) = k) : u = gridTime n hn k hk := by
  apply Subtype.ext
  have hM : ((2 * n : ℕ) : ℝ) ≠ 0 := by positivity
  change (u : ℝ) = (k : ℝ) / ((2 * n : ℕ) : ℝ)
  rw [eq_div_iff hM]
  linarith [hu]

private lemma exists_grid_cell_of_lt_one {n : ℕ} (hn : 1 ≤ n) {s : I} (hs : (s : ℝ) < 1) :
    ∃ (j : ℕ) (hj : j < 2 * n),
      gridTime n hn j (le_of_lt hj) ≤ s ∧ s < gridTime n hn (j + 1) hj := by
  set M : ℝ := ((2 * n : ℕ) : ℝ) with hM
  have hMpos : 0 < M := by positivity
  have hMs_nonneg : 0 ≤ M * (s : ℝ) := mul_nonneg hMpos.le (unitInterval.nonneg s)
  let j : ℕ := ⌊M * (s : ℝ)⌋₊
  have hj_le : (j : ℝ) ≤ M * (s : ℝ) := Nat.floor_le hMs_nonneg
  have hj_lt : M * (s : ℝ) < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  have hjM : j < 2 * n := by
    have hMs_lt : M * (s : ℝ) < ((2 * n : ℕ) : ℝ) := by
      have := mul_lt_mul_of_pos_left hs hMpos
      simpa [hM] using this
    have : (j : ℝ) < ((2 * n : ℕ) : ℝ) := lt_of_le_of_lt hj_le hMs_lt
    exact_mod_cast this
  refine ⟨j, hjM, ?_, ?_⟩
  · exact (gridTime_le_iff n hn (le_of_lt hjM)).mpr hj_le
  · change (s : ℝ) < ((j + 1 : ℕ) : ℝ) / ((2 * n : ℕ) : ℝ)
    have hcast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
    rw [hcast, lt_div_iff₀ hMpos]
    linarith [mul_comm (s : ℝ) M]

private lemma circularShift_cell_coord {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (hk : k ≤ 2 * n)
    (j : ℕ) (hj : j < 2 * n) {s : I}
    (hlo : gridTime n hn j (le_of_lt hj) ≤ s)
    (hhi : s < gridTime n hn (j + 1) hj)
    (r : ℕ) (hr : r = (k + j) % (2 * n)) :
    ((2 * n : ℕ) : ℝ) * (circularShift (gridTime n hn k hk) s : ℝ) =
      (r : ℝ) + ((2 * n : ℕ) : ℝ) * (s : ℝ) - (j : ℝ) := by
  have hMnat : 0 < 2 * n := by omega
  have hMpos : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by positivity
  have hMne : ((2 * n : ℕ) : ℝ) ≠ 0 := ne_of_gt hMpos
  set M : ℝ := ((2 * n : ℕ) : ℝ) with hM
  set A : ℕ := k + j with hA_def
  set q : ℕ := A / (2 * n) with hq_def
  have hmod : A % (2 * n) = r := by rw [hA_def]; exact hr.symm
  have hδ0 : (j : ℝ) ≤ M * (s : ℝ) := by
    have h := (gridTime_le_iff n hn (le_of_lt hj)).mp hlo
    simpa [hM] using h
  have hδ1 : M * (s : ℝ) < (j : ℝ) + 1 := by
    change (s : ℝ) < ((j + 1 : ℕ) : ℝ) / ((2 * n : ℕ) : ℝ) at hhi
    have hcast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
    rw [hcast, lt_div_iff₀ hMpos] at hhi
    have hsm : (s : ℝ) * M < (j : ℝ) + 1 := by simpa [hM] using hhi
    linarith [mul_comm (s : ℝ) M]
  set δ : ℝ := M * (s : ℝ) - (j : ℝ) with hδ_def
  have hδ_nonneg : 0 ≤ δ := by rw [hδ_def]; linarith
  have hδ_lt_one : δ < 1 := by rw [hδ_def]; linarith
  set y : ℝ := ((r : ℝ) + δ) / M with hy_def
  have hy_nonneg : 0 ≤ y := by
    rw [hy_def]
    apply div_nonneg
    · have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      linarith
    · exact hMpos.le
  have hr_le : r ≤ 2 * n - 1 := by
    have := Nat.mod_lt A hMnat
    omega
  have hy_lt_one : y < 1 := by
    rw [hy_def, div_lt_one hMpos]
    have hr_cast : (r : ℝ) + 1 ≤ ((2 * n : ℕ) : ℝ) := by
      have : r + 1 ≤ 2 * n := by omega
      exact_mod_cast this
    have hMlt : (r : ℝ) + δ < M := by
      rw [hM]
      linarith
    exact hMlt
  have hAeq_nat : r + (2 * n) * q = A := by
    rw [← hmod, show q = A / (2 * n) from hq_def]
    exact Nat.mod_add_div A (2 * n)
  have hAcast : (r : ℝ) + M * (q : ℝ) = (A : ℝ) := by
    have := congrArg (fun t : ℕ => (t : ℝ)) hAeq_nat
    simpa [hM, Nat.cast_mul, Nat.cast_add, mul_comm, mul_left_comm, mul_assoc] using this
  have hAcast2 : (A : ℝ) = (k : ℝ) + (j : ℝ) := by
    rw [hA_def]
    push_cast
    ring
  have hfract : Int.fract ((gridTime n hn k hk : ℝ) + (s : ℝ)) = y := by
    change Int.fract ((k : ℝ) / M + (s : ℝ)) = y
    have hxsub : (k : ℝ) / M + (s : ℝ) - y = (q : ℝ) := by
      apply mul_left_cancel₀ hMne
      rw [hy_def]
      field_simp [hMne]
      have hδeq : δ = M * (s : ℝ) - (j : ℝ) := rfl
      rw [hδeq]
      linarith
    have hxsub_int : (k : ℝ) / M + (s : ℝ) - y = ((q : ℤ) : ℝ) := by
      rw [hxsub]
      norm_num
    exact Int.fract_eq_iff.mpr ⟨hy_nonneg, hy_lt_one, (q : ℤ), hxsub_int⟩
  have hvval : (circularShift (gridTime n hn k hk) s : ℝ) = y := hfract
  rw [hvval, hy_def, hδ_def]
  field_simp [hMne]
  ring

private lemma tent_eq_one_sub_of_mem {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    tent x = 1 - x := by
  unfold tent
  rw [abs_of_nonneg hx0]
  exact max_eq_right (by linarith)

private lemma tent_eq_one_add_of_mem {x : ℝ} (hx0 : -1 ≤ x) (hx1 : x ≤ 0) :
    tent x = 1 + x := by
  unfold tent
  rw [abs_of_nonpos hx1]
  have hx : 0 ≤ 1 - -x := by linarith
  rw [max_eq_right hx]
  ring

private lemma tent_eq_zero_of_one_le {x : ℝ} (hx : 1 ≤ x) : tent x = 0 := by
  unfold tent
  rw [abs_of_nonneg (by linarith)]
  exact max_eq_left (by linarith)

private lemma tent_eq_zero_of_le_neg_one {x : ℝ} (hx : x ≤ -1) : tent x = 0 := by
  unfold tent
  rw [abs_of_nonpos (by linarith)]
  exact max_eq_left (by linarith)

private lemma interpolate_eq_comb {N : ℕ} (a : ℕ → ℝ) {i : ℕ} (hi : i < N)
    {s : I} (hlo : (i : ℝ) ≤ (N : ℝ) * (s : ℝ)) (hhi : (N : ℝ) * (s : ℝ) ≤ (i : ℝ) + 1) :
    interpolate N a s = (1 - ((N : ℝ) * (s : ℝ) - i)) * a i +
      ((N : ℝ) * (s : ℝ) - i) * a (i + 1) := by
  set z : ℝ := (N : ℝ) * (s : ℝ) - i with hz_def
  have hz0 : 0 ≤ z := by rw [hz_def]; linarith
  have hz1 : z ≤ 1 := by rw [hz_def]; linarith
  have hterm : ∀ k ∈ Finset.range (N + 1),
      a k * tent ((N : ℝ) * (s : ℝ) - k) =
        if k = i then a i * (1 - z) else if k = i + 1 then a (i + 1) * z else 0 := by
    intro k hk
    have hk_le : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases hki : k = i
    · subst hki
      simp [z, tent_eq_one_sub_of_mem hz0 hz1]
    · by_cases hki1 : k = i + 1
      · subst hki1
        have hz' : (N : ℝ) * (s : ℝ) - (i + 1 : ℕ) = z - 1 := by
          rw [hz_def]; push_cast; ring
        rw [hz', tent_eq_one_add_of_mem (by linarith) (by linarith)]
        simp only [hki, ↓reduceIte]
        ring
      · have hzs : (N : ℝ) * (s : ℝ) = z + i := by rw [hz_def]; ring
        have hzero : tent ((N : ℝ) * (s : ℝ) - k) = 0 := by
          by_cases hlt : k < i
          · apply tent_eq_zero_of_one_le
            have hki_ge : (k : ℝ) + 1 ≤ i := by exact_mod_cast (Nat.succ_le_of_lt hlt)
            rw [hzs]; linarith
          · have hgt : i + 1 < k := by
              have : i ≤ k := le_of_not_gt hlt
              omega
            apply tent_eq_zero_of_le_neg_one
            have hik : (i : ℝ) + 2 ≤ k := by exact_mod_cast (Nat.succ_le_of_lt hgt)
            rw [hzs]; linarith
        simp [hki, hki1, hzero]
  calc interpolate N a s
      = ∑ k ∈ Finset.range (N + 1), a k * tent ((N : ℝ) * (s : ℝ) - k) := rfl
    _ = ∑ k ∈ ({i, i + 1} : Finset ℕ), a k * tent ((N : ℝ) * (s : ℝ) - k) := by
        symm
        refine Finset.sum_subset (by
          intro k hk
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk ⊢
          rcases hk with rfl | rfl
          · exact Finset.mem_range.mpr (by omega)
          · exact Finset.mem_range.mpr (by omega)) ?_
        intro k hk hknot
        rw [Finset.mem_insert, Finset.mem_singleton] at hknot
        have h1 : k ≠ i := by intro h; exact hknot (by simp [h])
        have h2 : k ≠ i + 1 := by intro h; exact hknot (by simp [h])
        rw [hterm k hk]
        simp only [h1, h2, ↓reduceIte]
    _ = (1 - z) * a i + z * a (i + 1) := by
        rw [Finset.sum_pair (by omega)]
        rw [hterm i (Finset.mem_range.mpr (by omega)),
          hterm (i + 1) (Finset.mem_range.mpr (by omega))]
        simp
        ring

private lemma interpolate₂_cell {N : ℕ} (a : ℕ → ℕ → ℝ) {i j : ℕ} (hi : i < N) (hj : j < N)
    {s t : I} (hslo : (i : ℝ) ≤ (N : ℝ) * (s : ℝ))
    (hshi : (N : ℝ) * (s : ℝ) ≤ (i : ℝ) + 1)
    (htlo : (j : ℝ) ≤ (N : ℝ) * (t : ℝ))
    (hthi : (N : ℝ) * (t : ℝ) ≤ (j : ℝ) + 1) :
    interpolate₂ N a (s, t) =
      (1 - ((N : ℝ) * (s : ℝ) - i)) * (1 - ((N : ℝ) * (t : ℝ) - j)) * a i j +
        ((N : ℝ) * (s : ℝ) - i) * (1 - ((N : ℝ) * (t : ℝ) - j)) * a (i + 1) j +
          (1 - ((N : ℝ) * (s : ℝ) - i)) * ((N : ℝ) * (t : ℝ) - j) * a i (j + 1) +
            ((N : ℝ) * (s : ℝ) - i) * ((N : ℝ) * (t : ℝ) - j) * a (i + 1) (j + 1) := by
  set τ : ℝ := (N : ℝ) * (s : ℝ) - i with hτ_def
  set sigma : ℝ := (N : ℝ) * (t : ℝ) - j with hsigma_def
  have hcell_t (k : ℕ) :
      interpolate N (fun l => a k l) t = (1 - sigma) * a k j + sigma * a k (j + 1) :=
    interpolate_eq_comb (fun l => a k l) hj htlo hthi
  have hcell_s (m : ℕ) : interpolate N (fun k => a k m) s = (1 - τ) * a i m + τ * a (i + 1) m :=
    interpolate_eq_comb (fun k => a k m) hi hslo hshi
  calc interpolate₂ N a (s, t)
      = ∑ k ∈ Finset.range (N + 1), interpolate N (fun l => a k l) t *
          tent ((N : ℝ) * (s : ℝ) - k) := by
        change ∑ k ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (N + 1),
            a k l * (tent ((N : ℝ) * (s : ℝ) - k) * tent ((N : ℝ) * (t : ℝ) - l)) =
          ∑ k ∈ Finset.range (N + 1),
            (∑ l ∈ Finset.range (N + 1), a k l * tent ((N : ℝ) * (t : ℝ) - l)) *
              tent ((N : ℝ) * (s : ℝ) - k)
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro l _
        ring
    _ = ∑ k ∈ Finset.range (N + 1),
          ((1 - sigma) * a k j + sigma * a k (j + 1)) * tent ((N : ℝ) * (s : ℝ) - k) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [hcell_t k]
    _ = (1 - sigma) * interpolate N (fun k => a k j) s +
          sigma * interpolate N (fun k => a k (j + 1)) s := by
        change ∑ k ∈ Finset.range (N + 1),
            ((1 - sigma) * a k j + sigma * a k (j + 1)) *
              tent ((N : ℝ) * (s : ℝ) - k) =
          (1 - sigma) * (∑ k ∈ Finset.range (N + 1),
              a k j * tent ((N : ℝ) * (s : ℝ) - k)) +
            sigma * (∑ k ∈ Finset.range (N + 1),
              a k (j + 1) * tent ((N : ℝ) * (s : ℝ) - k))
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro k _
        ring
    _ = (1 - sigma) * ((1 - τ) * a i j + τ * a (i + 1) j) +
          sigma * ((1 - τ) * a i (j + 1) + τ * a (i + 1) (j + 1)) := by
        rw [hcell_s j, hcell_s (j + 1)]
    _ = _ := by
        rw [hτ_def, hsigma_def]
        ring

private lemma distanceScale_zero : distanceScale 0 = 0 := by
  unfold distanceScale
  have h : (9 : ℝ) / (8 * ((0 : ℕ) : ℝ)) = 0 := by norm_num
  rw [h]
  exact Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0)

private lemma scaledDist_eq_zero_of_zero (T : IncrementTreeWithEdges 0) : T.scaledDist = 0 := by
  ext x
  simp [IncrementTreeWithEdges.scaledDist, distanceScale_zero]

/-- Rerooting a finite tree at the corner `k` of its contour reads its rescaled distances from the
time `k / (2 n)`. -/
theorem IncrementTreeWithEdges.rerootDist_scaledDist {n : ℕ} (T : IncrementTreeWithEdges n)
    {k : ℕ} (hk : k ≤ 2 * n) {u : I} (hu : ((2 * n : ℕ) : ℝ) * u = k) :
    rerootDist u T.scaledDist = (IncrementTreeWithEdges.shift^[k] T).scaledDist := by
  by_cases hn0 : n = 0
  · subst hn0
    have hL := scaledDist_eq_zero_of_zero T
    have hR : (IncrementTreeWithEdges.shift^[k] T).scaledDist = 0 :=
      scaledDist_eq_zero_of_zero _
    rw [hL, hR]
    ext x
    have hmem : (0 : C(I × I, ℝ)) ∈ distBase := by
      intro t
      simp
    rw [rerootDist_apply hmem u x.1 x.2]
    simp
  · have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
    set N := 2 * n with hNdef
    let U : IncrementTreeWithEdges n := IncrementTreeWithEdges.shift^[k] T
    have hmemT := IncrementTreeWithEdges.scaledDist_mem_distBase T
    have hmemU := IncrementTreeWithEdges.scaledDist_mem_distBase U
    have hu_eq : u = gridTime n hn k hk := u_eq_gridTime hn hk hu
    have hc1 : circularShift u 1 = circularShift u 0 := by
      apply Subtype.ext
      change Int.fract ((u : ℝ) + 1) = Int.fract ((u : ℝ) + 0)
      rw [Int.fract_add_one, add_zero]
    ext x
    rcases x with ⟨s, t⟩
    rw [rerootDist_apply hmemT u s t]
    change T.scaledDist (circularShift u s, circularShift u t) = U.scaledDist (s, t)
    -- reduce s and t to points strictly below `1`
    have hsred : ∃ s' : I, (s' : ℝ) < 1 ∧ circularShift u s = circularShift u s' ∧
        U.scaledDist (s, t) = U.scaledDist (s', t) := by
      by_cases hs1 : s = 1
      · refine ⟨0, by norm_num, ?_, ?_⟩
        · subst hs1; exact hc1
        · subst hs1; exact (hmemU t).1.symm
      · have hlt : (s : ℝ) < 1 := lt_of_le_of_ne s.2.2 (fun hc => hs1 (Subtype.ext hc))
        exact ⟨s, hlt, rfl, rfl⟩
    obtain ⟨s', hs'lt, hcs, hUs⟩ := hsred
    rw [hcs, hUs]
    have htred : ∃ t' : I, (t' : ℝ) < 1 ∧ circularShift u t = circularShift u t' ∧
        U.scaledDist (s', t) = U.scaledDist (s', t') := by
      by_cases ht1 : t = 1
      · refine ⟨0, by norm_num, ?_, ?_⟩
        · subst ht1; exact hc1
        · subst ht1; exact (hmemU s').2.symm
      · have hlt : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 (fun hc => ht1 (Subtype.ext hc))
        exact ⟨t, hlt, rfl, rfl⟩
    obtain ⟨t', ht'lt, hct, hUt⟩ := htred
    rw [hct, hUt]
    obtain ⟨i, hi, hslo, hshi⟩ := exists_grid_cell_of_lt_one hn hs'lt
    obtain ⟨j, hj, htlo, hthi⟩ := exists_grid_cell_of_lt_one hn ht'lt
    have hslo' : (i : ℝ) ≤ (N : ℝ) * (s' : ℝ) := by
      have h := (gridTime_le_iff n hn (le_of_lt hi)).mp hslo
      simpa [N] using h
    have hshi' : (N : ℝ) * (s' : ℝ) ≤ (i : ℝ) + 1 := by
      have h := (le_gridTime_iff n hn hi).mp (le_of_lt hshi)
      have hcast : ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1 := by push_cast; ring
      have h' : (N : ℝ) * (s' : ℝ) ≤ (i : ℝ) + 1 := by
        rw [hcast] at h
        simpa [N] using h
      exact h'
    have htlo' : (j : ℝ) ≤ (N : ℝ) * (t' : ℝ) := by
      have h := (gridTime_le_iff n hn (le_of_lt hj)).mp htlo
      simpa [N] using h
    have hthi' : (N : ℝ) * (t' : ℝ) ≤ (j : ℝ) + 1 := by
      have h := (le_gridTime_iff n hn hj).mp (le_of_lt hthi)
      have hcast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
      rw [hcast] at h
      simpa [N] using h
    set a := (k + i) % N with ha_def
    set b := (k + j) % N with hb_def
    have haN : a < N := Nat.mod_lt _ (by dsimp [N]; omega)
    have hbN : b < N := Nat.mod_lt _ (by dsimp [N]; omega)
    have hsa : (N : ℝ) * (circularShift u s' : ℝ) =
        (a : ℝ) + (N : ℝ) * (s' : ℝ) - (i : ℝ) := by
      rw [hu_eq]
      exact circularShift_cell_coord hn k hk i hi hslo hshi a rfl
    have htb : (N : ℝ) * (circularShift u t' : ℝ) =
        (b : ℝ) + (N : ℝ) * (t' : ℝ) - (j : ℝ) := by
      rw [hu_eq]
      exact circularShift_cell_coord hn k hk j hj htlo hthi b rfl
    set s'' : I := circularShift u s'
    set t'' : I := circularShift u t'
    have hs''lo : (a : ℝ) ≤ (N : ℝ) * (s'' : ℝ) := by linarith [hsa, hslo']
    have hs''hi : (N : ℝ) * (s'' : ℝ) ≤ (a : ℝ) + 1 := by linarith [hsa, hshi']
    have ht''lo : (b : ℝ) ≤ (N : ℝ) * (t'' : ℝ) := by linarith [htb, htlo']
    have ht''hi : (N : ℝ) * (t'' : ℝ) ≤ (b : ℝ) + 1 := by linarith [htb, hthi']
    let d : ℕ → ℕ → ℝ := fun p q => (T.1.mapDist p q : ℝ)
    let d' : ℕ → ℕ → ℝ := fun p q => (U.1.mapDist p q : ℝ)
    -- cell formulas
    have hLcell : T.scaledDist (s'', t'') =
        distanceScale n * interpolate₂ N d (s'', t'') := by
      simp [IncrementTreeWithEdges.scaledDist, N, d]
    have hRcell : U.scaledDist (s', t') =
        distanceScale n * interpolate₂ N d' (s', t') := by
      simp [IncrementTreeWithEdges.scaledDist, N, d']
    rw [hLcell, hRcell]
    rw [interpolate₂_cell d haN hbN hs''lo hs''hi ht''lo ht''hi,
      interpolate₂_cell d' hi hj hslo' hshi' htlo' hthi']
    -- compare the four corner distances
    have hTpos : 1 ≤ T.1.numNodes := by rw [T.2]; exact hn
    have hU1 : U.1 = IncrementTree.shift^[k] T.1 :=
      IncrementTreeWithEdges.coe_iterate_shift T k
    have hmap : ∀ p q, p ≤ N → q ≤ N →
        U.1.mapDist p q = T.1.mapDist ((k + p) % N) ((k + q) % N) := by
      intro p q hp hq
      have h := mapDist_iterate_shift T.1 hTpos k (i := p) (j := q)
        (by rw [T.2]; exact hp) (by rw [T.2]; exact hq)
      rw [← hU1] at h
      have hN2 : 2 * T.1.numNodes = N := by rw [T.2]
      rwa [hN2] at h
    have hmodA : ∀ q, T.1.mapDist ((a + 1) % N) q = T.1.mapDist (a + 1) q := by
      intro q
      rw [mapDist, mapDist]
      have hN2 : 2 * T.1.numNodes = N := by rw [T.2]
      have h := cornerVertex_mod T.1 (i := a + 1) (by rw [T.2]; omega)
      rw [hN2] at h
      rw [h]
    have hmodB : ∀ p, T.1.mapDist p ((b + 1) % N) = T.1.mapDist p (b + 1) := by
      intro p
      rw [mapDist, mapDist]
      have hN2 : 2 * T.1.numNodes = N := by rw [T.2]
      have h := cornerVertex_mod T.1 (i := b + 1) (by rw [T.2]; omega)
      rw [hN2] at h
      rw [h]
    have hd_ij : d' i j = d a b := by
      simp only [d', d]
      rw [hmap i j (le_of_lt hi) (le_of_lt hj)]
    have hd_i1j : d' (i + 1) j = d (a + 1) b := by
      simp only [d', d]
      have h := hmap (i + 1) j (by omega) (le_of_lt hj)
      have hk1 : (k + (i + 1)) % N = (a + 1) % N := by
        rw [show k + (i + 1) = k + i + 1 by omega, Nat.add_mod,
          Nat.mod_eq_of_lt (by dsimp [N]; omega : 1 < N), ← ha_def]
      rw [hk1] at h
      rw [hmodA b] at h
      simpa [b] using h
    have hd_ij1 : d' i (j + 1) = d a (b + 1) := by
      simp only [d', d]
      have h := hmap i (j + 1) (le_of_lt hi) (by omega)
      have hk1 : (k + (j + 1)) % N = (b + 1) % N := by
        rw [show k + (j + 1) = k + j + 1 by omega, Nat.add_mod,
          Nat.mod_eq_of_lt (by dsimp [N]; omega : 1 < N), ← hb_def]
      rw [hk1] at h
      have h' : U.1.mapDist i (j + 1) = T.1.mapDist a ((b + 1) % N) := by
        simpa [a] using h
      rw [hmodB a] at h'
      exact_mod_cast h'
    have hd_i1j1 : d' (i + 1) (j + 1) = d (a + 1) (b + 1) := by
      simp only [d', d]
      have h := hmap (i + 1) (j + 1) (by omega) (by omega)
      have hk1 : (k + (i + 1)) % N = (a + 1) % N := by
        rw [show k + (i + 1) = k + i + 1 by omega, Nat.add_mod,
          Nat.mod_eq_of_lt (by dsimp [N]; omega : 1 < N), ← ha_def]
      have hk2 : (k + (j + 1)) % N = (b + 1) % N := by
        rw [show k + (j + 1) = k + j + 1 by omega, Nat.add_mod,
          Nat.mod_eq_of_lt (by dsimp [N]; omega : 1 < N), ← hb_def]
      rw [hk1, hk2] at h
      rw [hmodA ((b + 1) % N), hmodB (a + 1)] at h
      exact_mod_cast h
    rw [hd_ij, hd_i1j, hd_ij1, hd_i1j1]
    rw [hsa, htb]
    ring

end BrownianMap

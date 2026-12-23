/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Quadrangulations.Reroot
public import BrownianMap.Quadrangulations.FirstHitLine

/-!
# Subtrees of ancestors of a corner and near-zero corners

Two statements about the contour of an increment tree: every corner of height at least
`H` lies in the subtree of its ancestor of height `H`, which is the longest part of the contour
around it with heights at least `H`; and the vertices counted by `nearZeroCount` inject into the
up-steps whose label stays below `q` and whose ancestor labels stay above `-q`.
-/

@[expose] public section

namespace BrownianMap.IncrementTree

/-! ### Contour heights and labels -/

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

/-- The first contour height is zero. -/
private theorem getD_contourHeights_zero (T : IncrementTree) :
    (contourHeights T 0).getD 0 0 = 0 := by
  cases T <;> simp [contourHeights]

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
  have hlen_map : ((contourHeights t 0).map (· + 1)).length = 2 * t.numNodes + 1 := by
    simp [length_contourHeights]
  have hlt_map : i - 1 < ((contourHeights t 0).map (· + 1)).length := by
    rw [hlen_map]; omega
  rw [List.getD_append _ _ _ _ hlt_map]
  rw [List.getD_eq_getElem (l := (contourHeights t 0).map (· + 1)) (d := 0)
    (n := i - 1) hlt_map]
  rw [List.getElem_map, List.getD_eq_getElem (l := contourHeights t 0) (d := 0)
    (n := i - 1) hlt]

/-- Contour heights at a corner in the remaining-child subtree. -/
private theorem getD_contourHeights_node_s (ε : SignType) (t s : IncrementTree) {i : ℕ}
    (hi1 : 2 * t.numNodes + 2 ≤ i) :
    (contourHeights (BinaryTree.node ε t s) 0).getD i 0 =
      (contourHeights s 0).getD (i - (2 * t.numNodes + 2)) 0 := by
  rw [contourHeights_node_zero]
  have hi_eq : i = (i - 1) + 1 := by omega
  have hL : (0 :: ((contourHeights t 0).map (· + 1) ++ contourHeights s 0)).getD i 0 =
      ((contourHeights t 0).map (· + 1) ++ contourHeights s 0).getD (i - 1) 0 := by
    conv_lhs => rw [hi_eq]
    rw [List.getD_cons_succ]
  rw [hL]
  have hlen_map : ((contourHeights t 0).map (· + 1)).length = 2 * t.numNodes + 1 := by
    simp [length_contourHeights]
  have hle : ((contourHeights t 0).map (· + 1)).length ≤ i - 1 := by
    rw [hlen_map]; omega
  rw [List.getD_append_right _ _ _ _ hle]
  have hidx : i - 1 - ((contourHeights t 0).map (· + 1)).length =
      i - (2 * t.numNodes + 2) := by
    rw [hlen_map]; omega
  rw [hidx]

/-- Translating the root label translates the contour labels. -/
private theorem contourLabels_add (T : IncrementTree) (x a : ℤ) :
    contourLabels T (x + a) = (contourLabels T x).map (· + a) := by
  induction T generalizing x with
  | nil => simp [contourLabels]
  | node ε t s iht ihs =>
      change (x + a) :: (contourLabels t (x + a + (ε : ℤ)) ++ contourLabels s (x + a)) =
        (x :: (contourLabels t (x + (ε : ℤ)) ++ contourLabels s x)).map (· + a)
      simp only [List.map_cons, List.map_append]
      have h1 : x + a + (ε : ℤ) = (x + (ε : ℤ)) + a := by ring
      rw [h1, iht, ihs]

/-- Contour labels at a corner in the first child subtree. -/
private theorem getD_contourLabels_node_t (ε : SignType) (t s : IncrementTree) {k : ℕ}
    (hk1 : 1 ≤ k) (hkp : k < 2 * t.numNodes + 2) :
    (contourLabels (BinaryTree.node ε t s) 0).getD k 0 =
      (contourLabels t 0).getD (k - 1) 0 + (ε : ℤ) := by
  have hdef : contourLabels (BinaryTree.node ε t s) 0 =
      0 :: ((contourLabels t 0).map (· + (ε : ℤ)) ++ contourLabels s 0) := by
    change 0 :: (contourLabels t (0 + (ε : ℤ)) ++ contourLabels s 0) = _
    rw [contourLabels_add t 0 (ε : ℤ)]
  rw [hdef]
  have hk : k = (k - 1) + 1 := by omega
  conv_lhs => rw [hk]
  rw [List.getD_cons_succ]
  have hlen : ((contourLabels t 0).map (· + (ε : ℤ))).length = 2 * t.numNodes + 1 := by
    simp [length_contourLabels]
  have hlt : k - 1 < ((contourLabels t 0).map (· + (ε : ℤ))).length := by
    rw [hlen]; omega
  rw [List.getD_append _ _ _ _ hlt]
  have hlt0 : k - 1 < (contourLabels t 0).length := by
    rw [length_contourLabels]; omega
  rw [List.getD_eq_getElem (l := (contourLabels t 0).map (· + (ε : ℤ))) (d := 0)
    (n := k - 1) hlt]
  rw [List.getElem_map, List.getD_eq_getElem (l := contourLabels t 0) (d := 0)
    (n := k - 1) hlt0]

/-- Contour labels at a corner in the remaining-child subtree. -/
private theorem getD_contourLabels_node_s (ε : SignType) (t s : IncrementTree) {k : ℕ}
    (hk : 2 * t.numNodes + 2 ≤ k) :
    (contourLabels (BinaryTree.node ε t s) 0).getD k 0 =
      (contourLabels s 0).getD (k - (2 * t.numNodes + 2)) 0 := by
  have hdef : contourLabels (BinaryTree.node ε t s) 0 =
      0 :: (contourLabels t (0 + (ε : ℤ)) ++ contourLabels s 0) := rfl
  rw [hdef, zero_add]
  have hk1 : k = (k - 1) + 1 := by omega
  conv_lhs => rw [hk1]
  rw [List.getD_cons_succ]
  have hlen : (contourLabels t (ε : ℤ)).length = 2 * t.numNodes + 1 := by
    rw [length_contourLabels]
  have hge : (contourLabels t (ε : ℤ)).length ≤ k - 1 := by omega
  rw [List.getD_append_right _ _ _ _ hge]
  congr 1
  omega

/-! ### The subtree of an ancestor of a corner -/

/-- The statement at height zero. -/
private theorem exists_assemble_of_zero_height (T : IncrementTree) {k : ℕ}
    (hk : k ≤ 2 * T.numNodes) :
    ∃ (l : List SpineStep) (R : IncrementTree) (k₀ : ℕ),
      assemble l R = T ∧ l.length = 0 ∧ k₀ ≤ k ∧ k ≤ k₀ + 2 * R.numNodes ∧
      k₀ + 2 * R.numNodes ≤ 2 * T.numNodes ∧
      (∀ j ≤ 2 * R.numNodes,
        (contourHeights T 0).getD (k₀ + j) 0 = 0 + (contourHeights R 0).getD j 0 ∧
        (contourLabels T 0).getD (k₀ + j) 0 =
          (contourLabels T 0).getD k₀ 0 + (contourLabels R 0).getD j 0) ∧
      ∀ r ≤ 2 * T.numNodes,
        (∀ p, min r k ≤ p → p ≤ max r k → 0 ≤ (contourHeights T 0).getD p 0) →
          k₀ ≤ r ∧ r ≤ k₀ + 2 * R.numNodes := by
  refine ⟨[], T, 0, rfl, rfl, Nat.zero_le k, ?_, ?_, ?_, ?_⟩
  · simpa using hk
  · simp
  · intro j _
    constructor
    · simp
    · rw [getD_contourLabels_zero T 0 0]
      simp
  · intro r hr _
    exact ⟨Nat.zero_le r, by simpa using hr⟩

/-- **The subtree of an ancestor of a corner.** If the corner `k` of a tree has height at least
`H`, the tree consists of a line of length `H` and of the subtree `R` of the ancestor of height
`H`. The contour of `R` is read from the corner `k₀` on, and it is the longest part of the contour
around `k` with heights at least `H`. -/
theorem exists_assemble_of_le_height (T : IncrementTree) {k H : ℕ}
    (hk : k ≤ 2 * T.numNodes) (hH : H ≤ (T.contourHeights 0).getD k 0) :
    ∃ (l : List SpineStep) (R : IncrementTree) (k₀ : ℕ),
      assemble l R = T ∧ l.length = H ∧ k₀ ≤ k ∧ k ≤ k₀ + 2 * R.numNodes ∧
      k₀ + 2 * R.numNodes ≤ 2 * T.numNodes ∧
      (∀ j ≤ 2 * R.numNodes,
        (T.contourHeights 0).getD (k₀ + j) 0 = H + (R.contourHeights 0).getD j 0 ∧
        (T.contourLabels 0).getD (k₀ + j) 0 =
          (T.contourLabels 0).getD k₀ 0 + (R.contourLabels 0).getD j 0) ∧
      ∀ r ≤ 2 * T.numNodes,
        (∀ p, min r k ≤ p → p ≤ max r k → H ≤ (T.contourHeights 0).getD p 0) →
          k₀ ≤ r ∧ r ≤ k₀ + 2 * R.numNodes := by
  induction T generalizing k H with
  | nil =>
      by_cases hH0 : H = 0
      · subst hH0
        exact exists_assemble_of_zero_height .nil hk
      · simp [contourHeights] at hH
        omega
  | node ε t s iht ihs =>
      by_cases hH0 : H = 0
      · subst hH0
        exact exists_assemble_of_zero_height (BinaryTree.node ε t s) hk
      · have hHpos : 1 ≤ H := Nat.one_le_iff_ne_zero.mpr hH0
        by_cases hkt : k ≤ 2 * t.numNodes + 1
        · -- Case A: `k` is in the first child subtree.
          have hk1 : 1 ≤ k := by
            by_contra hk0
            have hk0' : k = 0 := by omega
            subst hk0'
            rw [getD_contourHeights_zero] at hH
            omega
          have hk_t : k - 1 ≤ 2 * t.numNodes := by omega
          have hH_t : H - 1 ≤ (contourHeights t 0).getD (k - 1) 0 := by
            have h := getD_contourHeights_node_t ε t s (i := k) hk1 hkt
            rw [h] at hH
            omega
          obtain ⟨l', R, k₀', hT', hlen', hk₀'1, hk₀'2, hk₀'3, hrel', hmax'⟩ :=
            iht (k := k - 1) (H := H - 1) hk_t hH_t
          let b : SpineStep := { before := .nil, incr := ε, after := s }
          refine ⟨b :: l', R, k₀' + 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · dsimp only [b]
            simp only [assemble]
            change BinaryTree.node ε (assemble l' R) s = BinaryTree.node ε t s
            rw [hT']
          · simp only [List.length_cons, hlen']
            omega
          · omega
          · omega
          · simp only [BinaryTree.numNodes]
            omega
          · intro j hj
            constructor
            · have h1 := getD_contourHeights_node_t ε t s (i := k₀' + 1 + j)
                (by omega) (by omega)
              have e1 : k₀' + 1 + j - 1 = k₀' + j := by omega
              rw [e1] at h1
              have h2 := (hrel' j (by omega)).1
              rw [show k₀' + 1 + j = k₀' + 1 + j by rfl]
              rw [h1, h2]
              omega
            · have h1 := getD_contourLabels_node_t ε t s (k := k₀' + 1 + j)
                (by omega) (by omega)
              have e1 : k₀' + 1 + j - 1 = k₀' + j := by omega
              rw [e1] at h1
              have h2 := (hrel' j (by omega)).2
              have h3 := getD_contourLabels_node_t ε t s (k := k₀' + 1)
                (by omega) (by omega)
              have e3 : k₀' + 1 - 1 = k₀' := by omega
              rw [e3] at h3
              rw [h1, h3, h2]
              ring
          · intro r hr hbetween
            have hr1 : 1 ≤ r := by
              by_contra hr0
              have hr0' : r = 0 := by omega
              subst hr0'
              have h := hbetween 0 (by simp) (by simp)
              rw [getD_contourHeights_zero] at h
              omega
            have hrt : r ≤ 2 * t.numNodes + 1 := by
              by_contra hgt
              have hge : 2 * t.numNodes + 2 ≤ r := by omega
              have h2 := getD_contourHeights_node_s ε t s
                (i := 2 * t.numNodes + 2) (by omega)
              have e2 : 2 * t.numNodes + 2 - (2 * t.numNodes + 2) = 0 := by omega
              rw [e2, getD_contourHeights_zero] at h2
              have hle : min r k ≤ 2 * t.numNodes + 2 := by omega
              have hge2 : 2 * t.numNodes + 2 ≤ max r k := by omega
              have h := hbetween (2 * t.numNodes + 2) hle hge2
              rw [h2] at h
              omega
            have hres := hmax' (r - 1) (by omega)
            have hres' : k₀' ≤ r - 1 ∧ r - 1 ≤ k₀' + 2 * R.numNodes := by
              apply hres
              intro p' hp'1 hp'2
              have hp_le : p' + 1 ≤ 2 * t.numNodes + 1 := by omega
              have hmin : min r k = min (r - 1) (k - 1) + 1 := by omega
              have hmax : max r k = max (r - 1) (k - 1) + 1 := by omega
              have hbf1 : min r k ≤ p' + 1 := by omega
              have hbf2 : p' + 1 ≤ max r k := by omega
              have hh := hbetween (p' + 1) hbf1 hbf2
              have h1 := getD_contourHeights_node_t ε t s (i := p' + 1)
                (by omega) hp_le
              have e1 : p' + 1 - 1 = p' := by omega
              rw [e1] at h1
              rw [h1] at hh
              omega
            constructor <;> omega
        · -- Case B: `k` is in the remaining-child subtree.
          have hkb : 2 * t.numNodes + 2 ≤ k := by omega
          have hk_s : k - (2 * t.numNodes + 2) ≤ 2 * s.numNodes := by
            simp only [BinaryTree.numNodes] at hk
            omega
          have hH_s : H ≤ (contourHeights s 0).getD (k - (2 * t.numNodes + 2)) 0 := by
            have h := getD_contourHeights_node_s ε t s (i := k) hkb
            rw [h] at hH
            exact hH
          obtain ⟨l', R, k₀', hT', hlen', hk₀'1, hk₀'2, hk₀'3, hrel', hmax'⟩ :=
            ihs (k := k - (2 * t.numNodes + 2)) (H := H) hk_s hH_s
          cases l' with
          | nil =>
              simp only [List.length_nil] at hlen'
              omega
          | cons a l'' =>
              let b : SpineStep :=
                { before := BinaryTree.node ε t a.before, incr := a.incr, after := a.after }
              refine ⟨b :: l'', R, k₀' + (2 * t.numNodes + 2),
                ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · simp only [assemble]
                change BinaryTree.node ε t
                    (join a.before (.node a.incr (assemble l'' R) a.after)) =
                  BinaryTree.node ε t s
                rw [show join a.before (.node a.incr (assemble l'' R) a.after) = s by
                  simpa only [assemble] using hT']
              · simp only [List.length_cons] at hlen' ⊢
                omega
              · omega
              · omega
              · simp only [BinaryTree.numNodes]
                omega
              · intro j hj
                have hkj : k₀' + j ≤ 2 * s.numNodes := by omega
                constructor
                · have h1 := getD_contourHeights_node_s ε t s
                    (i := (2 * t.numNodes + 2) + (k₀' + j)) (by omega)
                  have e1 : (2 * t.numNodes + 2) + (k₀' + j) -
                      (2 * t.numNodes + 2) = k₀' + j := by omega
                  rw [e1] at h1
                  have h2 := (hrel' j (by omega)).1
                  rw [show k₀' + (2 * t.numNodes + 2) + j =
                      (2 * t.numNodes + 2) + (k₀' + j) by omega]
                  rw [h1, h2]
                · have h1 := getD_contourLabels_node_s ε t s
                    (k := (2 * t.numNodes + 2) + (k₀' + j)) (by omega)
                  have e1 : (2 * t.numNodes + 2) + (k₀' + j) -
                      (2 * t.numNodes + 2) = k₀' + j := by omega
                  rw [e1] at h1
                  have h2 := (hrel' j (by omega)).2
                  have h3 := getD_contourLabels_node_s ε t s
                    (k := (2 * t.numNodes + 2) + k₀') (by omega)
                  have e3 : (2 * t.numNodes + 2) + k₀' -
                      (2 * t.numNodes + 2) = k₀' := by omega
                  rw [e3] at h3
                  rw [show k₀' + (2 * t.numNodes + 2) + j =
                      (2 * t.numNodes + 2) + (k₀' + j) by omega]
                  rw [show k₀' + (2 * t.numNodes + 2) =
                      (2 * t.numNodes + 2) + k₀' by omega]
                  rw [h1, h3, h2]
              · intro r hr hbetween
                have hr_ge : 2 * t.numNodes + 2 ≤ r := by
                  by_contra hlt
                  have hle : r ≤ 2 * t.numNodes + 1 := by omega
                  have hmin : min r k = r := min_eq_left (by omega)
                  have hmax : max r k = k := max_eq_right (by omega)
                  have h := hbetween (2 * t.numNodes + 2) (by omega) (by omega)
                  have h2 := getD_contourHeights_node_s ε t s
                    (i := 2 * t.numNodes + 2) (by omega)
                  have e2 : 2 * t.numNodes + 2 - (2 * t.numNodes + 2) = 0 := by omega
                  rw [e2, getD_contourHeights_zero] at h2
                  rw [h2] at h
                  omega
                have hr_s : r - (2 * t.numNodes + 2) ≤ 2 * s.numNodes := by
                  simp only [BinaryTree.numNodes] at hr
                  omega
                have hres := hmax' (r - (2 * t.numNodes + 2)) hr_s
                have hres' : k₀' ≤ r - (2 * t.numNodes + 2) ∧
                    r - (2 * t.numNodes + 2) ≤ k₀' + 2 * R.numNodes := by
                  apply hres
                  intro p' hp'1 hp'2
                  have hmin : min r k =
                      (2 * t.numNodes + 2) +
                        min (r - (2 * t.numNodes + 2)) (k - (2 * t.numNodes + 2)) := by
                    omega
                  have hmax : max r k =
                      (2 * t.numNodes + 2) +
                        max (r - (2 * t.numNodes + 2)) (k - (2 * t.numNodes + 2)) := by
                    omega
                  have hle : min r k ≤ (2 * t.numNodes + 2) + p' := by omega
                  have hge : (2 * t.numNodes + 2) + p' ≤ max r k := by omega
                  have h := hbetween ((2 * t.numNodes + 2) + p') hle hge
                  have h1 := getD_contourHeights_node_s ε t s
                    (i := (2 * t.numNodes + 2) + p') (by omega)
                  have e1 : (2 * t.numNodes + 2) + p' -
                      (2 * t.numNodes + 2) = p' := by omega
                  rw [e1] at h1
                  rw [h1] at h
                  exact h
                constructor <;> omega

/-! ### Near-zero vertices and up-steps -/

/-- The predicate of a vertex with label below `q`, least ancestral label in `(-q, 0]`. -/
private abbrev nearZeroP (q : ℕ) : ℤ → ℤ → Prop :=
  fun y m => -(q : ℤ) < m ∧ m ≤ 0 ∧ y < (q : ℤ)

/-- The step condition for the up-step from `j` to `j + 1` of the contour. -/
private def stepGood (q : ℕ) (R : IncrementTree) (x m : ℤ) (j : ℕ) : Prop :=
  (contourHeights R 0).getD (j + 1) 0 = (contourHeights R 0).getD j 0 + 1 ∧
    (contourLabels R 0).getD (j + 1) 0 + x < (q : ℤ) ∧
    -(q : ℤ) < m ∧
    ∀ i ≤ j + 1,
      (∀ r, i ≤ r → r ≤ j + 1 →
        (contourHeights R 0).getD i 0 ≤ (contourHeights R 0).getD r 0) →
      -(q : ℤ) < (contourLabels R 0).getD i 0 + x

/-- A good step in the first child subtree gives a good step at the corresponding corner. -/
private theorem stepGood_node_left (q : ℕ) (ε : SignType) (t s : IncrementTree) (x m : ℤ)
    {j : ℕ} (hj : j < 2 * t.numNodes)
    (hgood : stepGood q t (x + (ε : ℤ)) (min m x) j) :
    stepGood q (BinaryTree.node ε t s) x m (1 + j) := by
  rcases hgood with ⟨hup, hlab, hm, hanc⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 := getD_contourHeights_node_t ε t s (i := 1 + j + 1) (by omega) (by omega)
    have h2 := getD_contourHeights_node_t ε t s (i := 1 + j) (by omega) (by omega)
    have e1 : 1 + j + 1 - 1 = j + 1 := by omega
    have e2 : 1 + j - 1 = j := by omega
    rw [h1, e1, h2, e2, hup]
  · have h1 := getD_contourLabels_node_t ε t s (k := 1 + j + 1) (by omega) (by omega)
    have e1 : 1 + j + 1 - 1 = j + 1 := by omega
    rw [h1, e1]
    linarith [hlab]
  · exact lt_of_lt_of_le hm (min_le_left m x)
  · intro i hi hancR
    by_cases hi0 : i = 0
    · subst hi0
      simpa only [getD_contourLabels_zero, zero_add] using
        (lt_of_lt_of_le hm (min_le_right m x))
    · have hi1 : 1 ≤ i := by omega
      let i' := i - 1
      have hi_eq : i = 1 + i' := by omega
      have hi'_le : i' ≤ j + 1 := by omega
      have hanc' : ∀ r', i' ≤ r' → r' ≤ j + 1 →
          (contourHeights t 0).getD i' 0 ≤ (contourHeights t 0).getD r' 0 := by
        intro r' hr1' hr2'
        have hr1 : i ≤ 1 + r' := by omega
        have hr2 : 1 + r' ≤ 1 + j + 1 := by omega
        have hh := hancR (1 + r') hr1 hr2
        have h1 := getD_contourHeights_node_t ε t s (i := 1 + i') (by omega) (by omega)
        have h2 := getD_contourHeights_node_t ε t s (i := 1 + r') (by omega) (by omega)
        have e1 : 1 + i' - 1 = i' := by omega
        have e2 : 1 + r' - 1 = r' := by omega
        rw [hi_eq, h1, e1, h2, e2] at hh
        omega
      have hres := hanc i' hi'_le hanc'
      have h1 := getD_contourLabels_node_t ε t s (k := 1 + i') (by omega) (by omega)
      have e1 : 1 + i' - 1 = i' := by omega
      rw [hi_eq, h1, e1]
      linarith [hres]

/-- A good step in the remaining-child subtree gives a good step at the corresponding corner. -/
private theorem stepGood_node_right (q : ℕ) (ε : SignType) (t s : IncrementTree) (x m : ℤ)
    {j : ℕ}
    (hgood : stepGood q s x m j) :
    stepGood q (BinaryTree.node ε t s) x m (2 * t.numNodes + 2 + j) := by
  rcases hgood with ⟨hup, hlab, hm, hanc⟩
  have hx : -(q : ℤ) < x := by
    have h0 := hanc 0 (Nat.zero_le (j + 1)) (by
      intro r _ _
      rw [getD_contourHeights_zero]
      exact Nat.zero_le _)
    simpa only [getD_contourLabels_zero, zero_add] using h0
  set c : ℕ := 2 * t.numNodes + 2 with hc
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 := getD_contourHeights_node_s ε t s (i := c + j + 1) (by omega)
    have h2 := getD_contourHeights_node_s ε t s (i := c + j) (by omega)
    have e1 : c + j + 1 - (2 * t.numNodes + 2) = j + 1 := by omega
    have e2 : c + j - (2 * t.numNodes + 2) = j := by omega
    rw [h1, e1, h2, e2, hup]
  · have h1 := getD_contourLabels_node_s ε t s (k := c + j + 1) (by omega)
    have e1 : c + j + 1 - (2 * t.numNodes + 2) = j + 1 := by omega
    rw [h1, e1]
    exact hlab
  · exact hm
  · intro i hi hancR
    by_cases hci : c ≤ i
    · let i' := i - c
      have hi_eq : i = c + i' := by omega
      have hi'_le : i' ≤ j + 1 := by omega
      have hanc' : ∀ r', i' ≤ r' → r' ≤ j + 1 →
          (contourHeights s 0).getD i' 0 ≤ (contourHeights s 0).getD r' 0 := by
        intro r' hr1' hr2'
        have hr1 : i ≤ c + r' := by omega
        have hr2 : c + r' ≤ c + j + 1 := by omega
        have hh := hancR (c + r') hr1 hr2
        have h1 := getD_contourHeights_node_s ε t s (i := c + i') (by omega)
        have h2 := getD_contourHeights_node_s ε t s (i := c + r') (by omega)
        have e1 : c + i' - (2 * t.numNodes + 2) = i' := by omega
        have e2 : c + r' - (2 * t.numNodes + 2) = r' := by omega
        rw [hi_eq, h1, e1, h2, e2] at hh
        exact hh
      have hres := hanc i' hi'_le hanc'
      have h1 := getD_contourLabels_node_s ε t s (k := c + i') (by omega)
      have e1 : c + i' - (2 * t.numNodes + 2) = i' := by omega
      rw [hi_eq, h1, e1]
      exact hres
    · have hi_lt : i ≤ 2 * t.numNodes + 1 := by omega
      by_cases hi0 : i = 0
      · subst hi0
        simpa only [getD_contourLabels_zero, zero_add] using hx
      · exfalso
        have hi1 : 1 ≤ i := by omega
        have hle := hancR c (by omega) (by omega)
        have hc0 : (contourHeights (BinaryTree.node ε t s) 0).getD c 0 = 0 := by
          rw [getD_contourHeights_node_s ε t s (i := c) (by omega)]
          have e : c - (2 * t.numNodes + 2) = 0 := by omega
          rw [e, getD_contourHeights_zero]
        have hHi : (contourHeights (BinaryTree.node ε t s) 0).getD i 0 =
            (contourHeights t 0).getD (i - 1) 0 + 1 :=
          getD_contourHeights_node_t ε t s hi1 hi_lt
        rw [hc0] at hle
        rw [hHi] at hle
        omega

/-- A root label satisfying the near-zero condition gives a good first step. -/
private theorem stepGood_node_zero (q : ℕ) (ε : SignType) (t s : IncrementTree) (x m : ℤ)
    (hP : -(q : ℤ) < min (min m x) (x + (ε : ℤ)) ∧
      min (min m x) (x + (ε : ℤ)) ≤ 0 ∧
      x + (ε : ℤ) < (q : ℤ)) :
    stepGood q (BinaryTree.node ε t s) x m 0 := by
  rcases hP with ⟨hmin, _, hlabq⟩
  have hm : -(q : ℤ) < m :=
    lt_of_lt_of_le (lt_of_lt_of_le hmin (min_le_left _ _)) (min_le_left _ _)
  have hx : -(q : ℤ) < x :=
    lt_of_lt_of_le (lt_of_lt_of_le hmin (min_le_left _ _)) (min_le_right _ _)
  have hxε : -(q : ℤ) < x + (ε : ℤ) := lt_of_lt_of_le hmin (min_le_right _ _)
  refine ⟨?_, ?_, hm, ?_⟩
  · rw [zero_add, getD_contourHeights_zero]
    have h1 := getD_contourHeights_node_t ε t s (i := 1) (by omega) (by omega)
    have e : (1 : ℕ) - 1 = 0 := rfl
    rw [h1, e, getD_contourHeights_zero t]
  · rw [zero_add]
    have h1 := getD_contourLabels_node_t ε t s (k := 1) (by omega) (by omega)
    have e : (1 : ℕ) - 1 = 0 := rfl
    rw [h1, e, getD_contourLabels_zero t]
    linarith [hlabq]
  · intro i hi
    have hi' : i = 0 ∨ i = 1 := by omega
    rcases hi' with rfl | rfl
    · intro _
      simpa only [getD_contourLabels_zero, zero_add] using hx
    · intro _
      have h1 := getD_contourLabels_node_t ε t s (k := 1) (by omega) (by omega)
      have e : (1 : ℕ) - 1 = 0 := rfl
      rw [h1, e, getD_contourLabels_zero t]
      simp only [zero_add]
      linarith [hxε]

open scoped Classical in
/-- The inductive bound on `countLine` by the number of good steps. -/
private theorem countLine_le_card_stepGood (q : ℕ) (R : IncrementTree) :
    ∀ (x m : ℤ),
      countLine (nearZeroP q) R x m ≤
        (if nearZeroP q x (min m x) then 1 else 0) +
          ((Finset.range (2 * R.numNodes)).filter (stepGood q R x m)).card := by
  induction R with
  | nil =>
      intro x m
      simp [countLine, nearZeroP]
  | node ε t s iht ihs =>
      intro x m
      have hcount : countLine (nearZeroP q) (BinaryTree.node ε t s) x m =
          countLine (nearZeroP q) t (x + (ε : ℤ)) (min m x) +
            countLine (nearZeroP q) s x m := rfl
      have ht := iht (x + (ε : ℤ)) (min m x)
      have hs := ihs x m
      rw [hcount]
      let A := (Finset.range (2 * t.numNodes)).filter
        (stepGood q t (x + (ε : ℤ)) (min m x))
      let B := (Finset.range (2 * s.numNodes)).filter (stepGood q s x m)
      let C := (Finset.range (2 * (BinaryTree.node ε t s).numNodes)).filter
        (stepGood q (BinaryTree.node ε t s) x m)
      let fA : ℕ → ℕ := fun j => 1 + j
      let fB : ℕ → ℕ := fun j => 2 * t.numNodes + 2 + j
      have hA_sub : A.image fA ⊆ C := by
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
        rcases Finset.mem_filter.mp hj with ⟨hjrange, hjgood⟩
        rw [Finset.mem_range] at hjrange
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_range.mpr ?_, ?_⟩
        · dsimp only [fA]
          simp only [BinaryTree.numNodes]
          omega
        · exact stepGood_node_left q ε t s x m hjrange hjgood
      have hB_sub : B.image fB ⊆ C := by
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
        rcases Finset.mem_filter.mp hj with ⟨hjrange, hjgood⟩
        rw [Finset.mem_range] at hjrange
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_range.mpr ?_, ?_⟩
        · dsimp only [fB]
          simp only [BinaryTree.numNodes]
          omega
        · exact stepGood_node_right q ε t s x m hjgood
      have hAB : Disjoint (A.image fA) (B.image fB) := by
        rw [Finset.disjoint_left]
        intro k hkA hkB
        rcases Finset.mem_image.mp hkA with ⟨j, hj, rfl⟩
        rcases Finset.mem_image.mp hkB with ⟨j', hj', hk⟩
        have hjlt : j < 2 * t.numNodes :=
          Finset.mem_range.mp (Finset.mem_filter.mp hj).1
        dsimp only [fA, fB] at hk
        omega
      have hA_card : (A.image fA).card = A.card := by
        apply Finset.card_image_of_injective A
        intro a b h
        simp only [fA] at h
        omega
      have hB_card : (B.image fB).card = B.card := by
        apply Finset.card_image_of_injective B
        intro a b h
        simp only [fB] at h
        omega
      have hineq : (if nearZeroP q (x + (ε : ℤ)) (min (min m x) (x + (ε : ℤ)))
            then 1 else 0) + A.card + B.card ≤ C.card := by
        have hsub : A.image fA ∪ B.image fB ⊆ C := by
          intro k hk
          rcases Finset.mem_union.mp hk with hkA | hkB
          · exact hA_sub hkA
          · exact hB_sub hkB
        have hbase : A.card + B.card ≤ C.card := by
          have hcard_le : (A.image fA ∪ B.image fB).card ≤ C.card :=
            Finset.card_le_card hsub
          rw [Finset.card_union_of_disjoint hAB, hA_card, hB_card] at hcard_le
          exact hcard_le
        by_cases hP : nearZeroP q (x + (ε : ℤ)) (min (min m x) (x + (ε : ℤ)))
        · rw [ite_eq_left hP]
          have h0C : (0 : ℕ) ∈ C := by
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_range.mpr ?_, ?_⟩
            · simp only [BinaryTree.numNodes]
              omega
            · exact stepGood_node_zero q ε t s x m hP
          have h0A : (0 : ℕ) ∉ A.image fA := by
            intro hk
            rcases Finset.mem_image.mp hk with ⟨j, _, hEq⟩
            dsimp only [fA] at hEq
            omega
          have h0B : (0 : ℕ) ∉ B.image fB := by
            intro hk
            rcases Finset.mem_image.mp hk with ⟨j, _, hEq⟩
            dsimp only [fB] at hEq
            omega
          have hsub' : insert 0 (A.image fA ∪ B.image fB) ⊆ C := by
            intro k hk
            rcases Finset.mem_insert.mp hk with rfl | hk
            · exact h0C
            · rcases Finset.mem_union.mp hk with hkA | hkB
              · exact hA_sub hkA
              · exact hB_sub hkB
          have hcard_le : (insert 0 (A.image fA ∪ B.image fB)).card ≤ C.card :=
            Finset.card_le_card hsub'
          have h0not : (0 : ℕ) ∉ A.image fA ∪ B.image fB := by
            intro hmem
            rcases Finset.mem_union.mp hmem with hmemA | hmemB
            · exact h0A hmemA
            · exact h0B hmemB
          rw [Finset.card_insert_of_notMem h0not, Finset.card_union_of_disjoint hAB,
            hA_card, hB_card] at hcard_le
          omega
        · rw [ite_eq_right hP]
          omega
      calc
        countLine (nearZeroP q) t (x + (ε : ℤ)) (min m x) +
            countLine (nearZeroP q) s x m
            ≤ ((if nearZeroP q (x + (ε : ℤ)) (min (min m x) (x + (ε : ℤ)))
                  then 1 else 0) + A.card) +
                ((if nearZeroP q x (min m x) then 1 else 0) + B.card) :=
              add_le_add ht hs
        _ = (if nearZeroP q x (min m x) then 1 else 0) +
              ((if nearZeroP q (x + (ε : ℤ)) (min (min m x) (x + (ε : ℤ)))
                  then 1 else 0) + A.card + B.card) := by omega
        _ ≤ (if nearZeroP q x (min m x) then 1 else 0) + C.card := by
              omega

open scoped Classical in
/-- The vertices counted by `nearZeroCount` are first visited by up-steps of the contour, after
which the label is less than `q` and the labels of the ancestors are more than `-q`. -/
theorem nearZeroCount_le_card (R : IncrementTree) {q x : ℕ} (hx : 1 ≤ x) :
    R.nearZeroCount q x ≤
      ((Finset.range (2 * R.numNodes)).filter fun j =>
        (R.contourHeights 0).getD (j + 1) 0 = (R.contourHeights 0).getD j 0 + 1 ∧
        (R.contourLabels 0).getD (j + 1) 0 + x < q ∧
        ∀ i ≤ j + 1,
          (∀ r, i ≤ r → r ≤ j + 1 →
            (R.contourHeights 0).getD i 0 ≤ (R.contourHeights 0).getD r 0) →
          -(q : ℤ) < (R.contourLabels 0).getD i 0 + x).card := by
  have hx' : (1 : ℤ) ≤ (x : ℤ) := by exact_mod_cast hx
  have hqx : -(q : ℤ) < (x : ℤ) := by
    have hq : (0 : ℤ) ≤ (q : ℤ) := Nat.cast_nonneg q
    omega
  have hmin : min (x : ℤ) (x : ℤ) = (x : ℤ) := min_self _
  have hPfalse : ¬ nearZeroP q (x : ℤ) (min (x : ℤ) (x : ℤ)) := by
    rintro ⟨_, hle0, _⟩
    rw [hmin] at hle0
    omega
  have hmain := countLine_le_card_stepGood q R (x : ℤ) (x : ℤ)
  have hif : (if nearZeroP q (x : ℤ) (min (x : ℤ) (x : ℤ)) then 1 else 0) = 0 := by
    exact ite_eq_right hPfalse
  rw [hif, zero_add] at hmain
  have hfilter :
      (Finset.range (2 * R.numNodes)).filter (stepGood q R (x : ℤ) (x : ℤ)) =
        (Finset.range (2 * R.numNodes)).filter fun j =>
          (contourHeights R 0).getD (j + 1) 0 = (contourHeights R 0).getD j 0 + 1 ∧
          (contourLabels R 0).getD (j + 1) 0 + (x : ℤ) < (q : ℤ) ∧
          ∀ i ≤ j + 1,
            (∀ r, i ≤ r → r ≤ j + 1 →
              (contourHeights R 0).getD i 0 ≤ (contourHeights R 0).getD r 0) →
            -(q : ℤ) < (contourLabels R 0).getD i 0 + (x : ℤ) := by
    apply Finset.filter_congr
    intro j _
    simp only [stepGood, hqx, true_and]
  rw [← hfilter]
  exact hmain

end BrownianMap.IncrementTree

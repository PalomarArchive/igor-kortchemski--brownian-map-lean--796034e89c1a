/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Quadrangulations.CompositeSlice
public import BrownianMap.Quadrangulations.SameContour
public import BrownianMap.Quadrangulations.CornerTable

/-!
# Chains of blocks and their traversal

We define a chain of blocks in a tree with increments, show that grafting a chain of blocks and one
more block gives a chain of blocks, and show that a long chain of confluent gates has the traversal
property from both sides.
-/

@[expose] public section

namespace BrownianMap

namespace IncrementTree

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

private theorem getD_contourHeights_zero (T : IncrementTree) :
    (T.contourHeights 0).getD 0 0 = 0 := by
  cases T <;> simp [contourHeights]

private theorem getD_contourHeights_last (T : IncrementTree) :
    (T.contourHeights 0).getD (2 * T.numNodes) 0 = 0 :=
  (isDistanceTable T).height_last

private theorem getD_contourLabels_last (T : IncrementTree) :
    (T.contourLabels 0).getD (2 * T.numNodes) 0 = 0 := by
  induction T with
  | nil => simp [contourLabels]
  | node ε t s _ ihs =>
      change (0 :: (contourLabels t (0 + (ε : ℤ)) ++ contourLabels s 0)).getD
        (2 * (t.numNodes + s.numNodes + 1)) 0 = 0
      have hpos : 2 * (t.numNodes + s.numNodes + 1) =
          (2 * (t.numNodes + s.numNodes + 1) - 1) + 1 := by omega
      rw [hpos, List.getD_cons_succ]
      have hlenA : (contourLabels t (0 + (ε : ℤ))).length = 2 * t.numNodes + 1 :=
        length_contourLabels t (0 + (ε : ℤ))
      have hle : (contourLabels t (0 + (ε : ℤ))).length ≤
          2 * (t.numNodes + s.numNodes + 1) - 1 := by
        rw [hlenA]; omega
      rw [List.getD_append_right _ _ _ _ hle]
      have hidx2 : 2 * (t.numNodes + s.numNodes + 1) - 1 -
          (contourLabels t (0 + (ε : ℤ))).length = 2 * s.numNodes := by
        rw [hlenA]; omega
      rw [hidx2]
      exact ihs

private theorem contourHeights_node_nil (S : IncrementTree) :
    contourHeights (BinaryTree.node (0 : SignType) S .nil) 0 =
      0 :: ((S.contourHeights 0).map (· + 1) ++ [0]) := by
  change 0 :: (S.contourHeights (0 + 1) ++ [0]) =
    0 :: ((S.contourHeights 0).map (· + 1) ++ [0])
  rw [contourHeights_add S 0 1]

private theorem contourLabels_node_nil (S : IncrementTree) :
    contourLabels (BinaryTree.node (0 : SignType) S .nil) 0 =
      0 :: ((S.contourLabels 0) ++ [0]) := by
  change 0 :: (S.contourLabels (0 + ((0 : SignType) : ℤ)) ++ [0]) =
    0 :: (S.contourLabels 0 ++ [0])
  simp

private theorem getD_contourHeights_node_nil_succ (S : IncrementTree) {i : ℕ}
    (hi : 1 ≤ i) (hi' : i ≤ 2 * S.numNodes + 1) :
    (contourHeights (BinaryTree.node (0 : SignType) S .nil) 0).getD i 0 =
      (S.contourHeights 0).getD (i - 1) 0 + 1 := by
  rw [contourHeights_node_nil]
  have hi_eq : i = (i - 1) + 1 := by omega
  conv_lhs => rw [hi_eq]
  rw [List.getD_cons_succ]
  have hlen : ((S.contourHeights 0).map (· + 1)).length = 2 * S.numNodes + 1 := by
    rw [List.length_map, length_contourHeights]
  have hlt : i - 1 < ((S.contourHeights 0).map (· + 1)).length := by omega
  rw [List.getD_append _ _ _ _ hlt]
  have hlt' : i - 1 < (S.contourHeights 0).length := by
    rw [length_contourHeights]; omega
  rw [List.getD_eq_getElem (l := (S.contourHeights 0).map (· + 1)) (d := 0) (n := i - 1) hlt]
  rw [List.getD_eq_getElem (l := S.contourHeights 0) (d := 0) (n := i - 1) hlt']
  simp

private theorem getD_contourLabels_node_nil_succ (S : IncrementTree) {i : ℕ}
    (hi : 1 ≤ i) (hi' : i ≤ 2 * S.numNodes + 1) :
    (contourLabels (BinaryTree.node (0 : SignType) S .nil) 0).getD i 0 =
      (S.contourLabels 0).getD (i - 1) 0 := by
  rw [contourLabels_node_nil]
  have hi_eq : i = (i - 1) + 1 := by omega
  conv_lhs => rw [hi_eq]
  rw [List.getD_cons_succ]
  have hlen : (S.contourLabels 0).length = 2 * S.numNodes + 1 := length_contourLabels S 0
  have hlt : i - 1 < (S.contourLabels 0).length := by omega
  rw [List.getD_append _ _ _ _ hlt]

private theorem getD_contourHeights_graft_of_le (T J : IncrementTree) {p i : ℕ}
    (hp : p ≤ 2 * T.numNodes) (hi : i ≤ p)
    (hiN : i ≤ 2 * (T.numNodes + J.numNodes)) :
    ((graft T p J).contourHeights 0).getD i 0 = (T.contourHeights 0).getD i 0 := by
  rw [getD_contourHeights_graft T J hp hiN]
  by_cases hlt : i < p
  · rw [ite_eq_left hlt]
  · have hip : i = p := by omega
    rw [hip]
    rw [ite_eq_right (by omega : ¬ p < p),
      ite_eq_left (by omega : p ≤ p + 2 * J.numNodes),
      Nat.sub_self, getD_contourHeights_zero, add_zero]

private theorem getD_contourLabels_graft_of_le (T J : IncrementTree) {p i : ℕ}
    (hp : p ≤ 2 * T.numNodes) (hi : i ≤ p)
    (hiN : i ≤ 2 * (T.numNodes + J.numNodes)) :
    ((graft T p J).contourLabels 0).getD i 0 = (T.contourLabels 0).getD i 0 := by
  rw [getD_contourLabels_graft T J hp hiN]
  by_cases hlt : i < p
  · rw [ite_eq_left hlt]
  · have hip : i = p := by omega
    rw [hip]
    rw [ite_eq_right (by omega : ¬ p < p),
      ite_eq_left (by omega : p ≤ p + 2 * J.numNodes),
      Nat.sub_self, getD_contourLabels_zero, add_zero]

private theorem isLabelledContour_vertexLabel (T : IncrementTree) :
    IsLabelledContour (cornerVertex T.plane) (2 * T.numNodes) T.vertexLabel := by
  have hsize : 2 * (T.plane.size - 1) = 2 * T.numNodes := by
    rw [size_plane]
    omega
  rw [← hsize]
  exact isLabelledContour_cornerVertex T.plane fun u i h => by
    simpa only [vertexLabel] using abs_labelAt_sub_le T 0 u i h

private theorem cornerVertex_eq_iff_block_le {T J : IncrementTree} {a q q' : ℕ}
    (hcontH : ∀ p ≤ 2 * J.numNodes,
      (T.contourHeights 0).getD (a + p) 0 =
        (T.contourHeights 0).getD a 0 + (J.contourHeights 0).getD p 0)
    (haM : a + 2 * J.numNodes ≤ 2 * T.numNodes)
    (hle : q ≤ q') (hq' : q' ≤ 2 * J.numNodes) :
    (cornerVertex J.plane q = cornerVertex J.plane q' ↔
      cornerVertex T.plane (a + q) = cornerVertex T.plane (a + q')) := by
  rw [cornerVertex_eq_iff J hle hq', cornerVertex_eq_iff T (by omega) (by omega)]
  constructor
  · rintro ⟨heq, hmin⟩
    refine ⟨?_, ?_⟩
    · rw [hcontH q (by omega), hcontH q' hq']
      omega
    · intro k hk1 hk2
      let l := k - a
      have hlq : q ≤ l := by omega
      have hlq' : l ≤ q' := by omega
      have hl : l ≤ 2 * J.numNodes := le_trans hlq' hq'
      have hk_eq : k = a + l := by omega
      have h1 := hcontH q (by omega)
      have h2 := hcontH l hl
      have hminl := hmin l hlq hlq'
      rw [hk_eq, h1, h2]
      omega
  · rintro ⟨heq, hmin⟩
    refine ⟨?_, ?_⟩
    · have h1 := hcontH q (by omega)
      have h2 := hcontH q' hq'
      rw [h1, h2] at heq
      omega
    · intro l hlq hlq'
      have hl : l ≤ 2 * J.numNodes := le_trans hlq' hq'
      have h1 := hcontH q (by omega)
      have h2 := hcontH l hl
      have hminl := hmin (a + l) (by omega) (by omega)
      rw [h1, h2] at hminl
      omega

private theorem cornerVertex_eq_iff_block {T J : IncrementTree} {a q q' : ℕ}
    (hcontH : ∀ p ≤ 2 * J.numNodes,
      (T.contourHeights 0).getD (a + p) 0 =
        (T.contourHeights 0).getD a 0 + (J.contourHeights 0).getD p 0)
    (haM : a + 2 * J.numNodes ≤ 2 * T.numNodes)
    (hq : q ≤ 2 * J.numNodes) (hq' : q' ≤ 2 * J.numNodes) :
    (cornerVertex J.plane q = cornerVertex J.plane q' ↔
      cornerVertex T.plane (a + q) = cornerVertex T.plane (a + q')) := by
  rcases le_total q q' with hle | hle
  · exact cornerVertex_eq_iff_block_le hcontH haM hle hq'
  · have h := cornerVertex_eq_iff_block_le hcontH haM hle hq
    exact ⟨fun h1 => (h.mp h1.symm).symm, fun h2 => (h.mpr h2.symm).symm⟩

private theorem isGate_mono {V : Type*} {c : ℕ → V} {N : ℕ} {ℓ : V → ℤ}
    {μ A A' B B' m : ℕ} (h : IsGate c N ℓ μ A' B' m) (hA : A' ≤ A) (hB : B ≤ B') :
    IsGate c N ℓ μ A B m := by
  intro i' i hi'A hiB hiA hiB'
  exact h i' i (le_trans hA hi'A) (le_trans hiB hB) (le_trans hA hiA) (le_trans hiB' hB)

/-- The tree `T` is a **chain of `k` blocks** in `S`: its contour contains the contours of `k`
trees of `S`, one after the other, and all labels outside these parts, and at their ends, are
between `-x` and `x`. -/
def IsBlockChain (S : Set IncrementTree) (k x : ℕ) (T : IncrementTree) : Prop :=
  ∃ (J : Fin k → IncrementTree) (a : Fin k → ℕ),
    (∀ i, J i ∈ S) ∧
    (∀ i, a i + 2 * (J i).numNodes ≤ 2 * T.numNodes) ∧
    (∀ i j, i < j → a i + 2 * (J i).numNodes ≤ a j) ∧
    (∀ i, ∀ p ≤ 2 * (J i).numNodes,
      (T.contourHeights 0).getD (a i + p) 0 =
          (T.contourHeights 0).getD (a i) 0 + ((J i).contourHeights 0).getD p 0 ∧
        (T.contourLabels 0).getD (a i + p) 0 =
          (T.contourLabels 0).getD (a i) 0 + ((J i).contourLabels 0).getD p 0) ∧
    ∀ p ≤ 2 * T.numNodes,
      (∀ i, ¬ (a i < p ∧ p < a i + 2 * (J i).numNodes)) →
        |(T.contourLabels 0).getD p 0| ≤ x

/-- A tree of `S` is a chain of one block. -/
theorem isBlockChain_one {S : Set IncrementTree} {J : IncrementTree} (hJ : J ∈ S) :
    IsBlockChain S 1 0 J := by
  refine ⟨fun _ => J, fun _ => 0, fun _ => hJ, ?_, ?_, ?_, ?_⟩
  · intro i
    simp
  · intro i j hij
    exact absurd hij (by simp)
  · intro i p hp
    constructor
    · rw [Nat.zero_add, getD_contourHeights_zero, zero_add]
    · rw [Nat.zero_add, getD_contourLabels_zero, zero_add]
  · intro p hp hout
    have hnot : ¬ (0 < p ∧ p < 0 + 2 * J.numNodes) := by simpa using hout (0 : Fin 1)
    have hp0 : p = 0 ∨ p = 2 * J.numNodes := by omega
    rcases hp0 with rfl | rfl
    · rw [getD_contourLabels_zero, abs_zero]; omega
    · rw [getD_contourLabels_last, abs_zero]; omega

/-- **One more block.** Grafting a chain of blocks, then a block, on a tree with small labels
gives a chain of blocks. -/
theorem IsBlockChain.node_graft_graft {S : Set IncrementTree} {k x y p₁ p₂ : ℕ}
    {T₀ A J : IncrementTree} (hA : IsBlockChain S k x A) (hJ : J ∈ S)
    (hp : p₁ ≤ p₂) (hp₂ : p₂ ≤ 2 * T₀.numNodes)
    (hy : ∀ i, |(T₀.contourLabels 0).getD i 0| ≤ y) :
    IsBlockChain S (k + 1) (x + y)
      (.node 0 (graft (graft T₀ p₁ A) (p₂ + 2 * A.numNodes) J) .nil) := by
  rcases hA with ⟨JA, aA, hJA_mem, hJA_bound, hJA_order, hJA_cont, hJA_out⟩
  have hp1 : p₁ ≤ 2 * T₀.numNodes := le_trans hp hp₂
  set S₁ : IncrementTree := graft T₀ p₁ A
  set pos : ℕ := p₂ + 2 * A.numNodes
  have hpos_def : pos = p₂ + 2 * A.numNodes := rfl
  set S₂ : IncrementTree := graft S₁ pos J
  set T : IncrementTree := BinaryTree.node (0 : SignType) S₂ .nil
  have hS1num : S₁.numNodes = T₀.numNodes + A.numNodes := by
    rw [show S₁ = graft T₀ p₁ A from rfl, numNodes_graft]
  have hS2num : S₂.numNodes = S₁.numNodes + J.numNodes := by
    rw [show S₂ = graft S₁ pos J from rfl, numNodes_graft]
  have hTnum : T.numNodes = S₂.numNodes + 1 := by
    simp [T, BinaryTree.numNodes]
  have hpS1 : pos ≤ 2 * S₁.numNodes := by
    rw [hS1num]; simp [pos]; omega
  have hS1p_H : (S₁.contourHeights 0).getD p₁ 0 = (T₀.contourHeights 0).getD p₁ 0 :=
    getD_contourHeights_graft_of_le T₀ A hp1 le_rfl (by omega)
  have hS1p_L : (S₁.contourLabels 0).getD p₁ 0 = (T₀.contourLabels 0).getD p₁ 0 :=
    getD_contourLabels_graft_of_le T₀ A hp1 le_rfl (by omega)
  have hS1A_H : ∀ q ≤ 2 * A.numNodes,
      (S₁.contourHeights 0).getD (p₁ + q) 0 =
        (S₁.contourHeights 0).getD p₁ 0 + (A.contourHeights 0).getD q 0 := by
    intro q hq
    have hiN : p₁ + q ≤ 2 * (T₀.numNodes + A.numNodes) := by omega
    have h := getD_contourHeights_graft T₀ A hp1 (i := p₁ + q) hiN
    rw [ite_eq_right (by omega : ¬ p₁ + q < p₁),
      ite_eq_left (by omega : p₁ + q ≤ p₁ + 2 * A.numNodes),
      Nat.add_sub_cancel_left] at h
    rw [hS1p_H]
    simpa [S₁] using h
  have hS1A_L : ∀ q ≤ 2 * A.numNodes,
      (S₁.contourLabels 0).getD (p₁ + q) 0 =
        (S₁.contourLabels 0).getD p₁ 0 + (A.contourLabels 0).getD q 0 := by
    intro q hq
    have hiN : p₁ + q ≤ 2 * (T₀.numNodes + A.numNodes) := by omega
    have h := getD_contourLabels_graft T₀ A hp1 (i := p₁ + q) hiN
    rw [ite_eq_right (by omega : ¬ p₁ + q < p₁),
      ite_eq_left (by omega : p₁ + q ≤ p₁ + 2 * A.numNodes),
      Nat.add_sub_cancel_left] at h
    rw [hS1p_L]
    simpa [S₁] using h
  have hS1head_H : ∀ q ≤ p₁,
      (S₁.contourHeights 0).getD q 0 = (T₀.contourHeights 0).getD q 0 := by
    intro q hq
    exact getD_contourHeights_graft_of_le T₀ A hp1 hq (by omega)
  have hS1head_L : ∀ q ≤ p₁,
      (S₁.contourLabels 0).getD q 0 = (T₀.contourLabels 0).getD q 0 := by
    intro q hq
    exact getD_contourLabels_graft_of_le T₀ A hp1 hq (by omega)
  have hS1tail_H : ∀ q, p₁ + 2 * A.numNodes < q → q ≤ 2 * S₁.numNodes →
      (S₁.contourHeights 0).getD q 0 =
        (T₀.contourHeights 0).getD (q - 2 * A.numNodes) 0 := by
    intro q hlt hq
    have hiN : q ≤ 2 * (T₀.numNodes + A.numNodes) := by rw [hS1num] at hq; exact hq
    have h := getD_contourHeights_graft T₀ A hp1 (i := q) hiN
    rw [ite_eq_right (by omega : ¬ q < p₁),
      ite_eq_right (by omega : ¬ q ≤ p₁ + 2 * A.numNodes)] at h
    simpa [S₁] using h
  have hS1tail_L : ∀ q, p₁ + 2 * A.numNodes < q → q ≤ 2 * S₁.numNodes →
      (S₁.contourLabels 0).getD q 0 =
        (T₀.contourLabels 0).getD (q - 2 * A.numNodes) 0 := by
    intro q hlt hq
    have hiN : q ≤ 2 * (T₀.numNodes + A.numNodes) := by rw [hS1num] at hq; exact hq
    have h := getD_contourLabels_graft T₀ A hp1 (i := q) hiN
    rw [ite_eq_right (by omega : ¬ q < p₁),
      ite_eq_right (by omega : ¬ q ≤ p₁ + 2 * A.numNodes)] at h
    simpa [S₁] using h
  have hS2head_H : ∀ q ≤ pos,
      (S₂.contourHeights 0).getD q 0 = (S₁.contourHeights 0).getD q 0 := by
    intro q hq
    exact getD_contourHeights_graft_of_le S₁ J hpS1 hq (by omega)
  have hS2head_L : ∀ q ≤ pos,
      (S₂.contourLabels 0).getD q 0 = (S₁.contourLabels 0).getD q 0 := by
    intro q hq
    exact getD_contourLabels_graft_of_le S₁ J hpS1 hq (by omega)
  have hS2J_H : ∀ q ≤ 2 * J.numNodes,
      (S₂.contourHeights 0).getD (pos + q) 0 =
        (S₂.contourHeights 0).getD pos 0 + (J.contourHeights 0).getD q 0 := by
    intro q hq
    have hiN : pos + q ≤ 2 * (S₁.numNodes + J.numNodes) := by
      have := hpS1; omega
    have h := getD_contourHeights_graft S₁ J hpS1 (i := pos + q) hiN
    rw [ite_eq_right (by omega : ¬ pos + q < pos),
      ite_eq_left (by omega : pos + q ≤ pos + 2 * J.numNodes),
      Nat.add_sub_cancel_left] at h
    rw [h, hS2head_H pos le_rfl]
  have hS2J_L : ∀ q ≤ 2 * J.numNodes,
      (S₂.contourLabels 0).getD (pos + q) 0 =
        (S₂.contourLabels 0).getD pos 0 + (J.contourLabels 0).getD q 0 := by
    intro q hq
    have hiN : pos + q ≤ 2 * (S₁.numNodes + J.numNodes) := by
      have := hpS1; omega
    have h := getD_contourLabels_graft S₁ J hpS1 (i := pos + q) hiN
    rw [ite_eq_right (by omega : ¬ pos + q < pos),
      ite_eq_left (by omega : pos + q ≤ pos + 2 * J.numNodes),
      Nat.add_sub_cancel_left] at h
    rw [h, hS2head_L pos le_rfl]
  have hS2tail_H : ∀ q, pos + 2 * J.numNodes < q → q ≤ 2 * S₂.numNodes →
      (S₂.contourHeights 0).getD q 0 =
        (S₁.contourHeights 0).getD (q - 2 * J.numNodes) 0 := by
    intro q hlt hq
    have hiN : q ≤ 2 * (S₁.numNodes + J.numNodes) := by rw [hS2num] at hq; exact hq
    have h := getD_contourHeights_graft S₁ J hpS1 (i := q) hiN
    rw [ite_eq_right (by omega : ¬ q < pos),
      ite_eq_right (by omega : ¬ q ≤ pos + 2 * J.numNodes)] at h
    simpa [S₂] using h
  have hS2tail_L : ∀ q, pos + 2 * J.numNodes < q → q ≤ 2 * S₂.numNodes →
      (S₂.contourLabels 0).getD q 0 =
        (S₁.contourLabels 0).getD (q - 2 * J.numNodes) 0 := by
    intro q hlt hq
    have hiN : q ≤ 2 * (S₁.numNodes + J.numNodes) := by rw [hS2num] at hq; exact hq
    have h := getD_contourLabels_graft S₁ J hpS1 (i := q) hiN
    rw [ite_eq_right (by omega : ¬ q < pos),
      ite_eq_right (by omega : ¬ q ≤ pos + 2 * J.numNodes)] at h
    simpa [S₂] using h
  let J' : Fin (k + 1) → IncrementTree := Fin.lastCases J (fun i => JA i)
  let a' : Fin (k + 1) → ℕ :=
    Fin.lastCases (1 + pos) (fun i => 1 + p₁ + aA i)
  have hJ'last : J' (Fin.last k) = J := by dsimp only [J']; simp
  have ha'last : a' (Fin.last k) = 1 + pos := by dsimp only [a']; simp
  have hJ'cast : ∀ i : Fin k, J' i.castSucc = JA i := by
    intro i; dsimp only [J']; simp
  have ha'cast : ∀ i : Fin k, a' i.castSucc = 1 + p₁ + aA i := by
    intro i; dsimp only [a']; simp
  refine ⟨J', a', ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    induction i using Fin.lastCases with
    | last => rw [hJ'last]; exact hJ
    | cast i => rw [hJ'cast i]; exact hJA_mem i
  · intro i
    induction i using Fin.lastCases with
    | last =>
        rw [hJ'last, ha'last, hTnum, hS2num, hS1num, hpos_def]
        omega
    | cast i =>
        rw [hJ'cast i, ha'cast i, hTnum, hS2num, hS1num]
        have hb := hJA_bound i
        omega
  · intro i j hij
    induction j using Fin.lastCases with
    | last =>
        induction i using Fin.lastCases with
        | last => exact absurd hij (lt_irrefl _)
        | cast i =>
            rw [hJ'cast i, ha'cast i, ha'last, hpos_def]
            have hb := hJA_bound i
            omega
    | cast j =>
        induction i using Fin.lastCases with
        | last => exact absurd hij (not_lt_of_ge (Fin.le_last _))
        | cast i =>
            rw [hJ'cast i, ha'cast i, ha'cast j]
            have hlt : i < j := Fin.castSucc_lt_castSucc_iff.mp hij
            have ho := hJA_order i j hlt
            omega
  · intro i
    induction i using Fin.lastCases with
    | last =>
        intro q hq
        rw [hJ'last] at hq
        rw [hJ'last, ha'last]
        constructor
        · have h1 := getD_contourHeights_node_nil_succ S₂ (i := 1 + pos + q)
            (by omega) (by rw [hS2num, hS1num, hpos_def]; omega)
          rw [show 1 + pos + q - 1 = pos + q by omega] at h1
          have h2 := getD_contourHeights_node_nil_succ S₂ (i := 1 + pos)
            (by omega) (by rw [hS2num, hS1num, hpos_def]; omega)
          rw [show 1 + pos - 1 = pos by omega] at h2
          rw [h1, h2, hS2J_H q hq]
          omega
        · have h1 := getD_contourLabels_node_nil_succ S₂ (i := 1 + pos + q)
            (by omega) (by rw [hS2num, hS1num, hpos_def]; omega)
          rw [show 1 + pos + q - 1 = pos + q by omega] at h1
          have h2 := getD_contourLabels_node_nil_succ S₂ (i := 1 + pos)
            (by omega) (by rw [hS2num, hS1num, hpos_def]; omega)
          rw [show 1 + pos - 1 = pos by omega] at h2
          rw [h1, h2, hS2J_L q hq]
    | cast i =>
        intro q hq
        rw [hJ'cast i] at hq
        rw [hJ'cast i, ha'cast i]
        have hqA : aA i + q ≤ 2 * A.numNodes := by
          have hb := hJA_bound i
          omega
        have hpos_le : p₁ + (aA i + q) ≤ pos := by
          rw [hpos_def]; omega
        have hS1_le : p₁ + aA i + q ≤ 2 * S₁.numNodes := by
          rw [hS1num]; omega
        constructor
        · have h1 := getD_contourHeights_node_nil_succ S₂ (i := 1 + p₁ + aA i + q)
            (by omega) (by rw [hS2num, hS1num]; omega)
          rw [show 1 + p₁ + aA i + q - 1 = p₁ + (aA i + q) by omega] at h1
          have h2 := getD_contourHeights_node_nil_succ S₂ (i := 1 + p₁ + aA i)
            (by omega) (by rw [hS2num, hS1num]; omega)
          rw [show 1 + p₁ + aA i - 1 = p₁ + aA i by omega] at h2
          have ha := hS2head_H (p₁ + (aA i + q)) hpos_le
          have hb := hS2head_H (p₁ + aA i) (by rw [hpos_def]; omega)
          have hc := hS1A_H (aA i + q) hqA
          have hd := hS1A_H (aA i) (by omega)
          have he := (hJA_cont i q hq).1
          rw [h1, h2, ha, hb, hc, hd, he]
          omega
        · have h1 := getD_contourLabels_node_nil_succ S₂ (i := 1 + p₁ + aA i + q)
            (by omega) (by rw [hS2num, hS1num]; omega)
          rw [show 1 + p₁ + aA i + q - 1 = p₁ + (aA i + q) by omega] at h1
          have h2 := getD_contourLabels_node_nil_succ S₂ (i := 1 + p₁ + aA i)
            (by omega) (by rw [hS2num, hS1num]; omega)
          rw [show 1 + p₁ + aA i - 1 = p₁ + aA i by omega] at h2
          have ha := hS2head_L (p₁ + (aA i + q)) hpos_le
          have hb := hS2head_L (p₁ + aA i) (by rw [hpos_def]; omega)
          have hc := hS1A_L (aA i + q) hqA
          have hd := hS1A_L (aA i) (by omega)
          have he := (hJA_cont i q hq).2
          rw [h1, h2, ha, hb, hc, hd, he]
          omega
  · intro r hrT hout
    have houtA : ∀ i : Fin k,
        ¬ (1 + p₁ + aA i < r ∧ r < 1 + p₁ + aA i + 2 * (JA i).numNodes) := by
      intro i
      have h := hout i.castSucc
      rwa [hJ'cast i, ha'cast i] at h
    have houtJ : ¬ (1 + pos < r ∧ r < 1 + pos + 2 * J.numNodes) := by
      have h := hout (Fin.last k)
      rwa [hJ'last, ha'last] at h
    by_cases hrmid : 1 ≤ r ∧ r ≤ 2 * S₂.numNodes + 1
    · obtain ⟨hr1, hr2⟩ := hrmid
      let q := r - 1
      have hrq : r = 1 + q := by omega
      have hqS2 : q ≤ 2 * S₂.numNodes := by omega
      have qS1num : q ≤ 2 * S₁.numNodes + 2 * J.numNodes := by omega
      have hLr : (T.contourLabels 0).getD r 0 =
          (S₂.contourLabels 0).getD q 0 := by
        have h := getD_contourLabels_node_nil_succ S₂ hr1 hr2
        rwa [show r - 1 = q from rfl] at h
      have houtqJ : ¬ (pos < q ∧ q < pos + 2 * J.numNodes) := by
        intro ⟨h1, h2⟩
        exact houtJ ⟨by omega, by omega⟩
      have houtqA : ∀ i : Fin k,
          ¬ (aA i < q - p₁ ∧ q - p₁ < aA i + 2 * (JA i).numNodes) := by
        intro i ⟨h1, h2⟩
        exact houtA i ⟨by omega, by omega⟩
      have hS1pos_L : (S₁.contourLabels 0).getD pos 0 =
          (T₀.contourLabels 0).getD p₂ 0 := by
        rcases eq_or_lt_of_le hp with h12 | h12
        · have h := hS1A_L (2 * A.numNodes) le_rfl
          have hpos_eq : pos = p₁ + 2 * A.numNodes := by rw [hpos_def, h12]
          rw [hpos_eq, h, getD_contourLabels_last A, add_zero, ← h12]
          exact hS1p_L
        · have h := hS1tail_L pos (by rw [hpos_def]; omega)
            (by rw [hS1num, hpos_def]; omega)
          rwa [show pos - 2 * A.numNodes = p₂ by rw [hpos_def]; omega] at h
      rw [hLr]
      rcases lt_trichotomy q pos with hlt | heq | hgt
      · rw [hS2head_L q (le_of_lt hlt)]
        rcases lt_or_ge q p₁ with hq1 | hq1
        · rw [hS1head_L q (le_of_lt hq1)]
          have := hy q
          omega
        · rcases le_or_gt q (p₁ + 2 * A.numNodes) with hq2 | hq2
          · have hrA : q - p₁ ≤ 2 * A.numNodes := by omega
            have houtsideA : ∀ i : Fin k, ¬ (aA i < q - p₁ ∧ q - p₁ < aA i + 2 * (JA i).numNodes) :=
              houtqA
            have hA_le := hJA_out (q - p₁) hrA houtsideA
            have hS1e : (S₁.contourLabels 0).getD q 0 =
                (T₀.contourLabels 0).getD p₁ 0 + (A.contourLabels 0).getD (q - p₁) 0 := by
              have h := hS1A_L (q - p₁) hrA
              rw [show p₁ + (q - p₁) = q by omega] at h
              rw [h, hS1p_L]
            rw [hS1e]
            have hy1 := hy p₁
            have habs := abs_add_le ((T₀.contourLabels 0).getD p₁ 0)
              ((A.contourLabels 0).getD (q - p₁) 0)
            omega
          · have hS1e := hS1tail_L q hq2 (by rw [hS1num]; omega)
            rw [hS1e]
            have := hy (q - 2 * A.numNodes)
            omega
      · rw [heq]
        rw [hS2head_L pos le_rfl, hS1pos_L]
        have := hy p₂
        omega
      · rcases le_or_gt q (pos + 2 * J.numNodes) with hqJ | hqJ
        · have hqeq : q = pos + 2 * J.numNodes := by
            by_contra hne
            exact houtqJ ⟨hgt, lt_of_le_of_ne hqJ hne⟩
          rw [hqeq]
          rw [hS2J_L (2 * J.numNodes) le_rfl, getD_contourLabels_last J, add_zero]
          rw [hS2head_L pos le_rfl, hS1pos_L]
          have := hy p₂
          omega
        · rw [hS2tail_L q hqJ hqS2]
          have hr1 : pos + 2 * J.numNodes - 2 * J.numNodes = pos := by omega
          have hr2 : pos < q - 2 * J.numNodes := by omega
          have hr3 : q - 2 * J.numNodes ≤ 2 * S₁.numNodes := by omega
          rw [hS1tail_L (q - 2 * J.numNodes) (by omega) hr3]
          have := hy (q - 2 * J.numNodes - 2 * A.numNodes)
          omega
    · have hr0 : r = 0 ∨ r = 2 * T.numNodes := by
        rw [hTnum] at hrT
        omega
      rcases hr0 with rfl | rfl
      · have h := getD_contourLabels_zero T 0 0
        rw [h, abs_zero]; omega
      · have h := getD_contourLabels_last T
        rw [h, abs_zero]; omega

/-- **Traversal of a chain of blocks.** If the blocks of a chain are confluent at both boundaries
and are gates, if their depths are close to each other and the labels outside them are small, and if
the blocks are many, then the slice of the whole tree has the traversal property from both sides. -/
theorem IsBlockChain.exists_isTraversal {S : Set IncrementTree}
    {n x D₁ D₂ E H Q₀ Q B P A' B' C₁ C₂ δ m : ℕ} {T : IncrementTree}
    (hT : IsBlockChain S (n + 1) x T)
    (hS : ∀ J ∈ S, ∃ μ, D₁ ≤ μ ∧ μ ≤ D₂ ∧
      IsDepth (cornerVertex J.plane) J.vertexLabel μ ∧
      IsLeftConfluent (cornerVertex J.plane) (2 * J.numNodes) J.vertexLabel μ Q₀ P C₁ C₂ δ ∧
      IsRightConfluent (cornerVertex J.plane) (2 * J.numNodes) J.vertexLabel μ Q₀ P C₁ C₂ δ ∧
      IsGate (cornerVertex J.plane) (2 * J.numNodes) J.vertexLabel μ A' B' m)
    (hE : D₂ + 2 * x ≤ D₁ + E) (hhigh : 2 * x + (2 * B + 2) ≤ D₁) (hEH : E ≤ H)
    (hHQ : H < Q) (hQ : Q₀ + E ≤ Q) (hHC : H ≤ C₁) (hC : 2 * H + 2 < C₂)
    (hP : B + C₂ ≤ P) (hA' : A' ≤ H - E) (hB' : 2 * B + 1 ≤ B')
    (hm : 2 * B + 2 < (n - 1) * m) :
    ∃ μ, D₁ ≤ μ + x ∧ μ ≤ D₂ + x ∧
      IsDepth (cornerVertex T.plane) T.vertexLabel μ ∧
      IsRightTraversal (cornerVertex T.plane) (2 * T.numNodes) T.vertexLabel μ Q B δ ∧
      IsLeftTraversal (cornerVertex T.plane) (2 * T.numNodes) T.vertexLabel μ Q B δ := by
  classical
  rcases hT with ⟨JA, aA, hJA_mem, hJA_bound, hJA_order, hJA_cont, hJA_out⟩
  let M : Fin (n + 1) → ℕ := fun i => 2 * (JA i).numNodes
  let N : ℕ := 2 * T.numNodes
  let c : ℕ → T.plane.Vertex := cornerVertex T.plane
  let lam : ℕ → ℤ := fun p => (T.contourLabels 0).getD p 0
  have hTLC : IsLabelledContour c N T.vertexLabel := isLabelledContour_vertexLabel T
  have hlam_eq : ∀ p, T.vertexLabel (c p) = lam p := fun p => vertexLabel_cornerVertex T p
  have hlam0 : lam 0 = 0 := getD_contourLabels_zero T 0 0
  choose μ hμ using fun i => hS (JA i) (hJA_mem i)
  have hμD1 : ∀ i, D₁ ≤ μ i := fun i => (hμ i).1
  have hμD2 : ∀ i, μ i ≤ D₂ := fun i => (hμ i).2.1
  have hμDepth : ∀ i, IsDepth (cornerVertex (JA i).plane) (JA i).vertexLabel (μ i) :=
    fun i => (hμ i).2.2.1
  have hμLeft : ∀ i, IsLeftConfluent (cornerVertex (JA i).plane) (2 * (JA i).numNodes)
      (JA i).vertexLabel (μ i) Q₀ P C₁ C₂ δ := fun i => (hμ i).2.2.2.1
  have hμRight : ∀ i, IsRightConfluent (cornerVertex (JA i).plane) (2 * (JA i).numNodes)
      (JA i).vertexLabel (μ i) Q₀ P C₁ C₂ δ := fun i => (hμ i).2.2.2.2.1
  have hμGate : ∀ i, IsGate (cornerVertex (JA i).plane) (2 * (JA i).numNodes)
      (JA i).vertexLabel (μ i) A' B' m := fun i => (hμ i).2.2.2.2.2
  let W : Fin (n + 1) → Type := fun i =>
    {v : T.plane.Vertex // ∃ q ≤ M i, c (aA i + q) = v}
  let c' : ∀ i, ℕ → W i := fun i => contourSegment c (aA i) (M i)
  let f : ∀ i, W i → T.plane.Vertex := fun _ => Subtype.val
  have hClose : ∀ i, c (aA i) = c (aA i + M i) := by
    intro i
    have hle : aA i ≤ aA i + M i := Nat.le_add_right _ _
    have hNle : aA i + M i ≤ N := hJA_bound i
    rw [cornerVertex_eq_iff T hle hNle]
    constructor
    · have h := hJA_cont i (M i) le_rfl
      have hlast : ((JA i).contourHeights 0).getD (M i) 0 = 0 := by
        simpa [M] using getD_contourHeights_last (JA i)
      change (T.contourHeights 0).getD (aA i) 0 =
        (T.contourHeights 0).getD (aA i + M i) 0
      rw [show (T.contourHeights 0).getD (aA i + M i) 0 = _ from h.1, hlast, add_zero]
    · intro k hk1 hk2
      let p := k - aA i
      have hp : p ≤ M i := by omega
      have hk_eq : k = aA i + p := by omega
      have h := hJA_cont i p hp
      change (T.contourHeights 0).getD (aA i) 0 ≤
        (T.contourHeights 0).getD k 0
      rw [hk_eq, h.1]
      omega
  have hBlock : ∀ i, IsContourBlock c N (c' i) (M i) (aA i) (f i) :=
    fun i => hTLC.isContourBlock_contourSegment (hJA_bound i) (hClose i)
  have hBlockLC : ∀ i, IsLabelledContour (c' i) (M i) (T.vertexLabel ∘ f i) :=
    fun i => hTLC.isLabelledContour_contourSegment (hJA_bound i) (hClose i)
  have hSame : ∀ i : Fin (n + 1),
      IsSameContour (cornerVertex (JA i).plane) (JA i).vertexLabel
        (c' i) (T.vertexLabel ∘ f i) (M i) (lam (aA i)) := by
    intro i
    refine ⟨?_, ?_⟩
    · intro q q' hq hq'
      have hval : ∀ r, r ≤ M i → (c' i r).1 = c (aA i + r) :=
        fun r hr => coe_contourSegment c (aA i) hr
      have hblockEq : c' i q = c' i q' ↔ c (aA i + q) = c (aA i + q') := by
        rw [Subtype.ext_iff]
        simp only [hval q hq, hval q' hq']
      rw [hblockEq]
      exact cornerVertex_eq_iff_block (fun p hp => (hJA_cont i p hp).1)
        (hJA_bound i) hq hq'
    · intro q hq
      have hval : (c' i q).1 = c (aA i + q) := coe_contourSegment c (aA i) hq
      have hlab := (hJA_cont i q hq).2
      change T.vertexLabel (c' i q).1 =
        (JA i).vertexLabel (cornerVertex (JA i).plane q) + lam (aA i)
      rw [hval, hlam_eq]
      dsimp only [lam]
      rw [hlab, vertexLabel_cornerVertex (JA i) q]
      omega
  have hBlockDepth : ∀ i, IsDepth (c' i) (T.vertexLabel ∘ f i) (μ i) := by
    intro i
    exact (IsSameContour.isDepth_iff (hSame i) (isLabelledContour_vertexLabel (JA i))
      (hBlockLC i)).mpr (hμDepth i)
  have hBlockLeft : ∀ i, IsLeftConfluent (c' i) (M i) (T.vertexLabel ∘ f i) (μ i)
      Q₀ P C₁ C₂ δ := by
    intro i
    exact (IsSameContour.isLeftConfluent_iff (hSame i) (isLabelledContour_vertexLabel (JA i))
      (hBlockLC i)).mpr (hμLeft i)
  have hBlockRight : ∀ i, IsRightConfluent (c' i) (M i) (T.vertexLabel ∘ f i) (μ i)
      Q₀ P C₁ C₂ δ := by
    intro i
    exact (IsSameContour.isRightConfluent_iff (hSame i) (isLabelledContour_vertexLabel (JA i))
      (hBlockLC i)).mpr (hμRight i)
  have hBlockGate : ∀ i, IsGate (c' i) (M i) (T.vertexLabel ∘ f i) (μ i)
      (H - E) (2 * B + 1) m := by
    intro i
    have h1 : IsGate (c' i) (M i) (T.vertexLabel ∘ f i) (μ i) A' B' m :=
      (IsSameContour.isGate_iff (hSame i) (isLabelledContour_vertexLabel (JA i))
        (hBlockLC i)).mpr (hμGate i)
    exact isGate_mono h1 hA' hB'
  have hlam_left_end : ∀ i : Fin (n + 1), |lam (aA i)| ≤ x := by
    intro i
    refine hJA_out (aA i) (le_trans (Nat.le_add_right _ _) (hJA_bound i)) ?_
    intro j
    rintro ⟨h1, h2⟩
    rcases lt_trichotomy i j with hij | hij | hij
    · have := hJA_order i j hij; omega
    · rw [hij] at h1; omega
    · have := hJA_order j i hij; omega
  let ν : Fin (n + 1) → ℤ := fun i => (μ i : ℤ) - lam (aA i)
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ ν Finset.univ_nonempty
  have hν_ge0 : 0 ≤ ν i₀ := by
    have h1 : (D₁ : ℤ) ≤ (μ i₀ : ℤ) := by exact_mod_cast hμD1 i₀
    have h2 : lam (aA i₀) ≤ (x : ℤ) := (abs_le.mp (hlam_left_end i₀)).2
    have h3 : (x : ℤ) + (2 * B + 2) ≤ (D₁ : ℤ) - x := by
      have hh : (2 : ℤ) * x + (2 * B + 2) ≤ (D₁ : ℤ) := by exact_mod_cast hhigh
      omega
    dsimp [ν]
    omega
  let μT : ℕ := (ν i₀).toNat
  have hμT_cast : (μT : ℤ) = ν i₀ := Int.toNat_of_nonneg hν_ge0
  have hμT_ge : ∀ i, ν i ≤ (μT : ℤ) := by
    intro i
    rw [hμT_cast]
    exact hi₀ i (Finset.mem_univ i)
  have hμT_upper : (μT : ℤ) ≤ (D₂ : ℤ) + x := by
    rw [hμT_cast]
    have h1 : (μ i₀ : ℤ) ≤ (D₂ : ℤ) := by exact_mod_cast hμD2 i₀
    have h2 : -(x : ℤ) ≤ lam (aA i₀) := (abs_le.mp (hlam_left_end i₀)).1
    dsimp [ν]
    omega
  have hμT_lower : (D₁ : ℤ) - x ≤ (μT : ℤ) := by
    rw [hμT_cast]
    have h1 : (D₁ : ℤ) ≤ (μ i₀ : ℤ) := by exact_mod_cast hμD1 i₀
    have h2 : lam (aA i₀) ≤ (x : ℤ) := (abs_le.mp (hlam_left_end i₀)).2
    dsimp [ν]
    omega
  have hDepthT : IsDepth c T.vertexLabel μT := by
    unfold IsDepth
    have hc0 : T.vertexLabel (c 0) = 0 := by rw [hlam_eq 0, hlam0]
    have htarget : T.vertexLabel (c 0) - (μT : ℤ) = -(μT : ℤ) := by rw [hc0]; ring
    rw [htarget]
    constructor
    · have hmem0 : (JA i₀).vertexLabel (cornerVertex (JA i₀).plane 0) - (μ i₀ : ℤ) =
          -(μ i₀ : ℤ) := by
        rw [vertexLabel_cornerVertex (JA i₀) 0, getD_contourLabels_zero]; ring
      have hmem : -(μ i₀ : ℤ) ∈ Set.range (JA i₀).vertexLabel := by
        have h := (hμDepth i₀).1
        rwa [hmem0] at h
      obtain ⟨v, hv⟩ := hmem
      obtain ⟨q, hqle, hqv⟩ := (isLabelledContour_vertexLabel (JA i₀)).exists_eq v
      have hqval : ((JA i₀).contourLabels 0).getD q 0 = -(μ i₀ : ℤ) := by
        rw [← vertexLabel_cornerVertex (JA i₀) q, hqv]
        exact hv
      have hpval : lam (aA i₀ + q) = -(μT : ℤ) := by
        dsimp only [lam]
        rw [(hJA_cont i₀ q hqle).2, hqval]
        have hcast : (μT : ℤ) = ν i₀ := hμT_cast
        dsimp only [ν, lam] at hcast
        omega
      exact ⟨c (aA i₀ + q), by rw [hlam_eq (aA i₀ + q), hpval]⟩
    · intro b hb
      rcases hb with ⟨v, rfl⟩
      obtain ⟨p, hpN, rfl⟩ := hTLC.exists_eq v
      rw [hlam_eq p]
      by_cases hin : ∃ i : Fin (n + 1), aA i ≤ p ∧ p ≤ aA i + M i
      · obtain ⟨i, hpi1, hpi2⟩ := hin
        let q := p - aA i
        have hq : q ≤ M i := by omega
        have hp_eq : p = aA i + q := by omega
        have hdep : -(μ i : ℤ) ≤ ((JA i).contourLabels 0).getD q 0 := by
          rw [← vertexLabel_cornerVertex (JA i) q]
          have h0 : (JA i).vertexLabel (cornerVertex (JA i).plane 0) = 0 := by
            rw [vertexLabel_cornerVertex (JA i) 0, getD_contourLabels_zero]
          have h := (hμDepth i).2 (show (JA i).vertexLabel (cornerVertex (JA i).plane q) ∈
            Set.range (JA i).vertexLabel from ⟨cornerVertex (JA i).plane q, rfl⟩)
          rw [h0, zero_sub] at h
          exact h
        have hgeν := hμT_ge i
        dsimp only [ν, lam] at hgeν
        rw [hp_eq]
        dsimp only [lam]
        rw [(hJA_cont i q hq).2]
        omega
      · have hout : ∀ i : Fin (n + 1), ¬ (aA i < p ∧ p < aA i + M i) := by
          intro i ⟨h1, h2⟩
          exact hin ⟨i, le_of_lt h1, le_of_lt h2⟩
        have hbound := hJA_out p hpN hout
        have hlamge : -(x : ℤ) ≤ lam p := (abs_le.mp hbound).1
        have hμTge : (x : ℤ) ≤ (μT : ℤ) := by
          have h1 := hμT_lower
          have h2 : (x : ℤ) + (2 * B + 2) ≤ (D₁ : ℤ) - x := by
            have hh : (2 : ℤ) * x + (2 * B + 2) ≤ (D₁ : ℤ) := by exact_mod_cast hhigh
            omega
          omega
        omega
  have hBlockVal0 : ∀ i, (c' i 0).1 = c (aA i) := by
    intro i
    simpa using coe_contourSegment c (aA i) (Nat.zero_le (M i))
  have hEblock : ∀ i, (T.vertexLabel ∘ f i) (c' i 0) - (μ i : ℤ) ≤
      T.vertexLabel (c 0) - (μT : ℤ) + E := by
    intro i
    have h1 : (T.vertexLabel ∘ f i) (c' i 0) = lam (aA i) := by
      change T.vertexLabel (c' i 0).1 = lam (aA i)
      rw [hBlockVal0 i]
      exact hlam_eq (aA i)
    have h2 : T.vertexLabel (c 0) = 0 := by rw [hlam_eq 0, hlam0]
    rw [h1, h2]
    have hν := hμT_ge i
    dsimp [ν] at hν
    have hupper := hμT_upper
    have hlow : (D₁ : ℤ) ≤ (μ i : ℤ) := by exact_mod_cast hμD1 i
    have hlamle : lam (aA i) ≤ (x : ℤ) := (abs_le.mp (hlam_left_end i)).2
    have hE' : (D₂ : ℤ) + 2 * x ≤ (D₁ : ℤ) + E := by exact_mod_cast hE
    omega
  have hhighT : ∀ p ≤ N, (∀ i : Fin (n + 1), ¬ (aA i < p ∧ p < aA i + M i)) →
      T.vertexLabel (c 0) - (μT : ℤ) + (2 * B + 2) ≤ T.vertexLabel (c p) := by
    intro p hpN hout
    have hbound := hJA_out p hpN hout
    have hlamge : -(x : ℤ) ≤ lam p := (abs_le.mp hbound).1
    have hc0 : T.vertexLabel (c 0) = 0 := by rw [hlam_eq 0, hlam0]
    have hcp : T.vertexLabel (c p) = lam p := hlam_eq p
    have hμTge : (x : ℤ) ≤ (μT : ℤ) := by
      have h1 := hμT_lower
      have h2 : (x : ℤ) + (2 * B + 2) ≤ (D₁ : ℤ) - x := by
        have hh : (2 : ℤ) * x + (2 * B + 2) ≤ (D₁ : ℤ) := by exact_mod_cast hhigh
        omega
      omega
    rw [hc0, hcp]
    omega
  have hRight : IsRightTraversal c N T.vertexLabel μT Q B δ := by
    refine IsLabelledContour.isRightTraversal (c := c) (N := N) (ℓ := T.vertexLabel)
      hTLC hDepthT (c₀ := c' 0) (M₀ := M 0) (a₀ := aA 0) (μ₀ := μ 0) (f₀ := f 0)
      (hBlock 0) (hBlockLC 0) (hBlockDepth 0)
      (ι := Fin n) (W := fun i => W i.succ) (c' := fun i => c' i.succ)
      (M := fun i => M i.succ) (a := fun i => aA i.succ) (ν := fun i => μ i.succ)
      (f := fun i => f i.succ)
      (fun i => hBlock i.succ) (fun i => hBlockLC i.succ)
      (fun i => hBlockDepth i.succ)
      (fun i j hij => by
        rcases lt_or_gt_of_ne hij with h | h
        · have h' : i.succ < j.succ := by
            rw [Fin.lt_def] at h ⊢
            simpa using h
          exact Or.inl (hJA_order i.succ j.succ h')
        · have h' : j.succ < i.succ := by
            rw [Fin.lt_def] at h ⊢
            simpa using h
          exact Or.inr (hJA_order j.succ i.succ h'))
      (fun i => by
        have hlt : (0 : Fin (n + 1)) < i.succ := by simp [Fin.lt_def]
        exact hJA_order 0 i.succ hlt)
      (hEblock 0) (fun i => hEblock i.succ)
      (fun p hpN h0 hg => hhighT p hpN (fun i => by
        induction i using Fin.cases with
        | zero => exact h0
        | succ j => exact hg j))
      hEH hHQ hQ hHC hC hP
      (fun i => hBlockGate i.succ)
      (by
        simp only [Fintype.card_fin]
        exact lt_of_lt_of_le hm (Nat.mul_le_mul_right m (Nat.sub_le n 1)))
      (hBlockLeft 0)
  have hLeft : IsLeftTraversal c N T.vertexLabel μT Q B δ := by
    refine IsLabelledContour.isLeftTraversal (c := c) (N := N) (ℓ := T.vertexLabel)
      hTLC hDepthT (c₀ := c' (Fin.last n)) (M₀ := M (Fin.last n)) (a₀ := aA (Fin.last n))
      (μ₀ := μ (Fin.last n)) (f₀ := f (Fin.last n))
      (hBlock (Fin.last n)) (hBlockLC (Fin.last n)) (hBlockDepth (Fin.last n))
      (ι := Fin n) (W := fun i => W i.castSucc) (c' := fun i => c' i.castSucc)
      (M := fun i => M i.castSucc) (a := fun i => aA i.castSucc)
      (ν := fun i => μ i.castSucc) (f := fun i => f i.castSucc)
      (fun i => hBlock i.castSucc) (fun i => hBlockLC i.castSucc)
      (fun i => hBlockDepth i.castSucc)
      (fun i j hij => by
        rcases lt_or_gt_of_ne hij with h | h
        · have h' : i.castSucc < j.castSucc := by
            rw [Fin.lt_def] at h ⊢
            simpa using h
          exact Or.inl (hJA_order i.castSucc j.castSucc h')
        · have h' : j.castSucc < i.castSucc := by
            rw [Fin.lt_def] at h ⊢
            simpa using h
          exact Or.inr (hJA_order j.castSucc i.castSucc h'))
      (fun i => hJA_order i.castSucc (Fin.last n) (by simp [Fin.lt_def]))
      (hEblock (Fin.last n)) (fun i => hEblock i.castSucc)
      (fun p hpN h0 hg => hhighT p hpN (fun i => by
        induction i using Fin.lastCases with
        | last => exact h0
        | cast j => exact hg j))
      hEH hHQ hQ hHC hC hP
      (fun i => hBlockGate i.castSucc)
      (by
        simp only [Fintype.card_fin]
        exact hm)
      (hBlockRight (Fin.last n))
  refine ⟨μT, ?_, ?_, hDepthT, hRight, hLeft⟩
  · have h : (D₁ : ℤ) ≤ (μT : ℤ) + x := by omega
    exact_mod_cast h
  · have h : (μT : ℤ) ≤ (D₂ : ℤ) + x := hμT_upper
    exact_mod_cast h

end IncrementTree

end BrownianMap

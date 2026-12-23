/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Quadrangulations.FirstHit
public import BrownianMap.Quadrangulations.ForestSize
public import BrownianMap.Quadrangulations.FreeTree
public import BrownianMap.Quadrangulations.Interpolation
public import BrownianMap.Quadrangulations.UniformIncrementTree
public import BrownianMap.Snake.CodeLimit
public import BrownianMap.Snake.ScaledCode
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.List.GetD
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Topology.Order.Compact

/-!
# Volume of the points of small label

For a limit of rescaled codes of uniform trees, the volume of the set of points whose label
exceeds the minimal label by at most `a` has a moment of order `p` bounded by a constant times
`a ^ (4 * p - 2)`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped unitInterval ENNReal NNReal BoundedContinuousFunction

namespace BrownianMap

open BrownianMap.IncrementTree

/-- Number of vertices other than the root with label at most `r`. -/
private def nonRootCountLE (T : IncrementTree) (x r : ℤ) : ℕ :=
  ((T.vertexLabels x).erase x).countP (· ≤ r)

private lemma countLE_eq_nonRootCountLE_add (T : IncrementTree) (x r : ℤ) :
    IncrementTree.countLE T x r = nonRootCountLE T x r + (if x ≤ r then 1 else 0) := by
  unfold nonRootCountLE IncrementTree.countLE
  have hx : x ∈ T.vertexLabels x := T.self_mem_vertexLabels x
  conv_lhs => rw [← Multiset.cons_erase hx]
  rw [Multiset.countP_cons]

private lemma nonRootCountLE_le_countLE (T : IncrementTree) (x r : ℤ) :
    nonRootCountLE T x r ≤ IncrementTree.countLE T x r := by
  rw [countLE_eq_nonRootCountLE_add]
  exact Nat.le_add_right _ _

private lemma nonRootCountLE_node (ε : SignType) (t s : IncrementTree) (x r : ℤ) :
    nonRootCountLE (.node ε t s) x r =
      IncrementTree.countLE t (x + ε) r + nonRootCountLE s x r := by
  unfold nonRootCountLE IncrementTree.countLE
  rw [IncrementTree.vertexLabels_node,
    Multiset.erase_add_right_pos _ (s.self_mem_vertexLabels x)]
  rw [Multiset.countP_add]

private lemma contourLabels_ne_nil (T : IncrementTree) (x : ℤ) :
    IncrementTree.contourLabels T x ≠ [] := by
  cases T with
  | nil => simp [IncrementTree.contourLabels]
  | node ε t s => simp [IncrementTree.contourLabels]

private lemma contourLabels_getD_zero (T : IncrementTree) (x : ℤ) :
    (IncrementTree.contourLabels T x).getD 0 0 = x := by
  cases T <;> rfl

private lemma contourLabels_head (T : IncrementTree) (x : ℤ) :
    (IncrementTree.contourLabels T x).head (contourLabels_ne_nil T x) = x := by
  cases T <;> rfl

private lemma getLast?_contourLabels (T : IncrementTree) (x : ℤ) :
    (IncrementTree.contourLabels T x).getLast? = some x := by
  induction T generalizing x with
  | nil => simp [IncrementTree.contourLabels]
  | node ε t s iht ihs =>
    have hs : IncrementTree.contourLabels s x ≠ [] := contourLabels_ne_nil s x
    have htail : IncrementTree.contourLabels t (x + ε) ++ IncrementTree.contourLabels s x ≠ [] :=
      List.append_ne_nil_of_right_ne_nil _ hs
    have hnode : (IncrementTree.contourLabels (BinaryTree.node ε t s)) x =
        x :: (IncrementTree.contourLabels t (x + ε) ++ IncrementTree.contourLabels s x) := rfl
    rw [hnode]
    have hcons :
        (x :: (IncrementTree.contourLabels t (x + ε) ++
          IncrementTree.contourLabels s x)).getLast? =
        (IncrementTree.contourLabels t (x + ε) ++
          IncrementTree.contourLabels s x).getLast? := by
      cases h : IncrementTree.contourLabels t (x + ε) ++ IncrementTree.contourLabels s x with
      | nil => exact absurd h htail
      | cons b bs => rfl
    rw [hcons, List.getLast?_append]
    simp [ihs]

private lemma contourLabels_getLast (T : IncrementTree) (x : ℤ) :
    (IncrementTree.contourLabels T x).getLast (contourLabels_ne_nil T x) = x := by
  have hx := getLast?_contourLabels T x
  rw [List.getLast?_eq_some_getLast (contourLabels_ne_nil T x)] at hx
  exact Option.some.inj hx

private lemma getD_contourLabels_node_t (ε : SignType) (t s : IncrementTree) (x : ℤ)
    {j : ℕ} (hj : j < (IncrementTree.contourLabels t (x + ε)).length) :
    ((IncrementTree.contourLabels (BinaryTree.node ε t s)) x).getD (j + 1) 0 =
      (IncrementTree.contourLabels t (x + ε)).getD j 0 := by
  have hnode : (IncrementTree.contourLabels (BinaryTree.node ε t s)) x =
      x :: (IncrementTree.contourLabels t (x + ε) ++ IncrementTree.contourLabels s x) := rfl
  rw [hnode, List.getD_cons_succ]
  rw [List.getD_append _ _ _ _ hj]

private lemma getD_contourLabels_node_s (ε : SignType) (t s : IncrementTree) (x : ℤ) (j : ℕ) :
    ((IncrementTree.contourLabels (BinaryTree.node ε t s)) x).getD
        ((IncrementTree.contourLabels t (x + ε)).length + 1 + j) 0 =
      (IncrementTree.contourLabels s x).getD j 0 := by
  have hnode : (IncrementTree.contourLabels (BinaryTree.node ε t s)) x =
      x :: (IncrementTree.contourLabels t (x + ε) ++ IncrementTree.contourLabels s x) := rfl
  rw [hnode, show (IncrementTree.contourLabels t (x + ε)).length + 1 + j =
      ((IncrementTree.contourLabels t (x + ε)).length + j) + 1 by omega, List.getD_cons_succ]
  rw [List.getD_append_right _ _ _ _
    (by omega : (IncrementTree.contourLabels t (x + ε)).length ≤
      (IncrementTree.contourLabels t (x + ε)).length + j)]
  rw [show (IncrementTree.contourLabels t (x + ε)).length + j -
      (IncrementTree.contourLabels t (x + ε)).length = j by omega]

private lemma contourLabels_getD_last (T : IncrementTree) (x : ℤ) :
    (IncrementTree.contourLabels T x).getD (2 * T.numNodes) 0 = x := by
  induction T generalizing x with
  | nil => rfl
  | node ε t s iht ihs =>
    have hlen := IncrementTree.length_contourLabels t (x + (ε : ℤ))
    have h := getD_contourLabels_node_s ε t s x (2 * s.numNodes)
    rw [hlen] at h
    have hidx : 2 * (t.numNodes + s.numNodes + 1) =
        (2 * t.numNodes + 1) + 1 + 2 * s.numNodes := by omega
    rw [BinaryTree.numNodes, hidx, h]
    exact ihs x

private def isSmallStep (M : ℤ) (a b : ℤ) : ℕ :=
  if a ≤ M ∨ b ≤ M then 1 else 0

private def stepCount (T : IncrementTree) (x M : ℤ) : ℕ :=
  ∑ k ∈ Finset.range (2 * T.numNodes),
    isSmallStep M ((IncrementTree.contourLabels T x).getD k 0)
      ((IncrementTree.contourLabels T x).getD (k + 1) 0)

private lemma stepCount_node (ε : SignType) (t s : IncrementTree) (x M : ℤ) :
    stepCount (.node ε t s) x M =
      stepCount t (x + ε) M + stepCount s x M + 2 * isSmallStep M x (x + (ε : ℤ)) := by
  unfold stepCount
  rw [BinaryTree.numNodes]
  have hsplit : 2 * (t.numNodes + s.numNodes + 1) =
      (2 * t.numNodes + 2) + 2 * s.numNodes := by omega
  rw [hsplit, Finset.sum_range_add]
  have hfirst : ∑ k ∈ Finset.range (2 * t.numNodes + 2),
      isSmallStep M (((IncrementTree.contourLabels (BinaryTree.node ε t s)) x).getD k 0)
        (((IncrementTree.contourLabels (BinaryTree.node ε t s)) x).getD (k + 1) 0) =
      isSmallStep M x (x + (ε : ℤ)) +
        (∑ k ∈ Finset.range (2 * t.numNodes),
          isSmallStep M ((IncrementTree.contourLabels t (x + ε)).getD k 0)
            ((IncrementTree.contourLabels t (x + ε)).getD (k + 1) 0)) +
        isSmallStep M (x + (ε : ℤ)) x := by
    rw [show 2 * t.numNodes + 2 = (2 * t.numNodes + 1) + 1 by omega,
      Finset.sum_range_succ']
    rw [show ∑ k ∈ Finset.range (2 * t.numNodes + 1),
        isSmallStep M (((IncrementTree.contourLabels (BinaryTree.node ε t s)) x).getD (k + 1) 0)
          (((IncrementTree.contourLabels (BinaryTree.node ε t s)) x).getD (k + 1 + 1) 0) =
        (∑ k ∈ Finset.range (2 * t.numNodes),
          isSmallStep M (((IncrementTree.contourLabels (BinaryTree.node ε t s)) x).getD (k + 1) 0)
            (((IncrementTree.contourLabels (BinaryTree.node ε t s)) x).getD (k + 1 + 1) 0)) +
        isSmallStep M
            (((IncrementTree.contourLabels (BinaryTree.node ε t s)) x).getD
              (2 * t.numNodes + 1) 0)
          (((IncrementTree.contourLabels (BinaryTree.node ε t s)) x).getD
            (2 * t.numNodes + 1 + 1) 0)
      by rw [Finset.sum_range_succ]]
    have h0 : ((IncrementTree.contourLabels (BinaryTree.node ε t s)) x).getD 0 0 = x := rfl
    have h1 : ((IncrementTree.contourLabels (BinaryTree.node ε t s)) x).getD 1 0 = x + (ε : ℤ) := by
      rw [getD_contourLabels_node_t ε t s x
        (by rw [IncrementTree.length_contourLabels]; omega :
          0 < (IncrementTree.contourLabels t (x + ε)).length)]
      exact contourLabels_getD_zero t (x + ε)
    have hmid : ∀ k ∈ Finset.range (2 * t.numNodes),
        isSmallStep M (((IncrementTree.contourLabels (BinaryTree.node ε t s)) x).getD (k + 1) 0)
            (((IncrementTree.contourLabels (BinaryTree.node ε t s)) x).getD (k + 1 + 1) 0) =
          isSmallStep M ((IncrementTree.contourLabels t (x + ε)).getD k 0)
            ((IncrementTree.contourLabels t (x + ε)).getD (k + 1) 0) := by
      intro k hk
      have hk' : k < 2 * t.numNodes := Finset.mem_range.mp hk
      have hlenk : k < (IncrementTree.contourLabels t (x + ε)).length := by
        rw [IncrementTree.length_contourLabels]; omega
      have hlenk1 : k + 1 < (IncrementTree.contourLabels t (x + ε)).length := by
        rw [IncrementTree.length_contourLabels]; omega
      rw [getD_contourLabels_node_t ε t s x hlenk,
        getD_contourLabels_node_t ε t s x (by simpa [Nat.add_assoc] using hlenk1)]
    have hlast :
        ((IncrementTree.contourLabels (BinaryTree.node ε t s)) x).getD
            (2 * t.numNodes + 1) 0 = x + (ε : ℤ) := by
      have hlen : 2 * t.numNodes < (IncrementTree.contourLabels t (x + ε)).length := by
        rw [IncrementTree.length_contourLabels]; omega
      have := getD_contourLabels_node_t ε t s x hlen
      simpa using this.trans (contourLabels_getD_last t (x + ε))
    have hnext :
        ((IncrementTree.contourLabels (BinaryTree.node ε t s)) x).getD
            (2 * t.numNodes + 2) 0 = x := by
      have h1 := getD_contourLabels_node_s ε t s x 0
      have hlen : (IncrementTree.contourLabels t (x + ε)).length = 2 * t.numNodes + 1 :=
        IncrementTree.length_contourLabels t (x + ε)
      rw [hlen] at h1
      have := h1
      simp only [Nat.add_zero] at this
      simpa using this.trans (contourLabels_getD_zero s x)
    rw [h0, h1, hlast, hnext]
    rw [Finset.sum_congr rfl hmid]
    omega
  rw [hfirst]
  have hsecond : ∑ j ∈ Finset.range (2 * s.numNodes),
      isSmallStep M
          (((IncrementTree.contourLabels (BinaryTree.node ε t s)) x).getD
            ((2 * t.numNodes + 2) + j) 0)
        (((IncrementTree.contourLabels (BinaryTree.node ε t s)) x).getD
          ((2 * t.numNodes + 2) + j + 1) 0) =
      ∑ j ∈ Finset.range (2 * s.numNodes),
        isSmallStep M ((IncrementTree.contourLabels s x).getD j 0)
          ((IncrementTree.contourLabels s x).getD (j + 1) 0) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hlen : (IncrementTree.contourLabels t (x + ε)).length = 2 * t.numNodes + 1 :=
      IncrementTree.length_contourLabels t (x + ε)
    have h1 := getD_contourLabels_node_s ε t s x j
    have h2 := getD_contourLabels_node_s ε t s x (j + 1)
    rw [hlen] at h1 h2
    rw [show 2 * t.numNodes + 2 = (2 * t.numNodes + 1) + 1 + 0 by omega, h1]
    have : 2 * t.numNodes + 2 + j + 1 = (2 * t.numNodes + 1) + 1 + (j + 1) := by omega
    rw [this, h2]
  rw [hsecond]
  have hsym : isSmallStep M (x + (ε : ℤ)) x = isSmallStep M x (x + (ε : ℤ)) := by
    unfold isSmallStep
    by_cases h : x ≤ M ∨ x + (ε : ℤ) ≤ M
    · have h' : x + (ε : ℤ) ≤ M ∨ x ≤ M := Or.symm h
      simp [h, h']
    · have h' : ¬ (x + (ε : ℤ) ≤ M ∨ x ≤ M) := by omega
      simp [h, h']
  rw [hsym]
  ring

private lemma stepCount_le (T : IncrementTree) (x M : ℤ) :
    stepCount T x M ≤ 2 * nonRootCountLE T x (M + 1) := by
  induction T generalizing x M with
  | nil =>
    simp [stepCount, nonRootCountLE]
  | node ε t s iht ihs =>
    rw [stepCount_node, nonRootCountLE_node]
    have ht := iht (x + ε) M
    have hs := ihs x M
    by_cases hsm : isSmallStep M x (x + (ε : ℤ)) = 1
    · have hcond : x ≤ M ∨ x + (ε : ℤ) ≤ M := by
        unfold isSmallStep at hsm
        by_cases h : x ≤ M ∨ x + (ε : ℤ) ≤ M
        · exact h
        · simp [h] at hsm
      have hεle : (ε : ℤ) ≤ 1 := by cases ε <;> decide
      have hroot : x + (ε : ℤ) ≤ M + 1 := by
        rcases hcond with h | h <;> omega
      have hcount : IncrementTree.countLE t (x + ε) (M + 1) =
          nonRootCountLE t (x + ε) (M + 1) + 1 := by
        rw [countLE_eq_nonRootCountLE_add]
        simp [hroot]
      rw [hsm, hcount]
      omega
    · have hsm0 : isSmallStep M x (x + (ε : ℤ)) = 0 := by
        unfold isSmallStep at hsm ⊢
        by_cases h : x ≤ M ∨ x + (ε : ℤ) ≤ M
        · simp [h] at hsm
        · simp [h]
      rw [hsm0, mul_zero, add_zero]
      have hle : nonRootCountLE t (x + ε) (M + 1) ≤ IncrementTree.countLE t (x + ε) (M + 1) :=
        nonRootCountLE_le_countLE t _ _
      omega

/-! ### Minimum label of a tree -/

private lemma foldr_min_le (l : List ℤ) (a : ℤ) :
    l.foldr min a ≤ a ∧ ∀ y ∈ l, l.foldr min a ≤ y := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    constructor
    · simp only [List.foldr_cons]
      exact le_trans (min_le_right _ _) ih.1
    · intro y hy
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact min_le_left _ _
      · exact le_trans (min_le_right _ _) (ih.2 y hy')

private lemma foldr_min_eq_or_mem (l : List ℤ) (a : ℤ) :
    l.foldr min a = a ∨ l.foldr min a ∈ l := by
  induction l with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    simp only [List.foldr_cons]
    by_cases h : x ≤ xs.foldr min a
    · rw [min_eq_left h]
      exact Or.inr (List.mem_cons_self)
    · rw [min_eq_right (le_of_lt (lt_of_not_ge h))]
      rcases ih with h' | h'
      · exact Or.inl h'
      · exact Or.inr (List.mem_cons_of_mem x h')

private lemma foldr_min_mem {l : List ℤ} {a : ℤ} (ha : a ∈ l) : l.foldr min a ∈ l := by
  rcases foldr_min_eq_or_mem l a with h | h
  · rw [h]; exact ha
  · exact h

private lemma zero_mem_contourLabels (T : IncrementTree) :
    (0 : ℤ) ∈ IncrementTree.contourLabels T 0 := by
  rw [IncrementTree.mem_contourLabels_iff]
  exact T.self_mem_vertexLabels 0

private def minLabel (T : IncrementTree) : ℤ :=
  (IncrementTree.contourLabels T 0).foldr min 0

private lemma minLabel_mem_contour (T : IncrementTree) :
    minLabel T ∈ IncrementTree.contourLabels T 0 :=
  foldr_min_mem (zero_mem_contourLabels T)

private lemma minLabel_le (T : IncrementTree) {y : ℤ}
    (hy : y ∈ IncrementTree.contourLabels T 0) : minLabel T ≤ y :=
  (foldr_min_le _ _).2 y hy

private lemma minLabel_mem_vertex (T : IncrementTree) :
    minLabel T ∈ T.vertexLabels 0 :=
  (IncrementTree.mem_contourLabels_iff T 0 _).mp (minLabel_mem_contour T)

private lemma minLabel_le_vertex (T : IncrementTree) {y : ℤ} (hy : y ∈ T.vertexLabels 0) :
    minLabel T ≤ y := by
  rw [← IncrementTree.mem_contourLabels_iff] at hy
  exact minLabel_le T hy

private lemma countLE_minLabel_add (T : IncrementTree) (r : ℤ) :
    IncrementTree.countLE T 0 (minLabel T + r) = T.countNearMin r := by
  unfold IncrementTree.countLE IncrementTree.countNearMin
  refine Multiset.countP_congr rfl ?_
  intro y hy
  apply propext
  constructor
  · intro h z hz
    have hle : minLabel T ≤ z := minLabel_le_vertex T hz
    omega
  · intro h
    exact h (minLabel T) (minLabel_mem_vertex T)

/-! ### Grid points -/

private noncomputable def gridPt (N : ℕ) (k : ℕ) : I :=
  ⟨min 1 ((k : ℝ) / N), by
    refine ⟨le_min (by norm_num) (div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg N)),
      min_le_left _ _⟩⟩

private lemma gridPt_coe_of_le {N : ℕ} (hN : 0 < N) {k : ℕ} (hk : k ≤ N) :
    (gridPt N k : ℝ) = (k : ℝ) / N := by
  simp only [gridPt]
  rw [min_eq_right]
  rw [div_le_one (by exact_mod_cast hN)]
  exact_mod_cast hk

private lemma mul_gridPt_coe_of_le {N : ℕ} (hN : 0 < N) {k : ℕ} (hk : k ≤ N) :
    (N : ℝ) * (gridPt N k : ℝ) = k := by
  rw [gridPt_coe_of_le hN hk]
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp [hNne]

private lemma exists_grid_interval {N : ℕ} (hN : 0 < N) (s : I) :
    ∃ k < N, gridPt N k ≤ s ∧ s ≤ gridPt N (k + 1) := by
  let k := min ⌊(N : ℝ) * (s : ℝ)⌋₊ (N - 1)
  have hN1 : 1 ≤ N := hN
  have hkN : k < N := by
    have := Nat.min_le_right ⌊(N : ℝ) * (s : ℝ)⌋₊ (N - 1)
    omega
  refine ⟨k, hkN, ?_, ?_⟩
  · have hk : k ≤ N := le_of_lt hkN
    change (gridPt N k : ℝ) ≤ (s : ℝ)
    rw [gridPt_coe_of_le hN hk, div_le_iff₀ (by exact_mod_cast hN)]
    have hx0 : 0 ≤ (N : ℝ) * (s : ℝ) := mul_nonneg (Nat.cast_nonneg N) (unitInterval.nonneg s)
    have hk_le_floor : k ≤ ⌊(N : ℝ) * (s : ℝ)⌋₊ := min_le_left _ _
    have hfloor : (⌊(N : ℝ) * (s : ℝ)⌋₊ : ℝ) ≤ (N : ℝ) * (s : ℝ) := Nat.floor_le hx0
    have hkR : (k : ℝ) ≤ (⌊(N : ℝ) * (s : ℝ)⌋₊ : ℝ) := by exact_mod_cast hk_le_floor
    rw [mul_comm (s : ℝ)]
    linarith
  · have hk1 : k + 1 ≤ N := by
      have := Nat.min_le_right ⌊(N : ℝ) * (s : ℝ)⌋₊ (N - 1); omega
    change (s : ℝ) ≤ (gridPt N (k + 1) : ℝ)
    rw [gridPt_coe_of_le hN hk1, le_div_iff₀ (by exact_mod_cast hN)]
    rw [mul_comm (s : ℝ)]
    by_cases hcase : (N - 1 : ℕ) ≤ ⌊(N : ℝ) * (s : ℝ)⌋₊
    · have hk_eq : k = N - 1 := min_eq_right hcase
      have hxN : (N : ℝ) * (s : ℝ) ≤ (N : ℝ) := by
        calc (N : ℝ) * (s : ℝ) ≤ (N : ℝ) * 1 :=
              mul_le_mul_of_nonneg_left (unitInterval.le_one s) (Nat.cast_nonneg N)
          _ = (N : ℝ) := mul_one _
      have hk1R : ((k + 1 : ℕ) : ℝ) = (N : ℝ) := by
        have : k + 1 = N := by omega
        exact_mod_cast this
      rw [hk1R]
      exact hxN
    · have hk_eq : k = ⌊(N : ℝ) * (s : ℝ)⌋₊ := min_eq_left (le_of_not_ge hcase)
      have hlt := Nat.lt_floor_add_one ((N : ℝ) * (s : ℝ))
      have hkR : ((k + 1 : ℕ) : ℝ) = (⌊(N : ℝ) * (s : ℝ)⌋₊ : ℝ) + 1 := by
        rw [hk_eq]; push_cast; ring
      rw [hkR]
      exact hlt.le

/-! ### Interpolation convexity -/

private lemma interpolate_eq_affine' (N : ℕ) (a : ℕ → ℝ) {r : ℕ} (hr : r < N) {s : I}
    (h1 : (r : ℝ) ≤ (N : ℝ) * (s : ℝ)) (h2 : (N : ℝ) * (s : ℝ) ≤ (r : ℝ) + 1) :
    interpolate N a s = a r * ((r : ℝ) + 1 - (N : ℝ) * (s : ℝ)) +
      a (r + 1) * ((N : ℝ) * (s : ℝ) - (r : ℝ)) := by
  unfold interpolate
  change ∑ i ∈ Finset.range (N + 1), a i * tent ((N : ℝ) * (s : ℝ) - i) = _
  have hsub : ({r, r + 1} : Finset ℕ) ⊆ Finset.range (N + 1) := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact Finset.mem_range.mpr (by omega)
    · exact Finset.mem_range.mpr (by omega)
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_pair (by omega)]
    congr 1
    · congr 2
      unfold tent
      have habs : |(N : ℝ) * (s : ℝ) - r| = (N : ℝ) * (s : ℝ) - r := abs_of_nonneg (by linarith)
      rw [habs]
      rw [max_eq_right (by linarith)]
      ring
    · congr 2
      unfold tent
      have hnonpos : (N : ℝ) * (s : ℝ) - ((r + 1 : ℕ) : ℝ) ≤ 0 := by push_cast; linarith
      have habs : |(N : ℝ) * (s : ℝ) - ((r + 1 : ℕ) : ℝ)| =
          ((r + 1 : ℕ) : ℝ) - (N : ℝ) * (s : ℝ) := by
        rw [abs_of_nonpos hnonpos]; ring
      rw [habs]
      push_cast
      rw [max_eq_right (by linarith)]
      ring
  · intro i hi hnot
    simp only [Finset.mem_insert, Finset.mem_singleton] at hnot
    push Not at hnot
    obtain ⟨hne1, hne2⟩ := hnot
    rcases lt_or_gt_of_ne hne1 with hlt | hgt
    · have hge : (i : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hlt)
      have : (1 : ℝ) ≤ (N : ℝ) * (s : ℝ) - i := by linarith
      unfold tent
      rw [abs_of_nonneg (by linarith)]
      rw [max_eq_left (by linarith), mul_zero]
    · have hgt' : r + 1 < i := by omega
      have hge : (r : ℝ) + 2 ≤ (i : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hgt')
      have : (N : ℝ) * (s : ℝ) - i ≤ -1 := by linarith
      unfold tent
      rw [abs_of_nonpos (by linarith)]
      rw [max_eq_left (by linarith), mul_zero]

private lemma interpolate_ge_on_grid_interval (N : ℕ) (hN : 0 < N) (a : ℕ → ℝ) {k : ℕ}
    (hk : k < N) {s : I} (hs0 : gridPt N k ≤ s) (hs1 : s ≤ gridPt N (k + 1))
    {cc : ℝ} (ha0 : cc ≤ a k) (ha1 : cc ≤ a (k + 1)) : cc ≤ interpolate N a s := by
  have hk' : k ≤ N := le_of_lt hk
  have hk1' : k + 1 ≤ N := hk
  have hs0' : (k : ℝ) ≤ (N : ℝ) * (s : ℝ) := by
    have h := mul_le_mul_of_nonneg_left (by exact_mod_cast hs0 : (gridPt N k : ℝ) ≤ (s : ℝ))
      (Nat.cast_nonneg N)
    rwa [mul_gridPt_coe_of_le hN hk'] at h
  have hs1' : (N : ℝ) * (s : ℝ) ≤ (k : ℝ) + 1 := by
    have h := mul_le_mul_of_nonneg_left (show (s : ℝ) ≤ (gridPt N (k + 1) : ℝ) from hs1)
      (Nat.cast_nonneg N)
    rw [mul_gridPt_coe_of_le hN hk1'] at h
    push_cast at h
    exact h
  rw [interpolate_eq_affine' N a hk hs0' hs1']
  have hw1 : 0 ≤ (k : ℝ) + 1 - (N : ℝ) * (s : ℝ) := by linarith
  have hw2 : 0 ≤ (N : ℝ) * (s : ℝ) - (k : ℝ) := by linarith
  nlinarith

/-! ### Minimum of a continuous function -/

private noncomputable def minVal (z : C(I, ℝ)) : ℝ := sInf (Set.range z)

private lemma bddBelow_range (z : C(I, ℝ)) : BddBelow (Set.range z) :=
  (isCompact_range z.continuous).bddBelow

private lemma minVal_le (z : C(I, ℝ)) (s : I) : minVal z ≤ z s :=
  csInf_le (bddBelow_range z) ⟨s, rfl⟩

private lemma minVal_attained (z : C(I, ℝ)) :
    ∃ s0 : I, minVal z = z s0 ∧ ∀ s : I, z s0 ≤ z s := by
  obtain ⟨s0, -, hmin⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty)
    (f := fun s : I => z s) z.continuous.continuousOn
  refine ⟨s0, ?_, fun s => hmin (Set.mem_univ s)⟩
  refine le_antisymm (minVal_le z s0) ?_
  refine le_csInf ⟨z s0, s0, rfl⟩ ?_
  rintro b ⟨s, rfl⟩
  exact hmin (Set.mem_univ s)

private lemma abs_minVal_sub_le (z z' : C(I, ℝ)) :
    |minVal z - minVal z'| ≤ dist z z' := by
  obtain ⟨s0, hs0, hs0min⟩ := minVal_attained z
  obtain ⟨s0', hs0', hs0'min⟩ := minVal_attained z'
  have hdist (s : I) : |z s - z' s| ≤ dist z z' := by
    have h := ContinuousMap.dist_apply_le_dist (f := z) (g := z') s
    simpa [Real.dist_eq] using h
  have h1 : minVal z ≤ minVal z' + dist z z' := by
    have hle : z s0 ≤ z s0' := hs0min s0'
    have h2 := (abs_le.mp (hdist s0')).2
    rw [hs0, hs0']
    linarith
  have h2 : minVal z' ≤ minVal z + dist z z' := by
    have hle : z' s0' ≤ z' s0 := hs0'min s0
    have h3 := (abs_le.mp (hdist s0)).1
    rw [hs0, hs0']
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma mem_J_iff (z : C(I, ℝ)) (b : ℝ) (t : I) :
    (∀ s : I, z t ≤ z s + b) ↔ z t ≤ minVal z + b := by
  constructor
  · intro h
    obtain ⟨s0, hs0, -⟩ := minVal_attained z
    have := h s0
    linarith
  · intro h s
    have := minVal_le z s
    linarith

/-! ### Small labels in a tree -/

private noncomputable def c (n : ℕ) : ℝ := (9 / (8 * (n : ℝ))) ^ (1 / 4 : ℝ)

private lemma c_pos {n : ℕ} (hn : 1 ≤ n) : 0 < c n := by
  unfold c
  positivity

private lemma c_nonneg (n : ℕ) : 0 ≤ c n := by
  unfold c
  positivity

private lemma minVal_scaledLabels {m : ℕ} (hm : 1 ≤ m) (T : IncrementTreeWithEdges m) :
    minVal T.scaledLabels = c m * (minLabel T.1 : ℝ) := by
  let N := 2 * m
  have hN : 0 < N := by omega
  let a : ℕ → ℝ := fun i => ((IncrementTree.contourLabels T.1 0).getD i 0 : ℝ)
  have hz : T.scaledLabels = c m • interpolate N a := by
    rfl
  refine le_antisymm ?_ ?_
  · obtain ⟨k0, hk0lt, hk0val⟩ := List.mem_iff_getElem.mp (minLabel_mem_contour T.1)
    have hlen : (IncrementTree.contourLabels T.1 0).length = N + 1 := by
      rw [IncrementTree.length_contourLabels, T.2]
    have hk0le : k0 ≤ N := by omega
    have hgrid : (N : ℝ) * (gridPt N k0 : ℝ) = k0 := mul_gridPt_coe_of_le hN hk0le
    have hzval : T.scaledLabels (gridPt N k0) = c m * (minLabel T.1 : ℝ) := by
      rw [hz, ContinuousMap.smul_apply, interpolate_apply_of_eq a hk0le hgrid, smul_eq_mul]
      congr 1
      simp only [a]
      rw [List.getD_eq_getElem _ 0 hk0lt]
      exact_mod_cast hk0val
    calc minVal T.scaledLabels ≤ T.scaledLabels (gridPt N k0) := minVal_le _ _
      _ = c m * (minLabel T.1 : ℝ) := hzval
  · rw [hz]
    refine le_csInf ⟨(c m • interpolate N a) 0, ⟨0, rfl⟩⟩ ?_
    rintro b ⟨s, rfl⟩
    rw [ContinuousMap.smul_apply, smul_eq_mul]
    apply mul_le_mul_of_nonneg_left ?_ (c_nonneg m)
    obtain ⟨k, hkN, hks0, hks1⟩ := exists_grid_interval hN s
    apply interpolate_ge_on_grid_interval N hN a hkN hks0 hks1
    · have hlen : (IncrementTree.contourLabels T.1 0).length = N + 1 := by
        rw [IncrementTree.length_contourLabels, T.2]
      have hk : k < (IncrementTree.contourLabels T.1 0).length := by omega
      simp only [a]
      rw [List.getD_eq_getElem _ 0 hk]
      exact_mod_cast minLabel_le T.1 (List.getElem_mem hk)
    · have hlen : (IncrementTree.contourLabels T.1 0).length = N + 1 := by
        rw [IncrementTree.length_contourLabels, T.2]
      have hk : k + 1 < (IncrementTree.contourLabels T.1 0).length := by omega
      simp only [a]
      rw [List.getD_eq_getElem _ 0 hk]
      exact_mod_cast minLabel_le T.1 (List.getElem_mem hk)

private lemma volume_le_countNearMin_div {m : ℕ} (hm : 1 ≤ m) (T : IncrementTreeWithEdges m)
    (b : ℝ) (hb : 0 < b) :
    volume {t : I | ∀ s : I, T.scaledLabels t ≤ T.scaledLabels s + b} ≤
      ENNReal.ofReal ((T.1.countNearMin
        (((Nat.ceil (b / c m) + 1 : ℕ) : ℤ)) : ℝ) / (m : ℝ)) := by
  let N := 2 * m
  have hN : 0 < N := by omega
  let L : ℕ → ℤ := fun k => (IncrementTree.contourLabels T.1 0).getD k 0
  let q0 : ℤ := Nat.ceil (b / c m)
  let K : Finset ℕ := (Finset.range N).filter fun k =>
    L k ≤ minLabel T.1 + q0 ∨ L (k + 1) ≤ minLabel T.1 + q0
  have hsub : {t : I | ∀ s : I, T.scaledLabels t ≤ T.scaledLabels s + b} ⊆
      ⋃ k ∈ K, Set.Icc (gridPt N k) (gridPt N (k + 1)) := by
    intro t ht
    have htJ : T.scaledLabels t ≤ minVal T.scaledLabels + b := (mem_J_iff _ _ _).mp ht
    obtain ⟨k, hkN, hks0, hks1⟩ := exists_grid_interval hN t
    have hkK : k ∈ K := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkN, ?_⟩
      by_contra hnot
      push Not at hnot
      have hLk : minLabel T.1 + q0 + 1 ≤ L k := by omega
      have hLk1 : minLabel T.1 + q0 + 1 ≤ L (k + 1) := by omega
      let a : ℕ → ℝ := fun i => ((IncrementTree.contourLabels T.1 0).getD i 0 : ℝ)
      have hge : ((minLabel T.1 + q0 + 1 : ℤ) : ℝ) ≤ interpolate N a t := by
        apply interpolate_ge_on_grid_interval N hN a hkN hks0 hks1
        · simp only [L] at hLk
          simp only [a]
          exact_mod_cast hLk
        · simp only [L] at hLk1
          simp only [a]
          exact_mod_cast hLk1
      have hz : T.scaledLabels t = c m * interpolate N a t := by
        rw [IncrementTreeWithEdges.scaledLabels, ContinuousMap.smul_apply, smul_eq_mul]; rfl
      have hmin : minVal T.scaledLabels = c m * (minLabel T.1 : ℝ) :=
        minVal_scaledLabels hm T
      have hceil : b ≤ c m * (q0 : ℝ) := by
        have hle : b / c m ≤ (q0 : ℝ) := Nat.le_ceil (b / c m)
        have hcp := c_pos hm
        have hcb : c m * (b / c m) = b := by field_simp [hcp.ne']
        have := mul_le_mul_of_nonneg_left hle (le_of_lt hcp)
        rwa [hcb] at this
      have hpos := c_pos hm
      have hgt : minVal T.scaledLabels + b < T.scaledLabels t := by
        rw [hz, hmin]
        have h1 : ((minLabel T.1 : ℝ) + (q0 : ℝ) + 1) ≤ interpolate N a t := by
          have h := hge
          push_cast at h
          exact h
        have h2 : c m * ((minLabel T.1 : ℝ) + (q0 : ℝ) + 1) ≤ c m * interpolate N a t :=
          mul_le_mul_of_nonneg_left h1 (le_of_lt hpos)
        have h3 : c m * ((minLabel T.1 : ℝ) + (q0 : ℝ) + 1) =
            c m * (minLabel T.1 : ℝ) + c m * (q0 : ℝ) + c m := by ring
        nlinarith [h2, h3, hceil, hpos]
      linarith
    exact Set.mem_biUnion hkK (by rw [Set.mem_Icc]; exact ⟨hks0, hks1⟩)
  have hvol : volume {t : I | ∀ s : I, T.scaledLabels t ≤ T.scaledLabels s + b} ≤
      ∑ k ∈ K, volume (Set.Icc (gridPt N k) (gridPt N (k + 1))) := by
    calc volume {t : I | ∀ s : I, T.scaledLabels t ≤ T.scaledLabels s + b}
        ≤ volume (⋃ k ∈ K, Set.Icc (gridPt N k) (gridPt N (k + 1))) :=
          measure_mono hsub
      _ ≤ ∑ k ∈ K, volume (Set.Icc (gridPt N k) (gridPt N (k + 1))) :=
          measure_biUnion_finset_le _ _
  have hterm : ∀ k ∈ K, volume (Set.Icc (gridPt N k) (gridPt N (k + 1))) =
      ENNReal.ofReal ((N : ℝ)⁻¹) := by
    intro k hk
    have hkN : k < N := (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
    rw [unitInterval.volume_Icc, gridPt_coe_of_le hN (le_of_lt hkN),
      gridPt_coe_of_le hN hkN]
    congr 1
    have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    push_cast
    field_simp [hNne]
    ring
  have hsum : ∑ k ∈ K, volume (Set.Icc (gridPt N k) (gridPt N (k + 1))) =
      (K.card : ℝ≥0∞) * ENNReal.ofReal ((N : ℝ)⁻¹) := by
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hKcard : K.card ≤ 2 * T.1.countNearMin ((Nat.ceil (b / c m) + 1 : ℕ) : ℤ) := by
    have hcard : K.card = stepCount T.1 0 (minLabel T.1 + q0) := by
      unfold K stepCount
      rw [T.2, Finset.card_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [L, isSmallStep, q0]
    rw [hcard]
    have hTnum : T.1.numNodes = m := T.2
    have hstep := stepCount_le T.1 0 (minLabel T.1 + q0)
    have hnonroot : nonRootCountLE T.1 0 (minLabel T.1 + q0 + 1) ≤
        IncrementTree.countLE T.1 0 (minLabel T.1 + q0 + 1) :=
      nonRootCountLE_le_countLE T.1 0 _
    have hcount : IncrementTree.countLE T.1 0 (minLabel T.1 + q0 + 1) =
        T.1.countNearMin (q0 + 1) := by
      have := countLE_minLabel_add T.1 (q0 + 1)
      have hqeq : minLabel T.1 + (q0 + 1) = minLabel T.1 + q0 + 1 := by ring
      rwa [hqeq] at this
    have hqcast : q0 + 1 = ((Nat.ceil (b / c m) + 1 : ℕ) : ℤ) := by
      simp [q0]
    rw [hcount, hqcast] at hnonroot
    omega
  calc volume {t : I | ∀ s : I, T.scaledLabels t ≤ T.scaledLabels s + b}
      ≤ ∑ k ∈ K, volume (Set.Icc (gridPt N k) (gridPt N (k + 1))) := hvol
    _ = (K.card : ℝ≥0∞) * ENNReal.ofReal ((N : ℝ)⁻¹) := hsum
    _ ≤ (2 * T.1.countNearMin ((Nat.ceil (b / c m) + 1 : ℕ) : ℤ) : ℝ≥0∞) *
        ENNReal.ofReal ((N : ℝ)⁻¹) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast hKcard
    _ = ENNReal.ofReal ((T.1.countNearMin ((Nat.ceil (b / c m) + 1 : ℕ) : ℤ) : ℝ) / m) := by
        have hNcast : (N : ℝ) = 2 * (m : ℝ) := by simp [N]
        have h2eq : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
        rw [h2eq]
        rw [← ENNReal.ofReal_natCast (T.1.countNearMin ((Nat.ceil (b / c m) + 1 : ℕ) : ℤ))]
        rw [← ENNReal.ofReal_mul (by norm_num)]
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [hNcast]
        have hm0 : (m : ℝ) ≠ 0 := by positivity
        push_cast
        field_simp [hm0]

/-! ### Bounds on uniform means -/

private lemma finset_sum_tsum {ι α : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → α → ℝ≥0∞) :
    ∑ i ∈ s, ∑' a, f i a = ∑' a, ∑ i ∈ s, f i a := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, ih, ← ENNReal.tsum_add]
    apply tsum_congr
    intro a
    rw [Finset.sum_insert hi]

private lemma sum_numNodes_countNearMin_pow_le (p : ℕ) (C₀ : ℝ)
    (hsum : ∀ r : ℕ, 1 ≤ r → ∑' T : IncrementTree,
      T.weight * (T.countNearMin r : ℝ≥0∞) ^ p ≤ ENNReal.ofReal (C₀ * (r : ℝ) ^ (4 * p - 2)))
    (n : ℕ) (q : ℕ) (hq : 1 ≤ q) :
    ∑ m ∈ Finset.Icc n (2 * n),
      ∑' T : IncrementTree, (if T.numNodes = m then
        T.weight * (T.countNearMin q : ℝ≥0∞) ^ p else 0) ≤
      ENNReal.ofReal (C₀ * (q : ℝ) ^ (4 * p - 2)) := by
  let s := Finset.Icc n (2 * n)
  let f : ℕ → IncrementTree → ℝ≥0∞ := fun m T =>
    if T.numNodes = m then T.weight * (T.countNearMin q : ℝ≥0∞) ^ p else 0
  have hswap : ∑ m ∈ s, ∑' T, f m T = ∑' T, ∑ m ∈ s, f m T :=
    finset_sum_tsum s f
  rw [hswap]
  calc ∑' T : IncrementTree, ∑ m ∈ s, f m T
      ≤ ∑' T : IncrementTree, T.weight * (T.countNearMin q : ℝ≥0∞) ^ p := by
        apply ENNReal.tsum_le_tsum
        intro T
        by_cases hT : T.numNodes ∈ s
        · rw [Finset.sum_eq_single T.numNodes]
          · simp [f]
          · intro m _ hm
            simp [f, Ne.symm hm]
          · intro hnot
            exact absurd hT hnot
        · apply le_trans (le_of_eq (Finset.sum_eq_zero ?_)) zero_le
          intro m hm
          have hne : T.numNodes ≠ m := fun h => hT (h ▸ hm)
          simp [f, hne]
    _ ≤ ENNReal.ofReal (C₀ * (q : ℝ) ^ (4 * p - 2)) := hsum q hq

private noncomputable def volBound (p : ℕ) (C₀ a : ℝ) (n : ℕ) : ℝ :=
  8 * (2 * (n : ℝ)) ^ (3 / 2 : ℝ) * C₀ *
    ((((Nat.ceil (2 * a / c (2 * n)) + 1 : ℕ)) : ℝ) ^ (4 * p - 2)) /
    (((n : ℝ) + 1) * (n : ℝ) ^ p)

private lemma volBound_nonneg (p : ℕ) (C₀ a : ℝ) (hC₀ : 0 < C₀) (n : ℕ) :
    0 ≤ volBound p C₀ a n := by
  unfold volBound
  have h1 : 0 ≤ (2 * (n : ℝ)) ^ (3 / 2 : ℝ) := Real.rpow_nonneg (by positivity) _
  have h2 : 0 ≤ (((Nat.ceil (2 * a / c (2 * n)) + 1 : ℕ)) : ℝ) ^ (4 * p - 2) := by positivity
  have h3 : 0 ≤ ((n : ℝ) + 1) * (n : ℝ) ^ p := by positivity
  apply div_nonneg
  · exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h1) (le_of_lt hC₀)) h2
  · exact h3

private lemma c_antitone {k l : ℕ} (hk : 1 ≤ k) (hkl : k ≤ l) : c l ≤ c k := by
  unfold c
  have hl : 1 ≤ l := le_trans hk hkl
  have hklR : 8 * (k : ℝ) ≤ 8 * (l : ℝ) := by
    have : (k : ℝ) ≤ (l : ℝ) := by exact_mod_cast hkl
    linarith
  have hposk : 0 < 8 * (k : ℝ) := by positivity
  have hnonneg : 0 ≤ (9 : ℝ) / (8 * (l : ℝ)) := by
    have hlpos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
    positivity
  apply Real.rpow_le_rpow hnonneg
  · exact div_le_div_of_nonneg_left (by norm_num) hposk hklR
  · norm_num

private lemma multiset_countP_mono {α : Type*} {p q : α → Prop} [DecidablePred p]
    [DecidablePred q] {s : Multiset α} (h : ∀ x ∈ s, p x → q x) :
    s.countP p ≤ s.countP q := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    rw [Multiset.countP_cons, Multiset.countP_cons]
    have ih' := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
    have ha := h a (Multiset.mem_cons_self a m)
    by_cases hp : p a
    · have hq : q a := ha hp
      simp [hp, hq]
      omega
    · simp [hp]
      by_cases hq : q a
      · simp [hq]
        omega
      · simp [hq]
        exact ih'

private lemma countNearMin_mono (T : IncrementTree) {r s : ℤ} (hrs : r ≤ s) :
    T.countNearMin r ≤ T.countNearMin s := by
  unfold IncrementTree.countNearMin
  refine multiset_countP_mono ?_
  intro y hy h z hz
  have := h z hz
  omega

private noncomputable def qNat (a : ℝ) (n : ℕ) : ℕ := Nat.ceil (2 * a / c (2 * n)) + 1

private lemma qNat_ge_one (a : ℝ) (n : ℕ) : 1 ≤ qNat a n := by
  unfold qNat; omega

private lemma qNat_mono_ceil {a : ℝ} (ha : 0 < a) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ 2 * n) :
    Nat.ceil (2 * a / c m) + 1 ≤ qNat a n := by
  unfold qNat
  have hcpos2 : 0 < c (2 * n) := c_pos (by omega)
  have hcle : c (2 * n) ≤ c m := c_antitone (by omega) hmn
  have hdiv : 2 * a / c m ≤ 2 * a / c (2 * n) :=
    div_le_div_of_nonneg_left (by positivity) hcpos2 hcle
  exact Nat.add_le_add_right (Nat.ceil_le_ceil hdiv) 1

private lemma qNat_mono {a : ℝ} (ha : 0 < a) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ 2 * n) :
    (Nat.ceil (2 * a / c m) + 1 : ℕ) ≤ qNat a n := by
  exact qNat_mono_ceil ha hm hmn

private lemma exists_mean_bound (p : ℕ) (C₀ : ℝ) (hC₀ : 0 < C₀)
    (hsum : ∀ r : ℕ, 1 ≤ r → ∑' T : IncrementTree,
      T.weight * (T.countNearMin r : ℝ≥0∞) ^ p ≤ ENNReal.ofReal (C₀ * (r : ℝ) ^ (4 * p - 2)))
    (a : ℝ) (ha : 0 < a) (n : ℕ) (hn : 1 ≤ n) :
    ∃ m : ℕ, n ≤ m ∧ m ≤ 2 * n ∧
      ∫⁻ T : IncrementTreeWithEdges m,
        (volume {t : I | ∀ s : I,
          IncrementTreeWithEdges.scaledLabels T t ≤
            IncrementTreeWithEdges.scaledLabels T s + 2 * a}) ^ p
          ∂(uniformLaw (IncrementTreeWithEdges m) : Measure (IncrementTreeWithEdges m)) ≤
      ENNReal.ofReal (volBound p C₀ a n) := by
  let q := qNat a n
  have hq1 : 1 ≤ q := qNat_ge_one a n
  let sF := Finset.Icc n (2 * n)
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hNp_pos : 0 < (n : ℝ) ^ p := pow_pos hnR p
  let Np : ℝ≥0∞ := ENNReal.ofReal ((n : ℝ) ^ p)
  let K : ℝ≥0∞ := ENNReal.ofReal (8 * (2 * (n : ℝ)) ^ (3 / 2 : ℝ))
  have hK_def : K = ENNReal.ofReal (8 * (2 * (n : ℝ)) ^ (3 / 2 : ℝ)) := rfl
  have hNp_ne_top : Np ≠ ⊤ := ENNReal.ofReal_ne_top
  have hNp_ne_zero : Np ≠ 0 := by
    unfold Np
    exact (ENNReal.ofReal_pos.mpr hNp_pos).ne'
  have hK_pos : 0 < K := by
    apply ENNReal.ofReal_pos.mpr
    positivity
  -- Bound on each m
  have hper : ∀ m ∈ sF,
      ∫⁻ T : IncrementTreeWithEdges m,
        (volume {t : I | ∀ s : I,
          IncrementTreeWithEdges.scaledLabels T t ≤
            IncrementTreeWithEdges.scaledLabels T s + 2 * a}) ^ p
          ∂(uniformLaw (IncrementTreeWithEdges m) : Measure (IncrementTreeWithEdges m)) ≤
      (∑' T : IncrementTree, if T.numNodes = m then
          T.weight * (T.countNearMin q : ℝ≥0∞) ^ p else 0) * K / Np := by
    intro m hm
    have hmn : n ≤ m := (Finset.mem_Icc.mp hm).1
    have hm2n : m ≤ 2 * n := (Finset.mem_Icc.mp hm).2
    have hm1 : 1 ≤ m := le_trans hn hmn
    have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    let F : IncrementTree → ℝ≥0∞ := fun T =>
      if h : T.numNodes = m then
        (volume {t : I | ∀ s : I,
          IncrementTreeWithEdges.scaledLabels (⟨T, h⟩ : IncrementTreeWithEdges m) t ≤
            IncrementTreeWithEdges.scaledLabels
              (⟨T, h⟩ : IncrementTreeWithEdges m) s + 2 * a}) ^ p
      else 0
    have hEeq : (∫⁻ T : IncrementTreeWithEdges m,
        (volume {t : I | ∀ s : I,
          IncrementTreeWithEdges.scaledLabels T t ≤
            IncrementTreeWithEdges.scaledLabels T s + 2 * a}) ^ p
          ∂(uniformLaw (IncrementTreeWithEdges m) : Measure (IncrementTreeWithEdges m))) =
        ∫⁻ T : IncrementTreeWithEdges m, F T.1
          ∂(uniformLaw (IncrementTreeWithEdges m) : Measure (IncrementTreeWithEdges m)) := by
      apply lintegral_congr_ae
      filter_upwards with T
      simp only [F, T.2, dite_true]
    rw [hEeq, IncrementTreeWithEdges.lintegral_uniformLaw_eq]
    let num : ℝ≥0∞ := ∑' T : IncrementTree,
      if T.numNodes = m then T.weight * F T else 0
    let den : ℝ≥0∞ := ∑' T : IncrementTree,
      if T.numNodes = m then T.weight else 0
    let A : ℝ≥0∞ := ∑' T : IncrementTree,
      if T.numNodes = m then T.weight * (T.countNearMin q : ℝ≥0∞) ^ p else 0
    change num / den ≤ A * K / Np
    -- pointwise bound on F
    have hF_point : ∀ T : IncrementTree, T.numNodes = m →
        F T ≤ (T.countNearMin q : ℝ≥0∞) ^ p / Np := by
      intro T hT
      let T' : IncrementTreeWithEdges m := ⟨T, hT⟩
      have hFval : F T = (volume {t : I | ∀ s : I, IncrementTreeWithEdges.scaledLabels T' t ≤
          IncrementTreeWithEdges.scaledLabels T' s + 2 * a}) ^ p := by simp [F, hT, T']
      rw [hFval]
      have hvol := volume_le_countNearMin_div hm1 T' (2 * a) (by positivity)
      have hqle_nat : Nat.ceil (2 * a / c m) + 1 ≤ q := qNat_mono_ceil ha hm1 hm2n
      have hqle : ((Nat.ceil (2 * a / c m) + 1 : ℕ) : ℤ) ≤ (q : ℤ) := by
        exact_mod_cast hqle_nat
      have hcnt : T.countNearMin ((Nat.ceil (2 * a / c m) + 1 : ℕ) : ℤ) ≤
          T.countNearMin (q : ℤ) := countNearMin_mono T hqle
      have hvol2 : volume {t : I | ∀ s : I,
          IncrementTreeWithEdges.scaledLabels T' t ≤
            IncrementTreeWithEdges.scaledLabels T' s + 2 * a} ≤
          ENNReal.ofReal ((T.countNearMin (q : ℤ) : ℝ) / (m : ℝ)) := by
        refine le_trans hvol ?_
        apply ENNReal.ofReal_le_ofReal
        apply div_le_div_of_nonneg_right ?_ (by positivity)
        exact_mod_cast hcnt
      have hvol3 : volume {t : I | ∀ s : I,
          IncrementTreeWithEdges.scaledLabels T' t ≤
            IncrementTreeWithEdges.scaledLabels T' s + 2 * a} ≤
          ENNReal.ofReal ((T.countNearMin q : ℝ) / (m : ℝ)) := hvol2
      have hpow : (volume {t : I | ∀ s : I,
          IncrementTreeWithEdges.scaledLabels T' t ≤
            IncrementTreeWithEdges.scaledLabels T' s + 2 * a}) ^ p ≤
          (ENNReal.ofReal ((T.countNearMin q : ℝ) / (m : ℝ))) ^ p :=
        ENNReal.pow_le_pow_left hvol3
      have hreal : ((T.countNearMin q : ℝ) / (m : ℝ)) ^ p ≤
          (T.countNearMin q : ℝ) ^ p / (n : ℝ) ^ p := by
        have hc0 : 0 ≤ (T.countNearMin q : ℝ) := by positivity
        have hle : (T.countNearMin q : ℝ) / (m : ℝ) ≤ (T.countNearMin q : ℝ) / (n : ℝ) :=
          div_le_div_of_nonneg_left hc0 (by exact_mod_cast hn) (by exact_mod_cast hmn)
        have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ (T.countNearMin q : ℝ) / (m : ℝ)) hle p
        exact hpow.trans_eq (by rw [div_pow])
      have hofreal : ENNReal.ofReal (((T.countNearMin q : ℝ) / (m : ℝ)) ^ p) ≤
          (T.countNearMin q : ℝ≥0∞) ^ p / Np := by
        refine le_trans (ENNReal.ofReal_le_ofReal hreal) (le_of_eq ?_)
        unfold Np
        rw [ENNReal.ofReal_div_of_pos (by positivity),
          ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast]
      calc (volume {t : I | ∀ s : I,
              IncrementTreeWithEdges.scaledLabels T' t ≤
                IncrementTreeWithEdges.scaledLabels T' s + 2 * a}) ^ p
          ≤ (ENNReal.ofReal ((T.countNearMin q : ℝ) / (m : ℝ))) ^ p := hpow
        _ = ENNReal.ofReal (((T.countNearMin q : ℝ) / (m : ℝ)) ^ p) := by
            rw [ENNReal.ofReal_pow (by positivity)]
        _ ≤ (T.countNearMin q : ℝ≥0∞) ^ p / Np := hofreal
    -- numerator bound
    have hnum_le : num ≤ A / Np := by
      have hstep : num ≤ ∑' T : IncrementTree,
          if T.numNodes = m then T.weight * ((T.countNearMin q : ℝ≥0∞) ^ p / Np) else 0 := by
        apply ENNReal.tsum_le_tsum
        intro T
        by_cases hT : T.numNodes = m
        · simp only [hT, ↓reduceIte]
          gcongr
          exact hF_point T hT
        · simp [hT]
      refine le_trans hstep (le_of_eq ?_)
      rw [ENNReal.div_eq_inv_mul, ← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro T
      by_cases hT : T.numNodes = m
      · simp only [hT, ↓reduceIte, ENNReal.div_eq_inv_mul]
        ac_rfl
      · simp [hT]
    -- denominator bound
    have hden : ENNReal.ofReal (1 / (8 * (2 * (n : ℝ)) ^ (3 / 2 : ℝ))) ≤ den := by
      have hle_m := le_tsum_numNodes_eq m hm1
      refine le_trans ?_ hle_m
      apply ENNReal.ofReal_le_ofReal
      have hm2nR : (m : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hm2n
      have hm_nonneg : 0 ≤ (m : ℝ) := le_of_lt hmR
      have hpow_le : (m : ℝ) ^ (3 / 2 : ℝ) ≤ (2 * (n : ℝ)) ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow hm_nonneg hm2nR (by norm_num)
      have hdenle : 8 * (m : ℝ) ^ (3 / 2 : ℝ) ≤ 8 * (2 * (n : ℝ)) ^ (3 / 2 : ℝ) := by
        linarith
      have hpos : 0 < 8 * (m : ℝ) ^ (3 / 2 : ℝ) := by positivity
      exact div_le_div_of_nonneg_left (by norm_num) hpos hdenle
    -- put together
    let den2 : ℝ≥0∞ := ENNReal.ofReal (1 / (8 * (2 * (n : ℝ)) ^ (3 / 2 : ℝ)))
    have hden2inv : den2⁻¹ = K := by
      have hxpos : 0 < (1 : ℝ) / (8 * (2 * (n : ℝ)) ^ (3 / 2 : ℝ)) := by positivity
      unfold den2 K
      rw [← ENNReal.ofReal_inv_of_pos hxpos]
      congr 1
      field_simp
    have hcalc : num / den ≤ (A * K) / Np := by
      calc num / den ≤ (A / Np) / den2 := ENNReal.div_le_div hnum_le hden
        _ = (A / Np) * den2⁻¹ := by rw [ENNReal.div_eq_inv_mul, mul_comm]
        _ = A / Np * K := by rw [hden2inv]
        _ = A * K / Np := by
            rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
            ac_rfl
    exact hcalc
  -- sum over m
  have hsum_bound : ∑ m ∈ sF,
      ∫⁻ T : IncrementTreeWithEdges m,
        (volume {t : I | ∀ s : I,
          IncrementTreeWithEdges.scaledLabels T t ≤
            IncrementTreeWithEdges.scaledLabels T s + 2 * a}) ^ p
          ∂(uniformLaw (IncrementTreeWithEdges m) : Measure (IncrementTreeWithEdges m)) ≤
      ENNReal.ofReal ((n + 1 : ℝ) * volBound p C₀ a n) := by
    calc ∑ m ∈ sF, _ ≤ ∑ m ∈ sF,
          (∑' T : IncrementTree, if T.numNodes = m then
            T.weight * (T.countNearMin q : ℝ≥0∞) ^ p else 0) * K / Np :=
          Finset.sum_le_sum hper
      _ = (∑ m ∈ sF, ∑' T : IncrementTree, if T.numNodes = m then
            T.weight * (T.countNearMin q : ℝ≥0∞) ^ p else 0) * K / Np := by
          have h1 : ∑ m ∈ sF, (∑' T : IncrementTree, if T.numNodes = m then
              T.weight * (T.countNearMin q : ℝ≥0∞) ^ p else 0) * K / Np =
              (∑ m ∈ sF, (∑' T : IncrementTree, if T.numNodes = m then
                T.weight * (T.countNearMin q : ℝ≥0∞) ^ p else 0) * K) / Np :=
            (ENNReal.sum_div Np).symm
          rw [h1, ← Finset.sum_mul]
      _ ≤ ENNReal.ofReal (C₀ * (q : ℝ) ^ (4 * p - 2)) * K / Np := by
          gcongr
          exact sum_numNodes_countNearMin_pow_le p C₀ hsum n q hq1
      _ = ENNReal.ofReal ((n + 1 : ℝ) * volBound p C₀ a n) := by
          have hdenpos : 0 < (n : ℝ) ^ p := pow_pos hnR p
          unfold Np K q qNat volBound
          have hCq_nonneg :
              0 ≤ C₀ * ((Nat.ceil (2 * a / c (2 * n)) + 1 : ℕ) : ℝ) ^ (4 * p - 2) := by
            positivity
          rw [← ENNReal.ofReal_mul hCq_nonneg, ← ENNReal.ofReal_div_of_pos hdenpos]
          congr 1
          have hn1pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
          field_simp [hdenpos.ne', hn1pos.ne']
  -- averaging
  have hsF_nonempty : sF.Nonempty := ⟨n, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have hcard : sF.card = n + 1 := by
    simp [sF]
    omega
  have hsum_g : ∑ m ∈ sF, ENNReal.ofReal (volBound p C₀ a n) =
      ENNReal.ofReal ((n + 1 : ℝ) * volBound p C₀ a n) := by
    rw [Finset.sum_const, hcard, nsmul_eq_mul]
    have hnn : 0 ≤ volBound p C₀ a n := volBound_nonneg p C₀ a hC₀ n
    have hcast : ((n + 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((n + 1 : ℕ) : ℝ) := by
      rw [ENNReal.ofReal_natCast]
    rw [hcast, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    push_cast
    ring
  have hle_sum : ∑ m ∈ sF,
      ∫⁻ T : IncrementTreeWithEdges m,
        (volume {t : I | ∀ s : I,
          IncrementTreeWithEdges.scaledLabels T t ≤
            IncrementTreeWithEdges.scaledLabels T s + 2 * a}) ^ p
          ∂(uniformLaw (IncrementTreeWithEdges m) : Measure (IncrementTreeWithEdges m)) ≤
      ∑ m ∈ sF, ENNReal.ofReal (volBound p C₀ a n) := by
    rw [hsum_g]
    exact hsum_bound
  obtain ⟨m, hm, hle⟩ := ENNReal.exists_le_of_sum_le hsF_nonempty hle_sum
  exact ⟨m, (Finset.mem_Icc.mp hm).1, (Finset.mem_Icc.mp hm).2, hle⟩

/-! ### The cut-off function and its integral -/

private def chi (y : ℝ) : ℝ := min 1 (max 0 (2 - y))

private lemma chi_nonneg (y : ℝ) : 0 ≤ chi y := by
  unfold chi
  exact le_min (by norm_num) (le_max_left 0 (2 - y))

private lemma chi_le_one (y : ℝ) : chi y ≤ 1 := by
  unfold chi
  exact min_le_left _ _

private lemma chi_eq_one_of_le_one {y : ℝ} (hy : y ≤ 1) : chi y = 1 := by
  unfold chi
  rw [min_eq_left]
  exact le_max_of_le_right (by linarith)

private lemma chi_eq_zero_of_two_le {y : ℝ} (hy : 2 ≤ y) : chi y = 0 := by
  unfold chi
  have hmax : max 0 (2 - y) = 0 := max_eq_left (by linarith)
  rw [hmax, min_eq_right]
  norm_num

private lemma abs_chi_sub_le (y y' : ℝ) : |chi y - chi y'| ≤ |y - y'| := by
  unfold chi
  have h1 : |max 0 (2 - y) - max 0 (2 - y')| ≤ |(2 - y) - (2 - y')| := by
    have := abs_max_sub_max_le_max (0 : ℝ) (2 - y) 0 (2 - y')
    simpa using this
  have h2 : |min 1 (max 0 (2 - y)) - min 1 (max 0 (2 - y'))| ≤
      max |(1 : ℝ) - 1| |max 0 (2 - y) - max 0 (2 - y')| :=
    abs_min_sub_min_le_max 1 (max 0 (2 - y)) 1 (max 0 (2 - y'))
  have h3 : (2 - y) - (2 - y') = -(y - y') := by ring
  rw [h3, abs_neg] at h1
  refine le_trans h2 (le_trans ?_ h1)
  simp

private lemma continuous_chi : Continuous chi := by
  unfold chi
  fun_prop

private noncomputable def phi (a : ℝ) (z : C(I, ℝ)) : ℝ :=
  ∫ t : I, chi ((z t - minVal z) / a)

private lemma integrable_chi_eval {a : ℝ} (z : C(I, ℝ)) :
    Integrable (fun t : I => chi ((z t - minVal z) / a)) := by
  have hcont : Continuous (fun t : I => chi ((z t - minVal z) / a)) :=
    continuous_chi.comp (((z.continuous.sub continuous_const).div_const a))
  refine Integrable.of_bound hcont.aestronglyMeasurable 1 (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [chi_nonneg ((z t - minVal z) / a)],
    chi_le_one ((z t - minVal z) / a)⟩

private lemma phi_nonneg {a : ℝ} (z : C(I, ℝ)) : 0 ≤ phi a z :=
  integral_nonneg fun _ => chi_nonneg _

private lemma phi_le_one {a : ℝ} (z : C(I, ℝ)) : phi a z ≤ 1 := by
  have hint := integrable_chi_eval (a := a) z
  have hle : ∀ t : I, chi ((z t - minVal z) / a) ≤ (1 : ℝ) := fun t => chi_le_one _
  calc phi a z = ∫ t : I, chi ((z t - minVal z) / a) := rfl
    _ ≤ ∫ _t : I, (1 : ℝ) := by
        apply integral_mono hint (integrable_const 1) hle
    _ = 1 := by simp

private lemma abs_phi_sub_le {a : ℝ} (ha : 0 < a) (z z' : C(I, ℝ)) :
    |phi a z - phi a z'| ≤ (2 / a) * dist z z' := by
  have hint1 := integrable_chi_eval (a := a) z
  have hint2 := integrable_chi_eval (a := a) z'
  have hsub : phi a z - phi a z' =
      ∫ t : I, (chi ((z t - minVal z) / a) - chi ((z' t - minVal z') / a)) := by
    rw [phi, phi, ← integral_sub hint1 hint2]
  have hint_sub : Integrable (fun t : I =>
      chi ((z t - minVal z) / a) - chi ((z' t - minVal z') / a)) := hint1.sub hint2
  rw [hsub]
  refine le_trans (abs_integral_le_integral_abs) ?_
  have hpoint : ∀ t : I, |chi ((z t - minVal z) / a) - chi ((z' t - minVal z') / a)| ≤
      (2 / a) * dist z z' := by
    intro t
    have hchi := abs_chi_sub_le ((z t - minVal z) / a) ((z' t - minVal z') / a)
    have harg : |((z t - minVal z) / a) - ((z' t - minVal z') / a)| ≤
        (2 / a) * dist z z' := by
      have heq : ((z t - minVal z) / a) - ((z' t - minVal z') / a) =
          ((z t - z' t) + (minVal z' - minVal z)) / a := by field_simp; ring
      rw [heq, abs_div, abs_of_pos ha]
      have h1 : |z t - z' t| ≤ dist z z' := by
        have := ContinuousMap.dist_apply_le_dist (f := z) (g := z') t
        simpa [Real.dist_eq] using this
      have h2 : |minVal z' - minVal z| ≤ dist z z' := by
        have := abs_minVal_sub_le z z'
        rw [abs_sub_comm]
        exact this
      have htri : |(z t - z' t) + (minVal z' - minVal z)| ≤
          |z t - z' t| + |minVal z' - minVal z| := abs_add_le _ _
      rw [div_le_iff₀ ha]
      have hrhs : (2 / a * dist z z') * a = 2 * dist z z' := by
        field_simp [ha.ne']
      rw [hrhs]
      linarith [htri, h1, h2]
    exact le_trans hchi harg
  calc ∫ t : I, |chi ((z t - minVal z) / a) - chi ((z' t - minVal z') / a)|
      ≤ ∫ _t : I, (2 / a) * dist z z' := by
        apply integral_mono ?_ (integrable_const _) hpoint
        exact hint_sub.abs
    _ = (2 / a) * dist z z' := by simp

private lemma continuous_phi {a : ℝ} (ha : 0 < a) : Continuous (phi a) := by
  rw [Metric.continuous_iff]
  intro z ε hε
  refine ⟨ε * a / 2, by positivity, fun z' hz' => ?_⟩
  rw [Real.dist_eq]
  have h := abs_phi_sub_le ha z z'
  have hdist : dist z z' = dist z' z := dist_comm _ _
  have hlt : (2 / a) * dist z z' < ε := by
    rw [hdist]
    have hpos : 0 < 2 / a := by positivity
    have hmul := mul_lt_mul_of_pos_left hz' hpos
    have hcalc : (2 / a) * (ε * a / 2) = ε := by field_simp [ha.ne']
    linarith
  rw [abs_sub_comm] at h
  exact lt_of_le_of_lt h hlt

private def Jset (a : ℝ) (z : C(I, ℝ)) : Set I :=
  {t : I | ∀ s : I, z t ≤ z s + a}

private lemma measurableSet_Jset (a : ℝ) (z : C(I, ℝ)) : MeasurableSet (Jset a z) := by
  have h : Jset a z = {t : I | z t ≤ minVal z + a} := by
    ext t
    exact mem_J_iff z a t
  rw [h]
  exact (isClosed_le z.continuous continuous_const).measurableSet

private lemma volume_Jset_eq_ofReal (a : ℝ) (z : C(I, ℝ)) :
    volume (Jset a z) = ENNReal.ofReal (volume.real (Jset a z)) := by
  exact (MeasureTheory.ofReal_measureReal (μ := volume) (s := Jset a z)).symm

private lemma real_volume_Jset_le_phi {a : ℝ} (ha : 0 < a) (z : C(I, ℝ)) :
    volume.real (Jset a z) ≤ phi a z := by
  let f : I → ℝ := fun t => chi ((z t - minVal z) / a)
  have hmeas : MeasurableSet (Jset a z) := measurableSet_Jset a z
  have hpoint : ∀ t : I, (Jset a z).indicator (1 : I → ℝ) t ≤ f t := by
    intro t
    by_cases ht : t ∈ Jset a z
    · rw [Set.indicator_of_mem ht]
      change (1 : ℝ) ≤ chi ((z t - minVal z) / a)
      have hle : z t ≤ minVal z + a := (mem_J_iff z a t).mp ht
      have hratio : (z t - minVal z) / a ≤ 1 := by
        rw [div_le_one ha]; linarith
      rw [chi_eq_one_of_le_one hratio]
    · rw [Set.indicator_of_notMem ht]
      exact chi_nonneg _
  have hind_int : Integrable ((Jset a z).indicator (1 : I → ℝ)) := by
    refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun t => ?_)
    · exact (integrable_const (1 : ℝ)).indicator hmeas |>.aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      by_cases ht : t ∈ Jset a z
      · simp [Set.indicator_of_mem ht]
      · simp [Set.indicator_of_notMem ht]
  have hmono : ∫ t : I, (Jset a z).indicator (1 : I → ℝ) t ≤
      ∫ t : I, f t :=
    integral_mono hind_int (integrable_chi_eval (a := a) z) hpoint
  rw [integral_indicator_one hmeas] at hmono
  exact hmono

private lemma phi_le_real_volume_Jset {a : ℝ} (ha : 0 < a) (z : C(I, ℝ)) :
    phi a z ≤ volume.real (Jset (2 * a) z) := by
  let f : I → ℝ := fun t => chi ((z t - minVal z) / a)
  have hmeas : MeasurableSet (Jset (2 * a) z) := measurableSet_Jset (2 * a) z
  have hpoint : ∀ t : I, f t ≤ (Jset (2 * a) z).indicator (1 : I → ℝ) t := by
    intro t
    by_cases ht : t ∈ Jset (2 * a) z
    · rw [Set.indicator_of_mem ht]
      change chi ((z t - minVal z) / a) ≤ (1 : ℝ)
      exact chi_le_one _
    · rw [Set.indicator_of_notMem ht]
      change chi ((z t - minVal z) / a) ≤ 0
      have hnot : ¬ z t ≤ minVal z + 2 * a := by
        intro hle
        exact ht ((mem_J_iff z (2 * a) t).mpr hle)
      have hgt : minVal z + 2 * a < z t := lt_of_not_ge hnot
      have hratio : 2 < (z t - minVal z) / a := by
        rw [lt_div_iff₀ ha]; linarith
      rw [chi_eq_zero_of_two_le (le_of_lt hratio)]
  have hind_int : Integrable ((Jset (2 * a) z).indicator (1 : I → ℝ)) := by
    refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun t => ?_)
    · exact (integrable_const (1 : ℝ)).indicator hmeas |>.aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      by_cases ht : t ∈ Jset (2 * a) z
      · simp [Set.indicator_of_mem ht]
      · simp [Set.indicator_of_notMem ht]
  have hmono : ∫ t : I, f t ≤ ∫ t : I, (Jset (2 * a) z).indicator (1 : I → ℝ) t :=
    integral_mono (integrable_chi_eval (a := a) z) hind_int hpoint
  rw [integral_indicator_one hmeas] at hmono
  exact hmono

private lemma Jset_le_phi {a : ℝ} (ha : 0 < a) (z : C(I, ℝ)) :
    volume (Jset a z) ≤ ENNReal.ofReal (phi a z) := by
  rw [volume_Jset_eq_ofReal]
  exact ENNReal.ofReal_le_ofReal (real_volume_Jset_le_phi ha z)

private lemma phi_pow_le_Jset_pow {a : ℝ} (ha : 0 < a) (p : ℕ) (z : C(I, ℝ)) :
    ENNReal.ofReal ((phi a z) ^ p) ≤ (volume (Jset (2 * a) z)) ^ p := by
  have hphi_nonneg : 0 ≤ phi a z := phi_nonneg z
  have hvol_le : ENNReal.ofReal (phi a z) ≤ volume (Jset (2 * a) z) := by
    rw [volume_Jset_eq_ofReal]
    exact ENNReal.ofReal_le_ofReal (phi_le_real_volume_Jset ha z)
  calc ENNReal.ofReal ((phi a z) ^ p)
      = (ENNReal.ofReal (phi a z)) ^ p := ENNReal.ofReal_pow hphi_nonneg p
    _ ≤ (volume (Jset (2 * a) z)) ^ p := ENNReal.pow_le_pow_left hvol_le

private lemma Jset_pow_le_ofReal_phi_pow {a : ℝ} (ha : 0 < a) (p : ℕ) (z : C(I, ℝ)) :
    (volume (Jset a z)) ^ p ≤ ENNReal.ofReal ((phi a z) ^ p) := by
  have hvol_le : volume (Jset a z) ≤ ENNReal.ofReal (phi a z) := Jset_le_phi ha z
  calc (volume (Jset a z)) ^ p
      ≤ (ENNReal.ofReal (phi a z)) ^ p := ENNReal.pow_le_pow_left hvol_le
    _ = ENNReal.ofReal ((phi a z) ^ p) := (ENNReal.ofReal_pow (phi_nonneg z) p).symm

/-! ### Asymptotics of the volume bound -/

private lemma one_div_c {n : ℕ} (hn : 1 ≤ n) :
    1 / c (2 * n) = (16 / 9 : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by
  unfold c
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  push_cast
  have h1 : (9 : ℝ) / (8 * (2 * (n : ℝ))) = (9 / 16) / (n : ℝ) := by
    field_simp
    ring
  rw [h1, Real.div_rpow (by norm_num) (le_of_lt hnR)]
  rw [one_div_div, div_eq_mul_inv, mul_comm]
  congr 1
  rw [← Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 9 / 16)]
  congr 1
  norm_num

private lemma pow_quarter_eq {n : ℕ} (hn : 1 ≤ n) {p : ℕ} (hp : 1 ≤ p) :
    ((n : ℝ) ^ (1 / 4 : ℝ)) ^ (4 * p - 2) = (n : ℝ) ^ ((p : ℝ) - 1 / 2) := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 4 : ℝ)) (4 * p - 2)]
  rw [← Real.rpow_mul (le_of_lt hnR)]
  have hsub : ((4 * p - 2 : ℕ) : ℝ) = 4 * (p : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ 4 * p)]
    push_cast
    ring
  rw [hsub]
  congr 1
  ring

private lemma quarter_pow_ratio {n : ℕ} (hn : 1 ≤ n) {p : ℕ} (hp : 1 ≤ p) :
    (n : ℝ) ^ (3 / 2 : ℝ) * ((n : ℝ) ^ (1 / 4 : ℝ)) ^ (4 * p - 2) /
      (((n : ℝ) + 1) * (n : ℝ) ^ p) = (n : ℝ) / ((n : ℝ) + 1) := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [pow_quarter_eq hn hp]
  have h1 : (n : ℝ) ^ (3 / 2 : ℝ) * (n : ℝ) ^ ((p : ℝ) - 1 / 2) = (n : ℝ) ^ ((p : ℝ) + 1) := by
    rw [← Real.rpow_add hnR]
    congr 1
    ring
  have h2 : (n : ℝ) ^ ((p : ℝ) + 1) = (n : ℝ) ^ p * (n : ℝ) := by
    rw [Real.rpow_add hnR, Real.rpow_natCast, Real.rpow_one]
  rw [h1, h2]
  have hnpow_ne : (n : ℝ) ^ p ≠ 0 := pow_ne_zero p (ne_of_gt hnR)
  have hn1_ne : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hnpow_ne, hn1_ne]

private lemma qNat_le_of_large (a : ℝ) (ha : 0 < a) {n : ℕ} (hn : 1 ≤ n)
    (hlarge : (2 : ℝ) ≤ a * (n : ℝ) ^ (1 / 4 : ℝ)) :
    (qNat a n : ℝ) ≤ (2 * (16 / 9 : ℝ) ^ (1 / 4 : ℝ) + 1) * a * (n : ℝ) ^ (1 / 4 : ℝ) := by
  unfold qNat
  have hcpos : 0 < c (2 * n) := c_pos (by omega)
  have hx_nonneg : 0 ≤ 2 * a / c (2 * n) := div_nonneg (by positivity) (le_of_lt hcpos)
  have hceil : (Nat.ceil (2 * a / c (2 * n)) : ℝ) < 2 * a / c (2 * n) + 1 :=
    Nat.ceil_lt_add_one hx_nonneg
  have hc := one_div_c hn
  have hdiv : 2 * a / c (2 * n) =
      2 * a * ((16 / 9 : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) := by
    rw [div_eq_mul_one_div, hc]
  have hn4_nonneg : 0 ≤ (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by positivity) _
  push_cast
  have h1 : (Nat.ceil (2 * a / c (2 * n)) : ℝ) + 1 < 2 * a / c (2 * n) + 2 := by linarith
  have h2 : 2 * a / c (2 * n) + 2 ≤
      (2 * (16 / 9 : ℝ) ^ (1 / 4 : ℝ) + 1) * a * (n : ℝ) ^ (1 / 4 : ℝ) := by
    rw [hdiv]
    nlinarith [hlarge, hn4_nonneg]
  linarith

private lemma volBound_le_of_q_le {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n) {C₀ a K0 : ℝ}
    (hC₀ : 0 < C₀) (ha : 0 < a) (hK0 : 0 < K0)
    (hq : (qNat a n : ℝ) ≤ K0 * a * (n : ℝ) ^ (1 / 4 : ℝ)) :
    volBound p C₀ a n ≤ 8 * (2 : ℝ) ^ (3 / 2 : ℝ) * C₀ * K0 ^ (4 * p - 2) * a ^ (4 * p - 2) := by
  unfold volBound
  change 8 * (2 * (n : ℝ)) ^ (3 / 2 : ℝ) * C₀ * (qNat a n : ℝ) ^ (4 * p - 2) /
      (((n : ℝ) + 1) * (n : ℝ) ^ p) ≤ _
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hq0 : 0 ≤ (qNat a n : ℝ) := by positivity
  have hpowq : (qNat a n : ℝ) ^ (4 * p - 2) ≤
      (K0 * a * (n : ℝ) ^ (1 / 4 : ℝ)) ^ (4 * p - 2) :=
    pow_le_pow_left₀ hq0 hq _
  have h2n : (2 * (n : ℝ)) ^ (3 / 2 : ℝ) = (2 : ℝ) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) (le_of_lt hnR)]
  have hratio := quarter_pow_ratio hn hp
  calc 8 * (2 * (n : ℝ)) ^ (3 / 2 : ℝ) * C₀ * (qNat a n : ℝ) ^ (4 * p - 2) /
        (((n : ℝ) + 1) * (n : ℝ) ^ p)
      ≤ 8 * (2 * (n : ℝ)) ^ (3 / 2 : ℝ) * C₀ * (K0 * a * (n : ℝ) ^ (1 / 4 : ℝ)) ^ (4 * p - 2) /
          (((n : ℝ) + 1) * (n : ℝ) ^ p) := by
          gcongr
    _ = 8 * (2 : ℝ) ^ (3 / 2 : ℝ) * C₀ * K0 ^ (4 * p - 2) * a ^ (4 * p - 2) *
          ((n : ℝ) ^ (3 / 2 : ℝ) * ((n : ℝ) ^ (1 / 4 : ℝ)) ^ (4 * p - 2) /
            (((n : ℝ) + 1) * (n : ℝ) ^ p)) := by
          rw [h2n, mul_pow, mul_pow]
          field_simp [pow_ne_zero p (ne_of_gt hnR), (by positivity : ((n : ℝ) + 1) ≠ 0)]
    _ = 8 * (2 : ℝ) ^ (3 / 2 : ℝ) * C₀ * K0 ^ (4 * p - 2) * a ^ (4 * p - 2) *
          ((n : ℝ) / ((n : ℝ) + 1)) := by
          rw [hratio]
    _ ≤ 8 * (2 : ℝ) ^ (3 / 2 : ℝ) * C₀ * K0 ^ (4 * p - 2) * a ^ (4 * p - 2) := by
          have hcoef : 0 ≤ 8 * (2 : ℝ) ^ (3 / 2 : ℝ) * C₀ * K0 ^ (4 * p - 2) * a ^ (4 * p - 2) := by
            positivity
          have hfrac : (n : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
            rw [div_le_one (by positivity)]
            linarith
          nlinarith [mul_le_mul_of_nonneg_left hfrac hcoef]

private lemma volBound_eventually_le (p : ℕ) (hp : 1 ≤ p) (C₀ a : ℝ)
    (hC₀ : 0 < C₀) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop,
      volBound p C₀ a n ≤
        8 * (2 : ℝ) ^ (3 / 2 : ℝ) * C₀ * (2 * (16 / 9 : ℝ) ^ (1 / 4 : ℝ) + 1) ^ (4 * p - 2) *
          a ^ (4 * p - 2) := by
  have h1 : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp h1
  have h3 : Tendsto (fun n : ℕ => a * (n : ℝ) ^ (1 / 4 : ℝ)) atTop atTop :=
    h2.const_mul_atTop ha
  filter_upwards [h3.eventually (eventually_ge_atTop (2 : ℝ)), eventually_ge_atTop (1 : ℕ)]
    with n hlarge hn
  have hq := qNat_le_of_large a ha hn hlarge
  have hK0 : 0 < 2 * (16 / 9 : ℝ) ^ (1 / 4 : ℝ) + 1 := by positivity
  exact volBound_le_of_q_le hp hn hC₀ ha hK0 hq

private lemma lintegral_scaledCodeLaw_eq {n : ℕ}
    (F : (C(I, ℝ) × C(I, ℝ)) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ q, F q ∂(scaledCodeLaw n) =
      ∫⁻ T : IncrementTreeWithEdges n, F (IncrementTreeWithEdges.scaledCode T)
        ∂(uniformLaw (IncrementTreeWithEdges n) : Measure (IncrementTreeWithEdges n)) := by
  rw [scaledCodeLaw, ProbabilityMeasure.toMeasure_map]
  exact lintegral_map hF Measurable.of_discrete

/-- **Volume of the points of small label.** In a limit of rescaled codes, the volume of the set of
points whose label exceeds the least label by at most `a` has a moment of order `p` at most a
constant times `a ^ (4 * p - 2)`. -/
theorem IsScaledCodeLimit.exists_lintegral_volume_le (p : ℕ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧
      ∀ μ : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ)), IsScaledCodeLimit μ →
        ∀ a : ℝ, 0 < a →
          ∫⁻ q, volume {t : I | ∀ s, q.2 t ≤ q.2 s + a} ^ p
              ∂(μ : Measure (C(I, ℝ) × C(I, ℝ))) ≤
            ENNReal.ofReal (C * a ^ (4 * p - 2)) := by
  obtain ⟨C₀, hC₀pos, hC₀⟩ := exists_tsum_weight_mul_countNearMin_pow_le p hp
  let C : ℝ := 8 * (2 : ℝ) ^ (3 / 2 : ℝ) * C₀ *
    (2 * (16 / 9 : ℝ) ^ (1 / 4 : ℝ) + 1) ^ (4 * p - 2)
  have hCpos : 0 < C := by
    unfold C
    positivity
  refine ⟨C, hCpos, ?_⟩
  intro μ hμ a ha
  let gR : (C(I, ℝ) × C(I, ℝ)) → ℝ≥0 := fun q =>
    ⟨(phi a q.2) ^ p, pow_nonneg (phi_nonneg q.2) p⟩
  have hgR_cont : Continuous gR := by
    apply Continuous.subtype_mk
    exact ((continuous_phi ha).comp continuous_snd).pow p
  let g : (C(I, ℝ) × C(I, ℝ)) →ᵇ ℝ≥0 :=
    BoundedContinuousFunction.mkOfBound
      { toFun := gR
        continuous_toFun := hgR_cont }
      1 (fun q q' => by
        rw [NNReal.dist_eq]
        have hq0 : 0 ≤ (phi a q.2) ^ p := pow_nonneg (phi_nonneg q.2) p
        have hq1 : (phi a q.2) ^ p ≤ 1 := pow_le_one₀ (phi_nonneg q.2) (phi_le_one q.2)
        have hq'0 : 0 ≤ (phi a q'.2) ^ p := pow_nonneg (phi_nonneg q'.2) p
        have hq'1 : (phi a q'.2) ^ p ≤ 1 := pow_le_one₀ (phi_nonneg q'.2) (phi_le_one q'.2)
        change |(phi a q.2) ^ p - (phi a q'.2) ^ p| ≤ 1
        rw [abs_le]
        exact ⟨by linarith, by linarith⟩)
  have hg_val : ∀ q : C(I, ℝ) × C(I, ℝ),
      (g q : ℝ≥0∞) = ENNReal.ofReal ((phi a q.2) ^ p) := by
    intro q
    rw [← ENNReal.ofReal_coe_nnreal (p := g q)]
    congr 1
  let mfun : ℕ → ℕ := fun n =>
    if hn : 1 ≤ n then (exists_mean_bound p C₀ hC₀pos hC₀ a ha n hn).choose else 0
  have hm_ge : ∀ n : ℕ, n ≤ mfun n := by
    intro n
    by_cases hn : 1 ≤ n
    · have h := (exists_mean_bound p C₀ hC₀pos hC₀ a ha n hn).choose_spec
      simp only [mfun, dite_eq_left hn]
      exact h.1
    · have h0 : n = 0 := by omega
      subst h0
      simp [mfun]
  have hm_tendsto : Tendsto mfun atTop atTop := tendsto_atTop_mono hm_ge tendsto_id
  have hscaled_le : ∀ n (hn : 1 ≤ n),
      ∫⁻ q, (g q : ℝ≥0∞) ∂(scaledCodeLaw (mfun n)) ≤
        ENNReal.ofReal (volBound p C₀ a n) := by
    intro n hn
    obtain ⟨-, -, hmean⟩ := (exists_mean_bound p C₀ hC₀pos hC₀ a ha n hn).choose_spec
    have hmfun_eq : (exists_mean_bound p C₀ hC₀pos hC₀ a ha n hn).choose = mfun n := by
      simp only [mfun, dite_eq_left hn]
    rw [hmfun_eq] at hmean
    have hle_uniform : ∫⁻ q, (g q : ℝ≥0∞) ∂(scaledCodeLaw (mfun n)) ≤
        ∫⁻ T : IncrementTreeWithEdges (mfun n),
          (volume (Jset (2 * a) (IncrementTreeWithEdges.scaledLabels T))) ^ p
            ∂(uniformLaw (IncrementTreeWithEdges (mfun n)) :
              Measure (IncrementTreeWithEdges (mfun n))) := by
      rw [lintegral_scaledCodeLaw_eq (fun q => (g q : ℝ≥0∞))
        (measurable_coe_nnreal_ennreal.comp g.continuous.measurable)]
      apply lintegral_mono
      intro T
      change (g (IncrementTreeWithEdges.scaledCode T) : ℝ≥0∞) ≤
        volume (Jset (2 * a) (IncrementTreeWithEdges.scaledLabels T)) ^ p
      rw [hg_val (IncrementTreeWithEdges.scaledCode T)]
      exact phi_pow_le_Jset_pow ha p (IncrementTreeWithEdges.scaledLabels T)
    refine le_trans hle_uniform ?_
    simpa [Jset, IncrementTreeWithEdges.scaledCode] using hmean
  have hevent : ∀ᶠ n in atTop,
      ∫⁻ q, (g q : ℝ≥0∞) ∂(scaledCodeLaw (mfun n)) ≤
        ENNReal.ofReal (C * a ^ (4 * p - 2)) := by
    filter_upwards [volBound_eventually_le p hp C₀ a hC₀pos ha, eventually_ge_atTop 1]
      with n hvol hn
    refine le_trans (hscaled_le n hn) (ENNReal.ofReal_le_ofReal ?_)
    simpa [C] using hvol
  have hlim_scaled : Tendsto (fun n => scaledCodeLaw (mfun n)) atTop (𝓝 μ) :=
    hμ.tendsto.comp hm_tendsto
  have hlim_g : Tendsto (fun n => ∫⁻ q, (g q : ℝ≥0∞) ∂(scaledCodeLaw (mfun n))) atTop
      (𝓝 (∫⁻ q, (g q : ℝ≥0∞) ∂(μ : Measure (C(I, ℝ) × C(I, ℝ))))) :=
    (ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp hlim_scaled) g
  have hlim_le : ∫⁻ q, (g q : ℝ≥0∞) ∂(μ : Measure (C(I, ℝ) × C(I, ℝ))) ≤
      ENNReal.ofReal (C * a ^ (4 * p - 2)) :=
    le_of_tendsto hlim_g hevent
  have htarget_le :
      ∫⁻ q, volume {t : I | ∀ s : I, q.2 t ≤ q.2 s + a} ^ p
          ∂(μ : Measure (C(I, ℝ) × C(I, ℝ))) ≤
        ∫⁻ q, (g q : ℝ≥0∞) ∂(μ : Measure (C(I, ℝ) × C(I, ℝ))) := by
    apply lintegral_mono
    intro q
    change volume (Jset a q.2) ^ p ≤ (g q : ℝ≥0∞)
    rw [hg_val q]
    exact Jset_pow_le_ofReal_phi_pow ha p q.2
  exact le_trans htarget_le hlim_le

end BrownianMap

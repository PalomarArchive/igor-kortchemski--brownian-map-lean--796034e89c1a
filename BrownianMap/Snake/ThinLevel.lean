/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Geometry.AncestralLine
public import BrownianMap.Quadrangulations.LevelMass
public import BrownianMap.Quadrangulations.SubtreeCorners
public import BrownianMap.Snake.ScaledCode
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Thin levels in the limit and in the trees

If the ancestor of the point visited at time `q` and at height `h` in the tree coded by `(e, z)`
has a thin level at scale `δ`, then in every large tree whose code is close to `(e, z)`, the
subtree of some vertex at height `⌈h √(2 n)⌉` has a thin level.
-/

@[expose] public section

open Filter Topology MeasureTheory BGW BGW.ContinuumTrees.Coding
open scoped unitInterval

namespace BrownianMap

private lemma exists_subseq_eps_of_not_tendsto {α : Type*} [PseudoMetricSpace α]
    {u : ℕ → α} {a : α} (h : ¬ Tendsto u atTop (𝓝 a)) :
    ∃ ε > 0, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, ε ≤ dist (u (φ k)) a := by
  rw [Metric.tendsto_atTop] at h
  push Not at h
  obtain ⟨ε, hε, hfreq⟩ := h
  have hfreq' : ∃ᶠ n in atTop, ε ≤ dist (u n) a := by
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨n, hn, hP⟩ := hfreq N
    exact ⟨n, hn, hP⟩
  obtain ⟨φ, hφ, hP⟩ := extraction_of_frequently_atTop hfreq'
  exact ⟨ε, hε, φ, hφ, hP⟩

private noncomputable def gridPt (N : ℕ) (hN : 0 < N) (r : ℕ) (hr : r ≤ N) : I :=
  ⟨(r : ℝ) / N, by
    constructor
    · exact div_nonneg (Nat.cast_nonneg r) (Nat.cast_nonneg N)
    · rw [div_le_one (by exact_mod_cast hN)]
      exact_mod_cast hr⟩

private lemma gridPt_coe (N : ℕ) (hN : 0 < N) (r : ℕ) (hr : r ≤ N) :
    (gridPt N hN r hr : ℝ) = (r : ℝ) / N := rfl

private lemma mul_gridPt_coe (N : ℕ) (hN : 0 < N) (r : ℕ) (hr : r ≤ N) :
    (N : ℝ) * (gridPt N hN r hr : ℝ) = (r : ℝ) := by
  rw [gridPt_coe]
  have hNreal : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp [hNreal]

private lemma tent_eq_of_mem_Icc {x : ℝ} {r : ℕ} (h1 : (r : ℝ) ≤ x) (h2 : x ≤ (r : ℝ) + 1) :
    tent (x - r) = (r : ℝ) + 1 - x := by
  have habs : |x - r| = x - r := abs_of_nonneg (by linarith)
  unfold tent
  rw [habs]
  have hpos : 0 ≤ (r : ℝ) + 1 - x := by linarith
  have hEq : 1 - (x - (r : ℝ)) = (r : ℝ) + 1 - x := by ring
  rw [hEq]
  exact max_eq_right hpos

private lemma tent_eq_of_mem_Icc_succ {x : ℝ} {r : ℕ} (h1 : (r : ℝ) ≤ x)
    (h2 : x ≤ (r : ℝ) + 1) :
    tent (x - ((r + 1 : ℕ) : ℝ)) = x - r := by
  have hnonpos : x - ((r + 1 : ℕ) : ℝ) ≤ 0 := by push_cast; linarith
  have habs : |x - ((r + 1 : ℕ) : ℝ)| = ((r + 1 : ℕ) : ℝ) - x := by
    rw [abs_of_nonpos hnonpos]; ring
  unfold tent
  rw [habs]
  push_cast
  have hpos : 0 ≤ x - r := by linarith
  have hEq : 1 - ((r : ℝ) + 1 - x) = x - r := by ring
  rw [hEq]
  exact max_eq_right hpos

private lemma tent_eq_zero_of_lt {x : ℝ} {r i : ℕ} (h : i < r) (h1 : (r : ℝ) ≤ x) :
    tent (x - i) = 0 := by
  have hge : 1 ≤ x - i := by
    have : (i : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
    linarith
  unfold tent
  rw [abs_of_nonneg (by linarith : 0 ≤ x - i)]
  exact max_eq_left (by linarith)

private lemma tent_eq_zero_of_gt {x : ℝ} {r i : ℕ} (h : r + 1 < i)
    (h2 : x ≤ (r : ℝ) + 1) :
    tent (x - i) = 0 := by
  have hle : x - i ≤ -1 := by
    have : (r : ℝ) + 2 ≤ (i : ℝ) := by exact_mod_cast h
    linarith
  unfold tent
  rw [abs_of_nonpos (by linarith : x - i ≤ 0)]
  exact max_eq_left (by linarith)

private lemma interpolate_eq_affine (N : ℕ) (a : ℕ → ℝ) {r : ℕ} (hr : r < N) {s : I}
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
      have := tent_eq_of_mem_Icc (x := (N : ℝ) * (s : ℝ)) (r := r) h1 h2
      simpa [Nat.cast_add, Nat.cast_one] using this
    · congr 2
      have := tent_eq_of_mem_Icc_succ (x := (N : ℝ) * (s : ℝ)) (r := r) h1 h2
      simpa [Nat.cast_add, Nat.cast_one] using this
  · intro i hi hnot
    simp only [Finset.mem_insert, Finset.mem_singleton] at hnot
    push Not at hnot
    obtain ⟨hne1, hne2⟩ := hnot
    rcases lt_or_gt_of_ne hne1 with hlt | hgt
    · rw [tent_eq_zero_of_lt (r := r) (i := i) hlt h1, mul_zero]
    · have hgt' : r + 1 < i := by omega
      rw [tent_eq_zero_of_gt (r := r) (i := i) hgt' h2, mul_zero]

private lemma interpolate_ge_on_grid_interval {N k₀ k₁ : ℕ} {a : ℕ → ℝ} {c : ℝ} (hN : 0 < N)
    (hk₁ : k₁ ≤ N) (hk₀k₁ : k₀ ≤ k₁)
    (ha : ∀ i, k₀ ≤ i → i ≤ k₁ → c ≤ a i) :
    ∀ s : I, (gridPt N hN k₀ (hk₀k₁.trans hk₁)) ≤ s →
      s ≤ (gridPt N hN k₁ hk₁) → c ≤ interpolate N a s := by
  intro s hs0 hs1
  have hs0' : (k₀ : ℝ) ≤ (N : ℝ) * (s : ℝ) := by
    have h1 : (N : ℝ) * (gridPt N hN k₀ (hk₀k₁.trans hk₁) : ℝ) ≤
        (N : ℝ) * (s : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hs0) (Nat.cast_nonneg N)
    rwa [mul_gridPt_coe] at h1
  have hs1' : (N : ℝ) * (s : ℝ) ≤ (k₁ : ℝ) := by
    have h1 : (N : ℝ) * (s : ℝ) ≤
        (N : ℝ) * (gridPt N hN k₁ hk₁ : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hs1) (Nat.cast_nonneg N)
    rwa [mul_gridPt_coe] at h1
  by_cases hlt : (N : ℝ) * (s : ℝ) < (k₁ : ℝ)
  · let r := ⌊(N : ℝ) * (s : ℝ)⌋₊
    have hx0 : 0 ≤ (N : ℝ) * (s : ℝ) := le_trans (Nat.cast_nonneg k₀) hs0'
    have hrle : (r : ℝ) ≤ (N : ℝ) * (s : ℝ) := Nat.floor_le hx0
    have hrlt : (N : ℝ) * (s : ℝ) < (r : ℝ) + 1 := Nat.lt_floor_add_one _
    have hk₀r : k₀ ≤ r := (Nat.le_floor_iff hx0).mpr hs0'
    have hrk₁ : r < k₁ := by
      have : (r : ℝ) < (k₁ : ℝ) := by linarith [hrle, hlt]
      exact_mod_cast this
    have hr : r < N := by omega
    rw [interpolate_eq_affine N a hr hrle hrlt.le]
    have hw1 : 0 ≤ (r : ℝ) + 1 - (N : ℝ) * (s : ℝ) := by linarith
    have hw2 : 0 ≤ (N : ℝ) * (s : ℝ) - (r : ℝ) := by linarith
    have ha1 := ha r hk₀r (by omega)
    have ha2 := ha (r + 1) (by omega) (by omega)
    nlinarith
  · have hxeq : (N : ℝ) * (s : ℝ) = (k₁ : ℝ) := le_antisymm hs1' (le_of_not_gt hlt)
    rw [interpolate_apply_of_eq a hk₁ hxeq]
    exact ha k₁ (hk₀k₁.trans le_rfl) le_rfl

/-! ### gridPtOf -/

private noncomputable def gridPtOf (N r : ℕ) : I :=
  if h : 0 < N ∧ r ≤ N then gridPt N h.1 r h.2 else 0

private lemma gridPtOf_coe {N r : ℕ} (h : 0 < N ∧ r ≤ N) :
    (gridPtOf N r : ℝ) = (r : ℝ) / N := by
  simp [gridPtOf, h, gridPt_coe]

private lemma gridPtOf_eq_gridPt {N r : ℕ} (hN : 0 < N) (hr : r ≤ N) :
    gridPtOf N r = gridPt N hN r hr := by
  simp [gridPtOf, hN, hr]

private lemma tendsto_gridPtOf {N r : ℕ → ℕ} {t : I}
    (hN : ∀ᶠ j in atTop, 0 < N j) (hr : ∀ᶠ j in atTop, r j ≤ N j)
    (hlim : Tendsto (fun j => (r j : ℝ) / (N j : ℝ)) atTop (𝓝 (t : ℝ))) :
    Tendsto (fun j => gridPtOf (N j) (r j)) atTop (𝓝 t) := by
  rw [tendsto_subtype_rng]
  refine hlim.congr' ?_
  filter_upwards [hN, hr] with j hjN hjr
  exact (gridPtOf_coe ⟨hjN, hjr⟩).symm

private lemma tendsto_comp_eval {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {u : ℕ → C(X, ℝ)}
    {f : C(X, ℝ)} (hu : Tendsto u atTop (𝓝 f)) {x : ℕ → X} {a : X}
    (hx : Tendsto x atTop (𝓝 a)) :
    Tendsto (fun j => u j (x j)) atTop (𝓝 (f a)) := by
  have h1 : Tendsto (fun j => f (x j)) atTop (𝓝 (f a)) :=
    (f.continuous.tendsto a).comp hx
  rw [Metric.tendsto_atTop] at hu ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hu (ε / 2) (by positivity)
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp h1 (ε / 2) (by positivity)
  refine ⟨max N M, fun j hj => ?_⟩
  have hdist1 : dist (u j (x j)) (f (x j)) ≤ dist (u j) f :=
    ContinuousMap.dist_apply_le_dist (x j)
  have hdist2 : dist (f (x j)) (f a) < ε / 2 := hM j (le_trans (le_max_right _ _) hj)
  have hdist3 : dist (u j) f < ε / 2 := hN j (le_trans (le_max_left _ _) hj)
  calc dist (u j (x j)) (f a) ≤ dist (u j (x j)) (f (x j)) + dist (f (x j)) (f a) :=
        dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := by ring

/-! ### scaled contour helpers -/

private lemma contourHeights_add' (T : IncrementTree) (h c : ℕ) :
    IncrementTree.contourHeights T (h + c) =
      (IncrementTree.contourHeights T h).map (· + c) := by
  induction T generalizing h with
  | nil => simp [IncrementTree.contourHeights]
  | node ε t s iht ihs =>
      change (h + c) :: (IncrementTree.contourHeights t (h + c + 1) ++
        IncrementTree.contourHeights s (h + c)) =
        (h :: (IncrementTree.contourHeights t (h + 1) ++
          IncrementTree.contourHeights s h)).map (· + c)
      simp only [List.map_cons, List.map_append]
      have h1 : h + c + 1 = (h + 1) + c := by omega
      rw [h1, iht, ihs]

private lemma getD_contourHeights_add' (T : IncrementTree) (h c i : ℕ)
    (hi : i < (IncrementTree.contourHeights T h).length) :
    (IncrementTree.contourHeights T (h + c)).getD i 0 =
      (IncrementTree.contourHeights T h).getD i 0 + c := by
  rw [contourHeights_add']
  have hlen : ((IncrementTree.contourHeights T h).map (· + c)).length =
      (IncrementTree.contourHeights T h).length := by simp
  rw [List.getD_eq_getElem ((IncrementTree.contourHeights T h).map (· + c)) 0 (by rwa [hlen])]
  rw [List.getD_eq_getElem (IncrementTree.contourHeights T h) 0 hi]
  simp

private lemma getD_contourHeights_zero (T : IncrementTree) :
    (IncrementTree.contourHeights T 0).getD 0 0 = 0 := by
  cases T <;> simp [IncrementTree.contourHeights]

private lemma getD_contourHeights_node_t' (ε : SignType) (t s : IncrementTree) {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ 2 * t.numNodes + 1) :
    (IncrementTree.contourHeights (BinaryTree.node ε t s) 0).getD i 0 =
      (IncrementTree.contourHeights t 0).getD (i - 1) 0 + 1 := by
  have hnode : IncrementTree.contourHeights (BinaryTree.node ε t s) 0 =
      0 :: ((IncrementTree.contourHeights t 0).map (· + 1) ++
        IncrementTree.contourHeights s 0) := by
    change 0 :: (IncrementTree.contourHeights t (0 + 1) ++
      IncrementTree.contourHeights s 0) = _
    rw [zero_add, contourHeights_add' t 0 1]
  rw [hnode]
  have hi_eq : i = (i - 1) + 1 := by omega
  have hL : (0 :: ((IncrementTree.contourHeights t 0).map (· + 1) ++
      IncrementTree.contourHeights s 0)).getD i 0 =
      ((IncrementTree.contourHeights t 0).map (· + 1) ++
        IncrementTree.contourHeights s 0).getD (i - 1) 0 := by
    conv_lhs => rw [hi_eq]
    rw [List.getD_cons_succ]
  rw [hL]
  have hlen : ((IncrementTree.contourHeights t 0).map (· + 1)).length =
      2 * t.numNodes + 1 := by
    simp [IncrementTree.length_contourHeights]
  have hlt : i - 1 < ((IncrementTree.contourHeights t 0).map (· + 1)).length := by
    rw [hlen]; omega
  rw [List.getD_append _ _ _ _ hlt]
  have hd : ((IncrementTree.contourHeights t 0).map (· + 1)).getD (i - 1) 0 =
      ((IncrementTree.contourHeights t 0).map (· + 1)).getD (i - 1) 1 := by
    rw [List.getD_eq_getElem _ 0 hlt, List.getD_eq_getElem _ 1 (by simpa using hlt)]
  rw [hd, List.getD_map]

private lemma getD_contourHeights_node_s' (ε : SignType) (t s : IncrementTree) {i : ℕ}
    (hi : 2 * t.numNodes + 2 ≤ i) :
    (IncrementTree.contourHeights (BinaryTree.node ε t s) 0).getD i 0 =
      (IncrementTree.contourHeights s 0).getD (i - (2 * t.numNodes + 2)) 0 := by
  have hnode : IncrementTree.contourHeights (BinaryTree.node ε t s) 0 =
      0 :: ((IncrementTree.contourHeights t 0).map (· + 1) ++
        IncrementTree.contourHeights s 0) := by
    change 0 :: (IncrementTree.contourHeights t (0 + 1) ++
      IncrementTree.contourHeights s 0) = _
    rw [zero_add, contourHeights_add' t 0 1]
  rw [hnode]
  have hi_eq : i = (i - 1) + 1 := by omega
  have hL : (0 :: ((IncrementTree.contourHeights t 0).map (· + 1) ++
      IncrementTree.contourHeights s 0)).getD i 0 =
      ((IncrementTree.contourHeights t 0).map (· + 1) ++
        IncrementTree.contourHeights s 0).getD (i - 1) 0 := by
    conv_lhs => rw [hi_eq]
    rw [List.getD_cons_succ]
  rw [hL]
  have hlen : ((IncrementTree.contourHeights t 0).map (· + 1)).length =
      2 * t.numNodes + 1 := by
    simp [IncrementTree.length_contourHeights]
  have hle : ((IncrementTree.contourHeights t 0).map (· + 1)).length ≤ i - 1 := by
    rw [hlen]; omega
  rw [List.getD_append_right _ _ _ _ hle]
  have hidx : i - 1 - ((IncrementTree.contourHeights t 0).map (· + 1)).length =
      i - (2 * t.numNodes + 2) := by rw [hlen]; omega
  rw [hidx]

private lemma getD_contourHeights_last (T : IncrementTree) :
    (IncrementTree.contourHeights T 0).getD (2 * T.numNodes) 0 = 0 := by
  induction T with
  | nil => simp [IncrementTree.contourHeights]
  | node ε t s iht ihs =>
      simp only [BinaryTree.numNodes]
      have hi : 2 * (t.numNodes + s.numNodes + 1) =
          (2 * t.numNodes + 2) + 2 * s.numNodes := by omega
      rw [hi]
      rw [getD_contourHeights_node_s' ε t s (by omega)]
      have hidx : (2 * t.numNodes + 2) + 2 * s.numNodes - (2 * t.numNodes + 2) =
          2 * s.numNodes := by omega
      rw [hidx]
      exact ihs

private lemma contourHeights_step (T : IncrementTree) :
    ∀ i < 2 * T.numNodes,
      (IncrementTree.contourHeights T 0).getD (i + 1) 0 =
          (IncrementTree.contourHeights T 0).getD i 0 + 1 ∨
        (IncrementTree.contourHeights T 0).getD i 0 =
          (IncrementTree.contourHeights T 0).getD (i + 1) 0 + 1 := by
  induction T with
  | nil =>
      intro i hi
      simp only [BinaryTree.numNodes, Nat.mul_zero] at hi
      omega
  | node ε t s iht ihs =>
      intro i hi
      simp only [BinaryTree.numNodes] at hi
      by_cases h0 : i = 0
      · subst h0
        left
        rw [getD_contourHeights_node_t' ε t s (i := 1) (by omega) (by omega)]
        have e0 : 1 - 1 = 0 := by omega
        rw [e0]
        have hz := getD_contourHeights_zero t
        rw [hz, getD_contourHeights_zero (BinaryTree.node ε t s)]
      · by_cases hmid : i ≤ 2 * t.numNodes
        · have h1 := getD_contourHeights_node_t' ε t s (i := i) (by omega) (by omega)
          have h2 := getD_contourHeights_node_t' ε t s (i := i + 1) (by omega) (by omega)
          have e1 : i - 1 + 1 = i := by omega
          have e2 : i + 1 - 1 = i := by omega
          rw [h1, h2, e2]
          have hrec := iht (i - 1) (by omega)
          rw [e1] at hrec
          omega
        · by_cases hbound : i = 2 * t.numNodes + 1
          · subst hbound
            right
            rw [getD_contourHeights_node_t' ε t s (i := 2 * t.numNodes + 1) (by omega) (by omega)]
            have hlast := getD_contourHeights_last t
            have hidx : 2 * t.numNodes + 1 - 1 = 2 * t.numNodes := by omega
            rw [hidx, hlast]
            rw [getD_contourHeights_node_s' ε t s (i := 2 * t.numNodes + 2) (by omega)]
            have hzero : 2 * t.numNodes + 2 - (2 * t.numNodes + 2) = 0 := by omega
            rw [hzero, getD_contourHeights_zero s]
          · have hi2 : 2 * t.numNodes + 2 ≤ i := by omega
            have h1 := getD_contourHeights_node_s' ε t s (i := i) hi2
            have h2 := getD_contourHeights_node_s' ε t s (i := i + 1) (by omega)
            rw [h1, h2]
            have hidx : (i + 1) - (2 * t.numNodes + 2) =
                (i - (2 * t.numNodes + 2)) + 1 := by omega
            rw [hidx]
            have hrec := ihs (i - (2 * t.numNodes + 2)) (by omega)
            omega

private lemma exists_eq_of_step {H : ℕ → ℕ} {i j B : ℕ} (hij : i ≤ j)
    (hstep : ∀ r, i ≤ r → r < j → H r ≤ H (r + 1) + 1 ∧ H (r + 1) ≤ H r + 1)
    (hi : H i ≤ B) (hj : B ≤ H j) : ∃ r, i ≤ r ∧ r ≤ j ∧ H r = B := by
  let S : Finset ℕ := (Finset.Icc i j).filter fun r => B ≤ H r
  have hne : S.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hij, le_rfl⟩, hj⟩⟩
  let r := S.min' hne
  have hrS : r ∈ S := Finset.min'_mem S hne
  have hrI : i ≤ r ∧ r ≤ j := Finset.mem_Icc.mp (Finset.mem_filter.mp hrS).1
  have hrB : B ≤ H r := (Finset.mem_filter.mp hrS).2
  refine ⟨r, hrI.1, hrI.2, ?_⟩
  by_cases hri : r = i
  · rw [hri] at hrB ⊢
    exact le_antisymm hi hrB
  · have hmin : IsLeast (↑S) (S.min' hne) := S.isLeast_min' hne
    have hrgt : i < r := lt_of_le_of_ne hrI.1 (Ne.symm hri)
    have hprev_not : r - 1 ∉ S := by
      intro hmem
      have := hmin.2 hmem
      omega
    have hprev : r - 1 ∈ Finset.Icc i j := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hnotB : ¬ B ≤ H (r - 1) := fun h => hprev_not (Finset.mem_filter.mpr ⟨hprev, h⟩)
    have hltB : H (r - 1) < B := lt_of_not_ge hnotB
    have hstep' := hstep (r - 1) (by omega) (by omega)
    have hsucc : r - 1 + 1 = r := by omega
    rw [hsucc] at hstep'
    omega

private lemma exists_last_eq_of_step {H : ℕ → ℕ} {k₀ w B : ℕ} (hk : k₀ ≤ w)
    (hstep : ∀ r, k₀ ≤ r → r < w → H r ≤ H (r + 1) + 1 ∧ H (r + 1) ≤ H r + 1)
    (h0 : H k₀ ≤ B) (hw : B ≤ H w) :
    ∃ g, k₀ ≤ g ∧ g ≤ w ∧ H g = B ∧ ∀ r, g ≤ r → r ≤ w → B ≤ H r := by
  obtain ⟨r0, hr0⟩ := exists_eq_of_step hk hstep h0 hw
  let S : Finset ℕ := (Finset.Icc k₀ w).filter fun r => H r = B
  have hne : S.Nonempty :=
    ⟨r0, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr0.1, hr0.2.1⟩, hr0.2.2⟩⟩
  let g := S.max' hne
  have hgS : g ∈ S := Finset.max'_mem S hne
  have hgI : k₀ ≤ g ∧ g ≤ w := Finset.mem_Icc.mp (Finset.mem_filter.mp hgS).1
  have hgB : H g = B := (Finset.mem_filter.mp hgS).2
  refine ⟨g, hgI.1, hgI.2, hgB, ?_⟩
  intro r hgr hrw
  by_contra hnot
  have hlt : H r < B := lt_of_not_ge hnot
  have hstep' : ∀ q, r ≤ q → q < w → H q ≤ H (q + 1) + 1 ∧ H (q + 1) ≤ H q + 1 :=
    fun q hq1 hq2 => hstep q (hgI.1.trans (hgr.trans hq1)) hq2
  obtain ⟨r', hr'⟩ := exists_eq_of_step (i := r) (j := w) hrw hstep' hlt.le hw
  have hr'g : g < r' := by
    by_contra hge
    have hle : r' ≤ g := le_of_not_gt hge
    have hmem : r' ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hgI.1.trans (hgr.trans hr'.1), hr'.2.1⟩, hr'.2.2⟩
    have hEq : r' = g := le_antisymm hle (hgr.trans hr'.1)
    have hrg : r = g := le_antisymm (hEq ▸ hr'.1) hgr
    rw [hrg] at hlt
    rw [hrg] at hr'
    omega
  have hmem : r' ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hgI.1.trans (hgr.trans hr'.1), hr'.2.1⟩, hr'.2.2⟩
  have hmax : IsGreatest (↑S) (S.max' hne) := S.isGreatest_max' hne
  have hle' : r' ≤ g := hmax.2 hmem
  omega

private lemma scaledContour_eq_interpolate {n : ℕ} (T : IncrementTreeWithEdges n) :
    T.scaledContour = (√(2 * (n : ℝ)))⁻¹ • interpolate (2 * n)
      (fun i => ((T.1.contourHeights 0).getD i 0 : ℝ)) := by
  rw [IncrementTreeWithEdges.scaledContour, IncrementTreeWithEdges.contourFunction_plane]

private lemma scaledContour_ge_on_grid_interval {n : ℕ} (hn : 0 < 2 * n)
    (T : IncrementTreeWithEdges n) {k₀ k₁ : ℕ} {h : ℝ} (hk₁ : k₁ ≤ 2 * n) (hk₀k₁ : k₀ ≤ k₁)
    (ha : ∀ i, k₀ ≤ i → i ≤ k₁ → h * √(2 * (n : ℝ)) ≤ ((T.1.contourHeights 0).getD i 0 : ℝ)) :
    ∀ s : I, (gridPt (2 * n) hn k₀ (hk₀k₁.trans hk₁)) ≤ s →
      s ≤ (gridPt (2 * n) hn k₁ hk₁) → h ≤ T.scaledContour s := by
  intro s hs0 hs1
  have hle := interpolate_ge_on_grid_interval (N := 2 * n)
    (a := fun i => ((T.1.contourHeights 0).getD i 0 : ℝ)) (c := h * √(2 * (n : ℝ)))
    hn hk₁ hk₀k₁ ha s hs0 hs1
  rw [scaledContour_eq_interpolate, ContinuousMap.smul_apply, smul_eq_mul]
  have hsqrt_pos : 0 < √(2 * (n : ℝ)) := by
    have : (0 : ℝ) < 2 * n := by exact_mod_cast hn
    exact Real.sqrt_pos.mpr this
  calc h = (√(2 * (n : ℝ)))⁻¹ * (h * √(2 * (n : ℝ))) := by
        rw [mul_comm h (√(2 * (n : ℝ))), ← mul_assoc, inv_mul_cancel₀ hsqrt_pos.ne', one_mul]
    _ ≤ (√(2 * (n : ℝ)))⁻¹ * interpolate (2 * n) _ s :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hsqrt_pos.le)

private lemma scaledContour_mul_sqrt {n : ℕ} (hn : 0 < 2 * n) (T : IncrementTreeWithEdges n)
    {i : ℕ} (hi : i ≤ 2 * n) {s : I} (hs : (2 * n : ℝ) * (s : ℝ) = i) :
    √(2 * (n : ℝ)) * T.scaledContour s = ((T.1.contourHeights 0).getD i 0 : ℝ) := by
  have hs' : ((2 * n : ℕ) : ℝ) * (s : ℝ) = (i : ℝ) := by
    push_cast
    exact hs
  rw [IncrementTreeWithEdges.scaledContour_apply_of_eq T hi hs']
  have hsqrt : √(2 * (n : ℝ)) ≠ 0 := by
    have : (0 : ℝ) < 2 * n := by exact_mod_cast hn
    exact (Real.sqrt_pos.mpr this).ne'
  field_simp [hsqrt]

private lemma c_n_eq {n : ℕ} (hn : 0 < n) :
    (9 / (8 * (n : ℝ)) : ℝ) ^ (1 / 4 : ℝ) =
      ((9 / 8 : ℝ) ^ (1 / 4 : ℝ)) / ((n : ℝ) ^ (1 / 4 : ℝ)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h9 : (0 : ℝ) ≤ 9 / 8 := by norm_num
  rw [show (9 : ℝ) / (8 * n) = (9 / 8) * (n : ℝ)⁻¹ by field_simp]
  rw [Real.mul_rpow h9 (inv_nonneg.mpr hn0.le), Real.inv_rpow hn0.le]
  ring

private lemma K_pow_four {n : ℕ} (hn : 0 < n) :
    (((n : ℝ) ^ (1 / 4 : ℝ)) ^ 4) = (n : ℝ) := by
  have hn0 : (0 : ℝ) ≤ n := by positivity
  rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hn0]
  norm_num

/-! ### More helpers -/

private lemma tendsto_eval_fixed {u : ℕ → C(I, ℝ)} {f : C(I, ℝ)}
    (hu : Tendsto u atTop (𝓝 f)) (s : I) :
    Tendsto (fun j => u j s) atTop (𝓝 (f s)) :=
  tendsto_comp_eval hu tendsto_const_nhds

private lemma gridPtOf_mono {N a b : ℕ} (hN : 0 < N) (hab : a ≤ b) (hb : b ≤ N) :
    gridPtOf N a ≤ gridPtOf N b := by
  rw [gridPtOf_eq_gridPt hN (hab.trans hb), gridPtOf_eq_gridPt hN hb]
  change (a : ℝ) / N ≤ (b : ℝ) / N
  exact div_le_div_of_nonneg_right (by exact_mod_cast hab) (Nat.cast_nonneg N)

private lemma intervalMin_ge_of_grid_interval
    {e : C(I, ℝ)} {q t : I} {h : ℝ} (hq : h ≤ e q)
    {N : ℕ → ℕ}
    {eJ : ℕ → C(I, ℝ)} (he : Tendsto eJ atTop (𝓝 e))
    {k k₀ r hiEnd : ℕ → ℕ}
    (hk : Tendsto (fun j => (k j : ℝ) / (N j)) atTop (𝓝 (q : ℝ)))
    (hr : Tendsto (fun j => (r j : ℝ) / (N j)) atTop (𝓝 (t : ℝ)))
    (hNpos : ∀ᶠ j in atTop, 0 < N j)
    (hk₀k : ∀ᶠ j in atTop, k₀ j ≤ k j) (hk_hi : ∀ᶠ j in atTop, k j ≤ hiEnd j)
    (hk₀r : ∀ᶠ j in atTop, k₀ j ≤ r j) (hr_hi : ∀ᶠ j in atTop, r j ≤ hiEnd j)
    (hhi_N : ∀ᶠ j in atTop, hiEnd j ≤ N j)
    (h_ge : ∀ᶠ j in atTop, ∀ s : I, gridPtOf (N j) (k₀ j) ≤ s →
      s ≤ gridPtOf (N j) (hiEnd j) → h ≤ eJ j s) :
    h ≤ intervalMin e q t := by
  have hr_N : ∀ᶠ j in atTop, r j ≤ N j := by
    filter_upwards [hr_hi, hhi_N] with j h1 h2; exact h1.trans h2
  have hk_N : ∀ᶠ j in atTop, k j ≤ N j := by
    filter_upwards [hk_hi, hhi_N] with j h1 h2; exact h1.trans h2
  have hk₀_N : ∀ᶠ j in atTop, k₀ j ≤ N j := by
    filter_upwards [hk₀k, hk_N] with j h1 h2; exact h1.trans h2
  have hgrid_r : Tendsto (fun j => gridPtOf (N j) (r j)) atTop (𝓝 t) :=
    tendsto_gridPtOf hNpos hr_N hr
  have h_between : ∀ s : I, ((q < s ∧ s < t) ∨ (t < s ∧ s < q)) → h ≤ e s := by
    intro s hs
    have hlt : ∀ᶠ j in atTop, gridPtOf (N j) (k₀ j) < s ∧ s < gridPtOf (N j) (hiEnd j) := by
      have hk₀_lt : ∀ᶠ j in atTop, (gridPtOf (N j) (k₀ j) : ℝ) < (s : ℝ) := by
        rcases hs with ⟨hqs, _⟩ | ⟨hts, _⟩
        · have hlt' : ∀ᶠ j in atTop, (k j : ℝ) / (N j) < (s : ℝ) :=
            hk.eventually_lt tendsto_const_nhds (show (q : ℝ) < (s : ℝ) from hqs)
          filter_upwards [hlt', hNpos, hk₀k, hk_N] with j hj hjN hj1 hj2
          have h1 : (k₀ j : ℝ) / (N j) ≤ (k j : ℝ) / (N j) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hj1) (Nat.cast_nonneg _)
          rw [gridPtOf_coe (N := N j) (r := k₀ j) ⟨hjN, hj1.trans hj2⟩]
          exact lt_of_le_of_lt h1 hj
        · have hlt' : ∀ᶠ j in atTop, (r j : ℝ) / (N j) < (s : ℝ) :=
            hr.eventually_lt tendsto_const_nhds (show (t : ℝ) < (s : ℝ) from hts)
          filter_upwards [hlt', hNpos, hk₀r, hr_N] with j hj hjN hj1 hj2
          have h1 : (k₀ j : ℝ) / (N j) ≤ (r j : ℝ) / (N j) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hj1) (Nat.cast_nonneg _)
          rw [gridPtOf_coe (N := N j) (r := k₀ j) ⟨hjN, hj1.trans hj2⟩]
          exact lt_of_le_of_lt h1 hj
      have hhi_gt : ∀ᶠ j in atTop, (s : ℝ) < (gridPtOf (N j) (hiEnd j) : ℝ) := by
        rcases hs with ⟨_, hst⟩ | ⟨_, hsq⟩
        · have hlt' : ∀ᶠ j in atTop, (s : ℝ) < (r j : ℝ) / (N j) :=
            tendsto_const_nhds.eventually_lt hr (show (s : ℝ) < (t : ℝ) from hst)
          filter_upwards [hlt', hNpos, hr_hi, hhi_N] with j hj hjN hj1 hj2
          have h1 : (r j : ℝ) / (N j) ≤ (hiEnd j : ℝ) / (N j) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hj1) (Nat.cast_nonneg _)
          rw [gridPtOf_coe (N := N j) (r := hiEnd j) ⟨hjN, hj2⟩]
          exact lt_of_lt_of_le hj h1
        · have hlt' : ∀ᶠ j in atTop, (s : ℝ) < (k j : ℝ) / (N j) :=
            tendsto_const_nhds.eventually_lt hk (show (s : ℝ) < (q : ℝ) from hsq)
          filter_upwards [hlt', hNpos, hk_hi, hhi_N] with j hj hjN hj1 hj2
          have h1 : (k j : ℝ) / (N j) ≤ (hiEnd j : ℝ) / (N j) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hj1) (Nat.cast_nonneg _)
          rw [gridPtOf_coe (N := N j) (r := hiEnd j) ⟨hjN, hj2⟩]
          exact lt_of_lt_of_le hj h1
      filter_upwards [hk₀_lt, hhi_gt] with j hj1 hj2
      exact ⟨lt_of_lt_of_le (by exact_mod_cast hj1) le_rfl, by exact_mod_cast hj2⟩
    have hge_ev : ∀ᶠ j in atTop, h ≤ eJ j s := by
      filter_upwards [h_ge, hlt] with j hjge hjlt
      exact hjge s hjlt.1.le hjlt.2.le
    exact ge_of_tendsto (tendsto_eval_fixed he s) hge_ev
  have h_at_t : h ≤ e t := by
    have hge_ev : ∀ᶠ j in atTop, h ≤ eJ j (gridPtOf (N j) (r j)) := by
      filter_upwards [h_ge, hNpos, hk₀r, hr_N, hr_hi, hhi_N] with j hjge hjN hj1 hj2 hj3 hj4
      exact hjge _ (gridPtOf_mono hjN hj1 hj2) (gridPtOf_mono hjN hj3 hj4)
    exact ge_of_tendsto (tendsto_comp_eval he hgrid_r) hge_ev
  apply le_intervalMin
  intro s hs
  rcases eq_or_ne q t with rfl | hqt
  · have hs' : s = q := by simpa [Set.uIcc_self] using hs
    rw [hs']; exact hq
  · rcases lt_or_gt_of_ne hqt with hqt_lt | hqt_gt
    · rw [Set.uIcc_of_le hqt_lt.le] at hs
      obtain ⟨hsq, hst⟩ := hs
      by_cases h1 : s = q
      · rw [h1]; exact hq
      · by_cases h2 : s = t
        · rw [h2]; exact h_at_t
        · exact h_between s (Or.inl ⟨lt_of_le_of_ne hsq (Ne.symm h1), lt_of_le_of_ne hst h2⟩)
    · rw [Set.uIcc_of_ge hqt_gt.le] at hs
      obtain ⟨hst, hsq⟩ := hs
      by_cases h1 : s = q
      · rw [h1]; exact hq
      · by_cases h2 : s = t
        · rw [h2]; exact h_at_t
        · exact h_between s (Or.inr ⟨lt_of_le_of_ne hst (Ne.symm h2), lt_of_le_of_ne hsq h1⟩)

private lemma eventually_scaledContour_lt
    {e : C(I, ℝ)} {h : ℝ} {n : ℕ → ℕ} {T : ∀ j, IncrementTreeWithEdges (n j)}
    (he : Tendsto (fun j => (T j).scaledContour) atTop (𝓝 e))
    {κ : ℝ} (hκ : 0 < κ) (hκe : ∀ t : I, (t : ℝ) ≤ 2 * κ → e t < h) :
    ∀ᶠ j in atTop, ∀ t : I, (t : ℝ) ≤ 2 * κ → (T j).scaledContour t < h := by
  let K : Set I := {t : I | (t : ℝ) ≤ 2 * κ}
  have hKclosed : IsClosed K := isClosed_le continuous_subtype_val continuous_const
  have hKcompact : IsCompact K := hKclosed.isCompact
  have hKne : K.Nonempty := ⟨0, by change (0 : ℝ) ≤ 2 * κ; positivity⟩
  obtain ⟨t₀, ht₀K, ht₀max⟩ := hKcompact.exists_isMaxOn hKne e.continuous.continuousOn
  have ht₀lt : e t₀ < h := hκe t₀ ht₀K
  have hε : 0 < (h - e t₀) / 2 := by linarith
  have hdist : ∀ᶠ j in atTop, dist (T j).scaledContour e < (h - e t₀) / 2 :=
    he.eventually (Metric.ball_mem_nhds e hε)
  filter_upwards [hdist] with j hj t ht
  have hdist : dist ((T j).scaledContour t) (e t) ≤ dist (T j).scaledContour e :=
    ContinuousMap.dist_apply_le_dist t
  have hle : (T j).scaledContour t - e t ≤ dist (T j).scaledContour e := by
    calc (T j).scaledContour t - e t ≤ |(T j).scaledContour t - e t| := le_abs_self _
      _ = dist ((T j).scaledContour t) (e t) := by rw [Real.dist_eq]
      _ ≤ dist (T j).scaledContour e := hdist
  have h3 : e t ≤ e t₀ := ht₀max ht
  have hlt : (T j).scaledContour t - e t < (h - e t₀) / 2 := lt_of_le_of_lt hle hj
  linarith

private lemma tendsto_of_subseq_eq
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [FirstCountableTopology X]
    {Y : Type*} [PseudoMetricSpace Y] {u : ℕ → X} {g : X → Y} (hg : Continuous g)
    {y₀ : Y} (h : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ b : X,
      Tendsto (u ∘ φ) atTop (𝓝 b) → g b = y₀) :
    Tendsto (fun j => g (u j)) atTop (𝓝 y₀) := by
  by_contra hnot
  obtain ⟨ε, hε, φ, hφ, hdist⟩ :=
    exists_subseq_eps_of_not_tendsto (show ¬ Tendsto (fun j => g (u j)) atTop (𝓝 y₀) from hnot)
  obtain ⟨b, ψ, hψ, hb⟩ := CompactSpace.tendsto_subseq (u ∘ φ)
  have hcomp : Tendsto ((u ∘ φ) ∘ ψ) atTop (𝓝 b) := hb
  have hgb : g b = y₀ := h (φ ∘ ψ) (hφ.comp hψ) b hcomp
  have hlim : Tendsto (fun k => g (((u ∘ φ) ∘ ψ) k)) atTop (𝓝 (g b)) :=
    (hg.tendsto b).comp hcomp
  have hld : Tendsto (fun k => dist (g (((u ∘ φ) ∘ ψ) k)) (g b)) atTop (𝓝 0) := by
    simpa [dist_self] using Tendsto.dist hlim (tendsto_const_nhds (x := g b))
  have hge : ∀ k, ε ≤ dist (g (((u ∘ φ) ∘ ψ) k)) (g b) := by
    intro k
    have := hdist (ψ k)
    simpa [Function.comp_apply, hgb] using this
  have : (0 : ℝ) < ε := hε
  have hcontra := Tendsto.eventually_lt hld tendsto_const_nhds this
  rw [Filter.eventually_atTop] at hcontra
  obtain ⟨N, hN⟩ := hcontra
  have h1 := hN N le_rfl
  have h2 := hge N
  linarith

private lemma gridPtOf_le_iff {N a b : ℕ} (hN : 0 < N) (ha : a ≤ N) (hb : b ≤ N) :
    gridPtOf N a ≤ gridPtOf N b ↔ a ≤ b := by
  rw [gridPtOf_eq_gridPt hN ha, gridPtOf_eq_gridPt hN hb]
  change (a : ℝ) / N ≤ (b : ℝ) / N ↔ a ≤ b
  rw [div_le_div_iff_of_pos_right (by exact_mod_cast hN)]
  exact Nat.cast_le

private lemma eventually_heights_ge
    {e : C(I, ℝ)} {q t : I} {h : ℝ} (hlt : h < intervalMin e q t)
    {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {T : ∀ j, IncrementTreeWithEdges (n j)}
    (he : Tendsto (fun j => (T j).scaledContour) atTop (𝓝 e))
    {k r : ℕ → ℕ}
    (hk : Tendsto (fun j => (k j : ℝ) / (2 * n j)) atTop (𝓝 (q : ℝ)))
    (hr : Tendsto (fun j => (r j : ℝ) / (2 * n j)) atTop (𝓝 (t : ℝ)))
    (hk_N : ∀ᶠ j in atTop, k j ≤ 2 * n j)
    (hr_N : ∀ᶠ j in atTop, r j ≤ 2 * n j) :
    ∀ᶠ j in atTop, ∀ p, min (r j) (k j) ≤ p → p ≤ max (r j) (k j) →
      ⌈h * √(2 * (n j : ℝ))⌉₊ ≤ ((T j).1.contourHeights 0).getD p 0 := by
  let m : ℝ := intervalMin e q t
  let ρ : ℝ := (m - h) / 2
  have hm_gt : h < m := hlt
  have hρdef : ρ = (m - h) / 2 := rfl
  have hmdef : m = intervalMin e q t := rfl
  have hρ : 0 < ρ := by linarith [hρdef]
  have huIcc : ∀ s ∈ Set.uIcc q t, h + ρ ≤ e s := by
    intro s hs
    have h1 : m ≤ e s := intervalMin_le e q t hs
    linarith [hρdef]
  have hq_gt : h + ρ < e q := by
    have h := intervalMin_le_left e q t
    rw [← hmdef] at h
    linarith [hρdef, h]
  have ht_gt : h + ρ < e t := by
    have h := intervalMin_le_right e q t
    rw [← hmdef] at h
    linarith [hρdef, h]
  obtain ⟨εq, hεq_pos, hεq⟩ := Metric.continuousAt_iff.mp e.continuous.continuousAt
    (e q - (h + ρ)) (by linarith)
  obtain ⟨εt, hεt_pos, hεt⟩ := Metric.continuousAt_iff.mp e.continuous.continuousAt
    (e t - (h + ρ)) (by linarith)
  have hnear_q : ∀ s : I, dist s q < εq → h + ρ ≤ e s := by
    intro s hs
    have h := hεq hs
    rw [Real.dist_eq] at h
    have := (abs_lt.mp h).1
    linarith
  have hnear_t : ∀ s : I, dist s t < εt → h + ρ ≤ e s := by
    intro s sht
    have h := hεt sht
    rw [Real.dist_eq] at h
    have := (abs_lt.mp h).1
    linarith
  let ε : ℝ := min εq εt / 2
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε_lt_q : ε < εq := by
    have := min_le_left εq εt
    dsimp [ε]; linarith
  have hε_lt_t : ε < εt := by
    have := min_le_right εq εt
    dsimp [ε]; linarith
  have hstrip : ∀ s : I, (min (q : ℝ) (t : ℝ) - ε) ≤ (s : ℝ) →
      (s : ℝ) ≤ (max (q : ℝ) (t : ℝ) + ε) → h + ρ ≤ e s := by
    intro s hs1 hs2
    by_cases hmin_le : (min (q : ℝ) (t : ℝ)) ≤ (s : ℝ)
    · by_cases hmax_le : (s : ℝ) ≤ max (q : ℝ) (t : ℝ)
      · exact huIcc s (by rw [Set.uIcc]; exact ⟨hmin_le, hmax_le⟩)
      · -- s > max q t
        have hmax_le' : max (q : ℝ) (t : ℝ) ≤ (s : ℝ) := le_of_not_ge hmax_le
        have hq_max : (max (q : ℝ) (t : ℝ)) = (q : ℝ) ∨ (max (q : ℝ) (t : ℝ)) = (t : ℝ) := by
          rcases le_total (q : ℝ) (t : ℝ) with h | h
          · exact Or.inr (max_eq_right h)
          · exact Or.inl (max_eq_left h)
        rcases hq_max with hmax | hmax
        · rw [hmax] at hs2
          have hdist : dist s q < εq := by
            rw [Subtype.dist_eq, Real.dist_eq,
              abs_of_pos (by linarith : (0:ℝ) < (s : ℝ) - q)]
            linarith
          exact hnear_q s hdist
        · rw [hmax] at hs2
          have hdist : dist s t < εt := by
            rw [Subtype.dist_eq, Real.dist_eq,
              abs_of_pos (by linarith : (0:ℝ) < (s : ℝ) - t)]
            linarith
          exact hnear_t s hdist
    · -- s < min q t
      have hmin_gt : (s : ℝ) < min (q : ℝ) (t : ℝ) := lt_of_not_ge hmin_le
      have hq_min : (min (q : ℝ) (t : ℝ)) = (q : ℝ) ∨ (min (q : ℝ) (t : ℝ)) = (t : ℝ) := by
        rcases le_total (q : ℝ) (t : ℝ) with h | h
        · exact Or.inl (min_eq_left h)
        · exact Or.inr (min_eq_right h)
      rcases hq_min with hmin | hmin
      · rw [hmin] at hs1
        have hdist : dist s q < εq := by
          rw [Subtype.dist_eq, Real.dist_eq,
            abs_of_neg (by linarith : (s : ℝ) - q < 0)]
          linarith
        exact hnear_q s hdist
      · rw [hmin] at hs1
        have hdist : dist s t < εt := by
          rw [Subtype.dist_eq, Real.dist_eq,
            abs_of_neg (by linarith : (s : ℝ) - t < 0)]
          linarith
        exact hnear_t s hdist
  have hNpos : ∀ᶠ j in atTop, 0 < 2 * n j := by
    have hpos : Tendsto (fun j => (2 * (n j : ℝ))) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp hn).const_mul_atTop (by norm_num)
    filter_upwards [hpos.eventually (Filter.eventually_gt_atTop (0 : ℝ))] with j hj
    have : (0 : ℝ) < 2 * n j := by simpa using hj
    exact_mod_cast this
  have hNpos_real : ∀ᶠ j in atTop, 0 < 2 * (n j : ℝ) := by
    filter_upwards [hNpos] with j hj
    exact_mod_cast hj
  have hk' : Tendsto (fun j => (k j : ℝ) / ((2 * n j : ℕ) : ℝ)) atTop (𝓝 (q : ℝ)) := by
    simpa [Nat.cast_mul] using hk
  have hr' : Tendsto (fun j => (r j : ℝ) / ((2 * n j : ℕ) : ℝ)) atTop (𝓝 (t : ℝ)) := by
    simpa [Nat.cast_mul] using hr
  have hk_lim : Tendsto (fun j => gridPtOf (2 * n j) (k j)) atTop (𝓝 q) :=
    tendsto_gridPtOf hNpos hk_N hk'
  have hr_lim : Tendsto (fun j => gridPtOf (2 * n j) (r j)) atTop (𝓝 t) :=
    tendsto_gridPtOf hNpos hr_N hr'
  have hklow : ∀ᶠ j in atTop, (min (q : ℝ) (t : ℝ) - ε) ≤ (k j : ℝ) / (2 * n j) := by
    have hlt' : ∀ᶠ j in atTop, (min (q : ℝ) (t : ℝ) - ε) < (k j : ℝ) / (2 * n j) :=
      tendsto_const_nhds.eventually_lt hk (by
        have : min (q : ℝ) (t : ℝ) ≤ (q : ℝ) := min_le_left _ _
        linarith)
    exact hlt'.mono fun j hj => le_of_lt hj
  have hkhigh : ∀ᶠ j in atTop, (k j : ℝ) / (2 * n j) ≤ (max (q : ℝ) (t : ℝ) + ε) := by
    have hlt' : ∀ᶠ j in atTop, (k j : ℝ) / (2 * n j) < (max (q : ℝ) (t : ℝ) + ε) :=
      hk.eventually_lt tendsto_const_nhds (by
        have : (q : ℝ) ≤ max (q : ℝ) (t : ℝ) := le_max_left _ _
        linarith)
    exact hlt'.mono fun j hj => le_of_lt hj
  have hrlow : ∀ᶠ j in atTop, (min (q : ℝ) (t : ℝ) - ε) ≤ (r j : ℝ) / (2 * n j) := by
    have hlt' : ∀ᶠ j in atTop, (min (q : ℝ) (t : ℝ) - ε) < (r j : ℝ) / (2 * n j) :=
      tendsto_const_nhds.eventually_lt hr (by
        have : min (q : ℝ) (t : ℝ) ≤ (t : ℝ) := min_le_right _ _
        linarith)
    exact hlt'.mono fun j hj => le_of_lt hj
  have hrhigh : ∀ᶠ j in atTop, (r j : ℝ) / (2 * n j) ≤ (max (q : ℝ) (t : ℝ) + ε) := by
    have hlt' : ∀ᶠ j in atTop, (r j : ℝ) / (2 * n j) < (max (q : ℝ) (t : ℝ) + ε) :=
      hr.eventually_lt tendsto_const_nhds (by
        have : (t : ℝ) ≤ max (q : ℝ) (t : ℝ) := le_max_right _ _
        linarith)
    exact hlt'.mono fun j hj => le_of_lt hj
  have hclose : ∀ᶠ j in atTop, ∀ s : I, |(T j).scaledContour s - e s| < ρ / 2 := by
    have hdist : ∀ᶠ j in atTop, dist (T j).scaledContour e < ρ / 2 :=
      he.eventually (Metric.ball_mem_nhds e (by positivity))
    filter_upwards [hdist] with j hj s
    have h1 : dist ((T j).scaledContour s) (e s) ≤ dist (T j).scaledContour e :=
      ContinuousMap.dist_apply_le_dist s
    rw [Real.dist_eq] at h1
    linarith
  filter_upwards [hNpos, hk_N, hr_N, hklow, hkhigh, hrlow, hrhigh, hclose]
    with j hjN hkN hrN hkl hjkh hrl hrh hcl
  intro p hmin hmax
  have hpN : p ≤ 2 * n j := by
    rcases le_total (r j) (k j) with hle | hle
    · rw [min_eq_left hle] at hmin
      rw [max_eq_right hle] at hmax
      exact hmax.trans hkN
    · rw [min_eq_right hle] at hmin
      rw [max_eq_left hle] at hmax
      exact hmax.trans hrN
  have hgrid_p_coe : (gridPtOf (2 * n j) p : ℝ) = (p : ℝ) / (2 * (n j : ℝ)) := by
    have := gridPtOf_coe (N := 2 * n j) (r := p) ⟨hjN, hpN⟩
    simpa [Nat.cast_mul] using this
  have hgrid_k_coe : (gridPtOf (2 * n j) (k j) : ℝ) = (k j : ℝ) / (2 * (n j : ℝ)) := by
    have := gridPtOf_coe (N := 2 * n j) (r := k j) ⟨hjN, hkN⟩
    simpa [Nat.cast_mul] using this
  have hgrid_r_coe : (gridPtOf (2 * n j) (r j) : ℝ) = (r j : ℝ) / (2 * (n j : ℝ)) := by
    have := gridPtOf_coe (N := 2 * n j) (r := r j) ⟨hjN, hrN⟩
    simpa [Nat.cast_mul] using this
  have hp_low : (min (q : ℝ) (t : ℝ) - ε) ≤ (p : ℝ) / (2 * (n j : ℝ)) := by
    rcases le_total (r j) (k j) with hle | hle
    · rw [min_eq_left hle] at hmin
      rw [max_eq_right hle] at hmax
      have h1 : (r j : ℝ) / (2 * (n j : ℝ)) ≤ (p : ℝ) / (2 * (n j : ℝ)) := by
        exact div_le_div_of_nonneg_right (by exact_mod_cast hmin) (by positivity)
      exact le_trans hrl h1
    · rw [min_eq_right hle] at hmin
      rw [max_eq_left hle] at hmax
      have h1 : (k j : ℝ) / (2 * (n j : ℝ)) ≤ (p : ℝ) / (2 * (n j : ℝ)) := by
        exact div_le_div_of_nonneg_right (by exact_mod_cast hmin) (by positivity)
      exact le_trans hkl h1
  have hp_high : (p : ℝ) / (2 * (n j : ℝ)) ≤ (max (q : ℝ) (t : ℝ) + ε) := by
    rcases le_total (r j) (k j) with hle | hle
    · rw [min_eq_left hle] at hmin
      rw [max_eq_right hle] at hmax
      have h1 : (p : ℝ) / (2 * (n j : ℝ)) ≤ (k j : ℝ) / (2 * (n j : ℝ)) := by
        exact div_le_div_of_nonneg_right (by exact_mod_cast hmax) (by positivity)
      exact le_trans h1 hjkh
    · rw [min_eq_right hle] at hmin
      rw [max_eq_left hle] at hmax
      have h1 : (p : ℝ) / (2 * (n j : ℝ)) ≤ (r j : ℝ) / (2 * (n j : ℝ)) := by
        exact div_le_div_of_nonneg_right (by exact_mod_cast hmax) (by positivity)
      exact le_trans h1 hrh
  have hstrip_p := hstrip (gridPtOf (2 * n j) p) (by rwa [hgrid_p_coe]) (by rwa [hgrid_p_coe])
  have hcl_p := hcl (gridPtOf (2 * n j) p)
  have hscaled_ge : h + ρ / 2 ≤ (T j).scaledContour (gridPtOf (2 * n j) p) := by
    have := (abs_lt.mp hcl_p).1
    linarith [hstrip_p]
  have hsqrt_pos : 0 < √(2 * (n j : ℝ)) := by
    have : (0 : ℝ) < 2 * n j := by exact_mod_cast hjN
    exact Real.sqrt_pos.mpr this
  have hs_p : (2 * (n j : ℝ)) * (gridPtOf (2 * n j) p : ℝ) = (p : ℝ) := by
    have hnpos : (0 : ℝ) < (n j : ℝ) := by
      have : 0 < n j := by omega
      exact_mod_cast this
    have hden : (2 * (n j : ℝ)) ≠ 0 := by positivity
    rw [hgrid_p_coe]
    field_simp [hden]
  have hmul := scaledContour_mul_sqrt hjN (T j) hpN hs_p
  have hceil : h * √(2 * (n j : ℝ)) < ((T j).1.contourHeights 0).getD p 0 := by
    rw [← hmul]
    nlinarith
  exact (Nat.ceil_le).mpr hceil.le

private lemma tendsto_ceil_sqrt_div {h : ℝ} (hh : 0 ≤ h) {x : ℕ → ℝ}
    (hx : Tendsto x atTop atTop) (hxpos : ∀ᶠ j in atTop, 0 < x j) :
    Tendsto (fun j => (⌈h * √(x j)⌉₊ : ℝ) / √(x j)) atTop (𝓝 h) := by
  have hsqrt_top : Tendsto (fun j => √(x j)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hx
  have hinv : Tendsto (fun j => (√(x j))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hsqrt_top
  have hlow : ∀ᶠ j in atTop, h ≤ (⌈h * √(x j)⌉₊ : ℝ) / √(x j) := by
    filter_upwards [hxpos] with j hj
    have hpos : 0 < √(x j) := Real.sqrt_pos.mpr hj
    rw [le_div_iff₀ hpos]
    exact Nat.le_ceil (h * √(x j))
  have hhigh : ∀ᶠ j in atTop,
      (⌈h * √(x j)⌉₊ : ℝ) / √(x j) ≤ h + (√(x j))⁻¹ := by
    filter_upwards [hxpos] with j hj
    have hpos : 0 < √(x j) := Real.sqrt_pos.mpr hj
    have hceil : (⌈h * √(x j)⌉₊ : ℝ) < h * √(x j) + 1 := by
      have := Nat.ceil_lt_add_one (a := h * √(x j)) (mul_nonneg hh (Real.sqrt_nonneg _))
      simpa [add_comm] using this
    rw [div_le_iff₀ hpos]
    have hmul : (h + (√(x j))⁻¹) * √(x j) = h * √(x j) + 1 := by
      field_simp [hpos.ne']
    rw [hmul]
    linarith
  have hupper' : Tendsto (fun j => h + (√(x j))⁻¹) atTop (𝓝 h) := by
    simpa using tendsto_const_nhds.add hinv
  have hlow_lim : Tendsto (fun _ : ℕ => h) atTop (𝓝 h) := tendsto_const_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hupper' hlow hhigh

private lemma tendsto_label_k0
    {e z : C(I, ℝ)}
    (hfib : ∀ s t, codingDist e s t = 0 → z s = z t)
    {q : I} {h : ℝ} (hh : 0 ≤ h) (hq : h ≤ e q)
    {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {T : ∀ j, IncrementTreeWithEdges (n j)}
    (he : Tendsto (fun j => (T j).scaledContour) atTop (𝓝 e))
    (hz : Tendsto (fun j => (T j).scaledLabels) atTop (𝓝 z))
    {k k₀ hiEnd : ℕ → ℕ}
    (hk : Tendsto (fun j => (k j : ℝ) / (2 * (n j : ℝ))) atTop (𝓝 (q : ℝ)))
    (hk₀k : ∀ᶠ j in atTop, k₀ j ≤ k j) (hk_hi : ∀ᶠ j in atTop, k j ≤ hiEnd j)
    (hr_hi : ∀ᶠ j in atTop, k₀ j ≤ hiEnd j) (hhi_N : ∀ᶠ j in atTop, hiEnd j ≤ 2 * n j)
    (h_ge : ∀ᶠ j in atTop, ∀ s : I, gridPtOf (2 * n j) (k₀ j) ≤ s →
      s ≤ gridPtOf (2 * n j) (hiEnd j) → h ≤ (T j).scaledContour s)
    (hHk₀ : ∀ᶠ j in atTop, √(2 * (n j : ℝ)) *
      (T j).scaledContour (gridPtOf (2 * n j) (k₀ j)) = (⌈h * √(2 * (n j : ℝ))⌉₊ : ℝ)) :
    Tendsto (fun j => (T j).scaledLabels (gridPtOf (2 * n j) (k₀ j))) atTop
      (𝓝 (z (ancestorTime e q h))) := by
  let c' : I := ancestorTime e q h
  have hNpos : ∀ᶠ j in atTop, 0 < 2 * n j := by
    have hpos : Tendsto (fun j => (2 * (n j : ℝ))) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp hn).const_mul_atTop (by norm_num)
    filter_upwards [hpos.eventually (Filter.eventually_gt_atTop (0 : ℝ))] with j hj
    have : (0 : ℝ) < 2 * n j := by simpa using hj
    exact_mod_cast this
  have hNpos_real : ∀ᶠ j in atTop, 0 < 2 * (n j : ℝ) := by
    filter_upwards [hNpos] with j hj
    exact_mod_cast hj
  have hk_N : ∀ᶠ j in atTop, k j ≤ 2 * n j := by
    filter_upwards [hk_hi, hhi_N] with j h1 h2; exact h1.trans h2
  have hk₀_N : ∀ᶠ j in atTop, k₀ j ≤ 2 * n j := by
    filter_upwards [hk₀k, hk_N] with j h1 h2; exact h1.trans h2
  -- First show z(gridPtOf (2n) k₀) → z c'
  have hzu : Tendsto (fun j => z (gridPtOf (2 * n j) (k₀ j))) atTop (𝓝 (z c')) := by
    apply tendsto_of_subseq_eq z.continuous
    intro φ hφ b hlim
    -- Work along the subsequence φ
    have hφtop : Tendsto φ atTop atTop := hφ.tendsto_atTop
    have hnφ : Tendsto (fun j => n (φ j)) atTop atTop := hn.comp hφtop
    have hNφtop0 : Tendsto (fun j => (2 * (n (φ j) : ℝ))) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp hnφ).const_mul_atTop (by norm_num)
    have hNφtop : Tendsto (fun j => ((2 * n (φ j) : ℕ) : ℝ)) atTop atTop := by
      simpa [Nat.cast_mul] using hNφtop0
    have heφ : Tendsto (fun j => (T (φ j)).scaledContour) atTop (𝓝 e) := he.comp hφtop
    have hkφ : Tendsto (fun j => (k (φ j) : ℝ) / (2 * (n (φ j) : ℝ))) atTop (𝓝 (q : ℝ)) :=
      hk.comp hφtop
    have hkφ' : Tendsto (fun j => (k (φ j) : ℝ) / ((2 * n (φ j) : ℕ) : ℝ)) atTop (𝓝 (q : ℝ)) :=
      hkφ.congr' (Eventually.of_forall fun j => by simp [Nat.cast_mul])
    have hk₀real : Tendsto (fun j => (k₀ (φ j) : ℝ) / (2 * (n (φ j) : ℝ))) atTop
        (𝓝 (b : ℝ)) := by
      have hlim_coe : Tendsto (fun j => (gridPtOf (2 * n (φ j)) (k₀ (φ j)) : ℝ)) atTop
          (𝓝 (b : ℝ)) := tendsto_subtype_rng.mp hlim
      refine hlim_coe.congr' ?_
      filter_upwards [hφtop.eventually hk₀_N, hφtop.eventually hNpos] with j hjN hjP
      rw [gridPtOf_coe (N := 2 * n (φ j)) (r := k₀ (φ j)) ⟨hjP, hjN⟩]
      push_cast
      ring
    have hNposφ := hφtop.eventually hNpos
    have hk₀kφ := hφtop.eventually hk₀k
    have hk_hiφ := hφtop.eventually hk_hi
    have hr_hiφ := hφtop.eventually hr_hi
    have hhi_Nφ := hφtop.eventually hhi_N
    have h_geφ := hφtop.eventually h_ge
    have hk₀k₀ : ∀ᶠ j in atTop, k₀ (φ j) ≤ k₀ (φ j) := Eventually.of_forall fun _ => le_rfl
    have h_inter := intervalMin_ge_of_grid_interval (e := e) (q := q) (t := b) (h := h) hq
      (he := heφ) (k := fun j => k (φ j)) (k₀ := fun j => k₀ (φ j))
      (r := fun j => k₀ (φ j)) (hiEnd := fun j => hiEnd (φ j))
      (hk := hkφ') (hr := (by
        refine hk₀real.congr' (Eventually.of_forall fun j => ?_)
        simp [Nat.cast_mul])) (hNpos := hNposφ)
      (hk₀k := hk₀kφ) (hk_hi := hk_hiφ) (hk₀r := hk₀k₀) (hr_hi := hr_hiφ)
      (hhi_N := hhi_Nφ) (h_ge := h_geφ)
    -- e b = h
    have heb : e b = h := by
      have hlim_sc : Tendsto (fun j => (T (φ j)).scaledContour (gridPtOf (2 * n (φ j)) (k₀ (φ j))))
          atTop (𝓝 (e b)) := tendsto_comp_eval heφ hlim
      have hφreal : Tendsto (fun j => 2 * (n (φ j) : ℝ)) atTop atTop :=
        (tendsto_natCast_atTop_atTop.comp hnφ).const_mul_atTop (by norm_num)
      have hceil := tendsto_ceil_sqrt_div hh hφreal (hφtop.eventually hNpos_real)
      have hdiff : Tendsto (fun j => (T (φ j)).scaledContour (gridPtOf (2 * n (φ j)) (k₀ (φ j))) -
          (⌈h * √(2 * (n (φ j) : ℝ))⌉₊ : ℝ) / √(2 * (n (φ j) : ℝ))) atTop (𝓝 0) := by
        have h1 : ∀ᶠ j in atTop, (T (φ j)).scaledContour (gridPtOf (2 * n (φ j)) (k₀ (φ j))) -
            (⌈h * √(2 * (n (φ j) : ℝ))⌉₊ : ℝ) / √(2 * (n (φ j) : ℝ)) = 0 := by
          filter_upwards [hφtop.eventually hHk₀, hφtop.eventually hNpos_real] with j hj hjP
          have hsqrt : √(2 * (n (φ j) : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hjP).ne'
          have heq : (T (φ j)).scaledContour (gridPtOf (2 * n (φ j)) (k₀ (φ j))) =
              (⌈h * √(2 * (n (φ j) : ℝ))⌉₊ : ℝ) / √(2 * (n (φ j) : ℝ)) := by
            field_simp [hsqrt]
            linarith [hj]
          rw [heq, sub_self]
        exact tendsto_const_nhds.congr' (h1.mono fun j hj => hj.symm)
      have hsum : Tendsto (fun j => (T (φ j)).scaledContour (gridPtOf (2 * n (φ j)) (k₀ (φ j))) -
          (⌈h * √(2 * (n (φ j) : ℝ))⌉₊ : ℝ) / √(2 * (n (φ j) : ℝ)) +
          (⌈h * √(2 * (n (φ j) : ℝ))⌉₊ : ℝ) / √(2 * (n (φ j) : ℝ))) atTop (𝓝 (0 + h)) :=
        hdiff.add hceil
      have hsum' : Tendsto (fun j => (T (φ j)).scaledContour (gridPtOf (2 * n (φ j)) (k₀ (φ j))))
          atTop (𝓝 h) := by
        have hrew : (fun j => (T (φ j)).scaledContour (gridPtOf (2 * n (φ j)) (k₀ (φ j))) -
            (⌈h * √(2 * (n (φ j) : ℝ))⌉₊ : ℝ) / √(2 * (n (φ j) : ℝ)) +
            (⌈h * √(2 * (n (φ j) : ℝ))⌉₊ : ℝ) / √(2 * (n (φ j) : ℝ))) =
            (fun j => (T (φ j)).scaledContour (gridPtOf (2 * n (φ j)) (k₀ (φ j)))) := by
          funext j; ring
        rw [hrew] at hsum
        simpa using hsum
      exact tendsto_nhds_unique hlim_sc hsum'
    -- b ≤ q
    have hbq : b ≤ q := by
      have hb_eq : Tendsto (fun j => (k₀ (φ j) : ℝ) / (2 * (n (φ j) : ℝ))) atTop (𝓝 (b : ℝ)) :=
        hk₀real
      have hle : ∀ᶠ j in atTop, (k₀ (φ j) : ℝ) / (2 * (n (φ j) : ℝ)) ≤
          (k (φ j) : ℝ) / (2 * (n (φ j) : ℝ)) := by
        filter_upwards [hk₀kφ] with j hj
        exact div_le_div_of_nonneg_right (by exact_mod_cast hj) (by positivity)
      have hq_lim : Tendsto (fun j => (k (φ j) : ℝ) / (2 * (n (φ j) : ℝ))) atTop (𝓝 (q : ℝ)) := hkφ
      have hreal : (b : ℝ) ≤ (q : ℝ) :=
        le_of_tendsto_of_tendsto hb_eq hq_lim hle
      exact hreal
    have hMinh : h = intervalMin e b q := by
      rw [intervalMin_comm]
      exact le_antisymm h_inter (by
        have := intervalMin_le_right e q b
        rwa [heb] at this)
    have hanc : IsAncestorTime e b q := by
      refine ⟨hbq, ?_⟩
      rw [heb]
      exact hMinh
    have hcd : codingDist e b c' = 0 := by
      have := IsAncestorTime.codingDist_ancestorTime hanc
      rw [heb] at this
      exact this
    exact hfib b c' hcd
  -- Now show scaledLabels → z c'
  have hdiff : Tendsto (fun j => (T j).scaledLabels (gridPtOf (2 * n j) (k₀ j)) -
      z (gridPtOf (2 * n j) (k₀ j))) atTop (𝓝 0) := by
    have hdist : Tendsto (fun j => dist ((T j).scaledLabels) z) atTop (𝓝 0) :=
      (tendsto_iff_dist_tendsto_zero.mp hz)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound : ∀ᶠ j in atTop, ‖(T j).scaledLabels (gridPtOf (2 * n j) (k₀ j)) -
        z (gridPtOf (2 * n j) (k₀ j))‖ ≤ dist ((T j).scaledLabels) z := by
      filter_upwards with j
      rw [Real.norm_eq_abs]
      have h1 : dist ((T j).scaledLabels (gridPtOf (2 * n j) (k₀ j)))
          (z (gridPtOf (2 * n j) (k₀ j))) ≤ dist ((T j).scaledLabels) z :=
        ContinuousMap.dist_apply_le_dist _
      rwa [Real.dist_eq] at h1
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbound hdist
  simpa [c'] using hdiff.add hzu

private lemma scaledLabels_sub_of_relation {n : ℕ} (hn : 0 < n) (T : IncrementTreeWithEdges n)
    {R : IncrementTree} {k₀ i : ℕ}
    (hk₀ : k₀ ≤ 2 * n) (hk₀i : k₀ + i ≤ 2 * n)
    (hrel : (T.1.contourLabels 0).getD (k₀ + i) 0 =
      (T.1.contourLabels 0).getD k₀ 0 + (R.contourLabels 0).getD i 0) :
    T.scaledLabels (gridPtOf (2 * n) (k₀ + i)) - T.scaledLabels (gridPtOf (2 * n) k₀) =
      (9 / (8 * (n : ℝ)) : ℝ) ^ (1 / 4 : ℝ) * ((R.contourLabels 0).getD i 0 : ℝ) := by
  have hNpos : 0 < 2 * n := by omega
  have hs₀ : ((2 * n : ℕ) : ℝ) * (gridPtOf (2 * n) k₀ : ℝ) = (k₀ : ℝ) := by
    rw [gridPtOf_coe (N := 2 * n) (r := k₀) ⟨hNpos, hk₀⟩]
    have hden : ((2 * n : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hden]
  have hs₁ : ((2 * n : ℕ) : ℝ) * (gridPtOf (2 * n) (k₀ + i) : ℝ) = ((k₀ + i : ℕ) : ℝ) := by
    rw [gridPtOf_coe (N := 2 * n) (r := k₀ + i) ⟨hNpos, hk₀i⟩]
    have hden : ((2 * n : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hden]
  rw [IncrementTreeWithEdges.scaledLabels_apply_of_eq T hk₀i hs₁,
    IncrementTreeWithEdges.scaledLabels_apply_of_eq T hk₀ hs₀, hrel]
  push_cast
  ring

private lemma bound_LR_of_counted {i : ℕ} {δ K : ℝ} {q₁ x₁ : ℕ} {LR : ℤ}
    (hδ : 0 < δ) (hK : 0 < K) (hq3 : 3 ≤ ⌊δ * K⌋₊)
    (hq1 : q₁ = ⌊δ * K⌋₊ - 3) (hx1 : x₁ = ⌈(i : ℝ) * δ * K⌉₊ + 1)
    (hlt : LR + (x₁ : ℤ) < (q₁ : ℤ)) :
    (LR : ℝ) ≤ -(((i : ℝ) - 1) * δ * K) := by
  have hq1r : (q₁ : ℝ) = (⌊δ * K⌋₊ : ℝ) - 3 := by
    rw [hq1, Nat.cast_sub hq3]; norm_num
  have hqle : (q₁ : ℝ) ≤ δ * K - 3 := by
    rw [hq1r]
    have := Nat.floor_le (mul_nonneg hδ.le hK.le)
    linarith
  have hxge : (i : ℝ) * δ * K + 1 ≤ (x₁ : ℝ) := by
    rw [hx1]
    have hle : (i : ℝ) * δ * K ≤ (⌈(i : ℝ) * δ * K⌉₊ : ℝ) :=
      Nat.le_ceil _
    push_cast
    linarith
  have hlt_r : (LR : ℝ) + (x₁ : ℝ) < (q₁ : ℝ) := by exact_mod_cast hlt
  have hnonneg : 0 ≤ (i : ℝ) * δ * K := by positivity
  nlinarith

private lemma bound_LR_anc_of_counted {i : ℕ} {δ K : ℝ} {q₁ x₁ : ℕ} {LR : ℤ}
    (hδ : 0 < δ) (hK : 0 < K) (hq3 : 3 ≤ ⌊δ * K⌋₊)
    (hq1 : q₁ = ⌊δ * K⌋₊ - 3) (hx1 : x₁ = ⌈(i : ℝ) * δ * K⌉₊ + 1)
    (hlt : -(q₁ : ℤ) < LR + (x₁ : ℤ)) :
    -(((i : ℝ) + 1) * δ * K) ≤ (LR : ℝ) := by
  have hq1r : (q₁ : ℝ) = (⌊δ * K⌋₊ : ℝ) - 3 := by
    rw [hq1, Nat.cast_sub hq3]; norm_num
  have hqle : (q₁ : ℝ) ≤ δ * K - 3 := by
    rw [hq1r]
    have := Nat.floor_le (mul_nonneg hδ.le hK.le)
    linarith
  have hxle : (x₁ : ℝ) ≤ (i : ℝ) * δ * K + 2 := by
    rw [hx1]
    have hnonneg : 0 ≤ (i : ℝ) * δ * K := by positivity
    have hceil : (⌈(i : ℝ) * δ * K⌉₊ : ℝ) < (i : ℝ) * δ * K + 1 :=
      Nat.ceil_lt_add_one hnonneg
    push_cast
    linarith
  have hlt_r : -(q₁ : ℝ) < (LR : ℝ) + (x₁ : ℝ) := by exact_mod_cast hlt
  nlinarith

private lemma tendsto_grid_of_between {n : ℕ → ℕ} {a : ℕ → ℕ} {s : ℕ → I} {t : I}
    (hNtop : Tendsto (fun k => (2 * (n k : ℝ))) atTop atTop)
    (hNpos : ∀ᶠ k in atTop, 0 < 2 * n k)
    (haN : ∀ᶠ k in atTop, a k + 1 ≤ 2 * n k)
    (hs : ∀ᶠ k in atTop, gridPtOf (2 * n k) (a k) ≤ s k ∧
      s k ≤ gridPtOf (2 * n k) (a k + 1))
    (hslim : Tendsto s atTop (𝓝 t)) :
    Tendsto (fun k => (a k : ℝ) / (2 * (n k : ℝ))) atTop (𝓝 (t : ℝ)) ∧
      Tendsto (fun k => ((a k + 1 : ℕ) : ℝ) / (2 * (n k : ℝ))) atTop (𝓝 (t : ℝ)) := by
  have hs_r : Tendsto (fun k => (s k : ℝ)) atTop (𝓝 (t : ℝ)) := tendsto_subtype_rng.mp hslim
  have hdiff : ∀ᶠ k in atTop, ((a k + 1 : ℕ) : ℝ) / (2 * (n k : ℝ)) -
      (a k : ℝ) / (2 * (n k : ℝ)) = (2 * (n k : ℝ))⁻¹ := by
    filter_upwards [hNpos] with k hk
    rw [← sub_div]
    push_cast
    rw [add_sub_cancel_left]
    exact one_div _
  have hinv : Tendsto (fun k => (2 * (n k : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hNtop
  have hdiff_lim : Tendsto (fun k => ((a k + 1 : ℕ) : ℝ) / (2 * (n k : ℝ)) -
      (a k : ℝ) / (2 * (n k : ℝ))) atTop (𝓝 0) :=
    hinv.congr' (hdiff.mono fun k hk => hk.symm)
  have hlow_a : ∀ᶠ k in atTop, (a k : ℝ) / (2 * (n k : ℝ)) ≤ (s k : ℝ) := by
    filter_upwards [hNpos, haN, hs] with k hk hkM hks
    have hcoe := gridPtOf_coe (N := 2 * n k) (r := a k) ⟨hk, by omega⟩
    simp only [Nat.cast_mul, Nat.cast_ofNat] at hcoe
    have h1 : (gridPtOf (2 * n k) (a k) : ℝ) ≤ (s k : ℝ) := by exact_mod_cast hks.1
    rwa [hcoe] at h1
  have hhigh_a : ∀ᶠ k in atTop, (s k : ℝ) ≤ ((a k + 1 : ℕ) : ℝ) / (2 * (n k : ℝ)) := by
    filter_upwards [hNpos, haN, hs] with k hk hkM hks
    have hcoe := gridPtOf_coe (N := 2 * n k) (r := a k + 1) ⟨hk, hkM⟩
    simp only [Nat.cast_mul, Nat.cast_ofNat] at hcoe
    have h1 : (s k : ℝ) ≤ (gridPtOf (2 * n k) (a k + 1) : ℝ) := by exact_mod_cast hks.2
    rwa [hcoe] at h1
  have hlow_diff : ∀ᶠ k in atTop, (a k : ℝ) / (2 * (n k : ℝ)) ≤
      ((a k + 1 : ℕ) : ℝ) / (2 * (n k : ℝ)) := by
    filter_upwards [hNpos] with k hk
    have h1 : (a k : ℝ) ≤ ((a k + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact div_le_div_of_nonneg_right h1 (by positivity)
  have hmid : Tendsto (fun k => (a k : ℝ) / (2 * (n k : ℝ))) atTop (𝓝 (t : ℝ)) := by
    have hlow_s : ∀ᶠ k in atTop, (a k : ℝ) / (2 * (n k : ℝ)) ≤ (s k : ℝ) := hlow_a
    have hfinal_low : ∀ᶠ k in atTop, (a k : ℝ) / (2 * (n k : ℝ)) ≤ ((a k + 1 : ℕ) : ℝ) / (2 * (n k :
        ℝ)) := hlow_diff
    -- Use squeeze between s - 1/N and s
    -- We know a/N ≤ s ≤ (a+1)/N = a/N + 1/N, so |a/N - s| ≤ 1/N.
    have hbounded : ∀ᶠ k in atTop, |(a k : ℝ) / (2 * (n k : ℝ)) - (s k : ℝ)| ≤ (2 * (n k : ℝ))⁻¹ :=
        by
      filter_upwards [hNpos, haN, hs, hlow_a, hhigh_a, hdiff] with k hk hkM hks hla hha hd
      rw [abs_le]
      constructor
      · have h1 : (a k : ℝ) / (2 * (n k : ℝ)) - (s k : ℝ) ≥
            (a k : ℝ) / (2 * (n k : ℝ)) - ((a k + 1 : ℕ) : ℝ) / (2 * (n k : ℝ)) := by
          linarith [hha]
        have h2 : (a k : ℝ) / (2 * (n k : ℝ)) - ((a k + 1 : ℕ) : ℝ) / (2 * (n k : ℝ)) =
            -((2 * (n k : ℝ))⁻¹) := by rw [← hd]; ring
        linarith
      · have h1 : (a k : ℝ) / (2 * (n k : ℝ)) - (s k : ℝ) ≤
            ((a k + 1 : ℕ) : ℝ) / (2 * (n k : ℝ)) - (s k : ℝ) := by
          have : (a k : ℝ) ≤ ((a k + 1 : ℕ) : ℝ) := by push_cast; linarith
          have := div_le_div_of_nonneg_right this (by positivity : (0:ℝ) ≤ 2 * (n k : ℝ))
          linarith
        have h2 : ((a k + 1 : ℕ) : ℝ) / (2 * (n k : ℝ)) - (s k : ℝ) ≤
            ((a k + 1 : ℕ) : ℝ) / (2 * (n k : ℝ)) - (a k : ℝ) / (2 * (n k : ℝ)) := by
          linarith [hla]
        linarith
    have hdist_lim : Tendsto (fun k => |(a k : ℝ) / (2 * (n k : ℝ)) - (s k : ℝ)|) atTop (𝓝 0) := by
      exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) hbounded hinv
    have hzero : Tendsto (fun k => ((a k : ℝ) / (2 * (n k : ℝ)) - (s k : ℝ))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simpa [Real.norm_eq_abs] using hdist_lim
    have h := hzero.add hs_r
    simpa [sub_add_cancel] using h
  have htop : Tendsto (fun k => ((a k + 1 : ℕ) : ℝ) / (2 * (n k : ℝ))) atTop (𝓝 (t : ℝ)) := by
    have h := hdiff_lim.add hmid
    simpa [sub_add_cancel] using h
  exact ⟨hmid, htop⟩

private lemma c_n_mul_le {n : ℕ} (hn : 0 < n) {A LR : ℝ}
    (hγ : 0 < (9 / 8 : ℝ) ^ (1 / 4 : ℝ))
    (h : LR ≤ -A * (n : ℝ) ^ (1 / 4 : ℝ)) :
    (9 / (8 * (n : ℝ)) : ℝ) ^ (1 / 4 : ℝ) * LR ≤ -((9 / 8 : ℝ) ^ (1 / 4 : ℝ)) * A := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hKpos : 0 < (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hn0 _
  have hdiv : LR / (n : ℝ) ^ (1 / 4 : ℝ) ≤ -A := by
    rw [div_le_iff₀ hKpos]
    nlinarith
  rw [c_n_eq hn]
  have h1 := mul_le_mul_of_nonneg_left hdiv hγ.le
  calc ((9 / 8 : ℝ) ^ (1 / 4 : ℝ) / (n : ℝ) ^ (1 / 4 : ℝ)) * LR
      = ((9 / 8 : ℝ) ^ (1 / 4 : ℝ)) * (LR / (n : ℝ) ^ (1 / 4 : ℝ)) := by
        field_simp [hKpos.ne']
    _ ≤ ((9 / 8 : ℝ) ^ (1 / 4 : ℝ)) * (-A) := h1
    _ = -((9 / 8 : ℝ) ^ (1 / 4 : ℝ)) * A := by ring

private lemma neg_gamma_mul_le_c_n_mul {n : ℕ} (hn : 0 < n) {A LR : ℝ}
    (hγ : 0 < (9 / 8 : ℝ) ^ (1 / 4 : ℝ))
    (h : -A * (n : ℝ) ^ (1 / 4 : ℝ) ≤ LR) :
    -((9 / 8 : ℝ) ^ (1 / 4 : ℝ)) * A ≤
      (9 / (8 * (n : ℝ)) : ℝ) ^ (1 / 4 : ℝ) * LR := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hKpos : 0 < (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hn0 _
  have hdiv : -A ≤ LR / (n : ℝ) ^ (1 / 4 : ℝ) := by
    rw [le_div_iff₀ hKpos]
    nlinarith
  rw [c_n_eq hn]
  have h1 := mul_le_mul_of_nonneg_left hdiv hγ.le
  calc -((9 / 8 : ℝ) ^ (1 / 4 : ℝ)) * A
      = ((9 / 8 : ℝ) ^ (1 / 4 : ℝ)) * (-A) := by ring
    _ ≤ ((9 / 8 : ℝ) ^ (1 / 4 : ℝ)) * (LR / (n : ℝ) ^ (1 / 4 : ℝ)) := h1
    _ = ((9 / 8 : ℝ) ^ (1 / 4 : ℝ) / (n : ℝ) ^ (1 / 4 : ℝ)) * LR := by
        field_simp [hKpos.ne']

private lemma intervalMin_ge_of_between_limit
    {e : C(I, ℝ)} {s0 t : I} {b : ℝ} (hbs0 : b = e s0) (hbt : b ≤ e t)
    (hs0t : s0 ≤ t)
    {eJ : ℕ → C(I, ℝ)} (he : Tendsto eJ atTop (𝓝 e))
    {aJ bJ : ℕ → I} (ha : Tendsto aJ atTop (𝓝 s0)) (hb : Tendsto bJ atTop (𝓝 t))
    {cJ : ℕ → ℝ} (hc : Tendsto cJ atTop (𝓝 b))
    (hle : ∀ᶠ k in atTop, ∀ u : I, aJ k ≤ u → u ≤ bJ k → cJ k ≤ eJ k u) :
    b ≤ intervalMin e s0 t := by
  apply le_intervalMin
  intro u hu
  rw [Set.uIcc_of_le hs0t] at hu
  obtain ⟨hs0u, hut⟩ := hu
  have hmid : ∀ u : I, s0 < u → u < t → b ≤ e u := by
    intro u hu1 hu2
    have hlt : ∀ᶠ k in atTop, aJ k < u ∧ u < bJ k := by
      have h1 : ∀ᶠ k in atTop, aJ k < u := ha.eventually_lt tendsto_const_nhds hu1
      have h2 : ∀ᶠ k in atTop, u < bJ k := tendsto_const_nhds.eventually_lt hb hu2
      filter_upwards [h1, h2] with k hk1 hk2; exact ⟨hk1, hk2⟩
    have hev : ∀ᶠ k in atTop, cJ k ≤ eJ k u :=
      (hle.and hlt).mono fun k hk => hk.1 u hk.2.1.le hk.2.2.le
    exact le_of_tendsto_of_tendsto hc (tendsto_eval_fixed he u) hev
  by_cases h1 : u = s0
  · rw [h1]; linarith
  · by_cases h2 : u = t
    · rw [h2]; exact hbt
    · have hu1 : s0 < u := lt_of_le_of_ne hs0u (Ne.symm h1)
      have hu2 : u < t := lt_of_le_of_ne hut h2
      exact hmid u hu1 hu2

private lemma tendsto_floor_mul_div {N : ℕ → ℝ} {q : I}
    (hNtop : Tendsto N atTop atTop) (hNpos : ∀ᶠ j in atTop, 0 < N j) :
    Tendsto (fun j => (⌊N j * (q : ℝ)⌋₊ : ℝ) / N j) atTop (𝓝 (q : ℝ)) := by
  have hdiff : ∀ᶠ j in atTop, |(⌊N j * (q : ℝ)⌋₊ : ℝ) / N j - (q : ℝ)| ≤ (N j)⁻¹ := by
    filter_upwards [hNpos] with j hj
    have hden : N j ≠ 0 := hj.ne'
    have hnonneg : 0 ≤ N j * (q : ℝ) := mul_nonneg hj.le q.property.1
    have hfloor_le : (⌊N j * (q : ℝ)⌋₊ : ℝ) ≤ N j * (q : ℝ) := Nat.floor_le hnonneg
    have hfloor_gt : N j * (q : ℝ) < (⌊N j * (q : ℝ)⌋₊ : ℝ) + 1 := by
      have := Nat.lt_floor_add_one (N j * (q : ℝ))
      simpa using this
    have h1 : (q : ℝ) - (N j)⁻¹ ≤ (⌊N j * (q : ℝ)⌋₊ : ℝ) / N j := by
      rw [le_div_iff₀ hj]
      have hmul : ((q : ℝ) - (N j)⁻¹) * N j = (q : ℝ) * N j - 1 := by
        rw [sub_mul, inv_mul_cancel₀ hden]
      rw [hmul]
      linarith
    have h2 : (⌊N j * (q : ℝ)⌋₊ : ℝ) / N j ≤ (q : ℝ) + (N j)⁻¹ := by
      rw [div_le_iff₀ hj]
      rw [add_mul, inv_mul_cancel₀ hden]
      linarith
    rw [abs_le]
    constructor <;> linarith
  have hinv : Tendsto (fun j => (N j)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hNtop
  have hdist : Tendsto (fun j => |(⌊N j * (q : ℝ)⌋₊ : ℝ) / N j - (q : ℝ)|) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) hdiff hinv
  have hzero : Tendsto (fun j => (⌊N j * (q : ℝ)⌋₊ : ℝ) / N j - (q : ℝ)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa [Real.norm_eq_abs] using hdist
  have hsum := hzero.add (tendsto_const_nhds (x := (q : ℝ)))
  simpa [sub_add_cancel] using hsum

private def ThinConcl (a A η c δ : ℝ) (h κ : ℝ) (n : ℕ)
    (T : IncrementTreeWithEdges n) : Prop :=
  ∃ (l : List IncrementTree.SpineStep) (R : IncrementTree),
    IncrementTree.assemble l R = T.1 ∧ l.length = ⌈h * √(2 * n)⌉₊ ∧
      (R.numNodes : ℝ) ≤ (1 - κ) * n ∧ R.HasThinLevel a A η c δ ((n : ℝ) ^ (1 / 4 : ℝ))

private noncomputable def countedSet (R : IncrementTree) (q₁ x₁ : ℕ) : Finset ℕ :=
  (Finset.range (2 * R.numNodes)).filter fun j =>
    (R.contourHeights 0).getD (j + 1) 0 = (R.contourHeights 0).getD j 0 + 1 ∧
    (R.contourLabels 0).getD (j + 1) 0 + (x₁ : ℤ) < (q₁ : ℤ) ∧
    ∀ i' ≤ j + 1,
      (∀ r, i' ≤ r → r ≤ j + 1 → (R.contourHeights 0).getD i' 0 ≤ (R.contourHeights 0).getD r 0) →
      -(q₁ : ℤ) < (R.contourLabels 0).getD i' 0 + (x₁ : ℤ)

private lemma mem_countedSet_iff {R : IncrementTree} {q₁ x₁ i : ℕ} :
    i ∈ countedSet R q₁ x₁ ↔
      i < 2 * R.numNodes ∧
      (R.contourHeights 0).getD (i + 1) 0 = (R.contourHeights 0).getD i 0 + 1 ∧
      (R.contourLabels 0).getD (i + 1) 0 + (x₁ : ℤ) < (q₁ : ℤ) ∧
      ∀ i' ≤ i + 1,
        (∀ r, i' ≤ r → r ≤ i + 1 →
          (R.contourHeights 0).getD i' 0 ≤ (R.contourHeights 0).getD r 0) →
        -(q₁ : ℤ) < (R.contourLabels 0).getD i' 0 + (x₁ : ℤ) := by
  simp [countedSet, Finset.mem_filter, Finset.mem_range]

private lemma nearZeroCount_le_countedSet (R : IncrementTree) {q₁ x₁ : ℕ} (hx : 1 ≤ x₁) :
    R.nearZeroCount q₁ x₁ ≤ (countedSet R q₁ x₁).card := by
  have h := IncrementTree.nearZeroCount_le_card (R := R) (q := q₁) (x := x₁) hx
  simpa [countedSet] using h

/-- **A thin level in the limit gives thin levels in the trees.** If the part of the tree coded by
`(e, z)` above the ancestor at height `h` of `q` goes deeper than a level `i δ` and has little mass
near it, then every large tree whose code is close to `(e, z)` has a vertex at height `⌈h √(2 n)⌉`
whose subtree has at most `(1 - κ) n` edges and a thin level. -/
theorem exists_forall_hasThinLevel {e z : C(I, ℝ)} (h0 : e 0 = 0)
    (hfib : ∀ s t, codingDist e s t = 0 → z s = z t) {q : I} {h κ : ℝ} (hq : h < e q)
    (hκ : 0 < κ) (hκe : ∀ t : I, (t : ℝ) ≤ 2 * κ → e t < h) {a A η c δ : ℝ} {i : ℕ}
    (hc : 0 < c) (hδ : 0 < δ) (hai : a ≤ i * δ) (hiA : i * δ ≤ A)
    (hdeep : ∃ t, h < intervalMin e q t ∧
      z t < z (ancestorTime e q h) - (9 / 8 : ℝ) ^ (1 / 4 : ℝ) * (i * δ + η))
    (hthin : volume.real {t : I | h ≤ intervalMin e q t ∧
      z t ≤ z (ancestorTime e q h) - (9 / 8 : ℝ) ^ (1 / 4 : ℝ) * ((i - 1) * δ) ∧
      ∀ s, IsAncestorTime e s t → h ≤ e s →
        z (ancestorTime e q h) - (9 / 8 : ℝ) ^ (1 / 4 : ℝ) * ((i + 1) * δ) ≤ z s} <
      c / 2 * δ ^ (13 / 4 : ℝ)) :
    ∃ U ∈ 𝓝 (e, z), ∀ᶠ n : ℕ in atTop, ∀ T : IncrementTreeWithEdges n, T.scaledCode ∈ U →
      ∃ (l : List IncrementTree.SpineStep) (R : IncrementTree), IncrementTree.assemble l R = T.1 ∧
        l.length = ⌈h * √(2 * n)⌉₊ ∧ (R.numNodes : ℝ) ≤ (1 - κ) * n ∧
        R.HasThinLevel a A η c δ ((n : ℝ) ^ (1 / 4 : ℝ)) := by
  classical
  let γ : ℝ := (9 / 8 : ℝ) ^ (1 / 4 : ℝ)
  let c' : I := ancestorTime e q h
  let v : ℝ := c / 2 * δ ^ (13 / 4 : ℝ)
  let iR : ℝ := (i : ℝ)
  let F : Set I := {t : I | h ≤ intervalMin e q t ∧
    z t ≤ z c' - γ * ((iR - 1) * δ) ∧
    ∀ s, IsAncestorTime e s t → h ≤ e s → z c' - γ * ((iR + 1) * δ) ≤ z s}
  have hh_gt : 0 < h := by
    have h1 : e (0 : I) < h := hκe 0 (by
      change (0 : ℝ) ≤ 2 * κ
      positivity)
    simpa [h0] using h1
  have hh_nonneg : 0 ≤ h := hh_gt.le
  have hγ : 0 < γ := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 9 / 8) _
  have hv : 0 < v := by dsimp [v]; positivity
  have hthin' : volume.real F < v := by
    simpa [F, v, c', γ, iR] using hthin
  by_contra hconcl
  -- extract sequences
  have hchoice : ∀ j : ℕ, ∃ n : ℕ, ∃ _ : j ≤ n, ∃ T : IncrementTreeWithEdges n,
      dist T.scaledCode (e, z) < 1 / ((j : ℝ) + 1) ∧ ¬ ThinConcl a A η c δ h κ n T := by
    intro j
    let U : Set (C(I, ℝ) × C(I, ℝ)) := Metric.ball (e, z) (1 / ((j : ℝ) + 1))
    have hU : U ∈ 𝓝 (e, z) := Metric.ball_mem_nhds _ (by positivity)
    have hnot : ¬ ∀ᶠ n : ℕ in atTop, ∀ T : IncrementTreeWithEdges n, T.scaledCode ∈ U →
        ThinConcl a A η c δ h κ n T := by
      intro hP
      exact hconcl ⟨U, hU, hP⟩
    rw [Filter.not_eventually] at hnot
    rw [Filter.frequently_atTop] at hnot
    obtain ⟨n, hn, hTn⟩ := hnot j
    push Not at hTn
    obtain ⟨T, hTU, hfail⟩ := hTn
    refine ⟨n, hn, T, ?_, hfail⟩
    simpa [U, Metric.mem_ball, dist_comm] using hTU
  choose nfun hnj Tfun hTdist hTfail using hchoice
  have hn_top : Tendsto nfun atTop atTop := tendsto_atTop_mono hnj tendsto_id
  have hcode_lim : Tendsto (fun j => (Tfun j).scaledCode) atTop (𝓝 (e, z)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hinv : Tendsto (fun j : ℕ => (1 : ℝ) / ((j : ℝ) + 1)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun j : ℕ => ((j : ℝ) + 1)) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      simpa [Function.comp_def] using tendsto_inv_atTop_zero.comp h1
    obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp (hinv.eventually (Iio_mem_nhds hε))
    exact ⟨J, fun j hj => lt_of_lt_of_le (hTdist j) (le_of_lt (hJ j hj))⟩
  have he : Tendsto (fun j => (Tfun j).scaledContour) atTop (𝓝 e) :=
    (continuous_fst.tendsto (e, z)).comp hcode_lim
  have hz : Tendsto (fun j => (Tfun j).scaledLabels) atTop (𝓝 z) :=
    (continuous_snd.tendsto (e, z)).comp hcode_lim
  -- definitions
  let Mr : ℕ → ℝ := fun j => 2 * (nfun j : ℝ)
  let M : ℕ → ℕ := fun j => 2 * nfun j
  let H : ℕ → ℕ → ℕ := fun j r => ((Tfun j).1.contourHeights 0).getD r 0
  let k : ℕ → ℕ := fun j => ⌊Mr j * (q : ℝ)⌋₊
  let kidx : ℕ → ℕ := k
  let Hj : ℕ → ℕ := fun j => ⌈h * √(Mr j)⌉₊
  have hMtop : Tendsto Mr atTop atTop := by
    have h1 : Tendsto (fun j => (nfun j : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hn_top
    simpa [Mr] using h1.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
  have hMpos : ∀ᶠ j in atTop, 0 < Mr j :=
    hMtop.eventually (Filter.eventually_gt_atTop (0 : ℝ))
  have hMposNat : ∀ᶠ j in atTop, 0 < M j := by
    filter_upwards [hMpos] with j hj
    have : (0 : ℝ) < 2 * nfun j := by simpa [Mr] using hj
    exact_mod_cast this
  have hMcast : ∀ j, ((M j : ℕ) : ℝ) = Mr j := by
    intro j; simp [M, Mr, Nat.cast_mul]
  have hk_N : ∀ᶠ j in atTop, k j ≤ M j := by
    filter_upwards [hMpos] with j hj
    have h1 : (k j : ℝ) ≤ Mr j * (q : ℝ) := by
      dsimp [k]
      exact Nat.floor_le (mul_nonneg hj.le q.property.1)
    have h2 : Mr j * (q : ℝ) ≤ (M j : ℝ) := by
      rw [hMcast j]
      have hq1 : (q : ℝ) ≤ 1 := q.property.2
      nlinarith
    have h3 : (k j : ℝ) ≤ (M j : ℝ) := le_trans h1 h2
    exact_mod_cast h3
  have hklim : Tendsto (fun j => (k j : ℝ) / Mr j) atTop (𝓝 (q : ℝ)) :=
    tendsto_floor_mul_div hMtop hMpos
  have hkmul : ∀ᶠ j in atTop, (Tfun j).scaledContour (gridPtOf (M j) (k j)) =
      (H j (k j) : ℝ) / √(Mr j) := by
    filter_upwards [hMposNat, hk_N] with j hjP hjK
    have hsqrt : √(Mr j) ≠ 0 := by
      have : 0 < Mr j := by
        rw [← hMcast j]
        exact_mod_cast hjP
      exact (Real.sqrt_pos.mpr this).ne'
    have hs : (2 * (nfun j : ℝ)) * (gridPtOf (M j) (k j) : ℝ) = (k j : ℝ) := by
      have hcoe := gridPtOf_coe (N := M j) (r := k j) ⟨hjP, hjK⟩
      rw [hcoe]
      have hcast : ((M j : ℕ) : ℝ) = 2 * (nfun j : ℝ) := hMcast j
      rw [hcast]
      have h2n : (0 : ℝ) < 2 * (nfun j : ℝ) := by
        have h1 : (0 : ℝ) < (M j : ℝ) := by exact_mod_cast hjP
        rwa [hMcast j] at h1
      have hnpos : (nfun j : ℝ) ≠ 0 := by
        have : 0 < (nfun j : ℝ) := by linarith
        exact this.ne'
      field_simp [h2n.ne', hnpos]
    have hjP' : 0 < 2 * nfun j := by simpa [M] using hjP
    have hjK' : k j ≤ 2 * nfun j := by simpa [M] using hjK
    have hm := scaledContour_mul_sqrt hjP' (Tfun j) hjK' hs
    rw [eq_div_iff hsqrt, mul_comm]
    exact hm
  have hHk : ∀ᶠ j in atTop, Hj j ≤ H j (k j) := by
    have hgrid_k : Tendsto (fun j => gridPtOf (M j) (k j)) atTop (𝓝 q) := by
      have hklim' : Tendsto (fun j => (k j : ℝ) / ((M j : ℕ) : ℝ)) atTop (𝓝 (q : ℝ)) := by
        simpa [hMcast] using hklim
      exact tendsto_gridPtOf hMposNat hk_N hklim'
    have hev : ∀ᶠ j in atTop, h < (Tfun j).scaledContour (gridPtOf (M j) (k j)) :=
      (tendsto_comp_eval he hgrid_k).eventually (Ioi_mem_nhds hq)
    filter_upwards [hev, hkmul, hMpos] with j hj hkm hjP
    have hsqrt_pos : 0 < √(Mr j) := Real.sqrt_pos.mpr hjP
    have hgt : h * √(Mr j) < (H j (k j) : ℝ) := by
      rw [hkm] at hj
      have := mul_lt_mul_of_pos_right hj hsqrt_pos
      rw [div_mul_cancel₀ _ hsqrt_pos.ne'] at this
      exact this
    have := Nat.ceil_le.mpr hgt.le
    simpa [Hj] using this
  -- choose l, R, k₀
  have hexists : ∀ j, ∃ (l : List IncrementTree.SpineStep) (R : IncrementTree) (k₀ : ℕ),
      Hj j ≤ H j (k j) →
        IncrementTree.assemble l R = (Tfun j).1 ∧ l.length = Hj j ∧
        k₀ ≤ k j ∧ k j ≤ k₀ + 2 * R.numNodes ∧
        k₀ + 2 * R.numNodes ≤ 2 * (Tfun j).1.numNodes ∧
        (∀ i' ≤ 2 * R.numNodes,
          H j (k₀ + i') = Hj j + (R.contourHeights 0).getD i' 0 ∧
          ((Tfun j).1.contourLabels 0).getD (k₀ + i') 0 =
            ((Tfun j).1.contourLabels 0).getD k₀ 0 + (R.contourLabels 0).getD i' 0) ∧
        ∀ r ≤ 2 * (Tfun j).1.numNodes,
          (∀ p, min r (k j) ≤ p → p ≤ max r (k j) → Hj j ≤ H j p) →
            k₀ ≤ r ∧ r ≤ k₀ + 2 * R.numNodes := by
    intro j
    by_cases hj : Hj j ≤ H j (k j)
    · have hk_le' : k j ≤ 2 * (Tfun j).1.numNodes := by
        rw [(Tfun j).2]
        have h1 : (k j : ℝ) ≤ Mr j * (q : ℝ) := by dsimp [k]; exact Nat.floor_le (by
          have : 0 ≤ Mr j := by positivity
          exact mul_nonneg this q.property.1)
        have h2 : Mr j * (q : ℝ) ≤ (M j : ℝ) := by
          rw [hMcast j]
          have hMr0 : 0 ≤ Mr j := mul_nonneg (by norm_num) (Nat.cast_nonneg _)
          have hq1 : (q : ℝ) ≤ 1 := q.property.2
          nlinarith
        have h3 : (k j : ℝ) ≤ (M j : ℝ) := le_trans h1 h2
        have h4 : k j ≤ M j := by exact_mod_cast h3
        simpa [M] using h4
      obtain ⟨l, R, k₀, h1, h2, h3, h4, h5, h6, h7⟩ :=
        IncrementTree.exists_assemble_of_le_height (Tfun j).1 hk_le' hj
      exact ⟨l, R, k₀, fun _ => ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩
    · exact ⟨[], .nil, 0, fun h => absurd h hj⟩
  choose lfun Rfun k₀fun hprops using hexists
  -- extract eventual properties of hprops
  have hT_as : ∀ᶠ j in atTop, IncrementTree.assemble (lfun j) (Rfun j) = (Tfun j).1 := by
    filter_upwards [hHk] with j hj; exact (hprops j hj).1
  have hlen : ∀ᶠ j in atTop, (lfun j).length = Hj j := by
    filter_upwards [hHk] with j hj; exact (hprops j hj).2.1
  have hk₀k : ∀ᶠ j in atTop, k₀fun j ≤ k j := by
    filter_upwards [hHk] with j hj; exact (hprops j hj).2.2.1
  have hk_hi : ∀ᶠ j in atTop, k j ≤ k₀fun j + 2 * (Rfun j).numNodes := by
    filter_upwards [hHk] with j hj; exact (hprops j hj).2.2.2.1
  have hhi_N : ∀ᶠ j in atTop, k₀fun j + 2 * (Rfun j).numNodes ≤ M j := by
    filter_upwards [hHk] with j hj
    have h := (hprops j hj).2.2.2.2.1
    simpa [(Tfun j).2, M] using h
  have hrel : ∀ᶠ j in atTop, ∀ i' ≤ 2 * (Rfun j).numNodes,
      H j (k₀fun j + i') = Hj j + ((Rfun j).contourHeights 0).getD i' 0 ∧
      ((Tfun j).1.contourLabels 0).getD (k₀fun j + i') 0 =
        ((Tfun j).1.contourLabels 0).getD (k₀fun j) 0 +
          ((Rfun j).contourLabels 0).getD i' 0 := by
    filter_upwards [hHk] with j hj; exact (hprops j hj).2.2.2.2.2.1
  have hmax : ∀ᶠ j in atTop, ∀ r ≤ 2 * nfun j,
      (∀ p, min r (k j) ≤ p → p ≤ max r (k j) → Hj j ≤ H j p) →
        k₀fun j ≤ r ∧ r ≤ k₀fun j + 2 * (Rfun j).numNodes := by
    filter_upwards [hHk] with j hj
    have h := (hprops j hj).2.2.2.2.2.2
    simpa [(Tfun j).2] using h

  -- height bound on [k₀, hiEnd]
  have h_ge : ∀ᶠ j in atTop, ∀ s : I, gridPtOf (M j) (k₀fun j) ≤ s →
      s ≤ gridPtOf (M j) (k₀fun j + 2 * (Rfun j).numNodes) → h ≤ (Tfun j).scaledContour s := by
    filter_upwards [hHk, hMposNat, hhi_N, hrel] with j hjH hjP hjN hrelj
    have hk₁ : k₀fun j + 2 * (Rfun j).numNodes ≤ 2 * nfun j := by
      simpa [M] using hjN
    have hk₀k₁ : k₀fun j ≤ k₀fun j + 2 * (Rfun j).numNodes := by omega
    have hsqrt_pos : 0 < √(2 * (nfun j : ℝ)) := by
      have : (0 : ℝ) < M j := by exact_mod_cast hjP
      simpa [M, Nat.cast_mul] using (Real.sqrt_pos.mpr this)
    have ha : ∀ i', k₀fun j ≤ i' → i' ≤ k₀fun j + 2 * (Rfun j).numNodes →
        h * √(2 * (nfun j : ℝ)) ≤ (H j i' : ℝ) := by
      intro i' h1 h2
      have hi' : i' - k₀fun j ≤ 2 * (Rfun j).numNodes := by omega
      have hsum : k₀fun j + (i' - k₀fun j) = i' := by omega
      have hheight := (hrelj (i' - k₀fun j) hi').1
      rw [hsum] at hheight
      have hceil : h * √(Mr j) ≤ (Hj j : ℝ) := by
        have := Nat.le_ceil (h * √(Mr j))
        simpa [Hj] using this
      have hgeq : (Hj j : ℝ) ≤ (H j i' : ℝ) := by
        rw [hheight]
        push_cast
        linarith
      have hsqrt_eq : √(2 * (nfun j : ℝ)) = √(Mr j) := by simp [Mr]
      rw [hsqrt_eq]
      exact le_trans hceil hgeq
    have hjP' : 0 < 2 * nfun j := by simpa [M] using hjP
    have hsc := scaledContour_ge_on_grid_interval hjP' (Tfun j) hk₁ hk₀k₁ ha
    intro s hs0 hs1
    have hs0' : (gridPt (2 * nfun j) hjP (k₀fun j) (hk₀k₁.trans hk₁)) ≤ s := by
      rw [← gridPtOf_eq_gridPt hjP (hk₀k₁.trans hk₁)]
      exact hs0
    have hs1' : s ≤ (gridPt (2 * nfun j) hjP (k₀fun j + 2 * (Rfun j).numNodes) hk₁) := by
      rw [← gridPtOf_eq_gridPt hjP hk₁]
      exact hs1
    exact hsc s hs0' hs1'

  -- step 3: size bound
  have hsize : ∀ᶠ j in atTop, ((Rfun j).numNodes : ℝ) ≤ (1 - κ) * (nfun j : ℝ) := by
    have hltK := eventually_scaledContour_lt he hκ hκe
    filter_upwards [hltK, hMposNat, hk₀k, hk_hi, hhi_N, h_ge] with j hlt hjP hk0k hkhi hjN hge
    have hk0M : k₀fun j ≤ M j := le_trans hk0k (le_trans hkhi hjN)
    have hk₀_le_hi : k₀fun j ≤ k₀fun j + 2 * (Rfun j).numNodes := by omega
    have hge_k₀ := hge (gridPtOf (M j) (k₀fun j)) le_rfl
      (gridPtOf_mono hjP hk₀_le_hi hjN)
    have hnotle : ¬ ((gridPtOf (M j) (k₀fun j) : ℝ) ≤ 2 * κ) := by
      intro hle
      have := hlt (gridPtOf (M j) (k₀fun j)) hle
      linarith
    have hgt : 2 * κ < (gridPtOf (M j) (k₀fun j) : ℝ) := lt_of_not_ge hnotle
    have hcoe : (gridPtOf (M j) (k₀fun j) : ℝ) = (k₀fun j : ℝ) / Mr j := by
      have hcoe' := gridPtOf_coe (N := M j) (r := k₀fun j) ⟨hjP, hk0M⟩
      rw [hcoe', hMcast j]
    have hMposR : 0 < Mr j := by rw [← hMcast j]; exact_mod_cast hjP
    have hk₀_gt : 2 * κ * Mr j < (k₀fun j : ℝ) := by
      rw [hcoe] at hgt
      rwa [lt_div_iff₀ hMposR] at hgt
    have h2R : (2 * (Rfun j).numNodes : ℝ) ≤ (M j : ℝ) - (k₀fun j : ℝ) := by
      have h1 : k₀fun j + 2 * (Rfun j).numNodes ≤ M j := hjN
      have h2 : (k₀fun j : ℝ) + (2 * (Rfun j).numNodes : ℝ) ≤ (M j : ℝ) := by exact_mod_cast h1
      linarith
    have hM_eq : (M j : ℝ) = 2 * (nfun j : ℝ) := hMcast j
    have hR_lt : ((Rfun j).numNodes : ℝ) < (nfun j : ℝ) * (1 - 2 * κ) := by
      have hk₀_gt' : 4 * κ * (nfun j : ℝ) < (k₀fun j : ℝ) := by
        have hMrval : Mr j = 2 * (nfun j : ℝ) := rfl
        rw [hMrval] at hk₀_gt
        linarith
      have hM_eq' : (M j : ℝ) = 2 * (nfun j : ℝ) := hM_eq
      linarith
    have hle : (nfun j : ℝ) * (1 - 2 * κ) ≤ (nfun j : ℝ) * (1 - κ) := by
      have hn0 : (0 : ℝ) ≤ nfun j := Nat.cast_nonneg _
      nlinarith
    have hfinal := le_of_lt (lt_of_lt_of_le hR_lt hle)
    have hcomm : (nfun j : ℝ) * (1 - κ) = (1 - κ) * (nfun j : ℝ) := by ring
    rwa [hcomm] at hfinal

  -- hzk0: labels at k₀ converge to z c'
  have hzk0 : Tendsto (fun j => (Tfun j).scaledLabels (gridPtOf (M j) (k₀fun j))) atTop (𝓝 (z c'))
      := by
    have hHk₀ : ∀ᶠ j in atTop, √(2 * (nfun j : ℝ)) *
        (Tfun j).scaledContour (gridPtOf (M j) (k₀fun j)) = ⌈h * √(2 * (nfun j : ℝ))⌉₊ := by
      filter_upwards [hrel, hMposNat, hk₀k, hk_hi, hhi_N] with j hrelj hjP hk0k hkhi hjN
      have hk0M : k₀fun j ≤ M j := le_trans hk0k (le_trans hkhi hjN)
      have h2n : 0 < 2 * nfun j := by simpa [M] using hjP
      have hHj0 : ((Tfun j).1.contourHeights 0).getD (k₀fun j) 0 = Hj j := by
        have h := (hrelj 0 (by omega)).1
        have h0r : ((Rfun j).contourHeights 0).getD 0 0 = 0 := getD_contourHeights_zero (Rfun j)
        rw [Nat.add_zero, h0r, add_zero] at h
        simpa [H] using h
      have hs : (2 * (nfun j : ℝ)) * (gridPtOf (M j) (k₀fun j) : ℝ) = (k₀fun j : ℝ) := by
        have hcoe := gridPtOf_coe (N := M j) (r := k₀fun j) ⟨hjP, hk0M⟩
        rw [hcoe]
        have hcast : ((M j : ℕ) : ℝ) = 2 * (nfun j : ℝ) := hMcast j
        rw [hcast]
        have h2nR : (0 : ℝ) < 2 * (nfun j : ℝ) := by
          have h1 : (0 : ℝ) < (M j : ℝ) := by exact_mod_cast hjP
          rwa [hMcast j] at h1
        have hnpos : (nfun j : ℝ) ≠ 0 := by
          have : 0 < (nfun j : ℝ) := by linarith
          exact this.ne'
        field_simp [h2nR.ne', hnpos]
      have hm := scaledContour_mul_sqrt h2n (Tfun j) (by simpa [M] using hk0M) hs
      rw [hHj0] at hm
      simpa [Hj, Mr] using hm
    exact tendsto_label_k0 hfib hh_nonneg hq.le hn_top he hz
      (by simpa [Mr] using hklim) hk₀k hk_hi (by filter_upwards with j; omega)
      (by filter_upwards [hhi_N] with j hj; simpa [M] using hj)
      (by filter_upwards [h_ge] with j hj; simpa [M] using hj) hHk₀

  -- Step 4: depth
  obtain ⟨td, htd_lt, htd_lab⟩ := hdeep
  let rd : ℕ → ℕ := fun j => ⌊Mr j * (td : ℝ)⌋₊
  have hrdlim : Tendsto (fun j => (rd j : ℝ) / Mr j) atTop (𝓝 (td : ℝ)) :=
    tendsto_floor_mul_div hMtop hMpos
  have hrd_N : ∀ᶠ j in atTop, rd j ≤ 2 * nfun j := by
    filter_upwards [hMpos] with j hj
    have h1 : (rd j : ℝ) ≤ Mr j * (td : ℝ) := Nat.floor_le (mul_nonneg hj.le td.property.1)
    have h2 : Mr j * (td : ℝ) ≤ Mr j := by
      have h := td.property.2
      nlinarith
    have h3 : (rd j : ℝ) ≤ 2 * (nfun j : ℝ) := by simpa [Mr] using le_trans h1 h2
    exact_mod_cast h3
  have hheight_between : ∀ᶠ j in atTop, ∀ p, min (rd j) (k j) ≤ p → p ≤ max (rd j) (k j) →
      ⌈h * √(2 * (nfun j : ℝ))⌉₊ ≤ H j p := by
    have hkN : ∀ᶠ j in atTop, k j ≤ 2 * nfun j := by
      filter_upwards [hk_N] with j hj; simpa [M] using hj
    exact eventually_heights_ge htd_lt hn_top he hklim hrdlim hkN hrd_N
  have hrd_bounds : ∀ᶠ j in atTop, k₀fun j ≤ rd j ∧ rd j ≤ k₀fun j + 2 * (Rfun j).numNodes := by
    filter_upwards [hheight_between, hmax, hrd_N] with j hhb hmaxj hrdN
    exact hmaxj (rd j) hrdN hhb
  -- limit of scaled labels at rd is z td
  have hrd_lim_grid : Tendsto (fun j => gridPtOf (M j) (rd j)) atTop (𝓝 td) := by
    have hrd_M : ∀ᶠ j in atTop, rd j ≤ M j := by
      filter_upwards [hrd_N] with j hj; simpa [M] using hj
    have hrdlim' : Tendsto (fun j => (rd j : ℝ) / ((M j : ℕ) : ℝ)) atTop (𝓝 (td : ℝ)) := by
      simpa [hMcast] using hrdlim
    exact tendsto_gridPtOf hMposNat hrd_M hrdlim'
  have hz_rd : Tendsto (fun j => (Tfun j).scaledLabels (gridPtOf (M j) (rd j))) atTop (𝓝 (z td)) :=
    tendsto_comp_eval hz hrd_lim_grid
  have hKpos : ∀ᶠ j in atTop, 0 < ((nfun j : ℝ) ^ (1 / 4 : ℝ)) := by
    filter_upwards [hMposNat] with j hj
    have hnpos : 0 < nfun j := by
      have : 0 < M j := hj
      simp only [M] at this
      omega
    have hnposR : (0 : ℝ) < (nfun j : ℝ) := by exact_mod_cast hnpos
    exact Real.rpow_pos_of_pos hnposR _
  have hdeep_ev : ∀ᶠ j in atTop,
      ∃ y ∈ (Rfun j).vertexLabels 0,
        (y : ℝ) ≤ -((iR * δ + η) * ((nfun j : ℝ) ^ (1 / 4 : ℝ))) := by
    have hlim_sub : Tendsto (fun j => (Tfun j).scaledLabels (gridPtOf (M j) (rd j)) -
        (Tfun j).scaledLabels (gridPtOf (M j) (k₀fun j))) atTop (𝓝 (z td - z c')) :=
      hz_rd.sub hzk0
    have hev_le : ∀ᶠ j in atTop, (Tfun j).scaledLabels (gridPtOf (M j) (rd j)) -
        (Tfun j).scaledLabels (gridPtOf (M j) (k₀fun j)) ≤ -γ * (iR * δ + η) := by
      have hlt : z td - z c' < -γ * (iR * δ + η) := by
        -- htd_lab : z td < z c' - γ * (iR * δ + η)
        linarith
      exact (hlim_sub.eventually (Iio_mem_nhds hlt)).mono fun j hj => le_of_lt hj
    filter_upwards [hev_le, hrd_bounds, hrel, hMposNat, hk₀k, hk_hi, hhi_N, hrd_N, hKpos]
      with j hle hbounds hrelj hjP hk0k hkhi hjN hrdN hKj
    let i₀ := rd j - k₀fun j
    have hk₀_rd : k₀fun j ≤ rd j := hbounds.1
    have hi₀ : i₀ ≤ 2 * (Rfun j).numNodes := by
      dsimp [i₀]; omega
    have hsum : k₀fun j + i₀ = rd j := by dsimp [i₀]; omega
    have hk0M : k₀fun j ≤ M j := le_trans hk0k (le_trans hkhi hjN)
    have hrdM : rd j ≤ M j := by simpa [M] using hrdN
    have hk0_rdM : k₀fun j + i₀ ≤ 2 * nfun j := by
      rw [hsum]
      simpa [M] using hrdM
    have hnpos : 0 < nfun j := by
      have : 0 < M j := hjP
      simp only [M] at this
      omega
    have hrelj' := hrelj i₀ hi₀
    have hrel_lab : ((Tfun j).1.contourLabels 0).getD (k₀fun j + i₀) 0 =
        ((Tfun j).1.contourLabels 0).getD (k₀fun j) 0 +
          ((Rfun j).contourLabels 0).getD i₀ 0 := hrelj'.2
    have hsub := scaledLabels_sub_of_relation hnpos (Tfun j) (R := Rfun j)
      (k₀ := k₀fun j) (i := i₀) (by simpa [M] using hk0M) hk0_rdM hrel_lab
    rw [hsum] at hsub
    have hall : (Tfun j).scaledLabels (gridPtOf (M j) (rd j)) -
        (Tfun j).scaledLabels (gridPtOf (M j) (k₀fun j)) =
        (9 / (8 * (nfun j : ℝ)) : ℝ) ^ (1 / 4 : ℝ) *
          (((Rfun j).contourLabels 0).getD i₀ 0 : ℝ) := hsub
    -- rewrite hle with hall
    rw [hall] at hle
    have hcne : (9 / (8 * (nfun j : ℝ)) : ℝ) ^ (1 / 4 : ℝ) =
        ((9 / 8 : ℝ) ^ (1 / 4 : ℝ)) / ((nfun j : ℝ) ^ (1 / 4 : ℝ)) := c_n_eq hnpos
    rw [hcne] at hle
    have hγne : ((9 / 8 : ℝ) ^ (1 / 4 : ℝ)) ≠ 0 := hγ.ne'
    have hKne : ((nfun j : ℝ) ^ (1 / 4 : ℝ)) ≠ 0 := hKj.ne'
    have hmul := mul_le_mul_of_nonneg_left hle
      (by positivity : 0 ≤ ((nfun j : ℝ) ^ (1 / 4 : ℝ)) / ((9 / 8 : ℝ) ^ (1 / 4 : ℝ)))
    have hL : (((nfun j : ℝ) ^ (1 / 4 : ℝ)) / ((9 / 8 : ℝ) ^ (1 / 4 : ℝ))) *
        ((((9 / 8 : ℝ) ^ (1 / 4 : ℝ)) / ((nfun j : ℝ) ^ (1 / 4 : ℝ))) *
          (((Rfun j).contourLabels 0).getD i₀ 0 : ℝ)) =
        (((Rfun j).contourLabels 0).getD i₀ 0 : ℝ) := by
      field_simp [hγne, hKne]
    have hR : (((nfun j : ℝ) ^ (1 / 4 : ℝ)) / ((9 / 8 : ℝ) ^ (1 / 4 : ℝ))) *
        (-((9 / 8 : ℝ) ^ (1 / 4 : ℝ)) * (iR * δ + η)) =
        -((iR * δ + η) * ((nfun j : ℝ) ^ (1 / 4 : ℝ))) := by
      field_simp [hγne]
    rw [hL, hR] at hmul
    refine ⟨((Rfun j).contourLabels 0).getD i₀ 0, ?_, ?_⟩
    · have hlen : i₀ < ((Rfun j).contourLabels 0).length := by
        rw [IncrementTree.length_contourLabels]
        omega
      have hmem : ((Rfun j).contourLabels 0).getD i₀ 0 ∈ (Rfun j).contourLabels 0 := by
        rw [List.getD_eq_getElem _ 0 hlen]
        exact List.getElem_mem _
      exact (IncrementTree.mem_contourLabels_iff (Rfun j) 0 _).mp hmem
    · exact hmul

  -- Outer open set for the thin set F
  have hF_lt : volume F < ENNReal.ofReal v := by
    rw [← MeasureTheory.ofReal_measureReal (μ := volume) (s := F)]
    exact (ENNReal.ofReal_lt_ofReal_iff hv).mpr hthin'
  obtain ⟨O, hFO, hOopen, hOvol⟩ := Set.exists_isOpen_lt_of_lt F (ENNReal.ofReal v) hF_lt
  have hOreal : volume.real O < v := by
    have h1 : ENNReal.ofReal (volume.real O) < ENNReal.ofReal v := by
      rwa [MeasureTheory.ofReal_measureReal (μ := volume) (s := O)]
    exact (ENNReal.ofReal_lt_ofReal_iff hv).mp h1

  let Kfun : ℕ → ℝ := fun j => (nfun j : ℝ) ^ (1 / 4 : ℝ)
  let q1 : ℕ → ℕ := fun j => ⌊δ * Kfun j⌋₊ - 3
  let x1 : ℕ → ℕ := fun j => ⌈(iR * δ) * Kfun j⌉₊ + 1
  have hKtop : Tendsto Kfun atTop atTop := by
    have h1 : Tendsto (fun j => (nfun j : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hn_top
    have h2 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp h1
    simpa [Kfun, Function.comp_def] using h2
  have hδK_top : Tendsto (fun j => δ * Kfun j) atTop atTop :=
    hKtop.const_mul_atTop hδ
  have hq1_ge3 : ∀ᶠ j in atTop, 3 ≤ ⌊δ * Kfun j⌋₊ := by
    filter_upwards [hδK_top.eventually (Filter.eventually_ge_atTop (3 : ℝ))] with j hj
    exact Nat.le_floor hj
  have hx1_ge1 : ∀ᶠ j in atTop, 1 ≤ x1 j := by
    filter_upwards with j
    dsimp [x1]
    omega

  have hJsub : ∀ᶠ j in atTop, ∀ i₁ ∈ countedSet (Rfun j) (q1 j) (x1 j),
      Set.Icc (gridPtOf (M j) (k₀fun j + i₁)) (gridPtOf (M j) (k₀fun j + i₁ + 1)) ⊆ O := by
    by_contra hnot
    rw [Filter.not_eventually] at hnot
    obtain ⟨φ, hφ, hfail⟩ := extraction_of_frequently_atTop hnot
    have hfail' : ∀ k, ∃ p : ℕ × I, p.1 ∈ countedSet (Rfun (φ k)) (q1 (φ k)) (x1 (φ k)) ∧
        p.2 ∈ Set.Icc (gridPtOf (M (φ k)) (k₀fun (φ k) + p.1))
          (gridPtOf (M (φ k)) (k₀fun (φ k) + p.1 + 1)) ∧ p.2 ∉ O := by
      intro k
      have hk := hfail k
      push Not at hk
      obtain ⟨i₁, hi₁, hnotsub⟩ := hk
      rw [Set.not_subset] at hnotsub
      obtain ⟨s, hsI, hsO⟩ := hnotsub
      exact ⟨(i₁, s), hi₁, hsI, hsO⟩
    choose p hp using hfail'
    let i₁ : ℕ → ℕ := fun k => (p k).1
    let s : ℕ → I := fun k => (p k).2
    have hmem_i₁ : ∀ k, i₁ k ∈ countedSet (Rfun (φ k)) (q1 (φ k)) (x1 (φ k)) :=
      fun k => (hp k).1
    have hs_I : ∀ k, s k ∈ Set.Icc (gridPtOf (M (φ k)) (k₀fun (φ k) + i₁ k))
        (gridPtOf (M (φ k)) (k₀fun (φ k) + i₁ k + 1)) := fun k => (hp k).2.1
    have hs_O : ∀ k, s k ∉ O := fun k => (hp k).2.2
    obtain ⟨t, ψ, hψ, hslim⟩ := CompactSpace.tendsto_subseq s
    let χ : ℕ → ℕ := φ ∘ ψ
    have hχ : StrictMono χ := hφ.comp hψ
    have hχtop : Tendsto χ atTop atTop := hχ.tendsto_atTop
    let i₁' : ℕ → ℕ := fun k => i₁ (ψ k)
    let s' : ℕ → I := fun k => s (ψ k)
    have hslim' : Tendsto s' atTop (𝓝 t) := hslim
    have hmem' : ∀ k, i₁' k ∈ countedSet (Rfun (χ k)) (q1 (χ k)) (x1 (χ k)) :=
      fun k => hmem_i₁ (ψ k)
    have hs_I' : ∀ k, s' k ∈ Set.Icc (gridPtOf (M (χ k)) (k₀fun (χ k) + i₁' k))
        (gridPtOf (M (χ k)) (k₀fun (χ k) + i₁' k + 1)) := fun k => hs_I (ψ k)
    have hs_O' : ∀ k, s' k ∉ O := fun k => hs_O (ψ k)
    have htO : t ∉ O := by
      intro ht
      obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
        (hslim'.eventually (hOopen.mem_nhds ht))
      exact hs_O' K (hK K le_rfl)
    -- limits along χ
    have hMposχ : ∀ᶠ k in atTop, 0 < M (χ k) := hχtop.eventually hMposNat
    have hMposRχ : ∀ᶠ k in atTop, 0 < Mr (χ k) := hχtop.eventually hMpos
    have hMtopχ : Tendsto (fun k => Mr (χ k)) atTop atTop := hMtop.comp hχtop
    have hk_Nχ : ∀ᶠ k in atTop, kidx (χ k) ≤ M (χ k) := hχtop.eventually hk_N
    have hk₀kχ : ∀ᶠ k in atTop, k₀fun (χ k) ≤ kidx (χ k) := hχtop.eventually hk₀k
    have hk_hiχ : ∀ᶠ k in atTop, kidx (χ k) ≤ k₀fun (χ k) + 2 * (Rfun (χ k)).numNodes :=
      hχtop.eventually hk_hi
    have hhi_Nχ : ∀ᶠ k in atTop, k₀fun (χ k) + 2 * (Rfun (χ k)).numNodes ≤ M (χ k) :=
      hχtop.eventually hhi_N
    have hrelχ : ∀ᶠ k in atTop, ∀ i' ≤ 2 * (Rfun (χ k)).numNodes,
        H (χ k) (k₀fun (χ k) + i') = Hj (χ k) + ((Rfun (χ k)).contourHeights 0).getD i' 0 ∧
        ((Tfun (χ k)).1.contourLabels 0).getD (k₀fun (χ k) + i') 0 =
          ((Tfun (χ k)).1.contourLabels 0).getD (k₀fun (χ k)) 0 +
            ((Rfun (χ k)).contourLabels 0).getD i' 0 := hχtop.eventually hrel
    have h_geχ : ∀ᶠ k in atTop, ∀ u : I, gridPtOf (M (χ k)) (k₀fun (χ k)) ≤ u →
        u ≤ gridPtOf (M (χ k)) (k₀fun (χ k) + 2 * (Rfun (χ k)).numNodes) →
        h ≤ (Tfun (χ k)).scaledContour u := hχtop.eventually h_ge
    have heχ : Tendsto (fun k => (Tfun (χ k)).scaledContour) atTop (𝓝 e) := he.comp hχtop
    have hzχ : Tendsto (fun k => (Tfun (χ k)).scaledLabels) atTop (𝓝 z) := hz.comp hχtop
    have hklimχ : Tendsto (fun k => (kidx (χ k) : ℝ) / Mr (χ k)) atTop (𝓝 (q : ℝ)) :=
      hklim.comp hχtop
    have hzk0χ : Tendsto (fun k => (Tfun (χ k)).scaledLabels (gridPtOf (M (χ k)) (k₀fun (χ k))))
        atTop (𝓝 (z c')) := hzk0.comp hχtop
    let w : ℕ → ℕ := fun k => k₀fun (χ k) + i₁' k + 1
    -- limits of w/M
    have hw_limits : Tendsto (fun k => (w k : ℝ) / (2 * (nfun (χ k) : ℝ))) atTop (𝓝 (t : ℝ)) := by
      have hNtopχ : Tendsto (fun k => 2 * (nfun (χ k) : ℝ)) atTop atTop := hMtopχ
      have hposχ : ∀ᶠ k in atTop, 0 < 2 * nfun (χ k) := by
        filter_upwards [hχtop.eventually hMposNat] with k hk
        exact hk
      have haN : ∀ᶠ k in atTop, (k₀fun (χ k) + i₁' k) + 1 ≤ 2 * nfun (χ k) := by
        filter_upwards [Eventually.of_forall hmem', hhi_Nχ] with k hk hhi
        have h1 : i₁' k < 2 * (Rfun (χ k)).numNodes := by
          rw [mem_countedSet_iff] at hk
          exact hk.1
        have h2 : k₀fun (χ k) + i₁' k + 1 ≤ M (χ k) := by omega
        simpa [M] using h2
      have hs_between : ∀ᶠ k in atTop, gridPtOf (M (χ k)) (k₀fun (χ k) + i₁' k) ≤ s' k ∧
          s' k ≤ gridPtOf (M (χ k)) (k₀fun (χ k) + i₁' k + 1) := by
        filter_upwards with k
        exact hs_I' k
      have hposχ' : ∀ᶠ k in atTop, 0 < 2 * nfun (χ k) := by
        filter_upwards [hχtop.eventually hMposNat] with k hk
        simpa [M] using hk
      have hres := tendsto_grid_of_between (n := fun k => nfun (χ k)) hNtopχ hposχ'
        haN hs_between hslim'
      simpa [w, add_assoc] using hres.2
    -- w is ≤ M
    have hw_M : ∀ᶠ k in atTop, w k ≤ M (χ k) := by
      filter_upwards [Eventually.of_forall hmem', hhi_Nχ] with k hk hhi
      have h1 : i₁' k < 2 * (Rfun (χ k)).numNodes := by
        rw [mem_countedSet_iff] at hk
        exact hk.1
      dsimp [w]
      omega
    have hw_Mr : ∀ᶠ k in atTop, w k ≤ M (χ k) := hw_M
    have hgrid_w : Tendsto (fun k => gridPtOf (M (χ k)) (w k)) atTop (𝓝 t) := by
      have hwlim' : Tendsto (fun k => (w k : ℝ) / ((M (χ k) : ℕ) : ℝ)) atTop (𝓝 (t : ℝ)) := by
        refine hw_limits.congr' ?_
        filter_upwards with k
        rw [hMcast (χ k)]
      exact tendsto_gridPtOf hMposχ hw_M hwlim'
    have hz_w : Tendsto (fun k => (Tfun (χ k)).scaledLabels (gridPtOf (M (χ k)) (w k)))
        atTop (𝓝 (z t)) := tendsto_comp_eval hzχ hgrid_w
    -- Part 1 of t ∈ F: h ≤ intervalMin e q t
    have hF1 : h ≤ intervalMin e q t := by
      have hk₀r : ∀ᶠ k in atTop, k₀fun (χ k) ≤ w k := by
        filter_upwards with k; dsimp [w]; omega
      have hr_hi : ∀ᶠ k in atTop, w k ≤ k₀fun (χ k) + 2 * (Rfun (χ k)).numNodes := by
        filter_upwards [Eventually.of_forall hmem'] with k hk
        have h1 : i₁' k < 2 * (Rfun (χ k)).numNodes := by
          rw [mem_countedSet_iff] at hk
          exact hk.1
        dsimp [w]; omega
      have hkN : Tendsto (fun k => (kidx (χ k) : ℝ) / ((M (χ k) : ℕ) : ℝ)) atTop (𝓝 (q : ℝ)) := by
        refine hklimχ.congr' ?_
        filter_upwards with k
        rw [hMcast (χ k)]
      have hwN : Tendsto (fun k => (w k : ℝ) / ((M (χ k) : ℕ) : ℝ)) atTop (𝓝 (t : ℝ)) := by
        refine hw_limits.congr' ?_
        filter_upwards with k
        rw [hMcast (χ k)]
      exact intervalMin_ge_of_grid_interval (e := e) (q := q) (t := t) (h := h) hq.le
        (he := heχ) (N := fun k => M (χ k)) (k := fun k => kidx (χ k)) (k₀ := fun k => k₀fun (χ k))
        (r := w) (hiEnd := fun k => k₀fun (χ k) + 2 * (Rfun (χ k)).numNodes)
        hkN hwN hMposχ hk₀kχ hk_hiχ hk₀r hr_hi hhi_Nχ h_geχ
    -- Part 2 of t ∈ F: z t ≤ z c' - γ * ((iR - 1) * δ)
    have hF2 : z t ≤ z c' - γ * ((iR - 1) * δ) := by
      have hLR_lt : ∀ k, ((Rfun (χ k)).contourLabels 0).getD (i₁' k + 1) 0 +
          (x1 (χ k) : ℤ) < (q1 (χ k) : ℤ) := by
        intro k
        have hk := hmem' k
        rw [mem_countedSet_iff] at hk
        exact hk.2.2.1
      have hbound : ∀ᶠ k in atTop, ((Rfun (χ k)).contourLabels 0).getD (i₁' k + 1) 0 ≤
          -(((iR - 1) * δ) * Kfun (χ k)) := by
        filter_upwards [hχtop.eventually hq1_ge3, hχtop.eventually hMposNat] with k hq3 hMp
        have hkpos : 0 < nfun (χ k) := by
          have : 0 < M (χ k) := hMp
          simp only [M] at this; omega
        have hkp' : 0 < Kfun (χ k) :=
          Real.rpow_pos_of_pos (by exact_mod_cast hkpos) _
        have hb := bound_LR_of_counted (i := i) (δ := δ) (K := Kfun (χ k))
          (q₁ := q1 (χ k)) (x₁ := x1 (χ k))
          (LR := ((Rfun (χ k)).contourLabels 0).getD (i₁' k + 1) 0)
          hδ hkp' hq3 rfl rfl (hLR_lt k)
        have hcomm : -(((iR - 1) * δ) * Kfun (χ k)) = -((iR - 1) * δ * Kfun (χ k)) := by ring
        rwa [hcomm]
      have hbound_cn : ∀ᶠ k in atTop, (9 / (8 * (nfun (χ k) : ℝ)) : ℝ) ^ (1 / 4 : ℝ) *
          (((Rfun (χ k)).contourLabels 0).getD (i₁' k + 1) 0 : ℝ) ≤
          -γ * ((iR - 1) * δ) := by
        filter_upwards [hbound, hχtop.eventually hMposNat] with k hk hkp
        have hkpos : 0 < nfun (χ k) := by
          have : 0 < M (χ k) := hkp
          simp only [M] at this; omega
        have hk' : (((Rfun (χ k)).contourLabels 0).getD (i₁' k + 1) 0 : ℝ) ≤
            -((iR - 1) * δ) * ((nfun (χ k) : ℝ) ^ (1 / 4 : ℝ)) := by
          simpa [Kfun, mul_assoc] using hk
        have h1 := c_n_mul_le hkpos (A := (iR - 1) * δ) (LR :=
          (((Rfun (χ k)).contourLabels 0).getD (i₁' k + 1) 0 : ℝ)) hγ hk'
        simpa [γ] using h1
      -- connect to scaledLabels difference
      have hdiff_eq : ∀ᶠ k in atTop,
          (Tfun (χ k)).scaledLabels (gridPtOf (M (χ k)) (w k)) -
            (Tfun (χ k)).scaledLabels (gridPtOf (M (χ k)) (k₀fun (χ k))) =
          (9 / (8 * (nfun (χ k) : ℝ)) : ℝ) ^ (1 / 4 : ℝ) *
            (((Rfun (χ k)).contourLabels 0).getD (i₁' k + 1) 0 : ℝ) := by
        filter_upwards [Eventually.of_forall hmem', hrelχ, hχtop.eventually hMposNat,
            hχtop.eventually hhi_N,
          hk₀kχ, hk_hiχ, hχtop.eventually hk_N] with k hk hrelk hkp hhi hk0k hkhi hkN
        have h1 : i₁' k < 2 * (Rfun (χ k)).numNodes := by
          rw [mem_countedSet_iff] at hk
          exact hk.1
        have hi' : i₁' k + 1 ≤ 2 * (Rfun (χ k)).numNodes := by omega
        have hk0M : k₀fun (χ k) ≤ M (χ k) := le_trans hk0k (le_trans hkhi hhi)
        have hkiM : k₀fun (χ k) + (i₁' k + 1) ≤ M (χ k) := by
          have : k₀fun (χ k) + (i₁' k + 1) ≤ k₀fun (χ k) + 2 * (Rfun (χ k)).numNodes := by omega
          exact le_trans this hhi
        have hw_eq : k₀fun (χ k) + (i₁' k + 1) = w k := by dsimp only [w]; omega
        have hrelk' := (hrelk (i₁' k + 1) hi').2
        rw [hw_eq] at hrelk'
        have hkpos : 0 < nfun (χ k) := by
          have : 0 < M (χ k) := hkp
          simp only [M] at this; omega
        have hsub := scaledLabels_sub_of_relation hkpos (Tfun (χ k)) (R := Rfun (χ k))
          (k₀ := k₀fun (χ k)) (i := i₁' k + 1)
          (by simpa [M] using hk0M) (by simpa [M] using hkiM) hrelk'
        rw [hw_eq] at hsub
        exact hsub
      have hdiff_le : ∀ᶠ k in atTop,
          (Tfun (χ k)).scaledLabels (gridPtOf (M (χ k)) (w k)) -
            (Tfun (χ k)).scaledLabels (gridPtOf (M (χ k)) (k₀fun (χ k))) ≤
            -γ * ((iR - 1) * δ) := by
        filter_upwards [hdiff_eq, hbound_cn] with k heq hle
        rwa [heq]
      have hlim_diff : Tendsto (fun k =>
          (Tfun (χ k)).scaledLabels (gridPtOf (M (χ k)) (w k)) -
            (Tfun (χ k)).scaledLabels (gridPtOf (M (χ k)) (k₀fun (χ k))))
          atTop (𝓝 (z t - z c')) := hz_w.sub hzk0χ
      have hle_lim : z t - z c' ≤ -γ * ((iR - 1) * δ) :=
        le_of_tendsto hlim_diff hdiff_le
      linarith
    -- Part 3: ancestor bound
    have hF3 : ∀ s, IsAncestorTime e s t → h ≤ e s →
        z c' - γ * ((iR + 1) * δ) ≤ z s := by
      intro s hanc_s hs_ge
      let b : ℝ := e s
      have hb_ge_h : h ≤ b := hs_ge
      have hb_nonneg : 0 ≤ b := le_trans hh_nonneg hs_ge
      have hb_le_et : b ≤ e t := by
        have h := hanc_s.2
        have hle := intervalMin_le_right e s t
        linarith
      by_cases hbeq : b = e t
      · -- Case 1: b = e t
        have hcd : codingDist e s t = 0 := by
          dsimp [codingDist]
          have h := hanc_s.2
          linarith
        have hzs : z s = z t := hfib s t hcd
        have hanc_cond : ∀ k, -(q1 (χ k) : ℤ) <
            ((Rfun (χ k)).contourLabels 0).getD (i₁' k + 1) 0 + (x1 (χ k) : ℤ) := by
          intro k
          have hk := hmem' k
          rw [mem_countedSet_iff] at hk
          exact hk.2.2.2 (i₁' k + 1) le_rfl (by
            intro r hr1 hr2
            have : r = i₁' k + 1 := by omega
            rw [this])
        have hLR_ge : ∀ᶠ k in atTop, -(((iR + 1) * δ) * Kfun (χ k)) ≤
            (((Rfun (χ k)).contourLabels 0).getD (i₁' k + 1) 0 : ℝ) := by
          filter_upwards [hχtop.eventually hq1_ge3, hχtop.eventually hMposNat] with k hq3 hMp
          have hkpos : 0 < nfun (χ k) := by
            have : 0 < M (χ k) := hMp; simp only [M] at this; omega
          have hkp' : 0 < Kfun (χ k) := Real.rpow_pos_of_pos (by exact_mod_cast hkpos) _
          have hb := bound_LR_anc_of_counted (i := i) (δ := δ) (K := Kfun (χ k))
            (q₁ := q1 (χ k)) (x₁ := x1 (χ k))
            (LR := ((Rfun (χ k)).contourLabels 0).getD (i₁' k + 1) 0)
            hδ hkp' hq3 rfl rfl (hanc_cond k)
          have hcomm : -(((iR + 1) * δ) * Kfun (χ k)) = -((iR + 1) * δ * Kfun (χ k)) := by ring
          rwa [hcomm]
        have hbound_cn : ∀ᶠ k in atTop, -γ * ((iR + 1) * δ) ≤
            (9 / (8 * (nfun (χ k) : ℝ)) : ℝ) ^ (1 / 4 : ℝ) *
              (((Rfun (χ k)).contourLabels 0).getD (i₁' k + 1) 0 : ℝ) := by
          filter_upwards [hLR_ge, hχtop.eventually hMposNat] with k hk hMp
          have hkpos : 0 < nfun (χ k) := by
            have : 0 < M (χ k) := hMp; simp only [M] at this; omega
          have hk' : -((iR + 1) * δ) * ((nfun (χ k) : ℝ) ^ (1 / 4 : ℝ)) ≤
              (((Rfun (χ k)).contourLabels 0).getD (i₁' k + 1) 0 : ℝ) := by
            simpa [Kfun, mul_assoc] using hk
          have h1 := neg_gamma_mul_le_c_n_mul hkpos (A := (iR + 1) * δ)
            (LR := (((Rfun (χ k)).contourLabels 0).getD (i₁' k + 1) 0 : ℝ)) hγ hk'
          simpa [γ] using h1
        have hdiff_eq : ∀ᶠ k in atTop,
            (Tfun (χ k)).scaledLabels (gridPtOf (M (χ k)) (w k)) -
              (Tfun (χ k)).scaledLabels (gridPtOf (M (χ k)) (k₀fun (χ k))) =
            (9 / (8 * (nfun (χ k) : ℝ)) : ℝ) ^ (1 / 4 : ℝ) *
              (((Rfun (χ k)).contourLabels 0).getD (i₁' k + 1) 0 : ℝ) := by
          filter_upwards [Eventually.of_forall hmem', hrelχ, hχtop.eventually hMposNat,
            hχtop.eventually hhi_N, hk₀kχ, hk_hiχ, hχtop.eventually hk_N] with k hk hrelk hkp hhi
                hk0k hkhi hkN
          have h1 : i₁' k < 2 * (Rfun (χ k)).numNodes := by
            rw [mem_countedSet_iff] at hk
            exact hk.1
          have hi' : i₁' k + 1 ≤ 2 * (Rfun (χ k)).numNodes := by omega
          have hk0M : k₀fun (χ k) ≤ M (χ k) := le_trans hk0k (le_trans hkhi hhi)
          have hkiM : k₀fun (χ k) + (i₁' k + 1) ≤ M (χ k) := by
            have : k₀fun (χ k) + (i₁' k + 1) ≤ k₀fun (χ k) + 2 * (Rfun (χ k)).numNodes := by omega
            exact le_trans this hhi
          have hw_eq : k₀fun (χ k) + (i₁' k + 1) = w k := by dsimp only [w]; omega
          have hrelk' := (hrelk (i₁' k + 1) hi').2
          rw [hw_eq] at hrelk'
          have hkpos : 0 < nfun (χ k) := by
            have : 0 < M (χ k) := hkp; simp only [M] at this; omega
          have hsub := scaledLabels_sub_of_relation hkpos (Tfun (χ k)) (R := Rfun (χ k))
            (k₀ := k₀fun (χ k)) (i := i₁' k + 1)
            (by simpa [M] using hk0M) (by simpa [M] using hkiM) hrelk'
          rw [hw_eq] at hsub
          exact hsub
        have hdiff_ge : ∀ᶠ k in atTop, -γ * ((iR + 1) * δ) ≤
            (Tfun (χ k)).scaledLabels (gridPtOf (M (χ k)) (w k)) -
              (Tfun (χ k)).scaledLabels (gridPtOf (M (χ k)) (k₀fun (χ k))) := by
          filter_upwards [hdiff_eq, hbound_cn] with k heq hle
          rwa [heq]
        have hle_lim : -γ * ((iR + 1) * δ) ≤ z t - z c' :=
          ge_of_tendsto (hz_w.sub hzk0χ) hdiff_ge
        rw [hzs]
        linarith
      · -- Case 2: b < e t
        have hb_lt_et : b < e t := lt_of_le_of_ne hb_le_et hbeq
        let B : ℕ → ℕ := fun k => ⌈b * √(Mr (χ k))⌉₊
        have hB_lim : Tendsto (fun k => (B k : ℝ) / √(Mr (χ k))) atTop (𝓝 b) :=
          tendsto_ceil_sqrt_div hb_nonneg hMtopχ hMposRχ
        have h_exist_g : ∀ᶠ k in atTop, ∃ g, k₀fun (χ k) ≤ g ∧ g ≤ w k ∧
            H (χ k) g = B k ∧ ∀ r, g ≤ r → r ≤ w k → B k ≤ H (χ k) r := by
          have hH0 : ∀ᶠ k in atTop, H (χ k) (k₀fun (χ k)) ≤ B k := by
            filter_upwards [hrelχ, hk₀kχ, hk_hiχ, hhi_Nχ] with k hrelk hk0k hkhi hhi
            have hHj0 : H (χ k) (k₀fun (χ k)) = Hj (χ k) := by
              have h := (hrelk 0 (by omega)).1
              rw [Nat.add_zero, getD_contourHeights_zero (Rfun (χ k)), add_zero] at h
              simpa [H] using h
            rw [hHj0]
            have h1 : h * √(Mr (χ k)) ≤ (Hj (χ k) : ℝ) := by
              have := Nat.le_ceil (h * √(Mr (χ k)))
              simpa [Hj] using this
            have h2 : h * √(Mr (χ k)) ≤ b * √(Mr (χ k)) :=
              mul_le_mul_of_nonneg_right hs_ge (Real.sqrt_nonneg _)
            have h3 : b * √(Mr (χ k)) ≤ (B k : ℝ) := Nat.le_ceil _
            exact Nat.ceil_le.mpr (by linarith)
          have hHw : ∀ᶠ k in atTop, B k ≤ H (χ k) (w k) := by
            have hsc_w : Tendsto (fun k => (Tfun (χ k)).scaledContour (gridPtOf (M (χ k)) (w k)))
                atTop (𝓝 (e t)) := tendsto_comp_eval heχ hgrid_w
            have hgt : ∀ᶠ k in atTop,
                b < (Tfun (χ k)).scaledContour (gridPtOf (M (χ k)) (w k)) :=
              hsc_w.eventually (Ioi_mem_nhds hb_lt_et)
            filter_upwards [hgt, hχtop.eventually hMposNat, hw_M, hχtop.eventually hk_N]
              with k hgtk hMp hwM hkN
            have hkposR : (0 : ℝ) < Mr (χ k) := by
              have h1 : (0 : ℝ) < (M (χ k) : ℝ) := by exact_mod_cast hMp
              rwa [hMcast] at h1
            have hsqrt_pos : 0 < √(Mr (χ k)) := Real.sqrt_pos.mpr hkposR
            have hs_w : (2 * (nfun (χ k) : ℝ)) * (gridPtOf (M (χ k)) (w k) : ℝ) = (w k : ℝ) := by
              have hcoe := gridPtOf_coe (N := M (χ k)) (r := w k) ⟨hMp, hwM⟩
              rw [hcoe, hMcast]
              have h2n : (0 : ℝ) < 2 * (nfun (χ k) : ℝ) := by
                have h1 : (0 : ℝ) < (M (χ k) : ℝ) := by exact_mod_cast hMp
                rwa [hMcast] at h1
              change (2 * (nfun (χ k) : ℝ)) * ((w k : ℝ) / (2 * (nfun (χ k) : ℝ))) = (w k : ℝ)
              have hnne : (nfun (χ k) : ℝ) ≠ 0 := by linarith [h2n]
              field_simp [h2n.ne', hnne]
            have hm := scaledContour_mul_sqrt (by simpa [M] using hMp) (Tfun (χ k))
              (by simpa [M] using hwM) hs_w
            have h1 := mul_lt_mul_of_pos_right hgtk hsqrt_pos
            have hm' : √(Mr (χ k)) * (Tfun (χ k)).scaledContour (gridPtOf (M (χ k)) (w k)) =
                (H (χ k) (w k) : ℝ) := hm
            have hcomm : (Tfun (χ k)).scaledContour (gridPtOf (M (χ k)) (w k)) * √(Mr (χ k)) =
                (H (χ k) (w k) : ℝ) := by rw [mul_comm]; exact hm'
            rw [hcomm] at h1
            exact Nat.ceil_le.mpr h1.le
          have hstep : ∀ᶠ k in atTop, ∀ r, k₀fun (χ k) ≤ r → r < w k →
              H (χ k) r ≤ H (χ k) (r + 1) + 1 ∧ H (χ k) (r + 1) ≤ H (χ k) r + 1 := by
            filter_upwards [hχtop.eventually hhi_N, hw_M, hχtop.eventually hMposNat,
              Eventually.of_forall hmem'] with k hhi hwM hMp hk
            intro r hr1 hr2
            have h1 : i₁' k < 2 * (Rfun (χ k)).numNodes := by
              rw [mem_countedSet_iff] at hk
              exact hk.1
            have hwM' : w k ≤ M (χ k) := hwM
            have hrM : r < M (χ k) := lt_of_lt_of_le hr2 hwM'
            have hr2n : r < 2 * (Tfun (χ k)).1.numNodes := by
              have h1 : r < 2 * nfun (χ k) := by simpa [M] using hrM
              simpa [(Tfun (χ k)).2] using h1
            have hrec := contourHeights_step (Tfun (χ k)).1 r hr2n
            have hrec' : H (χ k) (r + 1) = H (χ k) r + 1 ∨
                H (χ k) r = H (χ k) (r + 1) + 1 := hrec
            omega
          filter_upwards [hH0, hHw, hstep, hw_M, hk₀kχ, hk_hiχ, hhi_Nχ] with k hH0 hHw hstepk hwM
              hk0k hkhi hhi
          have hk0w : k₀fun (χ k) ≤ w k := by dsimp only [w]; omega
          exact exists_last_eq_of_step hk0w hstepk hH0 hHw
        let gfun : ℕ → ℕ := fun k =>
          if h : ∃ g, k₀fun (χ k) ≤ g ∧ g ≤ w k ∧ H (χ k) g = B k ∧
              ∀ r, g ≤ r → r ≤ w k → B k ≤ H (χ k) r
          then Classical.choose h else k₀fun (χ k)
        have hg_spec : ∀ᶠ k in atTop, k₀fun (χ k) ≤ gfun k ∧ gfun k ≤ w k ∧
            H (χ k) (gfun k) = B k ∧ ∀ r, gfun k ≤ r → r ≤ w k → B k ≤ H (χ k) r := by
          filter_upwards [h_exist_g] with k hk
          dsimp [gfun]
          rw [dite_eq_left hk]
          exact Classical.choose_spec hk
        have hg_M : ∀ᶠ k in atTop, gfun k ≤ M (χ k) := by
          filter_upwards [hg_spec, hw_M] with k hk hwM
          exact le_trans hk.2.1 hwM
        let u : ℕ → I := fun k => gridPtOf (M (χ k)) (gfun k)
        obtain ⟨s₀, ψ₂, hψ₂, hu_lim⟩ := CompactSpace.tendsto_subseq u
        have hψ₂top : Tendsto ψ₂ atTop atTop := hψ₂.tendsto_atTop
        -- limits along ψ₂
        have hχ₂top : Tendsto (fun m => χ (ψ₂ m)) atTop atTop := hχtop.comp hψ₂top
        have hMpos₂ : ∀ᶠ m in atTop, 0 < M (χ (ψ₂ m)) := hχ₂top.eventually hMposNat
        have hMposR₂ : ∀ᶠ m in atTop, 0 < Mr (χ (ψ₂ m)) := hχ₂top.eventually hMpos
        have hg_spec₂ : ∀ᶠ m in atTop, k₀fun (χ (ψ₂ m)) ≤ gfun (ψ₂ m) ∧ gfun (ψ₂ m) ≤ (k₀fun (χ (ψ₂
            m)) + i₁' (ψ₂ m) + 1) ∧
            H (χ (ψ₂ m)) (gfun (ψ₂ m)) = B (ψ₂ m) ∧
            ∀ r, gfun (ψ₂ m) ≤ r → r ≤ (k₀fun (χ (ψ₂ m)) + i₁' (ψ₂ m) + 1) → B (ψ₂ m) ≤ H (χ (ψ₂ m))
                r :=
          hψ₂top.eventually hg_spec
        have hw₂ : ∀ᶠ m in atTop, (k₀fun (χ (ψ₂ m)) + i₁' (ψ₂ m) + 1) ≤ M (χ (ψ₂ m)) :=
            hψ₂top.eventually hw_M
        have hB₂_lim : Tendsto (fun m => (B (ψ₂ m) : ℝ) / √(Mr (χ (ψ₂ m)))) atTop (𝓝 b) :=
          hB_lim.comp hψ₂top
        have hw_grid_lim : Tendsto (fun m => gridPtOf (M (χ (ψ₂ m))) ((k₀fun (χ (ψ₂ m)) + i₁' (ψ₂ m)
            + 1))) atTop (𝓝 t) :=
          hgrid_w.comp hψ₂top
        have hugrid_coe : Tendsto (fun m => (u (ψ₂ m) : ℝ)) atTop (𝓝 (s₀ : ℝ)) :=
          tendsto_subtype_rng.mp hu_lim
        have hMch₂ : ∀ m, ((M (χ (ψ₂ m)) : ℕ) : ℝ) = Mr (χ (ψ₂ m)) := fun m => hMcast (χ (ψ₂ m))
        have hg_M₂ : ∀ᶠ m in atTop, gfun (ψ₂ m) ≤ M (χ (ψ₂ m)) := hψ₂top.eventually hg_M
        have hugrid_real : Tendsto (fun m => (gfun (ψ₂ m) : ℝ) / Mr (χ (ψ₂ m))) atTop (𝓝 (s₀ : ℝ))
            := by
          refine hugrid_coe.congr' ?_
          filter_upwards [hχ₂top.eventually hMposNat, hg_M₂] with m hMp hgm
          change (gridPtOf (M (χ (ψ₂ m))) (gfun (ψ₂ m)) : ℝ) = _
          have hcoe := gridPtOf_coe (N := M (χ (ψ₂ m))) (r := gfun (ψ₂ m)) ⟨hMp, hgm⟩
          rw [hcoe, hMcast (χ (ψ₂ m))]
        -- e s₀ = b
        have hsc_g : Tendsto (fun m => (Tfun (χ (ψ₂ m))).scaledContour (gridPtOf (M (χ (ψ₂ m)))
            (gfun (ψ₂ m))))
            atTop (𝓝 (e s₀)) := tendsto_comp_eval (he.comp hχ₂top) hu_lim
        have hsc_g_eq : ∀ᶠ m in atTop,
            (Tfun (χ (ψ₂ m))).scaledContour (gridPtOf (M (χ (ψ₂ m))) (gfun (ψ₂ m))) =
              (B (ψ₂ m) : ℝ) / √(Mr (χ (ψ₂ m))) := by
          filter_upwards [hg_spec₂, hχ₂top.eventually hMposNat, hg_M₂] with m hgs hMp hgm
          have hkposR : (0 : ℝ) < Mr (χ (ψ₂ m)) := by
            have h1 : (0 : ℝ) < (M (χ (ψ₂ m)) : ℝ) := by exact_mod_cast hMp
            rwa [hMcast] at h1
          have hsqrt : √(Mr (χ (ψ₂ m))) ≠ 0 := (Real.sqrt_pos.mpr hkposR).ne'
          have hs : (2 * (nfun (χ (ψ₂ m)) : ℝ)) * (gridPtOf (M (χ (ψ₂ m))) (gfun (ψ₂ m)) : ℝ) =
              (gfun (ψ₂ m) : ℝ) := by
            have hcoe := gridPtOf_coe (N := M (χ (ψ₂ m))) (r := gfun (ψ₂ m)) ⟨hMp, hgm⟩
            rw [hcoe, hMcast]
            change (2 * (nfun (χ (ψ₂ m)) : ℝ)) * ((gfun (ψ₂ m) : ℝ) / (2 * (nfun (χ (ψ₂ m)) : ℝ))) =
                _
            have h2n : (0 : ℝ) < 2 * (nfun (χ (ψ₂ m)) : ℝ) := by
              have h1 : (0 : ℝ) < (M (χ (ψ₂ m)) : ℝ) := by exact_mod_cast hMp
              rwa [hMcast] at h1
            have hnne : (nfun (χ (ψ₂ m)) : ℝ) ≠ 0 := by linarith [h2n]
            field_simp [h2n.ne', hnne]
          have hm := scaledContour_mul_sqrt (by simpa [M] using hMp) (Tfun (χ (ψ₂ m)))
            (by simpa [M] using hgm) hs
          have hmul : √(Mr (χ (ψ₂ m))) * (Tfun (χ (ψ₂ m))).scaledContour (gridPtOf (M (χ (ψ₂ m)))
              (gfun (ψ₂ m))) =
              (H (χ (ψ₂ m)) (gfun (ψ₂ m)) : ℝ) := hm
          rw [hgs.2.2.1] at hmul
          rw [eq_div_iff hsqrt, mul_comm]
          exact hmul
        have heb : e s₀ = b := by
          have hlim1 : Tendsto (fun m => (Tfun (χ (ψ₂ m))).scaledContour (gridPtOf (M (χ (ψ₂ m)))
              (gfun (ψ₂ m))))
              atTop (𝓝 b) := hB₂_lim.congr' (hsc_g_eq.mono fun m h => h.symm)
          exact tendsto_nhds_unique hsc_g hlim1
        -- s₀ ≤ t
        have hu_le_w : ∀ᶠ m in atTop, u (ψ₂ m) ≤ gridPtOf (M (χ (ψ₂ m))) ((k₀fun (χ (ψ₂ m)) + i₁'
            (ψ₂ m) + 1)) := by
          filter_upwards [hg_spec₂, hw₂, hχ₂top.eventually hMposNat] with m hgs hwM hMp
          exact gridPtOf_mono hMp hgs.2.1 hwM
        have hs₀t : s₀ ≤ t := le_of_tendsto_of_tendsto hu_lim hw_grid_lim hu_le_w
        -- e ≥ b on [s₀, t]
        have hle_between : ∀ᶠ m in atTop, ∀ uu : I, u (ψ₂ m) ≤ uu →
            uu ≤ gridPtOf (M (χ (ψ₂ m))) ((k₀fun (χ (ψ₂ m)) + i₁' (ψ₂ m) + 1)) →
            (B (ψ₂ m) : ℝ) / √(Mr (χ (ψ₂ m))) ≤ (Tfun (χ (ψ₂ m))).scaledContour uu := by
          filter_upwards [hg_spec₂, hw₂, hχ₂top.eventually hMposNat, hg_M₂] with m hgs hwM hMp hgm
          have hk₁ : (k₀fun (χ (ψ₂ m)) + i₁' (ψ₂ m) + 1) ≤ 2 * nfun (χ (ψ₂ m)) := by simpa [M] using
              hwM
          have hk₀k₁ : gfun (ψ₂ m) ≤ (k₀fun (χ (ψ₂ m)) + i₁' (ψ₂ m) + 1) := hgs.2.1
          have hsqrt_pos : 0 < √(2 * (nfun (χ (ψ₂ m)) : ℝ)) := by
            have : (0 : ℝ) < 2 * (nfun (χ (ψ₂ m)) : ℝ) := by
              have h1 : (0 : ℝ) < (M (χ (ψ₂ m)) : ℝ) := by exact_mod_cast hMp
              rwa [hMcast] at h1
            exact Real.sqrt_pos.mpr this
          have ha : ∀ i', gfun (ψ₂ m) ≤ i' → i' ≤ (k₀fun (χ (ψ₂ m)) + i₁' (ψ₂ m) + 1) →
              ((B (ψ₂ m) : ℝ) / √(Mr (χ (ψ₂ m)))) * √(2 * (nfun (χ (ψ₂ m)) : ℝ)) ≤
                (H (χ (ψ₂ m)) i' : ℝ) := by
            intro i' hi1 hi2
            have hsqrt_eq : √(Mr (χ (ψ₂ m))) = √(2 * (nfun (χ (ψ₂ m)) : ℝ)) := by simp [Mr]
            have hmul : ((B (ψ₂ m) : ℝ) / √(Mr (χ (ψ₂ m)))) * √(2 * (nfun (χ (ψ₂ m)) : ℝ)) = (B (ψ₂
                m) : ℝ) := by
              rw [hsqrt_eq]
              field_simp [hsqrt_pos.ne']
            rw [hmul]
            exact_mod_cast hgs.2.2.2 i' hi1 hi2
          have hsc := scaledContour_ge_on_grid_interval (by simpa [M] using hMp) (Tfun (χ (ψ₂ m)))
              hk₁ hk₀k₁ ha
          intro uu h1 h2
          have hMp2n : 0 < 2 * nfun (χ (ψ₂ m)) := by simpa [M] using hMp
          have h1' : (gridPt (2 * nfun (χ (ψ₂ m))) hMp2n (gfun (ψ₂ m)) (hk₀k₁.trans hk₁)) ≤ uu := by
            rw [← gridPtOf_eq_gridPt]; exact h1
          have h2' : uu ≤ (gridPt (2 * nfun (χ (ψ₂ m))) hMp2n ((k₀fun (χ (ψ₂ m)) + i₁' (ψ₂ m) + 1))
              hk₁) := by
            rw [← gridPtOf_eq_gridPt]; exact h2
          exact hsc uu h1' h2'
        have h_inter_b : b ≤ intervalMin e s₀ t :=
          intervalMin_ge_of_between_limit (hbs0 := heb.symm) (hbt := hb_le_et) hs₀t
            (he := he.comp hχ₂top) (ha := hu_lim) (hb := hw_grid_lim) (hc := hB₂_lim) hle_between
        have hanc_s₀ : IsAncestorTime e s₀ t := by
          refine ⟨hs₀t, ?_⟩
          have hle := intervalMin_le_left e s₀ t
          rw [heb] at hle ⊢
          exact le_antisymm h_inter_b hle
        -- lower bound z s₀
        have hmem₂ : ∀ᶠ m in atTop, i₁' (ψ₂ m) ∈ countedSet (Rfun (χ (ψ₂ m))) (q1 (χ (ψ₂ m))) (x1 (χ
            (ψ₂ m))) :=
          hψ₂top.eventually (Eventually.of_forall hmem')
        have hrel₂ : ∀ᶠ m in atTop, ∀ i' ≤ 2 * (Rfun (χ (ψ₂ m))).numNodes,
            H (χ (ψ₂ m)) (k₀fun (χ (ψ₂ m)) + i') = Hj (χ (ψ₂ m)) + ((Rfun (χ (ψ₂ m))).contourHeights
                0).getD i' 0 ∧
            ((Tfun (χ (ψ₂ m))).1.contourLabels 0).getD (k₀fun (χ (ψ₂ m)) + i') 0 =
              ((Tfun (χ (ψ₂ m))).1.contourLabels 0).getD (k₀fun (χ (ψ₂ m))) 0 +
                ((Rfun (χ (ψ₂ m))).contourLabels 0).getD i' 0 := hψ₂top.eventually hrelχ
        have hdiff_eq₂ : ∀ᶠ m in atTop,
            (Tfun (χ (ψ₂ m))).scaledLabels (gridPtOf (M (χ (ψ₂ m))) (gfun (ψ₂ m))) -
              (Tfun (χ (ψ₂ m))).scaledLabels (gridPtOf (M (χ (ψ₂ m))) (k₀fun (χ (ψ₂ m)))) =
            (9 / (8 * (nfun (χ (ψ₂ m)) : ℝ)) : ℝ) ^ (1 / 4 : ℝ) *
              (((Rfun (χ (ψ₂ m))).contourLabels 0).getD (gfun (ψ₂ m) - k₀fun (χ (ψ₂ m))) 0 : ℝ) :=
                  by
          filter_upwards [hg_spec₂, hmem₂, hrel₂, hχ₂top.eventually hMposNat, hχ₂top.eventually
              hhi_N,
            hχ₂top.eventually hk₀k, hχ₂top.eventually hk_hi, hg_M₂] with m hgs hk hrelm hMp hhi hk0k
                hkhi hgm
          let i₀g := gfun (ψ₂ m) - k₀fun (χ (ψ₂ m))
          have hi₁ : i₁' (ψ₂ m) < 2 * (Rfun (χ (ψ₂ m))).numNodes := by
            rw [mem_countedSet_iff] at hk; exact hk.1
          have hgw : gfun (ψ₂ m) ≤ (k₀fun (χ (ψ₂ m)) + i₁' (ψ₂ m) + 1) := hgs.2.1
          have hi₀ : i₀g ≤ 2 * (Rfun (χ (ψ₂ m))).numNodes := by
            dsimp [i₀g]
            have h1 : gfun (ψ₂ m) - k₀fun (χ (ψ₂ m)) ≤ (k₀fun (χ (ψ₂ m)) + i₁' (ψ₂ m) + 1) - k₀fun
                (χ (ψ₂ m)) :=
              Nat.sub_le_sub_right hgw _
            have h2 : (k₀fun (χ (ψ₂ m)) + i₁' (ψ₂ m) + 1) - k₀fun (χ (ψ₂ m)) = i₁' (ψ₂ m) + 1 := by
                omega
            omega
          have hk0g : k₀fun (χ (ψ₂ m)) ≤ gfun (ψ₂ m) := hgs.1
          have hk0M : k₀fun (χ (ψ₂ m)) ≤ M (χ (ψ₂ m)) := le_trans hk0k (le_trans hkhi hhi)
          have hsum : k₀fun (χ (ψ₂ m)) + i₀g = gfun (ψ₂ m) := by dsimp [i₀g]; omega
          have hk0iM : k₀fun (χ (ψ₂ m)) + i₀g ≤ M (χ (ψ₂ m)) := by rw [hsum]; exact hgm
          have hrel_lab := (hrelm i₀g hi₀).2
          have hkpos : 0 < nfun (χ (ψ₂ m)) := by
            have : 0 < M (χ (ψ₂ m)) := hMp; simp only [M] at this; omega
          have hsub := scaledLabels_sub_of_relation hkpos (Tfun (χ (ψ₂ m))) (R := Rfun (χ (ψ₂ m)))
            (k₀ := k₀fun (χ (ψ₂ m))) (i := i₀g)
            (by simpa [M] using hk0M) (by simpa [M] using hk0iM) hrel_lab
          rw [hsum] at hsub
          exact hsub
        have hbound_cn₂ : ∀ᶠ m in atTop, -γ * ((iR + 1) * δ) ≤
            (9 / (8 * (nfun (χ (ψ₂ m)) : ℝ)) : ℝ) ^ (1 / 4 : ℝ) *
              (((Rfun (χ (ψ₂ m))).contourLabels 0).getD (gfun (ψ₂ m) - k₀fun (χ (ψ₂ m))) 0 : ℝ) :=
                  by
          filter_upwards [hg_spec₂, hmem₂, hrel₂, hχ₂top.eventually hq1_ge3,
            hχ₂top.eventually hMposNat, hχ₂top.eventually hk₀k, hχ₂top.eventually hk_hi,
            hχ₂top.eventually hhi_N, hg_M₂] with m hgs hk hrelm hq3 hMp hk0k hkhi hhi hgm
          rw [mem_countedSet_iff] at hk
          let i₀g := gfun (ψ₂ m) - k₀fun (χ (ψ₂ m))
          have hi₁ : i₁' (ψ₂ m) < 2 * (Rfun (χ (ψ₂ m))).numNodes := by
            exact hk.1
          have hgw : gfun (ψ₂ m) ≤ (k₀fun (χ (ψ₂ m)) + i₁' (ψ₂ m) + 1) := hgs.2.1
          have hi₀ : i₀g ≤ 2 * (Rfun (χ (ψ₂ m))).numNodes := by
            dsimp [i₀g]
            have h1 : gfun (ψ₂ m) - k₀fun (χ (ψ₂ m)) ≤ (k₀fun (χ (ψ₂ m)) + i₁' (ψ₂ m) + 1) - k₀fun
                (χ (ψ₂ m)) :=
              Nat.sub_le_sub_right hgw _
            have h2 : (k₀fun (χ (ψ₂ m)) + i₁' (ψ₂ m) + 1) - k₀fun (χ (ψ₂ m)) = i₁' (ψ₂ m) + 1 := by
                omega
            omega
          have hk0g : k₀fun (χ (ψ₂ m)) ≤ gfun (ψ₂ m) := hgs.1
          have hsum : k₀fun (χ (ψ₂ m)) + i₀g = gfun (ψ₂ m) := by dsimp [i₀g]; omega
          have hi₀le : i₀g ≤ i₁' (ψ₂ m) + 1 := by
            have h1 : i₀g ≤ (k₀fun (χ (ψ₂ m)) + i₁' (ψ₂ m) + 1) - k₀fun (χ (ψ₂ m)) :=
                Nat.sub_le_sub_right hgw _
            have h2 : (k₀fun (χ (ψ₂ m)) + i₁' (ψ₂ m) + 1) - k₀fun (χ (ψ₂ m)) = i₁' (ψ₂ m) + 1 := by
                omega
            omega
          have hheight_anc : ∀ r, i₀g ≤ r → r ≤ i₁' (ψ₂ m) + 1 →
              ((Rfun (χ (ψ₂ m))).contourHeights 0).getD i₀g 0 ≤
                ((Rfun (χ (ψ₂ m))).contourHeights 0).getD r 0 := by
            intro r hr1 hr2
            have hk0r : k₀fun (χ (ψ₂ m)) + r ≤ (k₀fun (χ (ψ₂ m)) + i₁' (ψ₂ m) + 1) := by
              have h2 : (k₀fun (χ (ψ₂ m)) + i₁' (ψ₂ m) + 1) = k₀fun (χ (ψ₂ m)) + (i₁' (ψ₂ m) + 1) :=
                  by omega
              omega
            have hkr_ge : gfun (ψ₂ m) ≤ k₀fun (χ (ψ₂ m)) + r := by omega
            have hHge : B (ψ₂ m) ≤ H (χ (ψ₂ m)) (k₀fun (χ (ψ₂ m)) + r) := hgs.2.2.2 _ hkr_ge hk0r
            have hHgi : H (χ (ψ₂ m)) (k₀fun (χ (ψ₂ m)) + i₀g) = B (ψ₂ m) := by
              rw [hsum]; exact hgs.2.2.1
            have hHi := (hrelm i₀g hi₀).1
            have hHr := (hrelm r (by omega)).1
            omega
          have hlt := hk.2.2.2 i₀g hi₀le hheight_anc
          have hkpos : 0 < nfun (χ (ψ₂ m)) := by
            have : 0 < M (χ (ψ₂ m)) := hMp; simp only [M] at this; omega
          have hKp : 0 < Kfun (χ (ψ₂ m)) := Real.rpow_pos_of_pos (by exact_mod_cast hkpos) _
          have hLR_ge := bound_LR_anc_of_counted (i := i) (δ := δ) (K := Kfun (χ (ψ₂ m)))
            (q₁ := q1 (χ (ψ₂ m))) (x₁ := x1 (χ (ψ₂ m)))
            (LR := ((Rfun (χ (ψ₂ m))).contourLabels 0).getD i₀g 0) hδ hKp hq3 rfl rfl hlt
          have hK' : -((iR + 1) * δ) * ((nfun (χ (ψ₂ m)) : ℝ) ^ (1 / 4 : ℝ)) ≤
              (((Rfun (χ (ψ₂ m))).contourLabels 0).getD i₀g 0 : ℝ) := by
            simpa [Kfun, mul_assoc] using hLR_ge
          have h1 := neg_gamma_mul_le_c_n_mul hkpos (A := (iR + 1) * δ)
            (LR := (((Rfun (χ (ψ₂ m))).contourLabels 0).getD i₀g 0 : ℝ)) hγ hK'
          simpa [γ, i₀g, Kfun] using h1
        have hdiff_ge₂ : ∀ᶠ m in atTop, -γ * ((iR + 1) * δ) ≤
            (Tfun (χ (ψ₂ m))).scaledLabels (gridPtOf (M (χ (ψ₂ m))) (gfun (ψ₂ m))) -
              (Tfun (χ (ψ₂ m))).scaledLabels (gridPtOf (M (χ (ψ₂ m))) (k₀fun (χ (ψ₂ m)))) := by
          filter_upwards [hdiff_eq₂, hbound_cn₂] with m heq hle
          rwa [heq]
        have hz_g : Tendsto (fun m => (Tfun (χ (ψ₂ m))).scaledLabels (gridPtOf (M (χ (ψ₂ m))) (gfun
            (ψ₂ m))))
            atTop (𝓝 (z s₀)) := tendsto_comp_eval (hz.comp hχ₂top) hu_lim
        have hz_k0₂ : Tendsto (fun m => (Tfun (χ (ψ₂ m))).scaledLabels (gridPtOf (M (χ (ψ₂ m)))
            (k₀fun (χ (ψ₂ m)))))
            atTop (𝓝 (z c')) := hzk0χ.comp hψ₂top
        have hle_s₀ : -γ * ((iR + 1) * δ) ≤ z s₀ - z c' :=
          ge_of_tendsto (hz_g.sub hz_k0₂) hdiff_ge₂
        -- z s = z s₀
        have hcd_s : codingDist e s (ancestorTime e t b) = 0 := by
          have h := IsAncestorTime.codingDist_ancestorTime hanc_s
          have hes : e s = b := rfl
          rw [hes] at h
          exact h
        have hcd_s₀ : codingDist e s₀ (ancestorTime e t b) = 0 := by
          have h := IsAncestorTime.codingDist_ancestorTime hanc_s₀
          rw [heb] at h
          exact h
        have hcd_ss₀ : codingDist e s s₀ = 0 := by
          have htri := codingDist_triangle e s (ancestorTime e t b) s₀
          have h1 : codingDist e (ancestorTime e t b) s₀ = 0 := by
            rw [codingDist_comm]; exact hcd_s₀
          have hnonneg := codingDist_nonneg e s s₀
          linarith
        have hzs : z s = z s₀ := hfib s s₀ hcd_ss₀
        rw [hzs]
        linarith
    have htF : t ∈ F := ⟨hF1, hF2, hF3⟩
    exact htO (hFO htF)

  -- Measure bound and final contradiction
  have hnear : ∀ᶠ j in atTop, ((Rfun j).nearZeroCount (q1 j) (x1 j) : ℝ) <
      c * δ ^ (13 / 4 : ℝ) * (Kfun j) ^ 4 := by
    filter_upwards [hJsub, hx1_ge1, hMposNat, hhi_N] with j hJ hjx hjM hhi
    let S := countedSet (Rfun j) (q1 j) (x1 j)
    have hcard_le : (Rfun j).nearZeroCount (q1 j) (x1 j) ≤ S.card :=
      nearZeroCount_le_countedSet (Rfun j) hjx
    let Uset : Set I := ⋃ i₁ ∈ S, Set.Ico (gridPtOf (M j) (k₀fun j + i₁))
      (gridPtOf (M j) (k₀fun j + i₁ + 1))
    have hU_sub : Uset ⊆ O := by
      intro x hx
      simp only [Uset, Set.mem_iUnion, exists_prop] at hx
      obtain ⟨i₁, hi₁, hxI⟩ := hx
      exact hJ i₁ hi₁ (Set.Ico_subset_Icc_self hxI)
    have hmeas : ∀ i₁ ∈ S, MeasurableSet (Set.Ico (gridPtOf (M j) (k₀fun j + i₁))
        (gridPtOf (M j) (k₀fun j + i₁ + 1))) := by
      intro i₁ _
      change MeasurableSet (Subtype.val ⁻¹' Set.Ico
        (gridPtOf (M j) (k₀fun j + i₁) : ℝ) (gridPtOf (M j) (k₀fun j + i₁ + 1) : ℝ))
      exact measurable_subtype_coe measurableSet_Ico
    have hdisj : Set.PairwiseDisjoint (↑S) (fun i₁ => Set.Ico (gridPtOf (M j) (k₀fun j + i₁))
        (gridPtOf (M j) (k₀fun j + i₁ + 1))) := by
      intro a ha b hb hab
      simp only [Finset.mem_coe] at ha hb
      have key : ∀ {a b : ℕ}, a ∈ S → b ∈ S → a < b →
          Disjoint (Set.Ico (gridPtOf (M j) (k₀fun j + a)) (gridPtOf (M j) (k₀fun j + a + 1)))
            (Set.Ico (gridPtOf (M j) (k₀fun j + b)) (gridPtOf (M j) (k₀fun j + b + 1))) := by
        intro a b ha hb hlt
        apply Set.disjoint_left.mpr
        intro x hxa hxb
        have ha' : a < 2 * (Rfun j).numNodes := by
          simp only [S, countedSet, Finset.mem_filter, Finset.mem_range] at ha; exact ha.1
        have hb' : b < 2 * (Rfun j).numNodes := by
          simp only [S, countedSet, Finset.mem_filter, Finset.mem_range] at hb; exact hb.1
        have h1 : k₀fun j + a + 1 ≤ k₀fun j + b := by omega
        have h2 : k₀fun j + b ≤ M j := by have := hhi; omega
        have h3 : gridPtOf (M j) (k₀fun j + a + 1) ≤ gridPtOf (M j) (k₀fun j + b) :=
          gridPtOf_mono hjM h1 h2
        have hx1 : x < gridPtOf (M j) (k₀fun j + a + 1) := hxa.2
        have hx2 : gridPtOf (M j) (k₀fun j + b) ≤ x := hxb.1
        exact not_lt_of_ge (le_trans h3 hx2) hx1
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact key ha hb hlt
      · exact (key hb ha hgt).symm
    have hterm : ∀ i₁ ∈ S, volume.real (Set.Ico (gridPtOf (M j) (k₀fun j + i₁))
        (gridPtOf (M j) (k₀fun j + i₁ + 1))) = (2 * (nfun j : ℝ))⁻¹ := by
      intro i₁ hi₁
      have hi' : i₁ < 2 * (Rfun j).numNodes := by
        simp only [S, countedSet, Finset.mem_filter, Finset.mem_range] at hi₁; exact hi₁.1
      have h1 : k₀fun j + i₁ ≤ M j := by have := hhi; omega
      have h2 : k₀fun j + i₁ + 1 ≤ M j := by have := hhi; omega
      have hsub : (gridPtOf (M j) (k₀fun j + i₁ + 1) : ℝ) -
          (gridPtOf (M j) (k₀fun j + i₁) : ℝ) = (2 * (nfun j : ℝ))⁻¹ := by
        rw [gridPtOf_coe (N := M j) (r := k₀fun j + i₁ + 1) ⟨hjM, h2⟩,
          gridPtOf_coe (N := M j) (r := k₀fun j + i₁) ⟨hjM, h1⟩, hMcast j]
        have hMr : Mr j = 2 * (nfun j : ℝ) := rfl
        rw [hMr]
        have hpos : (2 * (nfun j : ℝ)) ≠ 0 := by
          have : (0 : ℝ) < (M j : ℝ) := by exact_mod_cast hjM
          rw [hMcast] at this; exact this.ne'
        push_cast
        field_simp [hpos]
        ring
      have hvol : volume (Set.Ico (gridPtOf (M j) (k₀fun j + i₁))
          (gridPtOf (M j) (k₀fun j + i₁ + 1))) = ENNReal.ofReal ((2 * (nfun j : ℝ))⁻¹) := by
        rw [unitInterval.volume_Ico, hsub]
      rw [Measure.real, hvol, ENNReal.toReal_ofReal (by positivity)]
    have hvol_U : volume.real Uset = (S.card : ℝ) * (2 * (nfun j : ℝ))⁻¹ := by
      rw [measureReal_biUnion_finset hdisj hmeas (by intro i _; exact measure_ne_top _ _)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hvol_le : volume.real Uset ≤ volume.real O :=
      measureReal_mono hU_sub (by finiteness)
    have hcard_real : (S.card : ℝ) * (2 * (nfun j : ℝ))⁻¹ < v := by
      rw [← hvol_U]; exact lt_of_le_of_lt hvol_le hOreal
    have hpos2n : 0 < 2 * (nfun j : ℝ) := by
      have : (0 : ℝ) < (M j : ℝ) := by exact_mod_cast hjM
      rwa [hMcast] at this
    have hcard_lt : (S.card : ℝ) < 2 * (nfun j : ℝ) * v := by
      have h := mul_lt_mul_of_pos_right hcard_real hpos2n
      have hL : (S.card : ℝ) * (2 * (nfun j : ℝ))⁻¹ * (2 * (nfun j : ℝ)) = (S.card : ℝ) := by
        have hnne : (nfun j : ℝ) ≠ 0 := by
          have : 0 < (nfun j : ℝ) := by linarith [hpos2n]
          exact this.ne'
        field_simp [hpos2n.ne', hnne]
      have hR : v * (2 * (nfun j : ℝ)) = 2 * (nfun j : ℝ) * v := by ring
      rwa [hL, hR] at h
    have hK4 : (Kfun j) ^ 4 = (nfun j : ℝ) := by
      have hnpos : 0 < nfun j := by
        have : 0 < M j := hjM
        simp only [M] at this; omega
      exact K_pow_four hnpos
    have hrhs : 2 * (nfun j : ℝ) * v = c * δ ^ (13 / 4 : ℝ) * (Kfun j) ^ 4 := by
      rw [hK4]
      dsimp [v]
      ring
    have hcard_lt' : (S.card : ℝ) < c * δ ^ (13 / 4 : ℝ) * (Kfun j) ^ 4 := by
      rwa [hrhs] at hcard_lt
    have hnear_le : ((Rfun j).nearZeroCount (q1 j) (x1 j) : ℝ) ≤ (S.card : ℝ) := by
      exact_mod_cast hcard_le
    exact lt_of_le_of_lt hnear_le hcard_lt'

  have hconcl_ev : ∀ᶠ j in atTop, ThinConcl a A η c δ h κ (nfun j) (Tfun j) := by
    filter_upwards [hT_as, hlen, hsize, hdeep_ev, hnear] with j hT hlenj hsizej hdeepj hnearj
    refine ⟨lfun j, Rfun j, hT, ?_, hsizej, ?_⟩
    · rw [hlenj]
    · unfold IncrementTree.HasThinLevel
      refine ⟨i, ?_, ?_, ?_, ?_⟩
      · simpa [iR] using hai
      · simpa [iR] using hiA
      · simpa [Kfun, iR] using hdeepj
      · simpa [Kfun, q1, x1, iR] using hnearj
  obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp hconcl_ev
  exact hTfail J (hJ J le_rfl)

end BrownianMap

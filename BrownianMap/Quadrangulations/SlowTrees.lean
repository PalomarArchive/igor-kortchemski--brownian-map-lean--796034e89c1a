/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Geodesics.TraversalWeight
public import BrownianMap.Probability.Uniform
public import BrownianMap.Quadrangulations.Barrier
public import BrownianMap.Quadrangulations.CornerTable
public import BrownianMap.Quadrangulations.ForestSize
public import BrownianMap.Quadrangulations.GoodScalesUniform
public import BrownianMap.Quadrangulations.HitRise
public import BrownianMap.Quadrangulations.ScaleBarriers
public import BrownianMap.Quadrangulations.SlowTree
public import BrownianMap.Quadrangulations.TreeContour
public import BrownianMap.Quadrangulations.TwoBarriers
public import BrownianMap.Quadrangulations.UniformIncrementTree
public import BrownianMap.Snake.Mirror

/-!
# Slow trees: probability estimate

The probability, for a uniform increment tree with `n` edges, that at a given point of the geodesic
to the least label the distance from some far corner decreases at full speed towards neither side,
at the distance `x` in the scale of the map, is at most a constant times a power of `x`.
-/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal Classical

namespace BrownianMap

/-- The block parameters used for the constants `d = 20`, `w = 1 / 20` and `K = d + 1`,
`U = d + 2`, `D = d + 3`. -/
private noncomputable def slowBlockParam : SpineChain.BlockParam where
  K := 21
  U := 22
  D := 23
  β₁ := 20 - 13 / 10 + 1 / 20
  β₂ := 20 - 11 / 10 - 1 / 20
  v := 1 / 20
  one_lt_K := by norm_num
  K_lt_U := by norm_num
  U_lt_D := by norm_num
  β₁_pos := by norm_num
  β₁_lt_β₂ := by norm_num
  β₂_le_U := by norm_num
  v_pos := by norm_num

/-- The trees of scale `R` that have depth close to `20 R` and satisfy both traversal properties
with error `⌈δ R⌉`. -/
private def goodTrees (R δ : ℝ) : Set IncrementTree :=
  {J | ∃ μ : ℕ, IsDepth (cornerVertex J.plane) J.vertexLabel μ ∧
    |(μ : ℝ) - 20 * R| ≤ (1 / 20) * R ∧
    IsRightTraversal (cornerVertex J.plane) (2 * J.numNodes) J.vertexLabel μ
      ⌈1 * R⌉₊ ⌊3 * 1 * R⌋₊ ⌈δ * R⌉₊ ∧
    IsLeftTraversal (cornerVertex J.plane) (2 * J.numNodes) J.vertexLabel μ
      ⌈1 * R⌉₊ ⌊3 * 1 * R⌋₊ ⌈δ * R⌉₊}

/-- The trees whose mirror image belongs to `goodTrees`. -/
private def goodTreesLeft (R δ : ℝ) : Set IncrementTree :=
  {J | J.mirror ∈ goodTrees R δ}

private lemma contourLabels_add (T : IncrementTree) (x a : ℤ) :
    T.contourLabels (x + a) = (T.contourLabels x).map (· + a) := by
  induction T generalizing x with
  | nil => simp [IncrementTree.contourLabels]
  | node ε t s iht ihs =>
    change (x + a) :: (IncrementTree.contourLabels t (x + a + ε) ++
        IncrementTree.contourLabels s (x + a)) =
      ((x :: (IncrementTree.contourLabels t (x + ε) ++
        IncrementTree.contourLabels s x)).map (· + a))
    have hxε : x + a + (ε : ℤ) = x + ε + a := by ring
    simp only [List.map_cons, List.map_append, hxε, iht, ihs]

private lemma getD_contourLabels_add (T : IncrementTree) (x a : ℤ) {k : ℕ}
    (hk : k ≤ 2 * T.numNodes) :
    (T.contourLabels (x + a)).getD k 0 = (T.contourLabels x).getD k 0 + a := by
  rw [contourLabels_add]
  have hlen : k < (T.contourLabels x).length := by
    rw [IncrementTree.length_contourLabels]
    omega
  have hlenmap : k < (List.map (fun z : ℤ => z + a) (T.contourLabels x)).length := by
    simpa using hlen
  rw [List.getD_eq_getElem _ _ hlenmap, List.getElem_map, List.getD_eq_getElem _ _ hlen]

private lemma getD_contourLabels_last (T : IncrementTree) (x : ℤ) :
    (T.contourLabels x).getD (2 * T.numNodes) x = x := by
  induction T generalizing x with
  | nil => simp [IncrementTree.contourLabels]
  | node ε t s iht ihs =>
    change (x :: (IncrementTree.contourLabels t (x + ε) ++
        IncrementTree.contourLabels s x)).getD (2 * (t.numNodes + s.numNodes + 1)) x = x
    rw [show 2 * (t.numNodes + s.numNodes + 1) =
        (2 * (t.numNodes + s.numNodes + 1) - 1) + 1 by omega, List.getD_cons_succ]
    have hlen : (IncrementTree.contourLabels t (x + ε)).length = 2 * t.numNodes + 1 :=
      IncrementTree.length_contourLabels t (x + ε)
    rw [List.getD_append_right _ _ _ _ (by rw [hlen]; omega)]
    have hidx : 2 * (t.numNodes + s.numNodes + 1) - 1 -
        (IncrementTree.contourLabels t (x + ε)).length = 2 * s.numNodes := by omega
    rw [hidx]
    exact ihs x

private lemma getD_contourLabels_zero_of_length_le (T : IncrementTree) (x : ℤ) {k : ℕ}
    (hk : (T.contourLabels x).length ≤ k) :
    (T.contourLabels x).getD k 0 = 0 := by
  rw [List.getD_eq_default]
  exact hk

private lemma isLabelledContour_vertexLabel (T : IncrementTree) :
    IsLabelledContour (cornerVertex T.plane) (2 * T.numNodes) T.vertexLabel := by
  have h := isLabelledContour_cornerVertex T.plane (ℓ := T.vertexLabel)
    (fun u i h => by
      change |T.labelAt 0 (u ++ [i]) - T.labelAt 0 u| ≤ 1
      exact IncrementTree.abs_labelAt_sub_le T 0 u i h)
  have hsize : T.plane.size = T.numNodes + 1 := IncrementTree.size_plane T
  have hidx : 2 * (T.plane.size - 1) = 2 * T.numNodes := by omega
  rwa [hidx] at h

private lemma vertexLabel_root (T : IncrementTree) :
    T.vertexLabel (cornerVertex T.plane 0) = 0 := by
  rw [IncrementTree.vertexLabel_cornerVertex, IncrementTree.getD_contourLabels_zero]

private lemma node_getD_reverse {α : Type*} {l : List α} {N p : ℕ}
    (h : l.length = N + 1) (hp : p ≤ N) (d : α) :
    l.reverse.getD p d = l.getD (N - p) d := by
  have hlen : p < l.reverse.length := by rw [List.length_reverse, h]; omega
  have hq : N - p < l.length := by omega
  rw [List.getD_eq_getElem _ _ hlen, List.getD_eq_getElem _ _ hq, List.getElem_reverse]
  congr 1
  omega

private lemma contourLabels_mirror_getD (T : IncrementTree) {p : ℕ}
    (hp : p ≤ 2 * T.numNodes) :
    (T.mirror.contourLabels 0).getD p 0 =
      (T.contourLabels 0).getD (2 * T.numNodes - p) 0 := by
  rw [IncrementTree.contourLabels_mirror T 0]
  exact node_getD_reverse (IncrementTree.length_contourLabels T 0) hp 0

private lemma vertexLabel_cornerVertex_mirror (T : IncrementTree) {p : ℕ}
    (hp : p ≤ 2 * T.numNodes) :
    T.mirror.vertexLabel (cornerVertex T.mirror.plane p) =
      T.vertexLabel (cornerVertex T.plane (2 * T.numNodes - p)) := by
  rw [IncrementTree.vertexLabel_cornerVertex, IncrementTree.vertexLabel_cornerVertex,
    contourLabels_mirror_getD T hp]

private lemma range_vertexLabel_mirror (T : IncrementTree) :
    Set.range T.mirror.vertexLabel = Set.range T.vertexLabel := by
  apply Set.Subset.antisymm
  · rintro _ ⟨v, rfl⟩
    obtain ⟨p, hp, rfl⟩ := (isLabelledContour_vertexLabel T.mirror).exists_eq v
    have hp' : p ≤ 2 * T.numNodes := by
      have h := hp
      rw [IncrementTree.numNodes_mirror] at h
      exact h
    exact ⟨cornerVertex T.plane (2 * T.numNodes - p),
      (vertexLabel_cornerVertex_mirror T hp').symm⟩
  · rintro _ ⟨v, rfl⟩
    obtain ⟨p, hp, rfl⟩ := (isLabelledContour_vertexLabel T).exists_eq v
    refine ⟨cornerVertex T.mirror.plane (2 * T.numNodes - p), ?_⟩
    have hp' : 2 * T.numNodes - p ≤ 2 * T.numNodes := Nat.sub_le _ _
    rw [vertexLabel_cornerVertex_mirror T hp']
    rw [Nat.sub_sub_self hp]

private lemma isDepth_mirror_iff (T : IncrementTree) {μ : ℕ} :
    IsDepth (cornerVertex T.plane) T.vertexLabel μ ↔
      IsDepth (cornerVertex T.mirror.plane) T.mirror.vertexLabel μ := by
  unfold IsDepth
  have h0 : T.mirror.vertexLabel (cornerVertex T.mirror.plane 0) =
      T.vertexLabel (cornerVertex T.plane 0) := by
    rw [vertexLabel_cornerVertex_mirror T (Nat.zero_le _), Nat.sub_zero]
    exact congrArg T.vertexLabel (isLabelledContour_vertexLabel T).last
  rw [range_vertexLabel_mirror, h0]

private lemma not_shallow_of_depth_close {R : ℝ} (hR : 0 < R) {J : IncrementTree} {μ : ℕ}
    (hdepth : IsDepth (cornerVertex J.plane) J.vertexLabel μ)
    (hclose : |(μ : ℝ) - 20 * R| ≤ (1 / 20) * R) :
    ¬ SpineChain.Shallow (1 / 20 * R) J := by
  have hμlo : (1 / 20) * R ≤ (μ : ℝ) := by
    have h := abs_le.mp hclose
    linarith
  intro hsh
  have hmem : -((μ : ℤ)) ∈ J.vertexLabels 0 := by
    have hroot : J.vertexLabel (cornerVertex J.plane 0) = 0 := vertexLabel_root J
    have hleast := hdepth
    change IsLeast (Set.range J.vertexLabel) (J.vertexLabel (cornerVertex J.plane 0) - μ) at hleast
    rw [hroot] at hleast
    obtain ⟨v, hv⟩ := hleast.1
    obtain ⟨p, hp, hpv⟩ := (isLabelledContour_vertexLabel J).exists_eq v
    have hlab : J.vertexLabel v = (J.contourLabels 0).getD p 0 := by
      rw [← hpv]
      exact IncrementTree.vertexLabel_cornerVertex J p
    have hmemc : (J.contourLabels 0).getD p 0 ∈ J.contourLabels 0 := by
      have hp_lt : p < (J.contourLabels 0).length := by
        rw [IncrementTree.length_contourLabels]; omega
      rw [List.getD_eq_getElem _ _ hp_lt]
      exact List.getElem_mem _
    have hmemv : J.vertexLabel v ∈ J.vertexLabels 0 := by
      rw [← IncrementTree.mem_contourLabels_iff]
      rw [hlab]
      exact hmemc
    have hvneg : J.vertexLabel v = -(μ : ℤ) := by simpa using hv
    rwa [← hvneg]
  have hpos := hsh (-((μ : ℤ))) hmem
  have hpos' : -(1 / 20 * R) < -((μ : ℝ)) := by simpa using hpos
  have hreal : -((μ : ℝ)) ≤ -(1 / 20 * R) := by nlinarith
  exact (not_lt_of_ge hreal) hpos'

private lemma goodTrees_not_shallow {R δ : ℝ} (hR : 0 < R) {J : IncrementTree}
    (hJ : J ∈ goodTrees R δ) : ¬ SpineChain.Shallow (1 / 20 * R) J := by
  rcases hJ with ⟨μ, hdepth, hclose, _, _⟩
  exact not_shallow_of_depth_close hR hdepth hclose

private lemma goodTreesLeft_not_shallow {R δ : ℝ} (hR : 0 < R) {J : IncrementTree}
    (hJ : J ∈ goodTreesLeft R δ) : ¬ SpineChain.Shallow (1 / 20 * R) J := by
  dsimp [goodTreesLeft] at hJ
  rcases hJ with ⟨μ, hdepth_m, hclose, _, _⟩
  have hdepth : IsDepth (cornerVertex J.plane) J.vertexLabel μ :=
    (isDepth_mirror_iff J).mpr hdepth_m
  exact not_shallow_of_depth_close hR hdepth hclose

private lemma weight_mirror (T : IncrementTree) : T.mirror.weight = T.weight := by
  simp [IncrementTree.weight, IncrementTree.numNodes_mirror]

private lemma tsum_weight_preimage_mirror (S : Set IncrementTree) :
    (∑' T : IncrementTree, if T.mirror ∈ S then T.weight else 0) =
      ∑' T : IncrementTree, if T ∈ S then T.weight else 0 := by
  classical
  let f : IncrementTree → ℝ≥0∞ := fun T => if T ∈ S then T.weight else 0
  let e : IncrementTree ≃ IncrementTree :=
    { toFun := IncrementTree.mirror
      invFun := IncrementTree.mirror
      left_inv := IncrementTree.mirror_mirror
      right_inv := IncrementTree.mirror_mirror }
  calc
    (∑' T : IncrementTree, if T.mirror ∈ S then T.weight else 0)
        = ∑' T : IncrementTree, f (e T) := by
          apply tsum_congr
          intro T
          dsimp [f, e]
          rw [weight_mirror]
    _ = ∑' T : IncrementTree, f T := e.tsum_eq f
    _ = ∑' T : IncrementTree, if T ∈ S then T.weight else 0 := rfl

private lemma uniformLaw_set_eq_tsum_div (n : ℕ) (S : Set IncrementTree) :
    (uniformLaw (IncrementTreeWithEdges n) : Measure (IncrementTreeWithEdges n)) {T | S T.1} =
      (∑' T : IncrementTree, if T.numNodes = n ∧ S T then T.weight else 0) /
        ∑' T : IncrementTree, if T.numNodes = n then T.weight else 0 := by
  classical
  let F : IncrementTree → ℝ≥0∞ := fun T => if T.numNodes = n ∧ S T then 1 else 0
  have hmeas : MeasurableSet {T : IncrementTreeWithEdges n | S T.1} :=
    MeasurableSet.of_discrete
  have hfun : (fun T : IncrementTreeWithEdges n =>
      ({T : IncrementTreeWithEdges n | S T.1}.indicator (1 : IncrementTreeWithEdges n → ℝ≥0∞) T)) =
      fun T : IncrementTreeWithEdges n => F T.1 := by
    funext T
    dsimp [F]
    simp [Set.indicator, T.2]
  rw [← MeasureTheory.lintegral_indicator_one hmeas]
  have hlin := IncrementTreeWithEdges.lintegral_uniformLaw_eq n F
  rw [hfun, hlin]
  congr 1
  apply tsum_congr
  intro T
  by_cases hT : T.numNodes = n
  · by_cases hS : S T <;> simp [F, hT, hS]
  · simp [hT]

private lemma measure_preimage_mirror_subtype (n : ℕ)
    (S : Set (IncrementTreeWithEdges n)) :
    (uniformLaw (IncrementTreeWithEdges n) : Measure (IncrementTreeWithEdges n))
        (IncrementTreeWithEdges.mirror ⁻¹' S) =
      (uniformLaw (IncrementTreeWithEdges n) : Measure (IncrementTreeWithEdges n)) S := by
  have hmeas : Measurable (IncrementTreeWithEdges.mirror (n := n)) := Measurable.of_discrete
  have hSmeas : MeasurableSet S := MeasurableSet.of_discrete
  have h := ProbabilityMeasure.map_apply' (uniformLaw (IncrementTreeWithEdges n))
    hmeas.aemeasurable hSmeas
  calc
    (uniformLaw (IncrementTreeWithEdges n) : Measure (IncrementTreeWithEdges n))
        (IncrementTreeWithEdges.mirror ⁻¹' S)
        = ((uniformLaw (IncrementTreeWithEdges n)).map IncrementTreeWithEdges.mirror :
            Measure (IncrementTreeWithEdges n)) S := h.symm
    _ = (uniformLaw (IncrementTreeWithEdges n) : Measure (IncrementTreeWithEdges n)) S := by
          congr 1
          exact congrArg
            (fun ν : ProbabilityMeasure (IncrementTreeWithEdges n) =>
              (ν : Measure (IncrementTreeWithEdges n)))
            (uniformLaw_map_mirror n)

private lemma isFirstPosition_unique {L : ℕ → ℤ} {y : ℤ} {s t : ℕ}
    (hs : IsFirstPosition L y s) (ht : IsFirstPosition L y t) : s = t := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h := ht.2 s hlt
    rw [hs.1] at h
    exact lt_irrefl _ h
  · have h := hs.2 t hgt
    rw [ht.1] at h
    exact lt_irrefl _ h

private lemma isFirstPosition_le_of_ne_zero {T : IncrementTree} {y : ℤ} {s : ℕ}
    (hs : IsFirstPosition (fun p => (T.contourLabels 0).getD p 0) y s) (hy : y ≠ 0) :
    s ≤ 2 * T.numNodes := by
  by_contra hnot
  have hle : (T.contourLabels 0).length ≤ s := by
    rw [IncrementTree.length_contourLabels]
    omega
  have hzero := getD_contourLabels_zero_of_length_le T 0 hle
  have hval : (T.contourLabels 0).getD s 0 = y := hs.1
  rw [hval] at hzero
  exact hy hzero

private lemma length_exploredLabels_eq_firstPosition
    {l : List IncrementTree.SpineStep} {A T : IncrementTree} {r s : ℕ}
    (hT : IncrementTree.assemble l A = T) (hl : IncrementTree.IsFirstHit l (r : ℤ))
    (hs : IsFirstPosition (fun p => (T.contourLabels 0).getD p 0) (-(r : ℤ)) s) :
    (IncrementTree.exploredLabels l (r : ℤ)).length = s := by
  have hsum := hl.add_sum_eq_zero
  have hcontT : T.contourLabels (r : ℤ) =
      IncrementTree.exploredLabels l (r : ℤ) ++
        (A.contourLabels 0 ++ IncrementTree.unexploredLabels l (r : ℤ)) := by
    rw [← hT, IncrementTree.contourLabels_assemble, hsum]
  let k := (IncrementTree.exploredLabels l (r : ℤ)).length
  have hsuffix_pos : 0 < (A.contourLabels 0).length := by
    rw [IncrementTree.length_contourLabels]; positivity
  have hk_lt : k < (T.contourLabels (r : ℤ)).length := by
    rw [hcontT]
    simp only [List.length_append]
    omega
  have hk_le : k ≤ 2 * T.numNodes := by
    have hlen := IncrementTree.length_contourLabels T (r : ℤ)
    omega
  have hk_val : (T.contourLabels (r : ℤ)).getD k 0 = 0 := by
    rw [hcontT]
    have hle : (IncrementTree.exploredLabels l (r : ℤ)).length ≤ k := le_rfl
    rw [List.getD_append_right _ _ _ _ hle]
    have hk0 : k - (IncrementTree.exploredLabels l (r : ℤ)).length = 0 := by
      dsimp [k]
      omega
    rw [hk0]
    cases A <;> simp [IncrementTree.contourLabels]
  have hk_pos : ∀ p < k, (0 : ℤ) < (T.contourLabels (r : ℤ)).getD p 0 := by
    intro p hp
    have hp' : p < (IncrementTree.exploredLabels l (r : ℤ)).length := hp
    rw [hcontT, List.getD_append _ _ _ _ hp']
    have hmem : (IncrementTree.exploredLabels l (r : ℤ)).getD p 0 ∈
        IncrementTree.exploredLabels l (r : ℤ) := by
      rw [List.getD_eq_getElem _ _ hp']
      exact List.getElem_mem _
    exact hl.pos_of_mem_exploredLabels _ hmem
  have hk_first : IsFirstPosition (fun p => (T.contourLabels 0).getD p 0) (-(r : ℤ)) k := by
    refine ⟨?_, ?_⟩
    · have h : (T.contourLabels (0 + (r : ℤ))).getD k 0 = 0 := by simpa using hk_val
      rw [getD_contourLabels_add T 0 (r : ℤ) hk_le] at h
      change (T.contourLabels 0).getD k 0 = -(r : ℤ)
      omega
    · intro p hp
      have hp_le : p ≤ 2 * T.numNodes := by omega
      have hpos : 0 < (T.contourLabels (0 + (r : ℤ))).getD p 0 := by
        simpa using hk_pos p hp
      rw [getD_contourLabels_add T 0 (r : ℤ) hp_le] at hpos
      change -(r : ℤ) < (T.contourLabels 0).getD p 0
      omega
  exact isFirstPosition_unique hk_first hs

private lemma IsLastPosition.reverse_firstPosition {N s : ℕ} {L : List ℤ} {y : ℤ}
    (hlen : L.length = N + 1)
    (hs : IsLastPosition (fun p => L.getD p 0) N y s) :
    IsFirstPosition (fun p => L.reverse.getD p 0) y (N - s) := by
  refine ⟨?_, ?_⟩
  · change L.reverse.getD (N - s) 0 = y
    rw [node_getD_reverse hlen (Nat.sub_le N s) 0, Nat.sub_sub_self hs.1]
    exact hs.2.1
  · intro p hp
    change y < L.reverse.getD p 0
    have hp_le : p ≤ N := by omega
    rw [node_getD_reverse hlen hp_le 0]
    have hsn : s < N - p := by omega
    have hle : N - p ≤ N := Nat.sub_le _ _
    exact hs.2.2 (N - p) hsn hle

private lemma exists_label_between {L : ℕ → ℤ} {N : ℕ}
    (hstep : ∀ p < N, |L (p + 1) - L p| ≤ 1)
    {a b : ℕ} (hab : a ≤ b) (hbN : b ≤ N) {y : ℤ} (hla : L a ≤ y) (hyb : y ≤ L b) :
    ∃ p, a ≤ p ∧ p ≤ b ∧ L p = y := by
  have aux : ∀ d a b : ℕ, b = a + d → b ≤ N → L a ≤ y → y ≤ L b →
      ∃ p, a ≤ p ∧ p ≤ b ∧ L p = y := by
    intro d
    induction d with
    | zero =>
        intro a b hb hbN hla hyb
        have hab : a = b := by omega
        subst b
        exact ⟨a, le_rfl, le_rfl, le_antisymm hla hyb⟩
    | succ d ih =>
        intro a b hb hbN hla hyb
        have hab : a ≤ b := by omega
        have haN : a < N := by omega
        by_cases hnext : y ≤ L (a + 1)
        · by_cases hya : L a = y
          · exact ⟨a, le_rfl, hab, hya⟩
          · have hlt : L a < y := lt_of_le_of_ne hla hya
            obtain ⟨hd1, hd2⟩ := abs_le.mp (hstep a haN)
            have heq : L (a + 1) = y := by omega
            exact ⟨a + 1, by omega, by omega, heq⟩
        · have hlt : L (a + 1) < y := lt_of_not_ge hnext
          obtain ⟨p, hp1, hp2, hpy⟩ := ih (a + 1) b (by omega) hbN (le_of_lt hlt) hyb
          exact ⟨p, by omega, hp2, hpy⟩
  exact aux (b - a) a b (by omega) hbN hla hyb

private lemma exists_last_position_of_le_end {L : ℕ → ℤ} {N a : ℕ} {y : ℤ}
    (hstep : ∀ p < N, |L (p + 1) - L p| ≤ 1)
    (hex : ∃ p, a ≤ p ∧ p ≤ N ∧ L p = y) (hend : y ≤ L N) :
    ∃ s, a ≤ s ∧ IsLastPosition L N y s := by
  classical
  let S : Finset ℕ := Finset.filter (fun p => L p = y) (Finset.Icc a N)
  have hS : S.Nonempty := by
    rcases hex with ⟨p, hp1, hp2, hpy⟩
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp1, hp2⟩, hpy⟩⟩
  let s := S.max' hS
  have hsS : s ∈ S := Finset.max'_mem S hS
  have hsIcc : s ∈ Finset.Icc a N := (Finset.mem_filter.mp hsS).1
  have hsa : a ≤ s := (Finset.mem_Icc.mp hsIcc).1
  have hsy : L s = y := (Finset.mem_filter.mp hsS).2
  refine ⟨s, hsa, ?_⟩
  refine ⟨(Finset.mem_Icc.mp hsIcc).2, hsy, ?_⟩
  intro p hsp hpN
  by_contra hnot
  have hle : L p ≤ y := le_of_not_gt hnot
  rcases lt_or_eq_of_le hle with hlt | heq
  · obtain ⟨q, hpq1, hqN, hqy⟩ :=
      exists_label_between (a := p) (b := N) (y := y) hstep hpN le_rfl (le_of_lt hlt) hend
    have hqmem : q ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, hqN⟩, hqy⟩
    have hqs : q ≤ s := Finset.le_max' S q hqmem
    omega
  · have hpmem : p ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, hpN⟩, heq⟩
    have hps : p ≤ s := Finset.le_max' S p hpmem
    omega

private lemma not_allPos_of_contourLabel_eq_neg {T : IncrementTree} {r s : ℕ}
    (hr : 0 < r) (h : (T.contourLabels 0).getD s 0 = -(r : ℤ)) :
    ¬ T.AllPos (r : ℤ) := by
  have hlen : s < (T.contourLabels 0).length := by
    by_contra hnot
    have hle : (T.contourLabels 0).length ≤ s := by omega
    have hzero := getD_contourLabels_zero_of_length_le T 0 hle
    rw [h] at hzero
    omega
  have hmemlist : -(r : ℤ) ∈ T.contourLabels 0 := by
    rw [List.getD_eq_getElem _ _ hlen] at h
    rw [← h]
    exact List.getElem_mem _
  have hmemV0 : -(r : ℤ) ∈ T.vertexLabels 0 :=
    (IncrementTree.mem_contourLabels_iff T 0 _).1 hmemlist
  have hmemVr : (0 : ℤ) ∈ T.vertexLabels (r : ℤ) := by
    have hadd := IncrementTree.vertexLabels_add T 0 (r : ℤ)
    rw [zero_add] at hadd
    rw [hadd]
    exact Multiset.mem_map.mpr ⟨-(r : ℤ), hmemV0, by omega⟩
  intro hpos
  have := hpos 0 hmemVr
  omega

private lemma IsLastPosition.mirror_firstPosition {T : IncrementTree} {s : ℕ} {y : ℤ}
    (hs : IsLastPosition (fun p => (T.contourLabels 0).getD p 0) (2 * T.numNodes) y s) :
    IsFirstPosition (fun p => (T.mirror.contourLabels 0).getD p 0) y (2 * T.numNodes - s) := by
  have hlen : (T.contourLabels 0).length = 2 * T.numNodes + 1 :=
    IncrementTree.length_contourLabels T 0
  have hrev := hs.reverse_firstPosition (N := 2 * T.numNodes) hlen
  have hfun : (fun p => (T.contourLabels 0).reverse.getD p 0) =
      (fun p => (T.mirror.contourLabels 0).getD p 0) := by
    funext p
    rw [IncrementTree.contourLabels_mirror T 0]
  rwa [hfun] at hrev

private lemma lastPosition_shifted {L : ℕ → ℤ} {N r ε s' : ℕ}
    (hstep : ∀ p < N, |L (p + 1) - L p| ≤ 1)
    (hs' : IsLastPosition L N (-(r : ℤ)) s')
    (hεpos : 1 ≤ ε) (hε : (ε : ℤ) ≤ (r : ℤ)) (hend : (0 : ℤ) ≤ L N) :
    ∃ s₀', s' < s₀' ∧ IsLastPosition L N (-(r : ℤ) + (ε : ℤ)) s₀' := by
  have hsq : L s' = -(r : ℤ) := hs'.2.1
  have hs'le : s' ≤ N := hs'.1
  have hleft : -(r : ℤ) ≤ -(r : ℤ) + (ε : ℤ) := by omega
  have htarget_le : -(r : ℤ) + (ε : ℤ) ≤ L N := by omega
  obtain ⟨p, hp1, hpN, hpy⟩ :=
    exists_label_between hstep hs'le (le_refl N) (a := s') (b := N)
      (y := -(r : ℤ) + (ε : ℤ)) (by rwa [hsq]) htarget_le
  obtain ⟨s₀', hs'le', hlast⟩ :=
    exists_last_position_of_le_end hstep ⟨p, hp1, hpN, hpy⟩ htarget_le
  exact ⟨s₀', lt_of_le_of_ne hs'le' (by
    intro heq
    have hval := hlast.2.1
    rw [← heq, hsq] at hval
    omega), hlast⟩

private lemma label_step_of_vertexLabel (T : IncrementTree) :
    ∀ p < 2 * T.numNodes, |(T.contourLabels 0).getD (p + 1) 0 -
      (T.contourLabels 0).getD p 0| ≤ 1 := by
  intro p hp
  have hlab := isLabelledContour_vertexLabel T
  have hstep := hlab.abs_sub_le p hp
  rw [IncrementTree.vertexLabel_cornerVertex, IncrementTree.vertexLabel_cornerVertex] at hstep
  exact hstep

private lemma getD_contourLabels_shift (T : IncrementTree) (a : ℤ) {p : ℕ}
    (hp : p ≤ 2 * T.numNodes) :
    (T.contourLabels a).getD p 0 = (T.contourLabels 0).getD p 0 + a := by
  have h := getD_contourLabels_add T 0 a hp
  simpa using h

private lemma riseAfterHit_of_large_label {T : IncrementTree} {r ε s₀ s p : ℕ} {K R0 : ℝ}
    (hs₀ : IsFirstPosition (fun q => (T.contourLabels 0).getD q 0)
      (-(r : ℤ) + (ε : ℤ)) s₀)
    (hs : IsFirstPosition (fun q => (T.contourLabels 0).getD q 0) (-(r : ℤ)) s)
    (hs_le : s ≤ 2 * T.numNodes)
    (hs₀p : s₀ ≤ p) (hps : p ≤ s)
    (hplarge : -(r : ℝ) + K * R0 <
      (((T.contourLabels 0).getD p 0 : ℤ) : ℝ))
    (hHpos : 0 < K * R0 - (ε : ℝ)) :
    IncrementTree.RiseAfterHit ⌈K * R0 - (ε : ℝ)⌉₊ ε
      (T.contourLabels ((r : ℤ) - (ε : ℤ))) := by
  let L : ℕ → ℤ := fun q => (T.contourLabels 0).getD q 0
  have hpN : p ≤ 2 * T.numNodes := le_trans hps hs_le
  have hs₀_val : L s₀ = -(r : ℤ) + (ε : ℤ) := hs₀.1
  have hs_val : L s = -(r : ℤ) := hs.1
  have hps' : p < s := by
    by_contra hnot
    have hsp : s ≤ p := le_of_not_gt hnot
    have hpeq : p = s := le_antisymm hps hsp
    have hreal : (((T.contourLabels 0).getD p 0 : ℤ) : ℝ) = -(r : ℝ) := by
      rw [hpeq]
      exact_mod_cast hs_val
    linarith
  have hpos : s₀ < p := by
    rcases lt_or_eq_of_le hs₀p with hlt | heq
    · exact hlt
    · exfalso
      have hreal : (((T.contourLabels 0).getD p 0 : ℤ) : ℝ) =
          -(r : ℝ) + (ε : ℝ) := by
        have h := congrArg (fun z : ℤ => (z : ℝ)) hs₀_val
        simp only [L] at h
        rw [← heq]
        push_cast at h
        exact h
      linarith
  have hp_len : p < (T.contourLabels ((r : ℤ) - (ε : ℤ))).length := by
    rw [IncrementTree.length_contourLabels]
    omega
  refine ⟨s₀, p, hpos, hp_len, ?_, ?_, ?_⟩
  · have hL : (T.contourLabels 0).getD s₀ 0 = -(r : ℤ) + (ε : ℤ) := by
      simpa [L] using hs₀_val
    have hshift := getD_contourLabels_shift T ((r : ℤ) - (ε : ℤ)) (le_trans hs₀p hpN)
    rw [hshift, hL]
    omega
  · have hshift := getD_contourLabels_shift T ((r : ℤ) - (ε : ℤ)) hpN
    rw [hshift]
    have hz_pos : (0 : ℝ) <
        ((((T.contourLabels 0).getD p 0) + ((r : ℤ) - (ε : ℤ)) : ℤ) : ℝ) := by
      push_cast
      linarith
    have hz_nonneg : 0 ≤ (T.contourLabels 0).getD p 0 + ((r : ℤ) - (ε : ℤ)) := by
      exact_mod_cast (le_of_lt hz_pos)
    let z : ℕ := ((T.contourLabels 0).getD p 0 + ((r : ℤ) - (ε : ℤ))).toNat
    have hz_cast : (z : ℤ) = (T.contourLabels 0).getD p 0 + ((r : ℤ) - (ε : ℤ)) :=
      Int.toNat_of_nonneg hz_nonneg
    have hceil : ⌈K * R0 - (ε : ℝ)⌉₊ ≤ z := by
      rw [Nat.ceil_le]
      have hz_castR : (z : ℝ) =
          ((((T.contourLabels 0).getD p 0) + ((r : ℤ) - (ε : ℤ)) : ℤ) : ℝ) := by
        exact_mod_cast hz_cast
      have hreal : K * R0 - (ε : ℝ) ≤ (z : ℝ) := by
        rw [hz_castR]
        push_cast
        linarith
      exact hreal
    rw [← hz_cast]
    exact_mod_cast hceil
  · intro k hk
    have hk_le : k ≤ 2 * T.numNodes := le_trans (le_trans hk hps) hs_le
    have hshift := getD_contourLabels_shift T ((r : ℤ) - (ε : ℤ)) hk_le
    have hklt : k < s := lt_of_le_of_lt hk hps'
    have hlab : -(r : ℤ) < (T.contourLabels 0).getD k 0 := hs.2 k hklt
    rw [hshift]
    omega

private lemma label_le_of_not_riseAfterHit {T : IncrementTree} {r ε s₀ s p : ℕ} {K R0 : ℝ}
    (hs₀ : IsFirstPosition (fun q => (T.contourLabels 0).getD q 0)
      (-(r : ℤ) + (ε : ℤ)) s₀)
    (hs : IsFirstPosition (fun q => (T.contourLabels 0).getD q 0) (-(r : ℤ)) s)
    (hs_le : s ≤ 2 * T.numNodes)
    (hHpos : 0 < K * R0 - (ε : ℝ))
    (hnot : ¬ IncrementTree.RiseAfterHit ⌈K * R0 - (ε : ℝ)⌉₊ ε
      (T.contourLabels ((r : ℤ) - (ε : ℤ))))
    (hp1 : s₀ ≤ p) (hp2 : p ≤ s) :
    (((T.contourLabels 0).getD p 0 : ℤ) : ℝ) ≤ -(r : ℝ) + K * R0 := by
  by_contra hle
  have hgt : -(r : ℝ) + K * R0 <
      (((T.contourLabels 0).getD p 0 : ℤ) : ℝ) := lt_of_not_ge hle
  exact hnot (riseAfterHit_of_large_label hs₀ hs hs_le hp1 hp2 hgt hHpos)

private lemma exists_min_corner' (L : ℕ → ℤ) (N : ℕ) :
    ∃ j ≤ N, ∀ i ≤ N, L j ≤ L i := by
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image (Finset.range (N + 1)) L
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
  exact ⟨j, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj), fun i hi =>
    hmin i (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hi))⟩

private lemma exists_min_label (T : IncrementTree) :
    ∃ m ≤ 2 * T.numNodes, ∀ p ≤ 2 * T.numNodes,
      (T.contourLabels 0).getD m 0 ≤ (T.contourLabels 0).getD p 0 :=
  exists_min_corner' (fun p => (T.contourLabels 0).getD p 0) (2 * T.numNodes)

private lemma R_pos_and_ge {L : ℝ} {R : ℕ → ℝ} (hL1 : 1 ≤ L) (hstep : ∀ j, R (j + 1) = L * R j)
    (hR0 : 0 < R 0) : (∀ j, 0 < R j) ∧ (∀ j, R 0 ≤ R j) := by
  have hpos : ∀ j, 0 < R j := by
    intro j
    induction j with
    | zero => exact hR0
    | succ j ih => rw [hstep]; exact mul_pos (lt_of_lt_of_le zero_lt_one hL1) ih
  have hge : ∀ j, R 0 ≤ R j := by
    intro j
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
        rw [hstep]
        calc R 0 ≤ R j := ih
          _ = 1 * R j := (one_mul _).symm
          _ ≤ L * R j := mul_le_mul_of_nonneg_right hL1 (le_of_lt (hpos j))
  exact ⟨hpos, hge⟩

private lemma mirror_riseAfterHit_of_large_label {T : IncrementTree} {n r ε s' s₀' p : ℕ}
    {K R0 : ℝ} (hn : T.numNodes = n)
    (hs' : IsLastPosition (fun q => (T.contourLabels 0).getD q 0) (2 * n) (-(r : ℤ)) s')
    (hs₀' : IsLastPosition (fun q => (T.contourLabels 0).getD q 0) (2 * n)
      (-(r : ℤ) + (ε : ℤ)) s₀')
    (hps : s' ≤ p) (hps₀ : p ≤ s₀')
    (hplarge : -(r : ℝ) + K * R0 <
      (((T.contourLabels 0).getD p 0 : ℤ) : ℝ))
    (hHpos : 0 < K * R0 - (ε : ℝ)) :
    IncrementTree.RiseAfterHit ⌈K * R0 - (ε : ℝ)⌉₊ ε
      (T.mirror.contourLabels ((r : ℤ) - (ε : ℤ))) := by
  have hKpos : 0 < K * R0 := by
    have hε0 : (0 : ℝ) ≤ ε := Nat.cast_nonneg ε
    linarith
  have hp_gt_s' : s' < p := by
    rcases lt_or_eq_of_le hps with hlt | heq
    · exact hlt
    · exfalso
      have hval : (((T.contourLabels 0).getD p 0 : ℤ) : ℝ) = -(r : ℝ) := by
        rw [← heq]
        exact_mod_cast hs'.2.1
      linarith
  have hs'_T : IsLastPosition (fun q => (T.contourLabels 0).getD q 0) (2 * T.numNodes)
      (-(r : ℤ)) s' := by rwa [hn]
  have hs₀'_T : IsLastPosition (fun q => (T.contourLabels 0).getD q 0) (2 * T.numNodes)
      (-(r : ℤ) + (ε : ℤ)) s₀' := by rwa [hn]
  have hs_mirror : IsFirstPosition (fun q => (T.mirror.contourLabels 0).getD q 0)
      (-(r : ℤ)) (2 * n - s') := by
    have h := hs'_T.mirror_firstPosition
    simpa [hn] using h
  have hs₀_mirror : IsFirstPosition (fun q => (T.mirror.contourLabels 0).getD q 0)
      (-(r : ℤ) + (ε : ℤ)) (2 * n - s₀') := by
    have h := hs₀'_T.mirror_firstPosition
    simpa [hn] using h
  let q := 2 * n - p
  have hq_le : q ≤ 2 * n := Nat.sub_le _ _
  have hs₀q : 2 * n - s₀' ≤ q := by
    dsimp [q]
    omega
  have hqs : q ≤ 2 * n - s' := by
    dsimp [q]
    omega
  have hqN_T : q ≤ 2 * T.numNodes := by
    rw [hn]
    exact hq_le
  have hmirror_val : (T.mirror.contourLabels 0).getD q 0 =
      (T.contourLabels 0).getD p 0 := by
    have h := contourLabels_mirror_getD T hqN_T
    have hpN : p ≤ 2 * n := le_trans hps₀ hs₀'.1
    have hidx : 2 * T.numNodes - q = p := by
      rw [hn]
      dsimp [q]
      omega
    rw [hidx] at h
    exact h
  have hplarge' : -(r : ℝ) + K * R0 <
      ((((T.mirror.contourLabels 0).getD q 0 : ℤ) : ℝ)) := by
    rwa [hmirror_val]
  have hq_bound : 2 * n - s' ≤ 2 * T.mirror.numNodes := by
    rw [IncrementTree.numNodes_mirror, hn]
    exact Nat.sub_le _ _
  have hres := riseAfterHit_of_large_label (T := T.mirror) (r := r) (ε := ε)
    (s₀ := 2 * n - s₀') (s := 2 * n - s') (p := q) (K := K) (R0 := R0)
    hs₀_mirror hs_mirror hq_bound hs₀q hqs hplarge' hHpos
  exact hres

private lemma mirror_label_le_of_not_riseAfterHit {T : IncrementTree} {n r ε s' s₀' p : ℕ}
    {K R0 : ℝ} (hn : T.numNodes = n)
    (hs' : IsLastPosition (fun q => (T.contourLabels 0).getD q 0) (2 * n) (-(r : ℤ)) s')
    (hs₀' : IsLastPosition (fun q => (T.contourLabels 0).getD q 0) (2 * n)
      (-(r : ℤ) + (ε : ℤ)) s₀')
    (hHpos : 0 < K * R0 - (ε : ℝ))
    (hnot : ¬ IncrementTree.RiseAfterHit ⌈K * R0 - (ε : ℝ)⌉₊ ε
      (T.mirror.contourLabels ((r : ℤ) - (ε : ℤ))))
    (hp1 : s' ≤ p) (hp2 : p ≤ s₀') :
    (((T.contourLabels 0).getD p 0 : ℤ) : ℝ) ≤ -(r : ℝ) + K * R0 := by
  by_contra hle
  have hgt : -(r : ℝ) + K * R0 <
      (((T.contourLabels 0).getD p 0 : ℤ) : ℝ) := lt_of_not_ge hle
  exact hnot (mirror_riseAfterHit_of_large_label hn hs' hs₀' hp1 hp2 hgt hHpos)

private lemma isRightTraversal_mono {V : Type*} {c : ℕ → V} {N : ℕ} {ℓ : V → ℤ}
    {μ Q B δ δ' : ℕ} (hδ : δ ≤ δ') (h : IsRightTraversal c N ℓ μ Q B δ) :
    IsRightTraversal c N ℓ μ Q B δ' := by
  intro i' hi' i hQi hiB
  exact le_trans (h i' hi' i hQi hiB) (Nat.add_le_add_left hδ _)

private lemma isLeftTraversal_mono {V : Type*} {c : ℕ → V} {N : ℕ} {ℓ : V → ℤ}
    {μ Q B δ δ' : ℕ} (hδ : δ ≤ δ') (h : IsLeftTraversal c N ℓ μ Q B δ) :
    IsLeftTraversal c N ℓ μ Q B δ' := by
  intro i' hi' i hQi hiB
  exact le_trans (h i' hi' i hQi hiB) (Nat.add_le_add_left hδ _)

private lemma firstPosition_lt_of_lt {L : ℕ → ℤ} {y z : ℤ} {s t : ℕ}
    (hyz : y < z) (hs : IsFirstPosition L y s) (ht : IsFirstPosition L z t) : t < s := by
  by_contra hnot
  have hle : s ≤ t := le_of_not_gt hnot
  rcases lt_or_eq_of_le hle with hlt | heq
  · have h := ht.2 s hlt
    rw [hs.1] at h
    omega
  · have h1 := hs.1
    have h2 := ht.1
    rw [heq] at h1
    omega

private theorem slowTrees_subset_four
    {n r ε b M : ℕ} {κ η δ L : ℝ} {R : ℕ → ℝ} {T : IncrementTree}
    (hn : T.numNodes = n) (hnpos : 0 < n) (hbpos : 0 < b)
    (hslow : (⟨T, hn⟩ : IncrementTreeWithEdges n) ∈ slowTrees n r ε b κ η)
    (hεpos : 1 ≤ ε) (hεle_r : ε ≤ r)
    (hL1 : 1 ≤ L) (hRstep : ∀ j, R (j + 1) = L * R j) (hR0 : 0 < R 0)
    (hMbound : ∀ j < M, slowBlockParam.D * R j ≤ (b : ℝ))
    (hHpos : 0 < slowBlockParam.K * R 0 - (ε : ℝ))
    (hεR0 : (ε : ℝ) + 4 ≤ (1 / 20) * R 0)
    (hδη : ∀ j < M, ((⌈δ * R j⌉₊ : ℕ) : ℝ) ≤ η) :
    IncrementTree.NoGoodScale slowBlockParam (1 / 20) R
        (fun j => goodTrees (R j) δ) M b r ((1 - κ) * (2 * n)) T ∨
      (IncrementTree.RiseAfterHit ⌈slowBlockParam.K * R 0 - (ε : ℝ)⌉₊ ε
          (T.contourLabels ((r : ℤ) - (ε : ℤ))) ∧
        ∃ y ∈ (T.contourLabels ((r : ℤ) - (ε : ℤ))).take
          (⌊(1 - κ) * (2 * (n : ℝ))⌋₊ + 1), y ≤ -(ε : ℤ)) ∨
      IncrementTree.NoGoodScale slowBlockParam (1 / 20) R
          (fun j => goodTreesLeft (R j) δ) M b r ((1 - κ) * (2 * n)) T.mirror ∨
      (IncrementTree.RiseAfterHit ⌈slowBlockParam.K * R 0 - (ε : ℝ)⌉₊ ε
          (T.mirror.contourLabels ((r : ℤ) - (ε : ℤ))) ∧
        ∃ y ∈ (T.mirror.contourLabels ((r : ℤ) - (ε : ℤ))).take
          (⌊(1 - κ) * (2 * (n : ℝ))⌋₊ + 1), y ≤ -(ε : ℤ)) := by
  classical
  let H : ℕ := ⌈slowBlockParam.K * R 0 - (ε : ℝ)⌉₊
  let N₀ : ℕ := ⌊(1 - κ) * (2 * (n : ℝ))⌋₊
  have hrpos : 0 < r := by omega
  rcases hslow with ⟨s, s₀, s₁, s', t, hs, hs₀, hs₁, hs', hs_le, hs'_ge,
    hexmin, ht_le, hfar_s, hfar_s', hdist_s, hdist_s1⟩
  dsimp only at hs hs₀ hs₁ hs' hexmin hfar_s hfar_s' hdist_s hdist_s1
  have hspos : s ≤ 2 * T.numNodes :=
    isFirstPosition_le_of_ne_zero hs (by omega : (-(r : ℤ)) ≠ 0)
  have hs_le_2n : s ≤ 2 * n := by rwa [hn] at hspos
  have hs_le_floor : s ≤ N₀ := Nat.le_floor (by simpa [Nat.cast_mul] using hs_le)
  have hs₀_s : s₀ < s :=
    firstPosition_lt_of_lt (by omega : (-(r : ℤ)) < -(r : ℤ) + (ε : ℤ)) hs hs₀
  have hRpos : ∀ j, 0 < R j := (R_pos_and_ge hL1 hRstep hR0).1
  have hRge : ∀ j, R 0 ≤ R j := (R_pos_and_ge hL1 hRstep hR0).2
  obtain ⟨m, hm_le, hmin_L⟩ := exists_min_label T
  have hmb : (T.contourLabels 0).getD m 0 ≤ -(r : ℤ) - (b : ℤ) := by
    obtain ⟨p, hp⟩ := hexmin
    have hbposZ : (0 : ℤ) < (b : ℤ) := by exact_mod_cast hbpos
    have hp_le : p ≤ 2 * T.numNodes := by
      by_contra hnot
      have hle : (T.contourLabels 0).length ≤ p := by
        rw [IncrementTree.length_contourLabels]; omega
      have hzero := getD_contourLabels_zero_of_length_le T 0 hle
      omega
    exact le_trans (hmin_L p hp_le) hp
  have hmin_vertex : ∀ v, T.vertexLabel (cornerVertex T.plane m) ≤ T.vertexLabel v := by
    intro v
    obtain ⟨p, hp, hpv⟩ := (isLabelledContour_vertexLabel T).exists_eq v
    rw [← hpv, IncrementTree.vertexLabel_cornerVertex, IncrementTree.vertexLabel_cornerVertex]
    exact hmin_L p hp
  have hnotAll : ¬ T.AllPos (r : ℤ) := not_allPos_of_contourLabel_eq_neg hrpos hs.1
  obtain ⟨⟨l, A⟩, hql, hTA⟩ :=
    (IncrementTree.bijOn_assemble r).surjOn (show T ∈ {T | ¬ T.AllPos (r : ℤ)} from hnotAll)
  have hl : IncrementTree.IsFirstHit l (r : ℤ) := hql
  have hexpl_s : (IncrementTree.exploredLabels l (r : ℤ)).length = s :=
    length_exploredLabels_eq_firstPosition hTA hl hs
  have htime : ((IncrementTree.exploredLabels l (r : ℤ)).length : ℝ) ≤
      (1 - κ) * (2 * (n : ℝ)) := by
    rw [hexpl_s]
    simpa [Nat.cast_mul] using hs_le
  have hsecondR : ∃ y ∈ (T.contourLabels ((r : ℤ) - (ε : ℤ))).take (N₀ + 1),
      y ≤ -(ε : ℤ) := by
    have hval : (T.contourLabels ((r : ℤ) - (ε : ℤ))).getD s 0 = -(ε : ℤ) := by
      have hsh := getD_contourLabels_shift (p := s) T ((r : ℤ) - (ε : ℤ))
        (by rw [hn]; exact hs_le_2n)
      have hsval : (T.contourLabels 0).getD s 0 = -(r : ℤ) := by simpa using hs.1
      rw [hsval] at hsh
      rw [hsh]
      omega
    have hs_lt_len : s < (T.contourLabels ((r : ℤ) - (ε : ℤ))).length := by
      rw [IncrementTree.length_contourLabels, hn]
      omega
    have htake_lt : s < ((T.contourLabels ((r : ℤ) - (ε : ℤ))).take (N₀ + 1)).length := by
      rw [List.length_take]
      omega
    have htake_get : ((T.contourLabels ((r : ℤ) - (ε : ℤ))).take (N₀ + 1)).getD s 0 =
        -(ε : ℤ) := by
      rw [List.getD_eq_getElem _ _ htake_lt, List.getElem_take]
      rw [← hval, List.getD_eq_getElem _ _ hs_lt_len]
    refine ⟨-(ε : ℤ), ?_, by omega⟩
    rw [← htake_get, List.getD_eq_getElem _ _ htake_lt]
    exact List.getElem_mem _
  by_cases hNoR : IncrementTree.NoGoodScale slowBlockParam (1 / 20) R
      (fun j => goodTrees (R j) δ) M b r ((1 - κ) * (2 * n)) T
  · exact Or.inl hNoR
  · by_cases hRiseR : IncrementTree.RiseAfterHit H ε
        (T.contourLabels ((r : ℤ) - (ε : ℤ))) ∧
        ∃ y ∈ (T.contourLabels ((r : ℤ) - (ε : ℤ))).take (N₀ + 1), y ≤ -(ε : ℤ)
    · exact Or.inr (Or.inl (by simpa [H, N₀] using hRiseR))
    · have hNoRiseR : ¬ IncrementTree.RiseAfterHit H ε
          (T.contourLabels ((r : ℤ) - (ε : ℤ))) := fun hr => hRiseR ⟨hr, hsecondR⟩
      have hgoodR : ∃ j < M, slowBlockParam.GoodScale (1 / 20) (R j)
          (goodTrees (R j) δ) (IncrementTree.upTo b (IncrementTree.ascent l (r : ℤ) A)) := by
        by_contra hno
        apply hNoR
        refine ⟨l, A, hTA, hl, htime, ?_⟩
        intro j hj hg
        exact hno ⟨j, hj, hg⟩
      obtain ⟨j, hjM, hgood⟩ := hgoodR
      let δj : ℕ := ⌈δ * R j⌉₊
      have hriseR : ∀ p, s₀ ≤ p → p ≤ s →
          (((T.contourLabels 0).getD p 0 : ℤ) : ℝ) ≤ -(r : ℝ) + slowBlockParam.K * R j := by
        intro p hp1 hp2
        have hle0 := label_le_of_not_riseAfterHit hs₀ hs hspos hHpos
          hNoRiseR hp1 hp2
        have hKpos : 0 < slowBlockParam.K := lt_trans zero_lt_one slowBlockParam.one_lt_K
        have hmul := mul_le_mul_of_nonneg_left (hRge j) (le_of_lt hKpos)
        linarith
      have hεRj : (ε : ℝ) + 4 ≤ (1 / 20) * R j := by
        have := mul_le_mul_of_nonneg_left (hRge j) (by norm_num : (0 : ℝ) ≤ 1 / 20)
        linarith
      have hSright : ∀ J ∈ goodTrees (R j) δ, ∃ μ : ℕ,
          IsDepth (cornerVertex J.plane) J.vertexLabel μ ∧
            |(μ : ℝ) - 20 * R j| ≤ (1 / 20) * R j ∧
            IsRightTraversal (cornerVertex J.plane) (2 * J.numNodes) J.vertexLabel μ
              ⌈1 * R j⌉₊ ⌊3 * 1 * R j⌋₊ δj := by
        intro J hJ
        rcases hJ with ⟨μ, hd, hw, hr, _⟩
        exact ⟨μ, hd, hw, hr⟩
      obtain ⟨Br, hBr, hfarBr⟩ :=
        exists_isRightBarrier (θ := slowBlockParam) (c := 1 / 20) (q := 1) (d := 20)
          (w := 1 / 20) (R := R j) (hR := hRpos j) (hq := by norm_num)
          (hβ₂ := by norm_num [slowBlockParam]) (hβ₁ := by norm_num [slowBlockParam])
          (hv := by norm_num [slowBlockParam]) (hc := by norm_num) (hdw := by norm_num)
          (hD := by norm_num [slowBlockParam]) (S := goodTrees (R j) δ) (δ := δj)
          (hS := hSright) (T := T) (l := l) (A := A) (hT := hTA) (hl := hl)
          (hgood := hgood) (hbR := hMbound j hjM) (hεR := hεRj)
          (hs₀ := hs₀) (hs := hs) (hrise := hriseR) (hmb := hmb)
      have hfarBr_t : ¬ (Br.left < t ∧ t < Br.right) := hfarBr t hfar_s
      by_cases hNoM : IncrementTree.NoGoodScale slowBlockParam (1 / 20) R
          (fun j => goodTreesLeft (R j) δ) M b r ((1 - κ) * (2 * n)) T.mirror
      · exact Or.inr (Or.inr (Or.inl hNoM))
      · have hs'_T : IsLastPosition (fun p => (T.contourLabels 0).getD p 0) (2 * T.numNodes)
            (-(r : ℤ)) s' := by rwa [hn]
        have hms : IsFirstPosition (fun p => (T.mirror.contourLabels 0).getD p 0)
            (-(r : ℤ)) (2 * T.mirror.numNodes - s') := by
          simpa [hn, IncrementTree.numNodes_mirror] using hs'_T.mirror_firstPosition
        have hnotAllM : ¬ T.mirror.AllPos (r : ℤ) :=
          not_allPos_of_contourLabel_eq_neg hrpos hms.1
        obtain ⟨⟨l', A'⟩, hql', hTM⟩ :=
          (IncrementTree.bijOn_assemble r).surjOn
            (show T.mirror ∈ {T | ¬ T.AllPos (r : ℤ)} from hnotAllM)
        have hl' : IncrementTree.IsFirstHit l' (r : ℤ) := hql'
        have hexpl_m : (IncrementTree.exploredLabels l' (r : ℤ)).length =
            2 * T.mirror.numNodes - s' :=
          length_exploredLabels_eq_firstPosition hTM hl' hms
        have hexpl_m_n : (IncrementTree.exploredLabels l' (r : ℤ)).length = 2 * n - s' := by
          rw [hexpl_m, IncrementTree.numNodes_mirror, hn]
        have htime_m : ((IncrementTree.exploredLabels l' (r : ℤ)).length : ℝ) ≤
            (1 - κ) * (2 * (n : ℝ)) := by
          rw [hexpl_m_n]
          have hs'_le_n : s' ≤ 2 * n := by simpa [hn] using hs'.1
          have hcast_sub : ((2 * n - s' : ℕ) : ℝ) = 2 * (n : ℝ) - (s' : ℝ) := by
            rw [Nat.cast_sub hs'_le_n]
            push_cast
            ring
          have hs'_geR : κ * (2 * (n : ℝ)) ≤ (s' : ℝ) := by
            simpa [Nat.cast_mul] using hs'_ge
          rw [hcast_sub]
          nlinarith
        by_cases hRiseM : IncrementTree.RiseAfterHit H ε
            (T.mirror.contourLabels ((r : ℤ) - (ε : ℤ))) ∧
            ∃ y ∈ (T.mirror.contourLabels ((r : ℤ) - (ε : ℤ))).take (N₀ + 1),
              y ≤ -(ε : ℤ)
        · exact Or.inr (Or.inr (Or.inr (by simpa [H, N₀] using hRiseM)))
        · -- all four alternatives fail; build the left barrier
          have hgoodM : ∃ j < M, slowBlockParam.GoodScale (1 / 20) (R j)
              (goodTreesLeft (R j) δ)
              (IncrementTree.upTo b (IncrementTree.ascent l' (r : ℤ) A')) := by
            by_contra hno
            apply hNoM
            refine ⟨l', A', hTM, hl', htime_m, ?_⟩
            intro j hj hg
            exact hno ⟨j, hj, hg⟩
          obtain ⟨j', hj'M, hgood'⟩ := hgoodM
          let δj' : ℕ := ⌈δ * R j'⌉₊
          have hstepN : ∀ p < 2 * n,
              |(T.contourLabels 0).getD (p + 1) 0 - (T.contourLabels 0).getD p 0| ≤ 1 := by
            intro p hp
            have hpT : p < 2 * T.numNodes := by rwa [hn]
            simpa using label_step_of_vertexLabel T p hpT
          have hLlast : (T.contourLabels 0).getD (2 * n) 0 = 0 := by
            have hlastT := getD_contourLabels_last T 0
            simpa [hn] using hlastT
          obtain ⟨s₀', hs'_lt_s₀', hs₀'last⟩ :=
            lastPosition_shifted (L := fun p => (T.contourLabels 0).getD p 0)
              (N := 2 * n) (r := r) (ε := ε) hstepN hs' hεpos (by exact_mod_cast hεle_r)
              (by rw [hLlast])
          have hsecondM : ∃ y ∈ (T.mirror.contourLabels ((r : ℤ) - (ε : ℤ))).take (N₀ + 1),
              y ≤ -(ε : ℤ) := by
            let sm := 2 * T.mirror.numNodes - s'
            have hsm_lt : sm < (T.mirror.contourLabels ((r : ℤ) - (ε : ℤ))).length := by
              rw [IncrementTree.length_contourLabels]
              dsimp [sm]
              have hle : s' ≤ 2 * T.mirror.numNodes := by
                rw [IncrementTree.numNodes_mirror, hn]
                exact hs'.1
              omega
            have hsm_val : (T.mirror.contourLabels ((r : ℤ) - (ε : ℤ))).getD sm 0 =
                -(ε : ℤ) := by
              have hbase : (T.mirror.contourLabels 0).getD sm 0 = -(r : ℤ) := by
                rw [IncrementTree.contourLabels_mirror T 0]
                have hlen : (T.contourLabels 0).length = 2 * T.numNodes + 1 :=
                  IncrementTree.length_contourLabels T 0
                have hsm_eq : sm = 2 * T.numNodes - s' := by
                  simp [sm, IncrementTree.numNodes_mirror]
                rw [hsm_eq]
                exact (IsLastPosition.reverse_firstPosition (N := 2 * T.numNodes) hlen hs'_T).1
              have hshift := getD_contourLabels_shift (p := sm) T.mirror
                ((r : ℤ) - (ε : ℤ)) (Nat.sub_le _ _)
              rw [hshift, hbase]
              omega
            have hsm_le_N0 : sm ≤ N₀ := by
              have hsm_le : sm = (IncrementTree.exploredLabels l' (r : ℤ)).length := by
                rw [hexpl_m]
              rw [hsm_le]
              exact Nat.le_floor (by simpa [Nat.cast_mul] using htime_m)
            have htake_lt : sm <
                ((T.mirror.contourLabels ((r : ℤ) - (ε : ℤ))).take (N₀ + 1)).length := by
              rw [List.length_take]; omega
            have htake_get :
                ((T.mirror.contourLabels ((r : ℤ) - (ε : ℤ))).take (N₀ + 1)).getD sm 0 =
                  -(ε : ℤ) := by
              rw [List.getD_eq_getElem _ _ htake_lt, List.getElem_take]
              rw [← hsm_val, List.getD_eq_getElem _ _ hsm_lt]
            refine ⟨-(ε : ℤ), ?_, by omega⟩
            rw [← htake_get, List.getD_eq_getElem _ _ htake_lt]
            exact List.getElem_mem _
          have hNoRiseM : ¬ IncrementTree.RiseAfterHit H ε
              (T.mirror.contourLabels ((r : ℤ) - (ε : ℤ))) := fun hr =>
            hRiseM ⟨hr, hsecondM⟩
          have hriseLeft : ∀ p, s' ≤ p → p ≤ s₀' →
              (((T.contourLabels 0).getD p 0 : ℤ) : ℝ) ≤
                -(r : ℝ) + slowBlockParam.K * R j' := by
            intro p hp1 hp2
            have hle0 := mirror_label_le_of_not_riseAfterHit hn hs' hs₀'last hHpos
              (by simpa [H] using hNoRiseM) hp1 hp2
            have hKpos : 0 < slowBlockParam.K := lt_trans zero_lt_one slowBlockParam.one_lt_K
            have hmul := mul_le_mul_of_nonneg_left (hRge j') (le_of_lt hKpos)
            linarith
          have hεRj' : (ε : ℝ) + 4 ≤ (1 / 20) * R j' := by
            have := mul_le_mul_of_nonneg_left (hRge j') (by norm_num : (0 : ℝ) ≤ 1 / 20)
            linarith
          have hSleft : ∀ J ∈ goodTreesLeft (R j') δ, ∃ μ : ℕ,
              IsDepth (cornerVertex J.mirror.plane) J.mirror.vertexLabel μ ∧
                |(μ : ℝ) - 20 * R j'| ≤ (1 / 20) * R j' ∧
                IsLeftTraversal (cornerVertex J.mirror.plane) (2 * J.numNodes)
                  J.mirror.vertexLabel μ ⌈1 * R j'⌉₊ ⌊3 * 1 * R j'⌋₊ δj' := by
            intro J hJ
            dsimp [goodTreesLeft] at hJ
            rcases hJ with ⟨μ, hd, hw, _, hlft⟩
            have hlft' : IsLeftTraversal (cornerVertex J.mirror.plane) (2 * J.numNodes)
                J.mirror.vertexLabel μ ⌈1 * R j'⌉₊ ⌊3 * 1 * R j'⌋₊ δj' := by
              simpa [δj', IncrementTree.numNodes_mirror] using hlft
            exact ⟨μ, hd, hw, hlft'⟩
          obtain ⟨Bl, hBl, hfarBl⟩ :=
            exists_isLeftBarrier (θ := slowBlockParam) (c := 1 / 20) (q := 1) (d := 20)
              (w := 1 / 20) (R := R j') (hR := hRpos j') (hq := by norm_num)
              (hβ₂ := by norm_num [slowBlockParam]) (hβ₁ := by norm_num [slowBlockParam])
              (hv := by norm_num [slowBlockParam]) (hc := by norm_num) (hdw := by norm_num)
              (hD := by norm_num [slowBlockParam]) (S := goodTreesLeft (R j') δ) (δ := δj')
              (hS := hSleft) (T := T) (l := l') (A := A') (hT := hTM) (hl := hl')
              (hgood := hgood') (hbR := hMbound j' hj'M) (hεR := hεRj')
              (hs₀ := by simpa [hn] using hs₀'last)
              (hs := by simpa [hn] using hs') (hrise := hriseLeft) (hmb := hmb)
          have hfarBl_t : ¬ (Bl.left < t ∧ t < Bl.right) :=
            hfarBl t (by simpa [hn] using ht_le) hfar_s'
          -- assemble the two barriers with the maximal error
          let δmax : ℕ := max δj δj'
          have hBr_max : IsRightBarrier (cornerVertex T.plane) T.vertexLabel (-(r : ℤ)) ε
              δmax s₀ s m Br :=
            { hBr with
              isRightTraversal :=
                isRightTraversal_mono (le_max_left _ _) hBr.isRightTraversal }
          have hBl_max : IsLeftBarrier (cornerVertex T.plane) (2 * T.numNodes) T.vertexLabel
              (-(r : ℤ)) ε δmax s₀' s' m Bl :=
            { hBl with
              isLeftTraversal :=
                isLeftTraversal_mono (le_max_right _ _) hBl.isLeftTraversal }
          have hLab : IsLabelledContour (cornerVertex T.plane) (2 * T.numNodes) T.vertexLabel :=
            isLabelledContour_vertexLabel T
          have hsize : T.plane.size = T.numNodes + 1 := IncrementTree.size_plane T
          have hG : IsCyclicCornerGraph (cornerVertex T.plane) (2 * T.numNodes) T.vertexLabel
              (cornerGraph T.plane T.vertexLabel) := by
            have h := (isCyclicCornerGraph_cornerVertex_iff (t := T.plane) (ℓ := T.vertexLabel)
              (G := cornerGraph T.plane T.vertexLabel)).2
              (isCornerGraph_cornerGraph T.plane T.vertexLabel)
            have hidx : 2 * (T.plane.size - 1) = 2 * T.numNodes := by omega
            rwa [hidx] at h
          have hNpos : 0 < 2 * T.numNodes := by
            have : 0 < n := hnpos
            rw [hn]; omega
          have hm_le_T : m ≤ 2 * T.numNodes := hm_le
          have hs₀'T : IsLastPosition (fun p => (T.contourLabels 0).getD p 0) (2 * T.numNodes)
              (-(r : ℤ) + (ε : ℤ)) s₀' := by rwa [hn]
          have hs'T : IsLastPosition (fun p => (T.contourLabels 0).getD p 0) (2 * T.numNodes)
              (-(r : ℤ)) s' := by rwa [hn]
          have hs_top : IsFirstPosition
              (fun p => T.vertexLabel (cornerVertex T.plane p)) (-(r : ℤ)) s := by
            refine ⟨by simpa [IncrementTree.vertexLabel_cornerVertex] using hs.1,
              fun p hp => ?_⟩
            simpa [IncrementTree.vertexLabel_cornerVertex] using hs.2 p hp
          have hs₀_top : IsFirstPosition
              (fun p => T.vertexLabel (cornerVertex T.plane p)) (-(r : ℤ) + (ε : ℤ)) s₀ := by
            refine ⟨by simpa [IncrementTree.vertexLabel_cornerVertex] using hs₀.1,
              fun p hp => ?_⟩
            simpa [IncrementTree.vertexLabel_cornerVertex] using hs₀.2 p hp
          have hs₁_top : IsFirstPosition
              (fun p => T.vertexLabel (cornerVertex T.plane p)) (-(r : ℤ) - (ε : ℤ)) s₁ := by
            refine ⟨by simpa [IncrementTree.vertexLabel_cornerVertex] using hs₁.1,
              fun p hp => ?_⟩
            simpa [IncrementTree.vertexLabel_cornerVertex] using hs₁.2 p hp
          have hs₀'T_top : IsLastPosition
              (fun p => T.vertexLabel (cornerVertex T.plane p)) (2 * T.numNodes)
              (-(r : ℤ) + (ε : ℤ)) s₀' := by
            refine ⟨hs₀'T.1, by simpa [IncrementTree.vertexLabel_cornerVertex] using hs₀'T.2.1,
              fun p hp1 hp2 => ?_⟩
            simpa [IncrementTree.vertexLabel_cornerVertex] using hs₀'T.2.2 p hp1 hp2
          have hs'T_top : IsLastPosition
              (fun p => T.vertexLabel (cornerVertex T.plane p)) (2 * T.numNodes)
              (-(r : ℤ)) s' := by
            refine ⟨hs'T.1, by simpa [IncrementTree.vertexLabel_cornerVertex] using hs'T.2.1,
              fun p hp1 hp2 => ?_⟩
            simpa [IncrementTree.vertexLabel_cornerVertex] using hs'T.2.2 p hp1 hp2
          have hdist := hLab.dist_add_le_or_of_isBarrier hNpos hG hm_le_T hmin_vertex
            hs₀_top hs_top hs₁_top hs₀'T_top hs'T_top hBr_max hBl_max
            (z := cornerVertex T.plane t)
            (by
              refine ⟨t, by simpa [hn] using ht_le, rfl, ?_⟩
              exact hfarBr_t)
            (by
              refine ⟨t, by simpa [hn] using ht_le, rfl, ?_⟩
              exact hfarBl_t)
          have hdist' : IncrementTree.mapDist T t s₀ + ε ≤ IncrementTree.mapDist T t s ∨
              IncrementTree.mapDist T t s₁ + ε ≤ IncrementTree.mapDist T t s + δmax := by
            simpa [IncrementTree.mapDist] using hdist
          have hδmax_le : ((δmax : ℕ) : ℝ) ≤ η := by
            rw [Nat.cast_max]
            exact max_le (hδη j hjM) (hδη j' hj'M)
          rcases hdist' with hfirst | hsecond
          · have hfirstR : (IncrementTree.mapDist T t s₀ : ℝ) + (ε : ℝ) ≤
                (IncrementTree.mapDist T t s : ℝ) := by exact_mod_cast hfirst
            linarith
          · have hsecondR : (IncrementTree.mapDist T t s₁ : ℝ) + (ε : ℝ) ≤
                (IncrementTree.mapDist T t s : ℝ) + ((δmax : ℕ) : ℝ) := by exact_mod_cast hsecond
            linarith

private noncomputable def treeWeightSum (n : ℕ) : ℝ≥0∞ :=
  ∑' T : IncrementTree, if T.numNodes = n then T.weight else 0

private lemma treeWeightSum_pos {n : ℕ} (hn : 1 ≤ n) : 0 < treeWeightSum n := by
  have h := IncrementTree.le_tsum_numNodes_eq n hn
  refine lt_of_lt_of_le ?_ h
  rw [ENNReal.ofReal_pos]
  have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  positivity

private lemma treeWeightSum_ne_zero {n : ℕ} (hn : 1 ≤ n) : treeWeightSum n ≠ 0 :=
  ne_of_gt (treeWeightSum_pos hn)

private lemma treeWeightSum_ne_top {n : ℕ} (hn : 1 ≤ n) : treeWeightSum n ≠ ∞ := by
  apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
  exact IncrementTree.tsum_numNodes_eq_le n hn

private lemma measure_set_le_of_weight_sum_le {n : ℕ} (S : Set IncrementTree) {B : ℝ≥0∞}
    (hn : 1 ≤ n)
    (hsum : (∑' T : IncrementTree, if T.numNodes = n ∧ S T then T.weight else 0) ≤
      B * treeWeightSum n) :
    (uniformLaw (IncrementTreeWithEdges n) : Measure (IncrementTreeWithEdges n))
      {T | S T.1} ≤ B := by
  rw [uniformLaw_set_eq_tsum_div]
  dsimp [treeWeightSum] at hsum
  rw [ENNReal.div_le_iff_le_mul]
  · exact hsum
  · left
    simpa [treeWeightSum] using treeWeightSum_ne_zero hn
  · left
    simpa [treeWeightSum] using treeWeightSum_ne_top hn

private lemma rpow_natCast_eq_exp {L : ℝ} (hL : 0 < L) (j : ℕ) :
    L ^ j = Real.exp (Real.log L * j) := by
  rw [← Real.rpow_natCast L j, Real.rpow_def_of_pos hL]

private lemma L_pow_le_of_floor {L A : ℝ} (hL : 1 < L) (hA1 : 1 ≤ A) {M j : ℕ}
    (hM : M = ⌊Real.log A / Real.log L⌋₊ + 1) (hj : j < M) : L ^ j ≤ A := by
  have hLpos : 0 < L := by linarith
  have hlog : 0 < Real.log L := Real.log_pos hL
  have hApos : 0 < A := by linarith
  let k := Real.log A / Real.log L
  have hk_nonneg : 0 ≤ k := div_nonneg (Real.log_nonneg hA1) hlog.le
  have hj_le_floor : j ≤ ⌊k⌋₊ := by
    change j ≤ ⌊Real.log A / Real.log L⌋₊
    omega
  have hj_le_k : (j : ℝ) ≤ k :=
    le_trans (by exact_mod_cast hj_le_floor) (Nat.floor_le hk_nonneg)
  have hmul : Real.log L * j ≤ Real.log L * k :=
    mul_le_mul_of_nonneg_left hj_le_k hlog.le
  have hk_log : Real.log L * k = Real.log A := by
    dsimp [k]
    field_simp
  have hAexp : A = Real.exp (Real.log L * k) := by
    rw [hk_log, Real.exp_log hApos]
  rw [rpow_natCast_eq_exp hLpos j, hAexp]
  exact Real.exp_le_exp.mpr hmul

private lemma L_pow_gt_of_floor {L A : ℝ} (hL : 1 < L) (hA : 0 < A) {M : ℕ}
    (hM : M = ⌊Real.log A / Real.log L⌋₊ + 1) : A < L ^ M := by
  have hLpos : 0 < L := by linarith
  have hlog : 0 < Real.log L := Real.log_pos hL
  let k := Real.log A / Real.log L
  have hk_lt : k < (M : ℝ) := by
    dsimp [k]
    rw [hM]
    push_cast
    exact Nat.lt_floor_add_one _
  have hmul : Real.log L * k < Real.log L * M :=
    mul_lt_mul_of_pos_left hk_lt hlog
  have hk_log : Real.log L * k = Real.log A := by
    dsimp [k]
    field_simp
  have hAexp : A = Real.exp (Real.log L * k) := by
    rw [hk_log, Real.exp_log hA]
  rw [rpow_natCast_eq_exp hLpos M, hAexp]
  exact Real.exp_lt_exp.mpr hmul

private lemma exp_neg_le_of_pow_gt {L ρ D x A : ℝ} {M : ℕ}
    (hL : 1 < L) (hρ : 0 < ρ) (hD : 0 < D) (hx : 0 < x)
    (hAeq : A = x ^ (1 / 4 : ℝ) / (D * √x)) (hMgt : A < L ^ M) :
    Real.exp (-(ρ * M)) ≤
      D ^ (ρ / Real.log L) * x ^ (ρ / (4 * Real.log L)) := by
  have hLpos : 0 < L := by linarith
  have hlog : 0 < Real.log L := Real.log_pos hL
  have hApos : 0 < A := by rw [hAeq]; positivity
  have hxpow : 0 < x ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hx _
  let q : ℝ := ρ / Real.log L
  have hq : 0 < q := div_pos hρ hlog
  have hpow_le : A ^ q ≤ Real.exp (ρ * M) := by
    have hle : A ^ q ≤ (L ^ M) ^ q := Real.rpow_le_rpow hApos.le hMgt.le hq.le
    have hLM : (L ^ M) ^ q = Real.exp (ρ * M) := by
      rw [rpow_natCast_eq_exp hLpos M, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
      dsimp [q]
      congr 1
      field_simp
    rwa [hLM] at hle
  have hinv : Real.exp (-(ρ * M)) ≤ (A ^ q)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (Real.rpow_pos_of_pos hApos q) hpow_le
  have hAinv : (A ^ q)⁻¹ = (D * x ^ (1 / 4 : ℝ)) ^ q := by
    rw [← Real.inv_rpow hApos.le q]
    congr 1
    rw [hAeq]
    have hmul : x ^ (1 / 2 : ℝ) = x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hx]
      norm_num
    rw [Real.sqrt_eq_rpow, hmul]
    field_simp [ne_of_gt hD, ne_of_gt (Real.rpow_pos_of_pos hx (1 / 4 : ℝ))]
  have hrhs : (D * x ^ (1 / 4 : ℝ)) ^ q =
      D ^ q * x ^ (ρ / (4 * Real.log L)) := by
    rw [Real.mul_rpow hD.le hxpow.le]
    congr 1
    rw [← Real.rpow_mul hx.le]
    dsimp [q]
    congr 1
    field_simp
  calc
    Real.exp (-(ρ * M)) ≤ (A ^ q)⁻¹ := hinv
    _ = (D * x ^ (1 / 4 : ℝ)) ^ q := hAinv
    _ = D ^ (ρ / Real.log L) * x ^ (ρ / (4 * Real.log L)) := hrhs

private lemma distanceScale_pow_four (n : ℕ) (hn : 1 ≤ n) :
    distanceScale n ^ 4 = 9 / (8 * (n : ℝ)) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  unfold distanceScale
  rw [← Real.rpow_natCast ((9 / (8 * (n : ℝ))) ^ (1 / 4 : ℝ)) 4]
  rw [← Real.rpow_mul (by positivity)]
  norm_num

private lemma sqrt_mul_distanceScale_sq_le_two (n : ℕ) (hn : 1 ≤ n) :
    Real.sqrt (n : ℝ) * distanceScale n ^ 2 ≤ 2 := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hσ2 : distanceScale n ^ 2 = Real.sqrt (9 / (8 * (n : ℝ))) := by
    unfold distanceScale
    have h1 : ((9 / (8 * (n : ℝ))) ^ (1 / 4 : ℝ)) ^ 2 =
        (9 / (8 * (n : ℝ))) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [h1, Real.sqrt_eq_rpow]
  rw [hσ2, ← Real.sqrt_mul (le_of_lt hnpos)]
  have hprod : (n : ℝ) * (9 / (8 * (n : ℝ))) = 9 / 8 := by
    field_simp
  rw [hprod]
  have hle : Real.sqrt (9 / 8 : ℝ) ≤ Real.sqrt 4 :=
    Real.sqrt_le_sqrt (by norm_num)
  have h4 : Real.sqrt (4 : ℝ) = 2 := by
    have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 4 by norm_num)
    have hnn := Real.sqrt_nonneg (4 : ℝ)
    nlinarith
  rwa [h4] at hle

private lemma distanceScale_lt_one (n : ℕ) (hn : 2 ≤ n) : distanceScale n < 1 := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  unfold distanceScale
  have hbase : (9 / (8 * (n : ℝ))) < 1 := by
    rw [div_lt_one (by positivity)]
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have h := Real.rpow_lt_rpow (by positivity) hbase (by norm_num : (0 : ℝ) < 1 / 4)
  simpa using h

private lemma eventually_distanceScale_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, distanceScale n ≤ ε := by
  let A : ℝ := 9 / (8 * ε ^ 4)
  have hA_pos : 0 < A := by dsimp [A]; positivity
  obtain ⟨N, hN⟩ := exists_nat_gt A
  refine eventually_atTop.mpr ⟨N + 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnA : A < n := lt_of_lt_of_le hN (by exact_mod_cast (by omega : N ≤ n))
  have hbase_le : 9 / (8 * (n : ℝ)) ≤ ε ^ 4 := by
    have hAeq : A = (9 / 8) / ε ^ 4 := by dsimp [A]; ring
    have hlt : (9 / 8) / ε ^ 4 < (n : ℝ) := by simpa [hAeq] using hnA
    have hmul := mul_lt_mul_of_pos_right hlt (by positivity : (0 : ℝ) < ε ^ 4)
    have hsimp : (9 / 8) / ε ^ 4 * ε ^ 4 = 9 / 8 := by field_simp
    rw [hsimp] at hmul
    have h9 : (9 : ℝ) < 8 * (n : ℝ) * ε ^ 4 := by nlinarith
    have hgoal : 9 / (8 * (n : ℝ)) < ε ^ 4 := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 8 * (n : ℝ))]
      nlinarith
    exact hgoal.le
  calc
    distanceScale n = (distanceScale n ^ 4) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_natCast (distanceScale n) 4,
        ← Real.rpow_mul (by unfold distanceScale; positivity)]
      norm_num
    _ = ((9 / (8 * (n : ℝ)))) ^ (1 / 4 : ℝ) := by rw [distanceScale_pow_four n hn1]
    _ ≤ (ε ^ 4) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hbase_le (by norm_num)
    _ = ε := by
      rw [← Real.rpow_natCast ε 4, ← Real.rpow_mul hε.le]
      norm_num

private lemma one_le_rpow_neg_mul_rpow {x₀ x β : ℝ} (hx₀ : 0 < x₀) (hx : x₀ ≤ x)
    (hβ : 0 ≤ β) : 1 ≤ x₀ ^ (-β) * x ^ β := by
  have hx0 : 0 < x := lt_of_lt_of_le hx₀ hx
  have hdiv : 1 ≤ x / x₀ := (one_le_div hx₀).mpr hx
  have hsplit : x ^ β = x₀ ^ β * (x / x₀) ^ β := by
    rw [← Real.mul_rpow hx₀.le (div_nonneg (le_of_lt hx0) hx₀.le)]
    have hmul : x₀ * (x / x₀) = x := by field_simp
    rw [hmul]
  have hx0pow : x₀ ^ (-β) * x₀ ^ β = 1 := by
    rw [← Real.rpow_add hx₀, neg_add_cancel, Real.rpow_zero]
  calc
    (1 : ℝ) = x₀ ^ (-β) * x₀ ^ β := hx0pow.symm
    _ ≤ x₀ ^ (-β) * (x₀ ^ β * (x / x₀) ^ β) := by
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hx₀.le (-β))
      simpa using mul_le_mul_of_nonneg_left (Real.one_le_rpow hdiv hβ)
        (Real.rpow_nonneg hx₀.le β)
    _ = x₀ ^ (-β) * x ^ β := by rw [← hsplit]

private lemma small_x_inequalities {a u x : ℝ} (ha_pos : 0 < a) (ha_le_u : a ≤ u / 2)
    (ha_le_D : a ≤ 1 / 23) (ha_le_c : a ≤ 1 / 160) (hx0 : 0 < x) (hxle : x ≤ a ^ 4) :
    x ^ (1 / 4 : ℝ) ≤ u / 2 ∧ x ^ (1 / 4 : ℝ) ≤ 1 / 23 ∧
      x ^ (1 / 4 : ℝ) ≤ 1 / 160 ∧ √x ≤ 1 / 160 ∧ √x ≤ x ^ (1 / 4 : ℝ) ∧
      23 * √x ≤ x ^ (1 / 4 : ℝ) ∧ x ≤ √x / 160 := by
  have ha_nonneg : 0 ≤ a := le_of_lt ha_pos
  have ha_le_one : a ≤ 1 := by linarith
  have hpow_le : x ^ (1 / 4 : ℝ) ≤ a := by
    have h := Real.rpow_le_rpow (le_of_lt hx0) hxle (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have ha4 : (a ^ 4 : ℝ) ^ (1 / 4 : ℝ) = a := by
      rw [← Real.rpow_natCast a 4, ← Real.rpow_mul ha_nonneg]
      norm_num
    rwa [ha4] at h
  have hsqrt_le : √x ≤ a ^ 2 := by
    have h := Real.sqrt_le_sqrt hxle
    have ha4 : Real.sqrt (a ^ 4 : ℝ) = a ^ 2 := by
      rw [show (a ^ 4 : ℝ) = (a ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg a)]
    rwa [ha4] at h
  have ha2_le_a : a ^ 2 ≤ a := by nlinarith
  have hsqrt_le_a : √x ≤ a := le_trans hsqrt_le ha2_le_a
  have hsqrt_le_c : √x ≤ 1 / 160 := le_trans hsqrt_le_a ha_le_c
  have hy_nonneg : 0 ≤ x ^ (1 / 4 : ℝ) := Real.rpow_nonneg (le_of_lt hx0) _
  have hy_le_one : x ^ (1 / 4 : ℝ) ≤ 1 := le_trans hpow_le ha_le_one
  have hy2 : √x = (x ^ (1 / 4 : ℝ)) ^ 2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (x ^ (1 / 4 : ℝ)) 2,
      ← Real.rpow_mul (le_of_lt hx0)]
    norm_num
  have hsqrt_le_y : √x ≤ x ^ (1 / 4 : ℝ) := by
    rw [hy2]
    nlinarith [hy_nonneg, hy_le_one]
  have h23sqrt : 23 * √x ≤ x ^ (1 / 4 : ℝ) := by
    rw [hy2]
    nlinarith [hy_nonneg, hpow_le, ha_le_D]
  have hx_le_sqrt : x ≤ √x / 160 := by
    have hx_eq : x = √x * √x := by rw [Real.mul_self_sqrt (le_of_lt hx0)]
    have hsnn := Real.sqrt_nonneg x
    nlinarith
  exact ⟨le_trans hpow_le ha_le_u, le_trans hpow_le ha_le_D, le_trans hpow_le ha_le_c,
    hsqrt_le_c, hsqrt_le_y, h23sqrt, hx_le_sqrt⟩

private lemma rpow_le_rpow_of_le_one {x α β : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1)
    (hβα : β ≤ α) : x ^ α ≤ x ^ β := by
  rw [Real.rpow_def_of_pos hx0, Real.rpow_def_of_pos hx0]
  apply Real.exp_le_exp.mpr
  have hlog : Real.log x ≤ 0 := Real.log_nonpos hx0.le hx1
  nlinarith

private lemma div_treeWeightSum_le {n : ℕ} (hn : 1 ≤ n) {x : ℝ≥0∞} {A : ℝ} (hA0 : 0 ≤ A)
    (hx : x ≤ ENNReal.ofReal A) :
    x / treeWeightSum n ≤ ENNReal.ofReal (A * (8 * (n : ℝ) ^ (3 / 2 : ℝ))) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hpowpos : 0 < (n : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hnpos _
  have hWlow := IncrementTree.le_tsum_numNodes_eq n hn
  have hWne : treeWeightSum n ≠ 0 := treeWeightSum_ne_zero hn
  have hWtop : treeWeightSum n ≠ ∞ := treeWeightSum_ne_top hn
  rw [ENNReal.div_le_iff_le_mul]
  · have hmul_ge : 1 ≤ ENNReal.ofReal (8 * (n : ℝ) ^ (3 / 2 : ℝ)) * treeWeightSum n := by
      have h := mul_le_mul_of_nonneg_left (by simpa [treeWeightSum] using hWlow)
        (by positivity : (0 : ℝ≥0∞) ≤ ENNReal.ofReal (8 * (n : ℝ) ^ (3 / 2 : ℝ)))
      have hprod : (8 * (n : ℝ) ^ (3 / 2 : ℝ)) *
          (((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ * 8⁻¹) = 1 := by
        field_simp
      have hof : ENNReal.ofReal (8 * (n : ℝ) ^ (3 / 2 : ℝ)) *
          ENNReal.ofReal (((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ * 8⁻¹) = 1 := by
        rw [← ENNReal.ofReal_mul (by positivity), hprod, ENNReal.ofReal_one]
      rw [hof] at h
      exact h
    calc
      x ≤ ENNReal.ofReal A := hx
      _ = ENNReal.ofReal A * 1 := (mul_one _).symm
      _ ≤ ENNReal.ofReal A * (ENNReal.ofReal (8 * (n : ℝ) ^ (3 / 2 : ℝ)) *
            treeWeightSum n) := mul_le_mul_of_nonneg_left hmul_ge (by positivity)
      _ = (ENNReal.ofReal A * ENNReal.ofReal (8 * (n : ℝ) ^ (3 / 2 : ℝ))) *
            treeWeightSum n := by rw [mul_assoc]
      _ = ENNReal.ofReal (A * (8 * (n : ℝ) ^ (3 / 2 : ℝ))) * treeWeightSum n := by
          rw [← ENNReal.ofReal_mul hA0]
  · left; exact hWne
  · left; exact hWtop

private lemma measure_set_le_of_real_weight_bound {n : ℕ} (S : Set IncrementTree) {A B : ℝ}
    (hn : 1 ≤ n) (hA0 : 0 ≤ A) (hB : A * (8 * (n : ℝ) ^ (3 / 2 : ℝ)) ≤ B)
    (hsum : (∑' T : IncrementTree, if T.numNodes = n ∧ S T then T.weight else 0) ≤
      ENNReal.ofReal A) :
    (uniformLaw (IncrementTreeWithEdges n) : Measure (IncrementTreeWithEdges n))
      {T | S T.1} ≤ ENNReal.ofReal B := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hpowpos : 0 < (n : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hnpos _
  have hWlow := IncrementTree.le_tsum_numNodes_eq n hn
  have hWne : treeWeightSum n ≠ 0 := treeWeightSum_ne_zero hn
  have hWtop : treeWeightSum n ≠ ∞ := treeWeightSum_ne_top hn
  have hmul_ge : 1 ≤ ENNReal.ofReal (8 * (n : ℝ) ^ (3 / 2 : ℝ)) * treeWeightSum n := by
    have h := mul_le_mul_of_nonneg_left (by simpa [treeWeightSum] using hWlow)
      (by positivity : (0 : ℝ≥0∞) ≤ ENNReal.ofReal (8 * (n : ℝ) ^ (3 / 2 : ℝ)))
    have hprod : (8 * (n : ℝ) ^ (3 / 2 : ℝ)) *
        (((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ * 8⁻¹) = 1 := by
      field_simp
    have hof : ENNReal.ofReal (8 * (n : ℝ) ^ (3 / 2 : ℝ)) *
        ENNReal.ofReal (((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ * 8⁻¹) = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity), hprod, ENNReal.ofReal_one]
    rw [hof] at h
    exact h
  have hsumB : (∑' T : IncrementTree, if T.numNodes = n ∧ S T then T.weight else 0) ≤
      ENNReal.ofReal B * treeWeightSum n := by
    calc
      (∑' T : IncrementTree, if T.numNodes = n ∧ S T then T.weight else 0) ≤
          ENNReal.ofReal A := hsum
      _ = ENNReal.ofReal A * 1 := (mul_one _).symm
      _ ≤ ENNReal.ofReal A * (ENNReal.ofReal (8 * (n : ℝ) ^ (3 / 2 : ℝ)) *
            treeWeightSum n) := mul_le_mul_of_nonneg_left hmul_ge (by positivity)
      _ = ENNReal.ofReal (A * (8 * (n : ℝ) ^ (3 / 2 : ℝ))) * treeWeightSum n := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hA0]
      _ ≤ ENNReal.ofReal B * treeWeightSum n :=
          mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hB) (by positivity)
  exact measure_set_le_of_weight_sum_le S hn hsumB

private def slowRisePred (r ε N₀ H : ℕ) (T : IncrementTree) : Prop :=
  IncrementTree.RiseAfterHit H ε (T.contourLabels ((r - ε : ℕ) : ℤ)) ∧
    ∃ y ∈ (T.contourLabels ((r - ε : ℕ) : ℤ)).take (N₀ + 1), y ≤ -(ε : ℤ)

-- The estimate for slow trees combines many explicit constants and bounds.
set_option maxHeartbeats 400000 in
private theorem exists_eventually_uniformLaw_slowTrees_le_aux
    (hweight : ∀ {q d w : ℝ} (_hq : 0 < q) (_hd : 20 * q ≤ d) (_hw : 0 < w),
      ∃ g : ℝ, 0 < g ∧ ∀ δ : ℝ, 0 < δ → ∀ᶠ R in atTop,
        ENNReal.ofReal (g / R ^ 2) ≤
          ∑' J : IncrementTree, {J | ∃ μ : ℕ,
              IsDepth (cornerVertex J.plane) J.vertexLabel μ ∧
              |(μ : ℝ) - d * R| ≤ w * R ∧
              IsRightTraversal (cornerVertex J.plane) (2 * J.numNodes) J.vertexLabel μ
                ⌈q * R⌉₊ ⌊3 * q * R⌋₊ ⌈δ * R⌉₊ ∧
              IsLeftTraversal (cornerVertex J.plane) (2 * J.numNodes) J.vertexLabel μ
                ⌈q * R⌉₊ ⌊3 * q * R⌋₊ ⌈δ * R⌉₊}.indicator IncrementTree.weight J) :
    ∃ β : ℝ, 0 < β ∧ β < 1 ∧ ∀ u κ : ℝ, 0 < u → 0 < κ → κ < 1 →
        ∃ C : ℝ, 0 < C ∧ ∀ x η : ℝ, 0 < x → x ≤ 1 → 0 < η →
          ∀ᶠ n in atTop, ∀ r ε : ℕ, u ≤ r * distanceScale n → 1 ≤ ε → ε ≤ r →
            ε * distanceScale n ≤ x →
            (uniformLaw (IncrementTreeWithEdges n) :
                Measure (IncrementTreeWithEdges n))
              (slowTrees n r ε ⌈x ^ (1 / 4 : ℝ) / distanceScale n⌉₊ κ
                (η / distanceScale n)) ≤ ENNReal.ofReal (C * x ^ β) := by
  classical
  have hq : (0 : ℝ) < 1 := by norm_num
  have hd : 20 * 1 ≤ (20 : ℝ) := by norm_num
  have hw : (0 : ℝ) < 1 / 20 := by norm_num
  obtain ⟨g, hg, hG⟩ := hweight hq hd hw
  have hc : (0 : ℝ) < 1 / 20 := by norm_num
  obtain ⟨ρ, hρ, L₀, hL₀, hNoGood⟩ :=
    IncrementTree.exists_tsum_noGoodScale_le slowBlockParam hc hg
  obtain ⟨β₀, hβ₀, C₀, hC₀, hRise⟩ :=
    IncrementTree.exists_tsum_riseAfterHit_numNodes_le
  let L : ℝ := max L₀ 2
  have hL_ge_L0 : L₀ ≤ L := le_max_left _ _
  have hL0one : 1 ≤ L := le_trans hL₀ hL_ge_L0
  have hL2 : 2 ≤ L := le_max_right _ _
  have hLgt1 : 1 < L := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) hL2
  have hlogL : 0 < Real.log L := Real.log_pos hLgt1
  obtain ⟨R₀, hNoGoodL⟩ := hNoGood L hL_ge_L0
  let α₁ : ℝ := ρ / (4 * Real.log L)
  have hα₁pos : 0 < α₁ := by dsimp [α₁]; positivity
  let β : ℝ := min (min α₁ (1 / 2)) (β₀ / 2)
  have hβpos : 0 < β := by
    dsimp [β]
    exact lt_min (lt_min hα₁pos (by norm_num)) (by positivity)
  have hβlt : β < 1 := by
    dsimp [β]
    have h1 : min α₁ (1 / 2) ≤ 1 / 2 := min_le_right _ _
    have h2 : β ≤ min α₁ (1 / 2) := min_le_left _ _
    linarith
  have hβ_le_α₁ : β ≤ α₁ := le_trans (min_le_left _ _) (min_le_left _ _)
  have hβ_le_half : β ≤ 1 / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hβ_le_halfβ₀ : β ≤ β₀ / 2 := min_le_right _ _
  refine ⟨β, hβpos, hβlt, ?_⟩
  intro u κ hu hκ0 hκ1
  let a : ℝ := min (min (u / 2) (1 / 23)) (1 / 160)
  have ha_pos : 0 < a := by
    dsimp [a]
    exact lt_min (lt_min (by linarith) (by norm_num)) (by norm_num)
  have ha_le_u : a ≤ u / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
  have ha_le_D : a ≤ 1 / 23 := le_trans (min_le_left _ _) (min_le_right _ _)
  have ha_le_c : a ≤ 1 / 160 := min_le_right _ _
  let x₀ : ℝ := a ^ 4
  have hx₀pos : 0 < x₀ := by dsimp [x₀]; positivity
  have hx₀le1 : x₀ ≤ 1 := by
    have ha1 : a ≤ 1 := by linarith
    have ha2 : a ^ 2 ≤ 1 := by nlinarith
    dsimp [x₀]
    rw [show a ^ 4 = (a ^ 2) ^ 2 by ring]
    nlinarith [sq_nonneg (a ^ 2)]
  obtain ⟨C_NG, hC_NGpos, hNG⟩ := hNoGoodL κ hκ0 hκ1
  let Cexp : ℝ := (23 : ℝ) ^ (ρ / Real.log L)
  have hCexppos : 0 < Cexp := Real.rpow_pos_of_pos (by norm_num) _
  let CA : ℝ := C_NG * (2 * Cexp / u ^ 2 + 4 / u ^ 2)
  let CB0 : ℝ := C₀ * (2 / 21 : ℝ) ^ β₀ * (2 / κ)
  have hCB0pos : 0 < CB0 := by
    dsimp [CB0]
    have hpowpos : 0 < (2 / 21 : ℝ) ^ β₀ := Real.rpow_pos_of_pos (by norm_num) _
    positivity
  let CB : ℝ := 16 * CB0 / u ^ 2
  have hCBpos : 0 < CB := by dsimp [CB]; positivity
  let Csmall : ℝ := 2 * CA + 2 * CB
  have hCApos : 0 < CA := by
    dsimp [CA]
    have hu2 : 0 < u ^ 2 := by positivity
    positivity
  have hCsmallpos : 0 < Csmall := by dsimp [Csmall]; positivity
  let C : ℝ := max (x₀ ^ (-β)) Csmall
  have hCpos : 0 < C := lt_of_lt_of_le (Real.rpow_pos_of_pos hx₀pos _) (le_max_left _ _)
  refine ⟨C, hCpos, ?_⟩
  intro x η hxpos hxle1 hηpos
  by_cases hxsmall : x ≤ x₀
  · -- small distances
    obtain ⟨hxq_u, hxq_D, hxq_c, hsqrt_c, hsqrt_xq, h23sqrt, hx_sqrtdiv⟩ :=
      small_x_inequalities ha_pos ha_le_u ha_le_D ha_le_c hxpos hxsmall
    have hGδ : ∀ᶠ R : ℝ in atTop, ENNReal.ofReal (g / R ^ 2) ≤
        ∑' J : IncrementTree, (goodTrees R (η / 2)).indicator IncrementTree.weight J :=
      hG (η / 2) (by linarith)
    obtain ⟨Rthr, hRthr⟩ := Filter.eventually_atTop.mp hGδ
    let Rneed : ℝ := max (max Rthr R₀) 1
    have hRneed_pos : 0 < Rneed := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hRneed_Rthr : Rthr ≤ Rneed := le_trans (le_max_left _ _) (le_max_left _ _)
    have hRneed_R0 : R₀ ≤ Rneed := le_trans (le_max_right _ _) (le_max_left _ _)
    have hσu : ∀ᶠ n : ℕ in atTop, distanceScale n ≤ u / 4 :=
      eventually_distanceScale_le (by linarith)
    have hση : ∀ᶠ n : ℕ in atTop, distanceScale n ≤ η / 2 :=
      eventually_distanceScale_le (by linarith)
    have hσsqrt : ∀ᶠ n : ℕ in atTop, distanceScale n ≤ √x / 160 :=
      eventually_distanceScale_le (by positivity)
    have hσxq : ∀ᶠ n : ℕ in atTop, distanceScale n ≤ x ^ (1 / 4 : ℝ) / 160 :=
      eventually_distanceScale_le (by positivity)
    have hσR : ∀ᶠ n : ℕ in atTop, distanceScale n ≤ √x / Rneed :=
      eventually_distanceScale_le (div_pos (Real.sqrt_pos_of_pos hxpos) hRneed_pos)
    have hevn : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ 4 ≤ κ * (n : ℝ) := by
      let Nκ : ℕ := ⌈4 / κ⌉₊
      refine eventually_atTop.mpr ⟨max 1 Nκ, fun n hn => ?_⟩
      refine ⟨by omega, ?_⟩
      have hNκle : Nκ ≤ n := le_trans (le_max_right _ _) hn
      have hle : 4 / κ ≤ (n : ℝ) :=
        le_trans (Nat.le_ceil (4 / κ)) (by exact_mod_cast hNκle)
      simpa [mul_comm] using (div_le_iff₀ hκ0).mp hle
    filter_upwards [hσu, hση, hσsqrt, hσxq, hσR, hevn] with
      n hσu_le hση_le hσsqrt_le hσxq_le hσR_le hn_ge
    intro r ε hr hε1 hεr hεx
    have hn1 : 1 ≤ n := hn_ge.1
    have hκn : 4 ≤ κ * (n : ℝ) := hn_ge.2
    have hnposR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hσpos : 0 < distanceScale n := by
      unfold distanceScale
      exact Real.rpow_pos_of_pos (by positivity) _
    let b : ℕ := ⌈x ^ (1 / 4 : ℝ) / distanceScale n⌉₊
    let δc : ℝ := η / 2
    let R : ℕ → ℝ := fun j => L ^ j * √x / distanceScale n
    have hR0eq : R 0 = √x / distanceScale n := by dsimp [R]; ring
    have hR0pos : 0 < R 0 := by rw [hR0eq]; exact div_pos (Real.sqrt_pos_of_pos hxpos) hσpos
    have hRstep : ∀ j, R (j + 1) = L * R j := by
      intro j; dsimp [R]; rw [pow_succ]; ring
    have hRpos : ∀ j, 0 < R j := (R_pos_and_ge hL0one hRstep hR0pos).1
    have hRge : ∀ j, R 0 ≤ R j := (R_pos_and_ge hL0one hRstep hR0pos).2
    have hRneed_le_R0 : Rneed ≤ R 0 := by
      rw [hR0eq]
      apply (le_div_iff₀ hσpos).mpr
      simpa [mul_comm] using (le_div_iff₀ hRneed_pos).mp hσR_le
    have hR0_ge_R0 : R₀ ≤ R 0 := le_trans hRneed_R0 hRneed_le_R0
    have hR0_ge_Rthr : Rthr ≤ R 0 := le_trans hRneed_Rthr hRneed_le_R0
    have hb_pos : 0 < b := by
      have hpos : 0 < x ^ (1 / 4 : ℝ) / distanceScale n :=
        div_pos (Real.rpow_pos_of_pos hxpos _) hσpos
      exact Nat.pos_of_ne_zero (by
        intro hb0
        have := Nat.ceil_eq_zero.mp hb0
        linarith)
    have hb1 : 1 ≤ b := Nat.succ_le_of_lt hb_pos
    have hrpos : 0 < (r : ℝ) := lt_of_lt_of_le (div_pos hu hσpos) ((div_le_iff₀ hσpos).mpr hr)
    have hb_le_r : b ≤ r := by
      have hceil := Nat.ceil_lt_add_one
        (show 0 ≤ x ^ (1 / 4 : ℝ) / distanceScale n by positivity)
      have hbσ_lt : (b : ℝ) * distanceScale n < x ^ (1 / 4 : ℝ) + distanceScale n := by
        have h := mul_lt_mul_of_pos_right hceil hσpos
        rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hσpos), one_mul] at h
        exact h
      have hxq_add : x ^ (1 / 4 : ℝ) + distanceScale n ≤ u := by linarith
      have hrσ : u ≤ (r : ℝ) * distanceScale n := hr
      have : (b : ℝ) * distanceScale n < (r : ℝ) * distanceScale n :=
        lt_of_lt_of_le hbσ_lt (le_trans hxq_add hrσ)
      have hb_lt_rR : (b : ℝ) < (r : ℝ) := by
        by_contra hnot
        have hrle : (r : ℝ) ≤ (b : ℝ) := le_of_not_gt hnot
        have hmul := mul_le_mul_of_nonneg_right hrle (le_of_lt hσpos)
        linarith
      exact_mod_cast le_of_lt hb_lt_rR
    let Ascale : ℝ := x ^ (1 / 4 : ℝ) / (23 * √x)
    have hAscale_pos : 0 < Ascale := by dsimp [Ascale]; positivity
    have hA1 : 1 ≤ Ascale := by
      dsimp [Ascale]
      rw [one_le_div (by positivity : 0 < 23 * √x)]
      exact h23sqrt
    let M : ℕ := ⌊Real.log Ascale / Real.log L⌋₊ + 1
    have hMpos : 0 < M := by dsimp [M]; omega
    have hM_Dpow : ∀ j < M, 23 * L ^ j * √x ≤ x ^ (1 / 4 : ℝ) := by
      intro j hj
      have hpow := L_pow_le_of_floor hLgt1 hA1 rfl hj
      dsimp [Ascale] at hpow
      have hmul := mul_le_mul_of_nonneg_left hpow (by positivity : (0 : ℝ) ≤ 23 * √x)
      have hcancel : 23 * √x * (x ^ (1 / 4 : ℝ) / (23 * √x)) = x ^ (1 / 4 : ℝ) := by
        have hsqrtne : √x ≠ 0 := ne_of_gt (Real.sqrt_pos_of_pos hxpos)
        field_simp [hsqrtne]
      rw [hcancel] at hmul
      simpa [mul_assoc, mul_comm, mul_left_comm] using hmul
    have hMbound : ∀ j < M, slowBlockParam.D * R j ≤ (b : ℝ) := by
      intro j hj
      have hpow := hM_Dpow j hj
      have hdiv : (23 * L ^ j * √x) / distanceScale n ≤
          x ^ (1 / 4 : ℝ) / distanceScale n :=
        div_le_div_of_nonneg_right hpow hσpos.le
      have hR_eq : slowBlockParam.D * R j = (23 * L ^ j * √x) / distanceScale n := by
        dsimp [R, slowBlockParam]; ring
      have hleceil : x ^ (1 / 4 : ℝ) / distanceScale n ≤ (b : ℝ) := Nat.le_ceil _
      rw [hR_eq]
      exact le_trans hdiv hleceil
    have hMceil : ∀ j < M, ⌈slowBlockParam.D * R j⌉₊ ≤ b := by
      intro j hj
      exact Nat.ceil_le.mpr (hMbound j hj)
    have hexpM : Real.exp (-(ρ * M)) ≤ Cexp * x ^ (ρ / (4 * Real.log L)) := by
      have hMgt := L_pow_gt_of_floor hLgt1 hAscale_pos rfl
      have h := exp_neg_le_of_pow_gt hLgt1 hρ (by norm_num : (0 : ℝ) < 23) hxpos rfl hMgt
      dsimp [Cexp]
      exact h
    have hsqrt_sigma := sqrt_mul_distanceScale_sq_le_two n hn1
    have hsqrt_div_r2 : √(n : ℝ) / (r : ℝ) ^ 2 ≤ 2 / u ^ 2 := by
      have hu_le_rσ : u ≤ (r : ℝ) * distanceScale n := hr
      have hu2_le : u ^ 2 ≤ (r : ℝ) ^ 2 * (distanceScale n) ^ 2 := by
        have h := pow_le_pow_left₀ (le_of_lt hu) hu_le_rσ 2
        simpa [mul_pow] using h
      have htarget : √(n : ℝ) * u ^ 2 ≤ 2 * (r : ℝ) ^ 2 := by
        calc
          √(n : ℝ) * u ^ 2 ≤ √(n : ℝ) * ((r : ℝ) ^ 2 * (distanceScale n) ^ 2) :=
            mul_le_mul_of_nonneg_left hu2_le (Real.sqrt_nonneg _)
          _ = (r : ℝ) ^ 2 * (√(n : ℝ) * (distanceScale n) ^ 2) := by ring
          _ ≤ (r : ℝ) ^ 2 * 2 := mul_le_mul_of_nonneg_left hsqrt_sigma (sq_nonneg _)
          _ = 2 * (r : ℝ) ^ 2 := by ring
      have hr2pos : 0 < (r : ℝ) ^ 2 := by positivity
      have hu2pos : 0 < u ^ 2 := by positivity
      rw [div_le_div_iff₀ hr2pos hu2pos]
      exact htarget
    have hb_div_r : (b : ℝ) / (r : ℝ) ≤ 2 * x ^ (1 / 4 : ℝ) / u := by
      have hσ_le_xq : distanceScale n ≤ x ^ (1 / 4 : ℝ) := by
        have hxqpos := Real.rpow_pos_of_pos hxpos (1 / 4 : ℝ)
        have hle : x ^ (1 / 4 : ℝ) / 160 ≤ x ^ (1 / 4 : ℝ) := by
          rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 160)]
          linarith
        exact le_trans hσxq_le hle
      have hb_le_two : (b : ℝ) ≤ 2 * x ^ (1 / 4 : ℝ) / distanceScale n := by
        have hceil := Nat.ceil_lt_add_one
          (show 0 ≤ x ^ (1 / 4 : ℝ) / distanceScale n by positivity)
        have hratio_ge : 1 ≤ x ^ (1 / 4 : ℝ) / distanceScale n := by
          rw [one_le_div hσpos]
          exact hσ_le_xq
        have hb_lt : (b : ℝ) < x ^ (1 / 4 : ℝ) / distanceScale n + 1 := by
          dsimp [b]
          exact hceil
        have htwo : 2 * x ^ (1 / 4 : ℝ) / distanceScale n =
            x ^ (1 / 4 : ℝ) / distanceScale n + x ^ (1 / 4 : ℝ) / distanceScale n := by ring
        linarith [hb_lt, hratio_ge]
      have h1 : (b : ℝ) * distanceScale n ≤ 2 * x ^ (1 / 4 : ℝ) :=
        (le_div_iff₀ hσpos).mp hb_le_two
      have h2 : (b : ℝ) * u ≤ (2 * x ^ (1 / 4 : ℝ)) * (r : ℝ) := by
        have hbnonneg : 0 ≤ (b : ℝ) := Nat.cast_nonneg b
        have hrσ : u ≤ (r : ℝ) * distanceScale n := hr
        have := mul_le_mul_of_nonneg_left hrσ hbnonneg
        -- b*u ≤ b*r*σ = r*(b*σ) ≤ r*(2*x^1/4)
        have h3 : (b : ℝ) * ((r : ℝ) * distanceScale n) =
            (r : ℝ) * ((b : ℝ) * distanceScale n) := by ring
        rw [h3] at this
        have h4 : (r : ℝ) * ((b : ℝ) * distanceScale n) ≤
            (r : ℝ) * (2 * x ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (le_of_lt hrpos)
        have h5 : (r : ℝ) * (2 * x ^ (1 / 4 : ℝ)) = (2 * x ^ (1 / 4 : ℝ)) * (r : ℝ) := by ring
        exact le_trans this (le_trans h4 (le_of_eq h5))
      rw [div_le_div_iff₀ hrpos hu]
      exact h2
    have hb_div_r_sq : ((b : ℝ) / (r : ℝ)) ^ 2 ≤ 4 * x ^ (1 / 2 : ℝ) / u ^ 2 := by
      have hsq := pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg b) (le_of_lt hrpos)) hb_div_r 2
      have hxq2 : (x ^ (1 / 4 : ℝ)) ^ 2 = x ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast (x ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul (le_of_lt hxpos)]
        norm_num
      have hsq' : (2 * x ^ (1 / 4 : ℝ) / u) ^ 2 = 4 * x ^ (1 / 2 : ℝ) / u ^ 2 := by
        rw [div_pow, mul_pow, hxq2]
        ring
      rwa [hsq'] at hsq
    have hA_real :
        √(n : ℝ) / (r : ℝ) ^ 2 * Real.exp (-(ρ * M)) + (b : ℝ) ^ 2 / (r : ℝ) ^ 2 ≤
          (2 * Cexp / u ^ 2 + 4 / u ^ 2) * x ^ β := by
      have hxαβ := rpow_le_rpow_of_le_one hxpos hxle1 hβ_le_α₁
      have hxhalfβ := rpow_le_rpow_of_le_one hxpos hxle1 hβ_le_half
      have hterm1 : √(n : ℝ) / (r : ℝ) ^ 2 * Real.exp (-(ρ * M)) ≤
          (2 * Cexp / u ^ 2) * x ^ β := by
        have hmul := mul_le_mul hsqrt_div_r2 hexpM (Real.exp_pos _).le
          (by positivity : (0 : ℝ) ≤ 2 / u ^ 2)
        calc
          √(n : ℝ) / (r : ℝ) ^ 2 * Real.exp (-(ρ * M)) ≤
              (2 / u ^ 2) * (Cexp * x ^ (ρ / (4 * Real.log L))) := hmul
          _ = (2 * Cexp / u ^ 2) * x ^ α₁ := by dsimp [α₁]; ring
          _ ≤ (2 * Cexp / u ^ 2) * x ^ β :=
            mul_le_mul_of_nonneg_left hxαβ (by positivity)
      have hterm2 : (b : ℝ) ^ 2 / (r : ℝ) ^ 2 ≤ (4 / u ^ 2) * x ^ β := by
        have hb_r_sq_eq : (b : ℝ) ^ 2 / (r : ℝ) ^ 2 = ((b : ℝ) / (r : ℝ)) ^ 2 := by
          rw [div_pow]
        rw [hb_r_sq_eq]
        calc
          ((b : ℝ) / (r : ℝ)) ^ 2 ≤ 4 * x ^ (1 / 2 : ℝ) / u ^ 2 := hb_div_r_sq
          _ = (4 / u ^ 2) * x ^ (1 / 2 : ℝ) := by ring
          _ ≤ (4 / u ^ 2) * x ^ β :=
            mul_le_mul_of_nonneg_left hxhalfβ (by positivity)
      calc
        √(n : ℝ) / (r : ℝ) ^ 2 * Real.exp (-(ρ * M)) + (b : ℝ) ^ 2 / (r : ℝ) ^ 2 ≤
            (2 * Cexp / u ^ 2) * x ^ β + (4 / u ^ 2) * x ^ β := add_le_add hterm1 hterm2
        _ = (2 * Cexp / u ^ 2 + 4 / u ^ 2) * x ^ β := by ring
    -- weighted sum bounds for the two no-good-scale events
    let N₀ : ℕ := ⌊(1 - κ) * (2 * (n : ℝ))⌋₊
    let H : ℕ := ⌈slowBlockParam.K * R 0 - (ε : ℝ)⌉₊
    let Gright : ℕ → Set IncrementTree := fun j => goodTrees (R j) δc
    let Gleft : ℕ → Set IncrementTree := fun j => goodTreesLeft (R j) δc
    have hwG_right : ∀ j < M, ENNReal.ofReal (g / (R j) ^ 2) ≤
        ∑' T : IncrementTree, if T ∈ Gright j then T.weight else 0 := by
      intro j hj
      have hleR : Rthr ≤ R j := le_trans hR0_ge_Rthr (hRge j)
      have h := hRthr (R j) hleR
      simpa [Gright, Set.indicator] using h
    have hwG_left : ∀ j < M, ENNReal.ofReal (g / (R j) ^ 2) ≤
        ∑' T : IncrementTree, if T ∈ Gleft j then T.weight else 0 := by
      intro j hj
      have h := hwG_right j hj
      have hmirror : (∑' T : IncrementTree, if T ∈ Gleft j then T.weight else 0) =
          ∑' T : IncrementTree, if T ∈ Gright j then T.weight else 0 := by
        dsimp [Gleft, Gright, goodTreesLeft]
        exact tsum_weight_preimage_mirror (goodTrees (R j) δc)
      rwa [hmirror]
    have hshallow_right : ∀ j < M, ∀ T ∈ Gright j,
        ¬ SpineChain.Shallow (1 / 20 * R j) T := by
      intro j _ T hT
      exact goodTrees_not_shallow (hRpos j) hT
    have hshallow_left : ∀ j < M, ∀ T ∈ Gleft j,
        ¬ SpineChain.Shallow (1 / 20 * R j) T := by
      intro j _ T hT
      exact goodTreesLeft_not_shallow (hRpos j) hT
    have hsumA_R : (∑' T : IncrementTree, if T.numNodes = n ∧
        IncrementTree.NoGoodScale slowBlockParam (1 / 20) R Gright M b r ((1 - κ) * (2 * n)) T
        then T.weight else 0) ≤
        ENNReal.ofReal (C_NG * (√(n : ℝ) / (r : ℝ) ^ 2 * Real.exp (-(ρ * M)) +
          (b : ℝ) ^ 2 / (r : ℝ) ^ 2)) * treeWeightSum n :=
      hNG n M b r R Gright hκn hb1 hb_le_r hR0_ge_R0 hRstep hMceil hshallow_right hwG_right
    have hsumA_L : (∑' T : IncrementTree, if T.numNodes = n ∧
        IncrementTree.NoGoodScale slowBlockParam (1 / 20) R Gleft M b r ((1 - κ) * (2 * n)) T
        then T.weight else 0) ≤
        ENNReal.ofReal (C_NG * (√(n : ℝ) / (r : ℝ) ^ 2 * Real.exp (-(ρ * M)) +
          (b : ℝ) ^ 2 / (r : ℝ) ^ 2)) * treeWeightSum n :=
      hNG n M b r R Gleft hκn hb1 hb_le_r hR0_ge_R0 hRstep hMceil hshallow_left hwG_left
    have hAprod_le : C_NG * (√(n : ℝ) / (r : ℝ) ^ 2 * Real.exp (-(ρ * M)) +
        (b : ℝ) ^ 2 / (r : ℝ) ^ 2) ≤ CA * x ^ β := by
      have h := mul_le_mul_of_nonneg_left hA_real hC_NGpos.le
      dsimp [CA]
      calc
        C_NG * (√(n : ℝ) / (r : ℝ) ^ 2 * Real.exp (-(ρ * M)) +
            (b : ℝ) ^ 2 / (r : ℝ) ^ 2) ≤
            C_NG * ((2 * Cexp / u ^ 2 + 4 / u ^ 2) * x ^ β) := h
        _ = C_NG * (2 * Cexp / u ^ 2 + 4 / u ^ 2) * x ^ β := by ring
    let Aright : Set (IncrementTreeWithEdges n) := {T |
      IncrementTree.NoGoodScale slowBlockParam (1 / 20) R Gright M b r ((1 - κ) * (2 * n)) T.1}
    let AleftPre : Set (IncrementTreeWithEdges n) := {T |
      IncrementTree.NoGoodScale slowBlockParam (1 / 20) R Gleft M b r ((1 - κ) * (2 * n)) T.1}
    let Aleft : Set (IncrementTreeWithEdges n) := {T |
      IncrementTree.NoGoodScale slowBlockParam (1 / 20) R Gleft M b r
        ((1 - κ) * (2 * n)) T.1.mirror}
    have hAr : (uniformLaw (IncrementTreeWithEdges n) : Measure (IncrementTreeWithEdges n))
        Aright ≤ ENNReal.ofReal (CA * x ^ β) := by
      have h := measure_set_le_of_weight_sum_le (n := n)
        (S := fun T => IncrementTree.NoGoodScale slowBlockParam (1 / 20) R Gright M b r
          ((1 - κ) * (2 * n)) T) hn1 hsumA_R
      calc
        (uniformLaw (IncrementTreeWithEdges n) : Measure (IncrementTreeWithEdges n)) Aright
            ≤ ENNReal.ofReal (C_NG * (√(n : ℝ) / (r : ℝ) ^ 2 * Real.exp (-(ρ * M)) +
                (b : ℝ) ^ 2 / (r : ℝ) ^ 2)) := h
        _ ≤ ENNReal.ofReal (CA * x ^ β) := ENNReal.ofReal_le_ofReal hAprod_le
    have hAlPre : (uniformLaw (IncrementTreeWithEdges n) :
        Measure (IncrementTreeWithEdges n)) AleftPre ≤ ENNReal.ofReal (CA * x ^ β) := by
      have h := measure_set_le_of_weight_sum_le (n := n)
        (S := fun T => IncrementTree.NoGoodScale slowBlockParam (1 / 20) R Gleft M b r
          ((1 - κ) * (2 * n)) T) hn1 hsumA_L
      calc
        (uniformLaw (IncrementTreeWithEdges n) : Measure (IncrementTreeWithEdges n)) AleftPre
            ≤ ENNReal.ofReal (C_NG * (√(n : ℝ) / (r : ℝ) ^ 2 * Real.exp (-(ρ * M)) +
                (b : ℝ) ^ 2 / (r : ℝ) ^ 2)) := h
        _ ≤ ENNReal.ofReal (CA * x ^ β) := ENNReal.ofReal_le_ofReal hAprod_le
    have hAl : (uniformLaw (IncrementTreeWithEdges n) : Measure (IncrementTreeWithEdges n))
        Aleft ≤ ENNReal.ofReal (CA * x ^ β) := by
      have heq : Aleft = IncrementTreeWithEdges.mirror ⁻¹' AleftPre := by
        ext T
        simp [Aleft, AleftPre, IncrementTreeWithEdges.mirror]
      rw [heq]
      rw [measure_preimage_mirror_subtype n AleftPre]
      exact hAlPre
    -- rise bounds
    have h2ε_le_KR0 : 2 * (ε : ℝ) ≤ slowBlockParam.K * R 0 := by
      have hεσ : (ε : ℝ) * distanceScale n ≤ x := hεx
      have hεle : (ε : ℝ) ≤ x / distanceScale n :=
        (le_div_iff₀ hσpos).mpr (by simpa [mul_comm] using hεσ)
      have hx_sqrt : x ≤ √x := by
        have h := rpow_le_rpow_of_le_one hxpos hxle1 (by norm_num : (1 / 2 : ℝ) ≤ 1)
        simpa [Real.rpow_one, Real.sqrt_eq_rpow] using h
      have h2x_le : 2 * x ≤ 21 * √x := by
        have hsqrtnn := Real.sqrt_nonneg x
        have h1 : 2 * x ≤ 2 * √x := mul_le_mul_of_nonneg_left hx_sqrt (by norm_num)
        linarith
      rw [hR0eq]
      have hK21 : slowBlockParam.K = 21 := rfl
      rw [hK21]
      have hstep1 : 2 * (ε : ℝ) ≤ 2 * (x / distanceScale n) :=
        mul_le_mul_of_nonneg_left hεle (by norm_num)
      have hstep2 : 2 * (x / distanceScale n) ≤ 21 * (√x / distanceScale n) := by
        have hdiv := div_le_div_of_nonneg_right h2x_le hσpos.le
        have hleft : 2 * (x / distanceScale n) = 2 * x / distanceScale n := by ring
        have hright : 21 * (√x / distanceScale n) = 21 * √x / distanceScale n := by ring
        rwa [hleft, hright]
      exact le_trans hstep1 hstep2
    have hHpos : 0 < slowBlockParam.K * R 0 - (ε : ℝ) := by
      have hε1R : (1 : ℝ) ≤ ε := by exact_mod_cast hε1
      linarith
    have hεR0 : (ε : ℝ) + 4 ≤ (1 / 20) * R 0 := by
      have hε4σ : ((ε : ℝ) + 4) * distanceScale n ≤ x + 4 * distanceScale n := by
        calc
          ((ε : ℝ) + 4) * distanceScale n = (ε : ℝ) * distanceScale n +
              4 * distanceScale n := by ring
          _ ≤ x + 4 * distanceScale n := by linarith [hεx]
      have hsum_le : x + 4 * distanceScale n ≤ √x / 20 := by
        have hsqrtnn := Real.sqrt_nonneg x
        calc
          x + 4 * distanceScale n ≤ √x / 160 + 4 * (√x / 160) := by
            linarith [hx_sqrtdiv, hσsqrt_le]
          _ = 5 * √x / 160 := by ring
          _ ≤ √x / 20 := by linarith
      rw [hR0eq]
      rw [show (1 / 20) * (√x / distanceScale n) = (√x / 20) / distanceScale n by ring]
      rw [le_div_iff₀ hσpos]
      exact le_trans hε4σ hsum_le
    have hN0_le_real : (N₀ : ℝ) ≤ (1 - κ) * (2 * (n : ℝ)) := by
      dsimp [N₀]
      apply Nat.floor_le
      have h1κ : 0 ≤ 1 - κ := by linarith
      positivity
    have hN0_le_2n : N₀ ≤ 2 * n := by
      have h2n : (2 * n : ℕ) = (2 * (n : ℝ)) := by push_cast; ring
      have hle : (N₀ : ℝ) ≤ (2 * n : ℕ) := by
        rw [h2n]
        calc
          (N₀ : ℝ) ≤ (1 - κ) * (2 * (n : ℝ)) := hN0_le_real
          _ ≤ 1 * (2 * (n : ℝ)) := by
            exact mul_le_mul_of_nonneg_right (by linarith : 1 - κ ≤ 1) (by positivity)
          _ = 2 * (n : ℝ) := by ring
      exact_mod_cast hle
    have hεH : ε ≤ H := by
      have hceil := Nat.le_ceil (slowBlockParam.K * R 0 - (ε : ℝ))
      have hge : (ε : ℝ) ≤ slowBlockParam.K * R 0 - (ε : ℝ) := by linarith
      exact_mod_cast le_trans hge hceil
    have hKD : slowBlockParam.K * R 0 + 1 ≤ slowBlockParam.D * R 0 := by
      rw [hR0eq]
      have hK21 : slowBlockParam.K = 21 := rfl
      have hD23 : slowBlockParam.D = 23 := rfl
      rw [hK21, hD23]
      have hineq : 1 ≤ 2 * √x / distanceScale n := by
        rw [one_le_div hσpos]
        have hsqrtpos := Real.sqrt_pos_of_pos hxpos
        have hle : √x / 160 ≤ 2 * √x := by linarith
        exact le_trans hσsqrt_le hle
      rw [show 21 * (√x / distanceScale n) = 21 * (√x / distanceScale n) by rfl]
      rw [show 23 * (√x / distanceScale n) =
          21 * (√x / distanceScale n) + 2 * (√x / distanceScale n) by ring]
      have h2 : 2 * (√x / distanceScale n) = 2 * √x / distanceScale n := by ring
      rw [h2]
      linarith
    have hHle : H ≤ r - ε := by
      have hceil_lt := Nat.ceil_lt_add_one (show 0 ≤ slowBlockParam.K * R 0 - (ε : ℝ) by linarith)
      have hD_b := hMbound 0 hMpos
      have hlt_real : ((H : ℕ) : ℝ) + (ε : ℝ) < (r : ℝ) := by
        have hbR : (b : ℝ) ≤ (r : ℝ) := by exact_mod_cast hb_le_r
        calc
          ((H : ℕ) : ℝ) + (ε : ℝ) <
              (slowBlockParam.K * R 0 - (ε : ℝ)) + 1 + (ε : ℝ) := by linarith
          _ = slowBlockParam.K * R 0 + 1 := by ring
          _ ≤ slowBlockParam.D * R 0 := hKD
          _ ≤ (b : ℝ) := hD_b
          _ ≤ (r : ℝ) := hbR
      have hnat : H + ε ≤ r := by
        have := le_of_lt hlt_real
        exact_mod_cast this
      omega
    have hsumB := hRise n N₀ (r - ε) H ε hN0_le_2n hε1 hεH hHle
    have hsumB_le_weight : (∑' T : IncrementTree, if T.numNodes = n ∧
        IncrementTree.RiseAfterHit H ε (T.contourLabels ((r - ε : ℕ) : ℤ)) ∧
        ∃ y ∈ (T.contourLabels ((r - ε : ℕ) : ℤ)).take (N₀ + 1), y ≤ -(ε : ℤ)
        then T.weight else 0) ≤
        ENNReal.ofReal (CB0 / ((n : ℝ) * (r : ℝ) ^ 2) * x ^ (β₀ / 2)) := by
      refine le_trans hsumB ?_
      apply ENNReal.ofReal_le_ofReal
      -- bound the real expression in `hRise`
      have hHpos_real : 0 < (H : ℝ) := by
        have : (0 : ℝ) < slowBlockParam.K * R 0 - (ε : ℝ) := hHpos
        have hceil := Nat.le_ceil (slowBlockParam.K * R 0 - (ε : ℝ))
        linarith
      have hH_ge_half : (slowBlockParam.K * R 0) / 2 ≤ (H : ℝ) := by
        have hceil := Nat.le_ceil (slowBlockParam.K * R 0 - (ε : ℝ))
        linarith
      have hH_ge_21 : (21 * (√x / distanceScale n)) / 2 ≤ (H : ℝ) := by
        have hK21 : slowBlockParam.K = 21 := rfl
        rw [hR0eq, hK21] at hH_ge_half
        exact hH_ge_half
      have hε_div_H_le : (((ε : ℝ) / (H : ℝ))) ≤ 2 * √x / 21 := by
        have hleft_le : (ε : ℝ) ≤ x / distanceScale n :=
          (le_div_iff₀ hσpos).mpr (by simpa [mul_comm] using hεx)
        have hmul := mul_le_mul_of_nonneg_left hH_ge_21
          (by positivity : (0 : ℝ) ≤ 2 * √x / 21)
        have hcalc : (2 * √x / 21) * ((21 * (√x / distanceScale n)) / 2) =
            x / distanceScale n := by
          have hsq : √x * √x = x := Real.mul_self_sqrt (le_of_lt hxpos)
          field_simp
          rw [pow_two, hsq]
        rw [hcalc] at hmul
        rw [div_le_iff₀ hHpos_real]
        exact le_trans hleft_le hmul
      have hratio_le : ((ε : ℝ) / (H : ℝ)) ^ β₀ ≤ (2 / 21 : ℝ) ^ β₀ * x ^ (β₀ / 2) := by
        have hpow := Real.rpow_le_rpow
          (div_nonneg (Nat.cast_nonneg ε) (le_of_lt hHpos_real)) hε_div_H_le hβ₀.le
        have hsqrt_rpow : (√x) ^ β₀ = x ^ (β₀ / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hxpos)]
          congr 1
          ring
        have hsplit : (2 * √x / 21) ^ β₀ = (2 / 21 : ℝ) ^ β₀ * (√x) ^ β₀ := by
          rw [show (2 * √x / 21 : ℝ) = (2 / 21) * √x by ring,
            Real.mul_rpow (by norm_num) (Real.sqrt_nonneg x)]
        rw [hsplit, hsqrt_rpow] at hpow
        exact hpow
      have hden_le : (2 * κ * (n : ℝ)) * ((r : ℝ) / 2) ^ 2 ≤
          (2 * (n : ℝ) + 1 - (N₀ : ℝ)) * ((r - ε : ℕ) : ℝ) ^ 2 := by
        have hN0_lt : N₀ ≤ 2 * n + 1 := by omega
        have hleft : 2 * κ * (n : ℝ) ≤ (2 * (n : ℝ) + 1 - (N₀ : ℝ)) := by
          have hN0le2 : (N₀ : ℝ) ≤ 2 * (n : ℝ) := by
            calc
              (N₀ : ℝ) ≤ (1 - κ) * (2 * (n : ℝ)) := hN0_le_real
              _ ≤ 1 * (2 * (n : ℝ)) := by
                exact mul_le_mul_of_nonneg_right (by linarith : 1 - κ ≤ 1) (by positivity)
              _ = 2 * (n : ℝ) := by ring
          linarith
        have hhalf : (r : ℝ) / 2 ≤ ((r - ε : ℕ) : ℝ) := by
          have hε_le_rε : ε ≤ r - ε := le_trans hεH hHle
          have h2ε_le_r : 2 * ε ≤ r := by omega
          have h2εR : 2 * (ε : ℝ) ≤ (r : ℝ) := by exact_mod_cast h2ε_le_r
          rw [Nat.cast_sub hεr]
          linarith
        have hright_nonneg : 0 ≤ (2 * (n : ℝ) + 1 - (N₀ : ℝ)) := by
          have hN0le2 : (N₀ : ℝ) ≤ 2 * (n : ℝ) := by
            calc
              (N₀ : ℝ) ≤ (1 - κ) * (2 * (n : ℝ)) := hN0_le_real
              _ ≤ 1 * (2 * (n : ℝ)) := by
                exact mul_le_mul_of_nonneg_right (by linarith : 1 - κ ≤ 1) (by positivity)
              _ = 2 * (n : ℝ) := by ring
          linarith
        exact mul_le_mul hleft (pow_le_pow_left₀ (by positivity) hhalf 2)
          (sq_nonneg _) hright_nonneg
      have hden_pos : 0 < (2 * κ * (n : ℝ)) * ((r : ℝ) / 2) ^ 2 := by
        have hnposR : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hrpos : 0 < (r : ℝ) := hrpos
        positivity
      have hden1_pos : 0 < (2 * (n : ℝ) + 1 - (N₀ : ℝ)) * ((r - ε : ℕ) : ℝ) ^ 2 :=
        lt_of_lt_of_le hden_pos hden_le
      have hCdiv : C₀ / ((2 * (n : ℝ) + 1 - (N₀ : ℝ)) * ((r - ε : ℕ) : ℝ) ^ 2) ≤
          C₀ / ((2 * κ * (n : ℝ)) * ((r : ℝ) / 2) ^ 2) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        apply mul_le_mul_of_nonneg_left _ hC₀.le
        exact (inv_le_inv₀ hden1_pos hden_pos).mpr hden_le
      have hratio_nonneg : 0 ≤ ((ε : ℝ) / (H : ℝ)) ^ β₀ :=
        Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg ε) (le_of_lt hHpos_real)) _
      have h1 : C₀ / ((2 * (n : ℝ) + 1 - (N₀ : ℝ)) * ((r - ε : ℕ) : ℝ) ^ 2) *
          ((ε : ℝ) / (H : ℝ)) ^ β₀ ≤
          C₀ / ((2 * κ * (n : ℝ)) * ((r : ℝ) / 2) ^ 2) * ((ε : ℝ) / (H : ℝ)) ^ β₀ :=
        mul_le_mul_of_nonneg_right hCdiv hratio_nonneg
      have h2 : C₀ / ((2 * κ * (n : ℝ)) * ((r : ℝ) / 2) ^ 2) * ((ε : ℝ) / (H : ℝ)) ^ β₀ ≤
          C₀ / ((2 * κ * (n : ℝ)) * ((r : ℝ) / 2) ^ 2) *
            ((2 / 21 : ℝ) ^ β₀ * x ^ (β₀ / 2)) := by
        apply mul_le_mul_of_nonneg_left hratio_le
        exact div_nonneg hC₀.le (le_of_lt hden_pos)
      have hrewrite : C₀ / ((2 * κ * (n : ℝ)) * ((r : ℝ) / 2) ^ 2) *
          ((2 / 21 : ℝ) ^ β₀ * x ^ (β₀ / 2)) =
          CB0 / ((n : ℝ) * (r : ℝ) ^ 2) * x ^ (β₀ / 2) := by
        dsimp [CB0]
        have hnne : (n : ℝ) ≠ 0 := by positivity
        have hrne : (r : ℝ) ≠ 0 := ne_of_gt hrpos
        have hκne : κ ≠ 0 := ne_of_gt hκ0
        field_simp [hnne, hrne, hκne]
      exact le_trans h1 (le_trans h2 (le_of_eq hrewrite))
    let Bset : Set (IncrementTreeWithEdges n) := {T | slowRisePred r ε N₀ H T.1}
    let Bmirror : Set (IncrementTreeWithEdges n) := {T | slowRisePred r ε N₀ H T.1.mirror}
    have hB_weight_measure : (uniformLaw (IncrementTreeWithEdges n) :
        Measure (IncrementTreeWithEdges n)) Bset ≤ ENNReal.ofReal (CB * x ^ β) := by
      let A_bound : ℝ := CB0 / ((n : ℝ) * (r : ℝ) ^ 2) * x ^ (β₀ / 2)
      have hA_nonneg : 0 ≤ A_bound := by
        dsimp [A_bound]
        positivity
      let S_B : Set IncrementTree := slowRisePred r ε N₀ H
      have hsumB_A : (∑' T : IncrementTree, if T.numNodes = n ∧ S_B T then T.weight else 0) ≤
          ENNReal.ofReal A_bound := by
        have heq : (∑' T : IncrementTree, if T.numNodes = n ∧ S_B T then T.weight else 0) =
            (∑' T : IncrementTree, if T.numNodes = n ∧
              (IncrementTree.RiseAfterHit H ε (T.contourLabels ((r - ε : ℕ) : ℤ)) ∧
                ∃ y ∈ (T.contourLabels ((r - ε : ℕ) : ℤ)).take (N₀ + 1), y ≤ -(ε : ℤ))
              then T.weight else 0) := by
          apply tsum_congr
          intro T
          by_cases h : T.numNodes = n ∧
              (IncrementTree.RiseAfterHit H ε (T.contourLabels ((r - ε : ℕ) : ℤ)) ∧
                ∃ y ∈ (T.contourLabels ((r - ε : ℕ) : ℤ)).take (N₀ + 1), y ≤ -(ε : ℤ))
          · simp [S_B, slowRisePred, h]
          · simp [S_B, slowRisePred, h]
        rw [heq]
        simpa [A_bound] using hsumB_le_weight
      have hpow_n : (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) * √(n : ℝ) := by
        have h := Real.rpow_add hnposR (1 : ℝ) (1 / 2 : ℝ)
        norm_num at h
        rw [Real.sqrt_eq_rpow]
        exact h
      have hA_mul : A_bound * (8 * (n : ℝ) ^ (3 / 2 : ℝ)) ≤ CB * x ^ β := by
        have hrewrite : A_bound * (8 * (n : ℝ) ^ (3 / 2 : ℝ)) =
            8 * CB0 * (√(n : ℝ) / (r : ℝ) ^ 2) * x ^ (β₀ / 2) := by
          dsimp [A_bound]
          rw [hpow_n]
          have hnne : (n : ℝ) ≠ 0 := ne_of_gt hnposR
          have hrne : (r : ℝ) ≠ 0 := ne_of_gt hrpos
          field_simp [hnne, hrne]
        have hmid : 8 * CB0 * (√(n : ℝ) / (r : ℝ) ^ 2) * x ^ (β₀ / 2) ≤
            8 * CB0 * (2 / u ^ 2) * x ^ (β₀ / 2) := by
          have hstep := mul_le_mul_of_nonneg_left hsqrt_div_r2
            (by positivity : (0 : ℝ) ≤ 8 * CB0)
          calc
            8 * CB0 * (√(n : ℝ) / (r : ℝ) ^ 2) * x ^ (β₀ / 2) =
                (8 * CB0 * (√(n : ℝ) / (r : ℝ) ^ 2)) * x ^ (β₀ / 2) := by ring
            _ ≤ (8 * CB0 * (2 / u ^ 2)) * x ^ (β₀ / 2) := by
              exact mul_le_mul_of_nonneg_right hstep (Real.rpow_nonneg (le_of_lt hxpos) _)
            _ = 8 * CB0 * (2 / u ^ 2) * x ^ (β₀ / 2) := by ring
        have hCBrew : 8 * CB0 * (2 / u ^ 2) = CB := by
          dsimp [CB]
          field_simp
          ring
        have hxpow_le : x ^ (β₀ / 2) ≤ x ^ β :=
          rpow_le_rpow_of_le_one hxpos hxle1 hβ_le_halfβ₀
        calc
          A_bound * (8 * (n : ℝ) ^ (3 / 2 : ℝ)) =
              8 * CB0 * (√(n : ℝ) / (r : ℝ) ^ 2) * x ^ (β₀ / 2) := hrewrite
          _ ≤ 8 * CB0 * (2 / u ^ 2) * x ^ (β₀ / 2) := hmid
          _ = CB * x ^ (β₀ / 2) := by rw [hCBrew]
          _ ≤ CB * x ^ β := mul_le_mul_of_nonneg_left hxpow_le (le_of_lt hCBpos)
      exact measure_set_le_of_real_weight_bound (n := n) S_B hn1 hA_nonneg hA_mul hsumB_A
    -- union and measure comparison
    let ηs : ℝ := η / distanceScale n
    have hδη : ∀ j < M, ((⌈δc * R j⌉₊ : ℕ) : ℝ) ≤ ηs := by
      intro j hj
      have hDpow := hM_Dpow j hj
      have hxq_le1 : x ^ (1 / 4 : ℝ) ≤ 1 := le_trans hxq_D (by norm_num)
      have hLD_le1 : 23 * L ^ j * √x ≤ 1 := le_trans hDpow hxq_le1
      have hLpow_nonneg : 0 ≤ L ^ j :=
        pow_nonneg (le_of_lt (lt_trans zero_lt_one hLgt1)) j
      have hsqrtnn := Real.sqrt_nonneg x
      have hprod_nonneg : 0 ≤ L ^ j * √x := mul_nonneg hLpow_nonneg hsqrtnn
      have hLsqrt_le1 : L ^ j * √x ≤ 1 := by
        have h23 : L ^ j * √x ≤ 23 * L ^ j * √x := by
          have := le_mul_of_one_le_left hprod_nonneg (by norm_num : (1 : ℝ) ≤ 23)
          simpa [mul_assoc] using this
        exact le_trans h23 hLD_le1
      have hRj_le : R j ≤ 1 / distanceScale n := by
        dsimp [R]
        exact div_le_div_of_nonneg_right hLsqrt_le1 hσpos.le
      have hδnonneg : 0 ≤ δc := by dsimp [δc]; linarith
      have ht_nonneg : 0 ≤ δc * R j := mul_nonneg hδnonneg (le_of_lt (hRpos j))
      have ht_le : δc * R j ≤ η / (2 * distanceScale n) := by
        dsimp [δc]
        have := mul_le_mul_of_nonneg_left hRj_le (by linarith : (0 : ℝ) ≤ η / 2)
        have hcalc : (η / 2) * (1 / distanceScale n) = η / (2 * distanceScale n) := by
          field_simp
        rwa [hcalc] at this
      have hceil_lt : ((⌈δc * R j⌉₊ : ℕ) : ℝ) < δc * R j + 1 :=
        Nat.ceil_lt_add_one ht_nonneg
      have h_one_le : 1 ≤ η / (2 * distanceScale n) := by
        rw [one_le_div (by positivity : 0 < 2 * distanceScale n)]
        linarith [hση_le]
      have h_bound1 : δc * R j + 1 ≤ ηs := by
        have hsum : η / (2 * distanceScale n) + 1 ≤ η / distanceScale n := by
          have h2 : 2 * distanceScale n ≤ η := by linarith [hση_le]
          have heq : η / (2 * distanceScale n) + η / (2 * distanceScale n) =
              η / distanceScale n := by field_simp; ring
          linarith
        dsimp [ηs]
        linarith
      exact le_of_lt (lt_of_lt_of_le hceil_lt h_bound1)
    have hslow_subset : slowTrees n r ε b κ ηs ⊆
        ((Aright ∪ Bset) ∪ Aleft) ∪ Bmirror := by
      intro T hT
      rcases T with ⟨T, hTnum⟩
      have hdisj := slowTrees_subset_four (n := n) (r := r) (ε := ε) (b := b) (M := M)
        (κ := κ) (η := ηs) (δ := δc) (L := L) (R := R) (T := T) hTnum (by omega) hb_pos
        hT hε1 hεr hL0one hRstep hR0pos hMbound hHpos (by
          have hsm : (ε : ℝ) + 4 ≤ (1 / 20) * R 0 := hεR0
          exact hsm) (by
          intro j hj
          exact hδη j hj)
      have hlabel : ((r : ℤ) - (ε : ℤ)) = ((r - ε : ℕ) : ℤ) := (Nat.cast_sub hεr).symm
      rcases hdisj with h | h | h | h
      · exact Or.inl (Or.inl (Or.inl h))
      · rw [hlabel] at h
        exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
      · rw [hlabel] at h
        exact Or.inr h
    have hmeasure_sub : (uniformLaw (IncrementTreeWithEdges n) :
        Measure (IncrementTreeWithEdges n)) (slowTrees n r ε b κ ηs) ≤
        (uniformLaw (IncrementTreeWithEdges n) : Measure (IncrementTreeWithEdges n)) Aright +
        (uniformLaw (IncrementTreeWithEdges n) : Measure (IncrementTreeWithEdges n)) Bset +
        (uniformLaw (IncrementTreeWithEdges n) : Measure (IncrementTreeWithEdges n)) Aleft +
        (uniformLaw (IncrementTreeWithEdges n) : Measure (IncrementTreeWithEdges n)) Bmirror := by
      have hmono : (uniformLaw (IncrementTreeWithEdges n) :
          Measure (IncrementTreeWithEdges n)) (slowTrees n r ε b κ ηs) ≤
          (uniformLaw (IncrementTreeWithEdges n) : Measure (IncrementTreeWithEdges n))
            (((Aright ∪ Bset) ∪ Aleft) ∪ Bmirror) :=
        MeasureTheory.measure_mono hslow_subset
      calc
        _ ≤ _ := hmono
        _ ≤ _ := MeasureTheory.measure_union_le _ _
        _ ≤ _ := by
          exact add_le_add (MeasureTheory.measure_union_le (Aright ∪ Bset) Aleft) (le_refl _)
        _ ≤ _ := by
          exact add_le_add
            (add_le_add (MeasureTheory.measure_union_le Aright Bset) (le_refl _)) (le_refl _)
    have hAright : (uniformLaw (IncrementTreeWithEdges n) :
        Measure (IncrementTreeWithEdges n)) Aright ≤ ENNReal.ofReal (CA * x ^ β) := by
      exact hAr
    have hAleft : (uniformLaw (IncrementTreeWithEdges n) :
        Measure (IncrementTreeWithEdges n)) Aleft ≤ ENNReal.ofReal (CA * x ^ β) := hAl
    have hBmirror_eq : (uniformLaw (IncrementTreeWithEdges n) :
        Measure (IncrementTreeWithEdges n)) Bmirror =
        (uniformLaw (IncrementTreeWithEdges n) : Measure (IncrementTreeWithEdges n)) Bset := by
      have heq : Bmirror = IncrementTreeWithEdges.mirror ⁻¹' Bset := by
        ext T
        simp [Bmirror, Bset, IncrementTreeWithEdges.mirror]
      rw [heq]
      exact measure_preimage_mirror_subtype n Bset
    have hfinal_measure : (uniformLaw (IncrementTreeWithEdges n) :
        Measure (IncrementTreeWithEdges n)) (slowTrees n r ε b κ ηs) ≤
        ENNReal.ofReal (Csmall * x ^ β) := by
      have hBm : (uniformLaw (IncrementTreeWithEdges n) :
          Measure (IncrementTreeWithEdges n)) Bmirror ≤ ENNReal.ofReal (CB * x ^ β) := by
        rw [hBmirror_eq]
        exact hB_weight_measure
      have hsumENN : (uniformLaw (IncrementTreeWithEdges n) :
          Measure (IncrementTreeWithEdges n)) (slowTrees n r ε b κ ηs) ≤
          ENNReal.ofReal (CA * x ^ β) + ENNReal.ofReal (CB * x ^ β) +
            ENNReal.ofReal (CA * x ^ β) + ENNReal.ofReal (CB * x ^ β) := by
        calc
          _ ≤ _ := hmeasure_sub
          _ ≤ _ := add_le_add (add_le_add (add_le_add hAright hB_weight_measure) hAleft) hBm
      have hCAx_nonneg : 0 ≤ CA * x ^ β := by positivity
      have hCBx_nonneg : 0 ≤ CB * x ^ β := by positivity
      have hRHS : ENNReal.ofReal (CA * x ^ β) + ENNReal.ofReal (CB * x ^ β) +
          ENNReal.ofReal (CA * x ^ β) + ENNReal.ofReal (CB * x ^ β) =
          ENNReal.ofReal (Csmall * x ^ β) := by
        rw [← ENNReal.ofReal_add hCAx_nonneg hCBx_nonneg]
        rw [← ENNReal.ofReal_add (by positivity) hCAx_nonneg]
        rw [← ENNReal.ofReal_add (by positivity) hCBx_nonneg]
        congr 1
        dsimp [Csmall]
        ring
      rwa [hRHS] at hsumENN
    have hCsmall_le_C : Csmall ≤ C := le_max_right _ _
    have hxβ_nonneg : 0 ≤ x ^ β := Real.rpow_nonneg (le_of_lt hxpos) _
    calc
      (uniformLaw (IncrementTreeWithEdges n) : Measure (IncrementTreeWithEdges n))
          (slowTrees n r ε b κ (η / distanceScale n)) ≤
          ENNReal.ofReal (Csmall * x ^ β) := by
        simpa [ηs] using hfinal_measure
      _ ≤ ENNReal.ofReal (C * x ^ β) :=
        ENNReal.ofReal_le_ofReal (by exact mul_le_mul_of_nonneg_right hCsmall_le_C hxβ_nonneg)
  · -- large distances
    have hxge : x₀ ≤ x := le_of_not_ge hxsmall
    have hCge : x₀ ^ (-β) ≤ C := le_max_left _ _
    have hone_rpow : 1 ≤ x₀ ^ (-β) * x ^ β :=
      one_le_rpow_neg_mul_rpow hx₀pos hxge (le_of_lt hβpos)
    have hxβ_nonneg : 0 ≤ x ^ β := Real.rpow_nonneg (le_of_lt hxpos) _
    have hC_mul : 1 ≤ C * x ^ β := by
      have hmul := mul_le_mul_of_nonneg_right hCge hxβ_nonneg
      linarith
    refine Filter.Eventually.of_forall ?_
    intro n r ε hr hε1 hεr hεx
    have hμ1 : (uniformLaw (IncrementTreeWithEdges n) : Measure (IncrementTreeWithEdges n))
        (slowTrees n r ε ⌈x ^ (1 / 4 : ℝ) / distanceScale n⌉₊ κ (η / distanceScale n)) ≤ 1 := by
      calc
        _ ≤ (uniformLaw (IncrementTreeWithEdges n) : Measure (IncrementTreeWithEdges n)) Set.univ :=
          MeasureTheory.measure_mono (Set.subset_univ _)
        _ = 1 := by simp
    calc
      _ ≤ 1 := hμ1
      _ = ENNReal.ofReal 1 := (ENNReal.ofReal_one).symm
      _ ≤ ENNReal.ofReal (C * x ^ β) := ENNReal.ofReal_le_ofReal hC_mul

/-- **With a large probability, the distance to a far corner decreases at full speed on at least one
side of a given point of the geodesic to the least label.** There is an exponent `β ∈ (0, 1)` such
that for all `u > 0` and `κ ∈ (0, 1)` there is a constant `C` with the following property: for all
`x ∈ (0, 1]` and `η > 0`, for all `n` large enough (depending on `u`, `κ`, `x`, `η`), and all `r`,
`ε` with `1 ≤ ε ≤ r`, `u ≤ r * distanceScale n` and `ε * distanceScale n ≤ x`, the probability of
`slowTrees n r ε b κ (η / distanceScale n)`, where `b = ⌈x ^ (1 / 4) / distanceScale n⌉₊`, is at
most `C * x ^ β`. -/
theorem exists_eventually_uniformLaw_slowTrees_le :
    ∃ β : ℝ, 0 < β ∧ β < 1 ∧ ∀ u κ : ℝ, 0 < u → 0 < κ → κ < 1 →
        ∃ C : ℝ, 0 < C ∧ ∀ x η : ℝ, 0 < x → x ≤ 1 → 0 < η →
          ∀ᶠ n in atTop, ∀ r ε : ℕ, u ≤ r * distanceScale n → 1 ≤ ε → ε ≤ r →
            ε * distanceScale n ≤ x →
            (uniformLaw (IncrementTreeWithEdges n) :
                Measure (IncrementTreeWithEdges n))
              (slowTrees n r ε ⌈x ^ (1 / 4 : ℝ) / distanceScale n⌉₊ κ
                (η / distanceScale n)) ≤ ENNReal.ofReal (C * x ^ β) :=
  exists_eventually_uniformLaw_slowTrees_le_aux exists_le_tsum_isTraversal

end BrownianMap

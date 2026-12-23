/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Snake.ScaledCode
public import BrownianMap.Quadrangulations.Reroot
public import Mathlib.Topology.CompactOpen

/-!
# Mirror image and rerooting of increment trees

The mirror image of a plane tree with increments reverses the order of the children of each vertex.
Its contour and its contour labels are read backwards. We deduce that taking the mirror image and
moving the root along the contour preserve the uniform law on trees with `n` edges, hence that time
reversal preserves the laws of rescaled codes and their limits.
-/

@[expose] public section

open MeasureTheory Filter Topology BGW
open scoped unitInterval

namespace BrownianMap

namespace IncrementTree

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

/-- The mirror image of a tree: the children of each vertex are put in the reverse order. -/
def mirror : IncrementTree → IncrementTree
  | .nil => .nil
  | .node ε t s => join (mirror s) (.node ε (mirror t) .nil)

/-- The mirror image of a join is the join of the mirror images in reverse order. -/
private theorem mirror_join (P Q : IncrementTree) :
    (join P Q).mirror = join Q.mirror P.mirror := by
  induction P with
  | nil =>
    change mirror Q = join (mirror Q) .nil
    exact (join_nil (mirror Q)).symm
  | node ε t s iht ihs =>
    change join (mirror (join s Q)) (.node ε (mirror t) .nil) =
      join (mirror Q) (join (mirror s) (.node ε (mirror t) .nil))
    rw [ihs, join_assoc]

/-- The contour labels of the reverse of a contour can be extended at the root label. -/
private theorem dropLast_reverse_contourLabels_cons (T : IncrementTree) (x : ℤ) (B : List ℤ) :
    (T.contourLabels x).reverse.dropLast ++ (x :: B) =
      (T.contourLabels x).reverse ++ B := by
  cases T with
  | nil => simp [contourLabels]
  | node ε t s =>
    change ((x :: (contourLabels t (x + ε) ++ contourLabels s x)).reverse).dropLast ++
        (x :: B) = ((x :: (contourLabels t (x + ε) ++ contourLabels s x)).reverse) ++ B
    simp [List.reverse_cons, List.append_assoc]

/-- The contour heights of a join concatenate those of its parts after removing the last one. -/
private theorem contourHeights_join (P Q : IncrementTree) (h : ℕ) :
    (join P Q).contourHeights h =
      (P.contourHeights h).dropLast ++ Q.contourHeights h := by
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

/-- The contour heights of the reverse of a contour can be extended at the root height. -/
private theorem dropLast_reverse_contourHeights_cons (T : IncrementTree) (h : ℕ) (B : List ℕ) :
    (T.contourHeights h).reverse.dropLast ++ (h :: B) =
      (T.contourHeights h).reverse ++ B := by
  cases T with
  | nil => simp [contourHeights]
  | node ε t s =>
    change ((h :: (contourHeights t (h + 1) ++ contourHeights s h)).reverse).dropLast ++
        (h :: B) = ((h :: (contourHeights t (h + 1) ++ contourHeights s h)).reverse) ++ B
    simp [List.reverse_cons, List.append_assoc]

/-- The mirror image of a tree has the same number of edges. -/
theorem numNodes_mirror (T : IncrementTree) : T.mirror.numNodes = T.numNodes := by
  induction T with
  | nil => rfl
  | node ε t s iht ihs =>
    simp only [mirror, numNodes_join, BinaryTree.numNodes, iht, ihs]
    omega

/-- The mirror image of the mirror image of a tree is this tree. -/
theorem mirror_mirror (T : IncrementTree) : T.mirror.mirror = T := by
  induction T with
  | nil => rfl
  | node ε t s iht ihs =>
    change mirror (join (mirror s) (.node ε (mirror t) .nil)) = .node ε t s
    rw [mirror_join, ihs]
    simp [mirror, join, iht]

/-- The contour of the mirror image is the contour read backwards. -/
theorem contourHeights_mirror (T : IncrementTree) (h : ℕ) :
    T.mirror.contourHeights h = (T.contourHeights h).reverse := by
  induction T generalizing h with
  | nil => simp [mirror, contourHeights]
  | node ε t s iht ihs =>
    change (join (mirror s) (.node ε (mirror t) .nil)).contourHeights h =
      (contourHeights (.node ε t s) h).reverse
    rw [contourHeights_join, ihs h]
    change (contourHeights s h).reverse.dropLast ++
        (h :: (contourHeights (mirror t) (h + 1) ++ [h])) =
      (h :: (contourHeights t (h + 1) ++ contourHeights s h)).reverse
    rw [iht (h + 1), dropLast_reverse_contourHeights_cons]
    simp [List.reverse_cons, List.append_assoc]

/-- The labels along the contour of the mirror image are the labels of the tree read backwards. -/
theorem contourLabels_mirror (T : IncrementTree) (x : ℤ) :
    T.mirror.contourLabels x = (T.contourLabels x).reverse := by
  induction T generalizing x with
  | nil => simp [mirror, contourLabels]
  | node ε t s iht ihs =>
    change (join (mirror s) (.node ε (mirror t) .nil)).contourLabels x =
      (contourLabels (.node ε t s) x).reverse
    rw [contourLabels_join, ihs x]
    change (contourLabels s x).reverse.dropLast ++
        (x :: (contourLabels (mirror t) (x + ε) ++ [x])) =
      (x :: (contourLabels t (x + ε) ++ contourLabels s x)).reverse
    rw [iht (x + ε), dropLast_reverse_contourLabels_cons]
    simp [List.reverse_cons, List.append_assoc]

end IncrementTree

namespace IncrementTreeWithEdges

variable {n : ℕ}

/-- The mirror image of a tree with `n` edges. -/
def mirror (T : IncrementTreeWithEdges n) : IncrementTreeWithEdges n :=
  ⟨T.1.mirror, (IncrementTree.numNodes_mirror T.1).trans T.2⟩

/-- A tree with `n` edges whose root is moved by one corner along the contour. -/
def shift (T : IncrementTreeWithEdges n) : IncrementTreeWithEdges n :=
  ⟨T.1.shift, (IncrementTree.numNodes_shift T.1).trans T.2⟩

/-- Iterating the rerooting of a tree with `n` edges agrees with the underlying iteration. -/
theorem coe_iterate_shift (T : IncrementTreeWithEdges n) (k : ℕ) :
    (shift^[k] T).1 = IncrementTree.shift^[k] T.1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [show (shift (shift^[k] T)).1 = (shift^[k] T).1.shift from rfl, ih]

/-- Reversing the index of a contour list after applying the grid interpolation. -/
private theorem interpolate_reverse (N : ℕ) {α : Type*} (H : List α) (d : α) (cast : α → ℝ)
    (hH : H.length = N + 1) (h0 : cast (H.getD 0 d) = cast d) :
    interpolate N (fun i => cast (H.reverse.getD i d)) =
      interpolate N (fun i => cast (H.getD (N - i) d)) := by
  congr 1
  funext i
  by_cases hi : i ≤ N
  · have hlt : i < H.length := by omega
    rw [List.getD_reverse i hlt, hH]
    have hidx : N + 1 - 1 - i = N - i := by omega
    rw [hidx]
  · have hsub : N - i = 0 := by omega
    have hd1 : H.reverse.getD i d = d := by
      apply List.getD_eq_default
      rw [List.length_reverse, hH]
      omega
    rw [hd1, hsub, h0]

/-- The tent function is even. -/
private theorem tent_neg (x : ℝ) : tent (-x) = tent x := by
  unfold tent
  rw [abs_neg]

/-- Precomposing a grid interpolation with time reversal reverses its grid values. -/
private theorem interpolate_comp_symm (N : ℕ) (a : ℕ → ℝ) :
    (interpolate N a).comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩ =
      interpolate N (fun i => a (N - i)) := by
  ext s
  change ∑ i ∈ Finset.range (N + 1), a i * tent (N * (unitInterval.symm s : ℝ) - i) =
    ∑ i ∈ Finset.range (N + 1), a (N - i) * tent (N * (s : ℝ) - i)
  rw [unitInterval.coe_symm_eq]
  have hreindex :
      ∑ i ∈ Finset.range (N + 1), a i * tent (((N : ℝ) * (1 - (s : ℝ))) - (i : ℝ)) =
        ∑ j ∈ Finset.range (N + 1),
          a (N - j) * tent (((N : ℝ) * (1 - (s : ℝ))) - ((N - j : ℕ) : ℝ)) := by
    refine Finset.sum_bij (fun i _ => N - i) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_range] at hi ⊢
      omega
    · intro i₁ hi₁ i₂ hi₂ h
      rw [Finset.mem_range] at hi₁ hi₂
      omega
    · intro j hj
      rw [Finset.mem_range] at hj
      refine ⟨N - j, ?_, ?_⟩
      · rw [Finset.mem_range]
        omega
      · omega
    · intro i hi
      rw [Finset.mem_range] at hi
      have hsub : N - (N - i) = i := by omega
      rw [hsub]
  rw [hreindex]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  have hcast : ((N - j : ℕ) : ℝ) = (N : ℝ) - (j : ℝ) :=
    Nat.cast_sub (by omega : j ≤ N)
  rw [hcast]
  have ht : ((N : ℝ) * (1 - (s : ℝ))) - ((N : ℝ) - (j : ℝ)) =
      - ((N : ℝ) * (s : ℝ) - (j : ℝ)) := by ring
  rw [ht, tent_neg]

/-- The rescaled code of the mirror image is the rescaled code of the tree read backwards. -/
theorem scaledCode_mirror (T : IncrementTreeWithEdges n) :
    T.mirror.scaledCode =
      (T.scaledContour.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩,
       T.scaledLabels.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩) := by
  apply Prod.ext
  · ext s
    have hH : (T.mirror).1.contourHeights 0 = (T.1.contourHeights 0).reverse :=
      IncrementTree.contourHeights_mirror T.1 0
    simp only [scaledCode, scaledContour, ContinuousMap.comp_apply, ContinuousMap.smul_apply,
      contourFunction_plane]
    rw [hH]
    have hHlen : (T.1.contourHeights 0).length = 2 * n + 1 := by
      rw [IncrementTree.length_contourHeights, T.2]
    have hH0 : ((T.1.contourHeights 0).getD 0 0 : ℝ) = ((0 : ℕ) : ℝ) := by
      cases T.1 <;> rfl
    rw [interpolate_reverse (2 * n) (T.1.contourHeights 0) 0 (fun m : ℕ => (m : ℝ))
      hHlen hH0]
    rw [← interpolate_comp_symm (2 * n)
      (fun i => ((T.1.contourHeights 0).getD i 0 : ℝ))]
    simp only [ContinuousMap.comp_apply]
  · ext s
    have hL : (T.mirror).1.contourLabels 0 = (T.1.contourLabels 0).reverse :=
      IncrementTree.contourLabels_mirror T.1 0
    simp only [scaledCode, scaledLabels, ContinuousMap.comp_apply, ContinuousMap.smul_apply]
    rw [hL]
    have hLlen : (T.1.contourLabels 0).length = 2 * n + 1 := by
      rw [IncrementTree.length_contourLabels, T.2]
    have hL0 : ((T.1.contourLabels 0).getD 0 0 : ℝ) = ((0 : ℤ) : ℝ) := by
      cases T.1 <;> rfl
    rw [interpolate_reverse (2 * n) (T.1.contourLabels 0) 0 (fun z : ℤ => (z : ℝ))
      hLlen hL0]
    rw [← interpolate_comp_symm (2 * n)
      (fun i => ((T.1.contourLabels 0).getD i 0 : ℝ))]
    simp only [ContinuousMap.comp_apply]

end IncrementTreeWithEdges

/-- Taking the mirror image preserves the uniform law. -/
theorem uniformLaw_map_mirror (n : ℕ) :
    (uniformLaw (IncrementTreeWithEdges n)).map IncrementTreeWithEdges.mirror =
      uniformLaw (IncrementTreeWithEdges n) := by
  let e : IncrementTreeWithEdges n ≃ IncrementTreeWithEdges n :=
    { toFun := IncrementTreeWithEdges.mirror
      invFun := IncrementTreeWithEdges.mirror
      left_inv := fun T => Subtype.ext (IncrementTree.mirror_mirror T.1)
      right_inv := fun T => Subtype.ext (IncrementTree.mirror_mirror T.1) }
  simpa [e] using uniformLaw_map_equiv e Measurable.of_discrete

/-- Moving the root along the contour is a bijection on trees with `n` edges. -/
private theorem bijective_shift_subtype (n : ℕ) :
    Function.Bijective (IncrementTreeWithEdges.shift (n := n)) := by
  constructor
  · intro A B h
    apply Subtype.ext
    exact IncrementTree.bijective_shift.1 (congrArg Subtype.val h)
  · intro S
    obtain ⟨T, hT⟩ := IncrementTree.bijective_shift.2 S.1
    have hnum : T.numNodes = n := by
      have h := IncrementTree.numNodes_shift T
      rw [hT] at h
      rw [← h, S.2]
    refine ⟨⟨T, hnum⟩, ?_⟩
    apply Subtype.ext
    exact hT

/-- Moving the root along the contour preserves the uniform law. -/
theorem uniformLaw_map_iterate_shift (n k : ℕ) :
    (uniformLaw (IncrementTreeWithEdges n)).map IncrementTreeWithEdges.shift^[k] =
      uniformLaw (IncrementTreeWithEdges n) := by
  let e : IncrementTreeWithEdges n ≃ IncrementTreeWithEdges n :=
    Equiv.ofBijective (IncrementTreeWithEdges.shift^[k])
      ((bijective_shift_subtype n).iterate k)
  simpa [e] using uniformLaw_map_equiv e Measurable.of_discrete

/-- The map reversing the time of a rescaled code is continuous. -/
private theorem continuous_symmCode :
    Continuous (fun p : C(I, ℝ) × C(I, ℝ) =>
      (p.1.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩,
       p.2.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩)) := by
  have h : Continuous (fun g : C(I, ℝ) =>
      g.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩) :=
    ContinuousMap.continuous_precomp _
  exact (h.comp continuous_fst).prodMk (h.comp continuous_snd)

/-- The map reversing the time of a rescaled code is measurable. -/
private theorem measurable_symmCode :
    Measurable (fun p : C(I, ℝ) × C(I, ℝ) =>
      (p.1.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩,
       p.2.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩)) :=
  continuous_symmCode.measurable

/-- **Time reversal** preserves the law of the rescaled code of a uniform tree. -/
theorem scaledCodeLaw_map_symm (n : ℕ) :
    (scaledCodeLaw n).map (fun p =>
      (p.1.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩,
       p.2.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩)) =
      scaledCodeLaw n := by
  rw [scaledCodeLaw]
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map measurable_symmCode Measurable.of_discrete]
  have hfun : (fun p : C(I, ℝ) × C(I, ℝ) =>
        (p.1.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩,
         p.2.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩)) ∘
        (IncrementTreeWithEdges.scaledCode (n := n)) =
      (IncrementTreeWithEdges.scaledCode (n := n)) ∘
        (IncrementTreeWithEdges.mirror (n := n)) := by
    funext T
    exact (IncrementTreeWithEdges.scaledCode_mirror T).symm
  rw [hfun, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  have hm : (uniformLaw (IncrementTreeWithEdges n) : Measure (IncrementTreeWithEdges n)).map
        IncrementTreeWithEdges.mirror =
      (uniformLaw (IncrementTreeWithEdges n) : Measure (IncrementTreeWithEdges n)) := by
    simpa only [ProbabilityMeasure.toMeasure_map] using
      congrArg ProbabilityMeasure.toMeasure (uniformLaw_map_mirror n)
  rw [hm]

/-- Time reversal preserves the limits of rescaled codes. -/
theorem IsScaledCodeLimit.map_symm {μ : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))}
    (hμ : IsScaledCodeLimit μ) :
    μ.map (fun p =>
      (p.1.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩,
       p.2.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩)) = μ := by
  obtain ⟨φ, _, hlim⟩ := hμ
  have hlimM : Tendsto (fun k => (scaledCodeLaw (φ k)).map (fun p : C(I, ℝ) × C(I, ℝ) =>
      (p.1.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩,
       p.2.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩))) atTop
      (𝓝 (μ.map (fun p : C(I, ℝ) × C(I, ℝ) =>
        (p.1.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩,
         p.2.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩)))) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim continuous_symmCode
  have hsame : (fun k => (scaledCodeLaw (φ k)).map (fun p : C(I, ℝ) × C(I, ℝ) =>
      (p.1.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩,
       p.2.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩))) =
      fun k => scaledCodeLaw (φ k) := by
    funext k
    exact scaledCodeLaw_map_symm (φ k)
  rw [hsame] at hlimM
  exact tendsto_nhds_unique hlimM hlim

end BrownianMap

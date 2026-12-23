/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Probability.Uniform
public import BrownianMap.Quadrangulations.LabelledTree
public import BrownianMap.Quadrangulations.CornerTable
public import BrownianMap.Limits.TripleLaw

/-!
# The two codings of labelled trees agree

We compare the two descriptions of the quadrangulation coded by a labelled plane tree: the
successor relation of `LabelledTree` and the corner graph of `CornerGraph`. We show that the two
descriptions coincide, that labelled plane trees and trees with increments correspond bijectively,
and that the rescaled contour, labels and distances are invariant under this bijection. In
particular the laws `codingTripleLaw n` and `scaledTripleLaw n` agree.
-/

@[expose] public section

open MeasureTheory BGW BGW.PlaneTree BGW.RandomMaps
open scoped unitInterval

namespace BrownianMap

namespace LabelledTree

variable {n : ℕ} (T : LabelledTree n)

/-- The offset from `i` to `x` in cyclic order among `N` corners. -/
private def cyclicOffset (N i x : ℕ) : ℕ := if i < x then x - i else x + N - i

private lemma mod_eq_sub_of_le {N a : ℕ} (ha : N ≤ a) (ha2 : a < 2 * N) :
    a % N = a - N := by
  conv_lhs => rw [show a = (a - N) + N by omega]
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma cyclicOffset_mod {N i x : ℕ} (hi : i < N) (hx : x < N) :
    (i + cyclicOffset N i x) % N = x := by
  unfold cyclicOffset
  by_cases h : i < x
  · rw [ite_eq_left h]
    have hsum : i + (x - i) = x := by omega
    rw [hsum, Nat.mod_eq_of_lt hx]
  · rw [ite_eq_right h]
    have hsum : i + (x + N - i) = x + N := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hx]

private lemma cyclicOffset_mod_of_mod {N i k : ℕ} (hi : i < N) (hk0 : 0 < k) (hk : k < N) :
    cyclicOffset N i ((i + k) % N) = k := by
  unfold cyclicOffset
  by_cases h : i + k < N
  · have hmod : (i + k) % N = i + k := Nat.mod_eq_of_lt h
    rw [hmod]
    have hix : i < i + k := by omega
    rw [ite_eq_left hix]
    omega
  · have hge : N ≤ i + k := by omega
    have hlt2 : i + k < 2 * N := by omega
    have hmod : (i + k) % N = i + k - N := mod_eq_sub_of_le hge hlt2
    rw [hmod]
    have hix : ¬ i < i + k - N := by omega
    rw [ite_eq_right hix]
    omega

private lemma cyclicOffset_self {N i : ℕ} (hi : i < N) : cyclicOffset N i i = N := by
  unfold cyclicOffset
  rw [ite_eq_right (lt_irrefl i)]
  omega

private lemma cyclicallyBetween_iff_cyclicOffset {N i x j : ℕ} (hi : i < N) (hx : x < N)
    (hj : j < N) :
    CyclicallyBetween i x j ↔ i ≠ j ∧ x ≠ i ∧ cyclicOffset N i x < cyclicOffset N i j := by
  unfold CyclicallyBetween cyclicOffset
  by_cases hix : i < x <;> by_cases hij : i < j
  · rw [ite_eq_left hix, ite_eq_left hij]; omega
  · rw [ite_eq_left hix, ite_eq_right hij]; omega
  · rw [ite_eq_right hix, ite_eq_left hij]; omega
  · rw [ite_eq_right hix, ite_eq_right hij]; omega

private lemma cyclicOffset_eq_of_mod {N i j m : ℕ} (hi : i < N) (hj : j < N)
    (hm1 : 1 ≤ m) (hmN : m ≤ N) (hmod : (i + m) % N = j) :
    m = cyclicOffset N i j := by
  unfold cyclicOffset
  by_cases h : i < j
  · rw [ite_eq_left h]
    by_cases hlt : i + m < N
    · have hm : (i + m) % N = i + m := Nat.mod_eq_of_lt hlt
      rw [hm] at hmod
      omega
    · have hge : N ≤ i + m := by omega
      have hlt2 : i + m < 2 * N := by omega
      have hm : (i + m) % N = i + m - N := mod_eq_sub_of_le hge hlt2
      rw [hm] at hmod
      omega
  · rw [ite_eq_right h]
    by_cases hlt : i + m < N
    · have hm : (i + m) % N = i + m := Nat.mod_eq_of_lt hlt
      rw [hm] at hmod
      omega
    · have hge : N ≤ i + m := by omega
      have hlt2 : i + m < 2 * N := by omega
      have hm : (i + m) % N = i + m - N := mod_eq_sub_of_le hge hlt2
      rw [hm] at hmod
      omega

/-- The successor of a corner is the first later corner, in cyclic order, whose label is one
less. -/
theorem isSuccessor_iff {i j : ℕ} (hi : i < 2 * n) :
    T.IsSuccessor i j ↔ ∃ m ∈ Finset.Icc 1 (2 * n), (i + m) % (2 * n) = j ∧
      T.cornerLabel j = T.cornerLabel i - 1 ∧
        ∀ k < m, T.cornerLabel i ≤ T.cornerLabel ((i + k) % (2 * n)) := by
  set N := 2 * n with hN
  have hNpos : 0 < N := by omega
  constructor
  · rintro ⟨_, hj, hlabel, hmin⟩
    have hneij : i ≠ j := by
      intro h
      rw [h] at hlabel
      omega
    refine ⟨cyclicOffset N i j, ?_, ?_, hlabel, ?_⟩
    · rw [Finset.mem_Icc]
      unfold cyclicOffset
      split_ifs with hlt <;> omega
    · exact cyclicOffset_mod hi hj
    · intro k hk
      by_cases hk0 : k = 0
      · subst hk0
        rw [Nat.add_zero, Nat.mod_eq_of_lt hi]
      · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
        have hkltN : k < N := by
          unfold cyclicOffset at hk
          split_ifs at hk <;> omega
        have hoff : cyclicOffset N i ((i + k) % N) = k :=
          cyclicOffset_mod_of_mod hi hkpos hkltN
        have hxlt : (i + k) % N < N := Nat.mod_lt _ hNpos
        have hb : CyclicallyBetween i ((i + k) % N) j := by
          rw [cyclicallyBetween_iff_cyclicOffset hi hxlt hj]
          have hxne : ((i + k) % N) ≠ i := by
            intro hxi
            have hself : cyclicOffset N i i = N := cyclicOffset_self hi
            rw [hxi, hself] at hoff
            omega
          refine ⟨hneij, hxne, ?_⟩
          rw [hoff]
          unfold cyclicOffset at hk ⊢
          split_ifs at hk ⊢ <;> omega
        exact hmin _ hxlt hb
  · rintro ⟨m, hm, hmod, hlabel, hprev⟩
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmN : m ≤ N := (Finset.mem_Icc.mp hm).2
    have hNpos' : 0 < N := by omega
    have hj : j < N := by
      rw [← hmod]
      exact Nat.mod_lt _ hNpos'
    have hneij : i ≠ j := by
      intro h
      rw [h] at hlabel
      omega
    refine ⟨hi, hj, hlabel, ?_⟩
    intro k hklt hb
    have hkne : k ≠ i := by
      intro hki
      subst hki
      unfold CyclicallyBetween at hb
      omega
    have hlt : cyclicOffset N i k < cyclicOffset N i j := by
      have := (cyclicallyBetween_iff_cyclicOffset hi hklt hj).mp hb
      exact this.2.2
    have hm_eq : m = cyclicOffset N i j :=
      cyclicOffset_eq_of_mod hi hj hm1 hmN hmod
    have hk' : cyclicOffset N i k < m := by omega
    have hmodk : (i + cyclicOffset N i k) % N = k := cyclicOffset_mod hi hklt
    have := hprev (cyclicOffset N i k) hk'
    rwa [hmodk] at this

private lemma size_sub_one (T : LabelledTree n) : T.tree.size - 1 = n := by
  rw [T.size_eq]
  omega

/-- The two descriptions of the end of the edge drawn from a corner agree. -/
theorem cornerTarget_iff {i : ℕ} (hi : i < 2 * n) (a : Option T.tree.Vertex) :
    T.CornerTarget i a ↔ IsCornerTarget T.label i a := by
  have hsize := size_sub_one T
  cases a with
  | none =>
    simp only [CornerTarget, IsCornerTarget]
    rfl
  | some v =>
    simp only [CornerTarget, IsCornerTarget, hsize]
    constructor
    · rintro ⟨j, hsucc, rfl⟩
      obtain ⟨m, hm, hmod, hlabel, hprev⟩ := (T.isSuccessor_iff hi).mp hsucc
      refine ⟨m, hm, ?_, hlabel, hprev⟩
      rw [hmod]
      rfl
    · rintro ⟨m, hm, hv, hlabel, hprev⟩
      refine ⟨(i + m) % (2 * n), ?_, ?_⟩
      · refine (T.isSuccessor_iff hi).mpr ⟨m, hm, rfl, ?_, ?_⟩
        · show T.label (cornerVertex T.tree ((i + m) % (2 * n))) =
              T.label (cornerVertex T.tree i) - 1
          rw [hv]
          exact hlabel
        · intro k hk
          exact hprev k hk
      · show cornerVertex T.tree ((i + m) % (2 * n)) = v
        exact hv

private lemma successorEdge_iff {a b : Option T.tree.Vertex} :
    T.SuccessorEdge a b ↔
      ∃ i < 2 * n, a = some (cornerVertex T.tree i) ∧ T.CornerTarget i b := by
  cases a with
  | none => simp [SuccessorEdge]
  | some u =>
    simp only [SuccessorEdge]
    constructor
    · rintro ⟨i, hi, hci, ht⟩
      refine ⟨i, hi, ?_, ht⟩
      rw [← hci]
      rfl
    · rintro ⟨i, hi, hci, ht⟩
      refine ⟨i, hi, ?_, ht⟩
      injection hci with hval
      exact hval.symm

private lemma some_cornerVertex_ne_of_cornerTarget {i : ℕ}
    {x : Option T.tree.Vertex} (h : T.CornerTarget i x) :
    some (cornerVertex T.tree i) ≠ x := by
  cases x with
  | none => exact Option.some_ne_none _
  | some v =>
    obtain ⟨j, hsucc, rfl⟩ := h
    intro hEq
    injection hEq with hval
    have hlabel : T.cornerLabel j = T.cornerLabel i - 1 := hsucc.2.2.1
    have hval' : T.corner j = cornerVertex T.tree i := hval.symm
    have hc : T.cornerLabel j = T.cornerLabel i := by
      unfold cornerLabel
      rw [hval']
      rfl
    omega

/-- The graph of the quadrangulation coded by a labelled tree is the graph drawn from its
corners. -/
theorem graph_eq_cornerGraph : T.graph = cornerGraph T.tree T.label := by
  rw [graph]
  ext a b
  rw [SimpleGraph.fromRel_adj]
  have hsize := size_sub_one T
  constructor
  · rintro ⟨hne, h | h⟩
    · obtain ⟨i, hi, rfl, ht⟩ := (T.successorEdge_iff).mp h
      refine ⟨i, ?_, Or.inl ⟨rfl, ?_⟩⟩
      · rw [hsize]
        exact hi
      · exact (T.cornerTarget_iff hi b).mp ht
    · obtain ⟨i, hi, rfl, ht⟩ := (T.successorEdge_iff).mp h
      refine ⟨i, ?_, Or.inr ⟨rfl, ?_⟩⟩
      · rw [hsize]
        exact hi
      · exact (T.cornerTarget_iff hi a).mp ht
  · rintro ⟨i, hi, h' | h'⟩
    · rcases h' with ⟨haeq, ht⟩
      have hiN : i < 2 * n := by
        rw [← hsize]
        exact hi
      have hct : T.CornerTarget i b := (T.cornerTarget_iff hiN b).mpr ht
      have hne : a ≠ b := by
        rw [haeq]
        exact T.some_cornerVertex_ne_of_cornerTarget hct
      exact ⟨hne, Or.inl ((T.successorEdge_iff).mpr ⟨i, hiN, haeq, hct⟩)⟩
    · rcases h' with ⟨hbeq, ht⟩
      have hiN : i < 2 * n := by
        rw [← hsize]
        exact hi
      have hct : T.CornerTarget i a := (T.cornerTarget_iff hiN a).mpr ht
      have hne : a ≠ b := by
        rw [hbeq]
        exact (T.some_cornerVertex_ne_of_cornerTarget hct).symm
      exact ⟨hne, Or.inr ((T.successorEdge_iff).mpr ⟨i, hiN, hbeq, hct⟩)⟩

/-- The graph of the quadrangulation coded by a labelled tree has the edges drawn from its
corners. -/
theorem isCornerGraph_graph : IsCornerGraph T.label T.graph := by
  rw [T.graph_eq_cornerGraph]
  exact isCornerGraph_cornerGraph T.tree T.label

end LabelledTree

namespace IncrementTreeWithEdges

variable {n : ℕ}

/-- The labelled plane tree of a tree with increments. -/
def toLabelledTree (T : IncrementTreeWithEdges n) : LabelledTree n where
  tree := T.1.plane
  size_eq := by rw [IncrementTree.size_plane, T.2]
  label := T.1.vertexLabel
  label_root := T.1.labelAt_nil 0
  label_step u i h := T.1.abs_labelAt_sub_le 0 u i h

private lemma eq_tree_and_label_of_eq {A B : LabelledTree n} (h : A = B) :
    A.tree = B.tree ∧
      ∀ (u : List ℕ) (hu : A.tree.IsVertex u) (hu' : B.tree.IsVertex u),
        A.label ⟨u, hu⟩ = B.label ⟨u, hu'⟩ := by
  subst h
  refine ⟨rfl, fun u hu hu' => ?_⟩
  exact congrArg A.label (Subtype.ext rfl)

/-- Every labelled plane tree comes from a unique tree with increments. -/
theorem bijective_toLabelledTree : Function.Bijective (toLabelledTree (n := n)) := by
  constructor
  · intro A B h
    obtain ⟨hplane, hlabel⟩ := eq_tree_and_label_of_eq h
    simp only [toLabelledTree] at hplane hlabel
    apply Subtype.ext
    obtain ⟨T₀, ⟨hT₀plane, hT₀label⟩, huniq⟩ :=
      IncrementTree.existsUnique_plane_labelAt A.1.plane (A.1.labelAt 0)
        (IncrementTree.labelAt_nil A.1 0) (IncrementTree.abs_labelAt_sub_le A.1 0)
    have hA : A.1 = T₀ := huniq A.1 ⟨rfl, fun u hu => rfl⟩
    have hB : B.1 = T₀ := by
      apply huniq B.1
      refine ⟨hplane.symm, ?_⟩
      intro u hu
      have hub : B.1.plane.IsVertex u := by rw [← hplane]; exact hu
      have hvu : B.1.vertexLabel ⟨u, hub⟩ = A.1.vertexLabel ⟨u, hu⟩ :=
        (hlabel u hu hub).symm
      simpa only [IncrementTree.vertexLabel] using hvu
    rw [hA, hB]
  · intro S
    classical
    rcases S with ⟨tree, size_eq, label, label_root, label_step⟩
    let f : List ℕ → ℤ := fun u =>
      if h : tree.IsVertex u then label ⟨u, h⟩ else 0
    have hf0 : f [] = 0 := by
      unfold f
      rw [dite_eq_left (isVertex_nil tree)]
      exact label_root
    have hfstep : ∀ (u : List ℕ) (i : ℕ), tree.IsVertex (u ++ [i]) →
        |f (u ++ [i]) - f u| ≤ 1 := by
      intro u i h
      have hu : tree.IsVertex u := h.prefix
      have hf1 : f (u ++ [i]) = label ⟨u ++ [i], h⟩ := by
        unfold f
        rw [dite_eq_left h]
      have hf2 : f u = label ⟨u, hu⟩ := by
        unfold f
        rw [dite_eq_left hu]
      rw [hf1, hf2]
      have hstep := label_step u i h
      have hpre : (⟨u, hu⟩ : tree.Vertex) = ⟨u, h.prefix⟩ := Subtype.ext rfl
      rw [hpre]
      exact hstep
    obtain ⟨T₀, ⟨hT₀plane, hT₀label⟩, _⟩ :=
      IncrementTree.existsUnique_plane_labelAt tree f hf0 hfstep
    have hnum : T₀.numNodes = n := by
      have hs := IncrementTree.size_plane T₀
      rw [hT₀plane, size_eq] at hs
      omega
    refine ⟨⟨T₀, hnum⟩, ?_⟩
    cases hT₀plane
    apply LabelledTree.ext
    · rfl
    · apply heq_of_eq
      funext u
      rcases u with ⟨addr, hu⟩
      change T₀.plane.IsVertex addr at hu
      change T₀.labelAt 0 addr = label ⟨addr, hu⟩
      have hf : f addr = label ⟨addr, hu⟩ := by
        unfold f
        rw [dite_eq_left hu]
      rw [hT₀label addr hu, hf]

/-- The rescaled contour, labels and distances do not depend on the coding of the tree. -/
theorem codingTriple_toLabelledTree (T : IncrementTreeWithEdges n) :
    T.toLabelledTree.codingTriple = T.scaledTriple := by
  simp only [LabelledTree.codingTriple, IncrementTreeWithEdges.scaledTriple]
  apply Prod.ext
  · dsimp only
    rfl
  · dsimp only
    apply Prod.ext
    · dsimp only
      unfold LabelledTree.labelCode IncrementTreeWithEdges.scaledLabels
      unfold IncrementTreeWithEdges.toLabelledTree distanceScale
      congr 1
      apply congrArg (interpolate (2 * n))
      funext i
      change ((T.1.vertexLabel (cornerVertex T.1.plane i) : ℤ) : ℝ) =
        (((T.1.contourLabels 0).getD i 0 : ℤ) : ℝ)
      rw [IncrementTree.vertexLabel_cornerVertex]
    · dsimp only
      unfold LabelledTree.distanceCode IncrementTreeWithEdges.scaledDist
      rw [LabelledTree.graph_eq_cornerGraph]
      congr 1

end IncrementTreeWithEdges

/-- The law of the rescaled contour, labels and distances of a uniform labelled tree is that of a
uniform tree with increments. -/
theorem codingTripleLaw_eq_scaledTripleLaw (n : ℕ) : codingTripleLaw n = scaledTripleLaw n := by
  let e : IncrementTreeWithEdges n ≃ LabelledTree n :=
    Equiv.ofBijective (IncrementTreeWithEdges.toLabelledTree (n := n))
      (IncrementTreeWithEdges.bijective_toLabelledTree (n := n))
  have he : Measurable e := Measurable.of_discrete
  have hcomp : (LabelledTree.codingTriple ∘ e) =
      (IncrementTreeWithEdges.scaledTriple : IncrementTreeWithEdges n → _) := by
    funext T
    exact IncrementTreeWithEdges.codingTriple_toLabelledTree T
  rw [codingTripleLaw, scaledTripleLaw, ← uniformLaw_map_equiv e he]
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  rw [hcomp]

end BrownianMap

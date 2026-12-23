/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Quadrangulations.SliceTraversal
public import BrownianMap.Quadrangulations.ContourSegment
public import BrownianMap.Quadrangulations.TreeContour
public import BrownianMap.Quadrangulations.CornerTable
public import BrownianMap.Quadrangulations.GraftContour

/-!
# Contours with the same pattern of visits and shifted labels

Two labelled contours have the same pattern of visits when they induce the same equivalence
relation on their positions, and their labels differ by a constant. This relation preserves the
cut graphs up to isomorphism, hence the distances between their boundaries, their depths, the
confluence properties at both boundaries, and the gate inequalities. A basic example is the
contour of a tree grafted into another tree: the contour of the grafted tree is a part of the
contour of the whole tree, with labels shifted by the value at the graft position.
-/

@[expose] public section

namespace BrownianMap

variable {V V' : Type*}

/-- The contours `c 0, …, c N` and `c' 0, …, c' N` visit vertices in the same pattern, and their
labels differ by the constant `x`. -/
structure IsSameContour (c : ℕ → V) (ℓ : V → ℤ) (c' : ℕ → V') (ℓ' : V' → ℤ) (N : ℕ)
    (x : ℤ) : Prop where
  /-- Two positions visit the same vertex of one contour if and only if they visit the same vertex
  of the other. -/
  eq_iff (p q : ℕ) : p ≤ N → q ≤ N → (c p = c q ↔ c' p = c' q)
  /-- The labels differ by `x`. -/
  label_eq (p : ℕ) : p ≤ N → ℓ' (c' p) = ℓ (c p) + x

namespace IsSameContour

variable {c : ℕ → V} {ℓ : V → ℤ} {c' : ℕ → V'} {ℓ' : V' → ℤ} {N : ℕ} {x : ℤ}

/-- A chosen bijection between the vertices of the two contours. -/
private noncomputable def vertexEquiv (hs : IsSameContour c ℓ c' ℓ' N x)
    (h : IsLabelledContour c N ℓ) (h' : IsLabelledContour c' N ℓ') : V ≃ V' :=
  let f : V → V' := fun v => c' (Classical.choose (h.exists_eq v))
  have hf : Function.Bijective f := by
    constructor
    · intro v w hvw
      obtain ⟨p, hp, rfl⟩ := h.exists_eq v
      obtain ⟨q, hq, rfl⟩ := h.exists_eq w
      have hcp := Classical.choose_spec (h.exists_eq (c p))
      have hcq := Classical.choose_spec (h.exists_eq (c q))
      have h1 : c' (Classical.choose (h.exists_eq (c p))) = c' p :=
        (hs.eq_iff _ _ hcp.1 hp).mp hcp.2
      have h2 : c' (Classical.choose (h.exists_eq (c q))) = c' q :=
        (hs.eq_iff _ _ hcq.1 hq).mp hcq.2
      exact (hs.eq_iff p q hp hq).mpr (h1.symm.trans (hvw.trans h2))
    · intro v'
      obtain ⟨q, hq, rfl⟩ := h'.exists_eq v'
      have hcq := Classical.choose_spec (h.exists_eq (c q))
      exact ⟨c q, (hs.eq_iff _ _ hcq.1 hq).mp hcq.2⟩
  Equiv.ofBijective f hf

/-- The vertex bijection sends the visit at `p` to the visit at `p`. -/
private theorem vertexEquiv_apply_corner (hs : IsSameContour c ℓ c' ℓ' N x)
    (h : IsLabelledContour c N ℓ) (h' : IsLabelledContour c' N ℓ') {p : ℕ} (hp : p ≤ N) :
    vertexEquiv hs h h' (c p) = c' p := by
  have hcp := Classical.choose_spec (h.exists_eq (c p))
  exact (hs.eq_iff _ _ hcp.1 hp).mp hcp.2

/-- The vertex bijection shifts the labels by `x`. -/
private theorem label_vertexEquiv (hs : IsSameContour c ℓ c' ℓ' N x)
    (h : IsLabelledContour c N ℓ) (h' : IsLabelledContour c' N ℓ') (v : V) :
    ℓ' (vertexEquiv hs h h' v) = ℓ v + x := by
  obtain ⟨p, hp, rfl⟩ := h.exists_eq v
  rw [vertexEquiv_apply_corner hs h h' hp]
  exact hs.label_eq p hp

/-- The bijection on the vertices of the cut graphs, fixing the infinite chain. -/
private noncomputable def sumEquiv (hs : IsSameContour c ℓ c' ℓ' N x)
    (h : IsLabelledContour c N ℓ) (h' : IsLabelledContour c' N ℓ') : V ⊕ ℕ ≃ V' ⊕ ℕ :=
  Equiv.sumCongr (vertexEquiv hs h h') (Equiv.refl ℕ)

/-- The bijection on the cut graphs sends the position `p` to the position `p`. -/
private theorem sumEquiv_cutVertex (hs : IsSameContour c ℓ c' ℓ' N x)
    (h : IsLabelledContour c N ℓ) (h' : IsLabelledContour c' N ℓ') (p : ℕ) :
    sumEquiv hs h h' (cutVertex c N p) = cutVertex c' N p := by
  unfold cutVertex
  split_ifs with hp
  · simp [sumEquiv, vertexEquiv_apply_corner hs h h' hp]
  · simp [sumEquiv]

/-- The bijection shifts the labels of the cut graphs by `x`. -/
private theorem sumEquiv_cutLabel (hs : IsSameContour c ℓ c' ℓ' N x)
    (h : IsLabelledContour c N ℓ) (h' : IsLabelledContour c' N ℓ') (y : V ⊕ ℕ) :
    cutLabel c' ℓ' (sumEquiv hs h h' y) = cutLabel c ℓ y + x := by
  cases y with
  | inl v =>
      change ℓ' (vertexEquiv hs h h' v) = ℓ v + x
      exact label_vertexEquiv hs h h' v
  | inr r =>
      change ℓ' (c' 0) - r - 1 = (ℓ (c 0) - r - 1) + x
      have h0 := hs.label_eq 0 (Nat.zero_le N)
      omega

/-- The bijection shifts the labels at each position of the cut graphs by `x`. -/
private theorem sumEquiv_cutLabelAt (hs : IsSameContour c ℓ c' ℓ' N x)
    (h : IsLabelledContour c N ℓ) (h' : IsLabelledContour c' N ℓ') (p : ℕ) :
    cutLabelAt c' N ℓ' p = cutLabelAt c N ℓ p + x := by
  unfold cutLabelAt
  rw [← sumEquiv_cutVertex hs h h' p]
  exact sumEquiv_cutLabel hs h h' (cutVertex c N p)

/-- The cut arcs at the same positions coincide. -/
private theorem isCutArc_iff (hs : IsSameContour c ℓ c' ℓ' N x)
    (h : IsLabelledContour c N ℓ) (h' : IsLabelledContour c' N ℓ') (i j : ℕ) :
    IsCutArc c' N ℓ' i j ↔ IsCutArc c N ℓ i j := by
  simp only [IsCutArc]
  have h1 := sumEquiv_cutLabelAt hs h h' i
  have h2 := sumEquiv_cutLabelAt hs h h' j
  constructor
  · rintro ⟨hij, hj, hmin⟩
    refine ⟨hij, by omega, ?_⟩
    intro k hik hkj
    have hk := sumEquiv_cutLabelAt hs h h' k
    have := hmin k hik hkj
    omega
  · rintro ⟨hij, hj, hmin⟩
    refine ⟨hij, by omega, ?_⟩
    intro k hik hkj
    have hk := sumEquiv_cutLabelAt hs h h' k
    have := hmin k hik hkj
    omega

/-- The bijection is an isomorphism from the cut graph of `c` to the cut graph of `c'`. -/
private noncomputable def cutGraphIso (hs : IsSameContour c ℓ c' ℓ' N x)
    (h : IsLabelledContour c N ℓ) (h' : IsLabelledContour c' N ℓ') :
    (cutGraph c N ℓ) ≃g (cutGraph c' N ℓ') where
  toEquiv := sumEquiv hs h h'
  map_rel_iff' := by
    intro u v
    constructor
    · rintro ⟨i, j, harc, h | h⟩
      · rcases h with ⟨hi, hj⟩
        refine ⟨i, j, (isCutArc_iff hs h h' i j).mp harc, Or.inl ⟨?_, ?_⟩⟩
        · exact (sumEquiv hs h h').injective
            ((sumEquiv_cutVertex hs h h' i).trans hi)
        · exact (sumEquiv hs h h').injective
            ((sumEquiv_cutVertex hs h h' j).trans hj)
      · rcases h with ⟨hi, hj⟩
        refine ⟨i, j, (isCutArc_iff hs h h' i j).mp harc, Or.inr ⟨?_, ?_⟩⟩
        · exact (sumEquiv hs h h').injective
            ((sumEquiv_cutVertex hs h h' i).trans hi)
        · exact (sumEquiv hs h h').injective
            ((sumEquiv_cutVertex hs h h' j).trans hj)
    · rintro ⟨i, j, harc, h | h⟩
      · rcases h with ⟨hi, hj⟩
        refine ⟨i, j, (isCutArc_iff hs h h' i j).mpr harc, Or.inl ⟨?_, ?_⟩⟩
        · rw [← hi, sumEquiv_cutVertex hs h h' i]
        · rw [← hj, sumEquiv_cutVertex hs h h' j]
      · rcases h with ⟨hi, hj⟩
        refine ⟨i, j, (isCutArc_iff hs h h' i j).mpr harc, Or.inr ⟨?_, ?_⟩⟩
        · rw [← hi, sumEquiv_cutVertex hs h h' i]
        · rw [← hj, sumEquiv_cutVertex hs h h' j]

/-- The extended distances in the two cut graphs coincide under the bijection. -/
private theorem edist_eq_sumEquiv (hs : IsSameContour c ℓ c' ℓ' N x)
    (h : IsLabelledContour c N ℓ) (h' : IsLabelledContour c' N ℓ') (u v : V ⊕ ℕ) :
    (cutGraph c' N ℓ').edist (sumEquiv hs h h' u) (sumEquiv hs h h' v) =
      (cutGraph c N ℓ).edist u v := by
  let e : (cutGraph c N ℓ) ≃g (cutGraph c' N ℓ') := cutGraphIso hs h h'
  change (cutGraph c' N ℓ').edist (e u) (e v) = (cutGraph c N ℓ).edist u v
  apply le_antisymm
  · apply le_iInf
    intro w
    rw [← SimpleGraph.Walk.length_map (e : (cutGraph c N ℓ) →g (cutGraph c' N ℓ')) w]
    exact SimpleGraph.edist_le (w.map (e : (cutGraph c N ℓ) →g (cutGraph c' N ℓ')))
  · apply le_iInf
    intro w
    have hlen :
        ((w.map (e.symm : (cutGraph c' N ℓ') →g (cutGraph c N ℓ))).copy
          (e.symm_apply_apply u) (e.symm_apply_apply v)).length = w.length := by
      rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_map]
    calc
      (cutGraph c N ℓ).edist u v ≤
          (((w.map (e.symm : (cutGraph c' N ℓ') →g (cutGraph c N ℓ))).copy
            (e.symm_apply_apply u) (e.symm_apply_apply v)).length : ℕ∞) :=
        SimpleGraph.edist_le _
      _ = (w.length : ℕ∞) := by rw [hlen]

/-- The distances in the two cut graphs coincide under the bijection. -/
private theorem dist_eq_sumEquiv (hs : IsSameContour c ℓ c' ℓ' N x)
    (h : IsLabelledContour c N ℓ) (h' : IsLabelledContour c' N ℓ') (u v : V ⊕ ℕ) :
    (cutGraph c' N ℓ').dist (sumEquiv hs h h' u) (sumEquiv hs h h' v) =
      (cutGraph c N ℓ).dist u v := by
  unfold SimpleGraph.dist
  rw [edist_eq_sumEquiv hs h h' u v]

/-- The bijection sends the right boundary to the right boundary. -/
private theorem sumEquiv_cutRight (hs : IsSameContour c ℓ c' ℓ' N x)
    (h : IsLabelledContour c N ℓ) (h' : IsLabelledContour c' N ℓ') (r : ℕ) :
    sumEquiv hs h h' (cutRight c N r) = cutRight c' N r :=
  sumEquiv_cutVertex hs h h' (N + r)

/-- The bijection sends the left boundary to the left boundary. -/
private theorem sumEquiv_cutLeft (hs : IsSameContour c ℓ c' ℓ' N x)
    (h : IsLabelledContour c N ℓ) (h' : IsLabelledContour c' N ℓ') (r : ℕ) :
    sumEquiv hs h h' (cutLeft c N ℓ r) = cutLeft c' N ℓ' r := by
  unfold cutLeft
  have hset : {p | cutLabelAt c N ℓ p = ℓ (c 0) - r} =
      {p | cutLabelAt c' N ℓ' p = ℓ' (c' 0) - r} := by
    ext p
    simp only [Set.mem_ofPred_eq]
    rw [sumEquiv_cutLabelAt hs h h' p]
    have h0 := hs.label_eq 0 (Nat.zero_le N)
    constructor <;> intro hp <;> omega
  rw [hset]
  exact sumEquiv_cutVertex hs h h' _

/-- The bijection preserves the least element of a shifted set of integers. -/
private theorem isLeast_range_add_iff (f : V → ℤ) (g : V' → ℤ) (e : V ≃ V') (x a : ℤ)
    (he : ∀ v, g (e v) = f v + x) :
    IsLeast (Set.range g) (a + x) ↔ IsLeast (Set.range f) a := by
  constructor
  · rintro ⟨hmem, hle⟩
    constructor
    · rcases hmem with ⟨v', hv'⟩
      obtain ⟨v, rfl⟩ := e.surjective v'
      rw [he v] at hv'
      exact ⟨v, by omega⟩
    · intro z hz
      rcases hz with ⟨v, rfl⟩
      have hge : a + x ≤ g (e v) := hle ⟨e v, rfl⟩
      rw [he v] at hge
      omega
  · rintro ⟨hmem, hle⟩
    constructor
    · rcases hmem with ⟨v, hv⟩
      exact ⟨e v, by rw [he v, hv]⟩
    · intro z hz
      rcases hz with ⟨v', rfl⟩
      obtain ⟨v, rfl⟩ := e.surjective v'
      rw [he v]
      have := hle ⟨v, rfl⟩
      omega

/-- The cut graphs have the same distances between the two boundaries. -/
theorem dist_cutRight_cutLeft (hs : IsSameContour c ℓ c' ℓ' N x)
    (h : IsLabelledContour c N ℓ) (h' : IsLabelledContour c' N ℓ') (r s : ℕ) :
    (cutGraph c' N ℓ').dist (cutRight c' N r) (cutLeft c' N ℓ' s) =
      (cutGraph c N ℓ).dist (cutRight c N r) (cutLeft c N ℓ s) := by
  rw [← sumEquiv_cutRight hs h h' r, ← sumEquiv_cutLeft hs h h' s]
  exact dist_eq_sumEquiv hs h h' (cutRight c N r) (cutLeft c N ℓ s)

/-- The two contours have the same depth. -/
theorem isDepth_iff (hs : IsSameContour c ℓ c' ℓ' N x)
    (h : IsLabelledContour c N ℓ) (h' : IsLabelledContour c' N ℓ') {μ : ℕ} :
    IsDepth c' ℓ' μ ↔ IsDepth c ℓ μ := by
  unfold IsDepth
  have h0 : ℓ' (c' 0) = ℓ (c 0) + x := hs.label_eq 0 (Nat.zero_le N)
  have hshift : ℓ' (c' 0) - (μ : ℤ) = (ℓ (c 0) - (μ : ℤ)) + x := by omega
  rw [hshift]
  exact isLeast_range_add_iff ℓ ℓ' (vertexEquiv hs h h') x (ℓ (c 0) - (μ : ℤ))
    (label_vertexEquiv hs h h')

/-- The confluence at the left boundary is the same for the two contours. -/
theorem isLeftConfluent_iff (hs : IsSameContour c ℓ c' ℓ' N x)
    (h : IsLabelledContour c N ℓ) (h' : IsLabelledContour c' N ℓ')
    {μ Q B C₁ C₂ δ : ℕ} :
    IsLeftConfluent c' N ℓ' μ Q B C₁ C₂ δ ↔
      IsLeftConfluent c N ℓ μ Q B C₁ C₂ δ := by
  constructor
  · intro H
    refine ⟨?_, ?_⟩
    · intro y i hy hQi hiB
      have h0 := hs.label_eq 0 (Nat.zero_le N)
      have hlabel := sumEquiv_cutLabel hs h h' y
      have hy' : cutLabel c' ℓ' (sumEquiv hs h h' y) ≤
          ℓ' (c' 0) - (μ : ℤ) + (C₁ : ℤ) := by
        rw [hlabel, h0]
        omega
      have hdist := H.dist_add_le (sumEquiv hs h h' y) i hy' hQi hiB
      rw [← sumEquiv_cutLeft hs h h' (μ - Q),
        ← sumEquiv_cutLeft hs h h' (μ - i)] at hdist
      rw [dist_eq_sumEquiv hs h h' y (cutLeft c N ℓ (μ - Q)),
        dist_eq_sumEquiv hs h h' y (cutLeft c N ℓ (μ - i))] at hdist
      exact hdist
    · intro i' i hC1 hB' hQi hiB
      have hdist := H.add_le_dist i' i hC1 hB' hQi hiB
      rw [← sumEquiv_cutRight hs h h' (μ - i'),
        ← sumEquiv_cutLeft hs h h' (μ - i)] at hdist
      rw [dist_eq_sumEquiv hs h h' (cutRight c N (μ - i'))
        (cutLeft c N ℓ (μ - i))] at hdist
      exact hdist
  · intro H
    refine ⟨?_, ?_⟩
    · intro y' i hy' hQi hiB
      obtain ⟨y, rfl⟩ := (sumEquiv hs h h').surjective y'
      have h0 := hs.label_eq 0 (Nat.zero_le N)
      have hlabel := sumEquiv_cutLabel hs h h' y
      have hy : cutLabel c ℓ y ≤ ℓ (c 0) - (μ : ℤ) + (C₁ : ℤ) := by
        rw [hlabel, h0] at hy'
        omega
      have hdist := H.dist_add_le y i hy hQi hiB
      rw [← sumEquiv_cutLeft hs h h' (μ - Q),
        ← sumEquiv_cutLeft hs h h' (μ - i)]
      rw [dist_eq_sumEquiv hs h h' y (cutLeft c N ℓ (μ - Q)),
        dist_eq_sumEquiv hs h h' y (cutLeft c N ℓ (μ - i))]
      exact hdist
    · intro i' i hC1 hB' hQi hiB
      have hdist := H.add_le_dist i' i hC1 hB' hQi hiB
      rw [← sumEquiv_cutRight hs h h' (μ - i'),
        ← sumEquiv_cutLeft hs h h' (μ - i)]
      rw [dist_eq_sumEquiv hs h h' (cutRight c N (μ - i'))
        (cutLeft c N ℓ (μ - i))]
      exact hdist

/-- The confluence at the right boundary is the same for the two contours. -/
theorem isRightConfluent_iff (hs : IsSameContour c ℓ c' ℓ' N x)
    (h : IsLabelledContour c N ℓ) (h' : IsLabelledContour c' N ℓ')
    {μ Q B C₁ C₂ δ : ℕ} :
    IsRightConfluent c' N ℓ' μ Q B C₁ C₂ δ ↔
      IsRightConfluent c N ℓ μ Q B C₁ C₂ δ := by
  constructor
  · intro H
    refine ⟨?_, ?_⟩
    · intro y i hy hQi hiB
      have h0 := hs.label_eq 0 (Nat.zero_le N)
      have hlabel := sumEquiv_cutLabel hs h h' y
      have hy' : cutLabel c' ℓ' (sumEquiv hs h h' y) ≤
          ℓ' (c' 0) - (μ : ℤ) + (C₁ : ℤ) := by
        rw [hlabel, h0]
        omega
      have hdist := H.dist_add_le (sumEquiv hs h h' y) i hy' hQi hiB
      rw [← sumEquiv_cutRight hs h h' (μ - Q),
        ← sumEquiv_cutRight hs h h' (μ - i)] at hdist
      rw [dist_eq_sumEquiv hs h h' y (cutRight c N (μ - Q)),
        dist_eq_sumEquiv hs h h' y (cutRight c N (μ - i))] at hdist
      exact hdist
    · intro i' i hC1 hB' hQi hiB
      have hdist := H.add_le_dist i' i hC1 hB' hQi hiB
      rw [← sumEquiv_cutLeft hs h h' (μ - i'),
        ← sumEquiv_cutRight hs h h' (μ - i)] at hdist
      rw [dist_eq_sumEquiv hs h h' (cutLeft c N ℓ (μ - i'))
        (cutRight c N (μ - i))] at hdist
      exact hdist
  · intro H
    refine ⟨?_, ?_⟩
    · intro y' i hy' hQi hiB
      obtain ⟨y, rfl⟩ := (sumEquiv hs h h').surjective y'
      have h0 := hs.label_eq 0 (Nat.zero_le N)
      have hlabel := sumEquiv_cutLabel hs h h' y
      have hy : cutLabel c ℓ y ≤ ℓ (c 0) - (μ : ℤ) + (C₁ : ℤ) := by
        rw [hlabel, h0] at hy'
        omega
      have hdist := H.dist_add_le y i hy hQi hiB
      rw [← sumEquiv_cutRight hs h h' (μ - Q),
        ← sumEquiv_cutRight hs h h' (μ - i)]
      rw [dist_eq_sumEquiv hs h h' y (cutRight c N (μ - Q)),
        dist_eq_sumEquiv hs h h' y (cutRight c N (μ - i))]
      exact hdist
    · intro i' i hC1 hB' hQi hiB
      have hdist := H.add_le_dist i' i hC1 hB' hQi hiB
      rw [← sumEquiv_cutLeft hs h h' (μ - i'),
        ← sumEquiv_cutRight hs h h' (μ - i)]
      rw [dist_eq_sumEquiv hs h h' (cutLeft c N ℓ (μ - i'))
        (cutRight c N (μ - i))]
      exact hdist

/-- The two contours are gates for the same parameters. -/
theorem isGate_iff (hs : IsSameContour c ℓ c' ℓ' N x)
    (h : IsLabelledContour c N ℓ) (h' : IsLabelledContour c' N ℓ') {μ A B m : ℕ} :
    IsGate c' N ℓ' μ A B m ↔ IsGate c N ℓ μ A B m := by
  unfold IsGate
  constructor <;> intro H i' i hAi' hBi' hAi hBi
  · rw [← dist_cutRight_cutLeft hs h h' (μ - i') (μ - i)]
    exact H i' i hAi' hBi' hAi hBi
  · rw [dist_cutRight_cutLeft hs h h' (μ - i') (μ - i)]
    exact H i' i hAi' hBi' hAi hBi

end IsSameContour

/-- **The contour of a grafted tree** is a part of the contour of the whole tree. -/
theorem IncrementTree.isSameContour_graft (T J : IncrementTree) {p : ℕ}
    (hp : p ≤ 2 * T.numNodes) :
    IsSameContour (cornerVertex J.plane) J.vertexLabel
      (contourSegment (cornerVertex (graft T p J).plane) p (2 * J.numNodes))
      ((graft T p J).vertexLabel ∘ Subtype.val) (2 * J.numNodes)
      ((T.contourLabels 0).getD p 0) := by
  set S := graft T p J with hS
  have hSN : 2 * S.numNodes = 2 * T.numNodes + 2 * J.numNodes := by
    rw [hS, IncrementTree.numNodes_graft]
    omega
  have hheight : ∀ q ≤ 2 * J.numNodes,
      (S.contourHeights 0).getD (p + q) 0 =
        (T.contourHeights 0).getD p 0 + (J.contourHeights 0).getD q 0 := by
    intro q hq
    have hi : p + q ≤ 2 * (T.numNodes + J.numNodes) := by omega
    have h := IncrementTree.getD_contourHeights_graft T J hp hi
    rw [ite_eq_right (by omega : ¬ p + q < p),
      ite_eq_left (by omega : p + q ≤ p + 2 * J.numNodes),
      Nat.add_sub_cancel_left] at h
    exact h
  have hlabel : ∀ q ≤ 2 * J.numNodes,
      (S.contourLabels 0).getD (p + q) 0 =
        (T.contourLabels 0).getD p 0 + (J.contourLabels 0).getD q 0 := by
    intro q hq
    have hi : p + q ≤ 2 * (T.numNodes + J.numNodes) := by omega
    have h := IncrementTree.getD_contourLabels_graft T J hp hi
    rw [ite_eq_right (by omega : ¬ p + q < p),
      ite_eq_left (by omega : p + q ≤ p + 2 * J.numNodes),
      Nat.add_sub_cancel_left] at h
    exact h
  refine ⟨?_, ?_⟩
  · intro q q' hq hq'
    have hqS : p + q ≤ 2 * S.numNodes := by omega
    have hq'S : p + q' ≤ 2 * S.numNodes := by omega
    have hseg : (contourSegment (cornerVertex S.plane) p (2 * J.numNodes) q =
        contourSegment (cornerVertex S.plane) p (2 * J.numNodes) q') ↔
        cornerVertex S.plane (p + q) = cornerVertex S.plane (p + q') := by
      constructor
      · intro h
        have hval := congrArg Subtype.val h
        rw [coe_contourSegment (cornerVertex S.plane) p hq,
          coe_contourSegment (cornerVertex S.plane) p hq'] at hval
        exact hval
      · intro h
        apply Subtype.ext
        rw [coe_contourSegment (cornerVertex S.plane) p hq,
          coe_contourSegment (cornerVertex S.plane) p hq']
        exact h
    rw [hseg]
    rcases le_total q q' with hle | hle
    · have hJ := IncrementTree.cornerVertex_eq_iff J hle hq'
      have hSiff := IncrementTree.cornerVertex_eq_iff S
        (Nat.add_le_add_left hle p) hq'S
      rw [hJ, hSiff]
      constructor
      · rintro ⟨hH, hmin⟩
        refine ⟨?_, ?_⟩
        · have h1 := hheight q hq
          have h2 := hheight q' hq'
          rw [h1, h2]
          omega
        · intro k hpk hkq'
          let l := k - p
          have hlq : q ≤ l := by omega
          have hlq' : l ≤ q' := by omega
          have hl : l ≤ 2 * J.numNodes := le_trans hlq' hq'
          have hk_eq : k = p + l := by omega
          have h1 := hheight q hq
          have h2 := hheight l hl
          have hminl := hmin l hlq hlq'
          rw [hk_eq, h1, h2]
          omega
      · rintro ⟨hH, hmin⟩
        refine ⟨?_, ?_⟩
        · have h1 := hheight q hq
          have h2 := hheight q' hq'
          rw [h1, h2] at hH
          omega
        · intro l hql hlq'
          have hl : l ≤ 2 * J.numNodes := le_trans hlq' hq'
          have h1 := hheight q hq
          have h2 := hheight l hl
          have hminl := hmin (p + l) (by omega) (by omega)
          rw [h1, h2] at hminl
          omega
    · have hJ := IncrementTree.cornerVertex_eq_iff J hle hq
      have hSiff := IncrementTree.cornerVertex_eq_iff S
        (Nat.add_le_add_left hle p) hqS
      have hJq : (cornerVertex J.plane q = cornerVertex J.plane q') ↔
          (cornerVertex J.plane q' = cornerVertex J.plane q) := eq_comm
      have hSq : (cornerVertex S.plane (p + q) = cornerVertex S.plane (p + q')) ↔
          (cornerVertex S.plane (p + q') = cornerVertex S.plane (p + q)) := eq_comm
      rw [hJq, hJ, hSq, hSiff]
      constructor
      · rintro ⟨hH, hmin⟩
        refine ⟨?_, ?_⟩
        · have h1 := hheight q' hq'
          have h2 := hheight q hq
          rw [h1, h2]
          omega
        · intro k hpk hkq
          let l := k - p
          have hlq' : q' ≤ l := by omega
          have hlq : l ≤ q := by omega
          have hl : l ≤ 2 * J.numNodes := le_trans hlq hq
          have hk_eq : k = p + l := by omega
          have h1 := hheight q' hq'
          have h2 := hheight l hl
          have hminl := hmin l hlq' hlq
          rw [hk_eq, h1, h2]
          omega
      · rintro ⟨hH, hmin⟩
        refine ⟨?_, ?_⟩
        · have h1 := hheight q' hq'
          have h2 := hheight q hq
          rw [h1, h2] at hH
          omega
        · intro l hq'l hlq
          have hl : l ≤ 2 * J.numNodes := le_trans hlq hq
          have h1 := hheight q' hq'
          have h2 := hheight l hl
          have hminl := hmin (p + l) (by omega) (by omega)
          rw [h1, h2] at hminl
          omega
  · intro q hq
    have hqS : p + q ≤ 2 * S.numNodes := by omega
    have hval : ((contourSegment (cornerVertex S.plane) p (2 * J.numNodes) q : _) :
        S.plane.Vertex) = cornerVertex S.plane (p + q) :=
      coe_contourSegment (cornerVertex S.plane) p hq
    change S.vertexLabel ((contourSegment (cornerVertex S.plane) p (2 * J.numNodes) q :
      _)) = J.vertexLabel (cornerVertex J.plane q) + (T.contourLabels 0).getD p 0
    rw [hval, IncrementTree.vertexLabel_cornerVertex,
      IncrementTree.vertexLabel_cornerVertex]
    rw [hlabel q hq]
    omega

end BrownianMap

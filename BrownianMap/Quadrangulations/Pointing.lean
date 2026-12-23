/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Quadrangulations.BinaryMobile
public import BrownianMap.Quadrangulations.MobileQuadrangulation
public import BrownianMap.Quadrangulations.CornerTable
import all BGW.RandomMaps.LabelledMobileAuxContour
import all BGW.RandomMaps.LabelledMobileAuxReconstruction

/-!
# Pointing quadrangulations

The graph coded by the BDG/JS mobile of a tree with increments is the corner graph of the tree,
and exchanging the distinguished vertex of a quadrangulation with a uniform vertex multiplies the
sum of the values of isomorphism-invariant functions on pointed graphs by the number of vertices.
-/

@[expose] public section

open BGW BGW.PlaneTree BGW.RandomMaps
open scoped ENNReal

namespace BrownianMap

private theorem pointing_cornerVertex_val_eq (t : PlaneTree) {i : ℕ}
    (hi : i < t.vertexContour.length) :
    (cornerVertex t i).1 = t.vertexContour[i] := by
  simp [cornerVertex, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

private theorem pointing_cornerVertex_eq_leaf (S : IncrementTree) (L : WellLabelledPlaneTree)
    (v : LeafVertex L.tree ≃ S.plane.Vertex)
    (hv : ∀ j : Fin L.tree.size,
      S.plane.vertexContour[j.1]? = some (v (rightmostLeafProjection L j)).1)
    (j : Fin L.tree.size) :
    cornerVertex S.plane j.1 = v (rightmostLeafProjection L j) := by
  apply Subtype.ext
  simp only [cornerVertex]
  have h := hv j
  rw [List.getD_eq_getElem?_getD, h]
  rfl

private theorem pointing_size_corner {n : ℕ} (S : IncrementTree) (hS : S.numNodes = n) :
    2 * (S.plane.size - 1) = 2 * n := by
  rw [IncrementTree.size_plane]
  omega

private theorem pointing_sizeL {n : ℕ} (L : WellLabelledPlaneTree)
    (hL : L.tree.size = 2 * n + 1) : L.tree.size - 1 = 2 * n := by
  omega

private def pointing_leafIndex (L : WellLabelledPlaneTree)
    (j : Fin (L.tree.size - 1)) : Fin L.tree.size :=
  ⟨j.1, by have hj := j.2; omega⟩

private def pointing_a {n : ℕ} (L : WellLabelledPlaneTree)
    (hL : L.tree.size = 2 * n + 1) (i : Fin (2 * n)) : Fin (L.tree.size - 1) :=
  ⟨i.1, by rw [pointing_sizeL L hL]; exact i.2⟩

private noncomputable def pointing_b {n : ℕ} (S : IncrementTree) (L : WellLabelledPlaneTree)
    (hL : L.tree.size = 2 * n + 1) (i : Fin (2 * n)) : Option S.plane.Vertex :=
  match bdgjsSuccessor L (pointing_a L hL i) with
  | some j => some (cornerVertex S.plane j.1)
  | none => none

private theorem pointing_b_spec_some {n : ℕ} (S : IncrementTree) (hS : S.numNodes = n)
    (L : WellLabelledPlaneTree) (hL : L.tree.size = 2 * n + 1) (hLm : L = S.mobile)
    (i : Fin (2 * n)) (j : Fin (L.tree.size - 1))
    (hsucc : bdgjsSuccessor L (pointing_a L hL i) = some j) :
    IsCornerTarget S.vertexLabel i.1 (some (cornerVertex S.plane j.1)) := by
  subst hLm
  obtain ⟨m, hm, hjmod, hjlab, hmin⟩ :=
    (IncrementTree.bdgjsSuccessor_mobile_eq_some_iff S (pointing_a S.mobile hL i) j).mp hsucc
  have hN := pointing_size_corner S hS
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have hm2 : m ≤ 2 * S.numNodes := (Finset.mem_Icc.mp hm).2
  have hjmod' : (i.1 + m) % (2 * n) = j.1 := by
    simpa [hS, pointing_a] using hjmod.symm
  refine ⟨m, Finset.mem_Icc.mpr ⟨hm1, by omega⟩, ?_, ?_, ?_⟩
  · show cornerVertex S.plane ((i.1 + m) % (2 * (S.plane.size - 1))) =
      cornerVertex S.plane j.1
    rw [hN, hjmod']
  · show S.vertexLabel (cornerVertex S.plane j.1) =
      S.vertexLabel (cornerVertex S.plane i.1) - 1
    rw [IncrementTree.vertexLabel_cornerVertex, IncrementTree.vertexLabel_cornerVertex]
    exact hjlab
  · intro k hk
    show S.vertexLabel (cornerVertex S.plane i.1) ≤
      S.vertexLabel (cornerVertex S.plane ((i.1 + k) % (2 * (S.plane.size - 1))))
    rw [IncrementTree.vertexLabel_cornerVertex, IncrementTree.vertexLabel_cornerVertex, hN]
    simpa [hS, pointing_a] using hmin k hk

private theorem pointing_b_spec_none {n : ℕ} (S : IncrementTree) (_hS : S.numNodes = n)
    (L : WellLabelledPlaneTree) (hL : L.tree.size = 2 * n + 1) (hLm : L = S.mobile)
    (i : Fin (2 * n))
    (hsucc : bdgjsSuccessor L (pointing_a L hL i) = none) :
    IsCornerTarget S.vertexLabel i.1 none := by
  subst hLm
  have hnone :=
    (IncrementTree.bdgjsSuccessor_mobile_eq_none_iff S (pointing_a S.mobile hL i)).mp hsucc
  intro v
  have hmem : v.1 ∈ S.plane.vertexContour :=
    (PlaneTree.mem_vertexContour_iff S.plane v.1).mpr v.2
  have hmemlab : S.vertexLabel v ∈ S.contourLabels 0 := by
    rw [← IncrementTree.map_labelAt_vertexContour S 0]
    exact List.mem_map.mpr ⟨v.1, hmem, rfl⟩
  have hle := hnone (S.vertexLabel v) hmemlab
  rw [IncrementTree.vertexLabel_cornerVertex]
  simpa [pointing_a] using hle

private theorem pointing_b_isCornerTarget {n : ℕ} (S : IncrementTree) (hS : S.numNodes = n)
    (L : WellLabelledPlaneTree) (hL : L.tree.size = 2 * n + 1) (hLm : L = S.mobile)
    (i : Fin (2 * n)) :
    IsCornerTarget S.vertexLabel i.1 (pointing_b S L hL i) := by
  unfold pointing_b
  cases hsucc : bdgjsSuccessor L (pointing_a L hL i) with
  | some j => exact pointing_b_spec_some S hS L hL hLm i j hsucc
  | none => exact pointing_b_spec_none S hS L hL hLm i hsucc

private theorem pointing_isCornerTarget_unique {n : ℕ} (S : IncrementTree) (hS : S.numNodes = n)
    (L : WellLabelledPlaneTree) (hL : L.tree.size = 2 * n + 1) (hLm : L = S.mobile)
    (i : Fin (2 * n)) {b : Option S.plane.Vertex}
    (hb : IsCornerTarget S.vertexLabel i.1 b) :
    b = pointing_b S L hL i := by
  subst hLm
  have hNnodes : 2 * (S.plane.size - 1) = 2 * S.numNodes := by
    rw [IncrementTree.size_plane]
    omega
  cases b with
  | none =>
    cases hsucc : bdgjsSuccessor S.mobile (pointing_a S.mobile hL i) with
    | none =>
      unfold pointing_b
      rw [hsucc]
    | some j =>
      exfalso
      obtain ⟨_, _, _, hlabel, _⟩ :=
        pointing_b_spec_some S hS S.mobile hL rfl i j hsucc
      have hle := hb (cornerVertex S.plane j.1)
      omega
  | some v =>
    obtain ⟨m, hm, hv, hlabel, hmin⟩ := hb
    cases hsucc : bdgjsSuccessor S.mobile (pointing_a S.mobile hL i) with
    | none =>
      exfalso
      have hle := pointing_b_spec_none S hS S.mobile hL rfl i hsucc v
      omega
    | some j =>
      obtain ⟨mj, hmj, hjmod, hjlab, hminj⟩ :=
        (IncrementTree.bdgjsSuccessor_mobile_eq_some_iff S (pointing_a S.mobile hL i) j).mp hsucc
      have hmN : m ∈ Finset.Icc 1 (2 * S.numNodes) := by
        rw [Finset.mem_Icc]
        constructor
        · exact (Finset.mem_Icc.mp hm).1
        · have := (Finset.mem_Icc.mp hm).2
          omega
      have hminN : ∀ k < m, S.vertexLabel (cornerVertex S.plane i.1) ≤
          S.vertexLabel (cornerVertex S.plane ((i.1 + k) % (2 * S.numNodes))) := by
        intro k hk
        have h := hmin k hk
        rw [← hNnodes]
        exact h
      have hjmod' : j.1 = (i.1 + mj) % (2 * S.numNodes) := by
        simpa [pointing_a] using hjmod
      have hjlab' : (S.contourLabels 0).getD j.1 0 =
          (S.contourLabels 0).getD i.1 0 - 1 := by
        simpa [pointing_a] using hjlab
      have hminj' : ∀ k < mj, (S.contourLabels 0).getD i.1 0 ≤
          (S.contourLabels 0).getD ((i.1 + k) % (2 * S.numNodes)) 0 := by
        intro k hk
        simpa [pointing_a] using hminj k hk
      have hm_eq : m = mj := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle := hminj' m hlt
          have hvc : cornerVertex S.plane ((i.1 + m) % (2 * S.numNodes)) = v := by
            rw [← hNnodes]
            exact hv
          have hlab_m : (S.contourLabels 0).getD ((i.1 + m) % (2 * S.numNodes)) 0 =
              (S.contourLabels 0).getD i.1 0 - 1 := by
            rw [← IncrementTree.vertexLabel_cornerVertex S ((i.1 + m) % (2 * S.numNodes))]
            rw [hvc]
            rw [hlabel]
            rw [IncrementTree.vertexLabel_cornerVertex S i.1]
          omega
        · have hle := hminN mj hgt
          rw [IncrementTree.vertexLabel_cornerVertex,
            IncrementTree.vertexLabel_cornerVertex] at hle
          have hmodule : (i.1 + mj) % (2 * S.numNodes) = j.1 := hjmod'.symm
          have hlab_mj : (S.contourLabels 0).getD ((i.1 + mj) % (2 * S.numNodes)) 0 =
              (S.contourLabels 0).getD i.1 0 - 1 := by
            rw [hmodule]
            exact hjlab'
          omega
      have hvj : v = cornerVertex S.plane j.1 := by
        rw [← hv, hNnodes, hm_eq]
        congr 1
        exact hjmod'.symm
      unfold pointing_b
      rw [hsucc]
      simp [hvj]

end BrownianMap

namespace BrownianMap

private noncomputable def pointing_phi {n : ℕ} (S : IncrementTree)
    (L : WellLabelledPlaneTree) (R : RawOrientedPointedMap (2 * n))
    (v : LeafVertex L.tree ≃ {w : OrbitClass R.rotation.vertex // w ≠ R.point})
    (v' : LeafVertex L.tree ≃ S.plane.Vertex) :
    OrbitClass R.rotation.vertex ≃ Option S.plane.Vertex := by
  classical
  exact (Equiv.optionSubtypeNe R.point).symm.trans (Equiv.optionCongr (v.symm.trans v'))

private theorem pointing_phi_point {n : ℕ} (S : IncrementTree)
    (L : WellLabelledPlaneTree) (R : RawOrientedPointedMap (2 * n))
    (v : LeafVertex L.tree ≃ {w : OrbitClass R.rotation.vertex // w ≠ R.point})
    (v' : LeafVertex L.tree ≃ S.plane.Vertex) :
    pointing_phi S L R v v' R.point = none := by
  classical
  simp [pointing_phi]

private theorem pointing_phi_leaf {n : ℕ} (S : IncrementTree)
    (L : WellLabelledPlaneTree) (R : RawOrientedPointedMap (2 * n))
    (v : LeafVertex L.tree ≃ {w : OrbitClass R.rotation.vertex // w ≠ R.point})
    (v' : LeafVertex L.tree ≃ S.plane.Vertex)
    (leaf : LeafVertex L.tree) :
    pointing_phi S L R v v' (v leaf).1 = some (v' leaf) := by
  classical
  change Equiv.optionCongr (v.symm.trans v')
    ((Equiv.optionSubtypeNe R.point).symm (v leaf).1) = some (v' leaf)
  rw [Equiv.optionCongr_apply, Equiv.optionSubtypeNe_symm_of_ne (v leaf).2]
  simp only [Option.map_some, Equiv.trans_apply]
  congr 2
  exact v.symm_apply_apply leaf

private theorem pointing_eq_or_edge_of_sameCycle {m : ℕ} (R : RawOrientedPointedMap m)
    {a b : Fin (2 * m)}
    (h : R.rotation.edge.SameCycle a b) :
    b = a ∨ b = R.rotation.edge a := by
  have hsymm : ∀ x : Fin (2 * m), R.rotation.edge⁻¹ x = R.rotation.edge x := by
    intro x
    apply R.rotation.edge.injective
    change R.rotation.edge (R.rotation.edge.symm x) = R.rotation.edge (R.rotation.edge x)
    rw [R.rotation.edge.apply_symm_apply, R.rotation.edge_involutive]
  have hpow : ∀ (k : ℤ) (x : Fin (2 * m)),
      (R.rotation.edge ^ k) x = x ∨ (R.rotation.edge ^ k) x = R.rotation.edge x := by
    intro k
    induction k using Int.induction_on with
    | zero =>
      intro x
      left
      simp
    | succ k ih =>
      intro x
      rw [zpow_add_one, Equiv.Perm.mul_apply]
      rcases ih (R.rotation.edge x) with h' | h'
      · right
        exact h'
      · left
        rw [h', R.rotation.edge_involutive]
    | pred k ih =>
      intro x
      rw [zpow_sub_one, Equiv.Perm.mul_apply, hsymm x]
      rcases ih (R.rotation.edge x) with h' | h'
      · right
        exact h'
      · left
        rw [h', R.rotation.edge_involutive]
  obtain ⟨k, hk⟩ := h
  rcases hpow k a with h' | h'
  · left
    rw [← hk, h']
  · right
    rw [← hk, h']

private theorem pointing_dart_cases {m : ℕ} (R : RawOrientedPointedMap m)
    (e : Fin m ≃ OrbitClass R.rotation.edge)
    (he : ∀ i, e i = orbit R.rotation.edge (bdgjsSourceDart R i))
    (d : Fin (2 * m)) :
    ∃ i : Fin m, d = bdgjsSourceDart R i ∨
      d = R.rotation.edge (bdgjsSourceDart R i) := by
  obtain ⟨i, hi⟩ := e.surjective (orbit R.rotation.edge d)
  have horb : orbit R.rotation.edge d =
      orbit R.rotation.edge (bdgjsSourceDart R i) := by
    rw [← hi, he i]
  have hsc : R.rotation.edge.SameCycle d (bdgjsSourceDart R i) := Quotient.exact horb
  rcases pointing_eq_or_edge_of_sameCycle R hsc with h' | h'
  · refine ⟨i, Or.inl ?_⟩
    exact h'.symm
  · refine ⟨i, Or.inr ?_⟩
    calc
      d = R.rotation.edge (R.rotation.edge d) := (R.rotation.edge_involutive d).symm
      _ = R.rotation.edge (bdgjsSourceDart R i) := by rw [h']

private theorem pointing_phi_of_source_target {n : ℕ} (S : IncrementTree)
    (hS : S.numNodes = n) (L : WellLabelledPlaneTree) (hL : L.tree.size = 2 * n + 1)
    (hLm : L = S.mobile) (R : RawOrientedPointedMap (2 * n))
    (v' : LeafVertex L.tree ≃ S.plane.Vertex)
    (hv' : ∀ j : Fin L.tree.size,
      S.plane.vertexContour[j.1]? = some (v' (rightmostLeafProjection L j)).1)
    (v : LeafVertex L.tree ≃ {w : OrbitClass R.rotation.vertex // w ≠ R.point})
    (e : Fin (2 * n) ≃ OrbitClass R.rotation.edge)
    (he : ∀ i, e i = orbit R.rotation.edge (bdgjsSourceDart R i))
    (hedge : ∀ i : Fin (2 * n),
      let d := bdgjsSourceDart R i
      let a := pointing_a L hL i
      let source := (v (rightmostLeafProjection L (pointing_leafIndex L a))).1
      let target := match bdgjsSuccessor L a with
        | some j => (v (rightmostLeafProjection L (pointing_leafIndex L j))).1
        | none => R.point
      e i = orbit R.rotation.edge d ∧
        orbit R.rotation.vertex d = source ∧
        orbit R.rotation.vertex (R.rotation.edge d) = target) :
    ∃ f : mapSimpleGraph R.rotation ≃g cornerGraph S.plane S.vertexLabel, f R.point = none := by
  classical
  let φ : OrbitClass R.rotation.vertex ≃ Option S.plane.Vertex :=
    pointing_phi S L R v v'
  have hφp : φ R.point = none := pointing_phi_point S L R v v'
  have hN := pointing_size_corner S hS
  have hsource : ∀ i : Fin (2 * n),
      φ (orbit R.rotation.vertex (bdgjsSourceDart R i)) =
        some (cornerVertex S.plane i.1) := by
    intro i
    let leaf := rightmostLeafProjection L (pointing_leafIndex L (pointing_a L hL i))
    have hsrc : orbit R.rotation.vertex (bdgjsSourceDart R i) = (v leaf).1 := by
      have h := (hedge i).2.1
      simpa [leaf] using h
    have hvleaf : v' leaf = cornerVertex S.plane i.1 := by
      have h := pointing_cornerVertex_eq_leaf S L v' hv'
        (pointing_leafIndex L (pointing_a L hL i))
      simpa [leaf, pointing_a, pointing_leafIndex] using h.symm
    calc
      φ (orbit R.rotation.vertex (bdgjsSourceDart R i)) = φ (v leaf).1 := by rw [hsrc]
      _ = some (v' leaf) := pointing_phi_leaf S L R v v' leaf
      _ = some (cornerVertex S.plane i.1) := by rw [hvleaf]
  have htarget : ∀ i : Fin (2 * n),
      φ (orbit R.rotation.vertex (R.rotation.edge (bdgjsSourceDart R i))) =
        pointing_b S L hL i := by
    intro i
    have h := (hedge i).2.2
    have htrg : orbit R.rotation.vertex (R.rotation.edge (bdgjsSourceDart R i)) =
        match bdgjsSuccessor L (pointing_a L hL i) with
        | some j => (v (rightmostLeafProjection L (pointing_leafIndex L j))).1
        | none => R.point := by
      exact h
    rw [htrg]
    unfold pointing_b
    cases hsucc : bdgjsSuccessor L (pointing_a L hL i) with
    | none =>
      rw [pointing_phi_point]
    | some j =>
      let leaf := rightmostLeafProjection L (pointing_leafIndex L j)
      have hvleaf : v' leaf = cornerVertex S.plane j.1 := by
        have h' := pointing_cornerVertex_eq_leaf S L v' hv' (pointing_leafIndex L j)
        simpa [leaf, pointing_leafIndex] using h'.symm
      rw [pointing_phi_leaf S L R v v' leaf, hvleaf]
  refine ⟨{ toEquiv := φ, map_rel_iff' := ?_ }, ?_⟩
  · intro x y
    constructor
    · intro hcorner
      obtain ⟨i, hi, hcase⟩ :=
        (isCornerGraph_cornerGraph S.plane S.vertexLabel _ _).mp hcorner
      have hiN : i < 2 * n := by
        rw [← pointing_size_corner S hS]
        exact hi
      let iF : Fin (2 * n) := ⟨i, hiN⟩
      rcases hcase with ⟨hx, hyt⟩ | ⟨hy, hxt⟩
      · have hx' : x = orbit R.rotation.vertex (bdgjsSourceDart R iF) := by
          apply φ.injective
          rw [hsource iF]
          exact hx
        have hy' : y = orbit R.rotation.vertex (R.rotation.edge (bdgjsSourceDart R iF)) := by
          apply φ.injective
          rw [htarget iF]
          exact pointing_isCornerTarget_unique S hS L hL hLm iF hyt
        rw [hx', hy']
        exact ⟨bdgjsSourceDart R iF, rfl, rfl⟩
      · have hy' : y = orbit R.rotation.vertex (bdgjsSourceDart R iF) := by
          apply φ.injective
          rw [hsource iF]
          exact hy
        have hx' : x = orbit R.rotation.vertex (R.rotation.edge (bdgjsSourceDart R iF)) := by
          apply φ.injective
          rw [htarget iF]
          exact pointing_isCornerTarget_unique S hS L hL hLm iF hxt
        rw [hx', hy']
        refine ⟨R.rotation.edge (bdgjsSourceDart R iF), rfl, ?_⟩
        rw [R.rotation.edge_involutive]
    · rintro ⟨d, rfl, rfl⟩
      obtain ⟨i, hd | hd⟩ := pointing_dart_cases R e he d
      · have hi : i.1 < 2 * (S.plane.size - 1) := by
          rw [pointing_size_corner S hS]
          exact i.2
        rw [hd, hsource i, htarget i]
        exact (isCornerGraph_cornerGraph S.plane S.vertexLabel _ _).mpr
          ⟨i.1, hi, Or.inl ⟨rfl, pointing_b_isCornerTarget S hS L hL hLm i⟩⟩
      · have hi : i.1 < 2 * (S.plane.size - 1) := by
          rw [pointing_size_corner S hS]
          exact i.2
        rw [hd]
        have hedge_inv : R.rotation.edge (R.rotation.edge (bdgjsSourceDart R i)) =
            bdgjsSourceDart R i := R.rotation.edge_involutive _
        rw [hedge_inv, htarget i, hsource i]
        exact (isCornerGraph_cornerGraph S.plane S.vertexLabel _ _).mpr
          ⟨i.1, hi, Or.inr ⟨rfl, pointing_b_isCornerTarget S hS L hL hLm i⟩⟩
  · exact hφp

end BrownianMap

namespace BrownianMap

/-- **The graph of the map coded by a mobile.** The graph of the quadrangulation coded by the
mobile of a labelled tree is the corner graph of the tree, and its distinguished vertex is the
extra vertex. -/
theorem IncrementTreeWithEdges.exists_iso_mapSimpleGraph {n : ℕ} (hn : 2 ≤ 2 * n + 1)
    (T : IncrementTreeWithEdges n) (ε : Bool) (R : RawOrientedPointedMap (2 * n))
    (hR : OrientedRootedPointedBipartiteMap.ofRaw R = (bdgjsMap hn T.mobileCell ε).1) :
    ∃ f : mapSimpleGraph R.rotation ≃g cornerGraph T.1.plane T.1.vertexLabel, f R.point = none := by
  obtain ⟨v', hv', _⟩ := IncrementTree.exists_leafEquiv T.1
  let v'L : LeafVertex (T.mobileCell.1).tree ≃ T.1.plane.Vertex := v'
  have hv'L : ∀ j : Fin (T.mobileCell.1).tree.size,
      T.1.plane.vertexContour[j.1]? = some (v'L (rightmostLeafProjection T.mobileCell.1 j)).1 := by
    intro j
    exact hv' j
  obtain ⟨(e : Fin (2 * n) ≃ OrbitClass R.rotation.edge), _,
    (v : LeafVertex (T.mobileCell.1).tree ≃
      {w : OrbitClass R.rotation.vertex // w ≠ R.point}),
    _, _, _, hedge, _, _⟩ := bdgjs_geometry hn T.mobileCell ε R hR
  exact pointing_phi_of_source_target T.1 T.2 T.mobileCell.1 T.mobileCell.2.1 rfl R
    v'L hv'L v e (fun i => (hedge i).1)
    (by
      intro i
      have h := hedge i
      refine ⟨h.1, ?_, ?_⟩
      · simpa [pointing_a, pointing_leafIndex] using h.2.1
      · convert h.2.2
        have hfin : (⟨i.1, _⟩ : Fin (T.mobileCell.1.tree.size - 1)) =
            pointing_a T.mobileCell.1 T.mobileCell.2.1 i := Fin.ext rfl
        rw [hfin]
        cases hsucc : bdgjsSuccessor T.mobileCell.1
            (pointing_a T.mobileCell.1 T.mobileCell.2.1 i) with
        | none => rfl
        | some j =>
            apply congrArg (fun leaf => (v leaf).1)
            apply congrArg (rightmostLeafProjection T.mobileCell.1)
            exact Fin.ext rfl)

private noncomputable def pointing_f0 {m : ℕ}
    (F : (V : Type) → SimpleGraph V → V → ℝ≥0∞) (R : RawOrientedPointedMap m) : ℝ≥0∞ :=
  F (OrbitClass R.rotation.vertex) (mapSimpleGraph R.rotation) R.point

private noncomputable def pointing_f1 {m : ℕ}
    (F : (V : Type) → SimpleGraph V → V → ℝ≥0∞) (R : RawOrientedPointedMap m) : ℝ≥0∞ :=
  ∑' w : OrbitClass R.rotation.vertex,
    F (OrbitClass R.rotation.vertex) (mapSimpleGraph R.rotation) w

private theorem pointing_iso_of_rawIso {m : ℕ} {R S : RawOrientedPointedMap m}
    (h : RawOrientedMapIso R S) :
    ∃ f : mapSimpleGraph R.rotation ≃g mapSimpleGraph S.rotation, f R.point = S.point := by
  obtain ⟨e, hα, hσ, _, hp⟩ := h
  exact ⟨vertexRotationIso e hα hσ, hp⟩

private theorem pointing_f0_iso {m : ℕ}
    (F : (V : Type) → SimpleGraph V → V → ℝ≥0∞)
    (hF : ∀ (V W : Type) (G : SimpleGraph V) (H : SimpleGraph W) (f : G ≃g H) (v : V),
      F W H (f v) = F V G v)
    {R S : RawOrientedPointedMap m} (h : RawOrientedMapIso R S) :
    pointing_f0 F R = pointing_f0 F S := by
  obtain ⟨f, hf⟩ := pointing_iso_of_rawIso h
  have h' := hF (OrbitClass R.rotation.vertex) (OrbitClass S.rotation.vertex)
    (mapSimpleGraph R.rotation) (mapSimpleGraph S.rotation) f R.point
  rw [hf] at h'
  exact h'.symm

private theorem pointing_f1_iso {m : ℕ}
    (F : (V : Type) → SimpleGraph V → V → ℝ≥0∞)
    (hF : ∀ (V W : Type) (G : SimpleGraph V) (H : SimpleGraph W) (f : G ≃g H) (v : V),
      F W H (f v) = F V G v)
    {R S : RawOrientedPointedMap m} (h : RawOrientedMapIso R S) :
    pointing_f1 F R = pointing_f1 F S := by
  obtain ⟨f, _⟩ := pointing_iso_of_rawIso h
  let g : OrbitClass R.rotation.vertex ≃ OrbitClass S.rotation.vertex := f.toEquiv
  have htsum := Equiv.tsum_eq g
    (fun w' : OrbitClass S.rotation.vertex =>
      F (OrbitClass S.rotation.vertex) (mapSimpleGraph S.rotation) w')
  have hcongr : ∑' w : OrbitClass R.rotation.vertex,
      F (OrbitClass S.rotation.vertex) (mapSimpleGraph S.rotation) (g w) =
      ∑' w : OrbitClass R.rotation.vertex,
        F (OrbitClass R.rotation.vertex) (mapSimpleGraph R.rotation) w := by
    refine tsum_congr ?_
    intro w
    exact hF (OrbitClass R.rotation.vertex) (OrbitClass S.rotation.vertex)
      (mapSimpleGraph R.rotation) (mapSimpleGraph S.rotation) f w
  change pointing_f1 F R = ∑' w' : OrbitClass S.rotation.vertex,
    F (OrbitClass S.rotation.vertex) (mapSimpleGraph S.rotation) w'
  rw [← htsum]
  exact hcongr.symm

private noncomputable def pointing_fbar0 {n : ℕ}
    (F : (V : Type) → SimpleGraph V → V → ℝ≥0∞)
    (hF : ∀ (V W : Type) (G : SimpleGraph V) (H : SimpleGraph W) (f : G ≃g H) (v : V),
      F W H (f v) = F V G v) :
    OrientedRootedPointedBipartiteMap (2 * n) → ℝ≥0∞ :=
  OrientedRootedPointedBipartiteMap.elim (fun R => pointing_f0 F R)
    (fun _ _ h => pointing_f0_iso F hF h)

private noncomputable def pointing_fbar1 {n : ℕ}
    (F : (V : Type) → SimpleGraph V → V → ℝ≥0∞)
    (hF : ∀ (V W : Type) (G : SimpleGraph V) (H : SimpleGraph W) (f : G ≃g H) (v : V),
      F W H (f v) = F V G v) :
    OrientedRootedPointedBipartiteMap (2 * n) → ℝ≥0∞ :=
  OrientedRootedPointedBipartiteMap.elim (fun R => pointing_f1 F R)
    (fun _ _ h => pointing_f1_iso F hF h)

private theorem pointing_faces4_iff {m : ℕ} {R S : BDGJSRotationSystem m}
    (e : Equiv.Perm (Fin (2 * m))) (hα : ∀ d, e (R.edge d) = S.edge (e d))
    (hσ : ∀ d, e (R.vertex d) = S.vertex (e d)) :
    (∀ f : OrbitClass (facePerm R), faceDegree f = 4) ↔
      ∀ f : OrbitClass (facePerm S), faceDegree f = 4 := by
  let hperm : ∀ d, e (facePerm R d) = facePerm S (e d) := by
    intro d
    change e (R.vertex (R.edge d)) = S.vertex (S.edge (e d))
    rw [hσ, hα]
  let E : OrbitClass (facePerm R) ≃ OrbitClass (facePerm S) := orbitEquiv e hperm
  have hdeg : ∀ f : OrbitClass (facePerm R), faceDegree f = faceDegree (E f) := by
    intro f
    rw [faceDegree_eq_natCard_orbit, faceDegree_eq_natCard_orbit]
    apply Nat.card_congr (e.subtypeEquiv ?_)
    intro d
    change orbit (facePerm R) d = f ↔ E (orbit (facePerm R) d) = E f
    exact E.injective.eq_iff.symm
  constructor
  · intro h f
    have hsym : faceDegree (E.symm f) = faceDegree f := by
      simpa only [Equiv.apply_symm_apply] using hdeg (E.symm f)
    rw [← hsym]
    exact h (E.symm f)
  · intro h f
    rw [hdeg f]
    exact h (E f)

private def pointing_IsQuad {m : ℕ}
    (P : OrientedRootedPointedBipartiteMap m) : Prop :=
  ∀ R : RawOrientedPointedMap m, OrientedRootedPointedBipartiteMap.ofRaw R = P →
    ∀ f : OrbitClass (facePerm R.rotation), faceDegree f = 4

private theorem pointing_isQuad_ofRaw_iff {m : ℕ} (R : RawOrientedPointedMap m) :
    pointing_IsQuad (OrientedRootedPointedBipartiteMap.ofRaw R) ↔
      ∀ f : OrbitClass (facePerm R.rotation), faceDegree f = 4 := by
  constructor
  · intro h
    exact h R rfl
  · intro h S hS
    obtain ⟨e, hα, hσ, _, _⟩ :=
      (OrientedRootedPointedBipartiteMap.ofRaw_eq_iff.mp hS)
    exact (pointing_faces4_iff e hα hσ).mpr h

private theorem pointing_isQuad_of_forgetPoint_eq {m : ℕ}
    {R0 : RawOrientedRootedMap m} {P : OrientedRootedPointedBipartiteMap m}
    (hP : forgetPoint P = OrientedRootedBipartiteMap.ofRaw R0)
    (hfaces : ∀ f : OrbitClass (facePerm R0.rotation), faceDegree f = 4) :
    pointing_IsQuad P := by
  intro R hR
  have h2 : forgetPoint (OrientedRootedPointedBipartiteMap.ofRaw R) =
      OrientedRootedBipartiteMap.ofRaw R0 := by
    rw [hR]
    exact hP
  have h1 : forgetPoint (OrientedRootedPointedBipartiteMap.ofRaw R) =
      OrientedRootedBipartiteMap.ofRaw R.forgetPoint := by
    simp [forgetPoint]
  have hforget : OrientedRootedBipartiteMap.ofRaw R.forgetPoint =
      OrientedRootedBipartiteMap.ofRaw R0 := h1.symm.trans h2
  obtain ⟨e, hα, hσ, _⟩ := (OrientedRootedBipartiteMap.ofRaw_eq_iff.mp hforget)
  exact (pointing_faces4_iff e hα hσ).mpr hfaces

private theorem pointing_faces4_of_isQuad_forgetPoint_eq {m : ℕ}
    {R0 : RawOrientedRootedMap m} {P : OrientedRootedPointedBipartiteMap m}
    (hP : forgetPoint P = OrientedRootedBipartiteMap.ofRaw R0)
    (hQ : pointing_IsQuad P) :
    ∀ f : OrbitClass (facePerm R0.rotation), faceDegree f = 4 := by
  obtain ⟨R, hR⟩ := OrientedRootedPointedBipartiteMap.ofRaw_surjective P
  have hfacesR : ∀ f : OrbitClass (facePerm R.rotation), faceDegree f = 4 := hQ R hR
  have h2 : forgetPoint (OrientedRootedPointedBipartiteMap.ofRaw R) =
      OrientedRootedBipartiteMap.ofRaw R0 := by
    rw [hR]
    exact hP
  have h1 : forgetPoint (OrientedRootedPointedBipartiteMap.ofRaw R) =
      OrientedRootedBipartiteMap.ofRaw R.forgetPoint := by
    simp [forgetPoint]
  have hforget : OrientedRootedBipartiteMap.ofRaw R.forgetPoint =
      OrientedRootedBipartiteMap.ofRaw R0 := h1.symm.trans h2
  obtain ⟨e, hα, hσ, _⟩ := (OrientedRootedBipartiteMap.ofRaw_eq_iff.mp hforget)
  exact (pointing_faces4_iff e hα hσ).mp hfacesR

private theorem pointing_theta_isQuad {n : ℕ} (hn : 1 ≤ n)
    (p : IncrementTreeWithEdges n × Bool) :
    pointing_IsQuad
      ((bdgjsMap (by omega : 2 ≤ 2 * n + 1) p.1.mobileCell p.2).1) := by
  set hn' : 2 ≤ 2 * n + 1 := by omega
  intro R hR
  refine (forall_faceDegree_bdgjsMap_iff hn' p.1.mobileCell p.2 R hR).mpr ?_
  intro u
  exact IncrementTree.outdegree_mobileTree p.1.1 u

private theorem pointing_theta_injective {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (fun p : IncrementTreeWithEdges n × Bool =>
      (bdgjsMap (by omega : 2 ≤ 2 * n + 1) p.1.mobileCell p.2).1) := by
  set hn' : 2 ≤ 2 * n + 1 := by omega
  rintro ⟨T, ε⟩ ⟨T', ε'⟩ h
  have hcellEq : bdgjsMap hn' T.mobileCell ε = bdgjsMap hn' T'.mobileCell ε' :=
    Subtype.ext h
  have hmob : T.mobileCell = T'.mobileCell := by
    have h1 := congrArg (bdgjsTree hn') hcellEq
    rw [bdgjsTree_bdgjsMap, bdgjsTree_bdgjsMap] at h1
    exact h1
  have hε : ε = ε' := by
    have h1 := congrArg (bdgjsSign hn') hcellEq
    rw [bdgjsSign_bdgjsMap, bdgjsSign_bdgjsMap] at h1
    exact h1
  have hwell : T.1.mobile = T'.1.mobile := by
    exact congrArg (fun L : LabelledMobileCell (2 * n + 1) (n + 1) => L.1) hmob
  have hT : T = T' := (IncrementTree.bijective_mobile n).1 (Subtype.ext hwell)
  exact Prod.ext hT hε

private theorem pointing_theta_surjective {n : ℕ} (hn : 1 ≤ n) :
    ∀ P : {P : OrientedRootedPointedBipartiteMap (2 * n) // pointing_IsQuad P},
      ∃ p : IncrementTreeWithEdges n × Bool,
        (bdgjsMap (by omega : 2 ≤ 2 * n + 1) p.1.mobileCell p.2).1 = P.1 := by
  set hn' : 2 ≤ 2 * n + 1 := by omega
  rintro ⟨P, hQ⟩
  obtain ⟨R, hR⟩ := OrientedRootedPointedBipartiteMap.ofRaw_surjective P
  have hfaces : ∀ f : OrbitClass (facePerm R.rotation), faceDegree f = 4 := hQ R hR
  obtain ⟨p, hp, _⟩ := existsUnique_bdgjsMap_eq hn' R hfaces
  obtain ⟨L, ε⟩ := p
  let Lbin : {L : WellLabelledPlaneTree //
      L.tree.size = 2 * n + 1 ∧ ∀ u : L.tree.Vertex, outdegree u = 0 ∨ outdegree u = 2} :=
    ⟨L.1, L.2.1, hp.2⟩
  obtain ⟨T, hT⟩ := (IncrementTree.bijective_mobile n).2 Lbin
  have htree : T.1.mobile = L.1 := congrArg Subtype.val hT
  have hcell : T.mobileCell = L := Subtype.ext htree
  refine ⟨(T, ε), ?_⟩
  change (bdgjsMap hn' T.mobileCell ε).1 = P
  rw [hcell]
  exact hp.1.trans hR

private theorem pointing_fbar0_theta {n : ℕ} (hn : 1 ≤ n)
    (F : (V : Type) → SimpleGraph V → V → ℝ≥0∞)
    (hF : ∀ (V W : Type) (G : SimpleGraph V) (H : SimpleGraph W) (f : G ≃g H) (v : V),
      F W H (f v) = F V G v)
    (T : IncrementTreeWithEdges n) (ε : Bool) :
    pointing_fbar0 F hF
        ((bdgjsMap (by omega : 2 ≤ 2 * n + 1) T.mobileCell ε).1) =
      F (Option T.1.plane.Vertex) (cornerGraph T.1.plane T.1.vertexLabel) none := by
  set hn' : 2 ≤ 2 * n + 1 := by omega
  obtain ⟨R, hR⟩ := OrientedRootedPointedBipartiteMap.ofRaw_surjective
    ((bdgjsMap hn' T.mobileCell ε).1)
  rw [← hR]
  change F (OrbitClass R.rotation.vertex) (mapSimpleGraph R.rotation) R.point =
    F (Option T.1.plane.Vertex) (cornerGraph T.1.plane T.1.vertexLabel) none
  obtain ⟨f, hf⟩ := IncrementTreeWithEdges.exists_iso_mapSimpleGraph hn' T ε R hR
  have h := hF (OrbitClass R.rotation.vertex) (Option T.1.plane.Vertex)
    (mapSimpleGraph R.rotation) (cornerGraph T.1.plane T.1.vertexLabel) f R.point
  rw [hf] at h
  exact h.symm

private theorem pointing_fbar1_theta {n : ℕ} (hn : 1 ≤ n)
    (F : (V : Type) → SimpleGraph V → V → ℝ≥0∞)
    (hF : ∀ (V W : Type) (G : SimpleGraph V) (H : SimpleGraph W) (f : G ≃g H) (v : V),
      F W H (f v) = F V G v)
    (T : IncrementTreeWithEdges n) (ε : Bool) :
    pointing_fbar1 F hF
        ((bdgjsMap (by omega : 2 ≤ 2 * n + 1) T.mobileCell ε).1) =
      ∑' y : Option T.1.plane.Vertex,
        F (Option T.1.plane.Vertex) (cornerGraph T.1.plane T.1.vertexLabel) y := by
  set hn' : 2 ≤ 2 * n + 1 := by omega
  obtain ⟨R, hR⟩ := OrientedRootedPointedBipartiteMap.ofRaw_surjective
    ((bdgjsMap hn' T.mobileCell ε).1)
  rw [← hR]
  change (∑' w : OrbitClass R.rotation.vertex,
      F (OrbitClass R.rotation.vertex) (mapSimpleGraph R.rotation) w) =
    ∑' y : Option T.1.plane.Vertex,
      F (Option T.1.plane.Vertex) (cornerGraph T.1.plane T.1.vertexLabel) y
  obtain ⟨f, hf⟩ := IncrementTreeWithEdges.exists_iso_mapSimpleGraph hn' T ε R hR
  calc
    (∑' w : OrbitClass R.rotation.vertex,
        F (OrbitClass R.rotation.vertex) (mapSimpleGraph R.rotation) w) =
        ∑' w : OrbitClass R.rotation.vertex,
          F (Option T.1.plane.Vertex)
            (cornerGraph T.1.plane T.1.vertexLabel) (f w) := by
      refine tsum_congr fun w => ?_
      exact (hF (OrbitClass R.rotation.vertex) (Option T.1.plane.Vertex)
        (mapSimpleGraph R.rotation) (cornerGraph T.1.plane T.1.vertexLabel) f w).symm
    _ = ∑' y : Option T.1.plane.Vertex,
          F (Option T.1.plane.Vertex) (cornerGraph T.1.plane T.1.vertexLabel) y :=
      Equiv.tsum_eq f.toEquiv
        (fun y : Option T.1.plane.Vertex =>
          F (Option T.1.plane.Vertex) (cornerGraph T.1.plane T.1.vertexLabel) y)

private abbrev pointing_X4 (n : ℕ) :=
  {P : OrientedRootedPointedBipartiteMap (2 * n) // pointing_IsQuad P}

private theorem pointing_forgetPoint_fibre_val {m : ℕ}
    (R : RawOrientedRootedMap m) (w : OrbitClass R.rotation.vertex) :
    (forgetPoint_rawFibreEquiv R w).1 =
      OrientedRootedPointedBipartiteMap.ofRaw
        ({ rotation := R.rotation, rootDart := R.rootDart, point := w } :
          RawOrientedPointedMap m) := rfl

private theorem pointing_fiber_sum {n : ℕ} (_hn : 1 ≤ n)
    (F : (V : Type) → SimpleGraph V → V → ℝ≥0∞)
    (hF : ∀ (V W : Type) (G : SimpleGraph V) (H : SimpleGraph W) (f : G ≃g H) (v : V),
      F W H (f v) = F V G v)
    (R0 : RawOrientedRootedMap (2 * n)) :
    ∑' P : {P : pointing_X4 n //
        forgetPoint P.1 = OrientedRootedBipartiteMap.ofRaw R0},
        pointing_fbar1 F hF P.1.1 =
      (n + 2) * ∑' P : {P : pointing_X4 n //
          forgetPoint P.1 = OrientedRootedBipartiteMap.ofRaw R0},
        pointing_fbar0 F hF P.1.1 := by
  classical
  by_cases hfaces : ∀ f : OrbitClass (facePerm R0.rotation), faceDegree f = 4
  · let fiber := {P : pointing_X4 n //
        forgetPoint P.1 = OrientedRootedBipartiteMap.ofRaw R0}
    let e0 := forgetPoint_rawFibreEquiv R0
    let eF : OrbitClass R0.rotation.vertex ≃ fiber :=
      { toFun := fun w =>
          ⟨⟨(e0 w).1, pointing_isQuad_of_forgetPoint_eq (e0 w).2 hfaces⟩, (e0 w).2⟩
        invFun := fun P => e0.symm ⟨P.1.1, P.2⟩
        left_inv := fun w => by
          apply e0.injective
          exact e0.apply_symm_apply _
        right_inv := fun P => by
          apply Subtype.ext
          apply Subtype.ext
          change (e0 (e0.symm ⟨P.1.1, P.2⟩)).1 = P.1.1
          rw [e0.apply_symm_apply] }
    let S : ℝ≥0∞ := ∑' w' : OrbitClass R0.rotation.vertex,
      F (OrbitClass R0.rotation.vertex) (mapSimpleGraph R0.rotation) w'
    have hterm1 : ∀ w : OrbitClass R0.rotation.vertex,
        pointing_fbar1 F hF (eF w).1.1 = S := by
      intro w
      change pointing_fbar1 F hF (e0 w).1 = S
      rw [pointing_forgetPoint_fibre_val]
      simp [S, pointing_fbar1, pointing_f1]
    have hterm0 : ∀ w : OrbitClass R0.rotation.vertex,
        pointing_fbar0 F hF (eF w).1.1 =
          F (OrbitClass R0.rotation.vertex) (mapSimpleGraph R0.rotation) w := by
      intro w
      change pointing_fbar0 F hF (e0 w).1 = _
      rw [pointing_forgetPoint_fibre_val]
      simp [pointing_fbar0, pointing_f0]
    have hsum1 : ∑' P : fiber, pointing_fbar1 F hF P.1.1 =
        ∑' _w : OrbitClass R0.rotation.vertex, S := by
      rw [← Equiv.tsum_eq eF (fun P : fiber => pointing_fbar1 F hF P.1.1)]
      exact tsum_congr hterm1
    have hsum0 : ∑' P : fiber, pointing_fbar0 F hF P.1.1 = S := by
      rw [← Equiv.tsum_eq eF (fun P : fiber => pointing_fbar0 F hF P.1.1)]
      exact tsum_congr hterm0
    have hS : ∑' _w : OrbitClass R0.rotation.vertex, S = (n + 2 : ℝ≥0∞) * S := by
      let _ : Fintype (OrbitClass R0.rotation.vertex) := Fintype.ofFinite _
      rw [tsum_fintype]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← Nat.card_eq_fintype_card, card_orbitClass_vertex_of_faceDegree R0.rotation hfaces]
      simp only [Nat.cast_add, Nat.cast_ofNat]
    change ∑' P : fiber, pointing_fbar1 F hF P.1.1 =
      (n + 2) * ∑' P : fiber, pointing_fbar0 F hF P.1.1
    rw [hsum1, hS, hsum0]
  · have hemp : IsEmpty {P : pointing_X4 n //
        forgetPoint P.1 = OrientedRootedBipartiteMap.ofRaw R0} := by
      constructor
      intro P
      rcases P with ⟨P, hP⟩
      exact hfaces (pointing_faces4_of_isQuad_forgetPoint_eq hP P.2)
    have hzero1 : ∑' P : {P : pointing_X4 n //
          forgetPoint P.1 = OrientedRootedBipartiteMap.ofRaw R0},
          pointing_fbar1 F hF P.1.1 = 0 := by
      exact ENNReal.tsum_eq_zero.mpr (fun P => (hemp.false P).elim)
    have hzero0 : ∑' P : {P : pointing_X4 n //
          forgetPoint P.1 = OrientedRootedBipartiteMap.ofRaw R0},
          pointing_fbar0 F hF P.1.1 = 0 := by
      exact ENNReal.tsum_eq_zero.mpr (fun P => (hemp.false P).elim)
    rw [hzero1, hzero0]
    simp

private noncomputable def pointing_thetaEquiv {n : ℕ} (hn : 1 ≤ n) :
    IncrementTreeWithEdges n × Bool ≃ pointing_X4 n := by
  let θ : IncrementTreeWithEdges n × Bool → pointing_X4 n :=
    fun p => ⟨(bdgjsMap (by omega : 2 ≤ 2 * n + 1) p.1.mobileCell p.2).1,
      pointing_theta_isQuad hn p⟩
  refine Equiv.ofBijective θ ⟨?_, ?_⟩
  · intro p q h
    have h' : (θ p).1 = (θ q).1 := congrArg (fun P : pointing_X4 n => P.1) h
    exact pointing_theta_injective hn h'
  · intro P
    obtain ⟨p, hp⟩ := pointing_theta_surjective hn P
    exact ⟨p, Subtype.ext hp⟩

private theorem pointing_tsum_bool (a : ℝ≥0∞) :
    ∑' _b : Bool, a = 2 * a := by
  rw [tsum_fintype, Fintype.sum_bool, two_mul]

private theorem pointing_theta_fbar1_apply {n : ℕ} (hn : 1 ≤ n)
    (F : (V : Type) → SimpleGraph V → V → ℝ≥0∞)
    (hF : ∀ (V W : Type) (G : SimpleGraph V) (H : SimpleGraph W) (f : G ≃g H) (v : V),
      F W H (f v) = F V G v)
    (p : IncrementTreeWithEdges n × Bool) :
    pointing_fbar1 F hF (pointing_thetaEquiv hn p).1 =
      pointing_fbar1 F hF
        ((bdgjsMap (by omega : 2 ≤ 2 * n + 1) p.1.mobileCell p.2).1) := rfl

private theorem pointing_theta_fbar0_apply {n : ℕ} (hn : 1 ≤ n)
    (F : (V : Type) → SimpleGraph V → V → ℝ≥0∞)
    (hF : ∀ (V W : Type) (G : SimpleGraph V) (H : SimpleGraph W) (f : G ≃g H) (v : V),
      F W H (f v) = F V G v)
    (p : IncrementTreeWithEdges n × Bool) :
    pointing_fbar0 F hF (pointing_thetaEquiv hn p).1 =
      pointing_fbar0 F hF
        ((bdgjsMap (by omega : 2 ≤ 2 * n + 1) p.1.mobileCell p.2).1) := rfl

private theorem pointing_subtype_tsum_eq {α : Type*} (s t : Set α) (h : s = t)
    (f : α → ℝ≥0∞) : ∑' x : ↑s, f x = ∑' x : ↑t, f x := by
  subst t
  rfl

/-- **Exchange of the distinguished vertex and a uniform vertex.** For a function `F` of the
pointed graphs that depends on their isomorphism classes only, the sum over the labelled trees
with `n` edges of the values at all vertices of their corner graphs is `n + 2` times the sum of
the values at the extra vertex. -/
theorem sum_tsum_cornerGraph {n : ℕ} (hn : 1 ≤ n)
    (F : (V : Type) → SimpleGraph V → V → ℝ≥0∞)
    (hF : ∀ (V W : Type) (G : SimpleGraph V) (H : SimpleGraph W) (f : G ≃g H) (v : V),
      F W H (f v) = F V G v) :
    ∑' T : IncrementTreeWithEdges n, ∑' y, F _ (cornerGraph T.1.plane T.1.vertexLabel) y =
      (n + 2) * ∑' T : IncrementTreeWithEdges n,
        F _ (cornerGraph T.1.plane T.1.vertexLabel) none := by
  classical
  let X4 := pointing_X4 n
  let Y := OrientedRootedBipartiteMap (2 * n)
  let A : IncrementTreeWithEdges n → ℝ≥0∞ := fun T =>
    ∑' y : Option T.1.plane.Vertex,
      F (Option T.1.plane.Vertex) (cornerGraph T.1.plane T.1.vertexLabel) y
  let B : IncrementTreeWithEdges n → ℝ≥0∞ := fun T =>
    F (Option T.1.plane.Vertex) (cornerGraph T.1.plane T.1.vertexLabel) none
  let fiber1 : Y → ℝ≥0∞ := fun M =>
    ∑' P : {P : X4 // forgetPoint P.1 = M}, pointing_fbar1 F hF P.1.1
  let fiber0 : Y → ℝ≥0∞ := fun M =>
    ∑' P : {P : X4 // forgetPoint P.1 = M}, pointing_fbar0 F hF P.1.1
  have hfib1 : ∑' M : Y, fiber1 M = ∑' P : X4, pointing_fbar1 F hF P.1 := by
    rw [← ENNReal.tsum_fiberwise
      (fun P : X4 => pointing_fbar1 F hF P.1)
      (fun P : X4 => forgetPoint P.1)]
    refine tsum_congr fun M => ?_
    change (∑' P : {P : X4 // forgetPoint P.1 = M}, pointing_fbar1 F hF P.1.1) =
      ∑' P : ↑((fun P : X4 => forgetPoint P.1) ⁻¹' {M}), pointing_fbar1 F hF P.1.1
    refine pointing_subtype_tsum_eq (α := X4) _ _ ?_
      (fun P : X4 => pointing_fbar1 F hF P.1)
    ext P
    rfl
  have hfib0 : ∑' M : Y, fiber0 M = ∑' P : X4, pointing_fbar0 F hF P.1 := by
    rw [← ENNReal.tsum_fiberwise
      (fun P : X4 => pointing_fbar0 F hF P.1)
      (fun P : X4 => forgetPoint P.1)]
    refine tsum_congr fun M => ?_
    change (∑' P : {P : X4 // forgetPoint P.1 = M}, pointing_fbar0 F hF P.1.1) =
      ∑' P : ↑((fun P : X4 => forgetPoint P.1) ⁻¹' {M}), pointing_fbar0 F hF P.1.1
    refine pointing_subtype_tsum_eq (α := X4) _ _ ?_
      (fun P : X4 => pointing_fbar0 F hF P.1)
    ext P
    rfl
  have hfiber : ∀ M : Y, fiber1 M = (n + 2) * fiber0 M := by
    intro M
    induction M using Quotient.inductionOn with
    | _ R0 =>
      have h := pointing_fiber_sum hn F hF R0
      change (∑' P : {P : X4 // forgetPoint P.1 = Quotient.mk _ R0},
          pointing_fbar1 F hF P.1.1) =
        (n + 2) * ∑' P : {P : X4 // forgetPoint P.1 = Quotient.mk _ R0},
          pointing_fbar0 F hF P.1.1
      exact h
  have hX4 : ∑' P : X4, pointing_fbar1 F hF P.1 =
      (n + 2) * ∑' P : X4, pointing_fbar0 F hF P.1 := by
    rw [← hfib1, ← hfib0]
    calc
      ∑' M : Y, fiber1 M = ∑' M : Y, (n + 2) * fiber0 M := tsum_congr hfiber
      _ = (n + 2) * ∑' M : Y, fiber0 M := ENNReal.tsum_mul_left
  let e := pointing_thetaEquiv hn
  have hsum1 : ∑' P : X4, pointing_fbar1 F hF P.1 =
      ∑' T : IncrementTreeWithEdges n, 2 * A T := by
    rw [← Equiv.tsum_eq e (fun P : X4 => pointing_fbar1 F hF P.1)]
    rw [ENNReal.tsum_prod']
    refine tsum_congr fun T => ?_
    calc
      (∑' ε : Bool, pointing_fbar1 F hF (e (T, ε)).1) =
          ∑' ε : Bool, A T := by
        refine tsum_congr fun ε => ?_
        rw [pointing_theta_fbar1_apply, pointing_fbar1_theta hn F hF T ε]
      _ = 2 * A T := pointing_tsum_bool (A T)
  have hsum0 : ∑' P : X4, pointing_fbar0 F hF P.1 =
      ∑' T : IncrementTreeWithEdges n, 2 * B T := by
    rw [← Equiv.tsum_eq e (fun P : X4 => pointing_fbar0 F hF P.1)]
    rw [ENNReal.tsum_prod']
    refine tsum_congr fun T => ?_
    calc
      (∑' ε : Bool, pointing_fbar0 F hF (e (T, ε)).1) =
          ∑' ε : Bool, B T := by
        refine tsum_congr fun ε => ?_
        rw [pointing_theta_fbar0_apply, pointing_fbar0_theta hn F hF T ε]
      _ = 2 * B T := pointing_tsum_bool (B T)
  have hcore : 2 * (∑' T : IncrementTreeWithEdges n, A T) =
      (n + 2) * (2 * ∑' T : IncrementTreeWithEdges n, B T) := by
    calc
      2 * (∑' T : IncrementTreeWithEdges n, A T) =
          ∑' T : IncrementTreeWithEdges n, 2 * A T := (ENNReal.tsum_mul_left).symm
      _ = ∑' P : X4, pointing_fbar1 F hF P.1 := hsum1.symm
      _ = (n + 2) * ∑' P : X4, pointing_fbar0 F hF P.1 := hX4
      _ = (n + 2) * (∑' T : IncrementTreeWithEdges n, 2 * B T) := by rw [hsum0]
      _ = (n + 2) * (2 * ∑' T : IncrementTreeWithEdges n, B T) := by
        rw [ENNReal.tsum_mul_left]
  have hcore2 : 2 * (∑' T : IncrementTreeWithEdges n, A T) =
      2 * ((n + 2) * ∑' T : IncrementTreeWithEdges n, B T) := by
    rw [hcore, mul_left_comm]
  have hcancel := (ENNReal.mul_right_inj (by norm_num) (by norm_num)).mp hcore2
  simpa [A, B] using hcancel

end BrownianMap

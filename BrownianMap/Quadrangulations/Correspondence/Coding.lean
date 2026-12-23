/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Quadrangulations.BinaryMobile
public import BrownianMap.Quadrangulations.CornerGraph
public import BrownianMap.Quadrangulations.DartOrder
public import BrownianMap.Quadrangulations.LabelledTree
public import BrownianMap.Quadrangulations.MobileQuadrangulation
public import BrownianMap.Quadrangulations.Pointing
public import BrownianMap.Quadrangulations.Rooted
public import BrownianMap.Quadrangulations.TreeCoding
import all BrownianMap.Quadrangulations.Pointing

/-!
# Labelled trees and rooted pointed quadrangulations

The mobiles of the labelled trees with `n` edges, together with a sign, code each rooted pointed
quadrangulation with `n` faces exactly once. Through the bijection between labelled plane trees and
trees with increments, this gives the Cori--Vauquelin--Schaeffer correspondence between labelled
trees with `n` edges and a sign, and rooted pointed quadrangulations with `n` faces: the edges,
their cyclic order around the vertices, and the graph distances are described by the tree and its
labels.
-/

@[expose] public section

open BGW BGW.PlaneTree BGW.RandomMaps

namespace BrownianMap

/-- **The coding bijection.** The trees with `n` edges and increments, together with a sign, are in
bijection with the rooted pointed quadrangulations with `n` faces: each pair is sent to the map
coded by the mobile of the tree and the sign. -/
theorem exists_equiv_rootedPointedQuadrangulation {n : ℕ} (hn : 2 ≤ 2 * n + 1) :
    ∃ Φ : IncrementTreeWithEdges n × Bool ≃ RootedPointedQuadrangulation n,
      ∀ p, (Φ p).1 = (bdgjsMap hn p.1.mobileCell p.2).1 := by
  have hn' : 1 ≤ n := by omega
  let f : IncrementTreeWithEdges n × Bool → RootedPointedQuadrangulation n := fun p =>
    ⟨(bdgjsMap hn p.1.mobileCell p.2).1, by
      obtain ⟨R, hR⟩ := OrientedRootedPointedBipartiteMap.ofRaw_surjective
        (bdgjsMap hn p.1.mobileCell p.2).1
      exact ⟨R, hR, pointing_theta_isQuad hn' p R hR⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro p q h
      have h' : (f p).1 = (f q).1 := congrArg Subtype.val h
      exact pointing_theta_injective hn' h'
    · rintro ⟨M, R, rfl, hR⟩
      obtain ⟨p, hp⟩ := pointing_theta_surjective hn'
        ⟨OrientedRootedPointedBipartiteMap.ofRaw R, (pointing_isQuad_ofRaw_iff R).2 hR⟩
      exact ⟨p, Subtype.ext hp⟩
  exact ⟨Equiv.ofBijective f hf, fun _ => rfl⟩

/-- If `j = (i + m) % N` with `1 ≤ m ≤ N`, `i < N` and `m ≠ N`, then the cyclic
offset from `i` to `j` is `m`. -/
private lemma mod_offset_of_mod_eq {N i m j : ℕ} (hi : i < N)
    (hm1 : 1 ≤ m) (hmN : m ≤ N) (hj : j = (i + m) % N) (hmN' : m ≠ N) :
    (j + N - i) % N = m := by
  have hm_lt : m < N := by omega
  have hNpos : 0 < N := by omega
  by_cases h : i + m < N
  · have hmod : (i + m) % N = i + m := Nat.mod_eq_of_lt h
    rw [hj, hmod]
    have hsum : (i + m) + N - i = m + N := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hm_lt]
  · have hge : N ≤ i + m := by omega
    have hmod : (i + m) % N = i + m - N := by
      conv_lhs => rw [show i + m = (i + m - N) + N by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hj, hmod]
    have hsum : (i + m - N) + N - i = m := by omega
    rw [hsum, Nat.mod_eq_of_lt hm_lt]

/-- A far position of a labelled tree coming from a tree with increments, in terms of the
increments. -/
private lemma farPosition_of_increment {n : ℕ} (S : IncrementTreeWithEdges n) {i k : ℕ}
    (hi : i < 2 * n)
    (h : (∃ m ∈ Finset.Icc 1 (2 * n),
        S.1.vertexLabel (cornerVertex S.1.plane ((i + m) % (2 * n))) =
          S.1.vertexLabel (cornerVertex S.1.plane i) - 1 ∧
        (∀ k < m, S.1.vertexLabel (cornerVertex S.1.plane i) ≤
          S.1.vertexLabel (cornerVertex S.1.plane ((i + k) % (2 * n)))) ∧
        k = 2 * n * ((i + m) % (2 * n)) + m) ∨
      ((∀ u, S.1.vertexLabel (cornerVertex S.1.plane i) ≤ S.1.vertexLabel u) ∧
        k = 2 * n - i)) :
    (S.toLabelledTree).FarPosition i k := by
  rcases h with ⟨m, hm, hlabel, hprev, hk⟩ | ⟨hmin, hk⟩
  · have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmN : m ≤ 2 * n := (Finset.mem_Icc.mp hm).2
    set j := (i + m) % (2 * n) with hj_def
    have hsucc : (S.toLabelledTree).IsSuccessor i j := by
      refine ((S.toLabelledTree).isSuccessor_iff hi).mpr ⟨m, hm, rfl, ?_, ?_⟩
      · simpa only [LabelledTree.cornerLabel, IncrementTreeWithEdges.toLabelledTree,
          LabelledTree.corner, cornerVertex] using hlabel
      · intro t ht
        simpa only [LabelledTree.cornerLabel, IncrementTreeWithEdges.toLabelledTree,
          LabelledTree.corner, cornerVertex] using hprev t ht
    have hm_ne : m ≠ 2 * n := by
      intro hmEq
      have hj_eq : j = i := by
        rw [hj_def, hmEq]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      have hlabel' := hlabel
      rw [hj_eq] at hlabel'
      omega
    have hmod : (j + 2 * n - i) % (2 * n) = m :=
      mod_offset_of_mod_eq hi hm1 hmN hj_def.symm hm_ne
    left
    refine ⟨j, hsucc, ?_⟩
    rw [hk, hmod]
  · right
    refine ⟨?_, hk⟩
    intro v
    simpa only [LabelledTree.cornerLabel, IncrementTreeWithEdges.toLabelledTree,
      LabelledTree.corner, cornerVertex] using hmin v

set_option linter.unusedVariables false in
private theorem exists_equiv_labelledTree_aux
    (hdart : ∀ {n : ℕ} (hn : 2 ≤ 2 * n + 1) (T : IncrementTreeWithEdges n)
      (ε : Bool) (R : RawOrientedPointedMap (2 * n))
      (hR : OrientedRootedPointedBipartiteMap.ofRaw R =
        (bdgjsMap hn T.mobileCell ε).1),
      ∃ (v : Option T.1.plane.Vertex ≃ OrbitClass R.rotation.vertex)
        (d : ℕ → Fin (2 * (2 * n))) (pos : Fin (2 * (2 * n)) → ℕ),
        v none = R.point ∧
        (∀ x, ∃! i, i < 2 * n ∧ (x = d i ∨ x = R.rotation.edge (d i))) ∧
        (∀ i < 2 * n,
          orbit R.rotation.vertex (d i) = v (some (cornerVertex T.1.plane i)) ∧
            ∃ a, IsCornerTarget T.1.vertexLabel i a ∧
              orbit R.rotation.vertex (R.rotation.edge (d i)) = v a) ∧
        d 0 = (if ε then R.rootDart else R.rotation.edge R.rootDart) ∧
        (∀ i < 2 * n,
          pos (d i) = 2 * n * (i + 1) ∧
            ((∃ m ∈ Finset.Icc 1 (2 * n),
                T.1.vertexLabel (cornerVertex T.1.plane ((i + m) % (2 * n))) =
                  T.1.vertexLabel (cornerVertex T.1.plane i) - 1 ∧
                (∀ k < m,
                  T.1.vertexLabel (cornerVertex T.1.plane i) ≤
                    T.1.vertexLabel (cornerVertex T.1.plane ((i + k) % (2 * n)))) ∧
                pos (R.rotation.edge (d i)) =
                  2 * n * ((i + m) % (2 * n)) + m) ∨
              (∀ u,
                T.1.vertexLabel (cornerVertex T.1.plane i) ≤ T.1.vertexLabel u) ∧
                pos (R.rotation.edge (d i)) = 2 * n - i)) ∧
        (∀ x y, orbit R.rotation.vertex x = orbit R.rotation.vertex y →
          ¬ ((pos x < pos y ∧ pos y < pos (R.rotation.vertex x)) ∨
            (pos (R.rotation.vertex x) < pos x ∧
              (pos x < pos y ∨ pos y < pos (R.rotation.vertex x))))) ∧
        ∀ a b, (mapSimpleGraph R.rotation).dist (v a) (v b) =
          (cornerGraph T.1.plane T.1.vertexLabel).dist a b)
    {n : ℕ} (hn : 0 < n) :
    ∃ Φ : LabelledTree n × Bool ≃ RootedPointedQuadrangulation n,
    ∀ (T : LabelledTree n) (ε : Bool) (R : RawOrientedPointedMap (2 * n)),
      OrientedRootedPointedBipartiteMap.ofRaw R = (Φ (T, ε)).1 →
        ∃ (v : Option T.tree.Vertex ≃ OrbitClass R.rotation.vertex)
          (d : ℕ → Fin (2 * (2 * n))) (pos : Fin (2 * (2 * n)) → ℕ),
          v none = R.point ∧
          (∀ x, ∃! i, i < 2 * n ∧ (x = d i ∨ x = R.rotation.edge (d i))) ∧
          (∀ i < 2 * n, orbit R.rotation.vertex (d i) = v (some (T.corner i)) ∧
            ∃ a, T.CornerTarget i a ∧
              orbit R.rotation.vertex (R.rotation.edge (d i)) = v a) ∧
          d 0 = (if ε then R.rootDart else R.rotation.edge R.rootDart) ∧
          (∀ i < 2 * n, pos (d i) = 2 * n * (i + 1) ∧
            T.FarPosition i (pos (R.rotation.edge (d i)))) ∧
          (∀ x y, orbit R.rotation.vertex x = orbit R.rotation.vertex y →
            ¬ LabelledTree.CyclicallyBetween (pos x) (pos y)
              (pos (R.rotation.vertex x))) ∧
          ∀ a b, (mapSimpleGraph R.rotation).dist (v a) (v b) = T.graph.dist a b := by
  have hn' : 2 ≤ 2 * n + 1 := by omega
  obtain ⟨Ψ, hΨ⟩ := exists_equiv_rootedPointedQuadrangulation (n := n) hn'
  let τ : IncrementTreeWithEdges n ≃ LabelledTree n :=
    Equiv.ofBijective (IncrementTreeWithEdges.toLabelledTree (n := n))
      (IncrementTreeWithEdges.bijective_toLabelledTree (n := n))
  let Φ : LabelledTree n × Bool ≃ RootedPointedQuadrangulation n :=
    (τ.symm.prodCongr (Equiv.refl Bool)).trans Ψ
  refine ⟨Φ, ?_⟩
  intro T ε R hR
  obtain ⟨S, rfl⟩ := IncrementTreeWithEdges.bijective_toLabelledTree.2 T
  have hΦ : (Φ (S.toLabelledTree, ε)).1 = (bdgjsMap hn' S.mobileCell ε).1 := by
    have hτ : τ.symm S.toLabelledTree = S := τ.symm_apply_apply S
    change (Ψ (τ.symm S.toLabelledTree, ε)).1 = (bdgjsMap hn' S.mobileCell ε).1
    rw [hτ]
    exact hΨ (S, ε)
  obtain ⟨v, d, pos, hv, hd, hedge, hroot, hpos, hcyc, hdist⟩ :=
    hdart (n := n) hn' S ε R (hR.trans hΦ)
  refine ⟨v, d, pos, hv, hd, ?_, hroot, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨h1, a, ha, h2⟩ := hedge i hi
    refine ⟨h1, a, ?_, h2⟩
    exact ((S.toLabelledTree).cornerTarget_iff hi a).mpr ha
  · intro i hi
    obtain ⟨h1, h2⟩ := hpos i hi
    refine ⟨h1, farPosition_of_increment S hi ?_⟩
    rcases h2 with ⟨m, hm, hlabel, hprev, hk⟩ | ⟨hmin, hk⟩
    · left
      exact ⟨m, hm, hlabel, hprev, hk⟩
    · right
      exact ⟨hmin, hk⟩
  · intro x y hxy
    have h := hcyc x y hxy
    unfold LabelledTree.CyclicallyBetween
    exact h
  · intro a b
    rw [(S.toLabelledTree).graph_eq_cornerGraph]
    exact hdist a b

/-- **The Cori--Vauquelin--Schaeffer correspondence** between labelled trees with `n` edges and a
sign, and rooted pointed quadrangulations with `n` faces, with the edges, their cyclic order around
the vertices, and the distances. -/
theorem exists_equiv_labelledTree
    {n : ℕ} (hn : 0 < n) :
    ∃ Φ : LabelledTree n × Bool ≃ RootedPointedQuadrangulation n,
    ∀ (T : LabelledTree n) (ε : Bool) (R : RawOrientedPointedMap (2 * n)),
      OrientedRootedPointedBipartiteMap.ofRaw R = (Φ (T, ε)).1 →
        ∃ (v : Option T.tree.Vertex ≃ OrbitClass R.rotation.vertex)
          (d : ℕ → Fin (2 * (2 * n))) (pos : Fin (2 * (2 * n)) → ℕ),
          v none = R.point ∧
          (∀ x, ∃! i, i < 2 * n ∧ (x = d i ∨ x = R.rotation.edge (d i))) ∧
          (∀ i < 2 * n, orbit R.rotation.vertex (d i) = v (some (T.corner i)) ∧
            ∃ a, T.CornerTarget i a ∧
              orbit R.rotation.vertex (R.rotation.edge (d i)) = v a) ∧
          d 0 = (if ε then R.rootDart else R.rotation.edge R.rootDart) ∧
          (∀ i < 2 * n, pos (d i) = 2 * n * (i + 1) ∧
            T.FarPosition i (pos (R.rotation.edge (d i)))) ∧
          (∀ x y, orbit R.rotation.vertex x = orbit R.rotation.vertex y →
            ¬ LabelledTree.CyclicallyBetween (pos x) (pos y)
              (pos (R.rotation.vertex x))) ∧
          ∀ a b, (mapSimpleGraph R.rotation).dist (v a) (v b) = T.graph.dist a b :=
  exists_equiv_labelledTree_aux IncrementTreeWithEdges.exists_dart_order hn

end BrownianMap

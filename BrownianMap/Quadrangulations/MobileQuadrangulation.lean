/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.RandomMaps.LabelledMobile
import all BGW.RandomMaps.LabelledMobile

/-!
# Mobiles of quadrangulations

Characterizations of quadrangulations in terms of their BDG/JS mobiles: all faces have degree
four if and only if every vertex of the mobile has zero or two children, Euler's formula gives
the vertex count, and a quadrangulation is coded by a unique such mobile and orientation sign.
-/

@[expose] public section

open BGW BGW.PlaneTree BGW.RandomMaps

namespace BrownianMap

/-- **Mobiles of quadrangulations.** For a mobile `L` with `2 n + 1` vertices, all faces of the
pointed map coded by `L` have degree four if and only if every vertex of `L` has zero or two
children. -/
theorem forall_faceDegree_bdgjsMap_iff {n K : ℕ} (hn : 2 ≤ 2 * n + 1)
    (L : LabelledMobileCell (2 * n + 1) K) (ε : Bool)
    (R : RawOrientedPointedMap (2 * n))
    (hR : OrientedRootedPointedBipartiteMap.ofRaw R = (bdgjsMap hn L ε).1) :
    (∀ f : OrbitClass (facePerm R.rotation), faceDegree f = 4) ↔
      ∀ u : L.1.tree.Vertex, outdegree u = 0 ∨ outdegree u = 2 := by
  obtain ⟨e, _, hdeg, _⟩ := bdgjs_faceDegree hn L ε R hR
  constructor
  · intro h u
    by_cases hu : 0 < outdegree u
    · have h4 := h (e ⟨u, hu⟩)
      rw [hdeg ⟨u, hu⟩] at h4
      change 2 * outdegree u = 4 at h4
      exact Or.inr (by omega)
    · omega
  · intro h f
    have hpos : 0 < outdegree (e.symm f).1 := (e.symm f).2
    have hval := h (e.symm f).1
    have heq : outdegree (e.symm f).1 = 2 := by omega
    rw [← e.apply_symm_apply f, hdeg (e.symm f), heq]

/-- A bipartite planar rotation system with `2 n` edges whose faces have degree four has `n + 2`
vertices. -/
theorem card_orbitClass_vertex_of_faceDegree {n : ℕ} (R : BDGJSRotationSystem (2 * n))
    (hR : ∀ f : OrbitClass (facePerm R), faceDegree f = 4) :
    Nat.card (OrbitClass R.vertex) = n + 2 := by
  have : Fintype (OrbitClass (facePerm R)) := Fintype.ofFinite (OrbitClass (facePerm R))
  have hsum : Nat.card (Fin (2 * (2 * n))) =
      ∑ f : OrbitClass (facePerm R),
        Nat.card {d : Fin (2 * (2 * n)) // orbit (facePerm R) d = f} := by
    rw [← Nat.card_sigma]
    exact (Nat.card_congr (Equiv.sigmaFiberEquiv
      (fun d : Fin (2 * (2 * n)) => orbit (facePerm R) d))).symm
  have hface : Nat.card (OrbitClass (facePerm R)) = n := by
    have hsum' : 2 * (2 * n) = Nat.card (OrbitClass (facePerm R)) * 4 := by
      rw [Nat.card_fin] at hsum
      conv_lhs => rw [hsum]
      simp_rw [← faceDegree_eq_natCard_orbit, hR]
      simp [Nat.card_eq_fintype_card, Finset.sum_const, mul_comm]
    omega
  have hEuler := R.genus_zero
  change Nat.card (OrbitClass R.vertex) + Nat.card (OrbitClass (facePerm R)) =
    2 * n + 2 at hEuler
  omega

/-- An oriented rooted pointed map with `2 n` edges whose faces have degree four is coded by a
unique mobile with `2 n + 1` vertices, in which every vertex has zero or two children, and a
sign. -/
theorem existsUnique_bdgjsMap_eq {n : ℕ} (hn : 2 ≤ 2 * n + 1)
    (R : RawOrientedPointedMap (2 * n))
    (hR : ∀ f : OrbitClass (facePerm R.rotation), faceDegree f = 4) :
    ∃! p : LabelledMobileCell (2 * n + 1) (n + 1) × Bool,
      (bdgjsMap hn p.1 p.2).1 = OrientedRootedPointedBipartiteMap.ofRaw R ∧
        ∀ u : p.1.1.tree.Vertex, outdegree u = 0 ∨ outdegree u = 2 := by
  have hV : orientedVertexCount (OrientedRootedPointedBipartiteMap.ofRaw R) = n + 1 + 1 := by
    change Nat.card (OrbitClass R.rotation.vertex) = n + 1 + 1
    rw [card_orbitClass_vertex_of_faceDegree R.rotation hR]
  let M : OrientedPointedMapCell (2 * n + 1) (n + 1) :=
    ⟨OrientedRootedPointedBipartiteMap.ofRaw R, hV⟩
  let e := bdgjs_orientedEquiv (n := 2 * n + 1) (K := n + 1) hn
  let p := e.symm M
  have hp : bdgjsMap hn p.1 p.2 = M := by
    change e p = M
    exact e.apply_symm_apply M
  have hEq : OrientedRootedPointedBipartiteMap.ofRaw R = (bdgjsMap hn p.1 p.2).1 := by
    rw [hp]
  have hgood : ∀ u : p.1.1.tree.Vertex, outdegree u = 0 ∨ outdegree u = 2 :=
    (forall_faceDegree_bdgjsMap_iff hn p.1 p.2 R hEq).mp hR
  refine ⟨p, ⟨?_, hgood⟩, ?_⟩
  · rw [hp]
  · intro q hq
    have hqM : e q = M := by
      apply Subtype.ext
      change (bdgjsMap hn q.1 q.2).1 =
        OrientedRootedPointedBipartiteMap.ofRaw R
      exact hq.1
    exact e.injective (hqM.trans (e.apply_symm_apply M).symm)

end BrownianMap

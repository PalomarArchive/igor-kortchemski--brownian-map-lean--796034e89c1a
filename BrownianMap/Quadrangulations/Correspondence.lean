/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Quadrangulations.LabelledTree
import BrownianMap.Quadrangulations.Correspondence.Coding
import BrownianMap.Quadrangulations.Correspondence.Pointing
import BrownianMap.Quadrangulations.Correspondence.Distances

/-!
# The Cori--Vauquelin--Schaeffer correspondence

For `n ≥ 1`, labelled plane trees with `n` edges and a sign correspond bijectively to rooted pointed
quadrangulations with `n` faces (Le Gall and Miermont, *Scaling limits of random trees and planar
maps*, Theorem 5.5). The labels control graph distances in the quadrangulation (Propositions 5.8 and
5.9).

A rooted quadrangulation with `n` faces has `n + 2` vertices. Pointing it at different vertices
gives different rooted pointed maps. -/

@[expose] public section

open BGW BGW.PlaneTree BGW.RandomMaps

namespace BrownianMap

/-- **Correspondence.** For `n ≥ 1`, the Cori--Vauquelin--Schaeffer correspondence is a bijection
between labelled plane trees with `n` edges and a sign, and rooted pointed quadrangulations with `n`
faces. In every representative of the resulting map, the vertices correspond to the tree vertices
and one extra vertex, which is the distinguished point.

Each of the `2 n` corners has its own edge. Its dart `d i` leads to the vertex of the successor
corner, or to the extra vertex if the corner has minimal label. The root edge is that of corner `0`,
oriented away from the tree root when the sign is `true` and towards it otherwise.

The darts around each vertex occur in the cyclic order of their positions `pos` (see
`LabelledTree.FarPosition`). Graph distances agree with those in `T.graph`. -/
theorem exists_codingEquiv :
  ∀ n : ℕ, 0 < n → ∃ Φ : LabelledTree n × Bool ≃ RootedPointedQuadrangulation n,
    ∀ (T : LabelledTree n) (ε : Bool) (R : RawOrientedPointedMap (2 * n)),
      OrientedRootedPointedBipartiteMap.ofRaw R = (Φ (T, ε)).1 →
        ∃ (v : Option T.tree.Vertex ≃ OrbitClass R.rotation.vertex) (d : ℕ → Fin (2 * (2 * n)))
          (pos : Fin (2 * (2 * n)) → ℕ),
          v none = R.point ∧
          (∀ x, ∃! i, i < 2 * n ∧ (x = d i ∨ x = R.rotation.edge (d i))) ∧
          (∀ i < 2 * n, orbit R.rotation.vertex (d i) = v (some (T.corner i)) ∧
            ∃ a, T.CornerTarget i a ∧ orbit R.rotation.vertex (R.rotation.edge (d i)) = v a) ∧
          d 0 = (if ε then R.rootDart else R.rotation.edge R.rootDart) ∧
          (∀ i < 2 * n, pos (d i) = 2 * n * (i + 1) ∧
            T.FarPosition i (pos (R.rotation.edge (d i)))) ∧
          (∀ x y, orbit R.rotation.vertex x = orbit R.rotation.vertex y →
            ¬ LabelledTree.CyclicallyBetween (pos x) (pos y) (pos (R.rotation.vertex x))) ∧
          ∀ a b, (mapSimpleGraph R.rotation).dist (v a) (v b) = T.graph.dist a b :=
  fun _ hn => exists_equiv_labelledTree hn

/-- **Pointing.** For `n ≥ 1`, a rooted quadrangulation with `n` faces has `n + 2` vertices, and
pointing it at different vertices gives different rooted pointed maps. -/
theorem card_vertex_and_injective_pointing :
  ∀ n : ℕ, 0 < n → ∀ R : RawOrientedRootedMap (2 * n), FacesHaveDegreeFour R.rotation →
    Nat.card (OrbitClass R.rotation.vertex) = n + 2 ∧
      Function.Injective fun p : OrbitClass R.rotation.vertex =>
        OrientedRootedPointedBipartiteMap.ofRaw ⟨R.rotation, R.rootDart, p⟩ :=
  fun _ _ R hR => card_vertex_and_injective R hR

/-- **Radial formula.** For a labelled tree with at least one edge, the graph distance from a tree
vertex to the extra vertex is its label minus the minimum label, plus one. -/
theorem LabelledTree.dist_none :
  ∀ (n : ℕ), 0 < n → ∀ (T : LabelledTree n) (u w : T.tree.Vertex), (∀ x, T.label w ≤ T.label x) →
    (T.graph.dist (some u) none : ℤ) = T.label u - T.label w + 1 :=
  fun _ hn T u _ hw => T.isCornerGraph_graph.dist_none T.label_step (T.one_lt_size hn) hw u

/-- **Upper bound.** Let `0 ≤ i ≤ j < 2 n`. If all labels are at least `m` on at least one of the
two closed contour arcs joining `i` and `j`, then the graph distance between their vertices is at
most the sum of their labels minus `2 m`, plus `2`. -/
theorem LabelledTree.dist_corner_le :
  ∀ (n : ℕ) (T : LabelledTree n) (i j : ℕ) (m : ℤ), i ≤ j → j < 2 * n →
    ((∀ k, i ≤ k → k ≤ j → m ≤ T.cornerLabel k) ∨
      ∀ k < 2 * n, k ≤ i ∨ j ≤ k → m ≤ T.cornerLabel k) →
    (T.graph.dist (some (T.corner i)) (some (T.corner j)) : ℤ) ≤
      T.cornerLabel i + T.cornerLabel j - 2 * m + 2 :=
  fun n T i j m hij hj hm => by
    have hN : 2 * (T.tree.size - 1) = 2 * n := by rw [T.size_eq]; omega
    refine T.isCornerGraph_graph.dist_cornerVertex_le T.label_step hij (by rw [hN]; exact hj) ?_
    rw [hN]
    exact hm

/-- **Lower bound (cactus bound).** For every vertex `x` on the path from `u` to `w` in the tree,
the distance is at least the sum of the labels of `u` and `w` minus twice that of `x`. -/
theorem LabelledTree.le_dist_corner :
  ∀ (n : ℕ) (T : LabelledTree n) (u w x : T.tree.Vertex),
    (x.1 <+: u.1 ∨ x.1 <+: w.1) → (∀ y, y <+: u.1 → y <+: w.1 → y <+: x.1) →
    T.label u + T.label w - 2 * T.label x ≤ (T.graph.dist (some u) (some w) : ℤ) :=
  fun _ T _ _ _ hx hx' => T.isCornerGraph_graph.le_dist T.label_step hx hx'

end BrownianMap

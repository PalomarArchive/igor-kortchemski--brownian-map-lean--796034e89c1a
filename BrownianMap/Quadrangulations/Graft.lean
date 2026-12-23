/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Quadrangulations.Reroot

/-!
# Grafting a tree at a corner

The tree `graft T p J` is the tree `T` with the children of the root of `J` inserted at the vertex
of the corner `p`, in this corner. The relation `IsGraftAt` records such a decomposition for two
given corners.
-/

@[expose] public section

namespace BrownianMap

namespace IncrementTree

/-- The tree `T` with the tree `J` grafted at the corner `p`: the root of `J` is identified with the
vertex of `p`, and the contour of `J` is inserted at the time `p` of the contour of `T`. -/
def graft : IncrementTree → ℕ → IncrementTree → IncrementTree
  | T, 0, J => join J T
  | .nil, _ + 1, J => J
  | .node ε t s, p + 1, J =>
      if p ≤ 2 * t.numNodes then .node ε (graft t p J) s
      else .node ε t (graft s (p - 2 * t.numNodes - 1) J)

/-- The tree `T` is `T₀` with the tree `J` grafted at the corner `p`, the corners `k` and `v` of `T`
are corners of `J`, and the root of `J` is visited at the corner `b`, between `k` and `v`. -/
structure IsGraftAt (T T₀ J : IncrementTree) (p b k v : ℕ) : Prop where
  /-- The tree is obtained by grafting. -/
  eq_graft : T = graft T₀ p J
  /-- The number `p` is that of a corner. -/
  le : p ≤ 2 * T₀.numNodes
  /-- The corner `k` belongs to the grafted tree. -/
  left_mem : k ∈ Set.Icc p (p + 2 * J.numNodes)
  /-- The corner `v` belongs to the grafted tree. -/
  right_mem : v ∈ Set.Icc p (p + 2 * J.numNodes)
  /-- The corner `b` is between `k` and `v`. -/
  mem_uIcc : b ∈ Set.uIcc k v
  /-- The corner `b` is a visit of the root of the grafted tree. -/
  height_eq_zero : (J.contourHeights 0).getD (b - p) 0 = 0

end IncrementTree

end BrownianMap

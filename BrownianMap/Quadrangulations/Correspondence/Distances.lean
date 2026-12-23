/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Quadrangulations.TreeCoding

/-!
# The size of a labelled tree with an edge

A labelled tree with at least one edge has at least two vertices. This is the side condition of the
distance formula to the extra vertex.
-/

@[expose] public section

open BGW BGW.PlaneTree

namespace BrownianMap

/-- A labelled tree with at least one edge has at least two vertices. -/
theorem LabelledTree.one_lt_size {n : ℕ} (T : LabelledTree n) (hn : 0 < n) : 1 < T.tree.size := by
  rw [T.size_eq]
  omega

end BrownianMap

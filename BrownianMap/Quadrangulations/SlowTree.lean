/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Quadrangulations.Barrier
public import BrownianMap.Quadrangulations.CornerTable
public import BrownianMap.Quadrangulations.UniformIncrementTree

/-!
# Trees in which the distance to a point of the geodesic decreases towards neither side

The set of the trees with a corner from which the distance to the points of the simple geodesic from
the root to the point of least label decreases at full speed towards neither side of a given point.
-/

@[expose] public section

namespace BrownianMap

/-- The trees with `n` edges with a corner `t` such that the distance from `t` does not decrease at
full speed when one moves along the simple geodesic to the point of least label from its point of
label `-r` to its point of label `-r + ε`, nor to its point of label `-r - ε`: with `s`, `s₀`, `s₁`
the first positions of the labels `-r`, `-r + ε`, `-r - ε`, one has `d t s < d t s₀ + ε` and
`d t s + η < d t s₁ + ε`, where `d` is the distance in the map. Moreover, with `s'` the last
position of the label `-r`, one has `s ≤ (1 - κ) (2 n)` and `κ (2 n) ≤ s'`, some label is at most
`-r - b`, and `t` is at most `2 n` and far from `s` and from `s'` at the level `-r + b`. -/
def slowTrees (n r ε b : ℕ) (κ η : ℝ) : Set (IncrementTreeWithEdges n) :=
  {T | ∃ s s₀ s₁ s' t : ℕ,
    IsFirstPosition (fun p => (T.1.contourLabels 0).getD p 0) (-r) s ∧
    IsFirstPosition (fun p => (T.1.contourLabels 0).getD p 0) (-r + ε) s₀ ∧
    IsFirstPosition (fun p => (T.1.contourLabels 0).getD p 0) (-r - ε) s₁ ∧
    IsLastPosition (fun p => (T.1.contourLabels 0).getD p 0) (2 * n) (-r) s' ∧
    (s : ℝ) ≤ (1 - κ) * (2 * n) ∧ κ * (2 * n) ≤ s' ∧
    (∃ p, (T.1.contourLabels 0).getD p 0 ≤ -(r : ℤ) - b) ∧ t ≤ 2 * n ∧
    IsFarPosition (fun p => (T.1.contourHeights 0).getD p 0)
      (fun p => (T.1.contourLabels 0).getD p 0) (-r + b) t s ∧
    IsFarPosition (fun p => (T.1.contourHeights 0).getD p 0)
      (fun p => (T.1.contourLabels 0).getD p 0) (-r + b) t s' ∧
    T.1.mapDist t s < T.1.mapDist t s₀ + ε ∧
    (T.1.mapDist t s : ℝ) + η < T.1.mapDist t s₁ + ε}

end BrownianMap

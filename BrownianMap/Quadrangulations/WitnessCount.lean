/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Quadrangulations.LineModulus
public import BrownianMap.Quadrangulations.SafeLine

/-!
# Vertices with a safe segment or a large oscillation

`witnessCount T N h k m c` counts the vertices of `T`, among those of height at most `h` that the
contour visits by the time `N`, whose ancestral line has a safe segment of `m` steps or moves by at
least `c` in at most `k` steps. These are the vertices used to rule out common increase times of the
contour and of the labels in the limits of large trees.
-/

@[expose] public section

open scoped ENNReal
open scoped Classical

namespace BrownianMap.IncrementTree

/-- The number of vertices of height at most `h`, first visited by the contour at a time at most
`N`, whose ancestral line has a safe segment of `m` steps, from a height that is a multiple of `k`
and from the relative label `2 * c + 1`, or moves by at least `c` in at most `k` steps. -/
noncomputable def witnessCount (T : IncrementTree) (N h k m c : ℕ) : ℝ≥0∞ :=
  ∑' u : List SpineStep × IncrementTree,
    if assemble u.1 u.2 = T ∧ (exploredLabels u.1 0).length ≤ N ∧ u.1.length ≤ h ∧
        ((∃ j, j * k + m ≤ u.1.length ∧ SafeLine ((u.1.drop (j * k)).take m) (2 * c + 1 : ℕ)) ∨
          Oscillates k c u.1) then 1 else 0

end BrownianMap.IncrementTree

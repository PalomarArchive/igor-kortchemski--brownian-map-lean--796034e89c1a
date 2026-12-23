/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Quadrangulations.PlantedCount
public import BrownianMap.Quadrangulations.SliceTraversal
public import BrownianMap.Quadrangulations.CornerTable

/-!
# Good blocks

Planted trees of a given scale whose slice is confluent at both boundaries and is a gate.
-/

@[expose] public section

namespace BrownianMap

/-- The tree `J` is a **good block** at the scale `R`: it is planted, it has between `κ * R ^ 4` and
`2 * R ^ 4` edges and heights at most `5 * R ^ 2`, its depth is `d * R` up to `w * R`, its slice is
confluent at both boundaries between the heights `⌈q R⌉` and `⌈4 q R⌉` (with constants `c₁`, `c₂`
and error `⌈δ R⌉`), and it is a gate: crossing it between heights in `[⌈η R⌉, ⌊8 q R⌋]` costs at
least `⌈c₃ R⌉`. -/
structure IsGoodBlock (q c₁ c₂ c₃ η δ κ d w R : ℝ) (J : IncrementTree) : Prop where
  /-- The root has one child. -/
  isPlanted : J.IsPlanted
  /-- The tree is large. -/
  le_numNodes : κ * R ^ 4 ≤ J.numNodes
  /-- The tree is not too large. -/
  numNodes_le : (J.numNodes : ℝ) ≤ 2 * R ^ 4
  /-- The heights are of the order of `R ^ 2`. -/
  height_le (i : ℕ) : ((J.contourHeights 0).getD i 0 : ℝ) ≤ 5 * R ^ 2
  /-- The depth, the confluence and the gate property. -/
  exists_isDepth : ∃ μ : ℕ, IsDepth (cornerVertex J.plane) J.vertexLabel μ ∧
    |(μ : ℝ) - d * R| ≤ w * R ∧
    IsLeftConfluent (cornerVertex J.plane) (2 * J.numNodes) J.vertexLabel μ
      ⌈q * R⌉₊ ⌈4 * q * R⌉₊ ⌊c₁ * R⌋₊ ⌈c₂ * R⌉₊ ⌈δ * R⌉₊ ∧
    IsRightConfluent (cornerVertex J.plane) (2 * J.numNodes) J.vertexLabel μ
      ⌈q * R⌉₊ ⌈4 * q * R⌉₊ ⌊c₁ * R⌋₊ ⌈c₂ * R⌉₊ ⌈δ * R⌉₊ ∧
    IsGate (cornerVertex J.plane) (2 * J.numNodes) J.vertexLabel μ
      ⌈η * R⌉₊ ⌊8 * q * R⌋₊ ⌈c₃ * R⌉₊

end BrownianMap

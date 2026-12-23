/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Identification.DStarLimit
public import BrownianMap.Identification.QuadrangulationLimit
public import BrownianMap.Identification.TwoPointLaw
public import BrownianMap.Snake.Existence

/-!
# Solution for the statement-only Challenge

This module exports the library's proofs of the six theorems of `BrownianMapChallenge`, without
importing the Challenge:

* `BrownianMap.uniformQuadrangulation_tendsto_ghp`,
* `BrownianMap.tendsto_codingTripleLaw`,
* `BrownianMap.exists_tendsto_codingTripleLaw`,
* `BrownianMap.quadrangulation_limit_eq_dStar`,
* `BrownianMap.dStar_twoPoint_law`,
* `BrownianMap.existsUnique_isLabelledExcursionLaw`.
-/

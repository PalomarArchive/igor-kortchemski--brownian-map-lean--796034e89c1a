/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Snake.Law
import BrownianMap.Snake.LabelledExcursion

/-!
# Existence and uniqueness of the labelled Brownian excursion

There is exactly one law of a pair `(e, z)` for which `e` is the standard Brownian excursion and,
given `e`, the process `z` is centred Gaussian with covariance `min_{[s,t]} e`. -/

@[expose] public section

namespace BrownianMap

/-- **The labelled Brownian excursion** exists and its law is unique. -/
theorem existsUnique_isLabelledExcursionLaw : ∃! L, IsLabelledExcursionLaw L := by
  obtain ⟨L, h⟩ := exists_isLabelledExcursionLaw
  exact ⟨L, h, fun _ h' => h'.eq h⟩

end BrownianMap

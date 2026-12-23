/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Snake.Law
import BrownianMap.Identification.UniformLimit

/-!
# The chain pseudometric of the labelled Brownian excursion

Let `(e, z)` be a labelled Brownian excursion and let `u, v` be independent uniform times,
independent of `(e, z)`. Then `D*_{e,z}(u, v)`, `z u - min z` and `- min z` have the same law.
Almost surely, the distance from a time of least label is the label above its minimum, and the zero
set of `D*` is determined by the tree and the cyclic label cost. -/

@[expose] public section

open MeasureTheory BGW.ContinuumTrees.Coding
open scoped unitInterval

namespace BrownianMap

/-- **The two-point law of `D*`.** If `(e, z)` is a labelled Brownian excursion and `u, v` are
independent uniform times, independent of `(e, z)`, then `D*_{e,z}(u, v)` has the law of
`z u - min z`. -/
theorem dStar_twoPoint_law :
  ∀ L : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ)), IsLabelledExcursionLaw L →
    ((L : Measure (C(I, ℝ) × C(I, ℝ))).prod (volume : Measure (I × I))).map
        (fun x => dStar x.1.1 x.1.2 x.2.1 x.2.2) =
      ((L : Measure (C(I, ℝ) × C(I, ℝ))).prod (volume : Measure (I × I))).map
        (fun x => x.1.2 x.2.1 - ⨅ r, x.1.2 r) :=
  fun _ hL => hL.map_dStar_eq fun _ h => h.ae_forall_eq_dStar

/-- **The two-point law, for a realization.** Let `L` be a law of the labelled Brownian excursion.
On a probability space, suppose that `((e, z), u, v)` is almost everywhere measurable and has law
`L` times the uniform law on the unit square. Then `D*_{e,z}(u, v)` and `z u - min z` have the same
law. -/
theorem dStar_twoPoint_law_of_map_eq.{u} :
  ∀ L : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ)), IsLabelledExcursionLaw L →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (e z : Ω → C(I, ℝ)) (u v : Ω → I),
      AEMeasurable (fun ω => ((e ω, z ω), u ω, v ω)) P →
      P.map (fun ω => ((e ω, z ω), u ω, v ω)) =
        (L : Measure (C(I, ℝ) × C(I, ℝ))).prod (volume : Measure (I × I)) →
      P.map (fun ω => dStar (e ω) (z ω) (u ω) (v ω)) =
        P.map (fun ω => z ω (u ω) - ⨅ r, z ω r) :=
  fun _ hL _ _ _ _ _ _ _ _ hm h => hL.map_dStar_eq_of_map_eq hm h

/-- **The two-point law, second form.** Let `(e, z)` be a labelled Brownian excursion and let `u, v`
be independent uniform times, independent of `(e, z)`. Then `D*_{e,z}(u, v)` has the law of `- min
z`. -/
theorem dStar_twoPoint_law_min :
  ∀ L : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ)), IsLabelledExcursionLaw L →
    ((L : Measure (C(I, ℝ) × C(I, ℝ))).prod (volume : Measure (I × I))).map
        (fun x => dStar x.1.1 x.1.2 x.2.1 x.2.2) =
      (L : Measure (C(I, ℝ) × C(I, ℝ))).map (fun p => -⨅ r, p.2 r) :=
  fun _ hL => hL.map_dStar_eq_neg_iInf fun _ h => h.ae_forall_eq_dStar

/-- **Radial identity.** For a labelled Brownian excursion `(e, z)`, almost surely, for every time
`m` of minimal label and every time `t`, `D*_{e,z}(m, t) = z t - z m`. -/
theorem ae_dStar_eq_sub_of_isMin :
  ∀ L : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ)), IsLabelledExcursionLaw L →
    ∀ᵐ p ∂(L : Measure (C(I, ℝ) × C(I, ℝ))), ∀ m t : I, (∀ r, p.2 m ≤ p.2 r) →
      dStar p.1 p.2 m t = p.2 t - p.2 m :=
  fun _ hL => hL.ae_dStar_eq_sub

/-- **Zero set.** For a labelled Brownian excursion `(e, z)`, almost surely, for all times `s` and
`t`, `D*_{e,z}(s, t) = 0` exactly when there are times `s'` and `t'` coding the same points of the
tree as `s` and `t`, respectively, with zero cyclic label cost between `s'` and `t'`. -/
theorem ae_dStar_eq_zero_iff :
  ∀ L : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ)), IsLabelledExcursionLaw L →
    ∀ᵐ p ∂(L : Measure (C(I, ℝ) × C(I, ℝ))), ∀ s t : I,
      dStar p.1 p.2 s t = 0 ↔
        ∃ s' t', codingDist p.1 s s' = 0 ∧ codingDist p.1 t t' = 0 ∧
          cyclicCost p.2 s' t' = 0 :=
  fun _ hL => hL.ae_dStar_eq_zero_iff fun _ h => h.ae_forall_eq_dStar

end BrownianMap

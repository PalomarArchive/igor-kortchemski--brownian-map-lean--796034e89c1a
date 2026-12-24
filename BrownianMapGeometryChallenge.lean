/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Excerpts on Brownian motion: copyright (c) 2023, 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski; for the excerpts, Rémy Degenne and Peter Pfaffelhuber
-/
module

public import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent
public import Mathlib.MeasureTheory.OuterMeasure.OfAddContent
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import all Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Statement-only Challenge for the geometry of the Brownian sphere

This file restates, using only Mathlib, six theorems of the library `BrownianMap` on the Brownian
sphere coded by a labelled Brownian excursion `(e, z)`, together with every definition outside
Mathlib that their statements reach. The first five are about this space, almost surely in `(e, z)`:

* `BrownianMap.ae_dimH_eq_four`: its Hausdorff dimension is `4`;
* `BrownianMap.ae_forall_exists_mass_closedBall_le`: for each `δ` in `(0, 1)`, every closed ball of
  radius `r > 0` has mass at most `C * r ^ (4 - δ)`, where the constant `C` is random and depends on
  `δ`;
* `BrownianMap.ae_hasGeodesics`: it is a geodesic space;
* `BrownianMap.ae_ae_exists_unique_geodesic`: two typical points are joined by one geodesic;
* `BrownianMap.ae_isGeodesicBetween_iff_simpleTime`: the geodesics to the point of least label are
  the simple geodesics;
* `BrownianMap.ae_forall_eq_dStar_of_map_eq`: a random continuous function of two times is almost
  surely the distance `D*` if it satisfies the triangle inequality, is at most the cyclic label
  cost, vanishes on the pairs of times that code the same point of the tree, and has the law of
  `z u - min z` at two independent uniform times `u, v`, the pair being independent of `(e, z)` and
  of the function.

The proofs of these theorems, and of the facts used inside the definitions, are deliberate holes
(`sorry`). `BrownianMapGeometrySolution` proves them and does not import this file. The names ending
in `._proof_1` and the like are those that Lean generates in the library for proofs inside
definitions. The main convergence theorems, and the existence and uniqueness of the law of the
labelled excursion, are in `BrownianMapChallenge`.
-/

@[expose] public section
set_option autoImplicit false
set_option linter.auxLemma false
open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace MeasureTheory
variable {ι : Type*} {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
  {P : ∀ J : Finset ι, Measure (Π j : J, α j)}

section CompletelyPseudoMetrizable
variable [∀ i, TopologicalSpace (α i)] [∀ i, SecondCountableTopology (α i)]
  [∀ i, TopologicalSpace.IsCompletelyPseudoMetrizableSpace (α i)] [∀ i, BorelSpace (α i)]
  [∀ I, IsFiniteMeasure (P I)]
/-- The content `projectiveFamilyContent hP` is σ-subadditive. -/
theorem isSigmaSubadditive_projectiveFamilyContent (hP : IsProjectiveMeasureFamily P) :
    (projectiveFamilyContent hP).IsSigmaSubadditive := sorry -- construction hole
/-- The projective limit of a projective family of finite measures on products of second-countable
completely pseudo-metrizable spaces. -/
noncomputable def projectiveLimit (P : ∀ J : Finset ι, Measure (Π j : J, α j))
    [∀ i, IsFiniteMeasure (P i)] (hP : IsProjectiveMeasureFamily P) : Measure (Π i, α i) :=
  (projectiveFamilyContent hP).measure isSetSemiring_measurableCylinders
    generateFrom_measurableCylinders.symm.le (isSigmaSubadditive_projectiveFamilyContent hP)
end CompletelyPseudoMetrizable
end MeasureTheory

namespace ProbabilityTheory
variable {T : Type*} {Ω : Type*} {E : Type*} {mΩ : MeasurableSpace Ω}
  {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
/-- If `X` is a pre-Brownian process then there exists a modification of `X` which is measurable
and locally β-Hölder for `0 < β < 1/2` (and thus continuous). -/
theorem IsPreBrownianReal.exists_continuous_modification (h : IsPreBrownianReal X P) :
    ∃ Y : ℝ≥0 → Ω → ℝ, (∀ t, Measurable (Y t)) ∧ (∀ t, Y t =ᵐ[P] X t)
      ∧ ∀ ω t (β : ℝ≥0) (_ : 0 < β) (_ : β < ⨆ n, (((n + 2 : ℕ) : ℝ) - 1) / (2 * (n + 2 : ℕ))),
        ∃ U ∈ 𝓝 t, ∃ C, HolderOnWith C β (Y · ω) U := sorry -- construction hole
/-- If `h : IsPreBrownianReal X P`, then `h.mk X` is a continuous modification of `X`. -/
protected noncomputable def IsPreBrownianReal.mk (X) (h : IsPreBrownianReal X P) : ℝ≥0 → Ω → ℝ :=
  h.exists_continuous_modification.choose
/-- The covariance matrix of the finite-dimensional distributions of Brownian motion. -/
def brownianCovMatrix (I : Finset ℝ≥0) : Matrix I I ℝ := Matrix.of fun s t ↦ min s.1 t.1
theorem gaussianProjectiveFamily._proof_1 : (1 + 1).AtLeastTwo := sorry -- construction hole

section
attribute [local instance high] gaussianProjectiveFamily._proof_1
/-- The centred Gaussian measure on `I → ℝ` with covariance matrix `min s t`. -/
noncomputable
def gaussianProjectiveFamily (I : Finset ℝ≥0) : Measure (I → ℝ) :=
  multivariateGaussian 0 (brownianCovMatrix I) |>.map (MeasurableEquiv.toLp 2 (I → ℝ)).symm
end

/-- The Brownian covariance family is a projective family of measures. -/
theorem isProjectiveMeasureFamily_gaussianProjectiveFamily :
  IsProjectiveMeasureFamily (α := fun _ ↦ ℝ) gaussianProjectiveFamily := sorry -- construction hole
theorem gaussianLimit._proof_1 :
    ∀ (i : ℝ≥0), TopologicalSpace.IsCompletelyPseudoMetrizableSpace ℝ := sorry -- construction hole
theorem gaussianLimit._proof_2 : ∀ (i : Finset ℝ≥0),
  MeasureTheory.IsFiniteMeasure (gaussianProjectiveFamily i) := sorry -- construction hole
/-- The projective limit of the Brownian covariance family, a measure on paths `ℝ≥0 → ℝ`. -/
noncomputable
def gaussianLimit : Measure (ℝ≥0 → ℝ) :=
  @projectiveLimit ℝ≥0 (fun _ : ℝ≥0 => ℝ)
    (fun _ : ℝ≥0 => Real.measurableSpace)
    (fun _ : ℝ≥0 =>
    @UniformSpace.toTopologicalSpace ℝ (@PseudoMetricSpace.toUniformSpace ℝ Real.pseudoMetricSpace))
    (fun _ : ℝ≥0 => instSecondCountableTopologyReal)
    gaussianLimit._proof_1
    (fun _ : ℝ≥0 => Real.borelSpace)
    gaussianProjectiveFamily
    gaussianLimit._proof_2
    isProjectiveMeasureFamily_gaussianProjectiveFamily
/-- Evaluation of a path at a nonnegative time, the pre-Brownian process. -/
def preBrownian : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ := fun t ω ↦ ω t
/-- The evaluation process is pre-Brownian under the Gaussian limit measure. -/
theorem isPreBrownianReal_preBrownian :
  IsPreBrownianReal preBrownian gaussianLimit := sorry -- construction hole
/-- A continuous modification of `preBrownian` under `gaussianLimit`. -/
noncomputable
def brownian : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ := isPreBrownianReal_preBrownian.mk
end ProbabilityTheory

open Set

namespace BGW.ContinuumTrees.Coding
/-- The minimum of the coding function on the unordered closed interval between two times. -/
noncomputable def intervalMin (g : C(unitInterval, ℝ)) (s t : unitInterval) : ℝ :=
  sInf (g '' Set.uIcc s t)
theorem codingDist._proof_1 : (1 + 1).AtLeastTwo := sorry -- construction hole

section
attribute [local instance high] codingDist._proof_1
/-- The real-valued pseudodistance coded by `g`. -/
noncomputable def codingDist (g : C(unitInterval, ℝ)) (s t : unitInterval) : ℝ :=
  g s + g t - 2 * intervalMin g s t
end
end BGW.ContinuumTrees.Coding

open MeasureTheory ProbabilityTheory

namespace BGW.ContinuumTrees.BrownianBridge
/-- A unit-interval time viewed as a nonnegative real Brownian time. -/
def time (t : unitInterval) : ℝ≥0 := ⟨(t : ℝ), unitInterval.nonneg t⟩
theorem path._proof_1 (ω : ℝ≥0 → ℝ) :
    Continuous fun t =>
      brownian (time t) ω - brownian 0 ω -
        (t : ℝ) * (brownian 1 ω - brownian 0 ω) := sorry -- construction hole
/-- The path `t ↦ B t - B 0 - t (B 1 - B 0)`, for the Brownian motion `B = brownian`. -/
noncomputable def path (ω : ℝ≥0 → ℝ) : C(unitInterval, ℝ) where
  toFun t := brownian (time t) ω - brownian 0 ω -
    (t : ℝ) * (brownian 1 ω - brownian 0 ω)
  continuous_toFun := path._proof_1 ω
theorem law._proof_1 :
  MeasureTheory.IsProbabilityMeasure (Measure.map path gaussianLimit) := sorry -- construction hole
/-- The law of the Brownian bridge: the image of `gaussianLimit` under `path`. -/
noncomputable def law : ProbabilityMeasure C(unitInterval, ℝ) :=
  ⟨Measure.map path gaussianLimit, law._proof_1⟩
end BGW.ContinuumTrees.BrownianBridge

namespace BGW.ContinuumTrees.StandardBrownianExcursion
theorem radialPath._proof_1 (b : Fin 3 → C(unitInterval, ℝ)) : Continuous fun t =>
  Real.sqrt ((b 0 t) ^ 2 + (b 1 t) ^ 2 + (b 2 t) ^ 2) := sorry -- construction hole
theorem radialPath._proof_2 :
  @NeZero Nat (@Zero.ofOfNat0 Nat (instOfNatNat (nat_lit 0))) (2 + 1) := sorry -- construction hole

section
attribute [local instance high] radialPath._proof_2
/-- The continuous path of Euclidean radii of three real paths. -/
noncomputable def radialPath (b : Fin 3 → C(unitInterval, ℝ)) : C(unitInterval, ℝ) where
  toFun t := Real.sqrt ((b 0 t) ^ 2 + (b 1 t) ^ 2 + (b 2 t) ^ 2)
  continuous_toFun := radialPath._proof_1 b
end

theorem law._proof_1 : MeasureTheory.IsProbabilityMeasure (Measure.pi fun _ : Fin 3 =>
  (BrownianBridge.law : Measure C(unitInterval, ℝ))) := sorry -- construction hole
/-- The law of the standard Brownian excursion: that of the Euclidean norm of three independent
Brownian bridges. -/
noncomputable def law : ProbabilityMeasure C(unitInterval, ℝ) :=
  let bridges : ProbabilityMeasure (Fin 3 → C(unitInterval, ℝ)) :=
    ⟨Measure.pi (fun _ : Fin 3 => (BrownianBridge.law : Measure C(unitInterval, ℝ))),
      law._proof_1⟩
  bridges.map radialPath
end BGW.ContinuumTrees.StandardBrownianExcursion

open scoped unitInterval

namespace BrownianMap
open Set BGW.ContinuumTrees.Coding
theorem cyclicMin._proof_1 : Std.MinEqOr ℝ := sorry -- construction hole
theorem cyclicMin._proof_2 : Std.MaxEqOr ℝ := sorry -- construction hole

section
attribute [local instance high] cyclicMin._proof_1 cyclicMin._proof_2
/-- The larger of the minima of `z` on the two closed arcs of the circle joining `s` and `t`. -/
noncomputable def cyclicMin (z : C(I, ℝ)) (s t : I) : ℝ :=
  max (intervalMin z s t) (min (intervalMin z 0 (min s t)) (intervalMin z (max s t) 1))
end

theorem cyclicCost._proof_1 : (1 + 1).AtLeastTwo := sorry -- construction hole

section
attribute [local instance high] cyclicCost._proof_1
/-- The cyclic label cost `z s + z t - 2 max (min_{[s,t]} z, min_{[0,s] ∪ [t,1]} z)` for `s ≤ t`,
extended by symmetry. -/
noncomputable def cyclicCost (z : C(I, ℝ)) (s t : I) : ℝ :=
  z s + z t - 2 * cyclicMin z s t
end

open scoped Classical in
/-- The cost of one link: free between two times of the same vertex of the tree coded by `e`,
the cyclic label cost otherwise. -/
noncomputable def chainLink (e z : C(I, ℝ)) (s t : I) : ℝ :=
  if codingDist e s t = 0 then 0 else cyclicCost z s t
/-- The infimum of the costs of the finite chains `s, r₁, …, r_k, t`. -/
noncomputable def dStar (e z : C(I, ℝ)) (s t : I) : ℝ :=
  ⨅ l : List I, ((s :: l).zipWith (chainLink e z) (l ++ [t])).sum

open MeasureTheory ProbabilityTheory BGW.ContinuumTrees
/-- The law `ν` on label paths is that of a centred Gaussian process with covariance
`min_{[s,t]} e`. -/
structure IsBrownianLabelLaw (e : C(I, ℝ)) (ν : Measure C(I, ℝ)) : Prop where
  gaussian : IsGaussianProcess (fun (t : I) (z : C(I, ℝ)) => z t) ν
  mean : ∀ t, ∫ z, z t ∂ν = 0
  covariance : ∀ s t, ∫ z, z s * z t ∂ν = Coding.intervalMin e s t
/-- `L` is the law of the standard Brownian excursion together with its Brownian labels. -/
def IsLabelledExcursionLaw (L : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))) : Prop :=
  ∃ κ : Kernel C(I, ℝ) C(I, ℝ), IsMarkovKernel κ ∧
    (L : Measure (C(I, ℝ) × C(I, ℝ))) = (StandardBrownianExcursion.law : Measure C(I, ℝ)) ⊗ₘ κ ∧
    ∀ᵐ e ∂(StandardBrownianExcursion.law : Measure C(I, ℝ)), IsBrownianLabelLaw e (κ e)

/-- A continuous function on the square that is a pseudometric on the unit interval. -/
structure IsPseudometricCode (c : C(I × I, ℝ)) : Prop where
  self : ∀ s, c (s, s) = 0
  comm : ∀ s t, c (s, t) = c (t, s)
  triangle : ∀ s t u, c (s, u) ≤ c (s, t) + c (t, u)
/-- The continuous pseudometrics on the unit interval, with the supremum distance. -/
abbrev PseudometricCode := {c : C(I × I, ℝ) // IsPseudometricCode c}

namespace PseudometricCode
/-- The unit interval, carrying the pseudometric `c` instead of its usual distance. -/
@[ext]
structure Point (c : PseudometricCode) where
  /-- The time represented by the point. -/
  time : I
set_option backward.privateInPublic true in
set_option backward.privateInPublic.warn false in
theorem Point.instPseudoMetricSpace._proof_1 (c : PseudometricCode) (x y : c.Point) :
    ↑(NNReal.mk ((fun p q => c.1 (p.time, q.time)) x y)
      (@dist_nonneg' (c.Point) x y (fun p q => c.1 (p.time, q.time))
        (fun p => c.2.self p.time)
        (fun p q => c.2.comm p.time q.time)
        (fun p q r => c.2.triangle p.time q.time r.time))) =
      ENNReal.ofReal (c.1 (x.time, y.time)) := sorry -- construction hole
theorem Point.instPseudoMetricSpace._proof_2 (c : PseudometricCode) :
    @uniformity c.Point
        (UniformSpace.ofDist (fun p q => c.1 (p.time, q.time))
          (fun p => c.2.self p.time)
          (fun p q => c.2.comm p.time q.time)
          (fun p q r => c.2.triangle p.time q.time r.time)) =
      ⨅ ε, ⨅ (_ : ε > 0), Filter.principal
        {p : c.Point × c.Point | c.1 (p.1.time, p.2.time) < ε} := sorry -- construction hole
theorem Point.instPseudoMetricSpace._proof_3 (c : PseudometricCode) :
    (@Bornology.cobounded c.Point
      (Bornology.ofDist (fun p q => c.1 (p.time, q.time))
        (fun p q => c.2.comm p.time q.time)
        (fun p q r => c.2.triangle p.time q.time r.time))).sets =
      {s | ∃ C, ∀ (x : c.Point), x ∈ sᶜ → ∀ (y : c.Point), y ∈ sᶜ →
        c.1 (x.time, y.time) ≤ C} := sorry -- construction hole
theorem Point.instPseudoMetricSpace._proof_4 (c : PseudometricCode) (p : c.Point) :
    c.1 (p.time, p.time) = 0 := sorry -- construction hole
theorem Point.instPseudoMetricSpace._proof_5 (c : PseudometricCode) (p q : c.Point) :
    c.1 (p.time, q.time) = c.1 (q.time, p.time) := sorry -- construction hole
theorem Point.instPseudoMetricSpace._proof_6 (c : PseudometricCode)
    (p q r : c.Point) : c.1 (p.time, r.time) ≤
      c.1 (p.time, q.time) + c.1 (q.time, r.time) := sorry -- construction hole
theorem Point.instPseudoMetricSpace._proof_7 (c : PseudometricCode) (x y : c.Point) :
    0 ≤ c.1 (x.time, y.time) := sorry -- construction hole
noncomputable instance Point.instPseudoMetricSpace (c : PseudometricCode) :
    PseudoMetricSpace (Point c) :=
  PseudoMetricSpace.mk
    (toDist := Dist.mk (fun p q => c.1 (p.time, q.time)))
    (Point.instPseudoMetricSpace._proof_4 c)
    (Point.instPseudoMetricSpace._proof_5 c)
    (Point.instPseudoMetricSpace._proof_6 c)
    (fun x y => ↑(NNReal.mk ((fun p q => c.1 (p.time, q.time)) x y)
      (Point.instPseudoMetricSpace._proof_7 c x y)))
    (Point.instPseudoMetricSpace._proof_1 c)
    (UniformSpace.ofDist (fun p q => c.1 (p.time, q.time))
      (Point.instPseudoMetricSpace._proof_4 c)
      (Point.instPseudoMetricSpace._proof_5 c)
      (Point.instPseudoMetricSpace._proof_6 c))
    (Point.instPseudoMetricSpace._proof_2 c)
    (Bornology.ofDist (fun p q => c.1 (p.time, q.time))
      (Point.instPseudoMetricSpace._proof_5 c)
      (Point.instPseudoMetricSpace._proof_6 c))
    (Point.instPseudoMetricSpace._proof_3 c)
/-- The metric space obtained from the unit interval by identifying times at zero distance. -/
abbrev Quotient (c : PseudometricCode) := SeparationQuotient (Point c)
noncomputable instance Quotient.instMeasurableSpace (c : PseudometricCode) :
    MeasurableSpace c.Quotient := borel _
/-- The projection of times to the coded metric space. -/
noncomputable def proj (c : PseudometricCode) (s : I) : c.Quotient :=
  SeparationQuotient.mk ⟨s⟩
theorem mass._proof_1 (c : PseudometricCode) :
    @IsProbabilityMeasure c.Quotient (PseudometricCode.Quotient.instMeasurableSpace c)
      (@Measure.map I c.Quotient
        (@Subtype.instMeasurableSpace ℝ (fun x => x ∈ unitInterval) Real.measurableSpace)
        (PseudometricCode.Quotient.instMeasurableSpace c) c.proj
        (@volume I unitInterval.instMeasureSpaceElemReal)) := sorry -- construction hole
/-- The image of Lebesgue measure on the coded metric space. -/
noncomputable def mass (c : PseudometricCode) : ProbabilityMeasure c.Quotient :=
  ⟨(volume : Measure I).map c.proj, mass._proof_1 c⟩
end PseudometricCode

/-- The chain pseudometric is continuous for the usual topology of the time interval. -/
theorem continuous_dStar (e z : C(I, ℝ)) :
    Continuous fun p : I × I => dStar e z p.1 p.2 := sorry -- construction hole
theorem dStarCode._proof_1 (e z : C(I, ℝ)) :
    IsPseudometricCode (ContinuousMap.mk (fun p : I × I => dStar e z p.1 p.2)
      (continuous_dStar e z)) := sorry -- construction hole
/-- The chain pseudometric coded as a continuous pseudometric on the unit interval. -/
noncomputable def dStarCode (e z : C(I, ℝ)) : PseudometricCode :=
  ⟨⟨fun p => dStar e z p.1 p.2, continuous_dStar e z⟩, dStarCode._proof_1 e z⟩

/-! ## Geodesics -/

/-- `γ` restricted to `[0, L]` is an isometric embedding. -/
def IsGeodesicPath {M : Type*} [PseudoMetricSpace M] (γ : ℝ → M) (L : ℝ) : Prop :=
  ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, dist (γ s) (γ t) = |s - t|

/-- Any two points are joined by a geodesic. -/
def HasGeodesics (M : Type*) [PseudoMetricSpace M] : Prop :=
  ∀ x y : M, ∃ γ : ℝ → M, IsGeodesicPath γ (dist x y) ∧ γ 0 = x ∧ γ (dist x y) = y

/-- The path `γ`, on `[0, dist x y]`, is a geodesic from `x` to `y`. -/
def IsGeodesicBetween {M : Type*} [PseudoMetricSpace M] (x y : M) (γ : ℝ → M) : Prop :=
  IsGeodesicPath γ (dist x y) ∧ γ 0 = x ∧ γ (dist x y) = y

open scoped Classical in
/-- For `0 ≤ r ≤ z s - min z`, the first time with label `z s - r` that is met from the time `s` in
cyclic order: the first one at or after `s` if some label at or after `s` is at most `z s - r`, and
otherwise the first one at or after `0`. -/
noncomputable def simpleTime (z : C(I, ℝ)) (s : I) (r : ℝ) : I :=
  if ∃ t, s ≤ t ∧ z t ≤ z s - r then sInf {t | s ≤ t ∧ z t = z s - r}
  else sInf {t | t ≤ s ∧ z t = z s - r}

/-! ## Hausdorff dimension -/

/-- **The Hausdorff dimension of the Brownian sphere is `4`**, almost surely. -/
theorem ae_dimH_eq_four :
    ∀ L : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ)), IsLabelledExcursionLaw L →
      ∀ᵐ (p : C(I, ℝ) × C(I, ℝ)) ∂(L : Measure (C(I, ℝ) × C(I, ℝ))),
        dimH (univ : Set (dStarCode p.1 p.2).Quotient) = 4 := sorry

/-! ## Volume of balls and geodesics -/

/-- **Volume of balls.** Almost surely, for each `δ ∈ (0, 1)`, there is a constant `C` such that
every closed ball of the Brownian sphere, of radius `r > 0`, has mass at most `C * r ^ (4 - δ)`. -/
theorem ae_forall_exists_mass_closedBall_le :
    ∀ L : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ)), IsLabelledExcursionLaw L →
      ∀ᵐ (p : C(I, ℝ) × C(I, ℝ)) ∂(L : Measure (C(I, ℝ) × C(I, ℝ))),
        ∀ δ ∈ Ioo (0 : ℝ) 1, ∃ C : ℝ, ∀ (x : (dStarCode p.1 p.2).Quotient) (r : ℝ), 0 < r →
          ((dStarCode p.1 p.2).mass : Measure (dStarCode p.1 p.2).Quotient).real
            (Metric.closedBall x r) ≤ C * r ^ (4 - δ) := sorry

/-- **The Brownian sphere is a geodesic space**, almost surely. -/
theorem ae_hasGeodesics :
    ∀ L : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ)), IsLabelledExcursionLaw L →
      ∀ᵐ (p : C(I, ℝ) × C(I, ℝ)) ∂(L : Measure (C(I, ℝ) × C(I, ℝ))),
        HasGeodesics (dStarCode p.1 p.2).Quotient := sorry

/-- **Two typical points are joined by one geodesic.** Almost surely, for almost all pairs of points
of the Brownian sphere, for the product of the mass measure with itself, there is one and only one
geodesic from the first point to the second. -/
theorem ae_ae_exists_unique_geodesic :
    ∀ L : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ)), IsLabelledExcursionLaw L →
      ∀ᵐ (p : C(I, ℝ) × C(I, ℝ)) ∂(L : Measure (C(I, ℝ) × C(I, ℝ))),
        ∀ᵐ (q : (dStarCode p.1 p.2).Quotient × (dStarCode p.1 p.2).Quotient)
            ∂(((dStarCode p.1 p.2).mass : Measure (dStarCode p.1 p.2).Quotient).prod
              ((dStarCode p.1 p.2).mass : Measure (dStarCode p.1 p.2).Quotient)),
          ∃ γ, IsGeodesicBetween q.1 q.2 γ ∧
            ∀ γ', IsGeodesicBetween q.1 q.2 γ' → EqOn γ' γ (Icc 0 (dist q.1 q.2)) := sorry

/-- **All geodesics to the point of least label are simple.** Almost surely, if the label is least
at the time `m`, the geodesics of the Brownian sphere from a point `x` to the point of `m` are the
simple geodesics from the times `s` that code `x`. At distance `r` from `x`, the one from `s` is at
the point of the first time at or after `s`, in cyclic order, with label `z s - r`. -/
theorem ae_isGeodesicBetween_iff_simpleTime :
    ∀ L : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ)), IsLabelledExcursionLaw L →
      ∀ᵐ (p : C(I, ℝ) × C(I, ℝ)) ∂(L : Measure (C(I, ℝ) × C(I, ℝ))),
        ∀ m : I, (∀ t, p.2 m ≤ p.2 t) →
          ∀ (x : (dStarCode p.1 p.2).Quotient) (γ : ℝ → (dStarCode p.1 p.2).Quotient),
            IsGeodesicBetween x ((dStarCode p.1 p.2).proj m) γ ↔
              ∃ s, (dStarCode p.1 p.2).proj s = x ∧
                ∀ r ∈ Icc 0 (dist x ((dStarCode p.1 p.2).proj m)),
                  γ r = (dStarCode p.1 p.2).proj (simpleTime p.2 s r) := sorry

/-! ## Identification of `D*` -/

/-- **Identification of `D*` by the law of one distance.** Let `(e, z)` be a labelled Brownian
excursion and let `D` be a random continuous function on the unit square, on the same probability
space. Suppose that almost surely `D` satisfies the triangle inequality, is at most the cyclic label
cost of `z`, and vanishes at two times that code the same point of the tree of `e`. Let `u, v` be
independent uniform times, the pair being independent of `(e, z, D)`. If `D (u, v)` has the law of
`z u - min z`, then almost surely `D` is the chain pseudometric `D*` of `(e, z)`. -/
theorem ae_forall_eq_dStar_of_map_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {e z : Ω → C(I, ℝ)} {D : Ω → C(I × I, ℝ)}
    (he : AEMeasurable e P) (hz : AEMeasurable z P) (hD : AEMeasurable D P)
    {L : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))} (hL : IsLabelledExcursionLaw L)
    (hlaw : P.map (fun ω => (e ω, z ω)) = (L : Measure (C(I, ℝ) × C(I, ℝ))))
    (htriangle : ∀ᵐ ω ∂P, ∀ s t u, D ω (s, u) ≤ D ω (s, t) + D ω (t, u))
    (hcost : ∀ᵐ ω ∂P, ∀ s t, D ω (s, t) ≤ cyclicCost (z ω) s t)
    (htree : ∀ᵐ ω ∂P, ∀ s t, codingDist (e ω) s t = 0 → D ω (s, t) = 0)
    (hpoint : (P.prod (volume : Measure (I × I))).map (fun x => D x.1 x.2) =
      (P.prod (volume : Measure (I × I))).map (fun x => z x.1 x.2.1 - ⨅ r, z x.1 r)) :
    ∀ᵐ ω ∂P, ∀ s t, D ω (s, t) = dStar (e ω) (z ω) s t := sorry

end BrownianMap

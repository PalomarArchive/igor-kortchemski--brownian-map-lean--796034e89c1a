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
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import all Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# Statement-only Challenge for the Brownian map library

This file restates, using only Mathlib, six main theorems of the library `BrownianMap` together
with every definition outside Mathlib that their statements reach:

* `BrownianMap.uniformQuadrangulation_tendsto_ghp`: uniform rooted quadrangulations, with rescaled
  graph distances and the uniform probability measure on their vertices, converge in law to the
  Brownian map (also called the Brownian sphere) for the Gromov–Hausdorff–Prokhorov topology;
* `BrownianMap.tendsto_codingTripleLaw`: the rescaled contour, labels and corner distances of
  uniform labelled trees converge jointly in law to `(e, z, D*)`;
* `BrownianMap.exists_tendsto_codingTripleLaw`: subsequential limits in law of these triples exist;
* `BrownianMap.quadrangulation_limit_eq_dStar`: in every such limit, the distances are `D*`;
* `BrownianMap.dStar_twoPoint_law`: the law of the distance `D*` between two uniform times;
* `BrownianMap.existsUnique_isLabelledExcursionLaw`: the law of the labelled Brownian excursion
  exists and is unique.

The proofs of these theorems, and of the facts used inside the definitions, are deliberate holes
(`sorry`). `BrownianMapSolution` proves them and does not import this file. The names ending in
`._proof_1` and the like are those that Lean generates in the library for proofs inside definitions.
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

namespace BGW
/-- Finite rooted ordered trees, with no vertex labels. -/
def PlaneTree : Type := WType (fun n : ℕ => Fin n)

namespace PlaneTree
/-- A tree is determined by the ordered list of subtrees attached to its root. -/
def equivChildren : PlaneTree ≃ List PlaneTree :=
  (WType.equivSigma (fun n : ℕ => Fin n)).trans List.equivSigmaTuple.symm
/-- The ordered subtrees attached to the root. -/
def children (t : PlaneTree) : List PlaneTree := equivChildren t
/-- Bottom-up recursion: `fold g` applies `g` to the values already computed at the
children of the root, in child order. -/
def fold {β : Type*} (g : List β → β) : PlaneTree → β :=
  WType.elim β fun ⟨_, f⟩ => g (List.ofFn f)
/-- The number of vertices, including the root. -/
def size : PlaneTree → ℕ :=
  fold fun ns => 1 + @List.sum ℕ instAddNat
  (@AddZero.toZero ℕ (@AddZeroClass.toAddZero ℕ (@AddMonoid.toAddZeroClass ℕ Nat.instAddMonoid))) ns
/-- Lookup of a fringe subtree. `none` means that the address is not a vertex.
The returned tree is re-rooted: its addresses start at `[]` again. -/
def fringe? : PlaneTree → List ℕ → Option PlaneTree
  | t, [] => some t
  | t, i :: u => t.children[i]?.bind (fun s => s.fringe? u)
/-- An address belongs to the tree exactly when fringe lookup succeeds. -/
def IsVertex (t : PlaneTree) (u : List ℕ) : Prop := ∃ s, t.fringe? u = some s
@[simp] theorem isVertex_nil (t : PlaneTree) : t.IsVertex [] := ⟨t, rfl⟩
/-- Every prefix of a vertex address is a vertex address. -/
theorem IsVertex.prefix {t : PlaneTree} {u v : List ℕ}
    (h : t.IsVertex (u ++ v)) : t.IsVertex u := sorry -- construction hole
/-- Present addresses of a fixed tree; this is a subtype, not a second tree representation. -/
def Vertex (t : PlaneTree) := {u : List ℕ // t.IsVertex u}
/-- Heights along the complete depth-first contour, including both endpoint visits. -/
def contour : PlaneTree → List ℕ :=
  fold fun cs => 0 :: (cs.map (fun c => c.map Nat.succ ++ [0])).flatten
/-- Vertex addresses along the complete contour, including both endpoint visits. -/
def vertexContour : PlaneTree → List (List ℕ) :=
  fold fun cs => [] :: (cs.mapIdx fun i c => c.map (List.cons i) ++ [[]]).flatten
theorem contourFunction._proof_2 (t : PlaneTree) (i : Fin t.contour.length) :
    i.val < t.contour.length := sorry -- construction hole
theorem contourFunction._proof_3 (t : PlaneTree) :
    Continuous fun s : unitInterval =>
      ∑ i : Fin t.contour.length, (t.contour[i.val]'(contourFunction._proof_2 t i) : ℝ) *
    max 0 (1 - |((t.contour.length - 1 : ℕ) : ℝ) * (s : ℝ) - (i : ℝ)|) := sorry -- construction hole
/-- The polygonal contour as a continuous function on the unit interval. -/
noncomputable def contourFunction (t : PlaneTree) : C(unitInterval, ℝ) where
  toFun s := ∑ i : Fin t.contour.length, (t.contour[i.val]'(contourFunction._proof_2 t i) : ℝ) *
    max 0 (1 - |((t.contour.length - 1 : ℕ) : ℝ) * (s : ℝ) - (i : ℝ)|)
  continuous_toFun := contourFunction._proof_3 t
end PlaneTree
end BGW

open MeasureTheory ProbabilityTheory

namespace BGW.ContinuumTrees.BrownianBridge
/-- A unit-interval time viewed as a nonnegative real Brownian time. -/
def time (t : unitInterval) : ℝ≥0 := ⟨(t : ℝ), unitInterval.nonneg t⟩
theorem path._proof_1 (ω : ℝ≥0 → ℝ) :
    Continuous fun t =>
      brownian (time t) ω - brownian 0 ω -
        (t : ℝ) * (brownian 1 ω - brownian 0 ω) := sorry -- construction hole
/-- The anchored continuous path obtained from the constructed Brownian motion. -/
noncomputable def path (ω : ℝ≥0 → ℝ) : C(unitInterval, ℝ) where
  toFun t := brownian (time t) ω - brownian 0 ω -
    (t : ℝ) * (brownian 1 ω - brownian 0 ω)
  continuous_toFun := path._proof_1 ω
theorem law._proof_1 :
  MeasureTheory.IsProbabilityMeasure (Measure.map path gaussianLimit) := sorry -- construction hole
/-- The genuine pushforward of the constructed Brownian probability measure. -/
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
/-- The duration-one BES(3) bridge law from zero to zero. -/
noncomputable def law : ProbabilityMeasure C(unitInterval, ℝ) :=
  let bridges : ProbabilityMeasure (Fin 3 → C(unitInterval, ℝ)) :=
    ⟨Measure.pi (fun _ : Fin 3 => (BrownianBridge.law : Measure C(unitInterval, ℝ))),
      law._proof_1⟩
  bridges.map radialPath
end BGW.ContinuumTrees.StandardBrownianExcursion

open Finset
open scoped unitInterval

namespace BrownianMap
/-- The tent function, equal to `1` at `0`, vanishing outside `(-1, 1)` and affine on each side. -/
def tent (x : ℝ) : ℝ := max 0 (1 - |x|)
theorem interpolate._proof_1 (N : ℕ) (a : ℕ → ℝ) :
    Continuous fun s : I =>
      ∑ i ∈ range (N + 1), a i * tent (N * s - i) := sorry -- construction hole
/-- The function on `[0,1]` with value `a i` at `i / N`, affine between consecutive grid times. -/
def interpolate (N : ℕ) (a : ℕ → ℝ) : C(I, ℝ) where
  toFun s := ∑ i ∈ range (N + 1), a i * tent (N * s - i)
  continuous_toFun := interpolate._proof_1 N a
theorem interpolate₂._proof_1 (N : ℕ) (a : ℕ → ℕ → ℝ) :
    Continuous fun p : I × I =>
      ∑ i ∈ range (N + 1), ∑ j ∈ range (N + 1),
        a i j * (tent (N * p.1 - i) * tent (N * p.2 - j)) := sorry -- construction hole
/-- The function on `[0,1]²` with value `a i j` at `(i / N, j / N)`, affine in each variable on each
cell of the grid. -/
def interpolate₂ (N : ℕ) (a : ℕ → ℕ → ℝ) : C(I × I, ℝ) where
  toFun p := ∑ i ∈ range (N + 1), ∑ j ∈ range (N + 1),
    a i j * (tent (N * p.1 - i) * tent (N * p.2 - j))
  continuous_toFun := interpolate₂._proof_1 N a
theorem uniformLaw._proof_2 (α : Type*) [Finite α] [Nonempty α] [MeasurableSpace α] :
    IsProbabilityMeasure
      (Measure.uniformOfFinset (@Finset.univ α (Fintype.ofFinite α))) := sorry -- construction hole
open MeasureTheory in
/-- The uniform probability measure on a finite nonempty type. -/
noncomputable def uniformLaw (α : Type*) [Finite α] [Nonempty α] [MeasurableSpace α] :
    ProbabilityMeasure α :=
  ⟨Measure.uniformOfFinset (@Finset.univ α (Fintype.ofFinite α)), uniformLaw._proof_2 α⟩
/-- The scale `(9 / (8 n))^{1/4}` of distances in a quadrangulation with `n` faces. -/
noncomputable def distanceScale (n : ℕ) : ℝ := (9 / (8 * n)) ^ (1 / 4 : ℝ)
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
open BGW BGW.PlaneTree
/-- A plane tree with `n` edges and integer labels on its vertices, equal to `0` at the root and
varying by at most `1` along each edge. -/
@[ext]
structure LabelledTree (n : ℕ) where
  /-- The plane tree. -/
  tree : PlaneTree
  size_eq : tree.size = n + 1
  /-- The label of a vertex. -/
  label : tree.Vertex → ℤ
  label_root : label ⟨[], isVertex_nil tree⟩ = 0
  label_step : ∀ (u : List ℕ) (i : ℕ) (h : tree.IsVertex (u ++ [i])),
    |label ⟨u ++ [i], h⟩ - label ⟨u, h.prefix⟩| ≤ 1

namespace LabelledTree
variable {n : ℕ} (T : LabelledTree n)
theorem corner._proof_1 {n : ℕ} (T : LabelledTree n) (i : ℕ) :
    T.tree.IsVertex (T.tree.vertexContour.getD i []) := sorry -- construction hole
/-- The vertex at corner `i` of the tree, for `0 ≤ i ≤ 2 n`; the corners `0` and `2 n` are the root
corner. Beyond `2 n` the value is the root, by convention. -/
def corner (i : ℕ) : T.tree.Vertex :=
  ⟨T.tree.vertexContour.getD i [], corner._proof_1 T i⟩
/-- The label of corner `i`. -/
def cornerLabel (i : ℕ) : ℤ := T.label (T.corner i)
/-- Corner `k` is met strictly after `i` and strictly before `j` when the corners are visited in
cyclic order from `i`. -/
def CyclicallyBetween (i k j : ℕ) : Prop := (i < k ∧ k < j) ∨ (j < i ∧ (i < k ∨ k < j))
/-- Corner `j` succeeds corner `i`: the first corner after `i`, cyclically, with label one less. -/
def IsSuccessor (i j : ℕ) : Prop :=
  i < 2 * n ∧ j < 2 * n ∧ T.cornerLabel j = T.cornerLabel i - 1 ∧
    ∀ k < 2 * n, CyclicallyBetween i k j → T.cornerLabel i ≤ T.cornerLabel k
/-- The edge from corner `i` ends at vertex `x`: the successor's vertex, or `none` if minimal. -/
def CornerTarget (i : ℕ) : Option T.tree.Vertex → Prop
  | some v => ∃ j, T.IsSuccessor i j ∧ T.corner j = v
  | none => ∀ v, T.cornerLabel i ≤ T.label v
/-- The edges of the coded quadrangulation, oriented from a corner to its successor. -/
def SuccessorEdge : Option T.tree.Vertex → Option T.tree.Vertex → Prop
  | some u, x => ∃ i < 2 * n, T.corner i = u ∧ T.CornerTarget i x
  | none, _ => False
/-- The graph of the quadrangulation coded by a labelled tree, on the vertices of the tree and one
extra vertex `none`. Multiple edges are forgotten: only distances are used. -/
def graph : SimpleGraph (Option T.tree.Vertex) := SimpleGraph.fromRel T.SuccessorEdge
theorem contourCode._proof_1 : ContinuousConstSMul ℝ ℝ := sorry -- construction hole
theorem contourCode._proof_2 : (1 + 1).AtLeastTwo := sorry -- construction hole

section
attribute [local instance high] contourCode._proof_1

section
attribute [local instance high] contourCode._proof_2
/-- The contour function of the tree, with time `2 n t` and heights divided by `√(2 n)`. -/
noncomputable def contourCode : C(I, ℝ) := (√(2 * n))⁻¹ • T.tree.contourFunction
end

/-- The labels along the contour, with time `2 n t` and values multiplied by `(9 / (8 n))^{1/4}`. -/
noncomputable def labelCode : C(I, ℝ) :=
  distanceScale n • interpolate (2 * n) fun i => T.cornerLabel i
/-- The graph distances between corners in the coded quadrangulation, with times `2 n s, 2 n t` and
values multiplied by `(9 / (8 n))^{1/4}`. -/
noncomputable def distanceCode : C(I × I, ℝ) :=
  distanceScale n • interpolate₂ (2 * n) fun i j =>
    T.graph.dist (some (T.corner i)) (some (T.corner j))
end

/-- The rescaled contour, labels and corner distances. -/
noncomputable def codingTriple : C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ) :=
  (T.contourCode, T.labelCode, T.distanceCode)
instance instFinite : Finite (LabelledTree n) := sorry -- construction hole
instance instNonempty : Nonempty (LabelledTree n) := sorry -- construction hole
instance instMeasurableSpace : MeasurableSpace (LabelledTree n) := ⊤
end LabelledTree

open MeasureTheory in
/-- Joint law of the rescaled contour, labels and corner distances of a uniform `LabelledTree n`. -/
noncomputable def codingTripleLaw (n : ℕ) :
    ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)) :=
  (uniformLaw (LabelledTree n)).map LabelledTree.codingTriple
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

end BrownianMap

/-! ## The Gromov–Hausdorff–Prokhorov space -/
namespace BGW.MetricMeasure
universe u u_1
/-- Over all common ambient metric spaces, the sum of the Lévy–Prokhorov distance of the image
measures and the Hausdorff distance of the images, for isometric embeddings of the two spaces. -/
@[nolint unusedArguments]
def ghpCosts {X Y : Type u} [MetricSpace X] [MeasurableSpace X] [MetricSpace Y]
    [MeasurableSpace Y] [CompactSpace X] [BorelSpace X] [CompactSpace Y] [BorelSpace Y]
    (μ : Measure X) (ν : Measure Y) : Set ℝ :=
  {r | ∃ Z : Type u, ∃ m : MetricSpace Z,
    letI := m
    letI : TopologicalSpace Z := m.toUniformSpace.toTopologicalSpace
    letI : MeasurableSpace Z := borel Z
    ∃ i : X → Z, ∃ j : Y → Z, Isometry i ∧ Isometry j ∧
      r = MeasureTheory.levyProkhorovDist (μ.map i) (ν.map j) +
        Metric.hausdorffDist (Set.range i) (Set.range j)}
/-- The Gromov–Hausdorff–Prokhorov infimum on represented compact measured spaces. -/
noncomputable def ghpDistance {X Y : Type u} [MetricSpace X] [MeasurableSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [CompactSpace X] [BorelSpace X]
    [CompactSpace Y] [BorelSpace Y] (μ : Measure X) (ν : Measure Y) : ℝ :=
  sInf (ghpCosts μ ν)
/-- A carrier whose distances are multiplied by one fixed positive real number. -/
def ScaledMetric (_c : Set.Ioi (0 : ℝ)) (X : Type u) : Type u := X

namespace ScaledMetric
variable (c : Set.Ioi (0 : ℝ)) {X : Type u}
/-- View a point in the carrier whose distances are scaled by `c`. -/
def toScaled (x : X) : ScaledMetric c X := x
/-- Recover the original point from the scaled carrier. -/
def ofScaled (x : ScaledMetric c X) : X := x
instance instTopologicalSpace [TopologicalSpace X] : TopologicalSpace (ScaledMetric c X) :=
  inferInstanceAs (TopologicalSpace X)
instance instMeasurableSpace [MeasurableSpace X] : MeasurableSpace (ScaledMetric c X) :=
  inferInstanceAs (MeasurableSpace X)
theorem instMetricSpace._proof_1 (c : Set.Ioi (0 : ℝ)) {X : Type u_1} [MetricSpace X]
    (x : ScaledMetric c X) :
    (c : ℝ) * dist (ofScaled c x) (ofScaled c x) = 0 := sorry -- construction hole
theorem instMetricSpace._proof_2 (c : Set.Ioi (0 : ℝ)) {X : Type u_1} [MetricSpace X]
    (x y : ScaledMetric c X) :
    (c : ℝ) * dist (ofScaled c x) (ofScaled c y) =
      (c : ℝ) * dist (ofScaled c y) (ofScaled c x) := sorry -- construction hole
theorem instMetricSpace._proof_3 (c : Set.Ioi (0 : ℝ)) {X : Type u_1} [MetricSpace X]
    (x y z : ScaledMetric c X) :
    (c : ℝ) * dist (ofScaled c x) (ofScaled c z) ≤
      (c : ℝ) * dist (ofScaled c x) (ofScaled c y) +
        (c : ℝ) * dist (ofScaled c y) (ofScaled c z) := sorry -- construction hole
theorem instMetricSpace._proof_4 (c : Set.Ioi (0 : ℝ)) {X : Type u_1} [MetricSpace X]
    (s : Set (ScaledMetric c X)) :
    IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ (y : ScaledMetric c X),
      (c : ℝ) * dist (ofScaled c x) (ofScaled c y) < ε → y ∈ s := sorry -- construction hole
theorem instMetricSpace._proof_5 (c : Set.Ioi (0 : ℝ)) {X : Type u_1} [MetricSpace X]
    (x y : ScaledMetric c X) :
    (c : ℝ) * dist (ofScaled c x) (ofScaled c y) = 0 → x = y := sorry -- construction hole
noncomputable instance instMetricSpace [MetricSpace X] : MetricSpace (ScaledMetric c X) :=
  MetricSpace.ofDistTopology (fun x y => (c : ℝ) * dist (ofScaled c x) (ofScaled c y))
    (instMetricSpace._proof_1 c) (instMetricSpace._proof_2 c)
    (instMetricSpace._proof_3 c) (instMetricSpace._proof_4 c)
    (instMetricSpace._proof_5 c)
end ScaledMetric
/-- A nonempty compact metric space equipped with a Borel probability measure. -/
structure CompactMeasuredSpace where
  /-- The whole underlying space, including points outside the measure support. -/
  carrier : Type u
  /-- The metric structure on the carrier. -/
  metric : MetricSpace carrier
  nonempty : Nonempty carrier
  compact : @CompactSpace carrier metric.toUniformSpace.toTopologicalSpace
  /-- The measurable structure, required below to be the Borel structure. -/
  measurable : MeasurableSpace carrier
  borel : @BorelSpace carrier metric.toUniformSpace.toTopologicalSpace measurable
  /-- The probability measure on the carrier, without a full-support requirement. -/
  law : @ProbabilityMeasure carrier measurable

namespace CompactMeasuredSpace
instance instMetricSpaceCarrier (X : CompactMeasuredSpace.{u_1}) : MetricSpace X.carrier :=
  X.metric
instance instCompactSpaceCarrier (X : CompactMeasuredSpace.{u_1}) : CompactSpace X.carrier :=
  X.compact
instance instMeasurableSpaceCarrier (X : CompactMeasuredSpace.{u_1}) :
    MeasurableSpace X.carrier := X.measurable
instance instBorelSpaceCarrier (X : CompactMeasuredSpace.{u_1}) : BorelSpace X.carrier := X.borel
/-- Measure-preserving isometry of the whole compact space. -/
def MeasuredIsometry (X Y : CompactMeasuredSpace.{u}) : Prop :=
  ∃ e : X.carrier ≃ᵢ Y.carrier,
    (X.law : Measure X.carrier).map e = (Y.law : Measure Y.carrier)
theorem measuredIsometrySetoid._proof_1 :
    Equivalence MeasuredIsometry.{u_1} := sorry -- construction hole
/-- The whole-space measured-isometry equivalence relation on compact measured spaces. -/
def measuredIsometrySetoid : Setoid CompactMeasuredSpace.{u} :=
  Setoid.mk MeasuredIsometry measuredIsometrySetoid._proof_1
/-- The GHP infimum on represented spaces. -/
noncomputable def distance (X Y : CompactMeasuredSpace.{u}) : ℝ :=
  ghpDistance (X.law : Measure X.carrier) (Y.law : Measure Y.carrier)
theorem distance_congr {X Y X' Y' : CompactMeasuredSpace.{u}}
    (hX : MeasuredIsometry X X') (hY : MeasuredIsometry Y Y') :
    distance X Y = distance X' Y' := sorry -- construction hole
theorem of._proof_1 (X : Type u_1) [Nonempty X] : Nonempty X := sorry -- construction hole
theorem of._proof_2 (X : Type u_1) [inst : MetricSpace X] [CompactSpace X] :
    @CompactSpace X (@UniformSpace.toTopologicalSpace X
      (@PseudoMetricSpace.toUniformSpace X
        (@MetricSpace.toPseudoMetricSpace X (@inferInstance (MetricSpace X) inst))))
   := sorry -- construction hole
theorem of._proof_3 (X : Type u_1) [inst : MetricSpace X] [inst_1 : MeasurableSpace X]
    [BorelSpace X] :
    @BorelSpace X (@UniformSpace.toTopologicalSpace X
      (@PseudoMetricSpace.toUniformSpace X
        (@MetricSpace.toPseudoMetricSpace X (@inferInstance (MetricSpace X) inst))))
      (@inferInstance (MeasurableSpace X) inst_1) := sorry -- construction hole
/-- Bundle an existing space and its actual probability measure. -/
def of (X : Type u) [MetricSpace X] [Nonempty X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : ProbabilityMeasure X) :
    CompactMeasuredSpace.{u} :=
  CompactMeasuredSpace.mk X inferInstance (of._proof_1 X) (of._proof_2 X)
    inferInstance (of._proof_3 X) μ
theorem scale._proof_1 :
    ∀ (factor : ℝ) (hfactor : 0 < factor) (X : CompactMeasuredSpace.{u_1}),
      Nonempty (ScaledMetric ⟨factor, hfactor⟩ X.carrier) := sorry -- construction hole
theorem scale._proof_2 :
    ∀ (factor : ℝ) (hfactor : 0 < factor) (X : CompactMeasuredSpace.{u_1}),
      CompactSpace (ScaledMetric ⟨factor, hfactor⟩ X.carrier) := sorry -- construction hole
theorem scale._proof_3 :
    ∀ (factor : ℝ) (hfactor : 0 < factor) (X : CompactMeasuredSpace.{u_1}),
      BorelSpace (ScaledMetric ⟨factor, hfactor⟩ X.carrier) := sorry -- construction hole
/-- Multiply distances by `factor > 0`, transporting the unchanged probability measure. -/
noncomputable def scale (factor : ℝ) (hfactor : 0 < factor) (X : CompactMeasuredSpace.{u}) :
    CompactMeasuredSpace.{u} :=
  @CompactMeasuredSpace.of (ScaledMetric ⟨factor, hfactor⟩ X.carrier)
    (ScaledMetric.instMetricSpace ⟨factor, hfactor⟩)
    (scale._proof_1 factor hfactor X) (scale._proof_2 factor hfactor X)
    (ScaledMetric.instMeasurableSpace ⟨factor, hfactor⟩)
    (scale._proof_3 factor hfactor X)
    (X.law.map (ScaledMetric.toScaled ⟨factor, hfactor⟩))
theorem measuredIsometry_scale (factor : ℝ) (hfactor : 0 < factor)
    {X Y : CompactMeasuredSpace.{u}} (h : MeasuredIsometry X Y) :
    MeasuredIsometry (CompactMeasuredSpace.scale factor hfactor X)
      (CompactMeasuredSpace.scale factor hfactor Y) := sorry -- construction hole
end CompactMeasuredSpace

/-- Compact measured spaces modulo measure-preserving isometry of the whole space. The distance
below vanishes only between equal classes (proved in random-trees-lean): it is a metric. -/
def MeasuredGHSpace : Type (u + 1) := Quotient CompactMeasuredSpace.measuredIsometrySetoid.{u}
/-- Take the class of a compact measured space under whole-space measured isometry. -/
def toMeasuredGHSpace (X : CompactMeasuredSpace.{u}) : MeasuredGHSpace.{u} :=
  Quotient.mk CompactMeasuredSpace.measuredIsometrySetoid X

namespace MeasuredGHSpace
theorem instPseudoMetricSpace._proof_1 :
    ∀ (X : MeasuredGHSpace.{u_1}), Quotient.lift₂ CompactMeasuredSpace.distance
  (fun _ _ _ _ a b => CompactMeasuredSpace.distance_congr a b) X X = 0 := sorry -- construction hole
theorem instPseudoMetricSpace._proof_2 :
    ∀ (X Y : MeasuredGHSpace.{u_1}), Quotient.lift₂ CompactMeasuredSpace.distance
  (fun _ _ _ _ a b => CompactMeasuredSpace.distance_congr a b) X Y =
    Quotient.lift₂ CompactMeasuredSpace.distance
  (fun _ _ _ _ a b => CompactMeasuredSpace.distance_congr a b) Y X := sorry -- construction hole
theorem instPseudoMetricSpace._proof_3 :
    ∀ (X Y Z : MeasuredGHSpace.{u_1}), Quotient.lift₂ CompactMeasuredSpace.distance
  (fun _ _ _ _ a b => CompactMeasuredSpace.distance_congr a b) X Z ≤
    Quotient.lift₂ CompactMeasuredSpace.distance
      (fun _ _ _ _ a b => CompactMeasuredSpace.distance_congr a b) X Y +
    Quotient.lift₂ CompactMeasuredSpace.distance
  (fun _ _ _ _ a b => CompactMeasuredSpace.distance_congr a b) Y Z := sorry -- construction hole
set_option backward.privateInPublic true in
set_option backward.privateInPublic.warn false in
theorem instPseudoMetricSpace._proof_4 :
    ∀ (x y : MeasuredGHSpace.{u_1}),
      ↑(NNReal.mk
        (Quotient.lift₂ CompactMeasuredSpace.distance
          (fun _ _ _ _ hX hY => CompactMeasuredSpace.distance_congr hX hY) x y)
        (@dist_nonneg' MeasuredGHSpace.{u_1} x y
          (Quotient.lift₂ CompactMeasuredSpace.distance
            (fun _ _ _ _ hX hY => CompactMeasuredSpace.distance_congr hX hY))
          (fun X => instPseudoMetricSpace._proof_1 X)
          (fun X Y => instPseudoMetricSpace._proof_2 X Y)
          (fun X Y Z => instPseudoMetricSpace._proof_3 X Y Z))) =
      ENNReal.ofReal (Quotient.lift₂ CompactMeasuredSpace.distance
    (fun _ _ _ _ a b => CompactMeasuredSpace.distance_congr a b) x y) := sorry -- construction hole
theorem instPseudoMetricSpace._proof_5 :
    @uniformity MeasuredGHSpace.{u_1}
        (UniformSpace.ofDist
          (Quotient.lift₂ CompactMeasuredSpace.distance
            (fun _ _ _ _ hX hY => CompactMeasuredSpace.distance_congr hX hY))
          (fun X => instPseudoMetricSpace._proof_1 X)
          (fun X Y => instPseudoMetricSpace._proof_2 X Y)
          (fun X Y Z => instPseudoMetricSpace._proof_3 X Y Z)) =
      ⨅ ε, ⨅ (_ : ε > 0), Filter.principal
        {p : MeasuredGHSpace.{u_1} × MeasuredGHSpace.{u_1} |
          Quotient.lift₂ CompactMeasuredSpace.distance
            (fun _ _ _ _ a b => CompactMeasuredSpace.distance_congr a b) p.1 p.2 < ε}
     := sorry -- construction hole
theorem instPseudoMetricSpace._proof_6 :
    (@Bornology.cobounded MeasuredGHSpace.{u_1}
      (Bornology.ofDist
        (Quotient.lift₂ CompactMeasuredSpace.distance
          (fun _ _ _ _ hX hY => CompactMeasuredSpace.distance_congr hX hY))
        (fun X Y => instPseudoMetricSpace._proof_2 X Y)
        (fun X Y Z => instPseudoMetricSpace._proof_3 X Y Z))).sets =
      {s | ∃ C, ∀ (x : MeasuredGHSpace.{u_1}), x ∈ sᶜ →
        ∀ (y : MeasuredGHSpace.{u_1}), y ∈ sᶜ →
          Quotient.lift₂ CompactMeasuredSpace.distance
            (fun _ _ _ _ hX hY => CompactMeasuredSpace.distance_congr hX hY) x y ≤ C}
     := sorry -- construction hole
theorem instPseudoMetricSpace._proof_7 :
    ∀ (x y : MeasuredGHSpace.{u_1}), 0 ≤ Quotient.lift₂ CompactMeasuredSpace.distance
  (fun _ _ _ _ a b => CompactMeasuredSpace.distance_congr a b) x y := sorry -- construction hole
/-- The quotient of compact measured spaces is a pseudometric space for the GHP distance. -/
noncomputable instance instPseudoMetricSpace : PseudoMetricSpace MeasuredGHSpace.{u} :=
  PseudoMetricSpace.mk
    (toDist := Dist.mk (Quotient.lift₂ CompactMeasuredSpace.distance
      (fun _ _ _ _ hX hY => CompactMeasuredSpace.distance_congr hX hY)))
    (fun X => instPseudoMetricSpace._proof_1 X)
    (fun X Y => instPseudoMetricSpace._proof_2 X Y)
    (fun X Y Z => instPseudoMetricSpace._proof_3 X Y Z)
    (fun x y => ↑(NNReal.mk
      (Quotient.lift₂ CompactMeasuredSpace.distance
        (fun _ _ _ _ hX hY => CompactMeasuredSpace.distance_congr hX hY) x y)
      (instPseudoMetricSpace._proof_7 x y)))
    instPseudoMetricSpace._proof_4
    (UniformSpace.ofDist
      (Quotient.lift₂ CompactMeasuredSpace.distance
        (fun _ _ _ _ hX hY => CompactMeasuredSpace.distance_congr hX hY))
      (fun X => instPseudoMetricSpace._proof_1 X)
      (fun X Y => instPseudoMetricSpace._proof_2 X Y)
      (fun X Y Z => instPseudoMetricSpace._proof_3 X Y Z))
    instPseudoMetricSpace._proof_5
    (Bornology.ofDist
      (Quotient.lift₂ CompactMeasuredSpace.distance
        (fun _ _ _ _ hX hY => CompactMeasuredSpace.distance_congr hX hY))
      (fun X Y => instPseudoMetricSpace._proof_2 X Y)
      (fun X Y Z => instPseudoMetricSpace._proof_3 X Y Z))
    instPseudoMetricSpace._proof_6
noncomputable instance instMeasurableSpace : MeasurableSpace MeasuredGHSpace.{u} :=
  borel MeasuredGHSpace.{u}
instance instBorelSpace : BorelSpace MeasuredGHSpace.{u} := ⟨rfl⟩
/-- Positive spatial scaling on whole-carrier unrooted measured isometry classes. -/
noncomputable def scale (factor : ℝ) (hfactor : 0 < factor) :
    MeasuredGHSpace.{u} → MeasuredGHSpace.{u} :=
  Quotient.map (CompactMeasuredSpace.scale factor hfactor)
    (fun _ _ h => CompactMeasuredSpace.measuredIsometry_scale factor hfactor h)
end MeasuredGHSpace
end BGW.MetricMeasure

/-! ## Rooted planar maps, as rotation systems -/
namespace BGW.RandomMaps
universe u_1
/-- Permutation orbits, quotienting by Mathlib's `SameCycle` relation. -/
abbrev OrbitClass {D : Type u_1} (f : Equiv.Perm D) :=
  Quotient (Equiv.Perm.SameCycle.setoid f)
/-- The orbit containing a chosen dart. -/
def orbit {D : Type u_1} (f : Equiv.Perm D) (d : D) : OrbitClass f := Quotient.mk _ d
/-- Reachability by a finite word in `a`, `b`, and their inverses. -/
def RotationConnected {D : Type u_1} (a b : Equiv.Perm D) : Prop :=
  ∀ d e : D, ∃ gs : List (Equiv.Perm D),
    (∀ g ∈ gs, g = a ∨ g = a.symm ∨ g = b ∨ g = b.symm) ∧
      (gs.foldl (fun x g => g x) d = e)
/-- A connected bipartite genus-zero rotation system on `2 m` darts: a planar map with `m` edges.
Every quadrangulation of the sphere is bipartite, so this loses none. -/
structure BDGJSRotationSystem (m : ℕ) where
  /-- The fixed-point-free involution pairing the two darts of each edge. -/
  edge : Equiv.Perm (Fin (2 * m))
  /-- The cyclic permutation of darts around vertices. -/
  vertex : Equiv.Perm (Fin (2 * m))
  edge_involutive : ∀ d, edge (edge d) = d
  edge_fixedPointFree : ∀ d, edge d ≠ d
  bipartite : ∃ c : Fin (2 * m) → Bool,
    (∀ d, c (edge d) = !c d) ∧ ∀ d, c (vertex d) = c d
  connected : RotationConnected edge vertex
  genus_zero : Nat.card (OrbitClass vertex) +
    Nat.card (OrbitClass (edge.trans vertex)) = m + 2
/-- The face permutation, applying `edge` first and then `vertex`. -/
@[no_expose] def facePerm {m : ℕ} (R : BDGJSRotationSystem m) : Equiv.Perm (Fin (2 * m)) :=
  R.edge.trans R.vertex
/-- A raw oriented rooted map before choosing a point. -/
structure RawOrientedRootedMap (m : ℕ) where
  /-- The underlying rotation system. -/
  rotation : BDGJSRotationSystem m
  /-- The distinguished oriented root dart. -/
  rootDart : Fin (2 * m)
/-- Isomorphism: a bijection of darts commuting with `edge` and `vertex` and preserving the root. -/
@[no_expose] def RawOrientedRootedMapIso {m : ℕ} (R S : RawOrientedRootedMap m) : Prop :=
  ∃ (e : Fin (2 * m) ≃ Fin (2 * m))
    (_hα : ∀ d, e (R.rotation.edge d) = S.rotation.edge (e d))
    (_hσ : ∀ d, e (R.rotation.vertex d) = S.rotation.vertex (e d)),
    e R.rootDart = S.rootDart
/-- Oriented rooted isomorphism of raw maps is an equivalence relation. -/
theorem rawOrientedRootedMapIso_equivalence (m : ℕ) :
    Equivalence (@RawOrientedRootedMapIso m) := sorry -- construction hole
/-- The equivalence relation of oriented rooted isomorphism on raw maps. -/
@[no_expose] def orientedRootedMapSetoid (m : ℕ) : Setoid (RawOrientedRootedMap m) where
  r := RawOrientedRootedMapIso
  iseqv := rawOrientedRootedMapIso_equivalence m
/-- Isomorphism classes of rooted bipartite planar maps with `m` edges; the root is a dart. -/
@[no_expose] def OrientedRootedBipartiteMap (m : ℕ) := Quotient (orientedRootedMapSetoid m)

namespace OrientedRootedBipartiteMap
/-- Include a raw oriented rooted map in its isomorphism quotient. -/
@[no_expose] def ofRaw {m : ℕ} (R : RawOrientedRootedMap m) : OrientedRootedBipartiteMap m :=
  Quotient.mk _ R
/-- Eliminate a quotient map using invariance under oriented rooted isomorphism. -/
@[no_expose] protected def elim {m : ℕ} {α : Sort u_1} (f : RawOrientedRootedMap m → α)
    (h : ∀ R S, RawOrientedRootedMapIso R S → f R = f S) :
    OrientedRootedBipartiteMap m → α :=
  Quotient.lift f fun _ _ hRS => h _ _ hRS
end OrientedRootedBipartiteMap

/-- Adjacency in the simplification of a rotation system. -/
@[no_expose] def mapAdj {m : ℕ} (R : BDGJSRotationSystem m)
    (v w : OrbitClass R.vertex) : Prop :=
  ∃ d, orbit R.vertex d = v ∧ orbit R.vertex (R.edge d) = w
/-- Adjacency in the simplified map is symmetric. -/
theorem mapAdj_symm {m : ℕ} (R : BDGJSRotationSystem m) :
    Std.Symm (mapAdj R) := sorry -- construction hole
/-- Adjacency in the simplified map has no loops. -/
theorem mapAdj_irrefl {m : ℕ} (R : BDGJSRotationSystem m) :
    Std.Irrefl (mapAdj R) := sorry -- construction hole
/-- The simple graph used only for distances. -/
@[no_expose] def mapSimpleGraph {m : ℕ} (R : BDGJSRotationSystem m) :
    SimpleGraph (OrbitClass R.vertex) where
  Adj := mapAdj R
  symm := mapAdj_symm R
  loopless := mapAdj_irrefl R
/-- The cardinality of one face orbit, counted with corner multiplicity. -/
@[no_expose] noncomputable def faceDegree {m : ℕ} {R : BDGJSRotationSystem m}
    (f : OrbitClass (facePerm R)) : ℕ := Nat.card {d // orbit (facePerm R) d = f}
end BGW.RandomMaps

open BGW.MetricMeasure BGW.RandomMaps

namespace BrownianMap
/-- Every face of the rotation system has degree `4`. -/
def FacesHaveDegreeFour {m : ℕ} (R : BDGJSRotationSystem m) : Prop :=
  ∀ f : OrbitClass (facePerm R), faceDegree f = 4
/-- Rooted quadrangulations of the sphere with `n` faces: rooted maps with `2 n` edges whose faces
all have degree `4`. They have `n + 2` vertices, and multiple edges are allowed. -/
def RootedQuadrangulation (n : ℕ) :=
  {M : OrientedRootedBipartiteMap (2 * n) //
    ∃ R, OrientedRootedBipartiteMap.ofRaw R = M ∧ FacesHaveDegreeFour R.rotation}
instance RootedQuadrangulation.instFinite (n : ℕ) :
    Finite (RootedQuadrangulation n) := sorry -- construction hole
instance RootedQuadrangulation.instMeasurableSpace (n : ℕ) :
    MeasurableSpace (RootedQuadrangulation n) := ⊤
instance RootedQuadrangulation.instNonempty (n : ℕ) [NeZero n] :
    Nonempty (RootedQuadrangulation n) := sorry -- construction hole
/-- The graph of a map is connected. -/
theorem connected_mapSimpleGraph {m : ℕ} (R : BDGJSRotationSystem m) :
    (mapSimpleGraph R).Connected := sorry -- construction hole
/-- The vertices of a map, a type of its own that carries the graph distance. -/
@[ext]
structure MapVertex {m : ℕ} (R : BDGJSRotationSystem m) where
  /-- The vertex, as an orbit of darts. -/
  vertex : OrbitClass R.vertex

namespace MapVertex
variable {m : ℕ} (R : BDGJSRotationSystem m)
instance instFinite : Finite (MapVertex R) := sorry -- construction hole
instance instNonempty : Nonempty (MapVertex R) := sorry -- construction hole
theorem instMetricSpace._proof_1 (u : MapVertex R) :
    ((mapSimpleGraph R).dist u.vertex u.vertex : ℝ) = 0 := sorry -- construction hole
theorem instMetricSpace._proof_2 (u v : MapVertex R) :
    ((mapSimpleGraph R).dist u.vertex v.vertex : ℝ) =
      ((mapSimpleGraph R).dist v.vertex u.vertex : ℝ) := sorry -- construction hole
set_option backward.privateInPublic true in
set_option backward.privateInPublic.warn false in
theorem instMetricSpace._proof_3 (x y : MapVertex R) :
    ↑(NNReal.mk ((fun u v => ((mapSimpleGraph R).dist u.vertex v.vertex : ℝ)) x y)
      (@dist_nonneg' (MapVertex R) x y
        (fun u v => ((mapSimpleGraph R).dist u.vertex v.vertex : ℝ))
        (fun u => instMetricSpace._proof_1 R u)
        (fun u v => instMetricSpace._proof_2 R u v)
        (fun u v w => mod_cast (connected_mapSimpleGraph R).dist_triangle))) =
    ENNReal.ofReal ((mapSimpleGraph R).dist x.vertex y.vertex : ℝ) := sorry -- construction hole
theorem instMetricSpace._proof_4 :
    @uniformity (MapVertex R)
        (UniformSpace.ofDist (fun u v => ((mapSimpleGraph R).dist u.vertex v.vertex : ℝ))
          (fun u => instMetricSpace._proof_1 R u)
          (fun u v => instMetricSpace._proof_2 R u v)
          (fun u v w => mod_cast (connected_mapSimpleGraph R).dist_triangle)) =
      ⨅ (ε : ℝ), ⨅ (_ : ε > 0), Filter.principal
        {p : MapVertex R × MapVertex R |
          ((mapSimpleGraph R).dist p.1.vertex p.2.vertex : ℝ) < ε} := sorry -- construction hole
theorem instMetricSpace._proof_5 :
    (@Bornology.cobounded (MapVertex R)
      (Bornology.ofDist (fun u v => ((mapSimpleGraph R).dist u.vertex v.vertex : ℝ))
        (fun u v => instMetricSpace._proof_2 R u v)
        (fun u v w => mod_cast (connected_mapSimpleGraph R).dist_triangle))).sets =
      {s | ∃ (C : ℝ), ∀ (x : MapVertex R), x ∈ sᶜ → ∀ (y : MapVertex R), y ∈ sᶜ →
        ((mapSimpleGraph R).dist x.vertex y.vertex : ℝ) ≤ C} := sorry -- construction hole
theorem instMetricSpace._proof_6 (u v w : MapVertex R) :
    ((mapSimpleGraph R).dist u.vertex w.vertex : ℝ) ≤
      ((mapSimpleGraph R).dist u.vertex v.vertex : ℝ) +
        ((mapSimpleGraph R).dist v.vertex w.vertex : ℝ) := sorry -- construction hole
theorem instMetricSpace._proof_7 (x y : MapVertex R) :
    (0 : ℝ) ≤ ((mapSimpleGraph R).dist x.vertex y.vertex : ℝ) := sorry -- construction hole
theorem instMetricSpace._proof_8 {u v : MapVertex R} :
    ((mapSimpleGraph R).dist u.vertex v.vertex : ℝ) = 0 → u = v := sorry -- construction hole
noncomputable instance instMetricSpace : MetricSpace (MapVertex R) :=
  @MetricSpace.mk (MapVertex R)
    (@PseudoMetricSpace.mk (MapVertex R)
      (@Dist.mk (MapVertex R) (fun u v : MapVertex R =>
        ((mapSimpleGraph R).dist u.vertex v.vertex : ℝ)))
      (fun u => instMetricSpace._proof_1 R u)
      (fun u v => instMetricSpace._proof_2 R u v)
      (instMetricSpace._proof_6 R)
      (fun (x y : MapVertex R) => ↑(NNReal.mk
        ((fun u v : MapVertex R => ((mapSimpleGraph R).dist u.vertex v.vertex : ℝ)) x y)
        (instMetricSpace._proof_7 R x y)))
      (instMetricSpace._proof_3 R)
      (UniformSpace.ofDist (fun u v : MapVertex R =>
          ((mapSimpleGraph R).dist u.vertex v.vertex : ℝ))
        (fun u => instMetricSpace._proof_1 R u)
        (fun u v => instMetricSpace._proof_2 R u v)
        (instMetricSpace._proof_6 R))
      (instMetricSpace._proof_4 R)
      (Bornology.ofDist (fun u v : MapVertex R =>
          ((mapSimpleGraph R).dist u.vertex v.vertex : ℝ))
        (fun u v => instMetricSpace._proof_2 R u v)
        (instMetricSpace._proof_6 R))
      (instMetricSpace._proof_5 R))
    (@instMetricSpace._proof_8 m R)
noncomputable instance instMeasurableSpace : MeasurableSpace (MapVertex R) := borel (MapVertex R)
instance instBorelSpace : BorelSpace (MapVertex R) := ⟨rfl⟩
end MapVertex

theorem rotationSpace._proof_1 {m : ℕ} (R : BDGJSRotationSystem m) :
    CompactSpace (MapVertex R) := sorry -- construction hole
/-- The vertices of a map with the graph distance and the uniform probability measure. -/
noncomputable def rotationSpace {m : ℕ} (R : BDGJSRotationSystem m) :
    CompactMeasuredSpace.{0} :=
  @CompactMeasuredSpace.of (MapVertex R) (MapVertex.instMetricSpace R)
    (MapVertex.instNonempty R) (rotationSpace._proof_1 R)
    (MapVertex.instMeasurableSpace R) (MapVertex.instBorelSpace R)
    (uniformLaw (MapVertex R))
theorem mapSpace._proof_1 {m : ℕ} (x x_1 : RawOrientedRootedMap m) :
    RawOrientedRootedMapIso x x_1 →
      toMeasuredGHSpace (rotationSpace x.rotation) =
        toMeasuredGHSpace (rotationSpace x_1.rotation) := sorry -- construction hole
/-- A rooted map: vertices, graph distance, uniform measure, up to isometry; root forgotten. -/
noncomputable def mapSpace {m : ℕ} (M : OrientedRootedBipartiteMap m) :
    MeasuredGHSpace.{0} :=
  OrientedRootedBipartiteMap.elim
    (fun R => toMeasuredGHSpace (rotationSpace R.rotation))
    (fun x x_1 h => mapSpace._proof_1 x x_1 h) M
theorem distanceScale_pos (n : ℕ) [NeZero n] : 0 < distanceScale n := sorry -- construction hole
/-- The law of the vertex set of a uniform rooted quadrangulation with `n` faces, with the graph
distance multiplied by `(9 / (8 n))^{1/4}` and the uniform probability measure. -/
noncomputable def quadrangulationSpaceLaw (n : ℕ) [NeZero n] :
    ProbabilityMeasure MeasuredGHSpace.{0} :=
  (uniformLaw (RootedQuadrangulation n)).map fun M =>
    MeasuredGHSpace.scale (distanceScale n) (distanceScale_pos n) (mapSpace M.1)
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
instance Quotient.instCompactSpace (c : PseudometricCode) :
    CompactSpace c.Quotient := sorry -- construction hole
instance Quotient.instNonempty (c : PseudometricCode) :
    Nonempty c.Quotient := sorry -- construction hole
noncomputable instance Quotient.instMeasurableSpace (c : PseudometricCode) :
    MeasurableSpace c.Quotient := borel _
instance Quotient.instBorelSpace (c : PseudometricCode) : BorelSpace c.Quotient := ⟨rfl⟩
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
/-- The compact measured metric space coded by a pseudometric on the unit interval. -/
noncomputable def compactMeasuredSpace (c : PseudometricCode) : CompactMeasuredSpace.{0} :=
  CompactMeasuredSpace.of c.Quotient c.mass
/-- The measured isometry class of the space coded by a pseudometric on the unit interval. -/
noncomputable def space (c : PseudometricCode) : MeasuredGHSpace.{0} :=
  toMeasuredGHSpace c.compactMeasuredSpace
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
/-- The compact measured metric space coded by a tree code and a label function. -/
noncomputable def sphere (p : C(I, ℝ) × C(I, ℝ)) : MeasuredGHSpace.{0} :=
  (dStarCode p.1 p.2).space
/-- The law of the coded space, for a law on pairs of codes. For the law of the labelled Brownian
excursion, this is the law of the Brownian map. -/
noncomputable def sphereLaw (L : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))) :
    ProbabilityMeasure MeasuredGHSpace.{0} :=
  L.map sphere

/-! ## The theorems -/

/-- **Convergence of uniform quadrangulations.** For uniform rooted quadrangulations with `n + 1`
faces, the vertex set with the graph distance multiplied by `(9 / (8 (n + 1)))^{1/4}` and the
uniform probability measure converges in law, in the Gromov–Hausdorff–Prokhorov topology, to the
Brownian map coded by a labelled Brownian excursion. -/
theorem uniformQuadrangulation_tendsto_ghp :
  ∃ L : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ)), IsLabelledExcursionLaw L ∧
    Tendsto (fun n : ℕ => quadrangulationSpaceLaw (n + 1)) atTop (𝓝 (sphereLaw L)) := sorry

/-- **Convergence in law.** The rescaled contour, labels and corner distances of a uniform labelled
tree with `n` edges converge jointly in law to `(e, z, D*_{e,z})`, where `(e, z)` is a labelled
Brownian excursion. By the Cori–Vauquelin–Schaeffer correspondence (`exists_codingEquiv` in the
library, not part of this comparison), the corner distances are those of the uniform rooted pointed
quadrangulation with `n ≥ 1` faces that the tree codes together with an independent fair sign. -/
theorem tendsto_codingTripleLaw :
  ∀ L : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ)), IsLabelledExcursionLaw L →
    Tendsto codingTripleLaw atTop (𝓝 (L.map fun p => (p.1, p.2, (dStarCode p.1 p.2).1))) := sorry

/-- **Existence of subsequential limits.** Along every sequence of sizes tending to infinity, the
rescaled contour, labels and corner distances converge jointly in law along a subsequence. -/
theorem exists_tendsto_codingTripleLaw :
  ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
    ∃ π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)),
      Tendsto (fun k => codingTripleLaw (φ (ψ k))) atTop (𝓝 π) := sorry

/-- **The limit of the distances is `D*`.** In every joint subsequential limit in law `(e, z, d)` of
the rescaled contour, labels and corner distances of the uniform labelled trees with `n` edges,
almost surely `d = D*_{e,z}` on the whole square. -/
theorem quadrangulation_limit_eq_dStar :
  ∀ (φ : ℕ → ℕ), Tendsto φ atTop atTop →
    ∀ π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)),
      Tendsto (fun k => codingTripleLaw (φ k)) atTop (𝓝 π) →
        ∀ᵐ x ∂(π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))),
          ∀ s t : I, x.2.2 (s, t) = dStar x.1 x.2.1 s t := sorry

/-- **The two-point law of `D*`.** If `(e, z)` is a labelled Brownian excursion and `u, v` are
independent uniform times, independent of `(e, z)`, then `D*_{e,z}(u, v)` has the law of
`z u - min z`. -/
theorem dStar_twoPoint_law :
  ∀ L : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ)), IsLabelledExcursionLaw L →
    ((L : Measure (C(I, ℝ) × C(I, ℝ))).prod (volume : Measure (I × I))).map
        (fun x => dStar x.1.1 x.1.2 x.2.1 x.2.2) =
      ((L : Measure (C(I, ℝ) × C(I, ℝ))).prod (volume : Measure (I × I))).map
        (fun x => x.1.2 x.2.1 - ⨅ r, x.1.2 r) := sorry

/-- **The labelled Brownian excursion** exists and its law is unique. -/
theorem existsUnique_isLabelledExcursionLaw : ∃! L, IsLabelledExcursionLaw L := sorry

end BrownianMap

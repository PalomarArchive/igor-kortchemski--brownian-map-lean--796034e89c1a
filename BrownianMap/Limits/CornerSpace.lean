/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Quadrangulations.CornerTable
public import BrownianMap.Quadrangulations.Interpolation
public import BrownianMap.Quadrangulations.StepVertex
public import BrownianMap.Quadrangulations.Rooted
public import BrownianMap.Geometry.PseudometricCode
public import BrownianMap.Quadrangulations.RootedLaw
public import BrownianMap.Probability.Uniform
public import BGW.MetricMeasure.GromovHausdorffProkhorov
public import BGW.MetricMeasure.MeasuredScaling
public import BGW.MetricMeasure.MeasuredGHSpace
public import BGW.MetricMeasure.CompactMeasuredSpace
public import BGW.MetricMeasure.RootedCommonSource
public import BGW.Tree.VertexFinite
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.SetTheory.Cardinal.NatCard
import all BrownianMap.Quadrangulations.CornerTable
import all BrownianMap.Quadrangulations.CornerGraph

/-!
# The rescaled vertex sets of trees with increments

The vertex set of the graph drawn from the corners of a tree with `n` edges, with the graph
distance scaled by `(9 / (8 n))^{1/4}` and the uniform probability measure, converges in the
Gromov--Hausdorff--Prokhorov topology to the measured metric space coded by the limit of the
rescaled corner distances.
-/

@[expose] public section

open MeasureTheory Filter Topology BGW.MetricMeasure
open scoped unitInterval ENNReal

namespace BrownianMap

variable {n : ℕ}

/-- The vertices of the graph drawn from the corners of a tree with increments: the vertices
of the tree and one extra vertex. This is a type of its own, which carries the graph distance. -/
@[ext]
structure CornerVertexSpace (T : IncrementTreeWithEdges n) where
  /-- The vertex. -/
  vertex : Option T.1.plane.Vertex

namespace CornerVertexSpace

variable (T : IncrementTreeWithEdges n)

/-- There are finitely many vertices. -/
instance instFinite : Finite (CornerVertexSpace T) :=
  Finite.of_injective (fun v : CornerVertexSpace T => v.vertex) fun _ _ h =>
    CornerVertexSpace.ext h

/-- There is a vertex. -/
instance instNonempty : Nonempty (CornerVertexSpace T) := ⟨⟨none⟩⟩

/-- The graph distance, for a tree with at least one edge. -/
noncomputable instance instMetricSpace [NeZero n] : MetricSpace (CornerVertexSpace T) where
  dist u v := (cornerGraph T.1.plane T.1.vertexLabel).dist u.vertex v.vertex
  dist_self u := by simp
  dist_comm u v := by rw [SimpleGraph.dist_comm]
  dist_triangle u v w := by
    have hn : 0 < T.1.numNodes := by rw [T.2]; exact Nat.pos_of_neZero n
    have hconn := IncrementTree.connected_cornerGraph T.1 hn
    exact_mod_cast hconn.dist_triangle (u := u.vertex) (v := v.vertex) (w := w.vertex)
  eq_of_dist_eq_zero {u v} h := by
    have hn : 0 < T.1.numNodes := by rw [T.2]; exact Nat.pos_of_neZero n
    have hconn := IncrementTree.connected_cornerGraph T.1 hn
    have h' : (cornerGraph T.1.plane T.1.vertexLabel).dist u.vertex v.vertex = 0 := by
      exact_mod_cast h
    exact CornerVertexSpace.ext (hconn.dist_eq_zero_iff.mp h')

/-- The vertices carry the Borel sets. -/
noncomputable instance instMeasurableSpace [NeZero n] :
    MeasurableSpace (CornerVertexSpace T) := borel _

/-- The measurable sets are the Borel sets. -/
instance instBorelSpace [NeZero n] : BorelSpace (CornerVertexSpace T) := ⟨rfl⟩

end CornerVertexSpace

/-- The vertices of the graph drawn from the corners of a tree with `n` edges, with the graph
distance multiplied by `(9 / (8 n))^{1/4}` and the uniform probability measure, up to measured
isometry. -/
noncomputable def IncrementTreeWithEdges.cornerSpace [NeZero n] (T : IncrementTreeWithEdges n) :
    MeasuredGHSpace.{0} :=
  MeasuredGHSpace.scale (distanceScale n) (distanceScale_pos n)
    (toMeasuredGHSpace (CompactMeasuredSpace.of (CornerVertexSpace T)
      (uniformLaw (CornerVertexSpace T))))

private lemma dist_cornerVertexSpace (T : IncrementTreeWithEdges n) [NeZero n]
    (u v : CornerVertexSpace T) :
    dist u v = ((cornerGraph T.1.plane T.1.vertexLabel).dist u.vertex v.vertex : ℝ) := rfl

/-- The grid point `i / N` of the unit interval, with value `0` when `N = 0`. -/
private noncomputable def cornerGridPoint (N i : ℕ) (h : i ≤ N) : I :=
  ⟨(i : ℝ) / (N : ℝ), by
    constructor
    · positivity
    · rcases eq_or_ne N 0 with hN | hN
      · subst hN
        simp
      · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN))]
        exact_mod_cast h⟩

private lemma coe_cornerGridPoint (N i : ℕ) (h : i ≤ N) :
    (cornerGridPoint N i h : ℝ) = (i : ℝ) / (N : ℝ) := rfl

private lemma mul_coe_cornerGridPoint (N i : ℕ) (h : i ≤ N) :
    (N : ℝ) * (cornerGridPoint N i h : ℝ) = (i : ℝ) := by
  rw [coe_cornerGridPoint]
  rcases eq_or_ne N 0 with hN | hN
  · subst hN
    have hi : i = 0 := Nat.le_zero.mp h
    subst hi
    simp
  · exact mul_div_cancel₀ (i : ℝ) (Nat.cast_ne_zero.mpr hN)

private lemma cornerGridPoint_mono {N i j : ℕ} (hij : i ≤ j) (hi : i ≤ N) (hj : j ≤ N) :
    cornerGridPoint N i hi ≤ cornerGridPoint N j hj := by
  rw [← Subtype.coe_le_coe, coe_cornerGridPoint, coe_cornerGridPoint]
  rcases eq_or_ne N 0 with hN | hN
  · subst hN
    have hi0 : i = 0 := Nat.le_zero.mp hi
    have hj0 : j = 0 := Nat.le_zero.mp hj
    subst hi0; subst hj0; simp
  · exact div_le_div_of_nonneg_right (by exact_mod_cast hij) (Nat.cast_nonneg N)

private lemma scaledDist_apply_cornerGridPoint (T : IncrementTreeWithEdges n) (i j : ℕ)
    (hi : i ≤ 2 * n) (hj : j ≤ 2 * n) :
    T.scaledDist (cornerGridPoint (2 * n) i hi, cornerGridPoint (2 * n) j hj) =
      distanceScale n * (T.1.mapDist i j : ℝ) := by
  simp only [IncrementTreeWithEdges.scaledDist, ContinuousMap.smul_apply, smul_eq_mul]
  rw [interpolate₂_apply_of_eq (N := 2 * n) _ hi hj
    (mul_coe_cornerGridPoint _ _ _) (mul_coe_cornerGridPoint _ _ _)]

private noncomputable def cornerIdx (T : IncrementTreeWithEdges n) [NeZero n]
    (v : T.1.plane.Vertex) : ℕ :=
  Classical.choose (exists_cornerVertex_lt (t := T.1.plane) (by
    have hsize : T.1.plane.size = n + 1 := by rw [IncrementTree.size_plane, T.2]
    have hn : 0 < n := Nat.pos_of_neZero n
    omega) v)

private lemma cornerIdx_lt (T : IncrementTreeWithEdges n) [NeZero n] (v : T.1.plane.Vertex) :
    cornerIdx T v < 2 * n := by
  have hs : cornerIdx T v < cornerCount T.1.plane := by
    unfold cornerIdx
    exact (Classical.choose_spec (exists_cornerVertex_lt (t := T.1.plane) (by
      have hsize : T.1.plane.size = n + 1 := by rw [IncrementTree.size_plane, T.2]
      have hn : 0 < n := Nat.pos_of_neZero n
      omega) v)).1
  have hsize : T.1.plane.size = n + 1 := by rw [IncrementTree.size_plane, T.2]
  simp only [cornerCount] at hs
  omega

private lemma cornerVertex_cornerIdx (T : IncrementTreeWithEdges n) [NeZero n]
    (v : T.1.plane.Vertex) :
    cornerVertex T.1.plane (cornerIdx T v) = v :=
  (Classical.choose_spec (exists_cornerVertex_lt (t := T.1.plane) (by
    have hsize : T.1.plane.size = n + 1 := by rw [IncrementTree.size_plane, T.2]
    have hn : 0 < n := Nat.pos_of_neZero n
    omega) v)).2

private lemma exists_adj_none (T : IncrementTreeWithEdges n) [NeZero n] :
    ∃ v₀ : T.1.plane.Vertex,
      (cornerGraph T.1.plane T.1.vertexLabel).Adj none (some v₀) := by
  have hn : 0 < T.1.numNodes := by
    rw [T.2]
    exact Nat.pos_of_neZero n
  have hconn := IncrementTree.connected_cornerGraph T.1 hn
  set G := cornerGraph T.1.plane T.1.vertexLabel
  have hne : (none : Option T.1.plane.Vertex) ≠ some (cornerVertex T.1.plane 0) := by simp
  have hreach : G.Reachable none (some (cornerVertex T.1.plane 0)) := hconn _ _
  obtain ⟨w, hw⟩ := hreach.nonempty_neighborSet_left hne
  rw [SimpleGraph.mem_neighborSet] at hw
  cases w with
  | none => exact absurd hw (G.loopless.irrefl none)
  | some v => exact ⟨v, hw⟩

private theorem uniformLaw_measure_set {α : Type*} [Finite α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (s : Set α) :
    (uniformLaw α : Measure α) s =
      (Nat.card s : ℝ≥0∞) / (Nat.card α : ℝ≥0∞) := by
  classical
  let U : Finset α := @Finset.univ α (Fintype.ofFinite α)
  change (@Measure.uniformOfFinset α _ U) s = _
  rw [Measure.uniformOfFinset_apply]
  have hnum : (U.filter (fun x => x ∈ s)).card = Nat.card s := by
    rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card]
    congr 1
    ext x
    simp [U]
  have hden : U.card = Nat.card α := by
    rw [show U = @Finset.univ α (Fintype.ofFinite α) from rfl,
      @Finset.card_univ α (Fintype.ofFinite α)]
    exact @Fintype.card_eq_nat_card α (Fintype.ofFinite α)
  change (↑(U.filter (fun x => x ∈ s)).card : ℝ≥0∞) / (↑U.card : ℝ≥0∞) = _
  rw [hnum, hden]

private lemma card_cornerVertexSpace (T : IncrementTreeWithEdges n) :
    Nat.card (CornerVertexSpace T) = n + 2 := by
  classical
  let e : CornerVertexSpace T ≃ Option T.1.plane.Vertex :=
    { toFun := CornerVertexSpace.vertex
      invFun := fun v => ⟨v⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option,
    BGW.ContinuumTrees.FiniteTree.card_vertex, IncrementTree.size_plane, T.2]

private noncomputable def cornerMap (cD : PseudometricCode) (T : IncrementTreeWithEdges n)
    [NeZero n] (v₀ : T.1.plane.Vertex) (x : CornerVertexSpace T) : cD.Quotient :=
  match x.vertex with
  | some v => cD.proj (cornerGridPoint (2 * n) (cornerIdx T v)
      (Nat.le_of_lt (cornerIdx_lt T v)))
  | none => cD.proj (cornerGridPoint (2 * n) (cornerIdx T v₀)
      (Nat.le_of_lt (cornerIdx_lt T v₀)))

private lemma cornerMap_some (cD : PseudometricCode) (T : IncrementTreeWithEdges n)
    [NeZero n] (v₀ : T.1.plane.Vertex) (v : T.1.plane.Vertex) :
    cornerMap cD T v₀ ⟨some v⟩ =
      cD.proj (cornerGridPoint (2 * n) (cornerIdx T v) (Nat.le_of_lt (cornerIdx_lt T v))) := rfl

private lemma cornerMap_none (cD : PseudometricCode) (T : IncrementTreeWithEdges n)
    [NeZero n] (v₀ : T.1.plane.Vertex) :
    cornerMap cD T v₀ ⟨none⟩ =
      cD.proj (cornerGridPoint (2 * n) (cornerIdx T v₀) (Nat.le_of_lt (cornerIdx_lt T v₀))) := rfl

private lemma cornerMap_measurable (cD : PseudometricCode) (T : IncrementTreeWithEdges n)
    [NeZero n] (v₀ : T.1.plane.Vertex) :
    Measurable (cornerMap cD T v₀) := by
  classical
  exact measurable_of_finite _

private noncomputable def dModulus (D : C(I × I, ℝ)) (η : ℝ) : ℝ :=
  sSup {x : ℝ | ∃ s t : I, |(s : ℝ) - (t : ℝ)| ≤ η ∧ x = D (s, t)}

private lemma bddAbove_dModulus (D : C(I × I, ℝ)) (η : ℝ) :
    BddAbove {x : ℝ | ∃ s t : I, |(s : ℝ) - (t : ℝ)| ≤ η ∧ x = D (s, t)} := by
  have hb : BddAbove (Set.range D) := (isCompact_range D.continuous).isBounded.bddAbove
  refine hb.mono ?_
  rintro x ⟨s, t, _, rfl⟩
  exact ⟨(s, t), rfl⟩

private lemma le_dModulus (D : C(I × I, ℝ)) {η : ℝ} {s t : I}
    (h : |(s : ℝ) - (t : ℝ)| ≤ η) : D (s, t) ≤ dModulus D η :=
  le_csSup (bddAbove_dModulus D η) ⟨s, t, h, rfl⟩

private lemma pseudometricCode_nonneg {c : C(I × I, ℝ)} (hc : IsPseudometricCode c) (s t : I) :
    0 ≤ c (s, t) := by
  have h := hc.triangle s t s
  rw [hc.self s, hc.comm t s] at h
  linarith

private lemma dModulus_nonneg {D : C(I × I, ℝ)} (hD : IsPseudometricCode D) {η : ℝ}
    (hη : 0 ≤ η) : 0 ≤ dModulus D η := by
  have h0 : (0 : ℝ) = D (0, 0) := (hD.self 0).symm
  have hmem : (0 : ℝ) ∈ {x : ℝ | ∃ s t : I, |(s : ℝ) - (t : ℝ)| ≤ η ∧ x = D (s, t)} :=
    ⟨0, 0, by simpa using hη, h0⟩
  exact le_csSup (bddAbove_dModulus D η) hmem

private lemma tendsto_dModulus {D : C(I × I, ℝ)} (hD : IsPseudometricCode D)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) :
    Tendsto (fun k => dModulus D (1 / (N k : ℝ))) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hunif := CompactSpace.uniformContinuous_of_continuous D.continuous
  rw [Metric.uniformContinuous_iff] at hunif
  obtain ⟨δ, hδpos, hδ⟩ := hunif (ε / 2) (by linarith)
  have hNreal : Tendsto (fun k => (N k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hN
  have hev : ∀ᶠ k in atTop, (1 : ℝ) / (N k : ℝ) < δ := by
    filter_upwards [hNreal.eventually (eventually_gt_atTop (1 / δ))] with k hk
    have hNpos : (0 : ℝ) < (N k : ℝ) := lt_trans (div_pos one_pos hδpos) hk
    rw [div_lt_iff₀ hNpos]
    calc (1 : ℝ) = (1 / δ) * δ := by field_simp
      _ < (N k : ℝ) * δ := mul_lt_mul_of_pos_right hk hδpos
      _ = δ * (N k : ℝ) := mul_comm _ _
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hev
  refine ⟨K, fun k hk => ?_⟩
  have hk' := hK k hk
  have hmod_nonneg : 0 ≤ dModulus D (1 / (N k : ℝ)) := dModulus_nonneg hD (by positivity)
  have hmod_le : dModulus D (1 / (N k : ℝ)) ≤ ε / 2 := by
    apply csSup_le
    · refine ⟨0, ?_⟩
      exact ⟨0, 0, by simp, (hD.self 0).symm⟩
    · rintro x ⟨s, t, hst, rfl⟩
      have hdist : dist (s, t) (t, t) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Subtype.dist_eq, Real.dist_eq]
        exact lt_of_le_of_lt hst hk'
      have hDδ := hδ hdist
      rw [hD.self t, Real.dist_eq, sub_zero] at hDδ
      have hnonneg := pseudometricCode_nonneg hD s t
      rw [abs_of_nonneg hnonneg] at hDδ
      exact le_of_lt hDδ
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hmod_nonneg]
  linarith

private lemma tendsto_distanceScale_zero {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    Tendsto (fun k => distanceScale (φ k)) atTop (𝓝 0) := by
  have hnat : Tendsto (fun k => (φ k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hφ
  have h8 : Tendsto (fun k => (8 : ℝ) * (φ k : ℝ)) atTop atTop :=
    hnat.const_mul_atTop (by norm_num : (0 : ℝ) < 8)
  have hinv : Tendsto (fun k => ((8 : ℝ) * (φ k : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp h8
  have hzero : Tendsto (fun k => (9 : ℝ) / (8 * (φ k : ℝ))) atTop (𝓝 0) := by
    have h := hinv.const_mul (9 : ℝ)
    simpa only [div_eq_mul_inv, mul_zero] using h
  have hrpow : Tendsto (fun k => (9 / (8 * (φ k : ℝ))) ^ (1 / 4 : ℝ))
      atTop (𝓝 ((0 : ℝ) ^ (1 / 4 : ℝ))) :=
    (Real.continuous_rpow_const (q := (1 / 4 : ℝ)) (by norm_num)).continuousAt.tendsto.comp hzero
  have h0pow : (0 : ℝ) ^ (1 / 4 : ℝ) = 0 := Real.zero_rpow (by norm_num)
  simpa [distanceScale, h0pow] using hrpow

private lemma tendsto_two_div_phi_add_two {φ : ℕ → ℕ} [∀ k, NeZero (φ k)]
    (hφ : Tendsto φ atTop atTop) :
    Tendsto (fun k => (2 : ℝ) / ((φ k : ℝ) + 2)) atTop (𝓝 0) := by
  have hnat : Tendsto (fun k => (φ k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hφ
  have hupper : Tendsto (fun k => (2 : ℝ) / (φ k : ℝ)) atTop (𝓝 0) :=
    hnat.const_div_atTop (2 : ℝ)
  refine squeeze_zero (fun k => by positivity) (fun k => ?_) hupper
  have hpos : (0 : ℝ) < (φ k : ℝ) := by
    have := Nat.pos_of_neZero (φ k)
    exact_mod_cast this
  exact div_le_div_of_nonneg_left (by norm_num) hpos (by linarith)

private lemma abs_sub_le_add {a b c : ℝ} : |a - c| ≤ |a - b| + |b - c| := by
  simpa [Real.dist_eq] using dist_triangle a b c

private lemma mapDist_eq_zero_of_cornerVertex_eq (T : IncrementTreeWithEdges n) {i j : ℕ}
    (h : cornerVertex T.1.plane i = cornerVertex T.1.plane j) :
    T.1.mapDist i j = 0 := by
  unfold IncrementTree.mapDist
  rw [h]
  exact SimpleGraph.dist_self

private lemma dist_none_sub_dist_some_le_one (T : IncrementTreeWithEdges n) [NeZero n]
    (v₀ : T.1.plane.Vertex)
    (hv₀ : (cornerGraph T.1.plane T.1.vertexLabel).Adj none (some v₀))
    (v : T.1.plane.Vertex) :
    |((cornerGraph T.1.plane T.1.vertexLabel).dist (some v) none : ℝ) -
      ((cornerGraph T.1.plane T.1.vertexLabel).dist (some v) (some v₀) : ℝ)| ≤ 1 := by
  have hn : 0 < T.1.numNodes := by rw [T.2]; exact Nat.pos_of_neZero n
  have hconn := IncrementTree.connected_cornerGraph T.1 hn
  set G := cornerGraph T.1.plane T.1.vertexLabel
  have h1 : G.dist none (some v₀) = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hv₀
  have hcomm1 : G.dist (some v) none = G.dist none (some v) := SimpleGraph.dist_comm
  have hcomm2 : G.dist (some v) (some v₀) = G.dist (some v₀) (some v) := SimpleGraph.dist_comm
  have hcomm3 : G.dist (some v₀) none = 1 := by rw [SimpleGraph.dist_comm]; exact h1
  have htri1 := hconn.dist_triangle (u := none) (v := some v₀) (w := some v)
  have htri2 := hconn.dist_triangle (u := some v₀) (v := none) (w := some v)
  rw [h1] at htri1
  rw [hcomm3] at htri2
  have hnat : |((G.dist none (some v) : ℤ)) - ((G.dist (some v₀) (some v) : ℤ))| ≤ 1 := by
    rw [abs_le]
    constructor <;> omega
  rw [abs_le] at hnat
  rw [hcomm1, hcomm2, abs_le]
  constructor
  · exact_mod_cast hnat.1
  · exact_mod_cast hnat.2

private lemma abs_sub_dist_cornerMap_some_some (cD : PseudometricCode)
    (T : IncrementTreeWithEdges n) [NeZero n] (v₀ : T.1.plane.Vertex)
    {Δ : ℝ}
    (hscaled : ∀ i j (hi : i ≤ 2 * n) (hj : j ≤ 2 * n),
      |T.scaledDist (cornerGridPoint (2 * n) i hi, cornerGridPoint (2 * n) j hj) -
        cD.1 (cornerGridPoint (2 * n) i hi, cornerGridPoint (2 * n) j hj)| ≤ Δ)
    (v v' : T.1.plane.Vertex) :
    |distanceScale n * dist (⟨some v⟩ : CornerVertexSpace T) ⟨some v'⟩ -
      dist (cornerMap cD T v₀ ⟨some v⟩) (cornerMap cD T v₀ ⟨some v'⟩)| ≤ Δ := by
  set a := cornerIdx T v
  set b := cornerIdx T v'
  have ha : a < 2 * n := cornerIdx_lt T v
  have hb : b < 2 * n := cornerIdx_lt T v'
  have hca : cornerVertex T.1.plane a = v := cornerVertex_cornerIdx T v
  have hcb : cornerVertex T.1.plane b = v' := cornerVertex_cornerIdx T v'
  have hdist : dist (⟨some v⟩ : CornerVertexSpace T) ⟨some v'⟩ = (T.1.mapDist a b : ℝ) := by
    rw [dist_cornerVertexSpace]
    unfold IncrementTree.mapDist
    rw [hca, hcb]
  have hmap : cornerMap cD T v₀ ⟨some v⟩ =
      cD.proj (cornerGridPoint (2 * n) a (Nat.le_of_lt ha)) := by
    rw [cornerMap_some]
  have hmap' : cornerMap cD T v₀ ⟨some v'⟩ =
      cD.proj (cornerGridPoint (2 * n) b (Nat.le_of_lt hb)) := by
    rw [cornerMap_some]
  rw [hdist, hmap, hmap', PseudometricCode.dist_proj]
  rw [← scaledDist_apply_cornerGridPoint T a b (Nat.le_of_lt ha) (Nat.le_of_lt hb)]
  exact hscaled a b (Nat.le_of_lt ha) (Nat.le_of_lt hb)

private lemma abs_sub_dist_cornerMap_some_none (cD : PseudometricCode)
    (T : IncrementTreeWithEdges n) [NeZero n] (v₀ : T.1.plane.Vertex)
    (hv₀ : (cornerGraph T.1.plane T.1.vertexLabel).Adj none (some v₀))
    {Δ : ℝ}
    (hscaled : ∀ i j (hi : i ≤ 2 * n) (hj : j ≤ 2 * n),
      |T.scaledDist (cornerGridPoint (2 * n) i hi, cornerGridPoint (2 * n) j hj) -
        cD.1 (cornerGridPoint (2 * n) i hi, cornerGridPoint (2 * n) j hj)| ≤ Δ)
    (v : T.1.plane.Vertex) :
    |distanceScale n * dist (⟨some v⟩ : CornerVertexSpace T) ⟨none⟩ -
      dist (cornerMap cD T v₀ ⟨some v⟩) (cornerMap cD T v₀ ⟨none⟩)| ≤ Δ + distanceScale n := by
  have hmap0 : cornerMap cD T v₀ ⟨none⟩ = cornerMap cD T v₀ ⟨some v₀⟩ := rfl
  rw [hmap0]
  have h1 := abs_sub_dist_cornerMap_some_some cD T v₀ hscaled v v₀
  have hbase : |dist (⟨some v⟩ : CornerVertexSpace T) ⟨none⟩ -
      dist (⟨some v⟩ : CornerVertexSpace T) ⟨some v₀⟩| ≤ 1 := by
    rw [dist_cornerVertexSpace, dist_cornerVertexSpace]
    exact dist_none_sub_dist_some_le_one T v₀ hv₀ v
  have h2 : |distanceScale n * dist (⟨some v⟩ : CornerVertexSpace T) ⟨none⟩ -
      distanceScale n * dist (⟨some v⟩ : CornerVertexSpace T) ⟨some v₀⟩| ≤
        distanceScale n := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (distanceScale_pos n).le]
    calc distanceScale n * |dist (⟨some v⟩ : CornerVertexSpace T) ⟨none⟩ -
          dist (⟨some v⟩ : CornerVertexSpace T) ⟨some v₀⟩|
        ≤ distanceScale n * 1 :=
          mul_le_mul_of_nonneg_left hbase (distanceScale_pos n).le
      _ = distanceScale n := mul_one _
  calc |distanceScale n * dist (⟨some v⟩ : CornerVertexSpace T) ⟨none⟩ -
        dist (cornerMap cD T v₀ ⟨some v⟩) (cornerMap cD T v₀ ⟨some v₀⟩)|
      ≤ |distanceScale n * dist (⟨some v⟩ : CornerVertexSpace T) ⟨none⟩ -
          distanceScale n * dist (⟨some v⟩ : CornerVertexSpace T) ⟨some v₀⟩| +
        |distanceScale n * dist (⟨some v⟩ : CornerVertexSpace T) ⟨some v₀⟩ -
          dist (cornerMap cD T v₀ ⟨some v⟩) (cornerMap cD T v₀ ⟨some v₀⟩)| := abs_sub_le_add
    _ ≤ distanceScale n + Δ := add_le_add h2 h1
    _ = Δ + distanceScale n := add_comm _ _

private lemma abs_sub_dist_cornerMap_le (cD : PseudometricCode)
    (T : IncrementTreeWithEdges n) [NeZero n] (v₀ : T.1.plane.Vertex)
    (hv₀ : (cornerGraph T.1.plane T.1.vertexLabel).Adj none (some v₀))
    {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hscaled : ∀ i j (hi : i ≤ 2 * n) (hj : j ≤ 2 * n),
      |T.scaledDist (cornerGridPoint (2 * n) i hi, cornerGridPoint (2 * n) j hj) -
        cD.1 (cornerGridPoint (2 * n) i hi, cornerGridPoint (2 * n) j hj)| ≤ Δ)
    (u u' : CornerVertexSpace T) :
    |distanceScale n * dist u u' - dist (cornerMap cD T v₀ u) (cornerMap cD T v₀ u')| ≤
      2 * (Δ + distanceScale n) := by
  have hσ : 0 ≤ distanceScale n := (distanceScale_pos n).le
  have hΔσ : 0 ≤ Δ + distanceScale n := by linarith
  suffices h : |distanceScale n * dist u u' - dist (cornerMap cD T v₀ u) (cornerMap cD T v₀ u')| ≤
      Δ + distanceScale n by linarith
  cases hu : u.vertex with
  | none =>
    cases hu' : u'.vertex with
    | none =>
      have hu'eq : u = u' := by
        cases u with | mk val => cases u' with | mk val' =>
          simp only at hu hu'
          rw [hu, hu']
      rw [hu'eq]
      simpa using hΔσ
    | some v' =>
      have hueq : u = ⟨none⟩ := by
        cases u with | mk val =>
          simp only at hu
          rw [hu]
      have hu'eq : u' = ⟨some v'⟩ := by
        cases u' with | mk val =>
          simp only at hu'
          rw [hu']
      rw [hueq, hu'eq, dist_comm (⟨none⟩ : CornerVertexSpace T) ⟨some v'⟩,
        dist_comm (cornerMap cD T v₀ ⟨none⟩) (cornerMap cD T v₀ ⟨some v'⟩)]
      exact abs_sub_dist_cornerMap_some_none cD T v₀ hv₀ hscaled v'
  | some v =>
    cases hu' : u'.vertex with
    | some v' =>
      have hueq : u = ⟨some v⟩ := by
        cases u with | mk val =>
          simp only at hu
          rw [hu]
      have hu'eq : u' = ⟨some v'⟩ := by
        cases u' with | mk val =>
          simp only at hu'
          rw [hu']
      rw [hueq, hu'eq]
      have h := abs_sub_dist_cornerMap_some_some cD T v₀ hscaled v v'
      linarith [hσ]
    | none =>
      have hueq : u = ⟨some v⟩ := by
        cases u with | mk val =>
          simp only at hu
          rw [hu]
      have hu'eq : u' = ⟨none⟩ := by
        cases u' with | mk val =>
          simp only at hu'
          rw [hu']
      rw [hueq, hu'eq]
      exact abs_sub_dist_cornerMap_some_none cD T v₀ hv₀ hscaled v

private noncomputable def stepVertex (T : IncrementTreeWithEdges n) : ℕ → T.1.plane.Vertex :=
  Classical.choose (IncrementTree.exists_stepVertex T.1)

private lemma stepVertex_end (T : IncrementTreeWithEdges n) {j : ℕ} (hj : j < 2 * n) :
    stepVertex T j = cornerVertex T.1.plane j ∨
      stepVertex T j = cornerVertex T.1.plane (j + 1) := by
  unfold stepVertex
  have h := (Classical.choose_spec (IncrementTree.exists_stepVertex T.1)).1
  have hj' : j < 2 * T.1.numNodes := by rw [T.2]; exact hj
  exact h j hj'

private lemma stepVertex_sum (T : IncrementTreeWithEdges n)
    (g : T.1.plane.Vertex → ℝ≥0∞) :
    ∑ j ∈ Finset.range (2 * n), g (stepVertex T j) +
        2 * g (cornerVertex T.1.plane 0) =
      2 * ∑' v, g v := by
  unfold stepVertex
  have h := (Classical.choose_spec (IncrementTree.exists_stepVertex T.1)).2 g
  simpa [T.2] using h

private noncomputable def cornerFloor (N : ℕ) (s : I) : ℕ :=
  min ⌊(N : ℝ) * (s : ℝ)⌋₊ (N - 1)

private lemma cornerFloor_lt {N : ℕ} (hN : 0 < N) (s : I) : cornerFloor N s < N := by
  unfold cornerFloor
  exact lt_of_le_of_lt (min_le_right _ _) (by omega)

private lemma cornerFloor_le_mul (N : ℕ) (s : I) :
    (cornerFloor N s : ℝ) ≤ (N : ℝ) * (s : ℝ) := by
  have hmin : cornerFloor N s ≤ ⌊(N : ℝ) * (s : ℝ)⌋₊ := min_le_left _ _
  have hle : ((cornerFloor N s : ℕ) : ℝ) ≤ ((⌊(N : ℝ) * (s : ℝ)⌋₊ : ℕ) : ℝ) := by
    exact_mod_cast hmin
  exact hle.trans (Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) s.property.1))

private lemma cornerFloor_mul_le_add_one {N : ℕ} (hN : 0 < N) (s : I) :
    (N : ℝ) * (s : ℝ) ≤ (cornerFloor N s : ℝ) + 1 := by
  set f := ⌊(N : ℝ) * (s : ℝ)⌋₊ with hf
  have hns_nonneg : 0 ≤ (N : ℝ) * (s : ℝ) :=
    mul_nonneg (Nat.cast_nonneg N) s.property.1
  have hfloor_lt : (N : ℝ) * (s : ℝ) < (f : ℝ) + 1 := Nat.lt_floor_add_one _
  have hf_le_N : f ≤ N := by
    rw [← Nat.lt_succ_iff, Nat.floor_lt hns_nonneg]
    have hs : (s : ℝ) ≤ 1 := s.property.2
    have hmul : (N : ℝ) * (s : ℝ) ≤ (N : ℝ) := by
      calc (N : ℝ) * (s : ℝ) ≤ (N : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg N)
        _ = (N : ℝ) := mul_one _
    rw [Nat.cast_succ] at *
    linarith
  rcases le_total f (N - 1) with hle | hlt
  · have hmin : cornerFloor N s = f := by
      unfold cornerFloor
      rw [← hf]
      exact min_eq_left hle
    rw [hmin]
    exact le_of_lt hfloor_lt
  · have hmin : cornerFloor N s = N - 1 := by
      unfold cornerFloor
      rw [← hf]
      exact min_eq_right hlt
    rw [hmin]
    have hs : (s : ℝ) ≤ 1 := s.property.2
    have hmul : (N : ℝ) * (s : ℝ) ≤ (N : ℝ) := by
      nlinarith [show (0 : ℝ) ≤ (N : ℝ) from Nat.cast_nonneg N]
    have hcast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
      rw [Nat.cast_sub hN, Nat.cast_one]
      ring
    linarith

private lemma cornerFloor_bounds {N : ℕ} (hN : 0 < N) (s : I) :
    (cornerFloor N s : ℝ) / (N : ℝ) ≤ (s : ℝ) ∧
      (s : ℝ) ≤ ((cornerFloor N s + 1 : ℕ) : ℝ) / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hle := cornerFloor_le_mul (N := N) s
  have hge := cornerFloor_mul_le_add_one hN s
  constructor
  · rw [div_le_iff₀ hNpos]
    linarith
  · rw [le_div_iff₀ hNpos]
    have hcast : ((cornerFloor N s + 1 : ℕ) : ℝ) = (cornerFloor N s : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_one]
    rw [hcast]
    nlinarith

private lemma abs_sub_cornerFloor_left {N : ℕ} (hN : 0 < N) (s : I) :
    |(s : ℝ) - (cornerFloor N s : ℝ) / (N : ℝ)| ≤ 1 / (N : ℝ) := by
  obtain ⟨hle, hge⟩ := cornerFloor_bounds hN s
  have h0 : 0 ≤ (s : ℝ) - (cornerFloor N s : ℝ) / (N : ℝ) := by linarith
  rw [abs_of_nonneg h0]
  have hcast : ((cornerFloor N s + 1 : ℕ) : ℝ) = (cornerFloor N s : ℝ) + 1 := by
    rw [Nat.cast_add, Nat.cast_one]
  have hdiv : ((cornerFloor N s + 1 : ℕ) : ℝ) / (N : ℝ) =
      (cornerFloor N s : ℝ) / (N : ℝ) + 1 / (N : ℝ) := by
    rw [hcast, add_div]
  linarith

private lemma abs_sub_cornerFloor_right {N : ℕ} (hN : 0 < N) (s : I) :
    |(s : ℝ) - ((cornerFloor N s + 1 : ℕ) : ℝ) / (N : ℝ)| ≤ 1 / (N : ℝ) := by
  obtain ⟨hle, hge⟩ := cornerFloor_bounds hN s
  have hneg : (s : ℝ) - ((cornerFloor N s + 1 : ℕ) : ℝ) / (N : ℝ) ≤ 0 := by linarith
  rw [abs_of_nonpos hneg, neg_sub]
  have hcast : ((cornerFloor N s + 1 : ℕ) : ℝ) = (cornerFloor N s : ℝ) + 1 := by
    rw [Nat.cast_add, Nat.cast_one]
  have hdiv : ((cornerFloor N s + 1 : ℕ) : ℝ) / (N : ℝ) =
      (cornerFloor N s : ℝ) / (N : ℝ) + 1 / (N : ℝ) := by
    rw [hcast, add_div]
  linarith

private noncomputable def cornerGridInterval (N j : ℕ) : Set I :=
  if h : j + 1 ≤ N then
    Set.Ico (cornerGridPoint N j (Nat.le_of_succ_le h)) (cornerGridPoint N (j + 1) h)
  else ∅

private lemma cornerGridInterval_of_lt {N j : ℕ} (hj : j < N) :
    cornerGridInterval N j =
      Set.Ico (cornerGridPoint N j (Nat.le_of_lt hj))
        (cornerGridPoint N (j + 1) (Nat.succ_le_of_lt hj)) := by
  unfold cornerGridInterval
  have h : j + 1 ≤ N := Nat.succ_le_of_lt hj
  rw [dite_eq_left h]

private lemma abs_sub_gridInterval_left {N j : ℕ} (hj : j < N) {s : I}
    (hs : s ∈ cornerGridInterval N j) :
    |(s : ℝ) - (j : ℝ) / (N : ℝ)| ≤ 1 / (N : ℝ) := by
  rw [cornerGridInterval_of_lt hj] at hs
  have hlo : (cornerGridPoint N j (Nat.le_of_lt hj) : ℝ) ≤ (s : ℝ) := hs.1
  have hhi : (s : ℝ) < (cornerGridPoint N (j + 1) (Nat.succ_le_of_lt hj) : ℝ) := hs.2
  rw [coe_cornerGridPoint] at hlo hhi
  have h0 : 0 ≤ (s : ℝ) - (j : ℝ) / (N : ℝ) := by linarith
  rw [abs_of_nonneg h0]
  have hdiv : ((j + 1 : ℕ) : ℝ) / (N : ℝ) = (j : ℝ) / (N : ℝ) + 1 / (N : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one, add_div]
  have hhi' : (s : ℝ) < (j : ℝ) / (N : ℝ) + 1 / (N : ℝ) := by
    rw [hdiv] at hhi
    exact hhi
  linarith

private lemma abs_sub_gridInterval_right {N j : ℕ} (hj : j < N) {s : I}
    (hs : s ∈ cornerGridInterval N j) :
    |(s : ℝ) - ((j + 1 : ℕ) : ℝ) / (N : ℝ)| ≤ 1 / (N : ℝ) := by
  rw [cornerGridInterval_of_lt hj] at hs
  have hlo : (cornerGridPoint N j (Nat.le_of_lt hj) : ℝ) ≤ (s : ℝ) := hs.1
  have hhi : (s : ℝ) < (cornerGridPoint N (j + 1) (Nat.succ_le_of_lt hj) : ℝ) := hs.2
  rw [coe_cornerGridPoint] at hlo hhi
  have hneg : (s : ℝ) - ((j + 1 : ℕ) : ℝ) / (N : ℝ) ≤ 0 := by linarith
  rw [abs_of_nonpos hneg, neg_sub]
  have hdiv : ((j + 1 : ℕ) : ℝ) / (N : ℝ) = (j : ℝ) / (N : ℝ) + 1 / (N : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one, add_div]
  rw [hdiv]
  linarith

private lemma volume_cornerGridInterval_of_lt {N j : ℕ} (hN : 0 < N) (hj : j < N) :
    (volume : Measure I) (cornerGridInterval N j) = (N : ℝ≥0∞)⁻¹ := by
  rw [cornerGridInterval_of_lt hj, unitInterval.volume_Ico]
  have hdiff : ((cornerGridPoint N (j + 1) (Nat.succ_le_of_lt hj) : I) : ℝ) -
      ((cornerGridPoint N j (Nat.le_of_lt hj) : I) : ℝ) = 1 / (N : ℝ) := by
    rw [coe_cornerGridPoint, coe_cornerGridPoint, Nat.cast_add, Nat.cast_one, add_div]
    ring
  rw [hdiff, one_div, ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hN)]
  rw [ENNReal.ofReal_natCast]

private lemma cornerGridInterval_pairwiseDisjoint {N : ℕ} (J : Finset ℕ)
    (hJ : ∀ j ∈ J, j < N) :
    Set.PairwiseDisjoint (J : Set ℕ) (cornerGridInterval N) := by
  intro j hj k hk hjk
  have hjN := hJ j hj
  have hkN := hJ k hk
  rw [Function.onFun, cornerGridInterval_of_lt hjN, cornerGridInterval_of_lt hkN]
  refine Set.disjoint_left.mpr ?_
  intro x hx hx'
  rw [Set.mem_Ico] at hx hx'
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · have hle : cornerGridPoint N (j + 1) (Nat.succ_le_of_lt hjN) ≤
        cornerGridPoint N k (Nat.le_of_lt hkN) := by
      exact cornerGridPoint_mono (by omega) (Nat.succ_le_of_lt hjN) (Nat.le_of_lt hkN)
    exact (hx.2.trans_le hle).not_ge hx'.1
  · have hle : cornerGridPoint N (k + 1) (Nat.succ_le_of_lt hkN) ≤
        cornerGridPoint N j (Nat.le_of_lt hjN) := by
      exact cornerGridPoint_mono (by omega) (Nat.succ_le_of_lt hkN) (Nat.le_of_lt hjN)
    exact (hx'.2.trans_le hle).not_ge hx.1

private lemma measurableSet_Ico_I (a b : I) : MeasurableSet (Set.Ico a b) := by
  rw [← Set.Ici_inter_Iio]
  have h1 : Set.Ici a = (Subtype.val : I → ℝ) ⁻¹' Set.Ici (a : ℝ) := by
    ext x; simp
  have h2 : Set.Iio b = (Subtype.val : I → ℝ) ⁻¹' Set.Iio (b : ℝ) := by
    ext x; simp
  rw [h1, h2]
  exact ((isClosed_Ici.preimage continuous_subtype_val).measurableSet).inter
    ((isOpen_Iio.preimage continuous_subtype_val).measurableSet)

private lemma volume_biUnion_cornerGridInterval {N : ℕ} (hN : 0 < N) (J : Finset ℕ)
    (hJ : ∀ j ∈ J, j < N) :
    (volume : Measure I) (⋃ j ∈ J, cornerGridInterval N j) =
      (J.card : ℝ≥0∞) / (N : ℝ≥0∞) := by
  rw [measure_biUnion_finset]
  · have hsum : ∑ j ∈ J, (volume : Measure I) (cornerGridInterval N j) =
        (J.card : ℝ≥0∞) * (N : ℝ≥0∞)⁻¹ := by
      trans ∑ _j ∈ J, ((N : ℝ≥0∞)⁻¹)
      · apply Finset.sum_congr rfl
        intro j hj
        exact volume_cornerGridInterval_of_lt hN (hJ j hj)
      · rw [Finset.sum_const, nsmul_eq_mul]
    rw [hsum, ENNReal.div_eq_inv_mul, mul_comm]
  · exact cornerGridInterval_pairwiseDisjoint J hJ
  · intro j hj
    rw [cornerGridInterval_of_lt (hJ j hj)]
    exact measurableSet_Ico_I _ _

private lemma natCard_lt_filter {N : ℕ} (Q : ℕ → Prop) [DecidablePred Q] :
    Nat.card {j : ℕ // j < N ∧ Q j} = ((Finset.range N).filter Q).card := by
  classical
  change Nat.card ({j : ℕ | j < N ∧ Q j} : Set ℕ) = _
  have hs : ({j : ℕ | j < N ∧ Q j} : Set ℕ).Finite :=
    (Set.finite_lt_nat N).subset (fun j hj => hj.1)
  rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hs]
  congr 1
  ext j
  simp [Finset.mem_range]

private lemma natCard_subtype_eq_sum {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    Nat.card {x : α // P x} = ∑ x : α, if P x then 1 else 0 := by
  classical
  change Nat.card ({x : α | P x} : Set α) = _
  have hs : ({x : α | P x} : Set α).Finite := Set.finite_univ.subset (Set.subset_univ _)
  rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hs]
  rw [← Finset.card_filter]
  congr 1
  ext x
  simp

private lemma natCard_stepVertex_bounds (cD : PseudometricCode) (T : IncrementTreeWithEdges n)
    [NeZero n] (v₀ : T.1.plane.Vertex) (B : Set cD.Quotient) :
    let P : T.1.plane.Vertex → Prop := fun v => cornerMap cD T v₀ ⟨some v⟩ ∈ B
    let N_B := Nat.card {j : ℕ // j < 2 * n ∧ P (stepVertex T j)}
    let D_B := Nat.card {v : T.1.plane.Vertex // P v}
    (D_B : ℝ≥0∞) ≤ (N_B : ℝ≥0∞) / 2 + 1 ∧
      (N_B : ℝ≥0∞) / 2 ≤ (D_B : ℝ≥0∞) := by
  classical
  intro P N_B D_B
  set g : T.1.plane.Vertex → ℝ≥0∞ := fun v => if P v then 1 else 0
  have hsum := stepVertex_sum T g
  have hNnat : N_B = ∑ j ∈ Finset.range (2 * n),
      if P (stepVertex T j) then 1 else 0 := by
    dsimp [N_B]
    rw [natCard_lt_filter (Q := fun j => P (stepVertex T j))]
    exact Finset.card_filter (fun j => P (stepVertex T j)) (Finset.range (2 * n))
  have hNsum : (N_B : ℝ≥0∞) = ∑ j ∈ Finset.range (2 * n), g (stepVertex T j) := by
    rw [hNnat]
    push_cast
    rfl
  have hDnat : D_B = ∑ v : T.1.plane.Vertex, if P v then 1 else 0 := by
    dsimp [D_B]
    exact natCard_subtype_eq_sum P
  have hDsum : (D_B : ℝ≥0∞) = ∑' v, g v := by
    rw [tsum_fintype, hDnat]
    push_cast
    rfl
  rw [← hNsum, ← hDsum] at hsum
  have hroot_le : g (cornerVertex T.1.plane 0) ≤ 1 := by
    unfold g
    split_ifs <;> simp
  have h1 : (N_B : ℝ≥0∞) ≤ 2 * (D_B : ℝ≥0∞) := by
    calc (N_B : ℝ≥0∞) ≤ (N_B : ℝ≥0∞) + 2 * g (cornerVertex T.1.plane 0) := le_add_right le_rfl
      _ = 2 * (D_B : ℝ≥0∞) := hsum
  have h2 : 2 * (D_B : ℝ≥0∞) ≤ (N_B : ℝ≥0∞) + 2 := by
    calc 2 * (D_B : ℝ≥0∞) = (N_B : ℝ≥0∞) + 2 * g (cornerVertex T.1.plane 0) := hsum.symm
      _ ≤ (N_B : ℝ≥0∞) + 2 * 1 := by gcongr
      _ = (N_B : ℝ≥0∞) + 2 := by norm_num
  have hinv : (2 : ℝ≥0∞)⁻¹ * 2 = 1 := ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  constructor
  · have hmul := mul_le_mul_left (a := (2 : ℝ≥0∞)⁻¹) h2
    calc (D_B : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹ * (2 * (D_B : ℝ≥0∞)) := by
          rw [← mul_assoc, hinv, one_mul]
      _ ≤ (2 : ℝ≥0∞)⁻¹ * ((N_B : ℝ≥0∞) + 2) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (N_B : ℝ≥0∞) / 2 + 1 := by
          rw [mul_add, hinv, ENNReal.div_eq_inv_mul]
  · have hmul := mul_le_mul_left (a := (2 : ℝ≥0∞)⁻¹) h1
    calc (N_B : ℝ≥0∞) / 2 = (2 : ℝ≥0∞)⁻¹ * (N_B : ℝ≥0∞) := by
          rw [ENNReal.div_eq_inv_mul]
      _ ≤ (2 : ℝ≥0∞)⁻¹ * (2 * (D_B : ℝ≥0∞)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (D_B : ℝ≥0∞) := by
          rw [← mul_assoc, hinv, one_mul]

private lemma dist_proj_cornerMap_stepVertex_le (cD : PseudometricCode)
    (T : IncrementTreeWithEdges n) [NeZero n] (v₀ : T.1.plane.Vertex)
    {Δ : ℝ}
    (hscaled : ∀ i j (hi : i ≤ 2 * n) (hj : j ≤ 2 * n),
      |T.scaledDist (cornerGridPoint (2 * n) i hi, cornerGridPoint (2 * n) j hj) -
        cD.1 (cornerGridPoint (2 * n) i hi, cornerGridPoint (2 * n) j hj)| ≤ Δ)
    (s : I) :
    dist (cD.proj s)
      (cornerMap cD T v₀ ⟨some (stepVertex T (cornerFloor (2 * n) s))⟩) ≤
      dModulus cD.1 (1 / (2 * n : ℝ)) + Δ := by
  have hn : 0 < n := Nat.pos_of_neZero n
  have hN : 0 < 2 * n := by omega
  set N := 2 * n with hNdef
  set j := cornerFloor N s with hjdef
  have hjN : j < N := cornerFloor_lt hN s
  set v := stepVertex T j with hvdef
  have hstep := stepVertex_end T (j := j) hjN
  have hex : ∃ k : ℕ, k ≤ N ∧ cornerVertex T.1.plane k = v ∧
      |(s : ℝ) - (k : ℝ) / (N : ℝ)| ≤ 1 / (N : ℝ) := by
    rcases hstep with h | h
    · exact ⟨j, Nat.le_of_lt hjN, h.symm,
        by simpa [hjdef] using abs_sub_cornerFloor_left (N := N) hN s⟩
    · exact ⟨j + 1, Nat.succ_le_of_lt hjN, h.symm,
        by simpa [hjdef, Nat.cast_add, Nat.cast_one] using
          abs_sub_cornerFloor_right (N := N) hN s⟩
  obtain ⟨k, hk_le, hck, hkdist⟩ := hex
  have hkdist' : |(s : ℝ) - (cornerGridPoint N k hk_le : ℝ)| ≤ 1 / (N : ℝ) := by
    simpa [coe_cornerGridPoint] using hkdist
  set a := cornerIdx T v with hadef
  have haN : a < N := cornerIdx_lt T v
  have hca : cornerVertex T.1.plane a = v := cornerVertex_cornerIdx T v
  have hD1 : cD.1 (s, cornerGridPoint N k hk_le) ≤ dModulus cD.1 (1 / (N : ℝ)) := by
    apply le_dModulus cD.1
    exact hkdist'
  have hD2 : cD.1 (cornerGridPoint N k hk_le, cornerGridPoint N a (Nat.le_of_lt haN)) ≤ Δ := by
    have hzero : T.scaledDist (cornerGridPoint N k hk_le,
        cornerGridPoint N a (Nat.le_of_lt haN)) = 0 := by
      rw [scaledDist_apply_cornerGridPoint T k a hk_le (Nat.le_of_lt haN)]
      have hmap0 : T.1.mapDist k a = 0 :=
        mapDist_eq_zero_of_cornerVertex_eq T (by rw [hck, hca])
      rw [hmap0, Nat.cast_zero, mul_zero]
    have hs := hscaled k a hk_le (Nat.le_of_lt haN)
    rw [hzero, zero_sub, abs_neg, abs_of_nonneg (pseudometricCode_nonneg cD.2 _ _)] at hs
    exact hs
  have htri : cD.1 (s, cornerGridPoint N a (Nat.le_of_lt haN)) ≤
      cD.1 (s, cornerGridPoint N k hk_le) +
        cD.1 (cornerGridPoint N k hk_le, cornerGridPoint N a (Nat.le_of_lt haN)) :=
    cD.2.triangle _ _ _
  have hmap : cornerMap cD T v₀ ⟨some v⟩ =
      cD.proj (cornerGridPoint N a (Nat.le_of_lt haN)) := by
    rw [cornerMap_some]
  have hNcast : (2 * n : ℝ) = (N : ℝ) := by
    rw [hNdef, Nat.cast_mul]
    norm_num
  rw [hmap, PseudometricCode.dist_proj, hNcast]
  linarith

private lemma natCard_cornerVertexSpace_le (cD : PseudometricCode)
    (T : IncrementTreeWithEdges n) [NeZero n] (v₀ : T.1.plane.Vertex)
    (B : Set cD.Quotient) :
    let P : T.1.plane.Vertex → Prop := fun v => cornerMap cD T v₀ ⟨some v⟩ ∈ B
    let C_B := Nat.card {x : CornerVertexSpace T // cornerMap cD T v₀ x ∈ B}
    let D_B := Nat.card {v : T.1.plane.Vertex // P v}
    D_B ≤ C_B ∧ C_B ≤ D_B + 1 := by
  classical
  intro P C_B D_B
  have hDC : D_B ≤ C_B := by
    apply Nat.card_le_card_of_injective
      (fun a : {v : T.1.plane.Vertex // P v} =>
        (⟨⟨some a.1⟩, a.2⟩ : {x : CornerVertexSpace T // cornerMap cD T v₀ x ∈ B}))
    intro a b hab
    have h1 : (⟨some a.1⟩ : CornerVertexSpace T) = ⟨some b.1⟩ := congrArg Subtype.val hab
    apply Subtype.ext
    exact Option.some.inj (congrArg (fun x : CornerVertexSpace T => x.vertex) h1)
  have hCD : C_B ≤ D_B + 1 := by
    let f : {x : CornerVertexSpace T // cornerMap cD T v₀ x ∈ B} →
        Option {v : T.1.plane.Vertex // P v} := fun x =>
      match h : x.1.vertex with
      | some v => some ⟨v, by
          have hx : cornerMap cD T v₀ ⟨some v⟩ ∈ B := by
            rw [← h]
            exact x.2
          exact hx⟩
      | none => none
    have hle : C_B ≤ Nat.card (Option {v : T.1.plane.Vertex // P v}) := by
      apply Nat.card_le_card_of_injective f
      intro a b hab
      rcases a with ⟨⟨oa⟩, haB⟩
      rcases b with ⟨⟨ob⟩, hbB⟩
      cases oa with
      | none =>
        cases ob with
        | none => rfl
        | some w => simp [f] at hab
      | some v =>
        cases ob with
        | none => simp [f] at hab
        | some w =>
          simp only [f] at hab
          have hvw : v = w := by
            injection hab with h
            exact congrArg Subtype.val h
          subst hvw
          exact Subtype.ext (by rfl)
    calc C_B ≤ Nat.card (Option {v : T.1.plane.Vertex // P v}) := hle
      _ = D_B + 1 := Finite.card_option
  exact ⟨hDC, hCD⟩

private lemma dist_proj_stepVertex_le (cD : PseudometricCode)
    (T : IncrementTreeWithEdges n) [NeZero n] (v₀ : T.1.plane.Vertex)
    {Δ : ℝ}
    (hscaled : ∀ i j (hi : i ≤ 2 * n) (hj : j ≤ 2 * n),
      |T.scaledDist (cornerGridPoint (2 * n) i hi, cornerGridPoint (2 * n) j hj) -
        cD.1 (cornerGridPoint (2 * n) i hi, cornerGridPoint (2 * n) j hj)| ≤ Δ)
    {j k : ℕ} (hk_le : k ≤ 2 * n) (hck : cornerVertex T.1.plane k = stepVertex T j)
    {s : I} (hdist : |(s : ℝ) - (cornerGridPoint (2 * n) k hk_le : ℝ)| ≤ 1 / (2 * n : ℝ)) :
    dist (cD.proj s) (cornerMap cD T v₀ ⟨some (stepVertex T j)⟩) ≤
      dModulus cD.1 (1 / (2 * n : ℝ)) + Δ := by
  set v := stepVertex T j
  set a := cornerIdx T v
  have haN : a < 2 * n := cornerIdx_lt T v
  have hca : cornerVertex T.1.plane a = v := cornerVertex_cornerIdx T v
  have hD1 : cD.1 (s, cornerGridPoint (2 * n) k hk_le) ≤
      dModulus cD.1 (1 / (2 * n : ℝ)) := by
    apply le_dModulus cD.1
    simpa [coe_cornerGridPoint] using hdist
  have hD2 : cD.1 (cornerGridPoint (2 * n) k hk_le,
      cornerGridPoint (2 * n) a (Nat.le_of_lt haN)) ≤ Δ := by
    have hzero : T.scaledDist (cornerGridPoint (2 * n) k hk_le,
        cornerGridPoint (2 * n) a (Nat.le_of_lt haN)) = 0 := by
      rw [scaledDist_apply_cornerGridPoint T k a hk_le (Nat.le_of_lt haN)]
      have hmap0 : T.1.mapDist k a = 0 :=
        mapDist_eq_zero_of_cornerVertex_eq T (by rw [hck, hca])
      rw [hmap0, Nat.cast_zero, mul_zero]
    have hs := hscaled k a hk_le (Nat.le_of_lt haN)
    rw [hzero, zero_sub, abs_neg, abs_of_nonneg (pseudometricCode_nonneg cD.2 _ _)] at hs
    exact hs
  have htri := cD.2.triangle s (cornerGridPoint (2 * n) k hk_le)
    (cornerGridPoint (2 * n) a (Nat.le_of_lt haN))
  have hmap : cornerMap cD T v₀ ⟨some v⟩ =
      cD.proj (cornerGridPoint (2 * n) a (Nat.le_of_lt haN)) := by
    rw [cornerMap_some]
  rw [hmap, PseudometricCode.dist_proj]
  linarith

private lemma cornerGridInterval_subset_thickening (cD : PseudometricCode)
    (T : IncrementTreeWithEdges n) [NeZero n] (v₀ : T.1.plane.Vertex)
    (B : Set cD.Quotient) {Δ ε : ℝ}
    (hscaled : ∀ i j (hi : i ≤ 2 * n) (hj : j ≤ 2 * n),
      |T.scaledDist (cornerGridPoint (2 * n) i hi, cornerGridPoint (2 * n) j hj) -
        cD.1 (cornerGridPoint (2 * n) i hi, cornerGridPoint (2 * n) j hj)| ≤ Δ)
    (hε : dModulus cD.1 (1 / (2 * n : ℝ)) + Δ < ε)
    {j : ℕ} (hjN : j < 2 * n)
    (hPj : cornerMap cD T v₀ ⟨some (stepVertex T j)⟩ ∈ B) :
    cornerGridInterval (2 * n) j ⊆ cD.proj ⁻¹' Metric.thickening ε B := by
  intro s hs
  have hstep := stepVertex_end T (j := j) hjN
  have hdist_le : dist (cD.proj s)
      (cornerMap cD T v₀ ⟨some (stepVertex T j)⟩) ≤
      dModulus cD.1 (1 / (2 * n : ℝ)) + Δ := by
    rcases hstep with h | h
    · have hdist : |(s : ℝ) - (cornerGridPoint (2 * n) j (Nat.le_of_lt hjN) : ℝ)| ≤
          1 / (2 * n : ℝ) := by
        have := abs_sub_gridInterval_left hjN hs
        simpa [coe_cornerGridPoint] using this
      exact dist_proj_stepVertex_le cD T v₀ hscaled (Nat.le_of_lt hjN) h.symm hdist
    · have hdist : |(s : ℝ) - (cornerGridPoint (2 * n) (j + 1)
          (Nat.succ_le_of_lt hjN) : ℝ)| ≤ 1 / (2 * n : ℝ) := by
        have := abs_sub_gridInterval_right hjN hs
        simpa [coe_cornerGridPoint, Nat.cast_add, Nat.cast_one] using this
      exact dist_proj_stepVertex_le cD T v₀ hscaled (Nat.succ_le_of_lt hjN) h.symm hdist
  have hlt : dist (cD.proj s) (cornerMap cD T v₀ ⟨some (stepVertex T j)⟩) < ε :=
    lt_of_le_of_lt hdist_le hε
  exact Metric.mem_thickening_iff.mpr
    ⟨cornerMap cD T v₀ ⟨some (stepVertex T j)⟩, hPj, hlt⟩

private lemma levyProkhorov_bound (cD : PseudometricCode)
    (T : IncrementTreeWithEdges n) [NeZero n] (v₀ : T.1.plane.Vertex)
    {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hscaled : ∀ i j (hi : i ≤ 2 * n) (hj : j ≤ 2 * n),
      |T.scaledDist (cornerGridPoint (2 * n) i hi, cornerGridPoint (2 * n) j hj) -
        cD.1 (cornerGridPoint (2 * n) i hi, cornerGridPoint (2 * n) j hj)| ≤ Δ) :
    levyProkhorovDist
        ((uniformLaw (CornerVertexSpace T) : Measure (CornerVertexSpace T)).map
          (cornerMap cD T v₀))
        (cD.mass : Measure cD.Quotient) ≤
      max (dModulus cD.1 (1 / (2 * n : ℝ)) + Δ) (2 / ((n : ℝ) + 2)) := by
  classical
  have hn : 0 < n := Nat.pos_of_neZero n
  have hN : 0 < 2 * n := by omega
  have hmod_nn : 0 ≤ dModulus cD.1 (1 / (2 * n : ℝ)) :=
    dModulus_nonneg cD.2 (by positivity)
  have hρ_nn : 0 ≤ dModulus cD.1 (1 / (2 * n : ℝ)) + Δ := by linarith
  have h2_nn : 0 ≤ (2 : ℝ) / ((n : ℝ) + 2) := by positivity
  have hδ_nn : 0 ≤ max (dModulus cD.1 (1 / (2 * n : ℝ)) + Δ) (2 / ((n : ℝ) + 2)) :=
    le_max_of_le_left hρ_nn
  apply levyProkhorovDist_le_of_forall_le _ _ hδ_nn
  intro ε B hε hB
  have hερ : dModulus cD.1 (1 / (2 * n : ℝ)) + Δ < ε :=
    lt_of_le_of_lt (le_max_left _ _) hε
  have hε2 : (2 : ℝ) / ((n : ℝ) + 2) < ε :=
    lt_of_le_of_lt (le_max_right _ _) hε
  let P : T.1.plane.Vertex → Prop := fun v => cornerMap cD T v₀ ⟨some v⟩ ∈ B
  let J : Finset ℕ := (Finset.range (2 * n)).filter (fun j => P (stepVertex T j))
  let N_B : ℕ := J.card
  have hμB : ((uniformLaw (CornerVertexSpace T) : Measure (CornerVertexSpace T)).map
        (cornerMap cD T v₀)) B =
      (Nat.card {x : CornerVertexSpace T // cornerMap cD T v₀ x ∈ B} : ℝ≥0∞) /
        (n + 2 : ℝ≥0∞) := by
    rw [Measure.map_apply (cornerMap_measurable cD T v₀) hB]
    have h1 : (uniformLaw (CornerVertexSpace T) : Measure (CornerVertexSpace T))
        (cornerMap cD T v₀ ⁻¹' B) =
        (Nat.card {x : CornerVertexSpace T // cornerMap cD T v₀ x ∈ B} : ℝ≥0∞) /
          (Nat.card (CornerVertexSpace T) : ℝ≥0∞) :=
      uniformLaw_measure_set (cornerMap cD T v₀ ⁻¹' B)
    rw [h1, card_cornerVertexSpace]
    push_cast
    rfl
  have hCB : (Nat.card {x : CornerVertexSpace T // cornerMap cD T v₀ x ∈ B} : ℝ≥0∞) ≤
      (N_B : ℝ≥0∞) / 2 + 2 := by
    have hC_le : Nat.card {x : CornerVertexSpace T // cornerMap cD T v₀ x ∈ B} ≤
        Nat.card {v : T.1.plane.Vertex // P v} + 1 :=
      (natCard_cornerVertexSpace_le cD T v₀ B).2
    have hD_le : (Nat.card {v : T.1.plane.Vertex // P v} : ℝ≥0∞) ≤
        (N_B : ℝ≥0∞) / 2 + 1 := by
      have hst := (natCard_stepVertex_bounds cD T v₀ B).1
      change (Nat.card {v : T.1.plane.Vertex // P v} : ℝ≥0∞) ≤
        (Nat.card {j : ℕ // j < 2 * n ∧ P (stepVertex T j)} : ℝ≥0∞) / 2 + 1 at hst
      have hN_B_eq : Nat.card {j : ℕ // j < 2 * n ∧ P (stepVertex T j)} = N_B := by
        dsimp [N_B, J]
        exact natCard_lt_filter (Q := fun j => P (stepVertex T j))
      rwa [hN_B_eq] at hst
    calc (Nat.card {x : CornerVertexSpace T // cornerMap cD T v₀ x ∈ B} : ℝ≥0∞)
        ≤ (Nat.card {v : T.1.plane.Vertex // P v} : ℝ≥0∞) + 1 := by exact_mod_cast hC_le
      _ ≤ ((N_B : ℝ≥0∞) / 2 + 1) + 1 := by gcongr
      _ = (N_B : ℝ≥0∞) / 2 + 2 := by rw [add_assoc]; norm_num
  have hμ_le : ((uniformLaw (CornerVertexSpace T) : Measure (CornerVertexSpace T)).map
        (cornerMap cD T v₀)) B ≤ ((N_B : ℝ≥0∞) / 2 + 2) / (n + 2 : ℝ≥0∞) := by
    rw [hμB]
    gcongr
  have hSvol : (volume : Measure I) (⋃ j ∈ J, cornerGridInterval (2 * n) j) =
      (N_B : ℝ≥0∞) / ((2 * n : ℕ) : ℝ≥0∞) := by
    have hJ : ∀ j ∈ J, j < 2 * n := fun j hj =>
      Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    rw [volume_biUnion_cornerGridInterval hN J hJ]
  have hSsub : (⋃ j ∈ J, cornerGridInterval (2 * n) j) ⊆
      cD.proj ⁻¹' Metric.thickening ε B := by
    intro s hs
    simp only [Set.mem_iUnion, exists_prop] at hs
    obtain ⟨j, hjJ, hs⟩ := hs
    have hjN : j < 2 * n := Finset.mem_range.mp (Finset.mem_filter.mp hjJ).1
    have hPj : P (stepVertex T j) := (Finset.mem_filter.mp hjJ).2
    exact cornerGridInterval_subset_thickening cD T v₀ B hscaled hερ hjN hPj hs
  have hν_ge : (N_B : ℝ≥0∞) / ((2 * n : ℕ) : ℝ≥0∞) ≤
      (cD.mass : Measure cD.Quotient) (Metric.thickening ε B) := by
    have hmapeq : (cD.mass : Measure cD.Quotient) (Metric.thickening ε B) =
        (volume : Measure I) (cD.proj ⁻¹' Metric.thickening ε B) := by
      change ((volume : Measure I).map cD.proj) (Metric.thickening ε B) = _
      rw [Measure.map_apply cD.continuous_proj.measurable (Metric.isOpen_thickening.measurableSet)]
    rw [hmapeq, ← hSvol]
    exact measure_mono hSsub
  have hdiv : (N_B : ℝ≥0∞) / (2 * (n + 2) : ℝ≥0∞) =
      ((N_B : ℝ≥0∞) / 2) / (n + 2 : ℝ≥0∞) := by
    rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inr (by norm_num))]
    ac_rfl
  have hterm1 : ((N_B : ℝ≥0∞) / 2) / (n + 2 : ℝ≥0∞) ≤
      (N_B : ℝ≥0∞) / ((2 * n : ℕ) : ℝ≥0∞) := by
    rw [← hdiv]
    apply ENNReal.div_le_div_left
    calc ((2 * n : ℕ) : ℝ≥0∞) ≤ ((2 * (n + 2) : ℕ) : ℝ≥0∞) := by
          exact_mod_cast (show 2 * n ≤ 2 * (n + 2) by omega)
      _ = (2 : ℝ≥0∞) * ((n : ℝ≥0∞) + 2) := by push_cast; ring
  have hterm2 : (2 : ℝ≥0∞) / (n + 2 : ℝ≥0∞) ≤ ENNReal.ofReal ε := by
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hEq : (2 : ℝ≥0∞) / (n + 2 : ℝ≥0∞) = ENNReal.ofReal (2 / ((n : ℝ) + 2)) := by
      have hnum : (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) := by simp
      have hden : (n : ℝ≥0∞) + 2 = ENNReal.ofReal ((n : ℝ) + 2) := by
        rw [show (n : ℝ≥0∞) + 2 = ((n + 2 : ℕ) : ℝ≥0∞) by push_cast; ring,
          ← ENNReal.ofReal_natCast (n + 2)]
        congr 1
        push_cast
        ring
      rw [hden]
      conv_lhs => arg 1; rw [hnum]
      rw [← ENNReal.ofReal_div_of_pos hpos]
    rw [hEq]
    exact ENNReal.ofReal_le_ofReal (le_of_lt hε2)
  calc ((uniformLaw (CornerVertexSpace T) : Measure (CornerVertexSpace T)).map
        (cornerMap cD T v₀)) B
      ≤ ((N_B : ℝ≥0∞) / 2 + 2) / (n + 2 : ℝ≥0∞) := hμ_le
    _ = ((N_B : ℝ≥0∞) / 2) / (n + 2 : ℝ≥0∞) + 2 / (n + 2 : ℝ≥0∞) := ENNReal.add_div
    _ ≤ (N_B : ℝ≥0∞) / ((2 * n : ℕ) : ℝ≥0∞) + 2 / (n + 2 : ℝ≥0∞) :=
        add_le_add_left hterm1 _
    _ ≤ (cD.mass : Measure cD.Quotient) (Metric.thickening ε B) + ENNReal.ofReal ε :=
        add_le_add hν_ge hterm2

/-- **Convergence of the measured metric spaces.** If the rescaled distances between the corners
of trees whose numbers of edges tend to infinity converge uniformly to a pseudometric `D`, then
the rescaled vertex sets, with the uniform measure, converge to the space coded by `D` in the
Gromov--Hausdorff--Prokhorov topology. -/
theorem tendsto_cornerSpace {φ : ℕ → ℕ} [∀ k, NeZero (φ k)] (hφ : Tendsto φ atTop atTop)
    (T : ∀ k, IncrementTreeWithEdges (φ k)) {D : C(I × I, ℝ)} (hD : IsPseudometricCode D)
    (h : Tendsto (fun k => (T k).scaledDist) atTop (𝓝 D)) :
    Tendsto (fun k => (T k).cornerSpace) atTop (𝓝 (PseudometricCode.space ⟨D, hD⟩)) := by
  let cD : PseudometricCode := ⟨D, hD⟩
  let Δ : ℕ → ℝ := fun k => dist ((T k).scaledDist) D
  let scaleF : ℕ → ℝ := fun k => distanceScale (φ k)
  let ρ : ℕ → ℝ := fun k => dModulus D (1 / (2 * φ k : ℝ)) + Δ k
  let p : ℕ → ℝ := fun k => max (ρ k) (2 / ((φ k : ℝ) + 2))
  let b : ℕ → ℝ := fun k => 2 * (Δ k + scaleF k) + ρ k + p k
  have hdist_le : ∀ k, dist ((T k).cornerSpace) (cD.space) ≤ b k := by
    intro k
    have hΔnn : 0 ≤ Δ k := dist_nonneg
    have hscaled_k : ∀ i j (hi : i ≤ 2 * φ k) (hj : j ≤ 2 * φ k),
        |(T k).scaledDist (cornerGridPoint (2 * φ k) i hi, cornerGridPoint (2 * φ k) j hj) -
          cD.1 (cornerGridPoint (2 * φ k) i hi, cornerGridPoint (2 * φ k) j hj)| ≤ Δ k := by
      intro i j hi hj
      have hh := ContinuousMap.dist_apply_le_dist (f := (T k).scaledDist) (g := cD.1)
        (cornerGridPoint (2 * φ k) i hi, cornerGridPoint (2 * φ k) j hj)
      rw [Real.dist_eq] at hh
      exact hh
    let v₀ : (T k).1.plane.Vertex := Classical.choose (exists_adj_none (T k))
    have hv₀ : (cornerGraph (T k).1.plane (T k).1.vertexLabel).Adj none (some v₀) :=
      Classical.choose_spec (exists_adj_none (T k))
    let ck : Set.Ioi (0 : ℝ) := ⟨distanceScale (φ k), distanceScale_pos (φ k)⟩
    let Xk := CornerVertexSpace (T k)
    let μ : Measure (ScaledMetric ck Xk) :=
      (uniformLaw Xk : Measure Xk).map (ScaledMetric.toScaled ck)
    let f : ScaledMetric ck Xk → cD.Quotient :=
      fun x => cornerMap cD (T k) v₀ (ScaledMetric.ofScaled ck x)
    have hf : Measurable f :=
      (cornerMap_measurable cD (T k) v₀).comp (ScaledMetric.measurable_ofScaled ck)
    have hδ : 0 < Δ k + scaleF k := by
      have hscaleFpos : 0 < scaleF k := distanceScale_pos (φ k)
      linarith
    have hdis : ∀ x x' : ScaledMetric ck Xk,
        |dist x x' - dist (f x) (f x')| ≤ 2 * (Δ k + scaleF k) := by
      intro x x'
      set u : Xk := ScaledMetric.ofScaled ck x
      set u' : Xk := ScaledMetric.ofScaled ck x'
      have hx : x = ScaledMetric.toScaled ck u := (ScaledMetric.toScaled_ofScaled ck x).symm
      have hx' : x' = ScaledMetric.toScaled ck u' := (ScaledMetric.toScaled_ofScaled ck x').symm
      rw [hx, hx', ScaledMetric.dist_toScaled]
      exact abs_sub_dist_cornerMap_le cD (T k) v₀ hv₀ hΔnn hscaled_k u u'
    have hdense : ∀ y : cD.Quotient,
        ∃ x : ScaledMetric ck Xk, dist y (f x) ≤ ρ k := by
      intro y
      obtain ⟨s, rfl⟩ := cD.proj_surjective y
      refine ⟨ScaledMetric.toScaled ck
        ⟨some (stepVertex (T k) (cornerFloor (2 * φ k) s))⟩, ?_⟩
      change dist (cD.proj s)
        (cornerMap cD (T k) v₀ ⟨some (stepVertex (T k) (cornerFloor (2 * φ k) s))⟩) ≤ ρ k
      exact dist_proj_cornerMap_stepVertex_le cD (T k) v₀ hscaled_k s
    have hprob : levyProkhorovDist (μ.map f) (cD.mass : Measure cD.Quotient) ≤ p k := by
      have hmap_eq : μ.map f = (uniformLaw Xk : Measure Xk).map (cornerMap cD (T k) v₀) := by
        rw [Measure.map_map hf (ScaledMetric.measurable_toScaled ck)]
        rfl
      rw [hmap_eq]
      exact levyProkhorov_bound cD (T k) v₀ hΔnn hscaled_k
    have hghp : ghpDistance μ (cD.mass : Measure cD.Quotient) ≤
        2 * (Δ k + scaleF k) + ρ k + p k :=
      ghpDistance_le_of_approx μ (cD.mass : Measure cD.Quotient) f hf hδ hdis hdense hprob
    have hdist_eq : dist ((T k).cornerSpace) (cD.space) =
        ghpDistance μ (cD.mass : Measure cD.Quotient) := by
      change dist (MeasuredGHSpace.scale (distanceScale (φ k)) (distanceScale_pos (φ k))
          (toMeasuredGHSpace (CompactMeasuredSpace.of Xk (uniformLaw Xk))))
          (toMeasuredGHSpace cD.compactMeasuredSpace) = _
      rw [MeasuredGHSpace.scale_toMeasuredGHSpace, MeasuredGHSpace.dist_toMeasuredGHSpace]
      rfl
    rw [hdist_eq]
    exact hghp
  have hΔ_lim : Tendsto Δ atTop (𝓝 0) := by
    simpa [Δ] using (tendsto_iff_dist_tendsto_zero.mp h)
  have hscaleF_lim : Tendsto scaleF atTop (𝓝 0) := by
    simpa [scaleF] using tendsto_distanceScale_zero hφ
  have hN2 : Tendsto (fun k => 2 * φ k) atTop atTop := by
    rw [Filter.tendsto_atTop] at hφ ⊢
    intro q
    filter_upwards [hφ q] with k hk
    omega
  have hmodN : Tendsto (fun k => dModulus D (1 / ((2 * φ k : ℕ) : ℝ))) atTop (𝓝 0) :=
    tendsto_dModulus hD hN2
  have hmod : Tendsto (fun k => dModulus D (1 / (2 * φ k : ℝ))) atTop (𝓝 0) := by
    have heq : (fun k => dModulus D (1 / (2 * φ k : ℝ))) =
        fun k => dModulus D (1 / ((2 * φ k : ℕ) : ℝ)) := by
      funext k
      congr 2
      push_cast
      ring
    rw [heq]
    exact hmodN
  have hρ_lim : Tendsto ρ atTop (𝓝 0) := by
    simpa [ρ] using hmod.add hΔ_lim
  have h2_lim : Tendsto (fun k => (2 : ℝ) / ((φ k : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_two_div_phi_add_two hφ
  have hp_lim : Tendsto p atTop (𝓝 0) := by
    have hsum : Tendsto (fun k => ρ k + (2 : ℝ) / ((φ k : ℝ) + 2)) atTop (𝓝 0) := by
      simpa using hρ_lim.add h2_lim
    refine squeeze_zero (fun k => ?_) (fun k => ?_) hsum
    · have h1 : 0 ≤ ρ k :=
        add_nonneg (dModulus_nonneg hD (by positivity)) (dist_nonneg)
      exact le_trans h1 (le_max_left _ _)
    · have h1 : 0 ≤ ρ k :=
        add_nonneg (dModulus_nonneg hD (by positivity)) (dist_nonneg)
      have h2 : 0 ≤ (2 : ℝ) / ((φ k : ℝ) + 2) := by positivity
      exact max_le (le_add_of_nonneg_right h2) (le_add_of_nonneg_left h1)
  have hb_lim : Tendsto b atTop (𝓝 0) := by
    have h1 : Tendsto (fun k => 2 * (Δ k + scaleF k)) atTop (𝓝 0) := by
      simpa using (hΔ_lim.add hscaleF_lim).const_mul 2
    have h2 : Tendsto (fun k => 2 * (Δ k + scaleF k) + ρ k) atTop (𝓝 0) := by
      simpa using h1.add hρ_lim
    have h3 : Tendsto (fun k => 2 * (Δ k + scaleF k) + ρ k + p k) atTop (𝓝 0) := by
      simpa using h2.add hp_lim
    simpa [b] using h3
  have hzero : Tendsto (fun k => dist ((T k).cornerSpace) (cD.space)) atTop (𝓝 0) :=
    squeeze_zero (fun k => dist_nonneg) hdist_le hb_lim
  exact tendsto_iff_dist_tendsto_zero.mpr hzero

end BrownianMap

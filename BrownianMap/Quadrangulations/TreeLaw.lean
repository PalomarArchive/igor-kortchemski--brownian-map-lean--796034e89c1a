/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Probability.Uniform
import BGW.StableTrees.FiniteVarianceContour
import BGW.StableTrees.OffspringMean
public import BGW.LocallyFinite.Geometric
import BGW.StableTrees.DiscreteForestPrefixMass
public import BGW.StableTrees.ExactPlaneTreeLaw
import BGW.LocallyFinite.FiniteTreeDecode
public import BGW.ContinuumTrees.StandardBrownianExcursion
public import BGW.Probability.WeakConvergence
public import Mathlib.Probability.Distributions.Geometric
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The contour of a uniform plane tree converges to the Brownian excursion

The contour of a uniform plane tree with `n` edges, scaled by `1 / √(2 n)`, converges weakly
to the standard Brownian excursion on `[0, 1]`, and the size-conditioned geometric plane-tree
law is uniform.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology BGW BGW.ContinuumTrees
open scoped unitInterval ENNReal NNReal Classical

namespace BrownianMap

/-- Plane trees with `n` edges. -/
abbrev PlaneTreeWithEdges (n : ℕ) : Type := {t : PlaneTree // t.size = n + 1}

/-- Every set of plane trees is measurable. -/
local instance nodePlaneTreeMeasurableSpace : MeasurableSpace PlaneTree := ⊤

/-- Plane trees with `n` edges form a finite type. -/
instance instFinitePlaneTreeWithEdges (n : ℕ) : Finite (PlaneTreeWithEdges n) :=
  (PlaneTree.finite_size_eq (n + 1)).to_subtype

/-- There is at least one plane tree with `n` edges. -/
instance instNonemptyPlaneTreeWithEdges (n : ℕ) : Nonempty (PlaneTreeWithEdges n) :=
  ⟨⟨PlaneTree.node (List.replicate n PlaneTree.leaf), by
    simp [PlaneTree.size_node, PlaneTree.size_leaf, Nat.add_comm]⟩⟩

/-- Plane trees with `n` edges carry the discrete measurable space. -/
instance instMeasurableSpacePlaneTreeWithEdges (n : ℕ) : MeasurableSpace (PlaneTreeWithEdges n) := ⊤

/-- Plane trees with `n` edges carry a discrete measurable space. -/
instance instDiscreteMeasurableSpacePlaneTreeWithEdges (n : ℕ) :
    DiscreteMeasurableSpace (PlaneTreeWithEdges n) :=
  ⟨fun _ => MeasurableSet.of_discrete⟩

private noncomputable def halfUnit : unitInterval := ⟨1/2, by norm_num⟩

private noncomputable def gHalf : PMF ℕ := (ProbabilityTheory.geometricMeasure halfUnit).toPMF

private theorem halfUnit_ne_zero : halfUnit ≠ 0 := by
  intro h
  have := congrArg (fun x : unitInterval => (x : ℝ)) h
  simp [halfUnit] at this

private theorem halfUnit_ne_one : halfUnit ≠ 1 := by
  intro h
  have := congrArg (fun x : unitInterval => (x : ℝ)) h
  simp [halfUnit] at this

private theorem gHalf_toMeasure :
    gHalf.toMeasure = ProbabilityTheory.geometricMeasure halfUnit :=
  Measure.toPMF_toMeasure _

private theorem gHalf_ne_one : gHalf 1 ≠ 1 := by
  change (ProbabilityTheory.geometricMeasure halfUnit).toPMF 1 ≠ 1
  rw [Measure.toPMF_apply]
  rw [ProbabilityTheory.geometricMeasure_singleton halfUnit_ne_zero]
  intro h
  have := congrArg ENNReal.toReal h
  simp [halfUnit] at this
  norm_num at this

private theorem gHalf_moments :
    BGW.StableTrees.IsCritical gHalf ∧
      MemLp (fun n : ℕ => (n : ℝ)) 2 gHalf.toMeasure ∧
      ∫ z : ℤ, (z : ℝ) ^ 2 ∂BGW.StableTrees.stepLaw gHalf = 2 := by
  have hp0 := halfUnit_ne_zero
  have hr : |(1 - (halfUnit : ℝ))| < 1 := by norm_num [halfUnit]
  have hsum0 : HasSum (fun n : ℕ => (1 - (halfUnit : ℝ)) ^ n * (halfUnit : ℝ)) 1 :=
    ProbabilityTheory.hasSum_one_geometricMeasure hp0
  have hraw1 : HasSum (fun n : ℕ => (n : ℝ) * (1 - (halfUnit : ℝ)) ^ n) 2 := by
    convert hasSum_coe_mul_geometric_of_norm_lt_one (r := (1 - (halfUnit : ℝ))) hr using 1
    norm_num [halfUnit]
  have hsum1 : HasSum (fun n : ℕ => (1 - (halfUnit : ℝ)) ^ n * (halfUnit : ℝ) * (n : ℝ)) 1 := by
    have h := hraw1.mul_left (halfUnit : ℝ)
    have hfun : (fun n : ℕ => (halfUnit : ℝ) * ((n : ℝ) * (1 - (halfUnit : ℝ)) ^ n)) =
        fun n : ℕ => (1 - (halfUnit : ℝ)) ^ n * (halfUnit : ℝ) * (n : ℝ) := by
      funext n; ring
    rw [hfun] at h
    have hval : (halfUnit : ℝ) * 2 = 1 := by norm_num [halfUnit]
    rwa [hval] at h
  have hraw2 : HasSum (fun n : ℕ => (n : ℝ) ^ 2 * (1 - (halfUnit : ℝ)) ^ n) 6 := by
    convert hasSum_sq_mul_geometric_of_norm_lt_one (r := (1 - (halfUnit : ℝ)))
      (by norm_num [halfUnit]) using 1
    norm_num [halfUnit]
  have hsum2 : HasSum (fun n : ℕ => (1 - (halfUnit : ℝ)) ^ n * (halfUnit : ℝ) * (n : ℝ) ^ 2) 3 := by
    have h := hraw2.mul_left (halfUnit : ℝ)
    have hfun : (fun n : ℕ => (halfUnit : ℝ) * ((n : ℝ) ^ 2 * (1 - (halfUnit : ℝ)) ^ n)) =
        fun n : ℕ => (1 - (halfUnit : ℝ)) ^ n * (halfUnit : ℝ) * (n : ℝ) ^ 2 := by
      funext n; ring
    rw [hfun] at h
    have hval : (halfUnit : ℝ) * 6 = 3 := by norm_num [halfUnit]
    rwa [hval] at h
  have hsumsq :
      HasSum (fun n : ℕ => (1 - (halfUnit : ℝ)) ^ n * (halfUnit : ℝ) * ((n : ℝ) - 1) ^ 2) 2 := by
    have h := (hsum2.sub (hsum1.mul_left 2)).add hsum0
    have hfun : (fun n : ℕ =>
        ((1 - (halfUnit : ℝ)) ^ n * (halfUnit : ℝ) * (n : ℝ) ^ 2 -
          2 * ((1 - (halfUnit : ℝ)) ^ n * (halfUnit : ℝ) * (n : ℝ))) +
          (1 - (halfUnit : ℝ)) ^ n * (halfUnit : ℝ)) =
        fun n : ℕ => (1 - (halfUnit : ℝ)) ^ n * (halfUnit : ℝ) * ((n : ℝ) - 1) ^ 2 := by
      funext n; ring
    rw [hfun] at h
    rw [show (3 - 2 * 1 + 1 : ℝ) = 2 by norm_num] at h
    exact h
  have hsq : Integrable (fun n : ℕ => (n : ℝ) ^ 2)
      (ProbabilityTheory.geometricMeasure halfUnit) := by
    rw [ProbabilityTheory.integrable_geometricMeasure_iff hp0]
    have hEq : (fun n : ℕ => (1 - (halfUnit : ℝ)) ^ n * (halfUnit : ℝ) * ‖(n : ℝ) ^ 2‖) =
        fun n : ℕ => (1 - (halfUnit : ℝ)) ^ n * (halfUnit : ℝ) * (n : ℝ) ^ 2 := by
      funext n
      simp
    rw [hEq]
    exact hsum2.summable
  have hmem : MemLp (fun n : ℕ => (n : ℝ)) 2 (ProbabilityTheory.geometricMeasure halfUnit) :=
    (MeasureTheory.memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).2 hsq
  have hmean : (∫ n : ℕ, (n : ℝ) ∂ProbabilityTheory.geometricMeasure halfUnit) = 1 := by
    rw [ProbabilityTheory.integral_geometricMeasure hp0]
    calc
      (∑' n : ℕ, ((1 - (halfUnit : ℝ)) ^ n * (halfUnit : ℝ)) • (n : ℝ)) =
          ∑' n : ℕ, (1 - (halfUnit : ℝ)) ^ n * (halfUnit : ℝ) * (n : ℝ) := by
            apply tsum_congr
            intro n
            simp [smul_eq_mul]
      _ = 1 := hsum1.tsum_eq
  have hc : BGW.StableTrees.IsCritical gHalf := by
    rw [BGW.StableTrees.isCritical_iff_offspringMean_eq_one, gHalf_toMeasure,
      BGW.LocallyFinite.offspringMean]
    simp only [← ENNReal.ofReal_natCast]
    rw [← ofReal_integral_eq_lintegral_ofReal (hmem.integrable (by norm_num))
      (Eventually.of_forall fun _ => Nat.cast_nonneg _), hmean, ENNReal.ofReal_one]
  refine ⟨hc, ?_, ?_⟩
  · simpa only [gHalf_toMeasure] using hmem
  · rw [BGW.StableTrees.stepLaw, gHalf_toMeasure, integral_map Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aestronglyMeasurable, ProbabilityTheory.integral_geometricMeasure hp0]
    calc
      (∑' n : ℕ, ((1 - (halfUnit : ℝ)) ^ n * (halfUnit : ℝ)) • ((↑n - 1 : ℤ) : ℝ) ^ 2) =
          ∑' n : ℕ, (1 - (halfUnit : ℝ)) ^ n * (halfUnit : ℝ) * ((n : ℝ) - 1) ^ 2 := by
            apply tsum_congr
            intro n
            simp only [smul_eq_mul, Int.cast_sub, Int.cast_natCast, Int.cast_one]
      _ = 2 := hsumsq.tsum_eq

private theorem gHalf_admissible (n : ℕ) : BGW.StableTrees.Admissible gHalf (n + 1) := by
  have h := (BGW.LocallyFinite.bienaymeLaw_sizeEvent_geometric_ne_zero_iff halfUnit halfUnit_ne_zero
    halfUnit_ne_one (n + 1)).2 (Nat.succ_pos n)
  simpa only [BGW.StableTrees.Admissible, gHalf, Measure.toPMF_toMeasure] using h

private theorem finiteTreeOrLeaf_toLocallyFinite_eq {τ : BGW.LocallyFinite.Tree}
    (hτ : BGW.LocallyFinite.FiniteVertices τ) :
    (BGW.Looptrees.finiteTreeOrLeaf τ).toLocallyFinite = τ := by
  simp only [BGW.Looptrees.finiteTreeOrLeaf, dite_eq_left hτ]
  exact congrArg Subtype.val (Equiv.apply_symm_apply PlaneTree.equivFiniteVertices ⟨τ, hτ⟩)

private theorem planeTreeWithEdges_card_eq_sizeEvent (n : ℕ) :
    (Finset.univ : Finset (PlaneTreeWithEdges n)).card =
      (BGW.LocallyFinite.finite_sizeEvent (n + 1)).toFinset.card := by
  classical
  let s := (BGW.LocallyFinite.finite_sizeEvent (n + 1)).toFinset
  refine Finset.card_bij (s := (Finset.univ : Finset (PlaneTreeWithEdges n))) (t := s)
    (fun x _ => x.1.toLocallyFinite) ?_ ?_ ?_
  · intro x _
    simp only [s, Set.Finite.mem_toFinset,
      BGW.LocallyFinite.toLocallyFinite_mem_sizeEvent_iff, x.2]
  · intro x _ y _ hxy
    exact Subtype.ext (PlaneTree.toLocallyFinite_injective hxy)
  · intro τ hτ
    have hf : τ ∈ BGW.LocallyFinite.sizeEvent (n + 1) := by
      simpa [s] using hτ
    have hfin : BGW.LocallyFinite.FiniteVertices τ := hf.1
    have hsize : (BGW.Looptrees.finiteTreeOrLeaf τ).size = n + 1 := by
      apply (BGW.LocallyFinite.toLocallyFinite_mem_sizeEvent_iff _ _).mp
      rw [finiteTreeOrLeaf_toLocallyFinite_eq hfin]
      exact hf
    refine ⟨⟨BGW.Looptrees.finiteTreeOrLeaf τ, hsize⟩, Finset.mem_univ _, ?_⟩
    exact finiteTreeOrLeaf_toLocallyFinite_eq hfin

private theorem card_filter_sizeEvent (n : ℕ) (A : Set PlaneTree) :
    ((BGW.LocallyFinite.finite_sizeEvent (n + 1)).toFinset.filter
      (fun τ => BGW.Looptrees.finiteTreeOrLeaf τ ∈ A)).card =
    (Finset.univ.filter (fun x : PlaneTreeWithEdges n => x.1 ∈ A)).card := by
  classical
  let s := (BGW.LocallyFinite.finite_sizeEvent (n + 1)).toFinset
  symm
  refine Finset.card_bij
    (s := Finset.univ.filter (fun x : PlaneTreeWithEdges n => x.1 ∈ A))
    (t := s.filter (fun τ => BGW.Looptrees.finiteTreeOrLeaf τ ∈ A))
    (fun x _ => x.1.toLocallyFinite) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [s, Finset.mem_filter, Set.Finite.mem_toFinset]
    refine ⟨(BGW.LocallyFinite.toLocallyFinite_mem_sizeEvent_iff x.1 (n + 1)).2 x.2, ?_⟩
    rw [BGW.Looptrees.finiteTreeOrLeaf_toLocallyFinite]
    exact hx
  · intro x _ y _ hxy
    exact Subtype.ext (PlaneTree.toLocallyFinite_injective hxy)
  · intro τ hτ
    simp only [s, Finset.mem_filter, Set.Finite.mem_toFinset] at hτ
    obtain ⟨hτsize, hτA⟩ := hτ
    have hfin : BGW.LocallyFinite.FiniteVertices τ := hτsize.1
    have hsize : (BGW.Looptrees.finiteTreeOrLeaf τ).size = n + 1 := by
      apply (BGW.LocallyFinite.toLocallyFinite_mem_sizeEvent_iff _ _).mp
      rw [finiteTreeOrLeaf_toLocallyFinite_eq hfin]
      exact hτsize
    refine ⟨⟨BGW.Looptrees.finiteTreeOrLeaf τ, hsize⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hτA
    · exact finiteTreeOrLeaf_toLocallyFinite_eq hfin

private theorem exactPlaneTreeLaw_geometric_eq_uniform_aux (n : ℕ) :
    BGW.Looptrees.exactPlaneTreeLaw gHalf (n + 1) =
      (uniformLaw (PlaneTreeWithEdges n)).map Subtype.val := by
  let N := n + 1
  let s := (BGW.LocallyFinite.finite_sizeEvent N).toFinset
  have hL : (BGW.Looptrees.exactPlaneTreeLaw gHalf N : Measure PlaneTree) =
      Measure.map BGW.Looptrees.finiteTreeOrLeaf (Measure.uniformOfFinset s) := by
    rw [BGW.Looptrees.exactPlaneTreeLaw, ProbabilityMeasure.toMeasure_map]
    congr 1
    rw [BGW.StableTrees.DiscreteForest.exactTreeLaw_toMeasure gHalf N (gHalf_admissible n)]
    have h := BGW.LocallyFinite.cond_sizeEvent_geometric_eq_uniform halfUnit halfUnit_ne_zero
      halfUnit_ne_one N
    simpa only [gHalf, Measure.toPMF_toMeasure] using h
  have hR : ((uniformLaw (PlaneTreeWithEdges n)).map Subtype.val : Measure PlaneTree) =
      Measure.map Subtype.val
        (Measure.uniformOfFinset (Finset.univ : Finset (PlaneTreeWithEdges n))) := by
    rw [ProbabilityMeasure.toMeasure_map]
    congr 1
  apply ProbabilityMeasure.toMeasure_injective
  rw [hL, hR]
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply BGW.Looptrees.measurable_finiteTreeOrLeaf hA,
    Measure.map_apply Measurable.of_discrete hA,
    Measure.uniformOfFinset_apply, Measure.uniformOfFinset_apply]
  rw [show (BGW.Looptrees.finiteTreeOrLeaf ⁻¹' A) =
        {τ | BGW.Looptrees.finiteTreeOrLeaf τ ∈ A} from rfl,
    show (Subtype.val ⁻¹' A : Set (PlaneTreeWithEdges n)) = {x | x.1 ∈ A} from rfl]
  simp only [Set.mem_ofPred_eq]
  rw [card_filter_sizeEvent n A, planeTreeWithEdges_card_eq_sizeEvent n]

/-- The plane tree with geometric offspring law of parameter `1/2`, conditioned on `n + 1`
vertices, is uniform on plane trees with `n` edges. -/
theorem exactPlaneTreeLaw_geometric_eq_uniform (n : ℕ) :
    BGW.Looptrees.exactPlaneTreeLaw
        ((ProbabilityTheory.geometricMeasure (⟨1/2, by norm_num⟩ : unitInterval)).toPMF) (n + 1) =
      (uniformLaw (PlaneTreeWithEdges n)).map Subtype.val := by
  simpa only [gHalf, halfUnit] using exactPlaneTreeLaw_geometric_eq_uniform_aux n

private theorem exactHeightLibContourLaw_snd (n : ℕ) (B : ℕ → ℝ) :
    (BGW.StableTrees.ExactContour.exactHeightLibContourLaw gHalf B (n + 1)
      (gHalf_admissible n)).map Prod.snd =
    (BGW.StableTrees.DiscreteForest.exactTreeLaw gHalf (n + 1)).map
      (fun τ : BGW.LocallyFinite.Tree =>
        (B (n + 1) / (n + 1)) • (BGW.Looptrees.finiteTreeOrLeaf τ).contourFunction) := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map]
  change Measure.map Prod.snd (Measure.map
      (BGW.StableTrees.ExactContour.heightLibContourPath B (n + 1))
      (BGW.StableTrees.DiscreteForest.exactTreeLaw gHalf (n + 1) :
        Measure BGW.LocallyFinite.Tree)) = _
  rw [Measure.map_map measurable_snd
    (BGW.StableTrees.ExactContour.measurable_heightLibContourPath B (n + 1))]
  apply Measure.map_congr
  filter_upwards [BGW.Looptrees.ae_exactTreeLaw_finite_size (gHalf_admissible n)] with τ hτ
  simp only [Function.comp_apply, BGW.StableTrees.ExactContour.heightLibContourPath,
    hτ.1, dite_eq_left, BGW.Looptrees.finiteTreeOrLeaf, Nat.cast_add, Nat.cast_one]

private theorem vervaatBridge_diag_snd :
    (BGW.ContinuumTrees.VervaatBridge.law.map
      (fun e : C(unitInterval, ℝ) => (e, e))).map Prod.snd =
      BGW.ContinuumTrees.VervaatBridge.law := by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map _ (Measure.map _ _) = _
  rw [Measure.map_map (f := fun e : C(unitInterval, ℝ) => (e, e))
    measurable_snd (by fun_prop)]
  exact Measure.map_id

private theorem exactTreeLaw_map_contour_eq_uniform (k : ℕ) (B : ℕ → ℝ) :
    ((BGW.StableTrees.DiscreteForest.exactTreeLaw gHalf (k + 1)).toMeasure.map
      (fun τ : BGW.LocallyFinite.Tree =>
        (B (k + 1) / (k + 1)) • (BGW.Looptrees.finiteTreeOrLeaf τ).contourFunction)) =
    ((uniformLaw (PlaneTreeWithEdges k)).toMeasure.map
      (fun x : PlaneTreeWithEdges k =>
        (B (k + 1) / (k + 1)) • x.1.contourFunction)) := by
  let F : PlaneTree → C(unitInterval, ℝ) :=
    fun t => (B (k + 1) / (k + 1)) • t.contourFunction
  have hmeasF : Measurable F := measurable_from_top
  have h := congrArg (fun μ : ProbabilityMeasure PlaneTree =>
      (μ : Measure PlaneTree).map F) (exactPlaneTreeLaw_geometric_eq_uniform_aux k)
  simpa only [BGW.Looptrees.exactPlaneTreeLaw, ProbabilityMeasure.toMeasure_map,
    Measure.map_map hmeasF BGW.Looptrees.measurable_finiteTreeOrLeaf,
    Measure.map_map hmeasF measurable_from_top, Function.comp_def, Function.comp_apply, F,
    Nat.cast_add, Nat.cast_one] using h

private theorem ratio_mul_factor (k : ℕ) (hk : 1 ≤ k) :
    Real.sqrt (1 + (k : ℝ)⁻¹) *
      ((Real.sqrt 2 / 2) * Real.sqrt ((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) =
    (Real.sqrt (2 * (k : ℝ)))⁻¹ := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hkp1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have h1 : (1 : ℝ) + (k : ℝ)⁻¹ = ((k + 1 : ℕ) : ℝ) / (k : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]
    field_simp
  rw [h1, Real.sqrt_div (by positivity)]
  have hsqrt2k : Real.sqrt (2 * (k : ℝ)) = Real.sqrt 2 * Real.sqrt (k : ℝ) :=
    Real.sqrt_mul (by norm_num) _
  rw [hsqrt2k, mul_inv]
  have hsqrtk : Real.sqrt (k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hkpos).ne'
  have hsqrtkp1 : Real.sqrt ((k + 1 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hkp1).ne'
  field_simp
  ring_nf
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num)]

private theorem map_pair_smul (P : ProbabilityMeasure C(unitInterval, ℝ)) (r : ℝ) :
    (P.map (fun x : C(unitInterval, ℝ) => (x, r))).map
      (fun p : C(unitInterval, ℝ) × ℝ => p.2 • p.1) =
    P.map (fun x => r • x) := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_map]
  have hpair : Measurable (fun x : C(unitInterval, ℝ) => (x, r)) :=
    measurable_id.prodMk measurable_const
  rw [Measure.map_map (g := fun p : C(unitInterval, ℝ) × ℝ => p.2 • p.1)
    (by fun_prop) hpair]
  rfl

private theorem map_pair_smul_limit (P : ProbabilityMeasure C(unitInterval, ℝ)) :
    (P.map (fun x : C(unitInterval, ℝ) => (x, (1 : ℝ)))).map
      (fun p : C(unitInterval, ℝ) × ℝ => p.2 • p.1) = P := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map]
  have hpair : Measurable (fun x : C(unitInterval, ℝ) => (x, (1 : ℝ))) :=
    measurable_id.prodMk measurable_const
  rw [Measure.map_map (g := fun p : C(unitInterval, ℝ) × ℝ => p.2 • p.1)
    (by fun_prop) hpair]
  have hfun : ((fun p : C(unitInterval, ℝ) × ℝ => p.2 • p.1) ∘
      (fun x : C(unitInterval, ℝ) => (x, (1 : ℝ)))) = id := by
    funext x; simp
  rw [hfun, Measure.map_id]

private theorem map_P_smul_eq (k : ℕ) (hk : 1 ≤ k) :
    ((uniformLaw (PlaneTreeWithEdges k)).map
        (fun x : PlaneTreeWithEdges k =>
          (((Real.sqrt 2 / 2) * Real.sqrt ((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) •
            x.1.contourFunction))).map
      (fun x : C(unitInterval, ℝ) => Real.sqrt (1 + (k : ℝ)⁻¹) • x) =
    (uniformLaw (PlaneTreeWithEdges k)).map
      (fun x : PlaneTreeWithEdges k => (Real.sqrt (2 * (k : ℝ)))⁻¹ • x.1.contourFunction) := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map (g := fun x : C(unitInterval, ℝ) => Real.sqrt (1 + (k : ℝ)⁻¹) • x)
    (by fun_prop) measurable_from_top]
  have hfun : ((fun x : C(unitInterval, ℝ) => Real.sqrt (1 + (k : ℝ)⁻¹) • x) ∘
      (fun x : PlaneTreeWithEdges k =>
        (((Real.sqrt 2 / 2) * Real.sqrt ((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) •
          x.1.contourFunction))) =
      fun x : PlaneTreeWithEdges k => (Real.sqrt (2 * (k : ℝ)))⁻¹ • x.1.contourFunction := by
    funext x
    rw [Function.comp_apply, smul_smul, ratio_mul_factor k hk]
  rw [hfun]

private theorem tendsto_uniform_contour_aux :
    Tendsto (fun k : ℕ => (uniformLaw (PlaneTreeWithEdges k)).map
      (fun x : PlaneTreeWithEdges k =>
        (Real.sqrt (2 * (k : ℝ)))⁻¹ • x.1.contourFunction))
      atTop (𝓝 BGW.ContinuumTrees.VervaatBridge.law) := by
  obtain ⟨hc, hmem, hvar⟩ := gHalf_moments
  have hmain := BGW.StableTrees.ExactContour.tendsto_exactHeightLibContour_finiteVariance
    hc gHalf_ne_one hmem (tendsto_add_atTop_nat 1) gHalf_admissible
  dsimp only at hmain
  simp only [hvar] at hmain
  have h2 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hmain continuous_snd
  rw [vervaatBridge_diag_snd] at h2
  have h3 : Tendsto (fun k : ℕ =>
      (BGW.StableTrees.DiscreteForest.exactTreeLaw gHalf (k + 1)).map
        (fun τ : BGW.LocallyFinite.Tree =>
          (((Real.sqrt 2 / 2) * Real.sqrt ((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) •
            (BGW.Looptrees.finiteTreeOrLeaf τ).contourFunction)))
      atTop (𝓝 BGW.ContinuumTrees.VervaatBridge.law) := by
    refine h2.congr' ?_
    filter_upwards with k
    simpa only [Nat.cast_add, Nat.cast_one] using exactHeightLibContourLaw_snd k
      (fun n : ℕ => (Real.sqrt 2 / 2) * Real.sqrt (n : ℝ))
  have h4 : Tendsto (fun k : ℕ => (uniformLaw (PlaneTreeWithEdges k)).map
      (fun x : PlaneTreeWithEdges k =>
        ((Real.sqrt 2 / 2) * Real.sqrt ((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) •
          x.1.contourFunction))
      atTop (𝓝 BGW.ContinuumTrees.VervaatBridge.law) := by
    refine h3.congr' ?_
    filter_upwards with k
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map]
    simpa only [Nat.cast_add, Nat.cast_one] using
      exactTreeLaw_map_contour_eq_uniform k
        (fun n : ℕ => (Real.sqrt 2 / 2) * Real.sqrt (n : ℝ))
  let c : ℕ → ℝ := fun k =>
    (Real.sqrt 2 / 2) * Real.sqrt ((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)
  let r : ℕ → ℝ := fun k => Real.sqrt (1 + (k : ℝ)⁻¹)
  let P : ℕ → ProbabilityMeasure C(unitInterval, ℝ) := fun k =>
    (uniformLaw (PlaneTreeWithEdges k)).map (fun x => c k • x.1.contourFunction)
  have h4P : Tendsto P atTop (𝓝 BGW.ContinuumTrees.VervaatBridge.law) := h4
  have hr : Tendsto r atTop (𝓝 1) := by
    have hinv : Tendsto (fun k : ℕ => (k : ℝ)⁻¹) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop
    have h1 : Tendsto (fun k : ℕ => (1 : ℝ) + (k : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hinv
    have hsqrt : Tendsto (fun x : ℝ => Real.sqrt x) (𝓝 (1 : ℝ)) (𝓝 (Real.sqrt 1)) :=
      Real.continuous_sqrt.tendsto 1
    simpa [r, Function.comp_def] using hsqrt.comp h1
  have herr : ∀ ε > 0, Tendsto (fun k : ℕ =>
      (P k : Measure C(unitInterval, ℝ)).real {ω : C(unitInterval, ℝ) | ε < dist (r k) 1})
      atTop (𝓝 0) := by
    intro ε hε
    have hev : ∀ᶠ k in atTop, dist (r k) 1 < ε :=
      hr.eventually (Metric.ball_mem_nhds (1 : ℝ) hε)
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [hev] with k hk
    have hset : {ω : C(unitInterval, ℝ) | ε < dist (r k) 1} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact hk.le
    simp [hset]
  have hslutsky := BGW.Probability.tendsto_map_prodMk_of_tendsto_of_error
    (Ω := fun _ : ℕ => C(unitInterval, ℝ))
    (μ := P)
    (X := fun _ => id)
    (Y := fun k _ => r k)
    (P := BGW.ContinuumTrees.VervaatBridge.law) (c := 1)
    (fun _ => measurable_id) (fun _ => measurable_const)
    (by
      have hid : (fun n : ℕ => (P n).map id) = P := by
        funext n
        apply ProbabilityMeasure.toMeasure_injective
        rw [ProbabilityMeasure.toMeasure_map]
        simp
      rw [hid]
      exact h4P) herr
  have hg : Continuous (fun p : C(unitInterval, ℝ) × ℝ => p.2 • p.1) :=
    continuous_smul.comp (continuous_snd.prodMk continuous_fst)
  have h5 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hslutsky hg
  simp only [map_pair_smul_limit] at h5
  have h5' : Tendsto (fun k : ℕ => (P k).map (fun x : C(unitInterval, ℝ) => r k • x))
      atTop (𝓝 BGW.ContinuumTrees.VervaatBridge.law) := by
    refine h5.congr' ?_
    filter_upwards with k
    exact map_pair_smul (P k) (r k)
  refine h5'.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  simpa only [P, c, r] using map_P_smul_eq k hk

/-- The contour of a uniform plane tree with `n` edges, divided by `√(2 n)`, converges in law to the
standard Brownian excursion, uniformly on `[0, 1]`. -/
theorem tendsto_uniform_contour :
    Tendsto (fun n : ℕ => (uniformLaw (PlaneTreeWithEdges n)).map
        fun t => (√(2 * n))⁻¹ • t.1.contourFunction)
      atTop (𝓝 StandardBrownianExcursion.law) := by
  have h := tendsto_uniform_contour_aux
  rw [← BGW.ContinuumTrees.StandardBrownianExcursion.law_eq_vervaatBridge] at h
  refine h.congr' ?_
  filter_upwards with n
  apply ProbabilityMeasure.toMeasure_injective
  congr 1

end BrownianMap

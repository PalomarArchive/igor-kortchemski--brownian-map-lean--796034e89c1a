/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Geometry.CyclicCost
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
import BGW.ContinuumTrees.CodingScaling
import Mathlib.Topology.Metrizable.Uniformity

/-!
# The chain pseudometric of a labelled tree code

For a coding function `e` and a label function `z`, `dStar e z` is the infimum of the costs of
finite chains of times, where a link is free between two times that code the same vertex of the tree
(`codingDist e s t = 0`), and is otherwise paid at the cyclic label cost. It is the greatest
pseudometric on times below `cyclicCost z` that vanishes on the fibres of the tree (`le_dStar`,
`dStar_le_cyclicCost`, `dStar_eq_zero_of_codingDist`), and it is continuous.
-/

@[expose] public section

open Set BGW.ContinuumTrees.Coding
open scoped unitInterval NNReal

namespace BrownianMap

open scoped Classical in
/-- The cost of one link: free between two times of the same vertex of the tree coded by `e`,
the cyclic label cost otherwise. -/
noncomputable def chainLink (e z : C(I, ℝ)) (s t : I) : ℝ :=
  if codingDist e s t = 0 then 0 else cyclicCost z s t

/-- The infimum of the costs of the finite chains `s, r₁, …, r_k, t`. -/
noncomputable def dStar (e z : C(I, ℝ)) (s t : I) : ℝ :=
  ⨅ l : List I, ((s :: l).zipWith (chainLink e z) (l ++ [t])).sum

theorem chainLink_nonneg (e z : C(I, ℝ)) (s t : I) : 0 ≤ chainLink e z s t := by
  unfold chainLink
  split_ifs
  exacts [le_rfl, cyclicCost_nonneg z s t]

theorem chainLink_le_cyclicCost (e z : C(I, ℝ)) (s t : I) :
    chainLink e z s t ≤ cyclicCost z s t := by
  unfold chainLink
  split_ifs
  exacts [cyclicCost_nonneg z s t, le_rfl]

theorem chainLink_self (e z : C(I, ℝ)) (s : I) : chainLink e z s s = 0 := by simp [chainLink]

theorem chainLink_comm (e z : C(I, ℝ)) (s t : I) : chainLink e z s t = chainLink e z t s := by
  simp only [chainLink, codingDist_comm e s t, cyclicCost_comm z s t]

private noncomputable def linkNN (e z : C(I, ℝ)) (s t : I) : ℝ≥0 :=
  ⟨chainLink e z s t, chainLink_nonneg e z s t⟩

private theorem coe_sum_linkNN (e z : C(I, ℝ)) (t : I) (l : List I) (s : I) :
    ((((s :: l).zipWith (linkNN e z) (l ++ [t])).sum : ℝ≥0) : ℝ) =
      ((s :: l).zipWith (chainLink e z) (l ++ [t])).sum := by
  induction l generalizing s with
  | nil =>
    simp only [List.nil_append, List.zipWith_cons_cons, List.zipWith_nil_left, List.sum_cons,
      List.sum_nil, add_zero]
    rfl
  | cons r l ih =>
    simp only [List.cons_append, List.zipWith_cons_cons, List.sum_cons, NNReal.coe_add] at ih ⊢
    rw [ih r]
    rfl

private noncomputable abbrev chainMetric (e z : C(I, ℝ)) : PseudoMetricSpace I :=
  PseudoMetricSpace.ofPreNNDist (linkNN e z) (fun s => NNReal.eq (chainLink_self e z s))
    fun s t => NNReal.eq (chainLink_comm e z s t)

private theorem dStar_eq_dist (e z : C(I, ℝ)) (s t : I) :
    dStar e z s t = @dist I (chainMetric e z).toDist s t := by
  rw [PseudoMetricSpace.dist_ofPreNNDist, NNReal.coe_iInf]
  exact iInf_congr fun l => (coe_sum_linkNN e z t l s).symm

@[simp] theorem dStar_self (e z : C(I, ℝ)) (s : I) : dStar e z s s = 0 := by
  rw [dStar_eq_dist]
  exact @dist_self I (chainMetric e z) s

theorem dStar_comm (e z : C(I, ℝ)) (s t : I) : dStar e z s t = dStar e z t s := by
  rw [dStar_eq_dist, dStar_eq_dist]
  exact @dist_comm I (chainMetric e z) s t

theorem dStar_triangle (e z : C(I, ℝ)) (s t u : I) :
    dStar e z s u ≤ dStar e z s t + dStar e z t u := by
  rw [dStar_eq_dist, dStar_eq_dist, dStar_eq_dist]
  exact @dist_triangle I (chainMetric e z) s t u

theorem dStar_nonneg (e z : C(I, ℝ)) (s t : I) : 0 ≤ dStar e z s t := by
  rw [dStar_eq_dist]
  exact @dist_nonneg I (chainMetric e z) s t

theorem dStar_le_chainLink (e z : C(I, ℝ)) (s t : I) : dStar e z s t ≤ chainLink e z s t := by
  rw [dStar_eq_dist]
  exact PseudoMetricSpace.dist_ofPreNNDist_le _ _ _ s t

/-- The chain pseudometric is below the cyclic label cost. -/
theorem dStar_le_cyclicCost (e z : C(I, ℝ)) (s t : I) : dStar e z s t ≤ cyclicCost z s t :=
  (dStar_le_chainLink e z s t).trans (chainLink_le_cyclicCost e z s t)

/-- The chain pseudometric vanishes on the fibres of the tree. -/
theorem dStar_eq_zero_of_codingDist {e : C(I, ℝ)} {s t : I}
    (h : codingDist e s t = 0) (z : C(I, ℝ)) :
    dStar e z s t = 0 :=
  ((dStar_le_chainLink e z s t).trans (by simp [chainLink, h])).antisymm (dStar_nonneg e z s t)

/-- The chain pseudometric is the greatest function satisfying the triangle inequality that is below
the cyclic label cost and nonpositive on the fibres of the tree. -/
theorem le_dStar {e z : C(I, ℝ)} {ρ : I → I → ℝ} (htri : ∀ s t u, ρ s u ≤ ρ s t + ρ t u)
    (hcost : ∀ s t, ρ s t ≤ cyclicCost z s t) (hfibre : ∀ s t, codingDist e s t = 0 → ρ s t ≤ 0)
    (s t : I) : ρ s t ≤ dStar e z s t := by
  have hlink : ∀ s t, ρ s t ≤ chainLink e z s t := fun s t => by
    unfold chainLink
    split_ifs with h
    exacts [hfibre s t h, hcost s t]
  refine le_ciInf fun l => ?_
  induction l generalizing s with
  | nil => simpa using hlink s t
  | cons r l ih =>
    simp only [List.cons_append, List.zipWith_cons_cons, List.sum_cons]
    exact (htri s r t).trans (add_le_add (hlink s r) (ih r))

/-- If the labels are constant on the fibres of the tree, they are Lipschitz for `dStar`. -/
theorem abs_sub_le_dStar {e z : C(I, ℝ)} (h : ∀ s t, codingDist e s t = 0 → z s = z t) (s t : I) :
    |z s - z t| ≤ dStar e z s t :=
  le_dStar (ρ := fun s t => |z s - z t|) (fun s t u => abs_sub_le (z s) (z t) (z u))
    (abs_sub_le_cyclicCost z) (fun s t hst => by simp [h s t hst]) s t

/-- The radial identity: distances to a time `m` of minimal label are the labels above the
minimum. -/
theorem dStar_eq_sub_of_isMin {e z : C(I, ℝ)} (h : ∀ s t, codingDist e s t = 0 → z s = z t)
    {m : I} (hm : ∀ r, z m ≤ z r) (t : I) : dStar e z m t = z t - z m :=
  ((dStar_le_cyclicCost e z m t).trans (cyclicCost_eq_sub_of_isMin hm t).le).antisymm <| by
    simpa [abs_sub_comm (z m), abs_of_nonneg (sub_nonneg.2 (hm t))] using abs_sub_le_dStar h m t

/-- The chain pseudometric is continuous for the usual topology of the time interval. -/
theorem continuous_dStar (e z : C(I, ℝ)) : Continuous fun p : I × I => dStar e z p.1 p.2 := by
  rw [Metric.continuous_iff']
  rintro ⟨s, t⟩ ε hε
  have h : Continuous fun p : I × I => cyclicCost z s p.1 + cyclicCost z t p.2 :=
    ((continuous_cyclicCost z).comp (continuous_const.prodMk continuous_fst)).add
      ((continuous_cyclicCost z).comp (continuous_const.prodMk continuous_snd))
  filter_upwards [(h.tendsto (s, t)).eventually (gt_mem_nhds (by simpa using hε))] with ⟨s', t'⟩ hp
  rw [Real.dist_eq, abs_lt]
  dsimp only at hp ⊢
  have h₁ := dStar_le_cyclicCost e z s s'
  have h₂ := dStar_le_cyclicCost e z t t'
  have h₃ := dStar_triangle e z s s' t
  have h₄ := dStar_triangle e z s' t' t
  have h₅ := dStar_triangle e z s' s t'
  have h₆ := dStar_triangle e z s t t'
  have h₇ := dStar_comm e z s s'
  have h₈ := dStar_comm e z t t'
  constructor <;> linarith

private theorem mul_dStar_le (e z : C(I, ℝ)) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (s t : I) :
    b * dStar e z s t ≤ dStar (a • e) (b • z) s t := by
  refine le_dStar (ρ := fun s t => b * dStar e z s t) (fun s t u => ?_) (fun s t => ?_)
    (fun s t h => ?_) s t
  · rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (dStar_triangle e z s t u) hb
  · rw [cyclicCost_smul z hb]
    exact mul_le_mul_of_nonneg_left (dStar_le_cyclicCost e z s t) hb
  · rw [codingDist_smul e a ha.le, mul_eq_zero, or_iff_right ha.ne'] at h
    rw [dStar_eq_zero_of_codingDist h, mul_zero]

/-- The chain pseudometric does not depend on the scale of the coding function, and is homogeneous
in the labels. -/
theorem dStar_smul (e z : C(I, ℝ)) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (s t : I) :
    dStar (a • e) (b • z) s t = b * dStar e z s t := by
  refine le_antisymm ?_ (mul_dStar_le e z ha hb s t)
  rcases hb.eq_or_lt with rfl | hb'
  · exact (dStar_le_cyclicCost _ _ s t).trans_eq
      (by rw [cyclicCost_smul z le_rfl, zero_mul, zero_mul])
  · have h := mul_dStar_le (a • e) (b • z) (inv_pos.2 ha) (inv_nonneg.2 hb) s t
    rwa [inv_smul_smul₀ ha.ne', inv_smul_smul₀ hb'.ne', inv_mul_le_iff₀ hb'] at h

end BrownianMap

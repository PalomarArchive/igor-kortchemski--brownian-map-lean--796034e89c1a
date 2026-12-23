/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Snake.Mirror

/-!
# The rerooted code as a continuous map

We define the set `codeBase` of nonnegative continuous codes vanishing at both ends of the
interval, a continuous retraction `retractCode` onto it, and the rerooting map `rerootCode` in
the time `u`. On `codeBase`, it gives the distances to the point visited at the time `u` and the
labels relative to this point, read along the contour from the time `u`. We prove its continuity,
its exact action on the rescaled code of a finite tree rerooted along its contour, and that limits
of rescaled codes give full measure to `codeBase`.
-/

@[expose] public section

open MeasureTheory Filter Topology BGW BGW.ContinuumTrees.Coding
open scoped unitInterval

namespace BrownianMap

/-- The pairs `(e, z)` of continuous functions that vanish at both ends of the interval, with `e`
nonnegative. -/
def codeBase : Set (C(I, ℝ) × C(I, ℝ)) :=
  {p | (∀ s, 0 ≤ p.1 s) ∧ p.1 0 = 0 ∧ p.1 1 = 0 ∧ p.2 0 = 0 ∧ p.2 1 = 0}

private lemma isClosed_nonneg_continuousMap :
    IsClosed {e : C(I, ℝ) | ∀ s, 0 ≤ e s} := by
  rw [← closure_subset_iff_isClosed]
  intro e he s
  by_contra hneg
  have hneg' : e s < 0 := lt_of_not_ge hneg
  obtain ⟨f, hf, hdist⟩ := Metric.mem_closure_iff.mp he ((-e s) / 2) (by linarith)
  have hle := ContinuousMap.dist_apply_le_dist (f := f) (g := e) s
  rw [Real.dist_eq] at hle
  rw [dist_comm] at hdist
  have hf0 : 0 ≤ f s := hf s
  have hup := (abs_le.mp hle).2
  linarith

/-- The set of base codes is closed. -/
theorem isClosed_codeBase : IsClosed codeBase := by
  have h1 : IsClosed {p : C(I, ℝ) × C(I, ℝ) | ∀ s, 0 ≤ p.1 s} :=
    isClosed_nonneg_continuousMap.preimage continuous_fst
  have h2 : IsClosed {p : C(I, ℝ) × C(I, ℝ) | p.1 0 = 0} :=
    isClosed_eq ((continuous_eval_const 0).comp continuous_fst) continuous_const
  have h3 : IsClosed {p : C(I, ℝ) × C(I, ℝ) | p.1 1 = 0} :=
    isClosed_eq ((continuous_eval_const 1).comp continuous_fst) continuous_const
  have h4 : IsClosed {p : C(I, ℝ) × C(I, ℝ) | p.2 0 = 0} :=
    isClosed_eq ((continuous_eval_const 0).comp continuous_snd) continuous_const
  have h5 : IsClosed {p : C(I, ℝ) × C(I, ℝ) | p.2 1 = 0} :=
    isClosed_eq ((continuous_eval_const 1).comp continuous_snd) continuous_const
  have h := h1.inter (h2.inter (h3.inter (h4.inter h5)))
  convert h using 1
  ext p
  simp [codeBase]

private lemma getD_contourLabels_last_zero (T : IncrementTree) (x : ℤ) :
    (T.contourLabels x).getD (2 * T.numNodes) 0 = x := by
  induction T generalizing x with
  | nil => simp [IncrementTree.contourLabels]
  | node ε t s iht ihs =>
    change (x :: (IncrementTree.contourLabels t (x + ε) ++
      IncrementTree.contourLabels s x)).getD
        (2 * (t.numNodes + s.numNodes + 1)) 0 = x
    have hN : 2 * (t.numNodes + s.numNodes + 1) =
        (2 * (t.numNodes + s.numNodes + 1) - 1) + 1 := by omega
    rw [hN, List.getD_cons_succ]
    have hlenA : (IncrementTree.contourLabels t (x + ε)).length = 2 * t.numNodes + 1 :=
      IncrementTree.length_contourLabels t (x + ε)
    have hle : (IncrementTree.contourLabels t (x + ε)).length ≤
        2 * (t.numNodes + s.numNodes + 1) - 1 := by
      rw [hlenA]; omega
    rw [List.getD_append_right _ _ _ _ hle]
    have hidx2 : 2 * (t.numNodes + s.numNodes + 1) - 1 -
        (IncrementTree.contourLabels t (x + ε)).length = 2 * s.numNodes := by
      rw [hlenA]; omega
    rw [hidx2]
    exact ihs x

/-- The rescaled code of a tree vanishes at both ends of the interval. -/
theorem IncrementTreeWithEdges.scaledCode_mem_codeBase {n : ℕ}
    (T : IncrementTreeWithEdges n) : T.scaledCode ∈ codeBase := by
  refine ⟨T.scaledContour_nonneg, ?_, ?_, ?_, ?_⟩
  · change T.scaledContour 0 = 0
    unfold IncrementTreeWithEdges.scaledContour
    rw [ContinuousMap.smul_apply, BGW.PlaneTree.contourFunction_zero, smul_zero]
  · change T.scaledContour 1 = 0
    unfold IncrementTreeWithEdges.scaledContour
    rw [ContinuousMap.smul_apply, BGW.PlaneTree.contourFunction_one, smul_zero]
  · change T.scaledLabels 0 = 0
    have hs : ((2 * n : ℕ) : ℝ) * ((0 : I) : ℝ) = ((0 : ℕ) : ℝ) := by norm_num
    rw [IncrementTreeWithEdges.scaledLabels_apply_of_eq T (i := 0) (by omega) hs]
    have hroot : (T.1.contourLabels 0).getD 0 0 = 0 := by
      cases T.1 <;> simp [IncrementTree.contourLabels]
    rw [hroot]
    simp
  · change T.scaledLabels 1 = 0
    have hs : ((2 * n : ℕ) : ℝ) * ((1 : I) : ℝ) = ((2 * n : ℕ) : ℝ) := by norm_num
    rw [IncrementTreeWithEdges.scaledLabels_apply_of_eq T (i := 2 * n) le_rfl hs]
    have hnum : 2 * n = 2 * T.1.numNodes := by rw [T.2]
    rw [hnum, getD_contourLabels_last_zero T.1 0]
    simp

/-- A continuous retraction of the pairs of continuous functions onto `codeBase`. -/
noncomputable def retractCode (p : C(I, ℝ) × C(I, ℝ)) : C(I, ℝ) × C(I, ℝ) :=
  (⟨fun s => |p.1 s - (1 - (s : ℝ)) * p.1 0 - (s : ℝ) * p.1 1|, by fun_prop⟩,
   ⟨fun s => p.2 s - (1 - (s : ℝ)) * p.2 0 - (s : ℝ) * p.2 1, by fun_prop⟩)

/-- The retraction depends continuously on the code. -/
theorem continuous_retractCode : Continuous retractCode := by
  unfold retractCode
  apply Continuous.prodMk
  · apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun x : (C(I, ℝ) × C(I, ℝ)) × I =>
      |x.1.1 x.2 - (1 - (x.2 : ℝ)) * x.1.1 0 - (x.2 : ℝ) * x.1.1 1|)
    have h1 : Continuous (fun x : (C(I, ℝ) × C(I, ℝ)) × I => x.1.1 x.2) :=
      continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
    have h0 : Continuous (fun x : (C(I, ℝ) × C(I, ℝ)) × I => x.1.1 0) :=
      (continuous_eval_const 0).comp (continuous_fst.comp continuous_fst)
    have h2 : Continuous (fun x : (C(I, ℝ) × C(I, ℝ)) × I => x.1.1 1) :=
      (continuous_eval_const 1).comp (continuous_fst.comp continuous_fst)
    have hs : Continuous (fun x : (C(I, ℝ) × C(I, ℝ)) × I => (x.2 : ℝ)) :=
      continuous_subtype_val.comp continuous_snd
    fun_prop
  · apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun x : (C(I, ℝ) × C(I, ℝ)) × I =>
      x.1.2 x.2 - (1 - (x.2 : ℝ)) * x.1.2 0 - (x.2 : ℝ) * x.1.2 1)
    have h1 : Continuous (fun x : (C(I, ℝ) × C(I, ℝ)) × I => x.1.2 x.2) :=
      continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
    have h0 : Continuous (fun x : (C(I, ℝ) × C(I, ℝ)) × I => x.1.2 0) :=
      (continuous_eval_const 0).comp (continuous_snd.comp continuous_fst)
    have h2 : Continuous (fun x : (C(I, ℝ) × C(I, ℝ)) × I => x.1.2 1) :=
      (continuous_eval_const 1).comp (continuous_snd.comp continuous_fst)
    have hs : Continuous (fun x : (C(I, ℝ) × C(I, ℝ)) × I => (x.2 : ℝ)) :=
      continuous_subtype_val.comp continuous_snd
    fun_prop

/-- The retraction maps into `codeBase`. -/
theorem retractCode_mem (p : C(I, ℝ) × C(I, ℝ)) : retractCode p ∈ codeBase := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro s; exact abs_nonneg _
  · simp [retractCode]
  · simp [retractCode]
  · simp [retractCode]
  · simp [retractCode]

/-- The retraction fixes `codeBase`. -/
theorem retractCode_eq_self {p : C(I, ℝ) × C(I, ℝ)} (hp : p ∈ codeBase) : retractCode p = p := by
  rcases hp with ⟨hnn, h0, h1, hz0, hz1⟩
  apply Prod.ext
  · ext s
    change |p.1 s - (1 - (s : ℝ)) * p.1 0 - (s : ℝ) * p.1 1| = p.1 s
    rw [h0, h1]
    simp [abs_of_nonneg (hnn s)]
  · ext s
    change p.2 s - (1 - (s : ℝ)) * p.2 0 - (s : ℝ) * p.2 1 = p.2 s
    rw [hz0, hz1]
    ring

private lemma abs_codingDist_sub_le (g g' : C(I, ℝ)) (u v : I) :
    |codingDist g u v - codingDist g' u v| ≤ 4 * dist g g' := by
  have hu := ContinuousMap.dist_apply_le_dist (f := g) (g := g') u
  have hv := ContinuousMap.dist_apply_le_dist (f := g) (g := g') v
  have hm : |intervalMin g u v - intervalMin g' u v| ≤ dist g g' := by
    obtain ⟨r, hr, h⟩ := exists_intervalMin g' u v
    have h1 : intervalMin g u v ≤ intervalMin g' u v + dist g g' := by
      have ha := intervalMin_le g u v hr
      have hd := ContinuousMap.dist_apply_le_dist (f := g) (g := g') r
      rw [Real.dist_eq] at hd
      have hup := (abs_le.mp hd).2
      rw [h]
      linarith
    have h2 : intervalMin g' u v ≤ intervalMin g u v + dist g g' := by
      obtain ⟨r', hr', h'⟩ := exists_intervalMin g u v
      have ha := intervalMin_le g' u v hr'
      have hd := ContinuousMap.dist_apply_le_dist (f := g') (g := g) r'
      rw [Real.dist_eq, dist_comm] at hd
      have hup := (abs_le.mp hd).2
      rw [h']
      linarith
    rw [abs_le]
    constructor <;> linarith
  rw [Real.dist_eq] at hu hv
  have htri : |(g u - g' u) + (g v - g' v) - 2 * (intervalMin g u v - intervalMin g' u v)| ≤
      |g u - g' u| + |g v - g' v| + 2 * |intervalMin g u v - intervalMin g' u v| := by
    calc
      |(g u - g' u) + (g v - g' v) - 2 * (intervalMin g u v - intervalMin g' u v)|
          = |((g u - g' u) + (g v - g' v)) +
              (-(2 * (intervalMin g u v - intervalMin g' u v)))| := by ring_nf
      _ ≤ |(g u - g' u) + (g v - g' v)| +
            |-(2 * (intervalMin g u v - intervalMin g' u v))| := abs_add_le _ _
      _ = |(g u - g' u) + (g v - g' v)| +
            2 * |intervalMin g u v - intervalMin g' u v| := by
            rw [abs_neg, abs_mul, abs_two]
      _ ≤ |g u - g' u| + |g v - g' v| + 2 * |intervalMin g u v - intervalMin g' u v| := by
            have h := abs_add_le (g u - g' u) (g v - g' v)
            linarith
  have h2m : 2 * |intervalMin g u v - intervalMin g' u v| ≤ 2 * dist g g' := by
    exact mul_le_mul_of_nonneg_left hm (by norm_num)
  have hrewrite : (g u + g v - 2 * intervalMin g u v) -
      (g' u + g' v - 2 * intervalMin g' u v) =
      (g u - g' u) + (g v - g' v) - 2 * (intervalMin g u v - intervalMin g' u v) := by ring
  rw [codingDist, codingDist, hrewrite]
  calc |(g u - g' u) + (g v - g' v) - 2 * (intervalMin g u v - intervalMin g' u v)|
      ≤ |g u - g' u| + |g v - g' v| + 2 * |intervalMin g u v - intervalMin g' u v| := htri
    _ ≤ 4 * dist g g' := by linarith

private lemma codingDist_abs_sub_le_code (p q : C(I, ℝ) × C(I, ℝ)) (u v : I) :
    |codingDist p.1 u v - codingDist q.1 u v| ≤ 4 * dist p q := by
  have hle : dist p.1 q.1 ≤ dist p q := by
    rw [Prod.dist_eq]
    exact le_max_left _ _
  exact (abs_codingDist_sub_le p.1 q.1 u v).trans
    (mul_le_mul_of_nonneg_left hle (by norm_num))

private lemma continuous_codingDist_joint :
    Continuous (fun x : (I × (C(I, ℝ) × C(I, ℝ))) × I =>
      codingDist x.1.2.1 x.1.1 x.2) := by
  let F : (I × I) × (C(I, ℝ) × C(I, ℝ)) → ℝ :=
    fun p => codingDist p.2.1 p.1.1 p.1.2
  have hF : Continuous F := by
    refine continuous_prod_of_continuous_lipschitzWith' F 4 ?_ ?_
    · intro a
      refine LipschitzWith.of_dist_le_mul fun q q' => ?_
      rw [Real.dist_eq]
      exact codingDist_abs_sub_le_code q q' a.1 a.2
    · intro q
      exact continuous_codingDist q.1
  let g : (I × (C(I, ℝ) × C(I, ℝ))) × I → (I × I) × (C(I, ℝ) × C(I, ℝ)) :=
    fun x => ((x.1.1, x.2), x.1.2)
  have hg : Continuous g := by
    refine Continuous.prodMk ?_ ?_
    · exact (continuous_fst.comp continuous_fst).prodMk continuous_snd
    · exact continuous_snd.comp continuous_fst
  exact hF.comp hg

private lemma codingDist_zero_one_of_mem {p : C(I, ℝ) × C(I, ℝ)} (hp : p ∈ codeBase) (u : I) :
    codingDist p.1 u 0 = codingDist p.1 u 1 := by
  rcases hp with ⟨hnn, h0, h1, -, -⟩
  have hmin : intervalMin p.1 0 1 = 0 := by
    apply le_antisymm
    · calc intervalMin p.1 0 1 ≤ p.1 0 := intervalMin_le_left p.1 0 1
        _ = 0 := h0
    · apply le_intervalMin
      intro r _
      exact hnn r
  have h01 : codingDist p.1 0 1 = 0 := by simp [codingDist, h0, h1, hmin]
  have h10 : codingDist p.1 1 0 = 0 := by rw [codingDist_comm, h01]
  have hA := codingDist_triangle p.1 u 1 0
  have hB := codingDist_triangle p.1 u 0 1
  rw [h10, add_zero] at hA
  rw [h01, add_zero] at hB
  exact le_antisymm hA hB

private lemma continuous_comp_circularShift {β : Type*} [TopologicalSpace β]
    (f : β → C(I, ℝ)) (u : β → I)
    (hf : Continuous f) (hu : Continuous u)
    (hper : ∀ b, f b 0 = f b 1) :
    Continuous (fun x : β × I => f x.1 (circularShift (u x.1) x.2)) := by
  let H : β × I → ℝ → ℝ := fun x t => f x.1 (Set.projIcc (0 : ℝ) 1 zero_le_one t)
  have hHcont : Continuous (Function.uncurry H) := by
    have hpair : Continuous (fun z : (β × I) × ℝ =>
        (f z.1.1, Set.projIcc (0 : ℝ) 1 zero_le_one z.2)) :=
      (hf.comp (continuous_fst.comp continuous_fst)).prodMk (continuous_projIcc.comp continuous_snd)
    exact continuous_eval.comp hpair
  have hperH : ∀ x : β × I, H x 0 = H x 1 := by
    intro x
    simp only [H]
    have hp0 : Set.projIcc (0 : ℝ) 1 zero_le_one 0 = (0 : I) := by
      apply Subtype.ext
      simp
    have hp1 : Set.projIcc (0 : ℝ) 1 zero_le_one 1 = (1 : I) := by
      apply Subtype.ext
      simp
    rw [hp0, hp1]
    exact hper x.1
  have hsum : Continuous (fun x : β × I => (u x.1 : ℝ) + (x.2 : ℝ)) :=
    (continuous_subtype_val.comp (hu.comp continuous_fst)).add
      (continuous_subtype_val.comp continuous_snd)
  have hcomp := hHcont.continuousOn.mono (Set.subset_univ _) |>.comp_fract hsum hperH
  refine hcomp.congr fun x => ?_
  simp only [H, circularShift]
  rw [Set.projIcc_of_mem zero_le_one (unitInterval.fract_mem _)]

private lemma continuous_circularShift_comp (f : C(I, ℝ)) (u : I) (hper : f 0 = f 1) :
    Continuous (fun s : I => f (circularShift u s)) := by
  let H : ℝ → ℝ := fun t => f (Set.projIcc (0 : ℝ) 1 zero_le_one t)
  have hH : Continuous H := f.continuous.comp continuous_projIcc
  have hperH : H 0 = H 1 := by
    simp only [H]
    have hp0 : Set.projIcc (0 : ℝ) 1 zero_le_one 0 = (0 : I) := by
      apply Subtype.ext; simp
    have hp1 : Set.projIcc (0 : ℝ) 1 zero_le_one 1 = (1 : I) := by
      apply Subtype.ext; simp
    rw [hp0, hp1, hper]
  have hcomp := hH.continuousOn.comp_fract'' hperH
  have hsum : Continuous (fun s : I => (u : ℝ) + (s : ℝ)) :=
    continuous_const.add continuous_subtype_val
  have hcomp' := hcomp.comp hsum
  refine hcomp'.congr fun s => ?_
  simp only [Function.comp_apply, H, circularShift]
  rw [Set.projIcc_of_mem zero_le_one (unitInterval.fract_mem _)]

/-- **The code rerooted at the time `u`**: the distances to the point visited at the time `u` and
the labels relative to this point, read along the contour from the time `u`.
Outside `codeBase` it is the rerooted code of the retraction. -/
noncomputable def rerootCode (u : I) (p : C(I, ℝ) × C(I, ℝ)) :
    C(I, ℝ) × C(I, ℝ) :=
  (⟨fun s => codingDist (retractCode p).1 u (circularShift u s), by
      have hp := retractCode_mem p
      refine continuous_circularShift_comp
        (⟨fun v => codingDist (retractCode p).1 u v,
          (continuous_codingDist (retractCode p).1).comp
            (continuous_const.prodMk continuous_id)⟩ : C(I, ℝ)) u ?_
      exact codingDist_zero_one_of_mem hp u⟩,
   ⟨fun s => (retractCode p).2 (circularShift u s) - (retractCode p).2 u, by
      have hp := retractCode_mem p
      have hper : (retractCode p).2 0 = (retractCode p).2 1 :=
        hp.2.2.2.1.trans hp.2.2.2.2.symm
      exact (continuous_circularShift_comp (retractCode p).2 u hper).sub continuous_const⟩)

/-- On `codeBase`, the first function of `rerootCode` is the coding distance to the time `u`. -/
theorem rerootCode_fst_apply {p : C(I, ℝ) × C(I, ℝ)} (hp : p ∈ codeBase) (u s : I) :
    (rerootCode u p).1 s = codingDist p.1 u (circularShift u s) := by
  change codingDist (retractCode p).1 u (circularShift u s) =
    codingDist p.1 u (circularShift u s)
  rw [retractCode_eq_self hp]

/-- On `codeBase`, the second function of `rerootCode` is the label difference. -/
theorem rerootCode_snd_apply {p : C(I, ℝ) × C(I, ℝ)} (hp : p ∈ codeBase) (u s : I) :
    (rerootCode u p).2 s = p.2 (circularShift u s) - p.2 u := by
  change (retractCode p).2 (circularShift u s) - (retractCode p).2 u =
    p.2 (circularShift u s) - p.2 u
  rw [retractCode_eq_self hp]

private lemma continuous_rerootContourMap :
    Continuous (fun x : I × (C(I, ℝ) × C(I, ℝ)) => (rerootCode x.1 x.2).1) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have hf : Continuous (fun b : I × (C(I, ℝ) × C(I, ℝ)) =>
      (⟨fun v => codingDist (retractCode b.2).1 b.1 v,
        (continuous_codingDist (retractCode b.2).1).comp
          (continuous_const.prodMk continuous_id)⟩ : C(I, ℝ))) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun y : (I × (C(I, ℝ) × C(I, ℝ))) × I =>
      codingDist (retractCode y.1.2).1 y.1.1 y.2)
    have h1 : Continuous (fun y : (I × (C(I, ℝ) × C(I, ℝ))) × I =>
        ((y.1.1, retractCode y.1.2), y.2)) := by
      refine Continuous.prodMk ?_ continuous_snd
      refine Continuous.prodMk (continuous_fst.comp continuous_fst) ?_
      exact continuous_retractCode.comp (continuous_snd.comp continuous_fst)
    exact continuous_codingDist_joint.comp h1
  exact continuous_comp_circularShift (β := I × (C(I, ℝ) × C(I, ℝ)))
    (f := fun b : I × (C(I, ℝ) × C(I, ℝ)) =>
      (⟨fun v => codingDist (retractCode b.2).1 b.1 v,
        (continuous_codingDist (retractCode b.2).1).comp
          (continuous_const.prodMk continuous_id)⟩ : C(I, ℝ)))
    (u := fun b => b.1) hf continuous_fst
    (fun b => codingDist_zero_one_of_mem (retractCode_mem b.2) b.1)

private lemma continuous_rerootLabelMap :
    Continuous (fun x : I × (C(I, ℝ) × C(I, ℝ)) => (rerootCode x.1 x.2).2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun y : (I × (C(I, ℝ) × C(I, ℝ))) × I =>
    (retractCode y.1.2).2 (circularShift y.1.1 y.2) - (retractCode y.1.2).2 y.1.1)
  have hper : ∀ b : I × (C(I, ℝ) × C(I, ℝ)), (retractCode b.2).2 0 = (retractCode b.2).2 1 :=
    fun b => (retractCode_mem b.2).2.2.2.1.trans (retractCode_mem b.2).2.2.2.2.symm
  have hcirc : Continuous (fun y : (I × (C(I, ℝ) × C(I, ℝ))) × I =>
      (retractCode y.1.2).2 (circularShift y.1.1 y.2)) := by
    have hf : Continuous (fun b : I × (C(I, ℝ) × C(I, ℝ)) => (retractCode b.2).2) :=
      continuous_snd.comp (continuous_retractCode.comp continuous_snd)
    exact continuous_comp_circularShift (β := I × (C(I, ℝ) × C(I, ℝ)))
      (f := fun b => (retractCode b.2).2) (u := fun b => b.1) hf continuous_fst hper
  have hzu : Continuous (fun y : (I × (C(I, ℝ) × C(I, ℝ))) × I =>
      (retractCode y.1.2).2 y.1.1) := by
    have h1 : Continuous (fun y : (I × (C(I, ℝ) × C(I, ℝ))) × I => (retractCode y.1.2).2) := by
      apply continuous_snd.comp
      apply continuous_retractCode.comp
      exact continuous_snd.comp continuous_fst
    have h2 : Continuous (fun y : (I × (C(I, ℝ) × C(I, ℝ))) × I => y.1.1) :=
      continuous_fst.comp continuous_fst
    exact continuous_eval.comp (h1.prodMk h2)
  exact hcirc.sub hzu

/-- The rerooted code depends continuously on the time and on the code. -/
theorem continuous_rerootCode :
    Continuous fun x : I × C(I, ℝ) × C(I, ℝ) => rerootCode x.1 x.2 := by
  exact continuous_rerootContourMap.prodMk continuous_rerootLabelMap

private lemma scaledCodeLaw_map_retract (n : ℕ) :
    (scaledCodeLaw n).map retractCode = scaledCodeLaw n := by
  rw [scaledCodeLaw]
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map continuous_retractCode.measurable Measurable.of_discrete]
  have hfun : retractCode ∘ (IncrementTreeWithEdges.scaledCode (n := n)) =
      (IncrementTreeWithEdges.scaledCode (n := n)) := by
    funext T
    exact retractCode_eq_self (IncrementTreeWithEdges.scaledCode_mem_codeBase T)
  rw [hfun]

private lemma IsScaledCodeLimit.map_retract {μ : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))}
    (hμ : IsScaledCodeLimit μ) : μ.map retractCode = μ := by
  obtain ⟨φ, _, hlim⟩ := hμ
  have hlimR : Tendsto (fun k => (scaledCodeLaw (φ k)).map retractCode) atTop
      (𝓝 (μ.map retractCode)) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim continuous_retractCode
  have hsame : (fun k => (scaledCodeLaw (φ k)).map retractCode) =
      fun k => scaledCodeLaw (φ k) := by
    funext k
    exact scaledCodeLaw_map_retract (φ k)
  rw [hsame] at hlimR
  exact tendsto_nhds_unique hlimR hlim

private lemma IsScaledCodeLimit.measure_codeBase
    {μ : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))} (hμ : IsScaledCodeLimit μ) :
    (μ : Measure (C(I, ℝ) × C(I, ℝ))) codeBase = 1 := by
  have hR := hμ.map_retract
  have hmeas : MeasurableSet codeBase := isClosed_codeBase.measurableSet
  have hpre : retractCode ⁻¹' codeBase = Set.univ := by
    ext p
    simp only [Set.mem_preimage, Set.mem_univ, iff_true]
    exact retractCode_mem p
  have hRval : ((μ.map retractCode : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))) :
      Measure (C(I, ℝ) × C(I, ℝ))) codeBase = 1 := by
    rw [ProbabilityMeasure.toMeasure_map,
      Measure.map_apply continuous_retractCode.measurable hmeas, hpre, measure_univ]
  have hEq := congrArg (fun ν : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ)) =>
    (ν : Measure (C(I, ℝ) × C(I, ℝ))) codeBase) hR
  rw [hRval] at hEq
  exact hEq.symm

/-- Limits of rescaled codes give full measure to `codeBase`. -/
theorem IsScaledCodeLimit.ae_mem_codeBase
    {μ : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))} (hμ : IsScaledCodeLimit μ) :
    ∀ᵐ p ∂(μ : Measure (C(I, ℝ) × C(I, ℝ))), p ∈ codeBase := by
  rw [ae_iff]
  have hmeas : MeasurableSet codeBase := isClosed_codeBase.measurableSet
  have h1 := hμ.measure_codeBase
  have hfin : (μ : Measure (C(I, ℝ) × C(I, ℝ))) codeBase ≠ ⊤ := measure_ne_top _ _
  have hcompl := measure_compl hmeas hfin
  have huniv : (μ : Measure (C(I, ℝ) × C(I, ℝ))) Set.univ = 1 := by simp
  rw [huniv, h1, tsub_self] at hcompl
  change (μ : Measure (C(I, ℝ) × C(I, ℝ))) codeBaseᶜ = 0
  exact hcompl

private noncomputable def gridTime (n : ℕ) (hn : 1 ≤ n) (i : ℕ) (hi : i ≤ 2 * n) : I :=
  ⟨(i : ℝ) / ((2 * n : ℕ) : ℝ), by
    constructor
    · exact div_nonneg (Nat.cast_nonneg i) (by positivity)
    · rw [div_le_one (by positivity)]
      exact_mod_cast hi⟩

private lemma mul_gridTime (n : ℕ) (hn : 1 ≤ n) (i : ℕ) (hi : i ≤ 2 * n) :
    ((2 * n : ℕ) : ℝ) * (gridTime n hn i hi : ℝ) = i := by
  unfold gridTime
  have h : ((2 * n : ℕ) : ℝ) ≠ 0 := by positivity
  rw [mul_div_cancel₀ _ h]

private lemma gridTime_mono {n : ℕ} (hn : 1 ≤ n) {i j : ℕ} (hi : i ≤ 2 * n) (hj : j ≤ 2 * n)
    (hij : i ≤ j) : gridTime n hn i hi ≤ gridTime n hn j hj := by
  change (i : ℝ) / ((2 * n : ℕ) : ℝ) ≤ (j : ℝ) / ((2 * n : ℕ) : ℝ)
  exact div_le_div_of_nonneg_right (by exact_mod_cast hij) (Nat.cast_nonneg _)

private lemma circularShift_gridTime (n : ℕ) (hn : 1 ≤ n) (k : ℕ) (hk : k ≤ 2 * n)
    (j : ℕ) (hj : j ≤ 2 * n) :
    circularShift (gridTime n hn k hk) (gridTime n hn j hj) =
      gridTime n hn ((k + j) % (2 * n))
        (Nat.le_of_lt (Nat.mod_lt _ (by omega))) := by
  apply Subtype.ext
  change Int.fract ((gridTime n hn k hk : ℝ) + (gridTime n hn j hj : ℝ)) =
    ((k + j) % (2 * n) : ℕ) / ((2 * n : ℕ) : ℝ)
  simp only [gridTime]
  rw [← add_div, ← Nat.cast_add]
  exact Int.fract_div_natCast_eq_div_natCast_mod

private lemma scaledContour_cell {n : ℕ} (hn : 1 ≤ n) (T : IncrementTreeWithEdges n)
    {i : ℕ} (hi : i < 2 * n) {s : I}
    (hlo : gridTime n hn i (le_of_lt hi) ≤ s)
    (hhi : s ≤ gridTime n hn (i + 1) (by omega)) :
    T.scaledContour s =
      (1 - (((2 * n : ℕ) : ℝ) * (s : ℝ) - i)) *
          T.scaledContour (gridTime n hn i (le_of_lt hi)) +
        (((2 * n : ℕ) : ℝ) * (s : ℝ) - i) *
          T.scaledContour (gridTime n hn (i + 1) (by omega)) := by
  have hlen : T.1.plane.contour.length - 1 = 2 * n := by
    have h1 := BGW.PlaneTree.length_contour_add_one T.1.plane
    have hsize := IncrementTree.size_plane T.1
    rw [T.2] at hsize
    omega
  have hi0 : i < T.1.plane.contour.length := by omega
  have hi_len : i + 1 < T.1.plane.contour.length := by omega
  have hlo' : (i : ℝ) ≤ ((T.1.plane.contour.length - 1 : ℕ) : ℝ) * (s : ℝ) := by
    rw [hlen]
    have h := mul_le_mul_of_nonneg_left
      (show (gridTime n hn i (le_of_lt hi) : ℝ) ≤ (s : ℝ) from hlo)
      (Nat.cast_nonneg (2 * n) : (0 : ℝ) ≤ ((2 * n : ℕ) : ℝ))
    rw [mul_gridTime] at h
    exact h
  have hhi' : ((T.1.plane.contour.length - 1 : ℕ) : ℝ) * (s : ℝ) ≤ (i : ℝ) + 1 := by
    rw [hlen]
    have h := mul_le_mul_of_nonneg_left
      (show (s : ℝ) ≤ (gridTime n hn (i + 1) (by omega) : ℝ) from hhi)
      (Nat.cast_nonneg (2 * n) : (0 : ℝ) ≤ ((2 * n : ℕ) : ℝ))
    rw [mul_gridTime] at h
    exact_mod_cast h
  have hseg := BGW.PlaneTree.contourFunction_on_segment T.1.plane i s hi_len hlo' hhi'
  rw [hlen] at hseg
  have hcont : T.1.plane.contour = T.1.contourHeights 0 := IncrementTree.contour_plane T.1
  have hgeti : T.1.plane.contour[i]'hi0 = (T.1.contourHeights 0).getD i 0 := by
    rw [← List.getD_eq_getElem (l := T.1.plane.contour) (d := 0) (n := i) hi0, hcont]
  have hgeti1 : T.1.plane.contour[i + 1]'hi_len = (T.1.contourHeights 0).getD (i + 1) 0 := by
    rw [← List.getD_eq_getElem (l := T.1.plane.contour) (d := 0) (n := i + 1) hi_len, hcont]
  have hsi := IncrementTreeWithEdges.scaledContour_apply_of_eq T (le_of_lt hi)
    (mul_gridTime n hn i (le_of_lt hi))
  have hsi1 := IncrementTreeWithEdges.scaledContour_apply_of_eq T (by omega)
    (mul_gridTime n hn (i + 1) (by omega))
  have hsc : T.scaledContour s = (√(2 * n))⁻¹ * T.1.plane.contourFunction s := by
    unfold IncrementTreeWithEdges.scaledContour
    rw [ContinuousMap.smul_apply, smul_eq_mul]
  have hsc_i : T.scaledContour (gridTime n hn i (le_of_lt hi)) =
      (√(2 * n))⁻¹ * (T.1.contourHeights 0).getD i 0 := hsi
  have hsc_i1 : T.scaledContour (gridTime n hn (i + 1) (by omega)) =
      (√(2 * n))⁻¹ * (T.1.contourHeights 0).getD (i + 1) 0 := hsi1
  rw [hsc, hseg, hsc_i, hsc_i1, hgeti, hgeti1]
  push_cast
  ring

private lemma gridTime_le_iff' {n : ℕ} (hn : 1 ≤ n) {i : ℕ} (hi : i ≤ 2 * n) {s : I} :
    gridTime n hn i hi ≤ s ↔ (i : ℝ) ≤ ((2 * n : ℕ) : ℝ) * (s : ℝ) := by
  have hM : 0 < ((2 * n : ℕ) : ℝ) := by positivity
  constructor
  · intro h
    change (i : ℝ) / ((2 * n : ℕ) : ℝ) ≤ (s : ℝ) at h
    rw [div_le_iff₀ hM] at h
    linarith [mul_comm (s : ℝ) ((2 * n : ℕ) : ℝ)]
  · intro h
    change (i : ℝ) / ((2 * n : ℕ) : ℝ) ≤ (s : ℝ)
    rw [div_le_iff₀ hM]
    linarith [mul_comm (s : ℝ) ((2 * n : ℕ) : ℝ)]

private lemma le_gridTime_iff' {n : ℕ} (hn : 1 ≤ n) {i : ℕ} (hi : i ≤ 2 * n) {s : I} :
    s ≤ gridTime n hn i hi ↔ ((2 * n : ℕ) : ℝ) * (s : ℝ) ≤ (i : ℝ) := by
  have hM : 0 < ((2 * n : ℕ) : ℝ) := by positivity
  constructor
  · intro h
    change (s : ℝ) ≤ (i : ℝ) / ((2 * n : ℕ) : ℝ) at h
    rw [le_div_iff₀ hM] at h
    linarith [mul_comm (s : ℝ) ((2 * n : ℕ) : ℝ)]
  · intro h
    change (s : ℝ) ≤ (i : ℝ) / ((2 * n : ℕ) : ℝ)
    rw [le_div_iff₀ hM]
    linarith [mul_comm (s : ℝ) ((2 * n : ℕ) : ℝ)]

private lemma exists_grid_cell {n : ℕ} {hn : 1 ≤ n} {a b : ℕ} (hab : a < b)
    {s : I} (hsa : (a : ℝ) ≤ ((2 * n : ℕ) : ℝ) * (s : ℝ))
    (hsb : ((2 * n : ℕ) : ℝ) * (s : ℝ) ≤ (b : ℝ)) :
    ∃ q, a ≤ q ∧ q < b ∧ (q : ℝ) ≤ ((2 * n : ℕ) : ℝ) * (s : ℝ) ∧
      ((2 * n : ℕ) : ℝ) * (s : ℝ) ≤ (q + 1 : ℝ) := by
  set M : ℝ := ((2 * n : ℕ) : ℝ) with hM
  have hMpos : 0 < M := by positivity
  have hMs_nonneg : 0 ≤ M * (s : ℝ) := mul_nonneg hMpos.le (unitInterval.nonneg s)
  let F : ℕ := ⌊M * (s : ℝ)⌋₊
  let q : ℕ := min (b - 1) F
  have haF : a ≤ F := Nat.le_floor (by rwa [hM])
  have hb1 : a ≤ b - 1 := by omega
  refine ⟨q, le_min hb1 haF, ?_, ?_, ?_⟩
  · have : q ≤ b - 1 := min_le_left _ _
    omega
  · by_cases hle : b - 1 ≤ F
    · have hq : q = b - 1 := min_eq_left hle
      rw [hq]
      have hFle : (F : ℝ) ≤ M * (s : ℝ) := Nat.floor_le hMs_nonneg
      have hb1leF : ((b - 1 : ℕ) : ℝ) ≤ (F : ℝ) := by exact_mod_cast hle
      linarith
    · have hq : q = F := min_eq_right (le_of_not_ge hle)
      rw [hq]
      exact Nat.floor_le hMs_nonneg
  · by_cases hle : b - 1 ≤ F
    · have hq : q = b - 1 := min_eq_left hle
      rw [hq]
      have hb1 : ((b - 1 : ℕ) : ℝ) + 1 = (b : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ b)]
        norm_num
      rw [hb1]
      exact hsb
    · have hq : q = F := min_eq_right (le_of_not_ge hle)
      rw [hq]
      have hlt : M * (s : ℝ) < (F : ℝ) + 1 := Nat.lt_floor_add_one (M * (s : ℝ))
      linarith

private lemma intervalMin_scaledContour_grid {n : ℕ} (hn : 1 ≤ n)
    (T : IncrementTreeWithEdges n) {a b i : ℕ} (ha : a ≤ 2 * n) (hb : b ≤ 2 * n)
    (hab : a ≤ b) (hi_mem : i ∈ Set.uIcc a b)
    (hi_min : ∀ i' ∈ Set.uIcc a b,
      (T.1.contourHeights 0).getD i 0 ≤ (T.1.contourHeights 0).getD i' 0) :
    intervalMin T.scaledContour (gridTime n hn a ha) (gridTime n hn b hb) =
      (√(2 * n))⁻¹ * ((T.1.contourHeights 0).getD i 0 : ℝ) := by
  have hMpos : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by positivity
  have hle_ab : gridTime n hn a ha ≤ gridTime n hn b hb := gridTime_mono hn ha hb hab
  have hi_bounds : a ≤ i ∧ i ≤ b := by
    rcases (Set.mem_uIcc.mp hi_mem) with h | h
    · exact h
    · exact ⟨hab.trans h.1, h.2.trans hab⟩
  have hi_le : i ≤ 2 * n := le_trans hi_bounds.2 hb
  apply le_antisymm
  · have hmem : gridTime n hn i hi_le ∈
        Set.uIcc (gridTime n hn a ha) (gridTime n hn b hb) := by
      rw [Set.uIcc_of_le hle_ab]
      exact ⟨gridTime_mono hn ha hi_le hi_bounds.1,
        gridTime_mono hn hi_le hb hi_bounds.2⟩
    calc intervalMin T.scaledContour (gridTime n hn a ha) (gridTime n hn b hb)
        ≤ T.scaledContour (gridTime n hn i hi_le) :=
          intervalMin_le _ _ _ hmem
      _ = (√(2 * n))⁻¹ * ((T.1.contourHeights 0).getD i 0 : ℝ) :=
          IncrementTreeWithEdges.scaledContour_apply_of_eq T hi_le
            (mul_gridTime n hn i hi_le)
  · apply le_intervalMin
    intro s hs
    rw [Set.uIcc_of_le hle_ab] at hs
    have hsa : gridTime n hn a ha ≤ s := hs.1
    have hsb : s ≤ gridTime n hn b hb := hs.2
    have hsa' : (a : ℝ) ≤ ((2 * n : ℕ) : ℝ) * (s : ℝ) :=
      (gridTime_le_iff' hn ha).mp hsa
    have hsb' : ((2 * n : ℕ) : ℝ) * (s : ℝ) ≤ (b : ℝ) :=
      (le_gridTime_iff' hn hb).mp hsb
    have hscale_nonneg : 0 ≤ (√(2 * n))⁻¹ := by positivity
    by_cases habe : a = b
    · subst habe
      have hsi : s = gridTime n hn a ha := le_antisymm hsb hsa
      have hia : i = a := by omega
      rw [hsi, hia]
      rw [IncrementTreeWithEdges.scaledContour_apply_of_eq T ha
        (mul_gridTime n hn a ha)]
    · have hab_lt : a < b := lt_of_le_of_ne hab habe
      obtain ⟨q, haq, hqb, hqlo, hqhi⟩ := exists_grid_cell (n := n) (hn := hn) hab_lt hsa' hsb'
      have hq_le : q ≤ 2 * n := le_trans (le_of_lt hqb) hb
      have hq1_le : q + 1 ≤ 2 * n := le_trans (Nat.succ_le_of_lt hqb) hb
      have hcell_lo : gridTime n hn q hq_le ≤ s := (gridTime_le_iff' hn hq_le).mpr hqlo
      have hqhi' : ((2 * n : ℕ) : ℝ) * (s : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by
        have hcast : ((q + 1 : ℕ) : ℝ) = (q : ℝ) + 1 := by
          push_cast
          ring
        rw [hcast]
        exact hqhi
      have hcell_hi : s ≤ gridTime n hn (q + 1) hq1_le :=
        (le_gridTime_iff' hn hq1_le).mpr hqhi'
      have hcell := scaledContour_cell hn T (lt_of_lt_of_le hqb hb) hcell_lo hcell_hi
      have hq_mem : q ∈ Set.uIcc a b := by
        rw [Set.uIcc_of_le hab]
        exact ⟨haq, le_of_lt hqb⟩
      have hq1_mem : q + 1 ∈ Set.uIcc a b := by
        rw [Set.uIcc_of_le hab]
        exact ⟨by omega, hqb⟩
      have hminq : ((T.1.contourHeights 0).getD i 0 : ℝ) ≤
          (T.1.contourHeights 0).getD q 0 := by
        exact_mod_cast hi_min q hq_mem
      have hminq1 : ((T.1.contourHeights 0).getD i 0 : ℝ) ≤
          (T.1.contourHeights 0).getD (q + 1) 0 := by
        exact_mod_cast hi_min (q + 1) hq1_mem
      have heq := IncrementTreeWithEdges.scaledContour_apply_of_eq T hq_le
        (mul_gridTime n hn q hq_le)
      have heq1 := IncrementTreeWithEdges.scaledContour_apply_of_eq T hq1_le
        (mul_gridTime n hn (q + 1) hq1_le)
      rw [hcell, heq, heq1]
      set θ : ℝ := ((2 * n : ℕ) : ℝ) * (s : ℝ) - (q : ℝ) with hθ
      have hθ0 : 0 ≤ θ := by rw [hθ]; linarith
      have hθ1 : θ ≤ 1 := by rw [hθ]; linarith
      have h1θ : 0 ≤ 1 - θ := by linarith
      have hm0 : (√(2 * n))⁻¹ * ((T.1.contourHeights 0).getD i 0 : ℝ) ≤
          (√(2 * n))⁻¹ * ((T.1.contourHeights 0).getD q 0 : ℝ) :=
        mul_le_mul_of_nonneg_left hminq hscale_nonneg
      have hm1 : (√(2 * n))⁻¹ * ((T.1.contourHeights 0).getD i 0 : ℝ) ≤
          (√(2 * n))⁻¹ * ((T.1.contourHeights 0).getD (q + 1) 0 : ℝ) :=
        mul_le_mul_of_nonneg_left hminq1 hscale_nonneg
      have hcomb0 := mul_le_mul_of_nonneg_left hm0 h1θ
      have hcomb1 := mul_le_mul_of_nonneg_left hm1 hθ0
      have hsum : (1 - θ) + θ = 1 := by ring
      calc (√(2 * n))⁻¹ * ((T.1.contourHeights 0).getD i 0 : ℝ)
          = (1 - θ) * ((√(2 * n))⁻¹ * ((T.1.contourHeights 0).getD i 0 : ℝ)) +
              θ * ((√(2 * n))⁻¹ * ((T.1.contourHeights 0).getD i 0 : ℝ)) := by
              rw [← add_mul, hsum, one_mul]
        _ ≤ (1 - θ) * ((√(2 * n))⁻¹ * ((T.1.contourHeights 0).getD q 0 : ℝ)) +
              θ * ((√(2 * n))⁻¹ * ((T.1.contourHeights 0).getD (q + 1) 0 : ℝ)) :=
              add_le_add hcomb0 hcomb1

private lemma gridTime_congr {n : ℕ} (hn : 1 ≤ n) {i j : ℕ} (hi : i ≤ 2 * n) (hj : j ≤ 2 * n)
    (hij : i = j) : gridTime n hn i hi = gridTime n hn j hj := by
  apply Subtype.ext
  change (i : ℝ) / ((2 * n : ℕ) : ℝ) = (j : ℝ) / ((2 * n : ℕ) : ℝ)
  rw [hij]

private lemma gridTime_eq_zero {n : ℕ} (hn : 1 ≤ n) (h0 : 0 ≤ 2 * n) :
    gridTime n hn 0 h0 = (0 : I) := by
  apply Subtype.ext
  unfold gridTime
  simp

private lemma gridTime_eq_one {n : ℕ} (hn : 1 ≤ n) {i : ℕ} (hi : i ≤ 2 * n)
    (h : i = 2 * n) : gridTime n hn i hi = (1 : I) := by
  apply Subtype.ext
  change (i : ℝ) / ((2 * n : ℕ) : ℝ) = 1
  rw [h]
  have hM : ((2 * n : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

private lemma scaledContour_zero {n : ℕ} (T : IncrementTreeWithEdges n) :
    T.scaledContour 0 = 0 := by
  unfold IncrementTreeWithEdges.scaledContour
  rw [ContinuousMap.smul_apply, BGW.PlaneTree.contourFunction_zero, smul_zero]

private lemma scaledContour_one {n : ℕ} (T : IncrementTreeWithEdges n) :
    T.scaledContour 1 = 0 := by
  unfold IncrementTreeWithEdges.scaledContour
  rw [ContinuousMap.smul_apply, BGW.PlaneTree.contourFunction_one, smul_zero]

private lemma codedist_one_eq_zero {e : C(I, ℝ)} (hnn : ∀ s, 0 ≤ e s)
    (h0 : e 0 = 0) (h1 : e 1 = 0) (v : I) :
    codingDist e 1 v = codingDist e 0 v := by
  have hmin : intervalMin e 0 1 = 0 := by
    apply le_antisymm
    · calc intervalMin e 0 1 ≤ e 0 := intervalMin_le_left e 0 1
        _ = 0 := h0
    · apply le_intervalMin
      intro r hr
      exact hnn r
  have h01 : codingDist e 0 1 = 0 := by simp [codingDist, h0, h1, hmin]
  have h10 : codingDist e 1 0 = 0 := by rw [codingDist_comm, h01]
  have hA := codingDist_triangle e 1 0 v
  have hB := codingDist_triangle e 0 1 v
  rw [h10, zero_add] at hA
  rw [h01, zero_add] at hB
  exact le_antisymm hA hB

private lemma grid_codingDist_contour {n : ℕ} (hn : 1 ≤ n) (T : IncrementTreeWithEdges n)
    (k : ℕ) (hk : k ≤ 2 * n) (j : ℕ) (hj : j ≤ 2 * n) :
    codingDist T.scaledContour (gridTime n hn k hk)
        (circularShift (gridTime n hn k hk) (gridTime n hn j hj)) =
      (IncrementTreeWithEdges.shift^[k] T).scaledContour (gridTime n hn j hj) := by
  have hmod_lt : 0 < 2 * n := by omega
  set a := k % (2 * n) with ha_def
  set b := (k + j) % (2 * n) with hb_def
  have ha_le : a ≤ 2 * n := Nat.le_of_lt (Nat.mod_lt _ hmod_lt)
  have hb_le : b ≤ 2 * n := Nat.le_of_lt (Nat.mod_lt _ hmod_lt)
  have hcirc : circularShift (gridTime n hn k hk) (gridTime n hn j hj) =
      gridTime n hn b hb_le := circularShift_gridTime n hn k hk j hj
  rw [hcirc]
  have hk_coding : codingDist T.scaledContour (gridTime n hn k hk) (gridTime n hn b hb_le) =
      codingDist T.scaledContour (gridTime n hn a ha_le) (gridTime n hn b hb_le) := by
    by_cases hklt : k < 2 * n
    · have hak : a = k := Nat.mod_eq_of_lt hklt
      have hgrid : gridTime n hn a ha_le = gridTime n hn k hk :=
        gridTime_congr hn ha_le hk hak
      rw [hgrid]
    · have hkeq : k = 2 * n := by omega
      have ha0 : a = 0 := by simp [ha_def, hkeq]
      have hkgrid : gridTime n hn k hk = (1 : I) := gridTime_eq_one hn hk hkeq
      have h0grid : gridTime n hn a ha_le = (0 : I) := by
        rw [gridTime_congr hn ha_le (by omega) ha0, gridTime_eq_zero hn (by omega)]
      rw [hkgrid, h0grid]
      exact codedist_one_eq_zero T.scaledContour_nonneg (scaledContour_zero T)
        (scaledContour_one T) (gridTime n hn b hb_le)
  rw [hk_coding]
  have hTpos : 1 ≤ T.1.numNodes := by rw [T.2]; exact hn
  obtain ⟨i, hi_mem, hi_min, hheight⟩ :=
    IncrementTree.exists_getD_contourHeights_iterate_shift T.1 hTpos k j (by rw [T.2]; exact hj)
  rw [T.2] at hi_mem hi_min hheight
  have hmin_eq : intervalMin T.scaledContour (gridTime n hn a ha_le) (gridTime n hn b hb_le) =
      (√(2 * n))⁻¹ * ((T.1.contourHeights 0).getD i 0 : ℝ) := by
    rcases le_total a b with hab | hba
    · exact intervalMin_scaledContour_grid hn T ha_le hb_le hab hi_mem hi_min
    · rw [intervalMin_comm]
      have hi_mem' : i ∈ Set.uIcc b a := by simpa [Set.uIcc_comm] using hi_mem
      have hi_min' : ∀ i' ∈ Set.uIcc b a,
          (T.1.contourHeights 0).getD i 0 ≤ (T.1.contourHeights 0).getD i' 0 := by
        intro i' hi'
        exact hi_min i' (by simpa [Set.uIcc_comm] using hi')
      exact intervalMin_scaledContour_grid hn T hb_le ha_le hba hi_mem' hi_min'
  have hca := IncrementTreeWithEdges.scaledContour_apply_of_eq T ha_le
    (mul_gridTime n hn a ha_le)
  have hcb := IncrementTreeWithEdges.scaledContour_apply_of_eq T hb_le
    (mul_gridTime n hn b hb_le)
  let U := IncrementTreeWithEdges.shift^[k] T
  have hU := IncrementTreeWithEdges.scaledContour_apply_of_eq U hj
    (mul_gridTime n hn j hj)
  have hU1 : U.1 = IncrementTree.shift^[k] T.1 :=
    IncrementTreeWithEdges.coe_iterate_shift T k
  have hheightR : ((U.1.contourHeights 0).getD j 0 : ℝ) +
      2 * ((T.1.contourHeights 0).getD i 0 : ℝ) =
      ((T.1.contourHeights 0).getD a 0 : ℝ) + ((T.1.contourHeights 0).getD b 0 : ℝ) := by
    rw [hU1]
    exact_mod_cast hheight
  rw [codingDist, hmin_eq, hca, hcb, hU]
  have hval : ((T.1.contourHeights 0).getD a 0 : ℝ) +
        ((T.1.contourHeights 0).getD b 0 : ℝ) -
        2 * ((T.1.contourHeights 0).getD i 0 : ℝ) =
      ((U.1.contourHeights 0).getD j 0 : ℝ) := by linarith
  calc
    (√(2 * n))⁻¹ * ((T.1.contourHeights 0).getD a 0 : ℝ) +
        (√(2 * n))⁻¹ * ((T.1.contourHeights 0).getD b 0 : ℝ) -
        2 * ((√(2 * n))⁻¹ * ((T.1.contourHeights 0).getD i 0 : ℝ)) =
      (√(2 * n))⁻¹ * (((T.1.contourHeights 0).getD a 0 : ℝ) +
        ((T.1.contourHeights 0).getD b 0 : ℝ) -
        2 * ((T.1.contourHeights 0).getD i 0 : ℝ)) := by ring
    _ = (√(2 * n))⁻¹ * ((U.1.contourHeights 0).getD j 0 : ℝ) := by rw [hval]

private lemma scaledLabels_zero_of_eq {n : ℕ} (hn : 1 ≤ n) (T : IncrementTreeWithEdges n) :
    T.scaledLabels (0 : I) = 0 := by
  have hs : ((2 * n : ℕ) : ℝ) * ((0 : I) : ℝ) = ((0 : ℕ) : ℝ) := by norm_num
  rw [IncrementTreeWithEdges.scaledLabels_apply_of_eq T (i := 0) (by omega) hs]
  have hroot : (T.1.contourLabels 0).getD 0 0 = 0 := by
    cases T.1 <;> simp [IncrementTree.contourLabels]
  rw [hroot]
  simp

private lemma scaledLabels_one_of_eq {n : ℕ} (T : IncrementTreeWithEdges n) :
    T.scaledLabels (1 : I) = 0 := by
  have hs : ((2 * n : ℕ) : ℝ) * ((1 : I) : ℝ) = ((2 * n : ℕ) : ℝ) := by norm_num
  rw [IncrementTreeWithEdges.scaledLabels_apply_of_eq T (i := 2 * n) le_rfl hs]
  have hnum : 2 * n = 2 * T.1.numNodes := by rw [T.2]
  rw [hnum, getD_contourLabels_last_zero T.1 0]
  simp

private lemma grid_labels {n : ℕ} (hn : 1 ≤ n) (T : IncrementTreeWithEdges n)
    (k : ℕ) (hk : k ≤ 2 * n) (j : ℕ) (hj : j ≤ 2 * n) :
    T.scaledLabels (circularShift (gridTime n hn k hk) (gridTime n hn j hj)) -
        T.scaledLabels (gridTime n hn k hk) =
      (IncrementTreeWithEdges.shift^[k] T).scaledLabels (gridTime n hn j hj) := by
  have hmod_lt : 0 < 2 * n := by omega
  set a := k % (2 * n) with ha_def
  set b := (k + j) % (2 * n) with hb_def
  have ha_le : a ≤ 2 * n := Nat.le_of_lt (Nat.mod_lt _ hmod_lt)
  have hb_le : b ≤ 2 * n := Nat.le_of_lt (Nat.mod_lt _ hmod_lt)
  have hcirc : circularShift (gridTime n hn k hk) (gridTime n hn j hj) =
      gridTime n hn b hb_le := circularShift_gridTime n hn k hk j hj
  rw [hcirc]
  have hgrid_k : T.scaledLabels (gridTime n hn k hk) =
      T.scaledLabels (gridTime n hn a ha_le) := by
    by_cases hklt : k < 2 * n
    · have hak : a = k := Nat.mod_eq_of_lt hklt
      have hgrid : gridTime n hn a ha_le = gridTime n hn k hk :=
        gridTime_congr hn ha_le hk hak
      rw [hgrid]
    · have hkeq : k = 2 * n := by omega
      have ha0 : a = 0 := by simp [ha_def, hkeq]
      have hkgrid : gridTime n hn k hk = (1 : I) := gridTime_eq_one hn hk hkeq
      have h0grid : gridTime n hn a ha_le = (0 : I) := by
        rw [gridTime_congr hn ha_le (by omega) ha0, gridTime_eq_zero hn (by omega)]
      rw [hkgrid, h0grid, scaledLabels_one_of_eq T, scaledLabels_zero_of_eq hn T]
  rw [hgrid_k]
  have hTpos : 1 ≤ T.1.numNodes := by rw [T.2]; exact hn
  have hlabel := IncrementTree.getD_contourLabels_iterate_shift T.1 hTpos k j
    (by rw [T.2]; exact hj)
  rw [T.2] at hlabel
  let U := IncrementTreeWithEdges.shift^[k] T
  have hU1 : U.1 = IncrementTree.shift^[k] T.1 :=
    IncrementTreeWithEdges.coe_iterate_shift T k
  have hTa := IncrementTreeWithEdges.scaledLabels_apply_of_eq T ha_le
    (mul_gridTime n hn a ha_le)
  have hTb := IncrementTreeWithEdges.scaledLabels_apply_of_eq T hb_le
    (mul_gridTime n hn b hb_le)
  have hUj := IncrementTreeWithEdges.scaledLabels_apply_of_eq U hj
    (mul_gridTime n hn j hj)
  rw [hTa, hTb, hUj, hU1]
  have hlabelR : (((IncrementTree.shift^[k] T.1).contourLabels 0).getD j 0 : ℝ) =
      ((T.1.contourLabels 0).getD b 0 : ℝ) - ((T.1.contourLabels 0).getD a 0 : ℝ) := by
    rw [hlabel]
    push_cast
    ring
  rw [hlabelR]
  ring

private lemma tent_eq_one_sub_of_mem {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    tent x = 1 - x := by
  unfold tent
  rw [abs_of_nonneg hx0]
  exact max_eq_right (by linarith)

private lemma tent_eq_one_add_of_mem {x : ℝ} (hx0 : -1 ≤ x) (hx1 : x ≤ 0) :
    tent x = 1 + x := by
  unfold tent
  rw [abs_of_nonpos hx1]
  have hx : 0 ≤ 1 - -x := by linarith
  rw [max_eq_right hx]
  ring

private lemma tent_eq_zero_of_one_le {x : ℝ} (hx : 1 ≤ x) : tent x = 0 := by
  unfold tent
  rw [abs_of_nonneg (by linarith)]
  exact max_eq_left (by linarith)

private lemma tent_eq_zero_of_le_neg_one {x : ℝ} (hx : x ≤ -1) : tent x = 0 := by
  unfold tent
  rw [abs_of_nonpos (by linarith)]
  exact max_eq_left (by linarith)

private lemma interpolate_eq_comb {N : ℕ} (a : ℕ → ℝ) {i : ℕ} (hi : i < N)
    {s : I} (hlo : (i : ℝ) ≤ (N : ℝ) * (s : ℝ)) (hhi : (N : ℝ) * (s : ℝ) ≤ (i : ℝ) + 1) :
    interpolate N a s = (1 - ((N : ℝ) * (s : ℝ) - i)) * a i +
      ((N : ℝ) * (s : ℝ) - i) * a (i + 1) := by
  set z : ℝ := (N : ℝ) * (s : ℝ) - i with hz_def
  have hz0 : 0 ≤ z := by rw [hz_def]; linarith
  have hz1 : z ≤ 1 := by rw [hz_def]; linarith
  have hterm : ∀ k ∈ Finset.range (N + 1),
      a k * tent ((N : ℝ) * (s : ℝ) - k) =
        if k = i then a i * (1 - z) else if k = i + 1 then a (i + 1) * z else 0 := by
    intro k hk
    have hk_le : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases hki : k = i
    · subst hki
      simp [z, tent_eq_one_sub_of_mem hz0 hz1]
    · by_cases hki1 : k = i + 1
      · subst hki1
        have hz' : (N : ℝ) * (s : ℝ) - (i + 1 : ℕ) = z - 1 := by
          rw [hz_def]; push_cast; ring
        rw [hz', tent_eq_one_add_of_mem (by linarith) (by linarith)]
        simp only [hki, ↓reduceIte]
        ring
      · have hzs : (N : ℝ) * (s : ℝ) = z + i := by rw [hz_def]; ring
        have hzero : tent ((N : ℝ) * (s : ℝ) - k) = 0 := by
          by_cases hlt : k < i
          · apply tent_eq_zero_of_one_le
            have hki_ge : (k : ℝ) + 1 ≤ i := by exact_mod_cast (Nat.succ_le_of_lt hlt)
            rw [hzs]; linarith
          · have hgt : i + 1 < k := by
              have : i ≤ k := le_of_not_gt hlt
              omega
            apply tent_eq_zero_of_le_neg_one
            have hik : (i : ℝ) + 2 ≤ k := by exact_mod_cast (Nat.succ_le_of_lt hgt)
            rw [hzs]; linarith
        simp [hki, hki1, hzero]
  calc interpolate N a s
      = ∑ k ∈ Finset.range (N + 1), a k * tent ((N : ℝ) * (s : ℝ) - k) := rfl
    _ = ∑ k ∈ ({i, i + 1} : Finset ℕ), a k * tent ((N : ℝ) * (s : ℝ) - k) := by
        symm
        refine Finset.sum_subset (by
          intro k hk
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk ⊢
          rcases hk with rfl | rfl
          · exact Finset.mem_range.mpr (by omega)
          · exact Finset.mem_range.mpr (by omega)) ?_
        intro k hk hknot
        rw [Finset.mem_insert, Finset.mem_singleton] at hknot
        have h1 : k ≠ i := by intro h; exact hknot (by simp [h])
        have h2 : k ≠ i + 1 := by intro h; exact hknot (by simp [h])
        rw [hterm k hk]
        simp only [h1, h2, ↓reduceIte]
    _ = (1 - z) * a i + z * a (i + 1) := by
        rw [Finset.sum_pair (by omega)]
        rw [hterm i (Finset.mem_range.mpr (by omega)),
          hterm (i + 1) (Finset.mem_range.mpr (by omega))]
        simp
        ring

private lemma exists_grid_cell_of_lt_one {n : ℕ} (hn : 1 ≤ n) {s : I} (hs : (s : ℝ) < 1) :
    ∃ (j : ℕ) (hj : j < 2 * n),
      gridTime n hn j (le_of_lt hj) ≤ s ∧
      s < gridTime n hn (j + 1) hj := by
  set M : ℝ := ((2 * n : ℕ) : ℝ) with hM
  have hMpos : 0 < M := by positivity
  have hMs_nonneg : 0 ≤ M * (s : ℝ) := mul_nonneg hMpos.le (unitInterval.nonneg s)
  let j : ℕ := ⌊M * (s : ℝ)⌋₊
  have hj_le : (j : ℝ) ≤ M * (s : ℝ) := Nat.floor_le hMs_nonneg
  have hj_lt : M * (s : ℝ) < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  have hjM : j < 2 * n := by
    have hMs_lt : M * (s : ℝ) < ((2 * n : ℕ) : ℝ) := by
      have := mul_lt_mul_of_pos_left hs hMpos
      simpa [hM] using this
    have : (j : ℝ) < ((2 * n : ℕ) : ℝ) := lt_of_le_of_lt hj_le hMs_lt
    exact_mod_cast this
  refine ⟨j, hjM, ?_, ?_⟩
  · exact (gridTime_le_iff' hn (le_of_lt hjM)).mpr hj_le
  · change (s : ℝ) < ((j + 1 : ℕ) : ℝ) / ((2 * n : ℕ) : ℝ)
    have hcast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
    rw [hcast, lt_div_iff₀ hMpos]
    linarith [mul_comm (s : ℝ) M]

private lemma circularShift_grid_cell {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (hk : k ≤ 2 * n)
    (j : ℕ) (hj : j < 2 * n) {s : I}
    (hlo : gridTime n hn j (le_of_lt hj) ≤ s)
    (hhi : s < gridTime n hn (j + 1) hj)
    (r : ℕ) (hr : r = (k + j) % (2 * n)) (hrlt : r < 2 * n) :
    gridTime n hn r (le_of_lt hrlt) ≤ circularShift (gridTime n hn k hk) s ∧
      circularShift (gridTime n hn k hk) s ≤ gridTime n hn (r + 1) hrlt := by
  have hMnat : 0 < 2 * n := by omega
  have hMpos : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by positivity
  have hMne : ((2 * n : ℕ) : ℝ) ≠ 0 := ne_of_gt hMpos
  set M : ℝ := ((2 * n : ℕ) : ℝ) with hM
  set A : ℕ := k + j with hA_def
  set q : ℕ := A / (2 * n) with hq_def
  have hmod : A % (2 * n) = r := by rw [hA_def]; exact hr.symm
  have hδ0 : (j : ℝ) ≤ M * (s : ℝ) := by
    have h := (gridTime_le_iff' hn (le_of_lt hj)).mp hlo
    simpa [hM] using h
  have hδ1 : M * (s : ℝ) < (j : ℝ) + 1 := by
    change (s : ℝ) < ((j + 1 : ℕ) : ℝ) / ((2 * n : ℕ) : ℝ) at hhi
    have hcast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
    rw [hcast, lt_div_iff₀ hMpos] at hhi
    have hsm : (s : ℝ) * M < (j : ℝ) + 1 := by simpa [hM] using hhi
    linarith [mul_comm (s : ℝ) M]
  set δ : ℝ := M * (s : ℝ) - (j : ℝ) with hδ_def
  have hδ_nonneg : 0 ≤ δ := by rw [hδ_def]; linarith
  have hδ_lt_one : δ < 1 := by rw [hδ_def]; linarith
  set y : ℝ := ((r : ℝ) + δ) / M with hy_def
  have hy_nonneg : 0 ≤ y := by
    rw [hy_def]
    apply div_nonneg
    · have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      linarith
    · exact hMpos.le
  have hr_le : r ≤ 2 * n - 1 := by
    have := Nat.mod_lt A hMnat
    omega
  have hy_lt_one : y < 1 := by
    rw [hy_def, div_lt_one hMpos]
    have hcast : ((2 * n : ℕ) : ℝ) = M := rfl
    have hr_cast : (r : ℝ) + 1 ≤ ((2 * n : ℕ) : ℝ) := by
      have : r + 1 ≤ 2 * n := by omega
      exact_mod_cast this
    have hMlt : (r : ℝ) + δ < M := by
      rw [hM]
      linarith
    exact hMlt
  have hAeq_nat : r + (2 * n) * q = A := by
    rw [← hmod, show q = A / (2 * n) from hq_def]
    exact Nat.mod_add_div A (2 * n)
  have hAcast : (r : ℝ) + M * (q : ℝ) = (A : ℝ) := by
    have := congrArg (fun t : ℕ => (t : ℝ)) hAeq_nat
    simpa [hM, Nat.cast_mul, Nat.cast_add, mul_comm, mul_left_comm, mul_assoc] using this
  have hAcast2 : (A : ℝ) = (k : ℝ) + (j : ℝ) := by
    rw [hA_def]
    push_cast
    ring
  have hfract : Int.fract ((gridTime n hn k hk : ℝ) + (s : ℝ)) = y := by
    change Int.fract ((k : ℝ) / M + (s : ℝ)) = y
    have hxsub : (k : ℝ) / M + (s : ℝ) - y = (q : ℝ) := by
      apply mul_left_cancel₀ hMne
      rw [hy_def]
      field_simp [hMne]
      have hδeq : δ = M * (s : ℝ) - (j : ℝ) := rfl
      rw [hδeq]
      linarith
    have hxsub_int : (k : ℝ) / M + (s : ℝ) - y = ((q : ℤ) : ℝ) := by
      rw [hxsub]
      norm_num
    exact Int.fract_eq_iff.mpr ⟨hy_nonneg, hy_lt_one, (q : ℤ), hxsub_int⟩
  have hvval : (circularShift (gridTime n hn k hk) s : ℝ) = y := hfract
  have hMv : M * (circularShift (gridTime n hn k hk) s : ℝ) = (r : ℝ) + δ := by
    rw [hvval, hy_def]
    field_simp [hMne]
  have hMv' : ((2 * n : ℕ) : ℝ) * (circularShift (gridTime n hn k hk) s : ℝ) =
      (r : ℝ) + δ := by
    rw [← hM]; exact hMv
  constructor
  · apply (gridTime_le_iff' hn (le_of_lt hrlt)).mpr
    rw [hMv']
    linarith
  · apply (le_gridTime_iff' hn hrlt).mpr
    have hcast : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; ring
    rw [hcast, hMv']
    linarith

private lemma u_eq_gridTime {n : ℕ} (hn : 1 ≤ n) {k : ℕ} (hk : k ≤ 2 * n) {u : I}
    (hu : ((2 * n : ℕ) : ℝ) * (u : ℝ) = k) :
    u = gridTime n hn k hk := by
  apply Subtype.ext
  have hM : ((2 * n : ℕ) : ℝ) ≠ 0 := by positivity
  change (u : ℝ) = (k : ℝ) / ((2 * n : ℕ) : ℝ)
  rw [eq_div_iff hM]
  linarith [hu]

private lemma circularShift_cell_coord {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (hk : k ≤ 2 * n)
    (j : ℕ) (hj : j < 2 * n) {s : I}
    (hlo : gridTime n hn j (le_of_lt hj) ≤ s)
    (hhi : s < gridTime n hn (j + 1) hj)
    (r : ℕ) (hr : r = (k + j) % (2 * n)) :
    ((2 * n : ℕ) : ℝ) * (circularShift (gridTime n hn k hk) s : ℝ) =
      (r : ℝ) + ((2 * n : ℕ) : ℝ) * (s : ℝ) - (j : ℝ) := by
  have hMnat : 0 < 2 * n := by omega
  have hMpos : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by positivity
  have hMne : ((2 * n : ℕ) : ℝ) ≠ 0 := ne_of_gt hMpos
  set M : ℝ := ((2 * n : ℕ) : ℝ) with hM
  set A : ℕ := k + j with hA_def
  set q : ℕ := A / (2 * n) with hq_def
  have hmod : A % (2 * n) = r := by rw [hA_def]; exact hr.symm
  have hδ0 : (j : ℝ) ≤ M * (s : ℝ) := by
    have h := (gridTime_le_iff' hn (le_of_lt hj)).mp hlo
    simpa [hM] using h
  have hδ1 : M * (s : ℝ) < (j : ℝ) + 1 := by
    change (s : ℝ) < ((j + 1 : ℕ) : ℝ) / ((2 * n : ℕ) : ℝ) at hhi
    have hcast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
    rw [hcast, lt_div_iff₀ hMpos] at hhi
    have hsm : (s : ℝ) * M < (j : ℝ) + 1 := by simpa [hM] using hhi
    linarith [mul_comm (s : ℝ) M]
  set δ : ℝ := M * (s : ℝ) - (j : ℝ) with hδ_def
  have hδ_nonneg : 0 ≤ δ := by rw [hδ_def]; linarith
  have hδ_lt_one : δ < 1 := by rw [hδ_def]; linarith
  set y : ℝ := ((r : ℝ) + δ) / M with hy_def
  have hy_nonneg : 0 ≤ y := by
    rw [hy_def]
    apply div_nonneg
    · have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      linarith
    · exact hMpos.le
  have hr_le : r ≤ 2 * n - 1 := by
    have := Nat.mod_lt A hMnat
    omega
  have hy_lt_one : y < 1 := by
    rw [hy_def, div_lt_one hMpos]
    have hr_cast : (r : ℝ) + 1 ≤ ((2 * n : ℕ) : ℝ) := by
      have : r + 1 ≤ 2 * n := by omega
      exact_mod_cast this
    have hMlt : (r : ℝ) + δ < M := by
      rw [hM]
      linarith
    exact hMlt
  have hAeq_nat : r + (2 * n) * q = A := by
    rw [← hmod, show q = A / (2 * n) from hq_def]
    exact Nat.mod_add_div A (2 * n)
  have hAcast : (r : ℝ) + M * (q : ℝ) = (A : ℝ) := by
    have := congrArg (fun t : ℕ => (t : ℝ)) hAeq_nat
    simpa [hM, Nat.cast_mul, Nat.cast_add, mul_comm, mul_left_comm, mul_assoc] using this
  have hAcast2 : (A : ℝ) = (k : ℝ) + (j : ℝ) := by
    rw [hA_def]
    push_cast
    ring
  have hfract : Int.fract ((gridTime n hn k hk : ℝ) + (s : ℝ)) = y := by
    change Int.fract ((k : ℝ) / M + (s : ℝ)) = y
    have hxsub : (k : ℝ) / M + (s : ℝ) - y = (q : ℝ) := by
      apply mul_left_cancel₀ hMne
      rw [hy_def]
      field_simp [hMne]
      have hδeq : δ = M * (s : ℝ) - (j : ℝ) := rfl
      rw [hδeq]
      linarith
    have hxsub_int : (k : ℝ) / M + (s : ℝ) - y = ((q : ℤ) : ℝ) := by
      rw [hxsub]
      norm_num
    exact Int.fract_eq_iff.mpr ⟨hy_nonneg, hy_lt_one, (q : ℤ), hxsub_int⟩
  have hvval : (circularShift (gridTime n hn k hk) s : ℝ) = y := hfract
  rw [hvval, hy_def, hδ_def]
  field_simp [hMne]
  ring

private lemma contourHeights_step {n : ℕ} (T : IncrementTreeWithEdges n) {i : ℕ}
    (hi : i < 2 * n) :
    (T.1.contourHeights 0).getD (i + 1) 0 = (T.1.contourHeights 0).getD i 0 + 1 ∨
      (T.1.contourHeights 0).getD i 0 = (T.1.contourHeights 0).getD (i + 1) 0 + 1 := by
  have hchain := BGW.PlaneTree.isChain_contour T.1.plane
  rw [IncrementTree.contour_plane] at hchain
  have hlen : (T.1.contourHeights 0).length = 2 * T.1.numNodes + 1 :=
    IncrementTree.length_contourHeights T.1 0
  rw [T.2] at hlen
  have hlt0 : i < (T.1.contourHeights 0).length := by omega
  have hlt1 : i + 1 < (T.1.contourHeights 0).length := by omega
  have hrel := (List.isChain_iff_getElem.mp hchain) i (by omega)
  have hdi : (T.1.contourHeights 0).getD i 0 = (T.1.contourHeights 0)[i]'hlt0 :=
    List.getD_eq_getElem _ _ hlt0
  have hdi1 : (T.1.contourHeights 0).getD (i + 1) 0 =
      (T.1.contourHeights 0)[i + 1]'hlt1 := List.getD_eq_getElem _ _ hlt1
  rw [hdi, hdi1]
  omega

private lemma exists_grid_min {n : ℕ} (T : IncrementTreeWithEdges n) {a b : ℕ} (hab : a ≤ b) :
    ∃ i ∈ Set.uIcc a b, ∀ i' ∈ Set.uIcc a b,
      (T.1.contourHeights 0).getD i 0 ≤ (T.1.contourHeights 0).getD i' 0 := by
  have hne : (Finset.Icc a b).Nonempty := ⟨a, Finset.mem_Icc.mpr ⟨le_rfl, hab⟩⟩
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image (Finset.Icc a b)
    (fun i => (T.1.contourHeights 0).getD i 0) hne
  refine ⟨i, ?_, ?_⟩
  · rw [Set.uIcc_of_le hab]
    exact Finset.mem_Icc.mp hi
  · intro i' hi'
    rw [Set.uIcc_of_le hab] at hi'
    exact hmin i' (Finset.mem_Icc.mpr hi')

private lemma scaledContour_cell_apply {n : ℕ} (hn : 1 ≤ n) (T : IncrementTreeWithEdges n)
    {x : ℕ} (hx : x < 2 * n) {y : I}
    (hlo : gridTime n hn x (le_of_lt hx) ≤ y)
    (hhi : y ≤ gridTime n hn (x + 1) hx) :
    T.scaledContour y =
      (√(2 * n))⁻¹ * ((1 - (((2 * n : ℕ) : ℝ) * (y : ℝ) - x)) *
        ((T.1.contourHeights 0).getD x 0 : ℝ) +
        (((2 * n : ℕ) : ℝ) * (y : ℝ) - x) *
        ((T.1.contourHeights 0).getD (x + 1) 0 : ℝ)) := by
  rw [scaledContour_cell hn T hx hlo hhi,
    IncrementTreeWithEdges.scaledContour_apply_of_eq T (le_of_lt hx)
      (mul_gridTime n hn x (le_of_lt hx)),
    IncrementTreeWithEdges.scaledContour_apply_of_eq T hx (mul_gridTime n hn (x + 1) hx)]
  ring

private lemma scaledContour_cell_diff {n : ℕ} (hn : 1 ≤ n) (T : IncrementTreeWithEdges n)
    {x : ℕ} (hx : x < 2 * n) {y : I}
    (hlo : gridTime n hn x (le_of_lt hx) ≤ y)
    (hhi : y ≤ gridTime n hn (x + 1) hx) :
    T.scaledContour y - T.scaledContour (gridTime n hn x (le_of_lt hx)) =
      (((2 * n : ℕ) : ℝ) * (y : ℝ) - x) *
        (T.scaledContour (gridTime n hn (x + 1) hx) -
          T.scaledContour (gridTime n hn x (le_of_lt hx))) := by
  rw [scaledContour_cell_apply hn T hx hlo hhi,
    IncrementTreeWithEdges.scaledContour_apply_of_eq T (le_of_lt hx)
      (mul_gridTime n hn x (le_of_lt hx)),
    IncrementTreeWithEdges.scaledContour_apply_of_eq T hx (mul_gridTime n hn (x + 1) hx)]
  ring

private lemma intervalMin_union_of_le (g : C(I, ℝ)) {a b c : I} (hab : a ≤ b) (hbc : b ≤ c) :
    intervalMin g a c = min (intervalMin g a b) (intervalMin g b c) := by
  have hb : b ∈ Set.uIcc a c := Set.mem_uIcc.mpr (Or.inl ⟨hab, hbc⟩)
  have hsub1 : Set.uIcc a b ⊆ Set.uIcc a c := Set.uIcc_subset_uIcc_left hb
  have hsub2 : Set.uIcc b c ⊆ Set.uIcc a c := Set.uIcc_subset_uIcc_right hb
  apply le_antisymm
  · refine le_min ?_ ?_
    · obtain ⟨r, hr, h⟩ := exists_intervalMin g a b
      rw [h]
      exact intervalMin_le g a c (hsub1 hr)
    · obtain ⟨r, hr, h⟩ := exists_intervalMin g b c
      rw [h]
      exact intervalMin_le g a c (hsub2 hr)
  · apply le_intervalMin
    intro r hr
    rcases Set.uIcc_subset_uIcc_union_uIcc hr with h | h
    · exact (min_le_left _ _).trans (intervalMin_le g a b h)
    · exact (min_le_right _ _).trans (intervalMin_le g b c h)

private lemma intervalMin_scaledContour_cell_right {n : ℕ} (hn : 1 ≤ n)
    (T : IncrementTreeWithEdges n) {x : ℕ} (hx : x < 2 * n) {y : I}
    (hlo : gridTime n hn x (le_of_lt hx) ≤ y)
    (hhi : y ≤ gridTime n hn (x + 1) hx) :
    intervalMin T.scaledContour (gridTime n hn x (le_of_lt hx)) y =
      min (T.scaledContour (gridTime n hn x (le_of_lt hx))) (T.scaledContour y) := by
  apply le_antisymm
  · exact le_min (intervalMin_le_left _ _ _) (intervalMin_le_right _ _ _)
  · apply le_intervalMin
    intro r hr
    rw [Set.uIcc_of_le hlo] at hr
    have hr_lo : gridTime n hn x (le_of_lt hx) ≤ r := hr.1
    have hr_hi : r ≤ gridTime n hn (x + 1) hx := hr.2.trans hhi
    have hcell_r := scaledContour_cell_diff hn T hx hr_lo hr_hi
    have hcell_y := scaledContour_cell_diff hn T hx hlo hhi
    let A : ℝ := T.scaledContour (gridTime n hn x (le_of_lt hx))
    let B : ℝ := T.scaledContour (gridTime n hn (x + 1) hx)
    let θr : ℝ := ((2 * n : ℕ) : ℝ) * (r : ℝ) - x
    let θy : ℝ := ((2 * n : ℕ) : ℝ) * (y : ℝ) - x
    have hθr0 : 0 ≤ θr := by
      have h := (gridTime_le_iff' hn (le_of_lt hx)).mp hr_lo
      dsimp [θr]
      linarith [show ((2 * n : ℕ) : ℝ) * (r : ℝ) ≥ (x : ℝ) by simpa using h]
    have hθle : θr ≤ θy := by
      have h := mul_le_mul_of_nonneg_left
        (show (r : ℝ) ≤ (y : ℝ) from hr.2) (by positivity : (0:ℝ) ≤ ((2*n:ℕ):ℝ))
      dsimp [θr, θy]
      linarith
    have hgr : T.scaledContour r = A + θr * (B - A) := by
      have h := hcell_r
      dsimp [A, B, θr] at h ⊢
      linarith
    have hgy : T.scaledContour y = A + θy * (B - A) := by
      have h := hcell_y
      dsimp [A, B, θy] at h ⊢
      linarith
    rw [hgr, hgy]
    rcases le_total 0 (B - A) with h | h
    · have hprod : 0 ≤ θr * (B - A) := mul_nonneg hθr0 h
      have hmin : min A (A + θy * (B - A)) ≤ A := min_le_left _ _
      linarith
    · have hprod : θy * (B - A) ≤ θr * (B - A) :=
        mul_le_mul_of_nonpos_right hθle h
      have hmin : min A (A + θy * (B - A)) ≤ A + θy * (B - A) := min_le_right _ _
      linarith

private lemma intervalMin_scaledContour_cell_left {n : ℕ} (hn : 1 ≤ n)
    (T : IncrementTreeWithEdges n) {x : ℕ} (hx : x < 2 * n) {y : I}
    (hlo : gridTime n hn x (le_of_lt hx) ≤ y)
    (hhi : y ≤ gridTime n hn (x + 1) hx) :
    intervalMin T.scaledContour y (gridTime n hn (x + 1) hx) =
      min (T.scaledContour y) (T.scaledContour (gridTime n hn (x + 1) hx)) := by
  apply le_antisymm
  · exact le_min (intervalMin_le_left _ _ _) (intervalMin_le_right _ _ _)
  · apply le_intervalMin
    intro r hr
    rw [Set.uIcc_of_le hhi] at hr
    have hr_lo : gridTime n hn x (le_of_lt hx) ≤ r := hlo.trans hr.1
    have hr_hi : r ≤ gridTime n hn (x + 1) hx := hr.2
    have hcell_r := scaledContour_cell_diff hn T hx hr_lo hr_hi
    have hcell_y := scaledContour_cell_diff hn T hx hlo hhi
    let A : ℝ := T.scaledContour (gridTime n hn x (le_of_lt hx))
    let B : ℝ := T.scaledContour (gridTime n hn (x + 1) hx)
    let θr : ℝ := ((2 * n : ℕ) : ℝ) * (r : ℝ) - x
    let θy : ℝ := ((2 * n : ℕ) : ℝ) * (y : ℝ) - x
    have hθr1 : θr ≤ 1 := by
      have h := (le_gridTime_iff' hn hx).mp hr_hi
      have h' : ((2 * n : ℕ) : ℝ) * (r : ℝ) ≤ (x : ℝ) + 1 := by
        have hcast : ((x + 1 : ℕ) : ℝ) = (x : ℝ) + 1 := by push_cast; ring
        linarith [show ((2 * n : ℕ) : ℝ) * (r : ℝ) ≤ ((x + 1 : ℕ) : ℝ) by simpa using h]
      dsimp [θr]
      linarith
    have hθle : θy ≤ θr := by
      have h := mul_le_mul_of_nonneg_left
        (show (y : ℝ) ≤ (r : ℝ) from hr.1) (by positivity : (0:ℝ) ≤ ((2*n:ℕ):ℝ))
      dsimp [θy, θr]
      linarith
    have hgr : T.scaledContour r = B - (1 - θr) * (B - A) := by
      have h := hcell_r
      dsimp [A, B, θr] at h ⊢
      linarith
    have hgy : T.scaledContour y = B - (1 - θy) * (B - A) := by
      have h := hcell_y
      dsimp [A, B, θy] at h ⊢
      linarith
    rw [hgr, hgy]
    rcases le_total 0 (B - A) with h | h
    · have hprod : (1 - θr) * (B - A) ≤ (1 - θy) * (B - A) :=
        mul_le_mul_of_nonneg_right (by linarith) h
      have hmin : min (B - (1 - θy) * (B - A)) B ≤ B - (1 - θy) * (B - A) :=
        min_le_left _ _
      linarith
    · have hprod : (1 - θr) * (B - A) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) h
      have hmin : min (B - (1 - θy) * (B - A)) B ≤ B := min_le_right _ _
      linarith

private lemma codingDist_scaledContour_cell_affine {n : ℕ} (hn : 1 ≤ n)
    (T : IncrementTreeWithEdges n) {k : ℕ} (hkN : k < 2 * n)
    {x : ℕ} (hx : x < 2 * n) :
    ∃ a b : ℝ, ∀ y : I,
      gridTime n hn x (le_of_lt hx) < y →
      y < gridTime n hn (x + 1) hx →
      codingDist T.scaledContour (gridTime n hn k (le_of_lt hkN)) y =
        a + b * (((2 * n : ℕ) : ℝ) * (y : ℝ) - x) := by
  let e := T.scaledContour
  let α : ℝ := (√(2 * n))⁻¹
  let h : ℕ → ℝ := fun i => ((T.1.contourHeights 0).getD i 0 : ℝ)
  let u : I := gridTime n hn k (le_of_lt hkN)
  have hα : 0 < α := by dsimp [α]; positivity
  have huk : e u = α * h k := by
    dsimp [e, α, h, u]
    exact IncrementTreeWithEdges.scaledContour_apply_of_eq T (le_of_lt hkN)
      (mul_gridTime n hn k (le_of_lt hkN))
  have hux : e (gridTime n hn x (le_of_lt hx)) = α * h x := by
    dsimp [e, α, h]
    exact IncrementTreeWithEdges.scaledContour_apply_of_eq T (le_of_lt hx)
      (mul_gridTime n hn x (le_of_lt hx))
  have hux1 : e (gridTime n hn (x + 1) hx) = α * h (x + 1) := by
    dsimp [e, α, h]
    exact IncrementTreeWithEdges.scaledContour_apply_of_eq T hx
      (mul_gridTime n hn (x + 1) hx)
  have hθ_props : ∀ y : I, gridTime n hn x (le_of_lt hx) < y →
      y < gridTime n hn (x + 1) hx →
      0 < ((2 * n : ℕ) : ℝ) * (y : ℝ) - x ∧
        ((2 * n : ℕ) : ℝ) * (y : ℝ) - x < 1 := by
    intro y hy_lo hy_hi
    constructor
    · have hlt : (gridTime n hn x (le_of_lt hx) : ℝ) < (y : ℝ) := hy_lo
      have h2 := mul_lt_mul_of_pos_left hlt (by positivity : (0:ℝ) < ((2*n:ℕ):ℝ))
      have hm : ((2 * n : ℕ) : ℝ) * (gridTime n hn x (le_of_lt hx) : ℝ) = (x : ℝ) :=
        mul_gridTime n hn x (le_of_lt hx)
      linarith
    · have hlt : (y : ℝ) < (gridTime n hn (x + 1) hx : ℝ) := hy_hi
      have h2 := mul_lt_mul_of_pos_left hlt (by positivity : (0:ℝ) < ((2*n:ℕ):ℝ))
      have hm : ((2 * n : ℕ) : ℝ) * (gridTime n hn (x + 1) hx : ℝ) = (x : ℝ) + 1 := by
        rw [mul_gridTime n hn (x + 1) hx]
        push_cast
        ring
      linarith
  have huy_of : ∀ y : I, gridTime n hn x (le_of_lt hx) ≤ y →
      y ≤ gridTime n hn (x + 1) hx →
      e y = α * ((1 - (((2 * n : ℕ) : ℝ) * (y : ℝ) - x)) * h x +
        (((2 * n : ℕ) : ℝ) * (y : ℝ) - x) * h (x + 1)) := by
    intro y hlo hhi
    dsimp [e, α, h]
    exact scaledContour_cell_apply hn T hx hlo hhi
  have hstep := contourHeights_step T hx
  rcases lt_or_ge x k with hxk | hkx
  · have hkx' : x + 1 ≤ k := by omega
    obtain ⟨i, hi_mem, hi_min⟩ := exists_grid_min T hkx'
    have hmin_xu : intervalMin e (gridTime n hn (x + 1) hx) u = α * h i := by
      dsimp [e, α, h, u]
      exact intervalMin_scaledContour_grid hn T hx (le_of_lt hkN) hkx' hi_mem hi_min
    have hm_le_hx1 : h i ≤ h (x + 1) := by
      have := hi_min (x + 1) (Set.mem_uIcc.mpr (Or.inl ⟨le_rfl, hkx'⟩))
      dsimp [h]
      exact_mod_cast this
    have hαm_le : α * h i ≤ α * h (x + 1) := mul_le_mul_of_nonneg_left hm_le_hx1 hα.le
    rcases hstep with hup | hdown
    · have hhup : h (x + 1) = h x + 1 := by
        dsimp [h]
        have := congrArg (fun m : ℕ => (m : ℝ)) hup
        simpa [Nat.cast_add, Nat.cast_one] using this
      by_cases hm : h i = h (x + 1)
      · refine ⟨α * (h k - h x), -α, ?_⟩
        intro y hy_lo hy_hi
        let θ : ℝ := ((2 * n : ℕ) : ℝ) * (y : ℝ) - x
        obtain ⟨hθ0, hθ1⟩ := hθ_props y hy_lo hy_hi
        have hle_lo : gridTime n hn x (le_of_lt hx) ≤ y := le_of_lt hy_lo
        have hle_hi : y ≤ gridTime n hn (x + 1) hx := le_of_lt hy_hi
        have huy : e y = α * (h x + θ) := by
          have := huy_of y hle_lo hle_hi
          rw [hhup] at this
          dsimp only [θ] at this ⊢
          rw [this]; ring
        have hmin_cell : intervalMin e y (gridTime n hn (x + 1) hx) =
            min (e y) (e (gridTime n hn (x + 1) hx)) := by
          dsimp [e]
          exact intervalMin_scaledContour_cell_left hn T hx hle_lo hle_hi
        have hmin_yu : intervalMin e y u =
            min (intervalMin e y (gridTime n hn (x + 1) hx))
              (intervalMin e (gridTime n hn (x + 1) hx) u) := by
          exact intervalMin_union_of_le e hle_hi
            (gridTime_mono hn hx (le_of_lt hkN) hkx')
        have hmin_eq : intervalMin e y u = e y := by
          have hle : α * (h x + θ) ≤ α * h i := by
            rw [hm, hhup]
            exact mul_le_mul_of_nonneg_left (by linarith [hθ1]) hα.le
          rw [hmin_yu, hmin_cell, hmin_xu, hux1, huy, ← hm, min_eq_left hle,
            min_eq_left hle]
        dsimp only [e, u] at hmin_eq huk huy ⊢
        rw [codingDist, intervalMin_comm, hmin_eq, huk, huy]
        have hθval : ((2 * n : ℕ) : ℝ) * (y : ℝ) - x = θ := rfl
        rw [hθval]
        ring
      · have hmi_le_nat : (T.1.contourHeights 0).getD i 0 ≤
            (T.1.contourHeights 0).getD (x + 1) 0 :=
          hi_min (x + 1) (Set.mem_uIcc.mpr (Or.inl ⟨le_rfl, hkx'⟩))
        have hmi_ne_nat : (T.1.contourHeights 0).getD i 0 ≠
            (T.1.contourHeights 0).getD (x + 1) 0 := by
          intro hEq
          apply hm
          dsimp [h]
          rw [hEq]
        have hm_le_nat : (T.1.contourHeights 0).getD i 0 ≤
            (T.1.contourHeights 0).getD x 0 := by
          rw [hup] at hmi_le_nat hmi_ne_nat
          omega
        have hm_le : h i ≤ h x := by
          dsimp [h]
          exact_mod_cast hm_le_nat
        refine ⟨α * (h k + h x - 2 * h i), α, ?_⟩
        intro y hy_lo hy_hi
        let θ : ℝ := ((2 * n : ℕ) : ℝ) * (y : ℝ) - x
        obtain ⟨hθ0, hθ1⟩ := hθ_props y hy_lo hy_hi
        have hle_lo : gridTime n hn x (le_of_lt hx) ≤ y := le_of_lt hy_lo
        have hle_hi : y ≤ gridTime n hn (x + 1) hx := le_of_lt hy_hi
        have huy : e y = α * (h x + θ) := by
          have := huy_of y hle_lo hle_hi
          rw [hhup] at this
          dsimp only [θ] at this ⊢
          rw [this]; ring
        have hmin_cell : intervalMin e y (gridTime n hn (x + 1) hx) =
            min (e y) (e (gridTime n hn (x + 1) hx)) := by
          dsimp [e]
          exact intervalMin_scaledContour_cell_left hn T hx hle_lo hle_hi
        have hmin_yu : intervalMin e y u =
            min (intervalMin e y (gridTime n hn (x + 1) hx))
              (intervalMin e (gridTime n hn (x + 1) hx) u) := by
          exact intervalMin_union_of_le e hle_hi
            (gridTime_mono hn hx (le_of_lt hkN) hkx')
        have hmin_eq : intervalMin e y u = α * h i := by
          rw [hmin_yu, hmin_cell, hmin_xu, hux1, huy, min_assoc]
          rw [min_eq_right hαm_le,
            min_eq_right (mul_le_mul_of_nonneg_left (by linarith [hm_le, hθ0]) hα.le)]
        dsimp only [e, u] at hmin_eq huk huy ⊢
        rw [codingDist, intervalMin_comm, hmin_eq, huk, huy]
        have hθval : ((2 * n : ℕ) : ℝ) * (y : ℝ) - x = θ := rfl
        rw [hθval]
        ring
    · have hhdown : h (x + 1) = h x - 1 := by
        dsimp [h]
        have hcast := congrArg (fun m : ℕ => (m : ℝ)) hdown
        have hgt : (1 : ℝ) ≤ ((T.1.contourHeights 0).getD x 0 : ℝ) := by
          have : 1 ≤ (T.1.contourHeights 0).getD x 0 := by omega
          exact_mod_cast this
        push_cast at hcast
        linarith
      refine ⟨α * (h k + h x - 2 * h i), -α, ?_⟩
      intro y hy_lo hy_hi
      let θ : ℝ := ((2 * n : ℕ) : ℝ) * (y : ℝ) - x
      obtain ⟨hθ0, hθ1⟩ := hθ_props y hy_lo hy_hi
      have hle_lo : gridTime n hn x (le_of_lt hx) ≤ y := le_of_lt hy_lo
      have hle_hi : y ≤ gridTime n hn (x + 1) hx := le_of_lt hy_hi
      have huy : e y = α * (h x - θ) := by
        have := huy_of y hle_lo hle_hi
        rw [hhdown] at this
        dsimp only [θ] at this ⊢
        rw [this]; ring
      have hmin_cell : intervalMin e y (gridTime n hn (x + 1) hx) =
          min (e y) (e (gridTime n hn (x + 1) hx)) := by
        dsimp [e]
        exact intervalMin_scaledContour_cell_left hn T hx hle_lo hle_hi
      have hmin_yu : intervalMin e y u =
          min (intervalMin e y (gridTime n hn (x + 1) hx))
            (intervalMin e (gridTime n hn (x + 1) hx) u) := by
        exact intervalMin_union_of_le e hle_hi
          (gridTime_mono hn hx (le_of_lt hkN) hkx')
      have hmin_eq : intervalMin e y u = α * h i := by
        have hle : α * h i ≤ α * (h x - θ) := by
          have hm1 : h i ≤ h x - θ := by linarith [hm_le_hx1, hhdown, hθ1]
          exact mul_le_mul_of_nonneg_left hm1 hα.le
        rw [hmin_yu, hmin_cell, hmin_xu, hux1, huy, min_assoc]
        rw [min_eq_right hαm_le, min_eq_right hle]
      dsimp only [e, u] at hmin_eq huk huy ⊢
      rw [codingDist, intervalMin_comm, hmin_eq, huk, huy]
      have hθval : ((2 * n : ℕ) : ℝ) * (y : ℝ) - x = θ := rfl
      rw [hθval]
      ring
  · obtain ⟨i, hi_mem, hi_min⟩ := exists_grid_min T hkx
    have hmin_ux : intervalMin e u (gridTime n hn x (le_of_lt hx)) = α * h i := by
      dsimp [e, α, h, u]
      exact intervalMin_scaledContour_grid hn T (le_of_lt hkN) (le_of_lt hx) hkx hi_mem hi_min
    have hm_le_hx : h i ≤ h x := by
      have := hi_min x (Set.mem_uIcc.mpr (Or.inl ⟨hkx, le_rfl⟩))
      dsimp [h]
      exact_mod_cast this
    have hαm_le : α * h i ≤ α * h x := mul_le_mul_of_nonneg_left hm_le_hx hα.le
    rcases hstep with hup | hdown
    · have hhup : h (x + 1) = h x + 1 := by
        dsimp [h]
        have := congrArg (fun m : ℕ => (m : ℝ)) hup
        simpa [Nat.cast_add, Nat.cast_one] using this
      refine ⟨α * (h k + h x - 2 * h i), α, ?_⟩
      intro y hy_lo hy_hi
      let θ : ℝ := ((2 * n : ℕ) : ℝ) * (y : ℝ) - x
      obtain ⟨hθ0, hθ1⟩ := hθ_props y hy_lo hy_hi
      have hle_lo : gridTime n hn x (le_of_lt hx) ≤ y := le_of_lt hy_lo
      have hle_hi : y ≤ gridTime n hn (x + 1) hx := le_of_lt hy_hi
      have huy : e y = α * (h x + θ) := by
        have := huy_of y hle_lo hle_hi
        rw [hhup] at this
        dsimp only [θ] at this ⊢
        rw [this]; ring
      have hmin_cell : intervalMin e (gridTime n hn x (le_of_lt hx)) y =
          min (e (gridTime n hn x (le_of_lt hx))) (e y) := by
        dsimp [e]
        exact intervalMin_scaledContour_cell_right hn T hx hle_lo hle_hi
      have hmin_uy : intervalMin e u y =
          min (intervalMin e u (gridTime n hn x (le_of_lt hx)))
            (intervalMin e (gridTime n hn x (le_of_lt hx)) y) := by
        exact intervalMin_union_of_le e
          (gridTime_mono hn (le_of_lt hkN) (le_of_lt hx) hkx) hle_lo
      have hmin_eq : intervalMin e u y = α * h i := by
        rw [hmin_uy, hmin_ux, hmin_cell, hux, huy, ← min_assoc]
        rw [min_eq_left hαm_le,
          min_eq_left (mul_le_mul_of_nonneg_left (by linarith [hθ0]) hα.le)]
      dsimp only [e, u] at hmin_eq huk huy ⊢
      rw [codingDist, hmin_eq, huk, huy]
      have hθval : ((2 * n : ℕ) : ℝ) * (y : ℝ) - x = θ := rfl
      rw [hθval]
      ring
    · have hhdown : h (x + 1) = h x - 1 := by
        dsimp [h]
        have hcast := congrArg (fun m : ℕ => (m : ℝ)) hdown
        have hgt : (1 : ℝ) ≤ ((T.1.contourHeights 0).getD x 0 : ℝ) := by
          have : 1 ≤ (T.1.contourHeights 0).getD x 0 := by omega
          exact_mod_cast this
        push_cast at hcast
        linarith
      by_cases hm : h i = h x
      · refine ⟨α * (h k - h x), α, ?_⟩
        intro y hy_lo hy_hi
        let θ : ℝ := ((2 * n : ℕ) : ℝ) * (y : ℝ) - x
        obtain ⟨hθ0, hθ1⟩ := hθ_props y hy_lo hy_hi
        have hle_lo : gridTime n hn x (le_of_lt hx) ≤ y := le_of_lt hy_lo
        have hle_hi : y ≤ gridTime n hn (x + 1) hx := le_of_lt hy_hi
        have huy : e y = α * (h x - θ) := by
          have := huy_of y hle_lo hle_hi
          rw [hhdown] at this
          dsimp only [θ] at this ⊢
          rw [this]; ring
        have hmin_cell : intervalMin e (gridTime n hn x (le_of_lt hx)) y =
            min (e (gridTime n hn x (le_of_lt hx))) (e y) := by
          dsimp [e]
          exact intervalMin_scaledContour_cell_right hn T hx hle_lo hle_hi
        have hmin_uy : intervalMin e u y =
            min (intervalMin e u (gridTime n hn x (le_of_lt hx)))
              (intervalMin e (gridTime n hn x (le_of_lt hx)) y) := by
          exact intervalMin_union_of_le e
            (gridTime_mono hn (le_of_lt hkN) (le_of_lt hx) hkx) hle_lo
        have hmin_eq : intervalMin e u y = e y := by
          have hle1 : α * (h x - θ) ≤ α * h x :=
            mul_le_mul_of_nonneg_left (by linarith [hθ0]) hα.le
          have hle2 : α * (h x - θ) ≤ α * h i := by
            rw [hm]; exact hle1
          rw [hmin_uy, hmin_ux, hmin_cell, hux, huy]
          rw [min_eq_right hle1, min_eq_right hle2]
        dsimp only [e, u] at hmin_eq huk huy ⊢
        rw [codingDist, hmin_eq, huk, huy]
        have hθval : ((2 * n : ℕ) : ℝ) * (y : ℝ) - x = θ := rfl
        rw [hθval]
        ring
      · have hmi_le_nat : (T.1.contourHeights 0).getD i 0 ≤
            (T.1.contourHeights 0).getD x 0 :=
          hi_min x (Set.mem_uIcc.mpr (Or.inl ⟨hkx, le_rfl⟩))
        have hmi_ne_nat : (T.1.contourHeights 0).getD i 0 ≠
            (T.1.contourHeights 0).getD x 0 := by
          intro hEq
          apply hm
          dsimp [h]
          rw [hEq]
        have hm_le_nat : (T.1.contourHeights 0).getD i 0 + 1 ≤
            (T.1.contourHeights 0).getD x 0 := by omega
        have hm_le : h i ≤ h x - 1 := by
          dsimp [h]
          have hcast : ((T.1.contourHeights 0).getD i 0 : ℝ) + 1 ≤
              ((T.1.contourHeights 0).getD x 0 : ℝ) := by exact_mod_cast hm_le_nat
          linarith
        refine ⟨α * (h k + h x - 2 * h i), -α, ?_⟩
        intro y hy_lo hy_hi
        let θ : ℝ := ((2 * n : ℕ) : ℝ) * (y : ℝ) - x
        obtain ⟨hθ0, hθ1⟩ := hθ_props y hy_lo hy_hi
        have hle_lo : gridTime n hn x (le_of_lt hx) ≤ y := le_of_lt hy_lo
        have hle_hi : y ≤ gridTime n hn (x + 1) hx := le_of_lt hy_hi
        have huy : e y = α * (h x - θ) := by
          have := huy_of y hle_lo hle_hi
          rw [hhdown] at this
          dsimp only [θ] at this ⊢
          rw [this]; ring
        have hmin_cell : intervalMin e (gridTime n hn x (le_of_lt hx)) y =
            min (e (gridTime n hn x (le_of_lt hx))) (e y) := by
          dsimp [e]
          exact intervalMin_scaledContour_cell_right hn T hx hle_lo hle_hi
        have hmin_uy : intervalMin e u y =
            min (intervalMin e u (gridTime n hn x (le_of_lt hx)))
              (intervalMin e (gridTime n hn x (le_of_lt hx)) y) := by
          exact intervalMin_union_of_le e
            (gridTime_mono hn (le_of_lt hkN) (le_of_lt hx) hkx) hle_lo
        have hmin_eq : intervalMin e u y = α * h i := by
          have hle2 : α * h i ≤ α * (h x - θ) :=
            mul_le_mul_of_nonneg_left (by linarith [hm_le, hθ1]) hα.le
          rw [hmin_uy, hmin_ux, hmin_cell, hux, huy, ← min_assoc]
          rw [min_eq_left hαm_le, min_eq_left hle2]
        dsimp only [e, u] at hmin_eq huk huy ⊢
        rw [codingDist, hmin_eq, huk, huy]
        have hθval : ((2 * n : ℕ) : ℝ) * (y : ℝ) - x = θ := rfl
        rw [hθval]
        ring

private lemma eq_affine_on_cell {n : ℕ} (hn : 1 ≤ n) {x : ℕ} (hx : x < 2 * n)
    (f : I → ℝ) (hf : Continuous f) {a b : ℝ}
    (hint : ∀ y : I, gridTime n hn x (le_of_lt hx) < y →
      y < gridTime n hn (x + 1) hx →
      f y = a + b * (((2 * n : ℕ) : ℝ) * (y : ℝ) - x)) :
    ∀ y : I, gridTime n hn x (le_of_lt hx) ≤ y → y ≤ gridTime n hn (x + 1) hx →
      f y = (1 - (((2 * n : ℕ) : ℝ) * (y : ℝ) - x)) *
          f (gridTime n hn x (le_of_lt hx)) +
        (((2 * n : ℕ) : ℝ) * (y : ℝ) - x) *
          f (gridTime n hn (x + 1) hx) := by
  let L : I := gridTime n hn x (le_of_lt hx)
  let R : I := gridTime n hn (x + 1) hx
  let θfun : I → ℝ := fun y => ((2 * n : ℕ) : ℝ) * (y : ℝ) - x
  have hle : L ≤ R := gridTime_mono hn (le_of_lt hx) hx (Nat.le_succ x)
  have hne : L ≠ R := by
    intro hEq
    have hval := congrArg (fun t : I => (t : ℝ)) hEq
    change (x : ℝ) / ((2 * n : ℕ) : ℝ) = ((x + 1 : ℕ) : ℝ) / ((2 * n : ℕ) : ℝ) at hval
    have hM : ((2 * n : ℕ) : ℝ) ≠ 0 := by positivity
    have h1 := (div_eq_div_iff hM hM).mp hval
    have hcast : ((x + 1 : ℕ) : ℝ) = (x : ℝ) + 1 := by push_cast; ring
    rw [hcast] at h1
    have h2 := mul_right_cancel₀ hM h1
    linarith
  have hθfun_cont : Continuous θfun := by
    dsimp [θfun]
    fun_prop
  have hLθ : θfun L = 0 := by
    dsimp [L, θfun]
    rw [mul_gridTime n hn x (le_of_lt hx)]
    ring
  have hRθ : θfun R = 1 := by
    dsimp [R, θfun]
    rw [mul_gridTime n hn (x + 1) hx]
    push_cast
    ring
  have hg_cont : Continuous (fun y : I => f y - (a + b * θfun y)) :=
    hf.sub (continuous_const.add (continuous_const.mul hθfun_cont))
  have hg_zero : ∀ y ∈ Set.Ioo L R, f y - (a + b * θfun y) = 0 := by
    intro y hy
    dsimp [L, R] at hy
    rw [hint y hy.1 hy.2]
    ring
  have hclosure : Set.EqOn (fun y : I => f y - (a + b * θfun y)) (fun _ => 0)
      (closure (Set.Ioo L R)) :=
    Set.EqOn.closure hg_zero hg_cont continuous_const
  rw [closure_Ioo hne] at hclosure
  have hEq : ∀ y ∈ Set.Icc L R, f y = a + b * θfun y := by
    intro y hy
    have := hclosure hy
    exact sub_eq_zero.mp this
  have ha : a = f L := by
    have hLval := hEq L (Set.left_mem_Icc.mpr hle)
    rw [hLθ] at hLval
    linarith
  have hb : b = f R - f L := by
    have hRval := hEq R (Set.right_mem_Icc.mpr hle)
    rw [hRθ] at hRval
    have hLval := hEq L (Set.left_mem_Icc.mpr hle)
    rw [hLθ] at hLval
    linarith
  intro y hylo hyhi
  have hy : y ∈ Set.Icc L R := ⟨hylo, hyhi⟩
  have hval := hEq y hy
  rw [hval, ha, hb]
  ring

private lemma codingDist_scaledContour_cell_eq {n : ℕ} (hn : 1 ≤ n)
    (T : IncrementTreeWithEdges n) {k : ℕ} (hkN : k < 2 * n)
    {x : ℕ} (hx : x < 2 * n) :
    ∀ y : I, gridTime n hn x (le_of_lt hx) ≤ y → y ≤ gridTime n hn (x + 1) hx →
      codingDist T.scaledContour (gridTime n hn k (le_of_lt hkN)) y =
        (1 - (((2 * n : ℕ) : ℝ) * (y : ℝ) - x)) *
            codingDist T.scaledContour (gridTime n hn k (le_of_lt hkN))
              (gridTime n hn x (le_of_lt hx)) +
          (((2 * n : ℕ) : ℝ) * (y : ℝ) - x) *
            codingDist T.scaledContour (gridTime n hn k (le_of_lt hkN))
              (gridTime n hn (x + 1) hx) := by
  generalize hg : T.scaledContour = g
  obtain ⟨a, b, hab⟩ := codingDist_scaledContour_cell_affine hn T hkN hx
  rw [hg] at hab
  have hcont : Continuous (fun y : I =>
      codingDist g (gridTime n hn k (le_of_lt hkN)) y) :=
    (continuous_codingDist g).comp (continuous_const.prodMk continuous_id)
  exact eq_affine_on_cell (a := a) (b := b) hn hx _ hcont hab

private lemma scaledLabels_cell {n : ℕ} (hn : 1 ≤ n) (T : IncrementTreeWithEdges n)
    {x : ℕ} (hx : x < 2 * n) {y : I}
    (hlo : gridTime n hn x (le_of_lt hx) ≤ y)
    (hhi : y ≤ gridTime n hn (x + 1) hx) :
    T.scaledLabels y =
      (1 - (((2 * n : ℕ) : ℝ) * (y : ℝ) - x)) *
          T.scaledLabels (gridTime n hn x (le_of_lt hx)) +
        (((2 * n : ℕ) : ℝ) * (y : ℝ) - x) *
          T.scaledLabels (gridTime n hn (x + 1) hx) := by
  set factor : ℝ := (9 / (8 * n) : ℝ) ^ (1 / 4 : ℝ) with hfactor
  let a : ℕ → ℝ := fun i => ((T.1.contourLabels 0).getD i 0 : ℝ)
  have hlo' : (x : ℝ) ≤ ((2 * n : ℕ) : ℝ) * (y : ℝ) :=
    (gridTime_le_iff' hn (le_of_lt hx)).mp hlo
  have hhi' : ((2 * n : ℕ) : ℝ) * (y : ℝ) ≤ (x : ℝ) + 1 := by
    have h := (le_gridTime_iff' hn hx).mp hhi
    have hcast : ((x + 1 : ℕ) : ℝ) = (x : ℝ) + 1 := by push_cast; ring
    linarith
  have hcell := interpolate_eq_comb (N := 2 * n) a hx hlo' hhi'
  have hscaled_y : T.scaledLabels y = factor * interpolate (2 * n) a y := by
    rw [IncrementTreeWithEdges.scaledLabels]
    rfl
  have hscaled_x : T.scaledLabels (gridTime n hn x (le_of_lt hx)) = factor * a x := by
    rw [IncrementTreeWithEdges.scaledLabels_apply_of_eq T (le_of_lt hx)
      (mul_gridTime n hn x (le_of_lt hx))]
  have hscaled_x1 : T.scaledLabels (gridTime n hn (x + 1) hx) = factor * a (x + 1) := by
    rw [IncrementTreeWithEdges.scaledLabels_apply_of_eq T hx (mul_gridTime n hn (x + 1) hx)]
  rw [hscaled_y, hscaled_x, hscaled_x1, hcell]
  ring

private lemma codingDist_gridTime_mod {n : ℕ} (hn : 1 ≤ n) (T : IncrementTreeWithEdges n)
    {k : ℕ} (hk : k ≤ 2 * n) (i : ℕ) (hi : i ≤ 2 * n) :
    codingDist T.scaledContour (gridTime n hn k hk) (gridTime n hn i hi) =
      codingDist T.scaledContour (gridTime n hn k hk)
        (gridTime n hn (i % (2 * n)) (Nat.le_of_lt (Nat.mod_lt _ (by omega)))) := by
  have hm : 0 < 2 * n := by omega
  by_cases hlt : i < 2 * n
  · have hmod : i % (2 * n) = i := Nat.mod_eq_of_lt hlt
    have hgrid : gridTime n hn i hi =
        gridTime n hn (i % (2 * n)) (le_of_lt (Nat.mod_lt _ hm)) :=
      gridTime_congr hn hi _ hmod.symm
    rw [hgrid]
  · have hieq : i = 2 * n := by omega
    have hmod0 : i % (2 * n) = 0 := by simp [hieq]
    have hi1 : gridTime n hn i hi = (1 : I) := gridTime_eq_one hn hi hieq
    have h0 : gridTime n hn (i % (2 * n)) (le_of_lt (Nat.mod_lt _ hm)) = (0 : I) := by
      rw [gridTime_congr hn _ (by omega) hmod0, gridTime_eq_zero hn (by omega)]
    rw [hi1, h0]
    exact (codingDist_zero_one_of_mem (IncrementTreeWithEdges.scaledCode_mem_codeBase T)
      (gridTime n hn k hk)).symm

private lemma scaledLabels_grid_mod {n : ℕ} (hn : 1 ≤ n) (T : IncrementTreeWithEdges n)
    (i : ℕ) (hi : i ≤ 2 * n) :
    T.scaledLabels (gridTime n hn i hi) =
      T.scaledLabels (gridTime n hn (i % (2 * n))
        (Nat.le_of_lt (Nat.mod_lt _ (by omega)))) := by
  have hm : 0 < 2 * n := by omega
  by_cases hlt : i < 2 * n
  · have hmod : i % (2 * n) = i := Nat.mod_eq_of_lt hlt
    exact congrArg T.scaledLabels (gridTime_congr hn hi _ hmod.symm)
  · have hieq : i = 2 * n := by omega
    have hmod0 : i % (2 * n) = 0 := by simp [hieq]
    have hi1 : gridTime n hn i hi = (1 : I) := gridTime_eq_one hn hi hieq
    have h0 : gridTime n hn (i % (2 * n)) (le_of_lt (Nat.mod_lt _ hm)) = (0 : I) := by
      rw [gridTime_congr hn _ (by omega) hmod0, gridTime_eq_zero hn (by omega)]
    rw [hi1, h0, scaledLabels_one_of_eq T, scaledLabels_zero_of_eq hn T]

private lemma grid_codingDist_contour_mod {n : ℕ} (hn : 1 ≤ n) (T : IncrementTreeWithEdges n)
    (k : ℕ) (hk : k ≤ 2 * n) (j : ℕ) (hj : j ≤ 2 * n) :
    codingDist T.scaledContour (gridTime n hn k hk)
        (gridTime n hn ((k + j) % (2 * n)) (Nat.le_of_lt (Nat.mod_lt _ (by omega)))) =
      (IncrementTreeWithEdges.shift^[k] T).scaledContour (gridTime n hn j hj) := by
  rw [← circularShift_gridTime n hn k hk j hj]
  exact grid_codingDist_contour hn T k hk j hj

private lemma grid_labels_mod {n : ℕ} (hn : 1 ≤ n) (T : IncrementTreeWithEdges n)
    (k : ℕ) (hk : k ≤ 2 * n) (j : ℕ) (hj : j ≤ 2 * n) :
    T.scaledLabels (gridTime n hn ((k + j) % (2 * n))
        (Nat.le_of_lt (Nat.mod_lt _ (by omega)))) - T.scaledLabels (gridTime n hn k hk) =
      (IncrementTreeWithEdges.shift^[k] T).scaledLabels (gridTime n hn j hj) := by
  rw [← circularShift_gridTime n hn k hk j hj]
  exact grid_labels hn T k hk j hj

private lemma cell_interp_of_interior {n : ℕ} (hn : 1 ≤ n) {j : ℕ} (hj : j < 2 * n)
    {f : I → ℝ}
    (hint : ∀ s : I, gridTime n hn j (le_of_lt hj) < s → s < gridTime n hn (j + 1) hj →
      f s = (1 - (((2 * n : ℕ) : ℝ) * (s : ℝ) - j)) * f (gridTime n hn j (le_of_lt hj)) +
        (((2 * n : ℕ) : ℝ) * (s : ℝ) - j) * f (gridTime n hn (j + 1) hj)) :
    ∀ s : I, gridTime n hn j (le_of_lt hj) ≤ s → s ≤ gridTime n hn (j + 1) hj →
      f s = (1 - (((2 * n : ℕ) : ℝ) * (s : ℝ) - j)) * f (gridTime n hn j (le_of_lt hj)) +
        (((2 * n : ℕ) : ℝ) * (s : ℝ) - j) * f (gridTime n hn (j + 1) hj) := by
  intro s hlo hhi
  by_cases hleft : s = gridTime n hn j (le_of_lt hj)
  · subst hleft
    have hθ0 : ((2 * n : ℕ) : ℝ) * (gridTime n hn j (le_of_lt hj) : ℝ) - j = 0 := by
      rw [mul_gridTime]; ring
    rw [hθ0]
    ring
  · by_cases hright : s = gridTime n hn (j + 1) hj
    · subst hright
      have hθ1 : ((2 * n : ℕ) : ℝ) * (gridTime n hn (j + 1) hj : ℝ) - j = 1 := by
        rw [mul_gridTime]
        push_cast
        ring
      rw [hθ1]
      ring
    · have hlt : gridTime n hn j (le_of_lt hj) < s :=
        lt_of_le_of_ne hlo (Ne.symm hleft)
      have hgt : s < gridTime n hn (j + 1) hj := lt_of_le_of_ne hhi hright
      exact hint s hlt hgt

private lemma rerootCode_fst_grid {n : ℕ} (hn : 1 ≤ n) (T : IncrementTreeWithEdges n)
    {k : ℕ} (hk : k ≤ 2 * n) {j : ℕ} (hj : j ≤ 2 * n) :
    (rerootCode (gridTime n hn k hk) T.scaledCode).1 (gridTime n hn j hj) =
      (IncrementTreeWithEdges.shift^[k] T).scaledContour (gridTime n hn j hj) := by
  rw [rerootCode_fst_apply (IncrementTreeWithEdges.scaledCode_mem_codeBase T) _ _]
  dsimp [IncrementTreeWithEdges.scaledCode]
  exact grid_codingDist_contour hn T k hk j hj

private lemma rerootCode_snd_grid {n : ℕ} (hn : 1 ≤ n) (T : IncrementTreeWithEdges n)
    {k : ℕ} (hk : k ≤ 2 * n) {j : ℕ} (hj : j ≤ 2 * n) :
    (rerootCode (gridTime n hn k hk) T.scaledCode).2 (gridTime n hn j hj) =
      (IncrementTreeWithEdges.shift^[k] T).scaledLabels (gridTime n hn j hj) := by
  rw [rerootCode_snd_apply (IncrementTreeWithEdges.scaledCode_mem_codeBase T) _ _]
  dsimp [IncrementTreeWithEdges.scaledCode]
  exact grid_labels hn T k hk j hj

private lemma rerootCode_contour_cell_interior {n : ℕ} (hn : 1 ≤ n)
    (T : IncrementTreeWithEdges n) {k : ℕ} (hkN : k < 2 * n)
    {j : ℕ} (hj : j < 2 * n) {s : I}
    (hlo : gridTime n hn j (le_of_lt hj) < s)
    (hhi : s < gridTime n hn (j + 1) hj) :
    (rerootCode (gridTime n hn k (le_of_lt hkN)) T.scaledCode).1 s =
      (1 - (((2 * n : ℕ) : ℝ) * (s : ℝ) - j)) *
          (rerootCode (gridTime n hn k (le_of_lt hkN)) T.scaledCode).1
            (gridTime n hn j (le_of_lt hj)) +
        (((2 * n : ℕ) : ℝ) * (s : ℝ) - j) *
          (rerootCode (gridTime n hn k (le_of_lt hkN)) T.scaledCode).1
            (gridTime n hn (j + 1) hj) := by
  let u : I := gridTime n hn k (le_of_lt hkN)
  let x : ℕ := (k + j) % (2 * n)
  have hx : x < 2 * n := Nat.mod_lt _ (by omega)
  let y : I := circularShift u s
  let θ : ℝ := ((2 * n : ℕ) : ℝ) * (s : ℝ) - j
  let U := IncrementTreeWithEdges.shift^[k] T
  have hmem := IncrementTreeWithEdges.scaledCode_mem_codeBase T
  have hc := circularShift_cell_coord hn k (le_of_lt hkN) j hj (le_of_lt hlo) hhi x rfl
  have hθval : ((2 * n : ℕ) : ℝ) * (y : ℝ) - x = θ := by
    dsimp [y, θ, u]
    linarith
  have hbounds := circularShift_grid_cell hn k (le_of_lt hkN) j hj (le_of_lt hlo) hhi x rfl hx
  obtain ⟨hy_lo, hy_hi⟩ := hbounds
  have hcell := codingDist_scaledContour_cell_eq hn T hkN hx y hy_lo hy_hi
  have hcell' : codingDist T.scaledContour u y =
      (1 - θ) * codingDist T.scaledContour u (gridTime n hn x (le_of_lt hx)) +
        θ * codingDist T.scaledContour u (gridTime n hn (x + 1) hx) := by
    rw [hcell, hθval]
  have hx_val : codingDist T.scaledContour u (gridTime n hn x (le_of_lt hx)) =
      U.scaledContour (gridTime n hn j (le_of_lt hj)) := by
    have hcirc := circularShift_gridTime n hn k (le_of_lt hkN) j (le_of_lt hj)
    rw [← hcirc]
    exact grid_codingDist_contour hn T k (le_of_lt hkN) j (le_of_lt hj)
  have hx1_val : codingDist T.scaledContour u (gridTime n hn (x + 1) hx) =
      U.scaledContour (gridTime n hn (j + 1) hj) := by
    have h1 := codingDist_gridTime_mod hn T (le_of_lt hkN) (x + 1) hx
    have hmod : (x + 1) % (2 * n) = (k + (j + 1)) % (2 * n) := by
      dsimp [x]
      rw [Nat.mod_add_mod]
      congr 1
    have hgrid_eq : gridTime n hn ((x + 1) % (2 * n))
          (Nat.le_of_lt (Nat.mod_lt _ (by omega))) =
        gridTime n hn ((k + (j + 1)) % (2 * n))
          (Nat.le_of_lt (Nat.mod_lt _ (by omega))) :=
      gridTime_congr hn _ _ hmod
    rw [h1, congrArg (codingDist T.scaledContour u) hgrid_eq]
    have hcirc := circularShift_gridTime n hn k (le_of_lt hkN) (j + 1) (by omega)
    rw [← hcirc]
    exact grid_codingDist_contour hn T k (le_of_lt hkN) (j + 1) (by omega)
  have hrer_s : (rerootCode (gridTime n hn k (le_of_lt hkN)) T.scaledCode).1 s =
      codingDist T.scaledContour (gridTime n hn k (le_of_lt hkN))
        (circularShift (gridTime n hn k (le_of_lt hkN)) s) := by
    have h := rerootCode_fst_apply hmem u s
    dsimp [IncrementTreeWithEdges.scaledCode, u, y] at h
    exact h
  dsimp [y, u, θ] at hcell' hx_val hx1_val ⊢
  rw [hrer_s, hcell', hx_val, hx1_val]
  rw [← rerootCode_fst_grid hn T (le_of_lt hkN) (le_of_lt hj),
    ← rerootCode_fst_grid hn T (le_of_lt hkN) hj]

private lemma rerootCode_label_cell_interior {n : ℕ} (hn : 1 ≤ n)
    (T : IncrementTreeWithEdges n) {k : ℕ} (hkN : k < 2 * n)
    {j : ℕ} (hj : j < 2 * n) {s : I}
    (hlo : gridTime n hn j (le_of_lt hj) < s)
    (hhi : s < gridTime n hn (j + 1) hj) :
    (rerootCode (gridTime n hn k (le_of_lt hkN)) T.scaledCode).2 s =
      (1 - (((2 * n : ℕ) : ℝ) * (s : ℝ) - j)) *
          (rerootCode (gridTime n hn k (le_of_lt hkN)) T.scaledCode).2
            (gridTime n hn j (le_of_lt hj)) +
        (((2 * n : ℕ) : ℝ) * (s : ℝ) - j) *
          (rerootCode (gridTime n hn k (le_of_lt hkN)) T.scaledCode).2
            (gridTime n hn (j + 1) hj) := by
  let u : I := gridTime n hn k (le_of_lt hkN)
  let x : ℕ := (k + j) % (2 * n)
  have hx : x < 2 * n := Nat.mod_lt _ (by omega)
  let y : I := circularShift u s
  let θ : ℝ := ((2 * n : ℕ) : ℝ) * (s : ℝ) - j
  let U := IncrementTreeWithEdges.shift^[k] T
  have hmem := IncrementTreeWithEdges.scaledCode_mem_codeBase T
  have hc := circularShift_cell_coord hn k (le_of_lt hkN) j hj (le_of_lt hlo) hhi x rfl
  have hθval : ((2 * n : ℕ) : ℝ) * (y : ℝ) - x = θ := by
    dsimp [y, θ, u]
    linarith
  have hbounds := circularShift_grid_cell hn k (le_of_lt hkN) j hj (le_of_lt hlo) hhi x rfl hx
  obtain ⟨hy_lo, hy_hi⟩ := hbounds
  have hcell := scaledLabels_cell hn T hx hy_lo hy_hi
  have hcell' : T.scaledLabels y =
      (1 - θ) * T.scaledLabels (gridTime n hn x (le_of_lt hx)) +
        θ * T.scaledLabels (gridTime n hn (x + 1) hx) := by
    rw [hcell, hθval]
  have hx_val : T.scaledLabels (gridTime n hn x (le_of_lt hx)) - T.scaledLabels u =
      U.scaledLabels (gridTime n hn j (le_of_lt hj)) := by
    have hcirc := circularShift_gridTime n hn k (le_of_lt hkN) j (le_of_lt hj)
    rw [← hcirc]
    exact grid_labels hn T k (le_of_lt hkN) j (le_of_lt hj)
  have hx1_val : T.scaledLabels (gridTime n hn (x + 1) hx) - T.scaledLabels u =
      U.scaledLabels (gridTime n hn (j + 1) hj) := by
    have h1 := scaledLabels_grid_mod hn T (x + 1) hx
    have hmod : (x + 1) % (2 * n) = (k + (j + 1)) % (2 * n) := by
      dsimp [x]
      rw [Nat.mod_add_mod]
      congr 1
    have hgrid_eq : gridTime n hn ((x + 1) % (2 * n))
          (Nat.le_of_lt (Nat.mod_lt _ (by omega))) =
        gridTime n hn ((k + (j + 1)) % (2 * n))
          (Nat.le_of_lt (Nat.mod_lt _ (by omega))) :=
      gridTime_congr hn _ _ hmod
    rw [h1, congrArg T.scaledLabels hgrid_eq]
    have hcirc := circularShift_gridTime n hn k (le_of_lt hkN) (j + 1) (by omega)
    rw [← hcirc]
    exact grid_labels hn T k (le_of_lt hkN) (j + 1) (by omega)
  have hrer_s : (rerootCode (gridTime n hn k (le_of_lt hkN)) T.scaledCode).2 s =
      T.scaledLabels (circularShift (gridTime n hn k (le_of_lt hkN)) s) -
        T.scaledLabels (gridTime n hn k (le_of_lt hkN)) := by
    have h := rerootCode_snd_apply hmem u s
    dsimp [IncrementTreeWithEdges.scaledCode, u, y] at h
    exact h
  have hcalc : T.scaledLabels y - T.scaledLabels u =
      (1 - θ) * (T.scaledLabels (gridTime n hn x (le_of_lt hx)) - T.scaledLabels u) +
        θ * (T.scaledLabels (gridTime n hn (x + 1) hx) - T.scaledLabels u) := by
    rw [hcell']
    ring
  dsimp [y, u, θ] at hcalc hx_val hx1_val ⊢
  rw [hrer_s, hcalc, hx_val, hx1_val]
  rw [← rerootCode_snd_grid hn T (le_of_lt hkN) (le_of_lt hj),
    ← rerootCode_snd_grid hn T (le_of_lt hkN) hj]

private lemma codingDist_zero (s t : I) : codingDist (0 : C(I, ℝ)) s t = 0 := by
  have hmin : intervalMin (0 : C(I, ℝ)) s t = 0 := by
    apply le_antisymm
    · calc intervalMin (0 : C(I, ℝ)) s t ≤ (0 : C(I, ℝ)) s := intervalMin_le_left _ _ _
        _ = 0 := rfl
    · apply le_intervalMin
      intro r _
      exact le_rfl
  simp [codingDist, hmin]

private lemma codingDist_zero_left_of_mem {p : C(I, ℝ) × C(I, ℝ)} (hp : p ∈ codeBase) (s : I) :
    codingDist p.1 0 s = p.1 s := by
  rcases hp with ⟨hnn, h0, -, -, -⟩
  have hmin : intervalMin p.1 0 s = 0 := by
    apply le_antisymm
    · calc intervalMin p.1 0 s ≤ p.1 0 := intervalMin_le_left p.1 0 s
        _ = 0 := h0
    · apply le_intervalMin
      intro r _
      exact hnn r
  simp [codingDist, h0, hmin]

private lemma codingDist_one_left_of_mem {p : C(I, ℝ) × C(I, ℝ)} (hp : p ∈ codeBase) (s : I) :
    codingDist p.1 1 s = p.1 s := by
  rw [codingDist_comm]
  rcases hp with ⟨hnn, -, h1, -, -⟩
  have hmin : intervalMin p.1 s 1 = 0 := by
    apply le_antisymm
    · calc intervalMin p.1 s 1 ≤ p.1 1 := intervalMin_le_right p.1 s 1
        _ = 0 := h1
    · apply le_intervalMin
      intro r _
      exact hnn r
  simp [codingDist, h1, hmin]

private lemma circularShift_zero_of_lt_one {s : I} (hs : (s : ℝ) < 1) :
    circularShift (0 : I) s = s := by
  apply Subtype.ext
  change Int.fract (((0 : I) : ℝ) + (s : ℝ)) = (s : ℝ)
  have h0 : ((0 : I) : ℝ) = 0 := rfl
  rw [h0, zero_add]
  exact Int.fract_eq_self.mpr ⟨s.property.1, hs⟩

private lemma circularShift_zero_one : circularShift (0 : I) (1 : I) = (0 : I) := by
  apply Subtype.ext
  change Int.fract (((0 : I) : ℝ) + ((1 : I) : ℝ)) = ((0 : I) : ℝ)
  simp

private lemma circularShift_one_eq_zero (s : I) :
    circularShift (1 : I) s = circularShift (0 : I) s := by
  apply Subtype.ext
  change Int.fract (((1 : I) : ℝ) + (s : ℝ)) = Int.fract (((0 : I) : ℝ) + (s : ℝ))
  have h1 : ((1 : I) : ℝ) = 1 := rfl
  have h0 : ((0 : I) : ℝ) = 0 := rfl
  rw [h1, h0, zero_add]
  exact Int.fract_one_add (s : ℝ)

private lemma labels_circularShift_zero_of_mem {p : C(I, ℝ) × C(I, ℝ)} (hp : p ∈ codeBase) (s : I) :
    p.2 (circularShift (0 : I) s) - p.2 0 = p.2 s := by
  rcases hp with ⟨-, -, -, hz0, hz1⟩
  by_cases hs1 : (s : ℝ) = 1
  · have hseq : s = (1 : I) := Subtype.ext hs1
    rw [hseq, circularShift_zero_one, hz0, hz1]
    ring
  · have hslt : (s : ℝ) < 1 := lt_of_le_of_ne (unitInterval.le_one s) hs1
    rw [circularShift_zero_of_lt_one hslt, hz0]
    ring

private lemma labels_circularShift_one_of_mem {p : C(I, ℝ) × C(I, ℝ)} (hp : p ∈ codeBase) (s : I) :
    p.2 (circularShift (1 : I) s) - p.2 1 = p.2 s := by
  have h := labels_circularShift_zero_of_mem hp s
  rw [circularShift_one_eq_zero]
  rw [show p.2 1 = p.2 0 from hp.2.2.2.2.trans hp.2.2.2.1.symm]
  exact h

private lemma codingDist_circularShift_zero_of_mem {p : C(I, ℝ) × C(I, ℝ)} (hp : p ∈ codeBase)
    (s : I) : codingDist p.1 0 (circularShift (0 : I) s) = p.1 s := by
  by_cases hs1 : (s : ℝ) = 1
  · have hseq : s = (1 : I) := Subtype.ext hs1
    rw [hseq, circularShift_zero_one, codingDist_zero_left_of_mem hp 0]
    rw [hp.2.1, hp.2.2.1]
  · have hslt : (s : ℝ) < 1 := lt_of_le_of_ne (unitInterval.le_one s) hs1
    rw [circularShift_zero_of_lt_one hslt]
    exact codingDist_zero_left_of_mem hp s

private lemma codingDist_circularShift_one_of_mem {p : C(I, ℝ) × C(I, ℝ)} (hp : p ∈ codeBase)
    (s : I) : codingDist p.1 1 (circularShift (1 : I) s) = p.1 s := by
  rw [circularShift_one_eq_zero]
  by_cases hs1 : (s : ℝ) = 1
  · have hseq : s = (1 : I) := Subtype.ext hs1
    rw [hseq, circularShift_zero_one, codingDist_one_left_of_mem hp 0]
    rw [hp.2.1, hp.2.2.1]
  · have hslt : (s : ℝ) < 1 := lt_of_le_of_ne (unitInterval.le_one s) hs1
    rw [circularShift_zero_of_lt_one hslt]
    exact codingDist_one_left_of_mem hp s

private lemma rerootCode_zero_eq_self {p : C(I, ℝ) × C(I, ℝ)} (hp : p ∈ codeBase) :
    rerootCode 0 p = p := by
  apply Prod.ext
  · ext s
    rw [rerootCode_fst_apply hp]
    exact codingDist_circularShift_zero_of_mem hp s
  · ext s
    rw [rerootCode_snd_apply hp]
    exact labels_circularShift_zero_of_mem hp s

private lemma rerootCode_one_eq_self {p : C(I, ℝ) × C(I, ℝ)} (hp : p ∈ codeBase) :
    rerootCode 1 p = p := by
  apply Prod.ext
  · ext s
    rw [rerootCode_fst_apply hp]
    exact codingDist_circularShift_one_of_mem hp s
  · ext s
    rw [rerootCode_snd_apply hp]
    exact labels_circularShift_one_of_mem hp s

/-- **Rerooting a finite tree at the corner `k` of its contour** reroots its rescaled code at the
time `k / (2 n)`. -/
theorem IncrementTreeWithEdges.rerootCode_scaledCode {n : ℕ} (T : IncrementTreeWithEdges n)
    {k : ℕ} (hk : k ≤ 2 * n) {u : I} (hu : ((2 * n : ℕ) : ℝ) * u = k) :
    rerootCode u T.scaledCode = (IncrementTreeWithEdges.shift^[k] T).scaledCode := by
  have hmem := IncrementTreeWithEdges.scaledCode_mem_codeBase T
  by_cases hn : 1 ≤ n
  · have hu_eq : u = gridTime n hn k hk := u_eq_gridTime hn hk hu
    rw [hu_eq]
    by_cases hk0 : k = 0
    · subst hk0
      have hgrid0 : gridTime n hn 0 hk = (0 : I) := gridTime_eq_zero hn hk
      rw [hgrid0, Function.iterate_zero, id_eq]
      exact rerootCode_zero_eq_self hmem
    · by_cases hkN : k = 2 * n
      · subst hkN
        have hgrid1 : gridTime n hn (2 * n) hk = (1 : I) := gridTime_eq_one hn hk rfl
        have hshiftN : IncrementTreeWithEdges.shift^[2 * n] T = T := by
          apply Subtype.ext
          rw [IncrementTreeWithEdges.coe_iterate_shift]
          have hnum : 2 * n = 2 * T.1.numNodes := by rw [T.2]
          rw [hnum]
          exact IncrementTree.iterate_shift_two_mul_numNodes T.1
        rw [hgrid1, hshiftN]
        exact rerootCode_one_eq_self hmem
      · have hkpos : 0 < k := by omega
        have hklt : k < 2 * n := by omega
        let U := IncrementTreeWithEdges.shift^[k] T
        have hcontour : (rerootCode (gridTime n hn k hk) T.scaledCode).1 = U.scaledContour := by
          ext s
          by_cases hs1 : (s : ℝ) = 1
          · have hseq : s = (1 : I) := Subtype.ext hs1
            have hgrid1 : gridTime n hn (2 * n) le_rfl = (1 : I) := gridTime_eq_one hn le_rfl rfl
            have h := rerootCode_fst_grid hn T hk (j := 2 * n) le_rfl
            rw [hgrid1] at h
            rw [hseq]
            exact h
          · have hslt : (s : ℝ) < 1 := lt_of_le_of_ne (unitInterval.le_one s) hs1
            obtain ⟨j, hj, hlo, hhi_strict⟩ := exists_grid_cell_of_lt_one hn hslt
            have hhi : s ≤ gridTime n hn (j + 1) hj := le_of_lt hhi_strict
            have hint : ∀ s' : I, gridTime n hn j (le_of_lt hj) < s' →
                s' < gridTime n hn (j + 1) hj →
                (rerootCode (gridTime n hn k hk) T.scaledCode).1 s' =
                  (1 - (((2 * n : ℕ) : ℝ) * (s' : ℝ) - j)) *
                    (rerootCode (gridTime n hn k hk) T.scaledCode).1
                      (gridTime n hn j (le_of_lt hj)) +
                  (((2 * n : ℕ) : ℝ) * (s' : ℝ) - j) *
                    (rerootCode (gridTime n hn k hk) T.scaledCode).1
                      (gridTime n hn (j + 1) hj) :=
              fun s' h1 h2 => rerootCode_contour_cell_interior hn T hklt hj h1 h2
            have hL := cell_interp_of_interior hn hj hint s hlo hhi
            rw [rerootCode_fst_grid hn T hk (le_of_lt hj),
              rerootCode_fst_grid hn T hk hj] at hL
            have hR := scaledContour_cell hn U hj hlo hhi
            exact hL.trans hR.symm
        have hlabel : (rerootCode (gridTime n hn k hk) T.scaledCode).2 = U.scaledLabels := by
          ext s
          by_cases hs1 : (s : ℝ) = 1
          · have hseq : s = (1 : I) := Subtype.ext hs1
            have hgrid1 : gridTime n hn (2 * n) le_rfl = (1 : I) := gridTime_eq_one hn le_rfl rfl
            have h := rerootCode_snd_grid hn T hk (j := 2 * n) le_rfl
            rw [hgrid1] at h
            rw [hseq]
            exact h
          · have hslt : (s : ℝ) < 1 := lt_of_le_of_ne (unitInterval.le_one s) hs1
            obtain ⟨j, hj, hlo, hhi_strict⟩ := exists_grid_cell_of_lt_one hn hslt
            have hhi : s ≤ gridTime n hn (j + 1) hj := le_of_lt hhi_strict
            have hint : ∀ s' : I, gridTime n hn j (le_of_lt hj) < s' →
                s' < gridTime n hn (j + 1) hj →
                (rerootCode (gridTime n hn k hk) T.scaledCode).2 s' =
                  (1 - (((2 * n : ℕ) : ℝ) * (s' : ℝ) - j)) *
                    (rerootCode (gridTime n hn k hk) T.scaledCode).2
                      (gridTime n hn j (le_of_lt hj)) +
                  (((2 * n : ℕ) : ℝ) * (s' : ℝ) - j) *
                    (rerootCode (gridTime n hn k hk) T.scaledCode).2
                      (gridTime n hn (j + 1) hj) :=
              fun s' h1 h2 => rerootCode_label_cell_interior hn T hklt hj h1 h2
            have hL := cell_interp_of_interior hn hj hint s hlo hhi
            rw [rerootCode_snd_grid hn T hk (le_of_lt hj),
              rerootCode_snd_grid hn T hk hj] at hL
            have hR := scaledLabels_cell hn U hj hlo hhi
            exact hL.trans hR.symm
        exact Prod.ext hcontour hlabel
  · have hn0 : n = 0 := by omega
    subst hn0
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [Function.iterate_zero, id_eq]
    have hTnil : T.1 = .nil := by
      cases h : T.1 with
      | nil => rfl
      | node ε t s =>
        have hnum := T.2
        rw [h] at hnum
        simp [BinaryTree.numNodes] at hnum
    have hsc0 : T.scaledContour = 0 := by
      dsimp [IncrementTreeWithEdges.scaledContour]
      have h0 : (√(2 * (0 : ℕ) : ℝ))⁻¹ = 0 := by simp
      rw [h0, zero_smul]
    have hsl0 : T.scaledLabels = 0 := by
      dsimp [IncrementTreeWithEdges.scaledLabels]
      have h9 : (9 / (8 * (0 : ℕ)) : ℝ) = 0 := by norm_num
      have h0 : (0 : ℝ) ^ (1 / 4 : ℝ) = 0 := Real.zero_rpow (by norm_num)
      rw [h9, h0, zero_smul]
    have hcode0 : T.scaledCode = (0, 0) := Prod.ext hsc0 hsl0
    rw [hcode0]
    have hretract0 : retractCode (0, 0) = (0, 0) := by
      apply Prod.ext <;> ext s <;> simp [retractCode]
    apply Prod.ext
    · ext s
      change codingDist (retractCode (0, 0)).1 u (circularShift u s) = 0
      rw [hretract0]
      exact codingDist_zero u (circularShift u s)
    · ext s
      change (retractCode (0, 0)).2 (circularShift u s) - (retractCode (0, 0)).2 u = 0
      rw [hretract0]
      simp

end BrownianMap

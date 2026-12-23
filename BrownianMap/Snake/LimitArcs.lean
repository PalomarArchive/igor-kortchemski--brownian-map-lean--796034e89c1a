/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Snake.CodeLimit
public import BrownianMap.Snake.LabelsOnArcs
public import Mathlib.Topology.Order.IsLUB
public import Mathlib.Topology.Order.Compact

/-!
# Labels along the arcs of the tree, limits of rescaled codes

We transfer the almost sure properties of the labels along the arcs of the tree from a fixed
contour function to limits of rescaled codes. We also show that `ancestorTime` is jointly
measurable.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set BGW.ContinuumTrees.Coding
open scoped unitInterval NNReal

namespace BrownianMap

private lemma continuous_intervalMin_eval (s t : I) :
    Continuous fun e : C(I, ℝ) => intervalMin e s t := by
  have hes : Continuous fun e : C(I, ℝ) => e s := continuous_eval_const s
  have het : Continuous fun e : C(I, ℝ) => e t := continuous_eval_const t
  have hcd : Continuous fun e : C(I, ℝ) => codingDist e s t :=
    continuous_codingDist_joint.comp
      (continuous_id.prodMk (continuous_const.prodMk continuous_const))
  have hform : (fun e : C(I, ℝ) => intervalMin e s t) =
      fun e => (e s + e t - codingDist e s t) / 2 := by
    ext e
    simp only [codingDist]
    ring
  rw [hform]
  exact ((hes.add het).sub hcd).div_const 2

/-- The last time before `t` where `e` is at most `x` is a measurable function of `(e, t, x)`. -/
theorem measurable_ancestorTime :
    Measurable fun q : C(I, ℝ) × I × ℝ => ancestorTime q.1 q.2.1 q.2.2 := by
  refine measurable_of_Ici fun a => ?_
  change MeasurableSet {q : C(I, ℝ) × I × ℝ | a ≤ ancestorTime q.1 q.2.1 q.2.2}
  by_cases ha : a = 0
  · subst ha
    simp
  · have ha_pos : (0 : I) < a :=
      lt_of_le_of_ne (show (0 : I) ≤ a from a.2.1) (Ne.symm ha)
    have hset : {q : C(I, ℝ) × I × ℝ | a ≤ ancestorTime q.1 q.2.1 q.2.2} =
        {q | ∃ s : I, a ≤ s ∧ s ≤ q.2.1 ∧ q.1 s ≤ q.2.2} := by
      ext q
      constructor
      · intro hle
        change a ≤ ancestorTime q.1 q.2.1 q.2.2 at hle
        let S : Set I := {u : I | u ≤ q.2.1 ∧ q.1 u ≤ q.2.2}
        have hne : S.Nonempty := by
          by_contra hempty
          have hSempty : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hempty
          have hzero : ancestorTime q.1 q.2.1 q.2.2 = 0 := by
            dsimp [ancestorTime]
            change sSup S = 0
            rw [hSempty, csSup_empty]
            rfl
          rw [hzero] at hle
          exact (not_lt_of_ge hle) ha_pos
        have hclosed : IsClosed S := by
          have h1 : IsClosed {u : I | u ≤ q.2.1} :=
            isClosed_le continuous_id continuous_const
          have h2 : IsClosed {u : I | q.1 u ≤ q.2.2} :=
            isClosed_le q.1.continuous continuous_const
          exact h1.inter h2
        have hbdd : BddAbove S := ⟨q.2.1, fun u hu => hu.1⟩
        have hmem : sSup S ∈ S := hclosed.csSup_mem hne hbdd
        refine ⟨sSup S, ?_, hmem.1, hmem.2⟩
        dsimp [ancestorTime] at hle
        exact hle
      · rintro ⟨s, has, hst, hsr⟩
        have hbdd : BddAbove {u : I | u ≤ q.2.1 ∧ q.1 u ≤ q.2.2} :=
          ⟨q.2.1, fun u hu => hu.1⟩
        have hle : s ≤ ancestorTime q.1 q.2.1 q.2.2 := by
          dsimp [ancestorTime]
          exact le_csSup hbdd ⟨hst, hsr⟩
        exact has.trans hle
    rw [hset]
    let C := C(I, ℝ) × I × ℝ
    let Sbig : Set (C × I) :=
      {q | a ≤ q.2 ∧ q.2 ≤ q.1.2.1 ∧ q.1.1 q.2 ≤ q.1.2.2}
    have hSbig_closed : IsClosed Sbig := by
      have he : Continuous fun q : C × I => q.1.1 :=
        continuous_fst.comp continuous_fst
      have ht : Continuous fun q : C × I => q.1.2.1 :=
        continuous_fst.comp (continuous_snd.comp continuous_fst)
      have hr : Continuous fun q : C × I => q.1.2.2 :=
        continuous_snd.comp (continuous_snd.comp continuous_fst)
      have hs : Continuous fun q : C × I => q.2 := continuous_snd
      have hev : Continuous fun q : C × I => q.1.1 q.2 :=
        continuous_eval.comp (he.prodMk hs)
      have h1 : IsClosed {q : C × I | a ≤ q.2} := isClosed_le continuous_const hs
      have h2 : IsClosed {q : C × I | q.2 ≤ q.1.2.1} := isClosed_le hs ht
      have h3 : IsClosed {q : C × I | q.1.1 q.2 ≤ q.1.2.2} := isClosed_le hev hr
      exact h1.inter (h2.inter h3)
    have himg : {q : C(I, ℝ) × I × ℝ |
        ∃ s : I, a ≤ s ∧ s ≤ q.2.1 ∧ q.1 s ≤ q.2.2} = Prod.fst '' Sbig := by
      ext q
      constructor
      · rintro ⟨s, hs⟩
        exact ⟨(q, s), hs, rfl⟩
      · rintro ⟨q_s, hq_s, rfl⟩
        exact ⟨q_s.2, hq_s.1, hq_s.2.1, hq_s.2.2⟩
    rw [himg]
    exact (isClosedMap_fst_of_compactSpace (X := C) (Y := I) Sbig hSbig_closed).measurableSet

private lemma measurable_treeArc_joint :
    Measurable fun q : (C(I, ℝ) × C(I, ℝ)) × I × I × ℝ =>
      treeArc q.1.1 q.2.1 q.2.2.1 q.2.2.2 := by
  have hE : Continuous fun q : (C(I, ℝ) × C(I, ℝ)) × I × I × ℝ => q.1.1 :=
    continuous_fst.comp continuous_fst
  have hS : Continuous fun q : (C(I, ℝ) × C(I, ℝ)) × I × I × ℝ => q.2.1 :=
    continuous_fst.comp continuous_snd
  have hT : Continuous fun q : (C(I, ℝ) × C(I, ℝ)) × I × I × ℝ => q.2.2.1 :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  have hX : Continuous fun q : (C(I, ℝ) × C(I, ℝ)) × I × I × ℝ => q.2.2.2 :=
    continuous_snd.comp (continuous_snd.comp continuous_snd)
  have hES : Continuous fun q : (C(I, ℝ) × C(I, ℝ)) × I × I × ℝ => q.1.1 q.2.1 :=
    continuous_eval.comp (hE.prodMk hS)
  have hET : Continuous fun q : (C(I, ℝ) × C(I, ℝ)) × I × I × ℝ => q.1.1 q.2.2.1 :=
    continuous_eval.comp (hE.prodMk hT)
  have hm : Continuous fun q : (C(I, ℝ) × C(I, ℝ)) × I × I × ℝ =>
      (q.1.1, (q.2.1, q.2.2.1)) := hE.prodMk (hS.prodMk hT)
  have hCD : Continuous fun q : (C(I, ℝ) × C(I, ℝ)) × I × I × ℝ =>
      codingDist q.1.1 q.2.1 q.2.2.1 := continuous_codingDist_joint.comp hm
  have hMin : Continuous fun q : (C(I, ℝ) × C(I, ℝ)) × I × I × ℝ =>
      intervalMin q.1.1 q.2.1 q.2.2.1 := by
    have hform : (fun q : (C(I, ℝ) × C(I, ℝ)) × I × I × ℝ =>
        intervalMin q.1.1 q.2.1 q.2.2.1) =
        fun q => (q.1.1 q.2.1 + q.1.1 q.2.2.1 -
          codingDist q.1.1 q.2.1 q.2.2.1) / 2 := by
      ext q
      simp only [codingDist]
      ring
    rw [hform]
    exact ((hES.add hET).sub hCD).div_const 2
  have hCond : MeasurableSet {q : (C(I, ℝ) × C(I, ℝ)) × I × I × ℝ |
      q.2.2.2 ≤ q.1.1 q.2.1 - intervalMin q.1.1 q.2.1 q.2.2.1} :=
    (isClosed_le hX (hES.sub hMin)).measurableSet
  have hB1 : Measurable fun q : (C(I, ℝ) × C(I, ℝ)) × I × I × ℝ =>
      ancestorTime q.1.1 q.2.1 (q.1.1 q.2.1 - q.2.2.2) :=
    measurable_ancestorTime.comp
      (hE.measurable.prodMk (hS.measurable.prodMk (hES.sub hX).measurable))
  have hB2 : Measurable fun q : (C(I, ℝ) × C(I, ℝ)) × I × I × ℝ =>
      ancestorTime q.1.1 q.2.2.1 (q.1.1 q.2.2.1 - (codingDist q.1.1 q.2.1 q.2.2.1 -
        q.2.2.2)) :=
    measurable_ancestorTime.comp
      (hE.measurable.prodMk
        (hT.measurable.prodMk (hET.sub (hCD.sub hX)).measurable))
  change Measurable fun q : (C(I, ℝ) × C(I, ℝ)) × I × I × ℝ =>
    if q.2.2.2 ≤ q.1.1 q.2.1 - intervalMin q.1.1 q.2.1 q.2.2.1 then
      ancestorTime q.1.1 q.2.1 (q.1.1 q.2.1 - q.2.2.2)
    else
      ancestorTime q.1.1 q.2.2.1
        (q.1.1 q.2.2.1 - (codingDist q.1.1 q.2.1 q.2.2.1 - q.2.2.2))
  exact Measurable.ite hCond hB1 hB2

private lemma measurable_treeArc_eval (s t : I) (x : ℝ) :
    Measurable fun p : C(I, ℝ) × C(I, ℝ) => p.2 (treeArc p.1 s t x) := by
  have hmap : Measurable fun p : C(I, ℝ) × C(I, ℝ) =>
      (p, (s, (t, x))) :=
    measurable_id.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_const))
  have htree : Measurable fun p : C(I, ℝ) × C(I, ℝ) => treeArc p.1 s t x :=
    measurable_treeArc_joint.comp hmap
  exact continuous_eval.measurable.comp (measurable_snd.prodMk htree)

private lemma measurable_branchTime (s t : I) :
    Measurable fun p : C(I, ℝ) × C(I, ℝ) =>
      ancestorTime p.1 s (intervalMin p.1 s t) := by
  have hmin : Measurable fun p : C(I, ℝ) × C(I, ℝ) => intervalMin p.1 s t :=
    (continuous_intervalMin_eval s t).measurable.comp measurable_fst
  exact measurable_ancestorTime.comp (measurable_fst.prodMk (measurable_const.prodMk hmin))

private lemma measurable_treeArc_branch_eval (s t q : I) (x : ℝ) :
    Measurable fun p : C(I, ℝ) × C(I, ℝ) =>
      p.2 (treeArc p.1 (ancestorTime p.1 s (intervalMin p.1 s t)) q x) := by
  have hc := measurable_branchTime s t
  have hmap : Measurable fun p : C(I, ℝ) × C(I, ℝ) =>
      (p, (ancestorTime p.1 s (intervalMin p.1 s t), (q, x))) :=
    measurable_id.prodMk (hc.prodMk (measurable_const.prodMk measurable_const))
  have htree : Measurable fun p : C(I, ℝ) × C(I, ℝ) =>
      treeArc p.1 (ancestorTime p.1 s (intervalMin p.1 s t)) q x :=
    measurable_treeArc_joint.comp hmap
  exact continuous_eval.measurable.comp (measurable_snd.prodMk htree)

private lemma measurable_codingDist_branch (s t q : I) :
    Measurable fun p : C(I, ℝ) × C(I, ℝ) =>
      codingDist p.1 (ancestorTime p.1 s (intervalMin p.1 s t)) q := by
  have hc := measurable_branchTime s t
  exact continuous_codingDist_joint.measurable.comp
    (measurable_fst.prodMk (hc.prodMk measurable_const))

private lemma measurable_label_branch (s t : I) :
    Measurable fun p : C(I, ℝ) × C(I, ℝ) =>
      p.2 (ancestorTime p.1 s (intervalMin p.1 s t)) :=
  continuous_eval.measurable.comp (measurable_snd.prodMk (measurable_branchTime s t))

private def ratI : Set I := {x : I | ∃ r : ℚ, (r : ℝ) = (x : ℝ)}

private lemma ratI_countable : ratI.Countable := by
  let f : {r : ℚ // 0 ≤ (r : ℝ) ∧ (r : ℝ) ≤ 1} → I := fun r => ⟨r.1, r.2⟩
  have hrange : ratI = Set.range f := by
    ext x
    constructor
    · rintro ⟨r, hr⟩
      refine ⟨⟨r, ?_, ?_⟩, Subtype.ext hr⟩
      · rw [hr]
        exact x.2.1
      · rw [hr]
        exact x.2.2
    · rintro ⟨r, rfl⟩
      exact ⟨r.1, rfl⟩
  rw [hrange]
  exact Set.countable_range f

private lemma ratI_dense : Dense ratI := by
  rw [Metric.dense_iff]
  intro x r hr
  have hlo_lt_hi : max (0 : ℝ) ((x : ℝ) - r / 2) < min (1 : ℝ) ((x : ℝ) + r / 2) := by
    apply max_lt
    · refine lt_min ?_ ?_
      · norm_num
      · linarith [x.2.1]
    · refine lt_min ?_ ?_
      · linarith [x.2.2]
      · linarith
  obtain ⟨q, hqlo, hqhi⟩ := exists_rat_btwn hlo_lt_hi
  have hq0 : 0 ≤ (q : ℝ) := (le_max_left 0 _).trans hqlo.le
  have hq1 : (q : ℝ) ≤ 1 := hqhi.le.trans (min_le_left 1 _)
  let y : I := ⟨q, hq0, hq1⟩
  have hdist : dist y x < r := by
    rw [Subtype.dist_eq, Real.dist_eq]
    have hq_gt : (x : ℝ) - r / 2 < (q : ℝ) := (le_max_right 0 _).trans_lt hqlo
    have hq_lt : (q : ℝ) < (x : ℝ) + r / 2 := hqhi.trans_le (min_le_right 1 _)
    rw [abs_lt]
    constructor <;> linarith
  exact ⟨y, Metric.mem_ball.mpr hdist, ⟨q, rfl⟩⟩

private noncomputable def ratInf (e z : C(I, ℝ)) (s t : I) (a b : ℚ) : ℝ :=
  ⨅ r : {r : ℚ // (a : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) ≤ (b : ℝ)},
    z (treeArc e s t ((r : ℚ) : ℝ))

private lemma measurable_ratInf (s t : I) (a b : ℚ) :
    Measurable fun p : C(I, ℝ) × C(I, ℝ) => ratInf p.1 p.2 s t a b := by
  unfold ratInf
  refine Measurable.iInf (f := fun (r : {r : ℚ // (a : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) ≤ (b : ℝ)})
    (p : C(I, ℝ) × C(I, ℝ)) => p.2 (treeArc p.1 s t ((r : ℚ) : ℝ))) ?_
  intro r
  exact measurable_treeArc_eval s t ((r : ℚ) : ℝ)

private def arcCond1 (e z : C(I, ℝ)) (s t : I) : Prop :=
  ∀ a b : ℚ, 0 ≤ (a : ℝ) → (a : ℝ) < (b : ℝ) →
    (b : ℝ) ≤ codingDist e s t →
    (∃ x y : ℚ, (a : ℝ) ≤ (x : ℝ) ∧ (x : ℝ) < (y : ℝ) ∧
      (y : ℝ) ≤ (b : ℝ) ∧
      z (treeArc e s t (y : ℝ)) < z (treeArc e s t (x : ℝ))) ∧
    (∃ x y : ℚ, (a : ℝ) ≤ (x : ℝ) ∧ (x : ℝ) < (y : ℝ) ∧
      (y : ℝ) ≤ (b : ℝ) ∧
      z (treeArc e s t (x : ℝ)) < z (treeArc e s t (y : ℝ)))

private def arcCond2 (e z : C(I, ℝ)) (s t : I) : Prop :=
  ∀ δ : ℚ, 0 < (δ : ℝ) → (δ : ℝ) ≤ codingDist e s t →
    ∃ x : ℚ, 0 < (x : ℝ) ∧ (x : ℝ) ≤ (δ : ℝ) ∧
      z (treeArc e s t (x : ℝ)) < z (treeArc e s t 0)

private def arcCond3 (e z : C(I, ℝ)) (s t : I) : Prop :=
  ∀ a a1 x1 y0 b1 b : ℚ, 0 ≤ (a : ℝ) → (a : ℝ) < (a1 : ℝ) →
    (a1 : ℝ) < (x1 : ℝ) → (x1 : ℝ) < (y0 : ℝ) → (y0 : ℝ) < (b1 : ℝ) →
    (b1 : ℝ) < (b : ℝ) → (b : ℝ) ≤ codingDist e s t →
    ratInf e z s t a1 x1 ≠ ratInf e z s t y0 b1 ∨
      ∃ w : ℚ, (a : ℝ) ≤ (w : ℝ) ∧ (w : ℝ) ≤ (b : ℝ) ∧
        z (treeArc e s t (w : ℝ)) < ratInf e z s t a1 x1

private def branchArcCond (e z : C(I, ℝ)) (s t q : I) : Prop :=
  let c : I := ancestorTime e s (intervalMin e s t)
  ∀ δ : ℚ, 0 < (δ : ℝ) → (δ : ℝ) ≤ codingDist e c q →
    ∃ x : ℚ, 0 < (x : ℝ) ∧ (x : ℝ) ≤ (δ : ℝ) ∧
      z (treeArc e c q (x : ℝ)) < z c

private def GoodProps (Q : Set I) (e z : C(I, ℝ)) : Prop :=
  (∀ p : Q × Q, arcCond1 e z (p.1 : I) (p.2 : I) ∧
    arcCond2 e z (p.1 : I) (p.2 : I) ∧ arcCond3 e z (p.1 : I) (p.2 : I)) ∧
  (∀ p : Q × Q, ∀ q : Q, branchArcCond e z (p.1 : I) (p.2 : I) (q : I))

private lemma measurableSet_arcCond1 (s t : I) :
    MeasurableSet {p : C(I, ℝ) × C(I, ℝ) | arcCond1 p.1 p.2 s t} := by
  have hT : Measurable fun p : C(I, ℝ) × C(I, ℝ) => codingDist p.1 s t :=
    (continuous_codingDist_joint.comp
      (continuous_fst.prodMk (continuous_const.prodMk continuous_const))).measurable
  have hY : ∀ x : ℚ, Measurable fun p : C(I, ℝ) × C(I, ℝ) =>
      p.2 (treeArc p.1 s t (x : ℝ)) := fun x => measurable_treeArc_eval s t (x : ℝ)
  simp only [arcCond1]
  measurability

private lemma measurableSet_arcCond2 (s t : I) :
    MeasurableSet {p : C(I, ℝ) × C(I, ℝ) | arcCond2 p.1 p.2 s t} := by
  have hT : Measurable fun p : C(I, ℝ) × C(I, ℝ) => codingDist p.1 s t :=
    (continuous_codingDist_joint.comp
      (continuous_fst.prodMk (continuous_const.prodMk continuous_const))).measurable
  have hY : ∀ x : ℚ, Measurable fun p : C(I, ℝ) × C(I, ℝ) =>
      p.2 (treeArc p.1 s t (x : ℝ)) := fun x => measurable_treeArc_eval s t (x : ℝ)
  simp only [arcCond2]
  have hset : {p : C(I, ℝ) × C(I, ℝ) | ∀ δ : ℚ, 0 < (δ : ℝ) →
      (δ : ℝ) ≤ codingDist p.1 s t →
        ∃ x : ℚ, 0 < (x : ℝ) ∧ (x : ℝ) ≤ (δ : ℝ) ∧
          p.2 (treeArc p.1 s t (x : ℝ)) < p.2 (treeArc p.1 s t 0)} =
      ⋂ δ : ℚ, {p | 0 < (δ : ℝ) → (δ : ℝ) ≤ codingDist p.1 s t →
        ∃ x : ℚ, 0 < (x : ℝ) ∧ (x : ℝ) ≤ (δ : ℝ) ∧
          p.2 (treeArc p.1 s t (x : ℝ)) < p.2 (treeArc p.1 s t 0)} := by
    ext p
    simp
  rw [hset]
  refine MeasurableSet.iInter fun δ => ?_
  by_cases hδ : 0 < (δ : ℝ)
  · simp only [hδ, true_implies]
    have hset2 : {p : C(I, ℝ) × C(I, ℝ) | (δ : ℝ) ≤ codingDist p.1 s t →
        ∃ x : ℚ, 0 < (x : ℝ) ∧ (x : ℝ) ≤ (δ : ℝ) ∧
          p.2 (treeArc p.1 s t (x : ℝ)) < p.2 (treeArc p.1 s t 0)} =
        {p | codingDist p.1 s t < (δ : ℝ)} ∪
          {p | ∃ x : ℚ, 0 < (x : ℝ) ∧ (x : ℝ) ≤ (δ : ℝ) ∧
            p.2 (treeArc p.1 s t (x : ℝ)) < p.2 (treeArc p.1 s t 0)} := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_union]
      constructor
      · intro h
        by_cases hle : (δ : ℝ) ≤ codingDist p.1 s t
        · exact Or.inr (h hle)
        · exact Or.inl (lt_of_not_ge hle)
      · intro h hle
        rcases h with hlt | hex
        · exact absurd hle (not_le.mpr hlt)
        · exact hex
    rw [hset2]
    refine (measurableSet_lt hT measurable_const).union ?_
    have hset3 : {p : C(I, ℝ) × C(I, ℝ) | ∃ x : ℚ,
        0 < (x : ℝ) ∧ (x : ℝ) ≤ (δ : ℝ) ∧
          p.2 (treeArc p.1 s t (x : ℝ)) < p.2 (treeArc p.1 s t 0)} =
        ⋃ x : ℚ, {p : C(I, ℝ) × C(I, ℝ) | 0 < (x : ℝ) ∧ (x : ℝ) ≤ (δ : ℝ) ∧
          p.2 (treeArc p.1 s t (x : ℝ)) < p.2 (treeArc p.1 s t 0)} := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    rw [hset3]
    refine MeasurableSet.iUnion (fun x : ℚ => ?_)
    by_cases hx : 0 < (x : ℝ) ∧ (x : ℝ) ≤ (δ : ℝ)
    · have hx0 : 0 < (x : ℝ) := hx.1
      have hx1 : (x : ℝ) ≤ (δ : ℝ) := hx.2
      simp only [hx0, hx1, true_and]
      simpa using measurableSet_lt (hY x) (hY (0 : ℚ))
    · have hsetx : {p : C(I, ℝ) × C(I, ℝ) | 0 < (x : ℝ) ∧ (x : ℝ) ≤ (δ : ℝ) ∧
          p.2 (treeArc p.1 s t (x : ℝ)) < p.2 (treeArc p.1 s t 0)} = ∅ := by
        ext p
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h1, h2, _⟩
        exact hx ⟨h1, h2⟩
      rw [hsetx]
      exact MeasurableSet.empty
  · simp only [hδ, false_implies, Set.ofPred_true]
    exact MeasurableSet.univ

private lemma measurableSet_arcCond3 (s t : I) :
    MeasurableSet {p : C(I, ℝ) × C(I, ℝ) | arcCond3 p.1 p.2 s t} := by
  have hT : Measurable fun p : C(I, ℝ) × C(I, ℝ) => codingDist p.1 s t :=
    (continuous_codingDist_joint.comp
      (continuous_fst.prodMk (continuous_const.prodMk continuous_const))).measurable
  have hY : ∀ x : ℚ, Measurable fun p : C(I, ℝ) × C(I, ℝ) =>
      p.2 (treeArc p.1 s t (x : ℝ)) := fun x => measurable_treeArc_eval s t (x : ℝ)
  have hInf : ∀ a b : ℚ, Measurable fun p : C(I, ℝ) × C(I, ℝ) =>
      ratInf p.1 p.2 s t a b := fun a b => measurable_ratInf s t a b
  simp only [arcCond3]
  measurability

private lemma measurableSet_branchArcCond (s t q : I) :
    MeasurableSet {p : C(I, ℝ) × C(I, ℝ) | branchArcCond p.1 p.2 s t q} := by
  have hc : Measurable fun p : C(I, ℝ) × C(I, ℝ) =>
      ancestorTime p.1 s (intervalMin p.1 s t) := measurable_branchTime s t
  have hcb : Measurable fun p : C(I, ℝ) × C(I, ℝ) =>
      codingDist p.1 (ancestorTime p.1 s (intervalMin p.1 s t)) q :=
    measurable_codingDist_branch s t q
  have hY : ∀ x : ℚ, Measurable fun p : C(I, ℝ) × C(I, ℝ) =>
      p.2 (treeArc p.1 (ancestorTime p.1 s (intervalMin p.1 s t)) q (x : ℝ)) :=
    fun x => measurable_treeArc_branch_eval s t q (x : ℝ)
  have hzc : Measurable fun p : C(I, ℝ) × C(I, ℝ) =>
      p.2 (ancestorTime p.1 s (intervalMin p.1 s t)) := measurable_label_branch s t
  simp only [branchArcCond]
  measurability

private lemma measurableSet_goodProps {Q : Set I} (hQcount : Q.Countable) :
    MeasurableSet {p : C(I, ℝ) × C(I, ℝ) | GoodProps Q p.1 p.2} := by
  have : Countable Q := hQcount.to_subtype
  have h1 : MeasurableSet {p : C(I, ℝ) × C(I, ℝ) |
      ∀ q : Q × Q, arcCond1 p.1 p.2 (q.1 : I) (q.2 : I) ∧
        arcCond2 p.1 p.2 (q.1 : I) (q.2 : I) ∧
        arcCond3 p.1 p.2 (q.1 : I) (q.2 : I)} := by
    have hset : {p : C(I, ℝ) × C(I, ℝ) |
        ∀ q : Q × Q, arcCond1 p.1 p.2 (q.1 : I) (q.2 : I) ∧
          arcCond2 p.1 p.2 (q.1 : I) (q.2 : I) ∧
          arcCond3 p.1 p.2 (q.1 : I) (q.2 : I)} =
        ⋂ q : Q × Q, ({p | arcCond1 p.1 p.2 (q.1 : I) (q.2 : I)} ∩
          ({p | arcCond2 p.1 p.2 (q.1 : I) (q.2 : I)} ∩
            {p | arcCond3 p.1 p.2 (q.1 : I) (q.2 : I)})) := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff]
    rw [hset]
    refine MeasurableSet.iInter fun q => ?_
    exact (measurableSet_arcCond1 (q.1 : I) (q.2 : I)).inter
      ((measurableSet_arcCond2 (q.1 : I) (q.2 : I)).inter
        (measurableSet_arcCond3 (q.1 : I) (q.2 : I)))
  have h2 : MeasurableSet {p : C(I, ℝ) × C(I, ℝ) |
      ∀ q : Q × Q, ∀ r : Q, branchArcCond p.1 p.2 (q.1 : I) (q.2 : I) (r : I)} := by
    have hset : {p : C(I, ℝ) × C(I, ℝ) |
        ∀ q : Q × Q, ∀ r : Q, branchArcCond p.1 p.2 (q.1 : I) (q.2 : I) (r : I)} =
        ⋂ q : Q × Q, ⋂ r : Q,
          {p | branchArcCond p.1 p.2 (q.1 : I) (q.2 : I) (r : I)} := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    rw [hset]
    refine MeasurableSet.iInter fun q => MeasurableSet.iInter fun r => ?_
    exact measurableSet_branchArcCond (q.1 : I) (q.2 : I) (r : I)
  have hset : {p : C(I, ℝ) × C(I, ℝ) | GoodProps Q p.1 p.2} =
      {p : C(I, ℝ) × C(I, ℝ) |
        ∀ q : Q × Q, arcCond1 p.1 p.2 (q.1 : I) (q.2 : I) ∧
          arcCond2 p.1 p.2 (q.1 : I) (q.2 : I) ∧
          arcCond3 p.1 p.2 (q.1 : I) (q.2 : I)} ∩
      {p : C(I, ℝ) × C(I, ℝ) |
        ∀ q : Q × Q, ∀ r : Q, branchArcCond p.1 p.2 (q.1 : I) (q.2 : I) (r : I)} := by
    ext p
    simp only [GoodProps, Set.mem_ofPred_eq, Set.mem_inter_iff]
  rw [hset]
  exact h1.inter h2

private def RealArcProps (e z : C(I, ℝ)) (s t : I) : Prop :=
  (∀ a b : ℝ, 0 ≤ a → a < b → b ≤ codingDist e s t →
    ¬ MonotoneOn (fun x => z (treeArc e s t x)) (Icc a b) ∧
    ¬ AntitoneOn (fun x => z (treeArc e s t x)) (Icc a b)) ∧
  (∀ δ : ℝ, 0 < δ → δ ≤ codingDist e s t →
    ∃ x ∈ Ioc 0 δ, z (treeArc e s t x) < z (treeArc e s t 0)) ∧
  (∀ a b x y : ℝ, 0 ≤ a → a < x → x < y → y < b →
    b ≤ codingDist e s t →
    z (treeArc e s t x) = z (treeArc e s t y) →
    ∃ w ∈ Icc a b, z (treeArc e s t w) < z (treeArc e s t x))

private lemma exists_rat_Icc_lt_of_continuousOn {T : ℝ} {f : ℝ → ℝ} {a b w c : ℝ}
    (hcont : ContinuousOn f (Icc (0 : ℝ) T)) (ha : 0 ≤ a) (hab : a < b) (hbT : b ≤ T)
    (hw : w ∈ Icc a b) (hlt : f w < c) :
    ∃ q : ℚ, a ≤ (q : ℝ) ∧ (q : ℝ) ≤ b ∧ f (q : ℝ) < c := by
  let ε : ℝ := (c - f w) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hwT : w ∈ Icc (0 : ℝ) T := ⟨ha.trans hw.1, hw.2.trans hbT⟩
  obtain ⟨δ, hδ, hdist⟩ := Metric.continuousOn_iff.mp hcont w hwT ε hε
  have hlo_hi : max a (w - δ) < min b (w + δ) := by
    apply max_lt
    · refine lt_min ?_ ?_
      · linarith [hw.1]
      · linarith [hw.1]
    · refine lt_min ?_ ?_
      · linarith [hw.2]
      · linarith
  obtain ⟨q, hqlo, hqhi⟩ := exists_rat_btwn hlo_hi
  have hq_ge : a ≤ (q : ℝ) := (le_max_left _ _).trans hqlo.le
  have hq_le : (q : ℝ) ≤ b := hqhi.le.trans (min_le_left _ _)
  have hqT : (q : ℝ) ∈ Icc (0 : ℝ) T := ⟨ha.trans hq_ge, hq_le.trans hbT⟩
  have hqd : dist (q : ℝ) w < δ := by
    rw [Real.dist_eq, abs_lt]
    constructor
    · have : w - δ < (q : ℝ) := (le_max_right _ _).trans_lt hqlo
      linarith
    · have : (q : ℝ) < w + δ := hqhi.trans_le (min_le_right _ _)
      linarith
  have hfd := hdist (q : ℝ) hqT hqd
  rw [Real.dist_eq] at hfd
  refine ⟨q, hq_ge, hq_le, ?_⟩
  have h1 : f (q : ℝ) < f w + ε := by
    have := (abs_lt.mp hfd).2
    linarith
  have h2 : f w + ε < c := by dsimp [ε]; linarith
  linarith

private lemma exists_rat_pair_lt_of_continuousOn {T : ℝ} {f : ℝ → ℝ} {a b x y : ℝ}
    (hcont : ContinuousOn f (Icc (0 : ℝ) T)) (ha : 0 ≤ a) (hb : b ≤ T)
    (hax : a ≤ x) (hxy : x < y) (hyb : y ≤ b) (hlt : f y < f x) :
    ∃ q₁ q₂ : ℚ, a ≤ (q₁ : ℝ) ∧ (q₁ : ℝ) < (q₂ : ℝ) ∧ (q₂ : ℝ) ≤ b ∧
      f (q₂ : ℝ) < f (q₁ : ℝ) := by
  let ε : ℝ := (f x - f y) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hxT : x ∈ Icc (0 : ℝ) T := ⟨ha.trans hax, (hxy.trans_le hyb).le.trans hb⟩
  have hyT : y ∈ Icc (0 : ℝ) T := ⟨ha.trans (hax.trans hxy.le), hyb.trans hb⟩
  obtain ⟨δ₁, hδ₁, hcontx⟩ := Metric.continuousOn_iff.mp hcont x hxT ε hε
  obtain ⟨δ₂, hδ₂, hconty⟩ := Metric.continuousOn_iff.mp hcont y hyT ε hε
  let δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hq1_hi : x < min y (x + δ) := lt_min hxy (by linarith)
  obtain ⟨q₁, hq₁x, hq₁hi⟩ := exists_rat_btwn hq1_hi
  have hq₁_lt_y : (q₁ : ℝ) < y := hq₁hi.trans_le (min_le_left _ _)
  have hq₁_lt_xδ : (q₁ : ℝ) < x + δ := hq₁hi.trans_le (min_le_right _ _)
  have hq2_lo : max (q₁ : ℝ) (y - δ) < y := max_lt hq₁_lt_y (by linarith)
  obtain ⟨q₂, hq₂lo, hq₂y⟩ := exists_rat_btwn hq2_lo
  have hq₂_gt_q1 : (q₁ : ℝ) < (q₂ : ℝ) := (le_max_left _ _).trans_lt hq₂lo
  have hq₂_gt_yd : y - δ < (q₂ : ℝ) := (le_max_right _ _).trans_lt hq₂lo
  have hq1_mem : (q₁ : ℝ) ∈ Icc (0 : ℝ) T :=
    ⟨ha.trans (hax.trans hq₁x.le), (hq₁_lt_y.trans_le hyb).le.trans hb⟩
  have hq2_mem : (q₂ : ℝ) ∈ Icc (0 : ℝ) T :=
    ⟨ha.trans (hax.trans (hq₁x.le.trans hq₂_gt_q1.le)),
      (hq₂y.le.trans hyb).trans hb⟩
  have hdist1 : dist (q₁ : ℝ) x < δ₁ := by
    have hδ_le : δ ≤ δ₁ := min_le_left _ _
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hq₁x, hq₁_lt_xδ]
  have hdist2 : dist (q₂ : ℝ) y < δ₂ := by
    have hδ_le : δ ≤ δ₂ := min_le_right _ _
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hq₂y, hq₂_gt_yd]
  have hfd1 := hcontx (q₁ : ℝ) hq1_mem hdist1
  have hfd2 := hconty (q₂ : ℝ) hq2_mem hdist2
  rw [Real.dist_eq] at hfd1 hfd2
  refine ⟨q₁, q₂, hax.trans hq₁x.le, hq₂_gt_q1, hq₂y.le.trans hyb, ?_⟩
  have h1 : f x - ε < f (q₁ : ℝ) := by
    have := (abs_lt.mp hfd1).1
    linarith
  have h2 : f (q₂ : ℝ) < f y + ε := by
    have := (abs_lt.mp hfd2).2
    linarith
  have h3 : f y + ε = f x - ε := by dsimp [ε]; ring
  linarith

private lemma iInf_rat_Icc_eq_of_continuousOn {T : ℝ} {f : ℝ → ℝ} {a b x : ℝ}
    (hcont : ContinuousOn f (Icc (0 : ℝ) T))
    (hab : a < b) (hxmem : x ∈ Icc a b) (h0a : 0 ≤ a) (hbT : b ≤ T)
    (hmin : ∀ w ∈ Icc a b, f x ≤ f w) :
    (⨅ q : {q : ℚ // a ≤ (q : ℝ) ∧ (q : ℝ) ≤ b}, f (q : ℝ)) = f x := by
  let S := {q : ℚ // a ≤ (q : ℝ) ∧ (q : ℝ) ≤ b}
  have hne : Nonempty S := by
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hab
    exact ⟨⟨q, hq1.le, hq2.le⟩⟩
  have hx0 : x ∈ Icc (0 : ℝ) T := ⟨h0a.trans hxmem.1, hxmem.2.trans hbT⟩
  have hcont_ab : ContinuousOn f (Icc a b) := hcont.mono (Icc_subset_Icc h0a hbT)
  have hbdd : BddBelow (Set.range (fun q : S => f (q : ℝ))) := by
    have hbdd_img : BddBelow (f '' Icc a b) := isCompact_Icc.bddBelow_image hcont_ab
    refine hbdd_img.mono ?_
    rintro _ ⟨q, rfl⟩
    exact ⟨q.1, q.2, rfl⟩
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨δ, hδ, hdist⟩ := Metric.continuousOn_iff.mp hcont x hx0 ε hε
    have hmax_lt : max a (x - δ) < min b (x + δ) := by
      rw [max_lt_iff]
      constructor
      · rw [lt_min_iff]
        exact ⟨hab, by linarith [hxmem.1]⟩
      · rw [lt_min_iff]
        exact ⟨by linarith [hxmem.2], by linarith⟩
    obtain ⟨q, hqmax, hqmin⟩ := exists_rat_btwn hmax_lt
    have hq_in : a ≤ (q : ℝ) ∧ (q : ℝ) ≤ b := by
      constructor
      · exact (le_max_left a (x - δ)).trans hqmax.le
      · exact hqmin.le.trans (min_le_left b (x + δ))
    have hq0 : (q : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_trans h0a hq_in.1, le_trans hq_in.2 hbT⟩
    have hqdist : dist (q : ℝ) x < δ := by
      rw [Real.dist_eq]
      apply abs_lt.mpr
      constructor
      · have : x - δ < (q : ℝ) := (le_max_right a (x - δ)).trans_lt hqmax
        linarith
      · have : (q : ℝ) < x + δ := hqmin.trans_le (min_le_right b (x + δ))
        linarith
    have hfd := hdist (q : ℝ) hq0 hqdist
    rw [Real.dist_eq] at hfd
    have hle : (⨅ q : S, f (q : ℝ)) ≤ f (q : ℝ) := ciInf_le hbdd ⟨q, hq_in⟩
    have hlt : f (q : ℝ) < f x + ε := by
      have := (abs_lt.mp hfd).2
      linarith
    linarith
  · apply le_ciInf
    intro q
    exact hmin (q : ℝ) q.2

private lemma countableArcProps_of_real {e z : C(I, ℝ)} {s t : I}
    (hcont : ContinuousOn (fun x : ℝ => z (treeArc e s t x))
      (Icc 0 (codingDist e s t)))
    (hreal : RealArcProps e z s t) :
    arcCond1 e z s t ∧ arcCond2 e z s t ∧ arcCond3 e z s t := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b h0 hab hb
    obtain ⟨hmono, hanti⟩ := hreal.1 (a : ℝ) (b : ℝ) h0 hab hb
    constructor
    · have hex : ∃ x ∈ Icc (a : ℝ) (b : ℝ), ∃ y ∈ Icc (a : ℝ) (b : ℝ),
          x ≤ y ∧ z (treeArc e s t y) < z (treeArc e s t x) := by
        by_contra h
        apply hmono
        intro x hx y hy hxy
        by_contra hle
        exact h ⟨x, hx, y, hy, hxy, lt_of_not_ge hle⟩
      rcases hex with ⟨x, hx, y, hy, hxy_le, hlt⟩
      have hxy : x < y := lt_of_le_of_ne hxy_le (by
        intro heq
        rw [heq] at hlt
        exact lt_irrefl _ hlt)
      obtain ⟨q₁, q₂, hq1, hq2, hq3, hqlt⟩ :=
        exists_rat_pair_lt_of_continuousOn hcont h0 hb hx.1 hxy hy.2 hlt
      exact ⟨q₁, q₂, hq1, hq2, hq3, hqlt⟩
    · have hex : ∃ x ∈ Icc (a : ℝ) (b : ℝ), ∃ y ∈ Icc (a : ℝ) (b : ℝ),
          x ≤ y ∧ z (treeArc e s t x) < z (treeArc e s t y) := by
        by_contra h
        apply hanti
        intro x hx y hy hxy
        by_contra hle
        exact h ⟨x, hx, y, hy, hxy, lt_of_not_ge hle⟩
      rcases hex with ⟨x, hx, y, hy, hxy_le, hlt⟩
      have hxy : x < y := lt_of_le_of_ne hxy_le (by
        intro heq
        rw [heq] at hlt
        exact lt_irrefl _ hlt)
      have hneg := exists_rat_pair_lt_of_continuousOn (f := fun u => -z (treeArc e s t u))
        hcont.neg h0 hb hx.1 hxy hy.2 (by linarith)
      rcases hneg with ⟨q₁, q₂, hq1, hq2, hq3, hqlt⟩
      refine ⟨q₁, q₂, hq1, hq2, hq3, ?_⟩
      linarith
  · intro δ hδ hδle
    obtain ⟨x, hxmem, hxlt⟩ := hreal.2.1 (δ : ℝ) hδ hδle
    have hxIcc : x ∈ Icc (0 : ℝ) (δ : ℝ) := ⟨hxmem.1.le, hxmem.2⟩
    obtain ⟨q, hq0, hqle, hqlt⟩ :=
      exists_rat_Icc_lt_of_continuousOn hcont (le_refl 0) hδ hδle hxIcc hxlt
    have hqpos : 0 < (q : ℝ) := by
      by_contra hnp
      have hqeq : (q : ℝ) = 0 := le_antisymm (le_of_not_gt hnp) hq0
      rw [hqeq] at hqlt
      exact lt_irrefl _ hqlt
    exact ⟨q, hqpos, hqle, hqlt⟩
  · intro a a1 x1 y0 b1 b h0 haa1 ha1x1 hx1y0 hy0b1 hb1b hb
    by_contra hnot
    have heq : ratInf e z s t a1 x1 = ratInf e z s t y0 b1 := by
      by_contra hne
      exact hnot (Or.inl hne)
    have hno : ∀ w : ℚ, (a : ℝ) ≤ (w : ℝ) → (w : ℝ) ≤ (b : ℝ) →
        ratInf e z s t a1 x1 ≤ z (treeArc e s t (w : ℝ)) := by
      intro w hw0 hw1
      by_contra hlt
      exact hnot (Or.inr ⟨w, hw0, hw1, lt_of_not_ge hlt⟩)
    have ha1_nonneg : (0 : ℝ) ≤ (a1 : ℝ) := h0.trans haa1.le
    have hx1_le : (x1 : ℝ) ≤ codingDist e s t :=
      (hx1y0.trans (hy0b1.trans hb1b)).le.trans hb
    have hb1_le : (b1 : ℝ) ≤ codingDist e s t := hb1b.le.trans hb
    have hmin1 : ∃ x ∈ Icc (a1 : ℝ) (x1 : ℝ),
        IsMinOn (fun u => z (treeArc e s t u)) (Icc (a1 : ℝ) (x1 : ℝ)) x := by
      apply isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr ha1x1.le)
      exact hcont.mono (Icc_subset_Icc ha1_nonneg hx1_le)
    obtain ⟨x, hxmem, hxmin⟩ := hmin1
    have hm1 : ratInf e z s t a1 x1 = z (treeArc e s t x) := by
      unfold ratInf
      exact iInf_rat_Icc_eq_of_continuousOn hcont ha1x1 hxmem ha1_nonneg hx1_le
        (fun w hw => hxmin hw)
    have hmin2 : ∃ y ∈ Icc (y0 : ℝ) (b1 : ℝ),
        IsMinOn (fun u => z (treeArc e s t u)) (Icc (y0 : ℝ) (b1 : ℝ)) y := by
      have hy0_nonneg : (0 : ℝ) ≤ (y0 : ℝ) :=
        ha1_nonneg.trans (ha1x1.le.trans hx1y0.le)
      apply isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hy0b1.le)
      exact hcont.mono (Icc_subset_Icc hy0_nonneg hb1_le)
    obtain ⟨y, hymem, hymin⟩ := hmin2
    have hy0_nonneg : (0 : ℝ) ≤ (y0 : ℝ) :=
      ha1_nonneg.trans (ha1x1.le.trans hx1y0.le)
    have hm2 : ratInf e z s t y0 b1 = z (treeArc e s t y) := by
      unfold ratInf
      exact iInf_rat_Icc_eq_of_continuousOn hcont hy0b1 hymem hy0_nonneg hb1_le
        (fun w hw => hymin hw)
    have hYeq : z (treeArc e s t x) = z (treeArc e s t y) := by
      rw [← hm1, heq, hm2]
    have hax : (a : ℝ) < x := haa1.trans_le hxmem.1
    have hxy' : x < y := hxmem.2.trans_lt (hx1y0.trans_le hymem.1)
    have hyb' : y < b := hymem.2.trans_lt hb1b
    have hdisj := hreal.2.2 (a : ℝ) (b : ℝ) x y h0 hax hxy' hyb' hb hYeq
    obtain ⟨w, hwmem, hwlt⟩ := hdisj
    have hwlt' : z (treeArc e s t w) < ratInf e z s t a1 x1 := by
      rwa [hm1]
    have hab : (a : ℝ) < (b : ℝ) := haa1.trans (ha1x1.trans (hx1y0.trans (hy0b1.trans hb1b)))
    obtain ⟨w', hw'0, hw'1, hw'lt⟩ :=
      exists_rat_Icc_lt_of_continuousOn hcont h0 hab hb hwmem hwlt'
    linarith [hno w' hw'0 hw'1, hw'lt]

private lemma realArcProps_of_countable {e z : C(I, ℝ)} {s t : I}
    (hcont : ContinuousOn (fun x : ℝ => z (treeArc e s t x))
      (Icc 0 (codingDist e s t)))
    (hC : arcCond1 e z s t ∧ arcCond2 e z s t ∧ arcCond3 e z s t) :
    RealArcProps e z s t := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b h0 hab hb
    constructor
    · intro hmono
      obtain ⟨a', haa', ha'b⟩ := exists_rat_btwn hab
      obtain ⟨b', ha'b', hb'b⟩ := exists_rat_btwn ha'b
      have h0a' : (0 : ℝ) ≤ (a' : ℝ) := h0.trans haa'.le
      have hb'le : (b' : ℝ) ≤ codingDist e s t := hb'b.le.trans hb
      obtain ⟨x, y, hax, hxy, hyb, hlt⟩ := (hC.1 a' b' h0a' ha'b' hb'le).1
      have hxmem : (x : ℝ) ∈ Icc a b :=
        ⟨haa'.le.trans hax, (hxy.le.trans hyb).trans hb'b.le⟩
      have hymem : (y : ℝ) ∈ Icc a b :=
        ⟨haa'.le.trans (hax.trans hxy.le), hyb.trans hb'b.le⟩
      exact absurd (hmono hxmem hymem hxy.le) (not_le.mpr hlt)
    · intro hanti
      obtain ⟨a', haa', ha'b⟩ := exists_rat_btwn hab
      obtain ⟨b', ha'b', hb'b⟩ := exists_rat_btwn ha'b
      have h0a' : (0 : ℝ) ≤ (a' : ℝ) := h0.trans haa'.le
      have hb'le : (b' : ℝ) ≤ codingDist e s t := hb'b.le.trans hb
      obtain ⟨x, y, hax, hxy, hyb, hlt⟩ := (hC.1 a' b' h0a' ha'b' hb'le).2
      have hxmem : (x : ℝ) ∈ Icc a b :=
        ⟨haa'.le.trans hax, (hxy.le.trans hyb).trans hb'b.le⟩
      have hymem : (y : ℝ) ∈ Icc a b :=
        ⟨haa'.le.trans (hax.trans hxy.le), hyb.trans hb'b.le⟩
      exact absurd (hanti hxmem hymem hxy.le) (not_le.mpr hlt)
  · intro δ hδ hδle
    obtain ⟨δ', hδ'0, hδ'δ⟩ := exists_rat_btwn hδ
    have hδ'le : (δ' : ℝ) ≤ codingDist e s t := hδ'δ.le.trans hδle
    obtain ⟨x, hx0, hxle, hxlt⟩ := hC.2.1 δ' hδ'0 hδ'le
    exact ⟨(x : ℝ), ⟨hx0, hxle.trans hδ'δ.le⟩, hxlt⟩
  · intro a b x y h0 hax hxy hyb hb hYeq
    by_contra hnot
    have hmin : ∀ w ∈ Icc a b, z (treeArc e s t x) ≤ z (treeArc e s t w) := by
      intro w hw
      by_contra hlt
      exact hnot ⟨w, hw, lt_of_not_ge hlt⟩
    obtain ⟨A, haA, hAx⟩ := exists_rat_btwn hax
    obtain ⟨A1, hAA1, hA1x⟩ := exists_rat_btwn hAx
    obtain ⟨X1, hxX1, hX1y⟩ := exists_rat_btwn hxy
    obtain ⟨Y0, hX1Y0, hY0y⟩ := exists_rat_btwn hX1y
    obtain ⟨B, hyB, hBb⟩ := exists_rat_btwn hyb
    obtain ⟨B1, hyB1, hB1B⟩ := exists_rat_btwn hyB
    have h0A : (0 : ℝ) ≤ (A : ℝ) := h0.trans haA.le
    have haA1 : (A : ℝ) < (A1 : ℝ) := hAA1
    have hAA1x : (A1 : ℝ) < (X1 : ℝ) := hA1x.trans hxX1
    have hX1T : (X1 : ℝ) ≤ codingDist e s t := (hX1y.le.trans hyb.le).trans hb
    have hm1 : ratInf e z s t A1 X1 = z (treeArc e s t x) := by
      unfold ratInf
      refine iInf_rat_Icc_eq_of_continuousOn hcont hAA1x ⟨hA1x.le, hxX1.le⟩
        (h0A.trans hAA1.le) hX1T ?_
      intro w hw
      exact hmin w ⟨(haA.le.trans hAA1.le).trans hw.1,
        hw.2.trans (hX1y.le.trans hyb.le)⟩
    have hY0_nonneg : (0 : ℝ) ≤ (Y0 : ℝ) :=
      h0A.trans (hAA1.le.trans (hA1x.le.trans (hxX1.le.trans hX1Y0.le)))
    have hY0B1 : (Y0 : ℝ) < (B1 : ℝ) := hY0y.trans hyB1
    have hB1T : (B1 : ℝ) ≤ codingDist e s t := hB1B.le.trans (hBb.le.trans hb)
    have hm2 : ratInf e z s t Y0 B1 = z (treeArc e s t y) := by
      unfold ratInf
      refine iInf_rat_Icc_eq_of_continuousOn hcont hY0B1 ⟨hY0y.le, hyB1.le⟩
        hY0_nonneg hB1T ?_
      intro w hw
      have hwab : w ∈ Icc a b :=
        ⟨(haA.le.trans (hAA1.le.trans (hA1x.le.trans (hxX1.le.trans hX1Y0.le)))).trans hw.1,
          hw.2.trans (hB1B.le.trans hBb.le)⟩
      have := hmin w hwab
      rwa [hYeq] at this
    have hdisj := hC.2.2 A A1 X1 Y0 B1 B h0A hAA1 hAA1x hX1Y0
      (hY0y.trans hyB1) hB1B (hBb.le.trans hb)
    rcases hdisj with hne | ⟨w, hw0, hw1, hwlt⟩
    · exact hne (by rw [hm1, hm2, hYeq])
    · rw [hm1] at hwlt
      have hwab : (w : ℝ) ∈ Icc a b :=
        ⟨haA.le.trans hw0, hw1.trans hBb.le⟩
      exact hnot ⟨(w : ℝ), hwab, hwlt⟩

private lemma branchArcProps_of_goodProps {Q : Set I} {e z : C(I, ℝ)}
    (hgood : GoodProps Q e z) : BranchArcProps e z Q := by
  simp only [BranchArcProps]
  intro p q δ hδ hδle
  obtain ⟨d, hd0, hdδ⟩ := exists_rat_btwn hδ
  have hd_le : (d : ℝ) ≤ codingDist e
      (ancestorTime e (p.1 : I) (intervalMin e (p.1 : I) (p.2 : I))) (q : I) :=
    hdδ.le.trans hδle
  obtain ⟨x, hx0, hxle, hxlt⟩ := hgood.2 p q d hd0 hd_le
  exact ⟨(x : ℝ), ⟨hx0, hxle.trans hdδ.le⟩, hxlt⟩

private lemma denseArcProps_of_goodProps {Q : Set I} {e z : C(I, ℝ)}
    (hgood : GoodProps Q e z)
    (hcont : ∀ p : Q × Q, ContinuousOn
      (fun x => z (treeArc e (p.1 : I) (p.2 : I) x))
      (Icc 0 (codingDist e (p.1 : I) (p.2 : I)))) :
    DenseArcProps e z Q := by
  intro p
  exact realArcProps_of_countable (hcont p) (hgood.1 p)

private lemma continuous_codingDist_eval (s t : I) :
    Continuous fun e : C(I, ℝ) => codingDist e s t :=
  continuous_codingDist_joint.comp
    (continuous_id.prodMk (continuous_const.prodMk continuous_const))

private lemma measurableSet_codingDist_holder :
    MeasurableSet {p : C(I, ℝ) × C(I, ℝ) | ∃ C : ℝ,
      ∀ s t : I, |p.2 s - p.2 t| ≤ C * codingDist p.1 s t ^ (1 / 4 : ℝ)} := by
  have : Countable ratI := ratI_countable.to_subtype
  let S : ℕ → Set (C(I, ℝ) × C(I, ℝ)) := fun n =>
    {p | ∀ s t : I, |p.2 s - p.2 t| ≤ (n : ℝ) * codingDist p.1 s t ^ (1 / 4 : ℝ)}
  have hSn_eq : ∀ n : ℕ, S n = ⋂ q : ratI × ratI,
      {p : C(I, ℝ) × C(I, ℝ) |
        |p.2 (q.1 : I) - p.2 (q.2 : I)| ≤
          (n : ℝ) * codingDist p.1 (q.1 : I) (q.2 : I) ^ (1 / 4 : ℝ)} := by
    intro n
    ext p
    simp only [S, Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro h q
      exact h _ _
    · intro h s t
      let K : Set (I × I) := {u | |p.2 u.1 - p.2 u.2| ≤
        (n : ℝ) * codingDist p.1 u.1 u.2 ^ (1 / 4 : ℝ)}
      have hKclosed : IsClosed K := by
        have h1 : Continuous fun u : I × I => |p.2 u.1 - p.2 u.2| :=
          ((p.2.continuous.comp continuous_fst).sub
            (p.2.continuous.comp continuous_snd)).abs
        have h2 : Continuous fun u : I × I =>
            (n : ℝ) * codingDist p.1 u.1 u.2 ^ (1 / 4 : ℝ) :=
          continuous_const.mul
            ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 4)).comp
              (continuous_codingDist p.1))
        exact isClosed_le h1 h2
      have hdense : Dense ((ratI ×ˢ ratI : Set (I × I))) := ratI_dense.prod ratI_dense
      have hsub : (ratI ×ˢ ratI : Set (I × I)) ⊆ K := by
        rintro ⟨s, t⟩ ⟨hs, ht⟩
        exact h (⟨s, hs⟩, ⟨t, ht⟩)
      have hu : (s, t) ∈ closure ((ratI ×ˢ ratI : Set (I × I))) := by
        rw [hdense.closure_eq]
        exact Set.mem_univ _
      exact hKclosed.closure_subset_iff.mpr hsub hu
  have hSm : ∀ n : ℕ, MeasurableSet (S n) := by
    intro n
    rw [hSn_eq n]
    refine MeasurableSet.iInter fun q => ?_
    have h1 : Measurable fun p : C(I, ℝ) × C(I, ℝ) =>
        |p.2 (q.1 : I) - p.2 (q.2 : I)| := by
      have hc1 : Continuous fun p : C(I, ℝ) × C(I, ℝ) => p.2 (q.1 : I) :=
        (continuous_eval_const (q.1 : I)).comp continuous_snd
      have hc2 : Continuous fun p : C(I, ℝ) × C(I, ℝ) => p.2 (q.2 : I) :=
        (continuous_eval_const (q.2 : I)).comp continuous_snd
      exact (hc1.sub hc2).abs.measurable
    have h2 : Measurable fun p : C(I, ℝ) × C(I, ℝ) =>
        (n : ℝ) * codingDist p.1 (q.1 : I) (q.2 : I) ^ (1 / 4 : ℝ) := by
      have hc : Continuous fun p : C(I, ℝ) × C(I, ℝ) =>
          codingDist p.1 (q.1 : I) (q.2 : I) :=
        (continuous_codingDist_eval (q.1 : I) (q.2 : I)).comp continuous_fst
      exact measurable_const.mul
        ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 4)).comp hc).measurable
    exact measurableSet_le h1 h2
  have hEq : {p : C(I, ℝ) × C(I, ℝ) | ∃ C : ℝ,
      ∀ s t : I, |p.2 s - p.2 t| ≤ C * codingDist p.1 s t ^ (1 / 4 : ℝ)} =
      ⋃ n : ℕ, S n := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨C, hC⟩
      obtain ⟨n, hn⟩ := exists_nat_ge C
      refine ⟨n, fun s t => ?_⟩
      have hpow : 0 ≤ codingDist p.1 s t ^ (1 / 4 : ℝ) :=
        Real.rpow_nonneg (codingDist_nonneg p.1 s t) _
      calc |p.2 s - p.2 t| ≤ C * codingDist p.1 s t ^ (1 / 4 : ℝ) := hC s t
        _ ≤ (n : ℝ) * codingDist p.1 s t ^ (1 / 4 : ℝ) := by gcongr
    · rintro ⟨n, hn⟩
      exact ⟨(n : ℝ), fun s t => by simpa using hn s t⟩
  rw [hEq]
  exact MeasurableSet.iUnion hSm

private lemma goodProps_of_gaussian {e : C(I, ℝ)} {Q : Set I} (hQcount : Q.Countable)
    (h0 : e 0 = 0) (he_nonneg : ∀ t, 0 ≤ e t) {K : ℝ≥0}
    (heH : HolderWith K (1 / 4 : ℝ≥0) e) {ν : Measure C(I, ℝ)}
    (hg : IsGaussianProcess (fun (t : I) (z : C(I, ℝ)) => z t) ν)
    (hm : ∀ t, ∫ z, z t ∂ν = 0)
    (hc : ∀ s t, ∫ z, z s * z t ∂ν = intervalMin e s t) :
    ∀ᵐ z ∂ν, GoodProps Q e z := by
  have hα0 : (0 : ℝ≥0) < 1 / 4 := by norm_num
  have hEq := ae_forall_eq_of_codingDist_eq_zero hα0 heH hg hm hc
  have hPairs := ae_forall_densePairs h0 hα0 heH hg hm hc hQcount
  have hHolder := ae_exists_abs_sub_le_codingDist_rpow hα0 heH hg hm hc
    (β := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
  have hBranch : ∀ᵐ z ∂ν, BranchArcProps e z Q := by
    have : Countable Q := hQcount.to_subtype
    simp only [BranchArcProps]
    rw [ae_all_iff]
    intro p
    rw [ae_all_iff]
    intro q
    let c : I := ancestorTime e (p.1 : I) (intervalMin e (p.1 : I) (p.2 : I))
    have hcarc := ae_forall_isTreeArc_exists_lt h0 hα0 heH hg hm hc c
    filter_upwards [hcarc] with z hz
    intro δ hδ hδle
    have harc : IsTreeArc e (treeArc e c (q : I)) 0 δ := by
      intro x hx y hy
      exact isTreeArc_treeArc h0 he_nonneg c (q : I) x
        ⟨hx.1, hx.2.trans hδle⟩ y ⟨hy.1, hy.2.trans hδle⟩
    have h0c : codingDist e (treeArc e c (q : I) 0) c = 0 :=
      codingDist_treeArc_zero c (q : I)
    exact hz (treeArc e c (q : I)) 0 δ hδ harc h0c
  filter_upwards [hEq, hPairs, hHolder, hBranch] with z hzEq hzPairs hzHolder hzBranch
  obtain ⟨C, hC⟩ := hzHolder
  constructor
  · intro p
    have hcont : ContinuousOn (fun x => z (treeArc e (p.1 : I) (p.2 : I) x))
        (Icc 0 (codingDist e (p.1 : I) (p.2 : I))) :=
      continuousOn_treeArc_of_holder h0 he_nonneg hC (p.1 : I) (p.2 : I)
    have hreal : RealArcProps e z (p.1 : I) (p.2 : I) := by
      simpa [RealArcProps, DenseArcProps] using hzPairs p
    exact countableArcProps_of_real hcont hreal
  · intro p q
    let c : I := ancestorTime e (p.1 : I) (intervalMin e (p.1 : I) (p.2 : I))
    intro δ hδ hδle
    have hδpos : (0 : ℝ) < (δ : ℝ) := hδ
    have hδle' : (δ : ℝ) ≤ codingDist e c (q : I) := hδle
    obtain ⟨w, hwmem, hwlt⟩ := hzBranch p q (δ : ℝ) hδpos hδle'
    have hwIcc : w ∈ Icc (0 : ℝ) (δ : ℝ) := ⟨hwmem.1.le, hwmem.2⟩
    have hcont_cq : ContinuousOn (fun x => z (treeArc e c (q : I) x))
        (Icc 0 (codingDist e c (q : I))) :=
      continuousOn_treeArc_of_holder h0 he_nonneg hC c (q : I)
    obtain ⟨x, hx0, hxle, hxlt⟩ :=
      exists_rat_Icc_lt_of_continuousOn hcont_cq (le_refl 0) hδpos hδle' hwIcc hwlt
    have hxpos : (0 : ℝ) < (x : ℝ) := by
      by_contra hnp
      have hxeq : (x : ℝ) = 0 := le_antisymm (le_of_not_gt hnp) hx0
      rw [hxeq] at hxlt
      have hz0 : z (treeArc e c (q : I) 0) = z c :=
        hzEq _ _ (codingDist_treeArc_zero c (q : I))
      rw [hz0] at hxlt
      exact lt_irrefl _ hxlt
    exact ⟨x, hxpos, hxle, hxlt⟩

private lemma ae_fst_holder {μ : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))}
    (hμ : IsScaledCodeLimit μ) :
    ∀ᵐ p ∂(μ : Measure (C(I, ℝ) × C(I, ℝ))),
      p.1 0 = 0 ∧ (∀ t, 0 ≤ p.1 t) ∧
        ∃ K : ℝ≥0, HolderWith K (1 / 4 : ℝ≥0) p.1 := by
  have hfst : (μ : Measure (C(I, ℝ) × C(I, ℝ))).fst =
      (BGW.ContinuumTrees.StandardBrownianExcursion.law : Measure C(I, ℝ)) := by
    rw [Measure.fst, ← ProbabilityMeasure.toMeasure_map, hμ.map_fst]
  have hpos := ae_excursion_pos
  have hholder := ae_holderWith_excursion (α := (1 / 4 : ℝ≥0)) (by norm_num) (by norm_num)
  rw [← hfst] at hpos hholder
  rw [Measure.fst] at hpos hholder
  have hpos' := MeasureTheory.ae_of_ae_map measurable_fst.aemeasurable hpos
  have hholder' := MeasureTheory.ae_of_ae_map measurable_fst.aemeasurable hholder
  filter_upwards [hpos', hholder'] with p hp hh
  have h0 : p.1 0 = 0 := hp.1
  have he_nonneg : ∀ t, 0 ≤ p.1 t := by
    intro t
    rcases eq_or_lt_of_le (show (0 : I) ≤ t from t.2.1) with h | ht0
    · rw [← h]
      exact le_of_eq h0.symm
    · rcases eq_or_lt_of_le (show t ≤ (1 : I) from t.2.2) with h | ht1
      · rw [h]
        exact le_of_eq hp.2.1.symm
      · exact (hp.2.2 t ⟨ht0, ht1⟩).le
  exact ⟨h0, he_nonneg, hh⟩

private lemma ae_codingDist_holder {μ : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))}
    (hμ : IsScaledCodeLimit μ) :
    ∀ᵐ p ∂(μ : Measure (C(I, ℝ) × C(I, ℝ))), ∃ C : ℝ,
      ∀ s t : I, |p.2 s - p.2 t| ≤ C * codingDist p.1 s t ^ (1 / 4 : ℝ) := by
  refine IsScaledCodeLimit.ae_of_ae_gaussian (P := fun e z => ∃ C : ℝ,
      ∀ s t : I, |z s - z t| ≤ C * codingDist e s t ^ (1 / 4 : ℝ)) hμ
    measurableSet_codingDist_holder ?_
  filter_upwards [ae_excursion_pos,
    ae_holderWith_excursion (α := (1 / 4 : ℝ≥0)) (by norm_num) (by norm_num)]
    with e hepos heholder ν hg hm hc
  obtain ⟨K, heH⟩ := heholder
  exact ae_exists_abs_sub_le_codingDist_rpow (α := (1 / 4 : ℝ≥0)) (by norm_num) heH hg hm hc
    (β := (1 / 4 : ℝ)) (by norm_num) (by norm_num)

private lemma ae_goodProps {μ : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))}
    (hμ : IsScaledCodeLimit μ) {Q : Set I} (hQcount : Q.Countable) :
    ∀ᵐ p ∂(μ : Measure (C(I, ℝ) × C(I, ℝ))), GoodProps Q p.1 p.2 := by
  refine IsScaledCodeLimit.ae_of_ae_gaussian (P := fun e z => GoodProps Q e z) hμ
    (measurableSet_goodProps hQcount) ?_
  filter_upwards [ae_excursion_pos,
    ae_holderWith_excursion (α := (1 / 4 : ℝ≥0)) (by norm_num) (by norm_num)]
    with e hepos heholder ν hg hm hc
  have h0 : e 0 = 0 := hepos.1
  have he_nonneg : ∀ t, 0 ≤ e t := by
    intro t
    rcases eq_or_lt_of_le (show (0 : I) ≤ t from t.2.1) with h | ht0
    · rw [← h]
      exact le_of_eq h0.symm
    · rcases eq_or_lt_of_le (show t ≤ (1 : I) from t.2.2) with h | ht1
      · rw [h]
        exact le_of_eq hepos.2.1.symm
      · exact (hepos.2.2 t ⟨ht0, ht1⟩).le
  obtain ⟨K, heH⟩ := heholder
  exact goodProps_of_gaussian hQcount h0 he_nonneg heH hg hm hc

namespace IsScaledCodeLimit

variable {μ : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))}

/-- **The labels are monotone on no arc of the tree**, limits of rescaled codes. -/
theorem ae_forall_isTreeArc_not_monotoneOn (hμ : IsScaledCodeLimit μ) :
    ∀ᵐ p ∂(μ : Measure (C(I, ℝ) × C(I, ℝ))),
      ∀ (f : ℝ → I) (a b : ℝ), a < b → IsTreeArc p.1 f a b →
        ¬ MonotoneOn (fun x => p.2 (f x)) (Icc a b) ∧
          ¬ AntitoneOn (fun x => p.2 (f x)) (Icc a b) := by
  filter_upwards [ae_fst_holder hμ, ae_forall_eq_of_codingDist_eq_zero hμ,
    ae_codingDist_holder hμ, ae_goodProps hμ ratI_countable] with p hp hEq hzH hgood
  obtain ⟨h0, he_nonneg, _⟩ := hp
  obtain ⟨C, hC⟩ := hzH
  have hcont : ∀ q : ratI × ratI, ContinuousOn
      (fun x => p.2 (treeArc p.1 (q.1 : I) (q.2 : I) x))
      (Icc 0 (codingDist p.1 (q.1 : I) (q.2 : I))) := by
    intro q
    exact continuousOn_treeArc_of_holder h0 he_nonneg hC (q.1 : I) (q.2 : I)
  have hPairs : DenseArcProps p.1 p.2 ratI :=
    denseArcProps_of_goodProps hgood hcont
  exact isTreeArc_not_monotoneOn_of_denseArcProps h0 he_nonneg ratI_dense hEq hPairs

/-- **The labels attain the minimum over an arc at no two interior points**, limits of rescaled
codes. -/
theorem ae_forall_isTreeArc_exists_lt_of_eq (hμ : IsScaledCodeLimit μ) :
    ∀ᵐ p ∂(μ : Measure (C(I, ℝ) × C(I, ℝ))),
      ∀ (f : ℝ → I) (a b : ℝ), IsTreeArc p.1 f a b → ∀ x y,
        a < x → x < y → y < b → p.2 (f x) = p.2 (f y) →
          ∃ w ∈ Icc a b, p.2 (f w) < p.2 (f x) := by
  filter_upwards [ae_fst_holder hμ, ae_forall_eq_of_codingDist_eq_zero hμ,
    ae_codingDist_holder hμ, ae_goodProps hμ ratI_countable] with p hp hEq hzH hgood
  obtain ⟨h0, he_nonneg, _⟩ := hp
  obtain ⟨C, hC⟩ := hzH
  have hcont : ∀ q : ratI × ratI, ContinuousOn
      (fun x => p.2 (treeArc p.1 (q.1 : I) (q.2 : I) x))
      (Icc 0 (codingDist p.1 (q.1 : I) (q.2 : I))) := by
    intro q
    exact continuousOn_treeArc_of_holder h0 he_nonneg hC (q.1 : I) (q.2 : I)
  have hPairs : DenseArcProps p.1 p.2 ratI :=
    denseArcProps_of_goodProps hgood hcont
  exact isTreeArc_exists_lt_of_eq_of_denseArcProps h0 he_nonneg ratI_dense hEq hPairs

/-- On every arc that starts at the point of a given time, the label goes at once below its
first value, limits of rescaled codes. -/
theorem ae_forall_isTreeArc_exists_lt (hμ : IsScaledCodeLimit μ) (c : I) :
    ∀ᵐ p ∂(μ : Measure (C(I, ℝ) × C(I, ℝ))),
      ∀ (f : ℝ → I) (a b : ℝ), a < b → IsTreeArc p.1 f a b →
        codingDist p.1 (f a) c = 0 → ∃ w ∈ Ioc a b, p.2 (f w) < p.2 c := by
  let Qc : Set I := insert c ratI
  have hQccount : Qc.Countable := ratI_countable.insert c
  have hQcdense : Dense Qc :=
    Dense.mono (by intro x hx; exact Or.inr hx) ratI_dense
  filter_upwards [ae_fst_holder hμ, ae_forall_eq_of_codingDist_eq_zero hμ,
    ae_codingDist_holder hμ, ae_goodProps hμ hQccount] with p hp hEq hzH hgood
  obtain ⟨h0, he_nonneg, _⟩ := hp
  obtain ⟨C, hC⟩ := hzH
  have hcont : ∀ q : Qc × Qc, ContinuousOn
      (fun x => p.2 (treeArc p.1 (q.1 : I) (q.2 : I) x))
      (Icc 0 (codingDist p.1 (q.1 : I) (q.2 : I))) := by
    intro q
    exact continuousOn_treeArc_of_holder h0 he_nonneg hC (q.1 : I) (q.2 : I)
  have hPairs : DenseArcProps p.1 p.2 Qc := denseArcProps_of_goodProps hgood hcont
  have hDesc : ∀ q ∈ ratI, ∀ δ : ℝ, 0 < δ → δ ≤ codingDist p.1 c q →
      ∃ x ∈ Ioc 0 δ, p.2 (treeArc p.1 c q x) < p.2 c := by
    intro q hq δ hδ hδle
    have hcQc : c ∈ Qc := Or.inl rfl
    have hqQc : q ∈ Qc := Or.inr hq
    have hpair := hPairs (⟨c, hcQc⟩, ⟨q, hqQc⟩)
    obtain ⟨x, hxmem, hxlt⟩ := hpair.2.1 δ hδ hδle
    have h0c := hEq _ _ (codingDist_treeArc_zero (e := p.1) c q)
    rw [h0c] at hxlt
    exact ⟨x, hxmem, hxlt⟩
  exact isTreeArc_exists_lt_at_of_dense h0 he_nonneg ratI_dense hEq hDesc

/-- **A branch point is not a point of least label on an arc through it**, limits of rescaled
codes: at all points coded by at least three times, on every arc that starts there, the label
goes at once below its first value. -/
theorem ae_forall_branch_isTreeArc_exists_lt (hμ : IsScaledCodeLimit μ) :
    ∀ᵐ p ∂(μ : Measure (C(I, ℝ) × C(I, ℝ))),
      ∀ r s t : I, r < s → s < t → codingDist p.1 r s = 0 →
        codingDist p.1 s t = 0 →
        ∀ (f : ℝ → I) (a b : ℝ), a < b → IsTreeArc p.1 f a b →
          codingDist p.1 (f a) s = 0 → ∃ w ∈ Ioc a b, p.2 (f w) < p.2 s := by
  filter_upwards [ae_fst_holder hμ, ae_forall_eq_of_codingDist_eq_zero hμ,
    ae_goodProps hμ ratI_countable] with p hp hEq hgood
  obtain ⟨h0, he_nonneg, _⟩ := hp
  have hBranch : BranchArcProps p.1 p.2 ratI := branchArcProps_of_goodProps hgood
  exact branch_isTreeArc_exists_lt_of_denseBranch h0 he_nonneg ratI_dense hEq hBranch

end IsScaledCodeLimit

end BrownianMap

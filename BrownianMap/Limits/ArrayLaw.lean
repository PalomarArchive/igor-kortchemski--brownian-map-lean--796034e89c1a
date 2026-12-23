/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Limits.RootExchange
public import Mathlib.Probability.ProductMeasure
import all BrownianMap.Limits.RootExchange

/-!
# The root and the point of least label among uniform points

We prove that in a limit of the rescaled contour, labels and distances of uniform trees, the array
of distances between the root, a point of least label, a uniform point and a sequence of
independent uniform points has the same law as the array of distances between two independent
uniform points, the point of least label and the same independent uniform points.
-/

@[expose] public section

open MeasureTheory
open scoped unitInterval
open BGW.ContinuumTrees.Coding

namespace BrownianMap

noncomputable section

private abbrev Triple := C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)
private abbrev InfI := Fin 3 ⊕ ℕ

/-- The array of distances at the points `g i`, indexed by `ι`. -/
private def arr {ι : Type*} (D : C(I × I, ℝ)) (g : ι → I) : ι → ι → ℝ :=
  fun i j => D (g i, g j)

private lemma measurable_arr {X ι : Type*} [MeasurableSpace X] {D : X → C(I × I, ℝ)}
    {g : X → ι → I} (hD : Measurable D) (hg : Measurable g) :
    Measurable (fun x => fun i j : ι => D x (g x i, g x j)) := by
  apply measurable_pi_iff.mpr
  intro i
  apply measurable_pi_iff.mpr
  intro j
  have hgi : Measurable (fun x => g x i) := (measurable_pi_apply i).comp hg
  have hgj : Measurable (fun x => g x j) := (measurable_pi_apply j).comp hg
  exact continuous_eval.measurable.comp (hD.prodMk (hgi.prodMk hgj))

private def reindexArray {ι ι' : Type*} (e : ι' ≃ ι) (A : ι → ι → ℝ) :
    ι' → ι' → ℝ :=
  fun i j => A (e i) (e j)

private lemma measurable_reindex {ι ι' : Type*} (e : ι' ≃ ι) :
    Measurable (reindexArray e) := by
  apply measurable_pi_iff.mpr
  intro i
  apply measurable_pi_iff.mpr
  intro j
  exact (measurable_pi_apply (e j)).comp (measurable_pi_apply (e i))

private lemma measurable_gSplit {X : Type*} [MeasurableSpace X] (n : ℕ)
    {u : X → I} {T : X → Fin (n + 1) → I} (hu : Measurable u) (hT : Measurable T) :
    Measurable (fun x => gSplit (u x) (T x)) := by
  unfold gSplit
  apply measurable_sumElim
  · apply measurable_pi_iff.mpr
    intro i
    fin_cases i
    · simpa using hu
    · exact (measurable_pi_apply 0).comp hT
  · apply measurable_pi_iff.mpr
    intro i
    exact (measurable_pi_apply i.succ).comp hT

private lemma measurable_vec3 {X : Type*} [MeasurableSpace X] {f g h : X → I}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    Measurable (fun x => (![f x, g x, h x] : Fin 3 → I)) := by
  apply measurable_pi_iff.mpr
  intro i
  fin_cases i
  · simpa using hf
  · simpa using hg
  · simpa using hh

private lemma measurable_sumElim' {X α β : Type*} [MeasurableSpace X]
    {g : X → α → I} {h : X → β → I} (hg : Measurable g) (hh : Measurable h) :
    Measurable (fun x => Sum.elim (g x) (h x) : X → α ⊕ β → I) := by
  apply measurable_pi_iff.mpr
  intro i
  cases i with
  | inl a => exact (measurable_pi_apply a).comp hg
  | inr b => exact (measurable_pi_apply b).comp hh

private lemma sampled_law_reindex {π : ProbabilityMeasure Triple}
    (h : IsScaledTripleLimit π) {κ ι : Type*} [Fintype κ] [Fintype ι]
    (r : ℕ) (e : ι ≃ Fin 2 ⊕ Fin r)
    (UL : (κ → I) → I × (Fin (r + 1) → I))
    (UR : (κ → I) → (Fin (r + 1) → I))
    (hUL : MeasurePreserving UL (volume : Measure (κ → I))
      (volume : Measure (I × (Fin (r + 1) → I))))
    (hUR : MeasurePreserving UR (volume : Measure (κ → I))
      (volume : Measure (Fin (r + 1) → I))) :
    let fV : Triple × (κ → I) → ι → ι → ℝ := fun z =>
      fun i j => z.1.2.2 ((gSplit (UL z.2).1 (UL z.2).2) (e i),
                         (gSplit (UL z.2).1 (UL z.2).2) (e j))
    let fM : Triple × (κ → I) → ι → ι → ℝ := fun z =>
      fun i j => z.1.2.2 ((gSplit (leastTime z.1.2.1) (UR z.2)) (e i),
                         (gSplit (leastTime z.1.2.1) (UR z.2)) (e j))
    ((π : Measure Triple).prod (volume : Measure (κ → I))).map fV =
      ((π : Measure Triple).prod (volume : Measure (κ → I))).map fM := by
  intro fV fM
  let νκ : Measure (Triple × (κ → I)) :=
    (π : Measure Triple).prod (volume : Measure (κ → I))
  let νUT : Measure (Triple × (I × (Fin (r + 1) → I))) :=
    (π : Measure Triple).prod (volume : Measure (I × (Fin (r + 1) → I)))
  let νT : Measure (Triple × (Fin (r + 1) → I)) :=
    (π : Measure Triple).prod (volume : Measure (Fin (r + 1) → I))
  have hmapUL : MeasurePreserving (Prod.map id UL) νκ νUT :=
    (MeasurePreserving.id _).prod hUL
  have hmapUR : MeasurePreserving (Prod.map id UR) νκ νT :=
    (MeasurePreserving.id _).prod hUR
  have hperm : Measurable (reindexArray (ι := Fin 2 ⊕ Fin r) (ι' := ι) e) :=
    measurable_reindex e
  have hfunV : fV = (reindexArray e ∘ ΦUT r) ∘ Prod.map id UL := by
    funext z i j
    rfl
  have hfunM : fM = (reindexArray e ∘ ΦmT r) ∘ Prod.map id UR := by
    funext z i j
    rfl
  have h1 : (νκ.map (Prod.map id UL)).map (reindexArray e ∘ ΦUT r) =
      νκ.map ((reindexArray e ∘ ΦUT r) ∘ Prod.map id UL) :=
    Measure.map_map (hperm.comp (measurable_ΦUT r)) hmapUL.measurable
  have h2 : (νUT.map (ΦUT r)).map (reindexArray e) =
      νUT.map (reindexArray e ∘ ΦUT r) :=
    Measure.map_map hperm (measurable_ΦUT r)
  have h3 : (νT.map (ΦmT r)).map (reindexArray e) =
      νT.map (reindexArray e ∘ ΦmT r) :=
    Measure.map_map hperm (measurable_ΦmT r)
  have h4 : (νκ.map (Prod.map id UR)).map (reindexArray e ∘ ΦmT r) =
      νκ.map ((reindexArray e ∘ ΦmT r) ∘ Prod.map id UR) :=
    Measure.map_map (hperm.comp (measurable_ΦmT r)) hmapUR.measurable
  calc
    νκ.map fV = νκ.map ((reindexArray e ∘ ΦUT r) ∘ Prod.map id UL) := by rw [hfunV]
    _ = (νκ.map (Prod.map id UL)).map (reindexArray e ∘ ΦUT r) := h1.symm
    _ = νUT.map (reindexArray e ∘ ΦUT r) := by rw [hmapUL.map_eq]
    _ = (νUT.map (ΦUT r)).map (reindexArray e) := h2.symm
    _ = (νT.map (ΦmT r)).map (reindexArray e) := by rw [sampled_law_step h r]
    _ = νT.map (reindexArray e ∘ ΦmT r) := h3
    _ = (νκ.map (Prod.map id UR)).map (reindexArray e ∘ ΦmT r) := by rw [hmapUR.map_eq]
    _ = νκ.map ((reindexArray e ∘ ΦmT r) ∘ Prod.map id UR) := h4
    _ = νκ.map fM := by rw [hfunM]

private def e0 (p : ℕ) : Fin 3 ⊕ Fin p ≃ Fin (p + 3) :=
  finSumFinEquiv.trans (finCongr (Nat.add_comm 3 p))

private def eOrd4 (p : ℕ) : Fin 3 ⊕ Fin p ≃ Fin (p + 3) :=
  (e0 p).trans (Equiv.swap (0 : Fin (p + 3)) 1)

private def eOrd2 (p : ℕ) : Fin 3 ⊕ Fin p ≃ Fin (p + 3) :=
  (e0 p).trans ((Equiv.swap (1 : Fin (p + 3)) 2).trans (Equiv.swap (0 : Fin (p + 3)) 1))

private def eSplit2 (p : ℕ) : Fin 2 ⊕ Fin (p + 1) ≃ Fin (p + 3) :=
  finSumFinEquiv.trans (finCongr (by omega : 2 + (p + 1) = p + 3))

private def e4 (p : ℕ) : Fin 3 ⊕ Fin p ≃ Fin 2 ⊕ Fin (p + 1) :=
  (eOrd4 p).trans (eSplit2 p).symm

private def e2 (p : ℕ) : Fin 3 ⊕ Fin p ≃ Fin 2 ⊕ Fin (p + 1) :=
  (eOrd2 p).trans (eSplit2 p).symm

private noncomputable def arrowCongr {α β : Type*} (e : α ≃ β) : (α → I) ≃ᵐ (β → I) :=
  MeasurableEquiv.piCongrLeft (fun _ : β => I) e

private lemma arrowCongr_apply {α β : Type*} (e : α ≃ β) (x : α → I) (a : β) :
    arrowCongr e x a = x (e.symm a) := by
  rw [arrowCongr, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  simp

private lemma measurePreserving_arrowCongr {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) :
    MeasurePreserving (arrowCongr e) (volume : Measure (α → I)) (volume : Measure (β → I)) :=
  volume_measurePreserving_piCongrLeft (fun _ : β => I) e

private lemma fin_val_ofNat (p : ℕ) (k : ℕ) (hk : k < p + 3) :
    ((Fin.ofNat (p + 3) k) : ℕ) = k := by
  rw [Fin.val_ofNat]
  exact Nat.mod_eq_of_lt hk

private lemma fin_val_zero (p : ℕ) : ((0 : Fin (p + 3)) : ℕ) = 0 := by
  change ((Fin.ofNat (p + 3) 0 : Fin (p + 3)) : ℕ) = 0
  exact fin_val_ofNat p 0 (by omega)

private lemma fin_val_one (p : ℕ) : ((1 : Fin (p + 3)) : ℕ) = 1 := by
  change ((Fin.ofNat (p + 3) 1 : Fin (p + 3)) : ℕ) = 1
  exact fin_val_ofNat p 1 (by omega)

private lemma fin_val_two (p : ℕ) : ((2 : Fin (p + 3)) : ℕ) = 2 := by
  change ((Fin.ofNat (p + 3) 2 : Fin (p + 3)) : ℕ) = 2
  exact fin_val_ofNat p 2 (by omega)

private lemma fin_one_ne_zero (p : ℕ) : (1 : Fin (p + 3)) ≠ 0 := by
  intro h; have hv := congrArg Fin.val h; rw [fin_val_one, fin_val_zero] at hv; norm_num at hv

private lemma fin_two_ne_zero (p : ℕ) : (2 : Fin (p + 3)) ≠ 0 := by
  intro h; have hv := congrArg Fin.val h; rw [fin_val_two, fin_val_zero] at hv; norm_num at hv

private lemma fin_two_ne_one (p : ℕ) : (2 : Fin (p + 3)) ≠ 1 := by
  intro h; have hv := congrArg Fin.val h; rw [fin_val_two, fin_val_one] at hv; norm_num at hv

private lemma swap12_0 (p : ℕ) : (Equiv.swap (1 : Fin (p + 3)) 2) 0 = 0 := by
  apply Equiv.swap_apply_of_ne_of_ne
  · intro h; exact fin_one_ne_zero p h.symm
  · intro h; exact fin_two_ne_zero p h.symm

private lemma swap12_1 (p : ℕ) : (Equiv.swap (1 : Fin (p + 3)) 2) 1 = 2 := Equiv.swap_apply_left 1 2
private lemma swap12_2 (p : ℕ) :
    (Equiv.swap (1 : Fin (p + 3)) 2) 2 = 1 := Equiv.swap_apply_right 1 2
private lemma swap01_0 (p : ℕ) : (Equiv.swap (0 : Fin (p + 3)) 1) 0 = 1 := Equiv.swap_apply_left 0 1
private lemma swap01_1 (p : ℕ) :
    (Equiv.swap (0 : Fin (p + 3)) 1) 1 = 0 := Equiv.swap_apply_right 0 1
private lemma swap01_2 (p : ℕ) : (Equiv.swap (0 : Fin (p + 3)) 1) 2 = 2 :=
  Equiv.swap_apply_of_ne_of_ne (fin_two_ne_zero p) (fin_two_ne_one p)

private lemma finSum_e0_symm (p : ℕ) (y : Fin (p + 3)) :
    finSumFinEquiv ((e0 p).symm y) = (finCongr (Nat.add_comm 3 p)).symm y := by
  simp [e0]

private lemma succ3_val (p : ℕ) (k : Fin p) :
    ((Fin.succ (Fin.succ (Fin.succ k)) : Fin (p + 3)) : ℕ) = k.val + 3 := by
  simp [Fin.val_succ]

private lemma succ3_ne_zero (p : ℕ) (k : Fin p) :
    Fin.succ (Fin.succ (Fin.succ k)) ≠ (0 : Fin (p + 3)) := by
  intro h; have hv := congrArg Fin.val h; rw [succ3_val, fin_val_zero] at hv; omega

private lemma succ3_ne_one (p : ℕ) (k : Fin p) :
    Fin.succ (Fin.succ (Fin.succ k)) ≠ (1 : Fin (p + 3)) := by
  intro h; have hv := congrArg Fin.val h; rw [succ3_val, fin_val_one] at hv; omega

private lemma succ3_ne_two (p : ℕ) (k : Fin p) :
    Fin.succ (Fin.succ (Fin.succ k)) ≠ (2 : Fin (p + 3)) := by
  intro h; have hv := congrArg Fin.val h; rw [succ3_val, fin_val_two] at hv; omega

private lemma eOrd4_symm_zero (p : ℕ) : (eOrd4 p).symm 0 = Sum.inl 1 := by
  apply finSumFinEquiv.injective
  rw [eOrd4, Equiv.symm_trans_apply, finSum_e0_symm]
  simp [Equiv.swap_apply_left, finSumFinEquiv_apply_left]
  ext; simp

private lemma eOrd4_symm_one (p : ℕ) : (eOrd4 p).symm 1 = Sum.inl 0 := by
  apply finSumFinEquiv.injective
  rw [eOrd4, Equiv.symm_trans_apply, finSum_e0_symm]
  simp [Equiv.swap_apply_right, finSumFinEquiv_apply_left]
  ext; simp

private lemma eOrd4_symm_two (p : ℕ) : (eOrd4 p).symm 2 = Sum.inl 2 := by
  apply finSumFinEquiv.injective
  rw [eOrd4, Equiv.symm_trans_apply, finSum_e0_symm, Equiv.symm_swap]
  rw [swap01_2 p]
  simp [finSumFinEquiv_apply_left]
  ext; simp

private lemma eOrd4_symm_succ (p : ℕ) (k : Fin p) :
    (eOrd4 p).symm (Fin.succ (Fin.succ (Fin.succ k))) = Sum.inr k := by
  apply finSumFinEquiv.injective
  rw [eOrd4, Equiv.symm_trans_apply, finSum_e0_symm, Equiv.symm_swap]
  have h : (Equiv.swap (0 : Fin (p + 3)) 1) (Fin.succ (Fin.succ (Fin.succ k))) =
      Fin.succ (Fin.succ (Fin.succ k)) := by
    apply Equiv.swap_apply_of_ne_of_ne
    · intro h; exact succ3_ne_zero p k h
    · intro h; exact succ3_ne_one p k h
  rw [h, finSumFinEquiv_apply_right]
  ext
  simp [Fin.val_succ]
  omega

private lemma eOrd4_apply_one (p : ℕ) : eOrd4 p (Sum.inl 1) = 0 := by
  rw [← eOrd4_symm_zero p, Equiv.apply_symm_apply]

private lemma eOrd4_apply_zero (p : ℕ) : eOrd4 p (Sum.inl 0) = 1 := by
  rw [← eOrd4_symm_one p, Equiv.apply_symm_apply]

private lemma eOrd4_apply_two (p : ℕ) : eOrd4 p (Sum.inl 2) = 2 := by
  rw [← eOrd4_symm_two p, Equiv.apply_symm_apply]

private lemma eOrd4_apply_inr (p : ℕ) (k : Fin p) :
    eOrd4 p (Sum.inr k) = Fin.succ (Fin.succ (Fin.succ k)) := by
  rw [← eOrd4_symm_succ p k, Equiv.apply_symm_apply]

private lemma e4_apply_zero (p : ℕ) : e4 p (Sum.inl 0) = Sum.inl 1 := by
  apply (eSplit2 p).injective
  simp [e4, eOrd4_apply_zero, eSplit2, finSumFinEquiv_apply_left]
  ext; simp

private lemma e4_apply_one (p : ℕ) : e4 p (Sum.inl 1) = Sum.inl 0 := by
  apply (eSplit2 p).injective
  simp [e4, eOrd4_apply_one, eSplit2, finSumFinEquiv_apply_left]
  ext; simp

private lemma e4_apply_two (p : ℕ) : e4 p (Sum.inl 2) = Sum.inr 0 := by
  apply (eSplit2 p).injective
  simp [e4, eOrd4_apply_two, eSplit2, finSumFinEquiv_apply_right]
  ext; simp

private lemma e4_apply_inr (p : ℕ) (k : Fin p) : e4 p (Sum.inr k) = Sum.inr k.succ := by
  apply (eSplit2 p).injective
  simp [e4, eOrd4_apply_inr, eSplit2, finSumFinEquiv_apply_right]
  ext
  simp [Fin.val_succ]

private lemma eOrd2_symm_zero (p : ℕ) : (eOrd2 p).symm 0 = Sum.inl 2 := by
  apply finSumFinEquiv.injective
  rw [eOrd2, Equiv.symm_trans_apply, Equiv.symm_trans_apply]
  simp only [Equiv.symm_swap]
  rw [swap01_0 p, swap12_1 p, finSum_e0_symm]
  simp [finSumFinEquiv_apply_left]
  ext; simp

private lemma eOrd2_symm_one (p : ℕ) : (eOrd2 p).symm 1 = Sum.inl 0 := by
  apply finSumFinEquiv.injective
  rw [eOrd2, Equiv.symm_trans_apply, Equiv.symm_trans_apply]
  simp only [Equiv.symm_swap]
  rw [swap01_1 p, swap12_0 p, finSum_e0_symm]
  simp [finSumFinEquiv_apply_left]
  ext; simp

private lemma eOrd2_symm_two (p : ℕ) : (eOrd2 p).symm 2 = Sum.inl 1 := by
  apply finSumFinEquiv.injective
  rw [eOrd2, Equiv.symm_trans_apply, Equiv.symm_trans_apply]
  simp only [Equiv.symm_swap]
  rw [swap01_2 p, swap12_2 p, finSum_e0_symm]
  simp [finSumFinEquiv_apply_left]
  ext; simp

private lemma eOrd2_symm_succ (p : ℕ) (k : Fin p) :
    (eOrd2 p).symm (Fin.succ (Fin.succ (Fin.succ k))) = Sum.inr k := by
  apply finSumFinEquiv.injective
  rw [eOrd2, Equiv.symm_trans_apply, Equiv.symm_trans_apply]
  simp only [Equiv.symm_swap]
  have h12 : (Equiv.swap (1 : Fin (p + 3)) 2) (Fin.succ (Fin.succ (Fin.succ k))) =
      Fin.succ (Fin.succ (Fin.succ k)) := by
    apply Equiv.swap_apply_of_ne_of_ne
    · intro h; exact succ3_ne_one p k h
    · intro h; exact succ3_ne_two p k h
  have h01 : (Equiv.swap (0 : Fin (p + 3)) 1) (Fin.succ (Fin.succ (Fin.succ k))) =
      Fin.succ (Fin.succ (Fin.succ k)) := by
    apply Equiv.swap_apply_of_ne_of_ne
    · intro h; exact succ3_ne_zero p k h
    · intro h; exact succ3_ne_one p k h
  rw [h01, h12, finSum_e0_symm, finSumFinEquiv_apply_right]
  ext
  simp [Fin.val_succ]
  omega

private lemma eOrd2_apply_two (p : ℕ) : eOrd2 p (Sum.inl 2) = 0 := by
  rw [← eOrd2_symm_zero p, Equiv.apply_symm_apply]

private lemma eOrd2_apply_zero (p : ℕ) : eOrd2 p (Sum.inl 0) = 1 := by
  rw [← eOrd2_symm_one p, Equiv.apply_symm_apply]

private lemma eOrd2_apply_one (p : ℕ) : eOrd2 p (Sum.inl 1) = 2 := by
  rw [← eOrd2_symm_two p, Equiv.apply_symm_apply]

private lemma eOrd2_apply_inr (p : ℕ) (k : Fin p) :
    eOrd2 p (Sum.inr k) = Fin.succ (Fin.succ (Fin.succ k)) := by
  rw [← eOrd2_symm_succ p k, Equiv.apply_symm_apply]

private lemma e2_apply_zero (p : ℕ) : e2 p (Sum.inl 0) = Sum.inl 1 := by
  apply (eSplit2 p).injective
  simp [e2, eOrd2_apply_zero, eSplit2, finSumFinEquiv_apply_left]
  ext; simp

private lemma e2_apply_one (p : ℕ) : e2 p (Sum.inl 1) = Sum.inr 0 := by
  apply (eSplit2 p).injective
  simp [e2, eOrd2_apply_one, eSplit2, finSumFinEquiv_apply_right]
  ext; simp

private lemma e2_apply_two (p : ℕ) : e2 p (Sum.inl 2) = Sum.inl 0 := by
  apply (eSplit2 p).injective
  simp [e2, eOrd2_apply_two, eSplit2, finSumFinEquiv_apply_left]
  ext; simp

private lemma e2_apply_inr (p : ℕ) (k : Fin p) : e2 p (Sum.inr k) = Sum.inr k.succ := by
  apply (eSplit2 p).injective
  simp [e2, eOrd2_apply_inr, eSplit2, finSumFinEquiv_apply_right]
  ext
  simp [Fin.val_succ]

private noncomputable def UL4 (p : ℕ) : (Fin 3 ⊕ Fin p → I) → I × (Fin (p + 2) → I) :=
  fun w => eT (p + 2) (arrowCongr (eOrd4 p) w)

private noncomputable def UR4 (p : ℕ) : (Fin 3 ⊕ Fin p → I) → (Fin (p + 2) → I) :=
  fun w => (UL4 p w).2

private lemma measurePreserving_UL4 (p : ℕ) :
    MeasurePreserving (UL4 p) (volume : Measure (Fin 3 ⊕ Fin p → I))
      (volume : Measure (I × (Fin (p + 2) → I))) :=
  (measurePreserving_eT (p + 2)).comp (measurePreserving_arrowCongr (eOrd4 p))

private lemma measurePreserving_UR4 (p : ℕ) :
    MeasurePreserving (UR4 p) (volume : Measure (Fin 3 ⊕ Fin p → I))
      (volume : Measure (Fin (p + 2) → I)) :=
  measurePreserving_snd.comp (measurePreserving_UL4 p)

private lemma UL4_fst (p : ℕ) (w : Fin 3 ⊕ Fin p → I) :
    (UL4 p w).1 = w (Sum.inl 1) := by
  simp [UL4, eT_apply, arrowCongr_apply, eOrd4_symm_zero]

private lemma UR4_apply_zero (p : ℕ) (w : Fin 3 ⊕ Fin p → I) :
    UR4 p w 0 = w (Sum.inl 0) := by
  simp [UR4, UL4, eT_apply, arrowCongr_apply, eOrd4_symm_one, Fin.tail, Fin.succ_zero_eq_one]

private lemma UR4_apply_one (p : ℕ) (w : Fin 3 ⊕ Fin p → I) :
    UR4 p w 1 = w (Sum.inl 2) := by
  simp [UR4, UL4, eT_apply, arrowCongr_apply, eOrd4_symm_two, Fin.tail, Fin.succ_one_eq_two]

private lemma UR4_apply_succ_succ (p : ℕ) (w : Fin 3 ⊕ Fin p → I) (k : Fin p) :
    UR4 p w (Fin.succ (Fin.succ k)) = w (Sum.inr k) := by
  simp [UR4, UL4, eT_apply, arrowCongr_apply, eOrd4_symm_succ, Fin.tail]

private lemma UL4_snd_zero (p : ℕ) (w : Fin 3 ⊕ Fin p → I) :
    (UL4 p w).2 0 = w (Sum.inl 0) := UR4_apply_zero p w

private lemma UL4_snd_one (p : ℕ) (w : Fin 3 ⊕ Fin p → I) :
    (UL4 p w).2 1 = w (Sum.inl 2) := UR4_apply_one p w

private lemma UL4_snd_succ_succ (p : ℕ) (w : Fin 3 ⊕ Fin p → I) (k : Fin p) :
    (UL4 p w).2 (Fin.succ (Fin.succ k)) = w (Sum.inr k) :=
  UR4_apply_succ_succ p w k

private noncomputable def UL2 (p : ℕ) : (Fin 3 ⊕ Fin p → I) → I × (Fin (p + 2) → I) :=
  fun w => eT (p + 2) (arrowCongr (eOrd2 p) w)

private noncomputable def UR2 (p : ℕ) : (Fin 3 ⊕ Fin p → I) → (Fin (p + 2) → I) :=
  fun w => (UL2 p w).2

private lemma measurePreserving_UL2 (p : ℕ) :
    MeasurePreserving (UL2 p) (volume : Measure (Fin 3 ⊕ Fin p → I))
      (volume : Measure (I × (Fin (p + 2) → I))) :=
  (measurePreserving_eT (p + 2)).comp (measurePreserving_arrowCongr (eOrd2 p))

private lemma measurePreserving_UR2 (p : ℕ) :
    MeasurePreserving (UR2 p) (volume : Measure (Fin 3 ⊕ Fin p → I))
      (volume : Measure (Fin (p + 2) → I)) :=
  measurePreserving_snd.comp (measurePreserving_UL2 p)

private lemma UL2_fst (p : ℕ) (w : Fin 3 ⊕ Fin p → I) :
    (UL2 p w).1 = w (Sum.inl 2) := by
  simp [UL2, eT_apply, arrowCongr_apply, eOrd2_symm_zero]

private lemma UR2_apply_zero (p : ℕ) (w : Fin 3 ⊕ Fin p → I) :
    UR2 p w 0 = w (Sum.inl 0) := by
  simp [UR2, UL2, eT_apply, arrowCongr_apply, eOrd2_symm_one, Fin.tail, Fin.succ_zero_eq_one]

private lemma UR2_apply_one (p : ℕ) (w : Fin 3 ⊕ Fin p → I) :
    UR2 p w 1 = w (Sum.inl 1) := by
  simp [UR2, UL2, eT_apply, arrowCongr_apply, eOrd2_symm_two, Fin.tail, Fin.succ_one_eq_two]

private lemma UR2_apply_succ_succ (p : ℕ) (w : Fin 3 ⊕ Fin p → I) (k : Fin p) :
    UR2 p w (Fin.succ (Fin.succ k)) = w (Sum.inr k) := by
  simp [UR2, UL2, eT_apply, arrowCongr_apply, eOrd2_symm_succ, Fin.tail]

private lemma UL2_snd_zero (p : ℕ) (w : Fin 3 ⊕ Fin p → I) :
    (UL2 p w).2 0 = w (Sum.inl 0) := UR2_apply_zero p w

private lemma UL2_snd_one (p : ℕ) (w : Fin 3 ⊕ Fin p → I) :
    (UL2 p w).2 1 = w (Sum.inl 1) := UR2_apply_one p w

private lemma UL2_snd_succ_succ (p : ℕ) (w : Fin 3 ⊕ Fin p → I) (k : Fin p) :
    (UL2 p w).2 (Fin.succ (Fin.succ k)) = w (Sum.inr k) :=
  UR2_apply_succ_succ p w k

private noncomputable def gM0 (p : ℕ) (x : Triple) (w : Fin 3 ⊕ Fin p → I) :
    Fin 3 ⊕ Fin p → I :=
  Sum.elim ![0, leastTime x.2.1, w (Sum.inl 2)] (fun k : Fin p => w (Sum.inr k))

private noncomputable def gM1 (p : ℕ) (x : Triple) (w : Fin 3 ⊕ Fin p → I) :
    Fin 3 ⊕ Fin p → I :=
  Sum.elim ![w (Sum.inl 0), leastTime x.2.1, w (Sum.inl 2)] (fun k : Fin p => w (Sum.inr k))

private noncomputable def gM3 (p : ℕ) (w : Fin 3 ⊕ Fin p → I) : Fin 3 ⊕ Fin p → I :=
  Sum.elim ![w (Sum.inl 0), w (Sum.inl 1), w (Sum.inl 2)] (fun k : Fin p => w (Sum.inr k))

private noncomputable def gM4 (p : ℕ) (x : Triple) (w : Fin 3 ⊕ Fin p → I) :
    Fin 3 ⊕ Fin p → I :=
  Sum.elim ![w (Sum.inl 0), w (Sum.inl 1), leastTime x.2.1] (fun k : Fin p => w (Sum.inr k))

private noncomputable def arrM1 (p : ℕ) (z : Triple × (Fin 3 ⊕ Fin p → I)) :
    Fin 3 ⊕ Fin p → Fin 3 ⊕ Fin p → ℝ :=
  arr z.1.2.2 (gM1 p z.1 z.2)

private noncomputable def arrM3 (p : ℕ) (z : Triple × (Fin 3 ⊕ Fin p → I)) :
    Fin 3 ⊕ Fin p → Fin 3 ⊕ Fin p → ℝ :=
  arr z.1.2.2 (gM3 p z.2)

private noncomputable def arrM4 (p : ℕ) (z : Triple × (Fin 3 ⊕ Fin p → I)) :
    Fin 3 ⊕ Fin p → Fin 3 ⊕ Fin p → ℝ :=
  arr z.1.2.2 (gM4 p z.1 z.2)

private lemma gSplit_UL4_e4 (p : ℕ) (w : Fin 3 ⊕ Fin p → I) (i : Fin 3 ⊕ Fin p) :
    gSplit (UL4 p w).1 (UL4 p w).2 (e4 p i) = gM3 p w i := by
  rcases i with i | k
  · fin_cases i
    · simp [e4_apply_zero, gSplit, gM3, UL4_snd_zero]
    · simp [e4_apply_one, gSplit, gM3, UL4_fst]
    · simp [e4_apply_two, gSplit, gM3, UL4_snd_one, Fin.succ_zero_eq_one]
  · simp [e4_apply_inr, gSplit, gM3, UL4_snd_succ_succ]

private lemma gSplit_UR4_e4 (p : ℕ) (x : Triple) (w : Fin 3 ⊕ Fin p → I)
    (i : Fin 3 ⊕ Fin p) :
    gSplit (leastTime x.2.1) (UR4 p w) (e4 p i) = gM1 p x w i := by
  rcases i with i | k
  · fin_cases i
    · simp [e4_apply_zero, gSplit, gM1, UR4_apply_zero]
    · simp [e4_apply_one, gSplit, gM1]
    · simp [e4_apply_two, gSplit, gM1, UR4_apply_one, Fin.succ_zero_eq_one]
  · simp [e4_apply_inr, gSplit, gM1, UR4_apply_succ_succ]

private lemma gSplit_UL2_e2 (p : ℕ) (w : Fin 3 ⊕ Fin p → I) (i : Fin 3 ⊕ Fin p) :
    gSplit (UL2 p w).1 (UL2 p w).2 (e2 p i) = gM3 p w i := by
  rcases i with i | k
  · fin_cases i
    · simp [e2_apply_zero, gSplit, gM3, UL2_snd_zero]
    · simp [e2_apply_one, gSplit, gM3, UL2_snd_one, Fin.succ_zero_eq_one]
    · simp [e2_apply_two, gSplit, gM3, UL2_fst]
  · simp [e2_apply_inr, gSplit, gM3, UL2_snd_succ_succ]

private lemma gSplit_UR2_e2 (p : ℕ) (x : Triple) (w : Fin 3 ⊕ Fin p → I)
    (i : Fin 3 ⊕ Fin p) :
    gSplit (leastTime x.2.1) (UR2 p w) (e2 p i) = gM4 p x w i := by
  rcases i with i | k
  · fin_cases i
    · simp [e2_apply_zero, gSplit, gM4, UR2_apply_zero]
    · simp [e2_apply_one, gSplit, gM4, UR2_apply_one, Fin.succ_zero_eq_one]
    · simp [e2_apply_two, gSplit, gM4]
  · simp [e2_apply_inr, gSplit, gM4, UR2_apply_succ_succ]

private lemma arrM1_eq_arrM3 {π : ProbabilityMeasure Triple}
    (h : IsScaledTripleLimit π) (p : ℕ) :
    ((π : Measure Triple).prod (volume : Measure (Fin 3 ⊕ Fin p → I))).map (arrM1 p) =
      ((π : Measure Triple).prod (volume : Measure (Fin 3 ⊕ Fin p → I))).map (arrM3 p) := by
  have hstep := sampled_law_reindex h (p + 1) (e4 p) (UL4 p) (UR4 p)
    (measurePreserving_UL4 p) (measurePreserving_UR4 p)
  have hfun₁ : (fun z : Triple × (Fin 3 ⊕ Fin p → I) => fun i j : Fin 3 ⊕ Fin p =>
      z.1.2.2 ((gSplit (UL4 p z.2).1 (UL4 p z.2).2) (e4 p i),
        (gSplit (UL4 p z.2).1 (UL4 p z.2).2) (e4 p j))) = arrM3 p := by
    funext z i j
    simp only [arrM3, arr]
    rw [gSplit_UL4_e4 p z.2 i, gSplit_UL4_e4 p z.2 j]
  have hfun₂ : (fun z : Triple × (Fin 3 ⊕ Fin p → I) => fun i j : Fin 3 ⊕ Fin p =>
      z.1.2.2 ((gSplit (leastTime z.1.2.1) (UR4 p z.2)) (e4 p i),
        (gSplit (leastTime z.1.2.1) (UR4 p z.2)) (e4 p j))) = arrM1 p := by
    funext z i j
    simp only [arrM1, arr]
    rw [gSplit_UR4_e4 p z.1 z.2 i, gSplit_UR4_e4 p z.1 z.2 j]
  rw [hfun₁, hfun₂] at hstep
  exact hstep.symm

private lemma arrM3_eq_arrM4 {π : ProbabilityMeasure Triple}
    (h : IsScaledTripleLimit π) (p : ℕ) :
    ((π : Measure Triple).prod (volume : Measure (Fin 3 ⊕ Fin p → I))).map (arrM3 p) =
      ((π : Measure Triple).prod (volume : Measure (Fin 3 ⊕ Fin p → I))).map (arrM4 p) := by
  have hstep := sampled_law_reindex h (p + 1) (e2 p) (UL2 p) (UR2 p)
    (measurePreserving_UL2 p) (measurePreserving_UR2 p)
  have hfun₁ : (fun z : Triple × (Fin 3 ⊕ Fin p → I) => fun i j : Fin 3 ⊕ Fin p =>
      z.1.2.2 ((gSplit (UL2 p z.2).1 (UL2 p z.2).2) (e2 p i),
        (gSplit (UL2 p z.2).1 (UL2 p z.2).2) (e2 p j))) = arrM3 p := by
    funext z i j
    simp only [arrM3, arr]
    rw [gSplit_UL2_e2 p z.2 i, gSplit_UL2_e2 p z.2 j]
  have hfun₂ : (fun z : Triple × (Fin 3 ⊕ Fin p → I) => fun i j : Fin 3 ⊕ Fin p =>
      z.1.2.2 ((gSplit (leastTime z.1.2.1) (UR2 p z.2)) (e2 p i),
        (gSplit (leastTime z.1.2.1) (UR2 p z.2)) (e2 p j))) = arrM4 p := by
    funext z i j
    simp only [arrM4, arr]
    rw [gSplit_UR2_e2 p z.1 z.2 i, gSplit_UR2_e2 p z.1 z.2 j]
  rw [hfun₁, hfun₂] at hstep
  exact hstep

private lemma ae_lt_one_I : ∀ᵐ v : I, (v : ℝ) < 1 := by
  rw [ae_iff]
  have hset : {v : I | ¬ (v : ℝ) < 1} = {1} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro h; apply Subtype.ext; exact le_antisymm v.property.2 (le_of_not_gt h)
    · intro h; subst h; norm_num
  rw [hset]
  exact measure_singleton 1

private noncomputable def gL (p : ℕ) (x : Triple) (w : Fin (p + 1) → I) :
    Fin 3 ⊕ Fin p → I :=
  Sum.elim ![0, leastTime x.2.1, w 0] (fun k : Fin p => w k.succ)

private noncomputable def gR (p : ℕ) (x : Triple) (v : I) (w : Fin (p + 1) → I) :
    Fin 3 ⊕ Fin p → I :=
  Sum.elim ![v, leastTime x.2.1, w 0] (fun k : Fin p => w k.succ)

private noncomputable def FL3 (p : ℕ) (x : Triple) (w : Fin (p + 1) → I) :
    Fin 3 ⊕ Fin p → Fin 3 ⊕ Fin p → ℝ :=
  arr x.2.2 (gL p x w)

private noncomputable def FR3 (p : ℕ) (x : Triple) (v : I) (w : Fin (p + 1) → I) :
    Fin 3 ⊕ Fin p → Fin 3 ⊕ Fin p → ℝ :=
  arr x.2.2 (gR p x v w)

private lemma measurable_gL (p : ℕ) :
    Measurable (fun z : Triple × (Fin (p + 1) → I) => gL p z.1 z.2) := by
  apply measurable_sumElim'
  · apply measurable_vec3
    · exact measurable_const
    · have hlabel : Measurable
          (fun z : Triple × (Fin (p + 1) → I) => z.1.2.1) := by fun_prop
      exact measurable_leastTime.comp hlabel
    · exact (measurable_pi_apply 0).comp measurable_snd
  · apply measurable_pi_iff.mpr
    intro k
    exact (measurable_pi_apply k.succ).comp measurable_snd

private lemma measurable_gR (p : ℕ) :
    Measurable (fun z : Triple × (I × (Fin (p + 1) → I)) => gR p z.1 z.2.1 z.2.2) := by
  apply measurable_sumElim'
  · apply measurable_vec3
    · exact (by fun_prop : Measurable fun z : Triple × (I × (Fin (p + 1) → I)) => z.2.1)
    · have hlabel : Measurable
          (fun z : Triple × (I × (Fin (p + 1) → I)) => z.1.2.1) := by fun_prop
      exact measurable_leastTime.comp hlabel
    · exact (measurable_pi_apply 0).comp (measurable_snd.comp measurable_snd)
  · apply measurable_pi_iff.mpr
    intro k
    exact (measurable_pi_apply k.succ).comp (measurable_snd.comp measurable_snd)

private lemma measurable_FL3 (p : ℕ) :
    Measurable (fun z : Triple × (Fin (p + 1) → I) => FL3 p z.1 z.2) := by
  have hD : Measurable (fun z : Triple × (Fin (p + 1) → I) => z.1.2.2) := by fun_prop
  exact measurable_arr hD (measurable_gL p)

private lemma measurable_FR3 (p : ℕ) :
    Measurable (fun z : Triple × (I × (Fin (p + 1) → I)) => FR3 p z.1 z.2.1 z.2.2) := by
  have hD : Measurable (fun z : Triple × (I × (Fin (p + 1) → I)) => z.1.2.2) := by fun_prop
  exact measurable_arr hD (measurable_gR p)

private noncomputable def shiftFin (p : ℕ) (v : I) (w : Fin (p + 1) → I) :
    Fin (p + 1) → I :=
  fun i => circularShift v (w i)

private lemma measurePreserving_shiftFin (p : ℕ) (v : I) :
    MeasurePreserving (shiftFin p v) (volume : Measure (Fin (p + 1) → I))
      (volume : Measure (Fin (p + 1) → I)) :=
  volume_preserving_pi (fun _ => measurePreserving_circularShift v)

private lemma circularShift_leastTime_reroot {e z : C(I, ℝ)} {D : C(I × I, ℝ)}
    (hL : IsLimitCode e z D) (v : I)
    (hR : ∀ u s t : I,
      (rerootTriple u (e, z, D)).1 s = codingDist e u (circularShift u s) ∧
      (rerootTriple u (e, z, D)).2.1 s = z (circularShift u s) - z u ∧
      (rerootTriple u (e, z, D)).2.2 (s, t) = D (circularShift u s, circularShift u t)) :
    circularShift v (leastTime (rerootTriple v (e, z, D)).2.1) = leastTime z := by
  have hz : ∀ t : I, (rerootTriple v (e, z, D)).2.1 t = z (circularShift v t) - z v :=
    fun t => (hR v t 0).2.1
  exact (reroot_least_iff hL hz).mp (leastTime_mem _)

private lemma circularShift_gL_reroot {e z : C(I, ℝ)} {D : C(I × I, ℝ)} {p : ℕ}
    (hL : IsLimitCode e z D) (v : I) (hv : (v : ℝ) < 1)
    (hR : ∀ u s t : I,
      (rerootTriple u (e, z, D)).1 s = codingDist e u (circularShift u s) ∧
      (rerootTriple u (e, z, D)).2.1 s = z (circularShift u s) - z u ∧
      (rerootTriple u (e, z, D)).2.2 (s, t) = D (circularShift u s, circularShift u t))
    (w : Fin (p + 1) → I) (k : Fin 3 ⊕ Fin p) :
    circularShift v (gL p (rerootTriple v (e, z, D)) w k) =
      gR p (e, z, D) v (shiftFin p v w) k := by
  have hm : circularShift v (leastTime (rerootTriple v (e, z, D)).2.1) = leastTime z :=
    circularShift_leastTime_reroot hL v hR
  rcases k with k | k
  · fin_cases k
    · simp [gL, gR, circularShift_zero_of_lt_one hv]
    · simp [gL, gR, hm]
    · simp [gL, gR, shiftFin]
  · simp [gL, gR, shiftFin]

private lemma FL_reroot_eq {e z : C(I, ℝ)} {D : C(I × I, ℝ)} {p : ℕ}
    (hL : IsLimitCode e z D) (v : I) (hv : (v : ℝ) < 1)
    (hR : ∀ u s t : I,
      (rerootTriple u (e, z, D)).1 s = codingDist e u (circularShift u s) ∧
      (rerootTriple u (e, z, D)).2.1 s = z (circularShift u s) - z u ∧
      (rerootTriple u (e, z, D)).2.2 (s, t) = D (circularShift u s, circularShift u t))
    (w : Fin (p + 1) → I) :
    FL3 p (rerootTriple v (e, z, D)) w = FR3 p (e, z, D) v (shiftFin p v w) := by
  funext i j
  simp only [FL3, FR3, arr]
  rw [(hR v (gL p (rerootTriple v (e, z, D)) w i) (gL p (rerootTriple v (e, z, D)) w j)).2.2,
    circularShift_gL_reroot hL v hv hR w i, circularShift_gL_reroot hL v hv hR w j]

private lemma step3_measure {π : ProbabilityMeasure Triple} (h : IsScaledTripleLimit π) (p : ℕ) :
    let volW : Measure (Fin (p + 1) → I) := volume
    let volV : Measure I := volume
    ((π : Measure Triple).prod volW).map
        (fun z : Triple × (Fin (p + 1) → I) => FL3 p z.1 z.2) =
      ((π : Measure Triple).prod (volV.prod volW)).map
        (fun z : Triple × (I × (Fin (p + 1) → I)) => FR3 p z.1 z.2.1 z.2.2) := by
  intro volW volV
  apply Measure.ext
  intro S hS
  rw [Measure.map_apply (measurable_FL3 p) hS,
    Measure.map_apply (measurable_FR3 p) hS]
  let μ : Measure Triple := π
  let TL : Set (Triple × (Fin (p + 1) → I)) :=
    (fun z : Triple × (Fin (p + 1) → I) => FL3 p z.1 z.2) ⁻¹' S
  let TR : Set (Triple × (I × (Fin (p + 1) → I))) :=
    (fun z : Triple × (I × (Fin (p + 1) → I)) => FR3 p z.1 z.2.1 z.2.2) ⁻¹' S
  have hTL : MeasurableSet TL := hS.preimage (measurable_FL3 p)
  have hTR : MeasurableSet TR := hS.preimage (measurable_FR3 p)
  change (μ.prod volW) TL = (μ.prod (volV.prod volW)) TR
  have hgood : ∀ᵐ x ∂μ, IsLimitCode x.1 x.2.1 x.2.2 ∧
      ∀ u s t : I,
        (rerootTriple u x).1 s = codingDist x.1 u (circularShift u s) ∧
        (rerootTriple u x).2.1 s = x.2.1 (circularShift u s) - x.2.1 u ∧
        (rerootTriple u x).2.2 (s, t) =
          x.2.2 (circularShift u s, circularShift u t) := by
    filter_upwards [h.ae_isLimitCode, h.ae_rerootTriple_apply] with x hL hR
    exact ⟨hL, hR⟩
  have hstep : ∀ v : I, (v : ℝ) < 1 → (μ.prod volW) TL =
      ∫⁻ x, volW {w : Fin (p + 1) → I | FR3 p x v w ∈ S} ∂μ := by
    intro v hv
    have hmpv : MeasurePreserving (rerootTriple v) μ μ := by
      refine ⟨(continuous_rerootTriple_fixed v).measurable, ?_⟩
      simpa only [ProbabilityMeasure.toMeasure_map] using
        congrArg (fun μ' : ProbabilityMeasure Triple => (μ' : Measure Triple))
          (h.map_rerootTriple v)
    have hprodv : MeasurePreserving (Prod.map (rerootTriple v) id) (μ.prod volW) (μ.prod volW) :=
      hmpv.prod (MeasurePreserving.id volW)
    have hpre : (μ.prod volW) TL = (μ.prod volW)
        ((Prod.map (rerootTriple v) id) ⁻¹' TL) := by
      have h := Measure.map_apply (μ := μ.prod volW) hprodv.measurable hTL
      rw [hprodv.map_eq] at h
      exact h
    rw [hpre, Measure.prod_apply (hTL.preimage hprodv.measurable)]
    refine lintegral_congr_ae ?_
    filter_upwards [hgood] with x hx
    have hset_eq : Prod.mk x ⁻¹' ((Prod.map (rerootTriple v) id) ⁻¹' TL) =
        (shiftFin p v) ⁻¹' {w : Fin (p + 1) → I | FR3 p x v w ∈ S} := by
      ext w
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, TL, Prod.map_apply, id]
      rw [FL_reroot_eq hx.1 v hv hx.2 w]
    rw [hset_eq]
    have hmeas_set : MeasurableSet {w : Fin (p + 1) → I | FR3 p x v w ∈ S} := by
      have hsec : Measurable (fun w : Fin (p + 1) → I => FR3 p x v w) := by
        have hpair : Measurable (fun w : Fin (p + 1) → I => (x, (v, w))) := by fun_prop
        exact (measurable_FR3 p).comp hpair
      exact hS.preimage hsec
    have hmp' : MeasurePreserving (shiftFin p v) volW volW := measurePreserving_shiftFin p v
    have h := Measure.map_apply (μ := volW) hmp'.measurable hmeas_set
    rw [hmp'.map_eq] at h
    exact h.symm
  have hae : (fun v : I => ∫⁻ x, volW {w : Fin (p + 1) → I | FR3 p x v w ∈ S} ∂μ) =ᵐ[volV]
      fun _ => (μ.prod volW) TL := by
    filter_upwards [ae_lt_one_I] with v hv
    exact (hstep v hv).symm
  have hLHS_int : (μ.prod volW) TL =
      ∫⁻ v, ∫⁻ x, volW {w : Fin (p + 1) → I | FR3 p x v w ∈ S} ∂μ ∂volV := by
    have h1 : ∫⁻ v, (∫⁻ x, volW {w : Fin (p + 1) → I | FR3 p x v w ∈ S} ∂μ) ∂volV =
        (μ.prod volW) TL := by
      rw [lintegral_congr_ae hae]
      simp
    exact h1.symm
  have hRHS_int : (μ.prod (volV.prod volW)) TR =
      ∫⁻ x, ∫⁻ v, volW {w : Fin (p + 1) → I | FR3 p x v w ∈ S} ∂volV ∂μ := by
    rw [Measure.prod_apply hTR]
    apply lintegral_congr
    intro x
    have hsec : MeasurableSet (Prod.mk x ⁻¹' TR) := hTR.preimage measurable_prodMk_left
    rw [Measure.prod_apply hsec]
    rfl
  have hswap : ∫⁻ v, ∫⁻ x, volW {w : Fin (p + 1) → I | FR3 p x v w ∈ S} ∂μ ∂volV =
      ∫⁻ x, ∫⁻ v, volW {w : Fin (p + 1) → I | FR3 p x v w ∈ S} ∂volV ∂μ := by
    have hUmap : Measurable (fun z : (Triple × I) × (Fin (p + 1) → I) =>
        FR3 p z.1.1 z.1.2 z.2) := by
      have hpair : Measurable (fun z : (Triple × I) × (Fin (p + 1) → I) =>
          (z.1.1, (z.1.2, z.2))) := by fun_prop
      exact (measurable_FR3 p).comp hpair
    let U : Set ((Triple × I) × (Fin (p + 1) → I)) :=
      {z | FR3 p z.1.1 z.1.2 z.2 ∈ S}
    have hU : MeasurableSet U := hS.preimage hUmap
    have hgmeas : Measurable (fun z : Triple × I => volW (Prod.mk z ⁻¹' U)) :=
      measurable_measure_prodMk_left (ν := volW) hU
    have hgmeas' : Measurable (Function.uncurry (fun (v : I) (x : Triple) =>
        volW {w : Fin (p + 1) → I | FR3 p x v w ∈ S})) := by
      change Measurable (fun z : I × Triple => volW (Prod.mk (z.2, z.1) ⁻¹' U))
      exact hgmeas.comp measurable_swap
    exact lintegral_lintegral_swap hgmeas'.aemeasurable
  rw [hLHS_int, hswap, ← hRHS_int]

private def fProj (p : ℕ) : Fin 3 ⊕ Fin p ≃ Fin 2 ⊕ Fin (p + 1) :=
  (e0 p).trans (eSplit2 p).symm

private lemma fProj_symm_inr_zero (p : ℕ) : (fProj p).symm (Sum.inr 0) = Sum.inl 2 := by
  apply (fProj p).injective
  rw [Equiv.apply_symm_apply]
  apply (eSplit2 p).injective
  simp [fProj, eSplit2, e0, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
  ext; simp

private lemma fProj_symm_inr_succ (p : ℕ) (k : Fin p) :
    (fProj p).symm (Sum.inr k.succ) = Sum.inr k := by
  apply (fProj p).injective
  rw [Equiv.apply_symm_apply]
  apply (eSplit2 p).injective
  simp [fProj, eSplit2, e0, finSumFinEquiv_apply_right]
  ext; simp [Fin.val_succ]

private lemma fProj_symm_inl_zero (p : ℕ) : (fProj p).symm (Sum.inl 0) = Sum.inl 0 := by
  apply (fProj p).injective
  rw [Equiv.apply_symm_apply]
  apply (eSplit2 p).injective
  simp [fProj, eSplit2, e0, finSumFinEquiv_apply_left]
  ext; simp

private lemma fProj_symm_inl_one (p : ℕ) : (fProj p).symm (Sum.inl 1) = Sum.inl 1 := by
  apply (fProj p).injective
  rw [Equiv.apply_symm_apply]
  apply (eSplit2 p).injective
  simp [fProj, eSplit2, e0, finSumFinEquiv_apply_left]
  ext; simp

private noncomputable def preProj (p : ℕ) :
    (Fin 3 ⊕ Fin p → I) ≃ᵐ (Fin 2 ⊕ Fin (p + 1) → I) :=
  arrowCongr (fProj p)

private noncomputable def sumSplit (p : ℕ) :
    (Fin 2 ⊕ Fin (p + 1) → I) ≃ᵐ (Fin 2 → I) × (Fin (p + 1) → I) :=
  MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin (p + 1) => I)

private lemma measurePreserving_preProj (p : ℕ) :
    MeasurePreserving (preProj p) (volume : Measure (Fin 3 ⊕ Fin p → I))
      (volume : Measure (Fin 2 ⊕ Fin (p + 1) → I)) :=
  measurePreserving_arrowCongr (fProj p)

private lemma measurePreserving_sumSplit (p : ℕ) :
    MeasurePreserving (sumSplit p) (volume : Measure (Fin 2 ⊕ Fin (p + 1) → I))
      (volume : Measure ((Fin 2 → I) × (Fin (p + 1) → I))) :=
  volume_measurePreserving_sumPiEquivProdPi _

private noncomputable def proj (p : ℕ) :
    (Fin 3 ⊕ Fin p → I) → (Fin (p + 1) → I) :=
  fun w => (sumSplit p (preProj p w)).2

private lemma measurePreserving_proj (p : ℕ) :
    MeasurePreserving (proj p) (volume : Measure (Fin 3 ⊕ Fin p → I))
      (volume : Measure (Fin (p + 1) → I)) :=
  (measurePreserving_snd.comp (measurePreserving_sumSplit p)).comp (measurePreserving_preProj p)

private lemma proj_apply_zero (p : ℕ) (w : Fin 3 ⊕ Fin p → I) :
    proj p w 0 = w (Sum.inl 2) := by
  simp only [proj, sumSplit, MeasurableEquiv.coe_sumPiEquivProdPi,
    Equiv.sumPiEquivProdPi_apply, preProj, arrowCongr_apply]
  rw [fProj_symm_inr_zero]

private lemma proj_apply_succ (p : ℕ) (w : Fin 3 ⊕ Fin p → I) (k : Fin p) :
    proj p w k.succ = w (Sum.inr k) := by
  simp only [proj, sumSplit, MeasurableEquiv.coe_sumPiEquivProdPi,
    Equiv.sumPiEquivProdPi_apply, preProj, arrowCongr_apply]
  rw [fProj_symm_inr_succ]

private noncomputable def unpack (p : ℕ) :
    (Fin 3 ⊕ Fin p → I) → I × (Fin (p + 1) → I) :=
  fun w =>
    let x := sumSplit p (preProj p w)
    ((eT 1 x.1).1, x.2)

private lemma measurePreserving_unpack (p : ℕ) :
    MeasurePreserving (unpack p) (volume : Measure (Fin 3 ⊕ Fin p → I))
      (volume : Measure (I × (Fin (p + 1) → I))) := by
  -- compose: preProj, sumSplit, then Prod.map (Prod.fst ∘ eT 1) id
  have h1 : MeasurePreserving (fun w : Fin 3 ⊕ Fin p → I =>
      ((eT 1 (sumSplit p (preProj p w)).1).1, (sumSplit p (preProj p w)).2))
      (volume : Measure (Fin 3 ⊕ Fin p → I))
      (volume : Measure (I × (Fin (p + 1) → I))) := by
    have hT : MeasurePreserving
        (fun z : (Fin 2 → I) × (Fin (p + 1) → I) => ((eT 1 z.1).1, z.2))
        (volume : Measure ((Fin 2 → I) × (Fin (p + 1) → I)))
        (volume : Measure (I × (Fin (p + 1) → I))) := by
      have hA : MeasurePreserving (Prod.map (eT 1) id)
          (volume : Measure ((Fin 2 → I) × (Fin (p + 1) → I)))
          (volume : Measure ((I × (Fin 1 → I)) × (Fin (p + 1) → I))) :=
        (measurePreserving_eT 1).prod (MeasurePreserving.id _)
      have hB : MeasurePreserving (Prod.map Prod.fst id)
          (volume : Measure ((I × (Fin 1 → I)) × (Fin (p + 1) → I)))
          (volume : Measure (I × (Fin (p + 1) → I))) :=
        (measurePreserving_fst (ν := (volume : Measure (Fin 1 → I)))).prod (MeasurePreserving.id _)
      exact hB.comp hA
    exact hT.comp ((measurePreserving_sumSplit p).comp (measurePreserving_preProj p))
  exact h1

private lemma unpack_fst (p : ℕ) (w : Fin 3 ⊕ Fin p → I) :
    (unpack p w).1 = w (Sum.inl 0) := by
  simp only [unpack, sumSplit, MeasurableEquiv.coe_sumPiEquivProdPi,
    Equiv.sumPiEquivProdPi_apply, preProj, arrowCongr_apply, eT_apply]
  rw [fProj_symm_inl_zero]

private lemma unpack_snd (p : ℕ) (w : Fin 3 ⊕ Fin p → I) :
    (unpack p w).2 = proj p w := by
  rfl

private lemma gM0_eq_gL_proj (p : ℕ) (x : Triple) (w : Fin 3 ⊕ Fin p → I) :
    gM0 p x w = gL p x (proj p w) := by
  funext i
  rcases i with i | k
  · fin_cases i <;> simp [gM0, gL, proj_apply_zero]
  · simp [gM0, gL, proj_apply_succ]

private lemma gM1_eq_gR_unpack (p : ℕ) (x : Triple) (w : Fin 3 ⊕ Fin p → I) :
    gM1 p x w = gR p x (unpack p w).1 (unpack p w).2 := by
  funext i
  rcases i with i | k
  · fin_cases i <;> simp [gM1, gR, unpack_fst, unpack_snd, proj_apply_zero]
  · simp [gM1, gR, unpack_snd, proj_apply_succ]

private noncomputable def arrM0 (p : ℕ) (z : Triple × (Fin 3 ⊕ Fin p → I)) :
    Fin 3 ⊕ Fin p → Fin 3 ⊕ Fin p → ℝ :=
  arr z.1.2.2 (gM0 p z.1 z.2)

private lemma arrM0_eq_measure_FL3 {π : ProbabilityMeasure Triple} (p : ℕ) :
    (((π : Measure Triple).prod (volume : Measure (Fin 3 ⊕ Fin p → I))).map (arrM0 p)) =
      (((π : Measure Triple).prod (volume : Measure (Fin (p + 1) → I))).map
        (fun z : Triple × (Fin (p + 1) → I) => FL3 p z.1 z.2)) := by
  let ν1 : Measure (Triple × (Fin 3 ⊕ Fin p → I)) :=
    (π : Measure Triple).prod (volume : Measure (Fin 3 ⊕ Fin p → I))
  let ν2 : Measure (Triple × (Fin (p + 1) → I)) :=
    (π : Measure Triple).prod (volume : Measure (Fin (p + 1) → I))
  have hmp : MeasurePreserving (Prod.map id (proj p)) ν1 ν2 :=
    (MeasurePreserving.id _).prod (measurePreserving_proj p)
  have hfun : (fun z : Triple × (Fin 3 ⊕ Fin p → I) => FL3 p z.1 (proj p z.2)) =
      arrM0 p := by
    funext z i j
    simp only [FL3, arrM0, arr]
    rw [gM0_eq_gL_proj p z.1 z.2]
  calc
    ν1.map (arrM0 p) = ν1.map ((fun z : Triple × (Fin (p + 1) → I) =>
        FL3 p z.1 z.2) ∘ Prod.map id (proj p)) := by rw [← hfun]; rfl
    _ = (ν1.map (Prod.map id (proj p))).map
        (fun z : Triple × (Fin (p + 1) → I) => FL3 p z.1 z.2) :=
      (Measure.map_map (measurable_FL3 p) hmp.measurable).symm
    _ = ν2.map (fun z : Triple × (Fin (p + 1) → I) => FL3 p z.1 z.2) := by
      rw [hmp.map_eq]

private lemma arrM1_eq_measure_FR3 {π : ProbabilityMeasure Triple} (p : ℕ) :
    (((π : Measure Triple).prod (volume : Measure (Fin 3 ⊕ Fin p → I))).map (arrM1 p)) =
      (((π : Measure Triple).prod
          (volume : Measure (I × (Fin (p + 1) → I)))).map
        (fun z : Triple × (I × (Fin (p + 1) → I)) => FR3 p z.1 z.2.1 z.2.2)) := by
  let ν1 : Measure (Triple × (Fin 3 ⊕ Fin p → I)) :=
    (π : Measure Triple).prod (volume : Measure (Fin 3 ⊕ Fin p → I))
  let ν2 : Measure (Triple × (I × (Fin (p + 1) → I))) :=
    (π : Measure Triple).prod (volume : Measure (I × (Fin (p + 1) → I)))
  have hmp : MeasurePreserving (Prod.map id (unpack p)) ν1 ν2 :=
    (MeasurePreserving.id _).prod (measurePreserving_unpack p)
  have hfun : (fun z : Triple × (Fin 3 ⊕ Fin p → I) =>
      FR3 p z.1 (unpack p z.2).1 (unpack p z.2).2) = arrM1 p := by
    funext z i j
    simp only [FR3, arrM1, arr]
    rw [gM1_eq_gR_unpack p z.1 z.2]
  calc
    ν1.map (arrM1 p) = ν1.map ((fun z : Triple × (I × (Fin (p + 1) → I)) =>
        FR3 p z.1 z.2.1 z.2.2) ∘ Prod.map id (unpack p)) := by rw [← hfun]; rfl
    _ = (ν1.map (Prod.map id (unpack p))).map
        (fun z : Triple × (I × (Fin (p + 1) → I)) => FR3 p z.1 z.2.1 z.2.2) :=
      (Measure.map_map (measurable_FR3 p) hmp.measurable).symm
    _ = ν2.map (fun z : Triple × (I × (Fin (p + 1) → I)) => FR3 p z.1 z.2.1 z.2.2) := by
      rw [hmp.map_eq]

private lemma arrM0_eq_arrM1 {π : ProbabilityMeasure Triple}
    (h : IsScaledTripleLimit π) (p : ℕ) :
    ((π : Measure Triple).prod (volume : Measure (Fin 3 ⊕ Fin p → I))).map (arrM0 p) =
      ((π : Measure Triple).prod (volume : Measure (Fin 3 ⊕ Fin p → I))).map (arrM1 p) := by
  rw [arrM0_eq_measure_FL3, arrM1_eq_measure_FR3]
  exact step3_measure h p

private lemma arrM0_eq_arrM4 {π : ProbabilityMeasure Triple}
    (h : IsScaledTripleLimit π) (p : ℕ) :
    ((π : Measure Triple).prod (volume : Measure (Fin 3 ⊕ Fin p → I))).map (arrM0 p) =
      ((π : Measure Triple).prod (volume : Measure (Fin 3 ⊕ Fin p → I))).map (arrM4 p) := by
  rw [arrM0_eq_arrM1 h p, arrM1_eq_arrM3 h p, arrM3_eq_arrM4 h p]

private def emb (p : ℕ) : Fin 3 ⊕ Fin p → InfI :=
  Sum.map id (fun k : Fin p => (k : ℕ))

private lemma emb_injective (p : ℕ) : Function.Injective (emb p) := by
  intro a b h
  rcases a with a | a <;> rcases b with b | b
  · simp [emb] at h
    exact congrArg Sum.inl h
  · simp [emb] at h
  · simp [emb] at h
  · simp only [emb, Sum.map_inr, Sum.inr.injEq] at h
    exact congrArg Sum.inr (Fin.ext h)

private noncomputable def prec (p : ℕ) (w : InfI → I) : Fin 3 ⊕ Fin p → I :=
  fun i => w (emb p i)

private lemma measurable_prec (p : ℕ) :
    Measurable (prec p) := by
  apply measurable_pi_iff.mpr
  intro i
  exact measurable_pi_apply (emb p i)

private noncomputable def eF (p : ℕ) :
    (Fin 3 ⊕ Fin p) ≃ {x : InfI // x ∈ Finset.univ.image (emb p)} where
  toFun i := ⟨emb p i, Finset.mem_image_of_mem (emb p) (Finset.mem_univ i)⟩
  invFun x := Classical.choose (Finset.mem_image.mp x.2)
  left_inv i := by
    have h := (Classical.choose_spec
      (Finset.mem_image.mp (Finset.mem_image_of_mem (emb p) (Finset.mem_univ i)))).2
    exact emb_injective p h
  right_inv x := by
    have h := (Classical.choose_spec (Finset.mem_image.mp x.2)).2
    exact Subtype.ext h

private lemma eF_apply (p : ℕ) (i : Fin 3 ⊕ Fin p) :
    (eF p i).1 = emb p i := rfl

private lemma infinitePi_prec (p : ℕ) :
    (Measure.infinitePi fun _ : InfI => (volume : Measure I)).map (prec p) =
      (volume : Measure (Fin 3 ⊕ Fin p → I)) := by
  let F : Finset InfI := Finset.univ.image (emb p)
  have hrestrict : (Measure.infinitePi fun _ : InfI => (volume : Measure I)).map F.restrict =
      Measure.pi (fun _ : F => volume) := by
    exact Measure.infinitePi_map_restrict (fun _ : InfI => (volume : Measure I))
  have hfun : (prec p) = (arrowCongr (eF p).symm) ∘ F.restrict := by
    funext w i
    simp [prec, arrowCongr, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply, eF_apply]
  rw [hfun, ← Measure.map_map (measurePreserving_arrowCongr (eF p).symm).measurable
    (Finset.measurable_restrict F)]
  rw [hrestrict]
  exact (measurePreserving_arrowCongr (eF p).symm).map_eq

private lemma prod_restrict_emb {π : ProbabilityMeasure Triple} (p : ℕ) :
    (((π : Measure Triple).prod
        (Measure.infinitePi fun _ : InfI => (volume : Measure I))).map
      (Prod.map id (prec p))) =
      (π : Measure Triple).prod (volume : Measure (Fin 3 ⊕ Fin p → I)) := by
  have h := (Measure.map_prod_map (π : Measure Triple)
    (Measure.infinitePi fun _ : InfI => (volume : Measure I))
    (measurable_id) (measurable_prec p)).symm
  rw [Measure.map_id, infinitePi_prec p] at h
  exact h

private lemma measurable_gM0 (p : ℕ) :
    Measurable (fun z : Triple × (Fin 3 ⊕ Fin p → I) => gM0 p z.1 z.2) := by
  unfold gM0
  apply measurable_sumElim'
  · apply measurable_vec3
    · exact measurable_const
    · exact (measurable_leastTime.comp
        (by fun_prop : Measurable fun z : Triple × (Fin 3 ⊕ Fin p → I) => z.1.2.1))
    · exact (measurable_pi_apply (Sum.inl 2)).comp measurable_snd
  · apply measurable_pi_iff.mpr
    intro k
    exact (measurable_pi_apply (Sum.inr k)).comp measurable_snd

private lemma measurable_gM4 (p : ℕ) :
    Measurable (fun z : Triple × (Fin 3 ⊕ Fin p → I) => gM4 p z.1 z.2) := by
  unfold gM4
  apply measurable_sumElim'
  · apply measurable_vec3
    · exact (measurable_pi_apply (Sum.inl 0)).comp measurable_snd
    · exact (measurable_pi_apply (Sum.inl 1)).comp measurable_snd
    · exact (measurable_leastTime.comp
        (by fun_prop : Measurable fun z : Triple × (Fin 3 ⊕ Fin p → I) => z.1.2.1))
  · apply measurable_pi_iff.mpr
    intro k
    exact (measurable_pi_apply (Sum.inr k)).comp measurable_snd

private lemma measurable_arrM0 (p : ℕ) : Measurable (arrM0 p) := by
  have hD : Measurable (fun z : Triple × (Fin 3 ⊕ Fin p → I) => z.1.2.2) := by fun_prop
  exact measurable_arr hD (measurable_gM0 p)

private lemma measurable_arrM4 (p : ℕ) : Measurable (arrM4 p) := by
  have hD : Measurable (fun z : Triple × (Fin 3 ⊕ Fin p → I) => z.1.2.2) := by fun_prop
  exact measurable_arr hD (measurable_gM4 p)

private noncomputable def gInfL (z : Triple × (InfI → I)) : InfI → I :=
  Sum.elim ![0, leastTime z.1.2.1, z.2 (Sum.inl 2)]
    (fun k : ℕ => z.2 (Sum.inr k))

private noncomputable def gInfR (z : Triple × (InfI → I)) : InfI → I :=
  Sum.elim ![z.2 (Sum.inl 0), z.2 (Sum.inl 1), leastTime z.1.2.1]
    (fun k : ℕ => z.2 (Sum.inr k))

private noncomputable def AL (z : Triple × (InfI → I)) : InfI → InfI → ℝ :=
  arr z.1.2.2 (gInfL z)

private noncomputable def AR (z : Triple × (InfI → I)) : InfI → InfI → ℝ :=
  arr z.1.2.2 (gInfR z)

private lemma measurable_gInfL :
    Measurable (fun z : Triple × (InfI → I) => gInfL z) := by
  unfold gInfL
  apply measurable_sumElim'
  · apply measurable_vec3
    · exact measurable_const
    · exact (measurable_leastTime.comp
        (by fun_prop : Measurable fun z : Triple × (InfI → I) => z.1.2.1))
    · exact (measurable_pi_apply (Sum.inl 2)).comp measurable_snd
  · apply measurable_pi_iff.mpr
    intro k
    exact (measurable_pi_apply (Sum.inr k)).comp measurable_snd

private lemma measurable_gInfR :
    Measurable (fun z : Triple × (InfI → I) => gInfR z) := by
  unfold gInfR
  apply measurable_sumElim'
  · apply measurable_vec3
    · exact (measurable_pi_apply (Sum.inl 0)).comp measurable_snd
    · exact (measurable_pi_apply (Sum.inl 1)).comp measurable_snd
    · exact (measurable_leastTime.comp
        (by fun_prop : Measurable fun z : Triple × (InfI → I) => z.1.2.1))
  · apply measurable_pi_iff.mpr
    intro k
    exact (measurable_pi_apply (Sum.inr k)).comp measurable_snd

private lemma measurable_AL : Measurable AL := by
  have hD : Measurable (fun z : Triple × (InfI → I) => z.1.2.2) := by fun_prop
  exact measurable_arr hD measurable_gInfL

private lemma measurable_AR : Measurable AR := by
  have hD : Measurable (fun z : Triple × (InfI → I) => z.1.2.2) := by fun_prop
  exact measurable_arr hD measurable_gInfR

private lemma gInfL_comp_emb (p : ℕ) (x : Triple) (w : InfI → I) (i : Fin 3 ⊕ Fin p) :
    gInfL (x, w) (emb p i) = gM0 p x (prec p w) i := by
  rcases i with i | k
  · fin_cases i <;> simp [gInfL, gM0, emb, prec, Sum.elim]
  · simp [gInfL, gM0, emb, prec, Sum.elim]

private lemma gInfR_comp_emb (p : ℕ) (x : Triple) (w : InfI → I) (i : Fin 3 ⊕ Fin p) :
    gInfR (x, w) (emb p i) = gM4 p x (prec p w) i := by
  rcases i with i | k
  · fin_cases i <;> simp [gInfR, gM4, emb, prec, Sum.elim]
  · simp [gInfR, gM4, emb, prec, Sum.elim]

private def resArray (p : ℕ) (A : InfI → InfI → ℝ) :
    Fin 3 ⊕ Fin p → Fin 3 ⊕ Fin p → ℝ :=
  fun i j => A (emb p i) (emb p j)

private lemma measurable_resArray (p : ℕ) : Measurable (resArray p) := by
  apply measurable_pi_iff.mpr
  intro i
  apply measurable_pi_iff.mpr
  intro j
  exact (measurable_pi_apply (emb p j)).comp (measurable_pi_apply (emb p i))

private lemma resArray_AL_map {π : ProbabilityMeasure Triple} (p : ℕ) :
    ((((π : Measure Triple).prod
        (Measure.infinitePi fun _ : InfI => (volume : Measure I))).map AL).map (resArray p)) =
      (((π : Measure Triple).prod (volume : Measure (Fin 3 ⊕ Fin p → I))).map (arrM0 p)) := by
  let μinf : Measure (Triple × (InfI → I)) :=
    (π : Measure Triple).prod (Measure.infinitePi fun _ : InfI => (volume : Measure I))
  have h1 : (μinf.map AL).map (resArray p) = μinf.map (resArray p ∘ AL) :=
    Measure.map_map (measurable_resArray p) measurable_AL
  have hfun : resArray p ∘ AL = arrM0 p ∘ Prod.map id (prec p) := by
    funext z i j
    simp only [Function.comp_apply, resArray, AL, arrM0, arr]
    rw [gInfL_comp_emb p z.1 z.2 i, gInfL_comp_emb p z.1 z.2 j]
    rfl
  have h2 : μinf.map (arrM0 p ∘ Prod.map id (prec p)) =
      (μinf.map (Prod.map id (prec p))).map (arrM0 p) :=
    (Measure.map_map (measurable_arrM0 p) (measurable_id.prodMap (measurable_prec p))).symm
  have h3 : μinf.map (Prod.map id (prec p)) =
      (π : Measure Triple).prod (volume : Measure (Fin 3 ⊕ Fin p → I)) :=
    prod_restrict_emb p
  rw [h1, hfun, h2, h3]

private lemma resArray_AR_map {π : ProbabilityMeasure Triple} (p : ℕ) :
    ((((π : Measure Triple).prod
        (Measure.infinitePi fun _ : InfI => (volume : Measure I))).map AR).map (resArray p)) =
      (((π : Measure Triple).prod (volume : Measure (Fin 3 ⊕ Fin p → I))).map (arrM4 p)) := by
  let μinf : Measure (Triple × (InfI → I)) :=
    (π : Measure Triple).prod (Measure.infinitePi fun _ : InfI => (volume : Measure I))
  have h1 : (μinf.map AR).map (resArray p) = μinf.map (resArray p ∘ AR) :=
    Measure.map_map (measurable_resArray p) measurable_AR
  have hfun : resArray p ∘ AR = arrM4 p ∘ Prod.map id (prec p) := by
    funext z i j
    simp only [Function.comp_apply, resArray, AR, arrM4, arr]
    rw [gInfR_comp_emb p z.1 z.2 i, gInfR_comp_emb p z.1 z.2 j]
    rfl
  have h2 : μinf.map (arrM4 p ∘ Prod.map id (prec p)) =
      (μinf.map (Prod.map id (prec p))).map (arrM4 p) :=
    (Measure.map_map (measurable_arrM4 p) (measurable_id.prodMap (measurable_prec p))).symm
  have h3 : μinf.map (Prod.map id (prec p)) =
      (π : Measure Triple).prod (volume : Measure (Fin 3 ⊕ Fin p → I)) :=
    prod_restrict_emb p
  rw [h1, hfun, h2, h3]

private lemma resArray_eq {π : ProbabilityMeasure Triple} (h : IsScaledTripleLimit π) (p : ℕ) :
    ((((π : Measure Triple).prod
        (Measure.infinitePi fun _ : InfI => (volume : Measure I))).map AL).map (resArray p)) =
      ((((π : Measure Triple).prod
        (Measure.infinitePi fun _ : InfI => (volume : Measure I))).map AR).map (resArray p)) := by
  rw [resArray_AL_map p, resArray_AR_map p]
  exact arrM0_eq_arrM4 h p

private def Sp (p : ℕ) : Finset (InfI × InfI) :=
  Finset.univ.image (fun q : (Fin 3 ⊕ Fin p) × (Fin 3 ⊕ Fin p) => (emb p q.1, emb p q.2))

private def infNat : InfI → ℕ
  | Sum.inl _ => 0
  | Sum.inr n => n

private lemma exists_emb_of_infNat_lt {p : ℕ} {x : InfI} (hx : infNat x < p) :
    ∃ i : Fin 3 ⊕ Fin p, emb p i = x := by
  rcases x with k | n
  · exact ⟨Sum.inl k, rfl⟩
  · exact ⟨Sum.inr ⟨n, hx⟩, rfl⟩

private lemma exists_subset_Sp (J : Finset (InfI × InfI)) : ∃ p : ℕ, J ⊆ Sp p := by
  refine ⟨J.sup (fun q => max (infNat q.1) (infNat q.2)) + 1, ?_⟩
  intro q hq
  have hle : max (infNat q.1) (infNat q.2) ≤
      J.sup (fun q => max (infNat q.1) (infNat q.2)) :=
    Finset.le_sup (f := fun q => max (infNat q.1) (infNat q.2)) hq
  have h1 : infNat q.1 < J.sup (fun q => max (infNat q.1) (infNat q.2)) + 1 := by
    have := le_max_left (infNat q.1) (infNat q.2)
    omega
  have h2 : infNat q.2 < J.sup (fun q => max (infNat q.1) (infNat q.2)) + 1 := by
    have := le_max_right (infNat q.1) (infNat q.2)
    omega
  obtain ⟨i, hi⟩ := exists_emb_of_infNat_lt h1
  obtain ⟨j, hj⟩ := exists_emb_of_infNat_lt h2
  exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, Prod.ext hi hj⟩

private lemma array_eq_of_res_eq {ν₁ ν₂ : Measure (InfI → InfI → ℝ)}
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (h : ∀ p : ℕ, ν₁.map (resArray p) = ν₂.map (resArray p)) :
    ν₁ = ν₂ := by
  let ec : (InfI → InfI → ℝ) ≃ᵐ ((InfI × InfI) → ℝ) :=
    (MeasurableEquiv.curry InfI InfI ℝ).symm
  suffices hcurry : ν₁.map ec = ν₂.map ec by
    calc
      ν₁ = (ν₁.map ec).map ec.symm := by
        rw [Measure.map_map ec.symm.measurable ec.measurable]
        have : ec.symm ∘ ec = id := by funext A; exact ec.symm_apply_apply A
        rw [this, Measure.map_id]
      _ = (ν₂.map ec).map ec.symm := by rw [hcurry]
      _ = ν₂ := by
        rw [Measure.map_map ec.symm.measurable ec.measurable]
        have : ec.symm ∘ ec = id := by funext A; exact ec.symm_apply_apply A
        rw [this, Measure.map_id]
  let P : ∀ J : Finset (InfI × InfI), Measure (J → ℝ) :=
    fun J => (ν₁.map ec).map J.restrict
  have h₁ : IsProjectiveLimit (ν₁.map ec) P := fun J => rfl
  have h₂ : IsProjectiveLimit (ν₂.map ec) P := by
    intro J
    obtain ⟨p, hJp⟩ := exists_subset_Sp J
    let φ : J → (Fin 3 ⊕ Fin p) × (Fin 3 ⊕ Fin p) := fun q =>
      Classical.choose (Finset.mem_image.mp (hJp q.2))
    have hφ : ∀ q : J, (emb p (φ q).1, emb p (φ q).2) = ↑q := fun q =>
      (Classical.choose_spec (Finset.mem_image.mp (hJp q.2))).2
    let ψ : (Fin 3 ⊕ Fin p → Fin 3 ⊕ Fin p → ℝ) → (J → ℝ) :=
      fun B q => B (φ q).1 (φ q).2
    have hψ : Measurable ψ := by
      apply measurable_pi_iff.mpr
      intro q
      exact (measurable_pi_apply (φ q).2).comp (measurable_pi_apply (φ q).1)
    have hfac : J.restrict ∘ ec = ψ ∘ resArray p := by
      funext A q
      change ec A q.1 = resArray p A (φ q).1 (φ q).2
      have hL : ec A q.1 = A q.1.1 q.1.2 := by
        change Function.uncurry A q.1 = A q.1.1 q.1.2
        rfl
      have hR : resArray p A (φ q).1 (φ q).2 = A q.1.1 q.1.2 := by
        change A (emb p (φ q).1) (emb p (φ q).2) = A q.1.1 q.1.2
        exact congrArg (fun r : InfI × InfI => A r.1 r.2) (hφ q)
      rw [hL, hR]
    have hmap₁ : (ν₁.map ec).map J.restrict = (ν₁.map (resArray p)).map ψ := by
      rw [Measure.map_map (Finset.measurable_restrict J) ec.measurable, hfac]
      rw [← Measure.map_map hψ (measurable_resArray p)]
    have hmap₂ : (ν₂.map ec).map J.restrict = (ν₂.map (resArray p)).map ψ := by
      rw [Measure.map_map (Finset.measurable_restrict J) ec.measurable, hfac]
      rw [← Measure.map_map hψ (measurable_resArray p)]
    change (ν₂.map ec).map J.restrict = (ν₁.map ec).map J.restrict
    rw [hmap₂, ← h p, ← hmap₁]
  exact IsProjectiveLimit.unique h₁ h₂

private lemma array_law {π : ProbabilityMeasure Triple} (h : IsScaledTripleLimit π) :
    (((π : Measure Triple).prod
        (Measure.infinitePi fun _ : InfI => (volume : Measure I))).map AL) =
      (((π : Measure Triple).prod
        (Measure.infinitePi fun _ : InfI => (volume : Measure I))).map AR) :=
  array_eq_of_res_eq (resArray_eq h)

/-- **The root and the point of least label among uniform points.** In a limit of the rescaled
contour, labels and distances of uniform trees, let `m` be a time of least label. The array of
the distances between the root, the point of `m`, a uniform point and a sequence of independent
uniform points has the same law as the array of the distances between two independent uniform
points, the point of `m` and such a sequence. -/
theorem exists_measurable_map_array_eq :
    ∃ m : C(I, ℝ) → I, Measurable m ∧
      (∀ (z : C(I, ℝ)) (s : I), z (m z) ≤ z s) ∧
      ∀ π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)), IsScaledTripleLimit π →
        ((π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))).prod
            (Measure.infinitePi fun _ : Fin 3 ⊕ ℕ => (volume : Measure I))).map
            (fun x (i j : Fin 3 ⊕ ℕ) =>
              x.1.2.2
                (Sum.elim ![0, m x.1.2.1, x.2 (.inl 2)] (fun k => x.2 (.inr k)) i,
                  Sum.elim ![0, m x.1.2.1, x.2 (.inl 2)] (fun k => x.2 (.inr k)) j)) =
          ((π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))).prod
              (Measure.infinitePi fun _ : Fin 3 ⊕ ℕ => (volume : Measure I))).map
            (fun x (i j : Fin 3 ⊕ ℕ) =>
              x.1.2.2
                (Sum.elim ![x.2 (.inl 0), x.2 (.inl 1), m x.1.2.1] (fun k => x.2 (.inr k)) i,
                  Sum.elim ![x.2 (.inl 0), x.2 (.inl 1), m x.1.2.1]
                    (fun k => x.2 (.inr k)) j)) := by
  refine ⟨leastTime, measurable_leastTime, leastTime_mem, ?_⟩
  intro π h
  exact array_law (π := π) h

end
end BrownianMap

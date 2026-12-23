/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Quadrangulations.FirstHit
public import BrownianMap.Quadrangulations.FreeTreeEstimates
public import BrownianMap.Quadrangulations.SpineChain
public import BrownianMap.Quadrangulations.PrefixTransfer

/-!
# Safe lines in increment trees

Safe lines, their meaning on the contour, the killed-walk estimate for the weight of safe lines, and
the sum over the vertices below a safe segment.
-/

@[expose] public section

open scoped ENNReal
open scoped Classical

namespace BrownianMap.IncrementTree

open SpineChain

/-- The labels of the line starting from `x`, and of the trees before it, are positive. -/
def SafeLine : List SpineStep → ℤ → Prop
  | [], x => 0 < x
  | a :: l, x => 0 < x ∧ a.before.AllPos x ∧ SafeLine l (x + a.incr)

private lemma take_one_contourLabels_append (T : IncrementTree) (z : ℤ) (u : List ℤ) :
    (T.contourLabels z ++ u).take 1 = [z] := by
  cases T <;> simp [contourLabels]

private lemma take_contourLabels_assemble (l : List SpineStep) (R : IncrementTree) (x : ℤ) :
    ((assemble l R).contourLabels x).take ((exploredLabels l x).length + 1) =
      exploredLabels l x ++ [x + (l.map fun a => (a.incr : ℤ)).sum] := by
  rw [contourLabels_assemble]
  rw [List.take_append]
  rw [(List.take_eq_self_iff (exploredLabels l x)).mpr (Nat.le_succ _), Nat.add_sub_cancel_left]
  rw [take_one_contourLabels_append]

/-- A line is safe if all labels read along the contour until the first visit of its last vertex
are positive. -/
theorem safeLine_iff (l : List SpineStep) (x : ℤ) (R : IncrementTree) :
    SafeLine l x ↔ ∀ y ∈ ((assemble l R).contourLabels x).take ((exploredLabels l x).length + 1),
      0 < y := by
  induction l generalizing x with
  | nil =>
    rw [take_contourLabels_assemble]
    simp [SafeLine, exploredLabels]
  | cons a l ih =>
    rw [take_contourLabels_assemble]
    simp only [exploredLabels]
    rw [List.append_assoc]
    have hsum : x + ((a :: l).map fun a => (a.incr : ℤ)).sum =
        (x + (a.incr : ℤ)) + (l.map fun a => (a.incr : ℤ)).sum := by
      simp [List.map_cons, List.sum_cons, add_assoc]
    have htail : (∀ y ∈ exploredLabels l (x + (a.incr : ℤ)) ++
        [x + ((a :: l).map fun a => (a.incr : ℤ)).sum], 0 < y) ↔
        SafeLine l (x + (a.incr : ℤ)) := by
      rw [hsum, ih (x + (a.incr : ℤ)), take_contourLabels_assemble]
    have hbefore : (∀ y ∈ a.before.contourLabels x, 0 < y) ↔ a.before.AllPos x := by
      simp only [AllPos, mem_contourLabels_iff]
    have hx_imp : a.before.AllPos x → 0 < x := fun hb =>
      hb x (self_mem_vertexLabels a.before x)
    simp only [SafeLine]
    constructor
    · rintro ⟨_, hb, hl⟩
      intro y hy
      rw [List.mem_append] at hy
      rcases hy with hy | hy
      · exact (hbefore.2 hb) y hy
      · exact (htail.2 hl) y hy
    · intro h
      rw [List.forall_mem_append] at h
      rw [hbefore, htail] at h
      exact ⟨hx_imp h.1, h.1, h.2⟩

private noncomputable def stepWeight (a : SpineStep) : ℝ≥0∞ :=
  3⁻¹ * (a.before.weight * a.after.weight)

private noncomputable def lineWeight (l : List SpineStep) : ℝ≥0∞ :=
  (l.map fun a => 3⁻¹ * (a.before.weight * a.after.weight)).prod

private lemma lineWeight_cons (a : SpineStep) (l : List SpineStep) :
    lineWeight (a :: l) = stepWeight a * lineWeight l := rfl

private def spineStepEquiv : SpineStep ≃ IncrementTree × SignType × IncrementTree where
  toFun a := (a.before, a.incr, a.after)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv a := by rcases a with ⟨b, ε, c⟩; rfl
  right_inv p := by rcases p with ⟨b, ε, c⟩; rfl

private lemma tsum_spineStep (F : SpineStep → ℝ≥0∞) :
    ∑' a : SpineStep, F a =
      ∑' b : IncrementTree, ∑' ε : SignType, ∑' c : IncrementTree, F ⟨b, ε, c⟩ := by
  rw [← (spineStepEquiv.symm).tsum_eq F]
  simp only [spineStepEquiv, Equiv.symm_mk, Equiv.coe_fn_mk]
  simp_rw [ENNReal.tsum_prod']

private lemma tsum_three_inv : ∑' _x : SignType, (3⁻¹ : ℝ≥0∞) = 1 := by
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ]
  have hcard : Fintype.card SignType = 3 := by decide
  rw [hcard, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

private lemma tsum_stepWeight : ∑' a : SpineStep, stepWeight a = 1 := by
  rw [tsum_spineStep]
  have hstep : ∀ b : IncrementTree,
      (∑' ε : SignType, ∑' c' : IncrementTree, stepWeight ⟨b, ε, c'⟩) = b.weight := by
    intro b
    simp only [stepWeight]
    rw [ENNReal.tsum_comm]
    have h1 : ∀ c' : IncrementTree,
        ∑' ε : SignType, 3⁻¹ * (b.weight * c'.weight) = b.weight * c'.weight := by
      intro c'
      rw [ENNReal.tsum_mul_right, tsum_three_inv, one_mul]
    simp_rw [h1]
    rw [ENNReal.tsum_mul_left, tsum_weight, mul_one]
  simp_rw [hstep]
  exact tsum_weight

private def listStepEquiv : List SpineStep ≃ Unit ⊕ SpineStep × List SpineStep where
  toFun l := match l with
    | [] => Sum.inl ()
    | a :: l => Sum.inr (a, l)
  invFun x := match x with
    | Sum.inl () => []
    | Sum.inr p => p.1 :: p.2
  left_inv l := by cases l <;> rfl
  right_inv x := by rcases x with _ | ⟨a, l⟩ <;> rfl

private lemma tsum_listStep (F : List SpineStep → ℝ≥0∞) :
    ∑' l : List SpineStep, F l = F [] + ∑' a : SpineStep, ∑' l : List SpineStep, F (a :: l) := by
  rw [← listStepEquiv.symm.tsum_eq F, ENNReal.summable.tsum_sum ENNReal.summable]
  change (∑' _ : Unit, F []) + (∑' p : SpineStep × List SpineStep, F (p.1 :: p.2)) = _
  rw [ENNReal.tsum_prod']
  simp

private lemma tsum_lineWeight_length (N : ℕ) :
    ∑' l : List SpineStep, (if l.length = N then lineWeight l else 0) = 1 := by
  induction N with
  | zero =>
    rw [tsum_eq_single []]
    · simp [lineWeight]
    · intro l hl
      have hne : l.length ≠ 0 := by
        simpa [List.length_eq_zero_iff] using hl
      simp [hne]
  | succ N ih =>
    rw [tsum_listStep]
    simp only [List.length_nil, Nat.zero_ne_add_one, ite_false]
    have h1 : ∀ a : SpineStep,
        (∑' l : List SpineStep, if (a :: l).length = N + 1 then lineWeight (a :: l) else 0)
          = stepWeight a * ∑' l : List SpineStep,
              (if l.length = N then lineWeight l else 0) := by
      intro a
      have hlen : ∀ l : List SpineStep, ((a :: l).length = N + 1) ↔ (l.length = N) := by
        intro l; simp
      simp_rw [hlen, lineWeight_cons]
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro l
      by_cases h : l.length = N <;> simp [h]
    simp_rw [h1]
    rw [ENNReal.tsum_mul_right, tsum_stepWeight, ih, one_mul, zero_add]

private lemma posProb_nonneg (i : ℕ) : 0 ≤ posProb i := by
  unfold posProb
  positivity

private lemma posProb_succ_ge (i : ℕ) : posProb i ≤ posProb (i + 1) := by
  unfold posProb
  push_cast
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have h1 : (0 : ℝ) < ((i : ℝ) + 1) * ((i : ℝ) + 2) := by positivity
  have h2 : (0 : ℝ) < ((i : ℝ) + 1 + 1) * ((i : ℝ) + 1 + 2) := by positivity
  rw [div_le_div_iff₀ h1 h2]
  nlinarith [hi]

private lemma posProb_mono {i j : ℕ} (hij : i ≤ j) : posProb i ≤ posProb j :=
  monotone_nat_of_le_succ posProb_succ_ge hij

private lemma harmonic_pos {i : ℕ} (hi : 1 ≤ i) : 0 < harmonic i := by
  unfold harmonic
  have hi' : (0 : ℝ) < (i : ℝ) := by exact_mod_cast hi
  positivity

private lemma harmonic_succ_ge (i : ℕ) : harmonic i ≤ harmonic (i + 1) := by
  unfold harmonic
  push_cast
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  nlinarith [hi]

private lemma harmonic_mono {i j : ℕ} (hij : i ≤ j) : harmonic i ≤ harmonic j :=
  monotone_nat_of_le_succ harmonic_succ_ge hij

private lemma ofReal_div_three (r : ℝ) :
    ENNReal.ofReal (r / 3) = (3⁻¹ : ℝ≥0∞) * ENNReal.ofReal r := by
  rw [div_eq_mul_inv, mul_comm r, ENNReal.ofReal_mul (inv_nonneg.mpr (by norm_num))]
  rw [ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 3)]
  norm_num

private noncomputable def safeMass (m x : ℕ) : ℝ≥0∞ :=
  ∑' l : List SpineStep,
    if l.length = m ∧ SafeLine l (x : ℤ) then lineWeight l else 0

private lemma safeMass_zero_label (m : ℕ) : safeMass m 0 = 0 := by
  rw [safeMass, ENNReal.tsum_eq_zero]
  intro l
  have h : ¬ SafeLine l (0 : ℤ) := by
    cases l with
    | nil => simp [SafeLine]
    | cons a l => simp [SafeLine]
  simp [h]

private lemma safeMass_le_one (m x : ℕ) : safeMass m x ≤ 1 := by
  rw [safeMass]
  calc (∑' l : List SpineStep,
        if l.length = m ∧ SafeLine l (x : ℤ) then lineWeight l else 0)
      ≤ ∑' l : List SpineStep, if l.length = m then lineWeight l else 0 := by
        apply ENNReal.tsum_le_tsum
        intro l
        by_cases h : l.length = m ∧ SafeLine l (x : ℤ)
        · rw [ite_eq_left h, ite_eq_left h.1]
        · rw [ite_eq_right h]; split_ifs <;> simp
    _ = 1 := tsum_lineWeight_length m

private lemma safeMass_finite (m x : ℕ) : safeMass m x ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (safeMass_le_one m x)

private lemma safeMass_zero (x : ℕ) (hx : 1 ≤ x) : safeMass 0 x = 1 := by
  rw [safeMass, tsum_eq_single []]
  · have hxne : x ≠ 0 := by omega
    simp [SafeLine, lineWeight, hxne]
  · intro l hl
    have hlen : l.length ≠ 0 := by
      simpa [List.length_eq_zero_iff] using hl
    simp [hlen]

private lemma tsum_ite_and_mul {α β : Type*} (P : α → Prop) (Q : β → Prop)
    (f : α → ℝ≥0∞) (g : β → ℝ≥0∞) [DecidablePred P] [DecidablePred Q] :
    ∑' a : α, ∑' b : β, (if P a ∧ Q b then f a * g b else 0)
      = (∑' a : α, if P a then f a else 0) *
        (∑' b : β, if Q b then g b else 0) := by
  have h1 : ∀ a : α,
      (∑' b : β, (if P a ∧ Q b then f a * g b else 0))
        = (if P a then f a else 0) * (∑' b : β, if Q b then g b else 0) := by
    intro a
    by_cases ha : P a
    · simp only [ha, true_and, ite_true]
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro b
      by_cases hb : Q b <;> simp [hb]
    · simp [ha]
  simp_rw [h1]
  rw [ENNReal.tsum_mul_right]

private lemma safeMass_succ (m x : ℕ) (hx : 1 ≤ x) :
    safeMass (m + 1) x = ENNReal.ofReal (posProb x / 3) *
      (safeMass m (x - 1) + safeMass m x + safeMass m (x + 1)) := by
  have hxpos : (0 : ℤ) < (x : ℤ) := by exact_mod_cast hx
  rw [safeMass, tsum_listStep]
  simp only [List.length_nil, Nat.zero_ne_add_one, false_and, ite_false, zero_add]
  have hcond : ∀ (a : SpineStep) (l : List SpineStep),
      ((a :: l).length = m + 1 ∧ SafeLine (a :: l) (x : ℤ)) ↔
        (l.length = m ∧ a.before.AllPos (x : ℤ) ∧ SafeLine l ((x : ℤ) + a.incr)) := by
    intro a l
    have hlen : ((a :: l).length = m + 1) ↔ (l.length = m) := by
      simp
    rw [hlen]
    simp only [SafeLine, hxpos, true_and]
  simp_rw [hcond, lineWeight_cons]
  rw [tsum_spineStep]
  have hswap1 : (∑' b : IncrementTree, ∑' ε : SignType, ∑' c : IncrementTree,
        ∑' l : List SpineStep,
        if l.length = m ∧ b.AllPos (x : ℤ) ∧ SafeLine l ((x : ℤ) + ε)
        then stepWeight ⟨b, ε, c⟩ * lineWeight l else 0)
      = ∑' ε : SignType, ∑' b : IncrementTree, ∑' c : IncrementTree, ∑' l : List SpineStep,
        if l.length = m ∧ b.AllPos (x : ℤ) ∧ SafeLine l ((x : ℤ) + ε)
        then stepWeight ⟨b, ε, c⟩ * lineWeight l else 0 := by
    rw [ENNReal.tsum_comm]
  rw [hswap1]
  have hswap2 : ∀ ε : SignType,
      (∑' b : IncrementTree, ∑' c : IncrementTree, ∑' l : List SpineStep,
        if l.length = m ∧ b.AllPos (x : ℤ) ∧ SafeLine l ((x : ℤ) + ε)
        then stepWeight ⟨b, ε, c⟩ * lineWeight l else 0)
      = ∑' b : IncrementTree, ∑' l : List SpineStep, ∑' c : IncrementTree,
        if l.length = m ∧ b.AllPos (x : ℤ) ∧ SafeLine l ((x : ℤ) + ε)
        then stepWeight ⟨b, ε, c⟩ * lineWeight l else 0 := by
    intro ε
    apply tsum_congr
    intro b
    rw [ENNReal.tsum_comm]
  simp_rw [hswap2]
  have hεstep : ∀ ε : SignType,
      (∑' b : IncrementTree, ∑' l : List SpineStep, ∑' c : IncrementTree,
        if l.length = m ∧ b.AllPos (x : ℤ) ∧ SafeLine l ((x : ℤ) + ε)
        then stepWeight ⟨b, ε, c⟩ * lineWeight l else 0)
      = ENNReal.ofReal (posProb x / 3) *
        (∑' l : List SpineStep,
          if l.length = m ∧ SafeLine l ((x : ℤ) + ε) then lineWeight l else 0) := by
    intro ε
    have hc : ∀ (b : IncrementTree) (l : List SpineStep),
        (∑' c : IncrementTree,
          if l.length = m ∧ b.AllPos (x : ℤ) ∧ SafeLine l ((x : ℤ) + ε)
          then stepWeight ⟨b, ε, c⟩ * lineWeight l else 0)
        = if b.AllPos (x : ℤ) ∧ (l.length = m ∧ SafeLine l ((x : ℤ) + ε))
          then (3⁻¹ * b.weight) * lineWeight l else 0 := by
      intro b l
      by_cases h : b.AllPos (x : ℤ) ∧ (l.length = m ∧ SafeLine l ((x : ℤ) + ε))
      · have hp : l.length = m ∧ b.AllPos (x : ℤ) ∧ SafeLine l ((x : ℤ) + ε) :=
          ⟨h.2.1, h.1, h.2.2⟩
        rw [ite_eq_left h]
        simp only [hp, stepWeight]
        calc (∑' c : IncrementTree, 3⁻¹ * (b.weight * c.weight) * lineWeight l)
            = ∑' c : IncrementTree, ((3⁻¹ * b.weight) * lineWeight l) * c.weight := by
                apply tsum_congr; intro c; ring
          _ = ((3⁻¹ * b.weight) * lineWeight l) * ∑' c : IncrementTree, c.weight :=
                ENNReal.tsum_mul_left
          _ = ((3⁻¹ * b.weight) * lineWeight l) * 1 := by rw [tsum_weight]
          _ = (3⁻¹ * b.weight) * lineWeight l := by rw [mul_one]
      · have h' : ¬ (l.length = m ∧ b.AllPos (x : ℤ) ∧ SafeLine l ((x : ℤ) + ε)) := by
          intro hh; exact h ⟨hh.2.1, hh.1, hh.2.2⟩
        rw [ite_eq_right h]
        simp only [h', ite_false]
        simp
    simp_rw [hc]
    rw [tsum_ite_and_mul (fun b : IncrementTree => b.AllPos (x : ℤ))
      (fun l : List SpineStep => l.length = m ∧ SafeLine l ((x : ℤ) + ε))
      (fun b => 3⁻¹ * b.weight) lineWeight]
    congr 1
    have hsplit : (∑' b : IncrementTree, if b.AllPos (x : ℤ) then 3⁻¹ * b.weight else 0)
        = 3⁻¹ * ∑' b : IncrementTree, if b.AllPos (x : ℤ) then b.weight else 0 := by
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro b
      by_cases h : b.AllPos (x : ℤ) <;> simp [h]
    rw [hsplit, tsum_weight_allPos x]
    exact (ofReal_div_three (posProb x)).symm
  simp_rw [hεstep]
  rw [ENNReal.tsum_mul_left]
  congr 1
  have hneg : (x : ℤ) + ((-1 : SignType) : ℤ) = ((x - 1 : ℕ) : ℤ) := by
    rw [show ((-1 : SignType) : ℤ) = (-1 : ℤ) by rfl, Nat.cast_sub hx]
    ring
  have hzero : (x : ℤ) + ((0 : SignType) : ℤ) = (x : ℤ) := by simp
  have hpos2 : (x : ℤ) + ((1 : SignType) : ℤ) = ((x + 1 : ℕ) : ℤ) := by
    simp [Nat.cast_add]
  rw [tsum_fintype, SignType.univ_eq]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  rw [hzero, hneg, hpos2]
  rw [safeMass, safeMass, safeMass]
  ac_rfl

private lemma safeMass_succ_toReal (m x : ℕ) (hx : 1 ≤ x) :
    (safeMass (m + 1) x).toReal = posProb x / 3 *
      ((safeMass m (x - 1)).toReal + (safeMass m x).toReal +
        (safeMass m (x + 1)).toReal) := by
  rw [safeMass_succ m x hx]
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_nonneg (posProb_nonneg x) (by norm_num))]
  congr 1
  have hfin : ∀ j : ℕ, safeMass m j ≠ ∞ := fun j => safeMass_finite m j
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hfin _, hfin _⟩) (hfin _)]
  rw [ENNReal.toReal_add (hfin _) (hfin _)]

private lemma safeMass_toReal_zero (x : ℕ) :
    (safeMass 0 x).toReal = if x = 0 then 0 else 1 := by
  by_cases hx : x = 0
  · subst hx
    rw [safeMass_zero_label, ENNReal.toReal_zero]
    simp
  · have hx1 : 1 ≤ x := Nat.one_le_iff_ne_zero.mpr hx
    rw [safeMass_zero x hx1, ENNReal.toReal_one]
    simp [hx]

private lemma safeMass_toReal_le_one (m x : ℕ) : (safeMass m x).toReal ≤ 1 := by
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top (safeMass_le_one m x)

private lemma safeMass_algebra (m x y : ℕ) (hy : 1 ≤ y) (hx1 : 1 ≤ x) :
    posProb x / 3 * ((harmonic (x - 1) / harmonic y + posProb y ^ m) +
      (harmonic x / harmonic y + posProb y ^ m) +
      (harmonic (x + 1) / harmonic y + posProb y ^ m)) =
    harmonic x / harmonic y + posProb x * posProb y ^ m := by
  have hhy : harmonic y ≠ 0 := ne_of_gt (harmonic_pos hy)
  rw [show posProb x / 3 * ((harmonic (x - 1) / harmonic y + posProb y ^ m) +
        (harmonic x / harmonic y + posProb y ^ m) +
        (harmonic (x + 1) / harmonic y + posProb y ^ m)) =
      posProb x * (harmonic (x - 1) + harmonic x + harmonic (x + 1)) / (3 * harmonic y) +
        posProb x * posProb y ^ m by
    field_simp
    ring]
  rw [posProb_mul_harmonic x hx1]
  field_simp

private lemma safeMass_toReal_le_bound (y : ℕ) (hy : 1 ≤ y) (m x : ℕ) :
    (safeMass m x).toReal ≤ harmonic x / harmonic y + posProb y ^ m := by
  induction m generalizing x with
  | zero =>
    rw [safeMass_toReal_zero]
    by_cases hx : x = 0
    · subst hx
      simp only [ite_true]
      have h2 : 0 ≤ posProb y ^ 0 := pow_nonneg (posProb_nonneg y) 0
      have h1 : 0 ≤ harmonic 0 / harmonic y := by
        rw [harmonic]; norm_num
      linarith
    · simp only [hx, ite_false]
      have hpos : 0 < harmonic y := harmonic_pos hy
      have hratio : 0 ≤ harmonic x / harmonic y := by
        rw [div_nonneg_iff]
        left
        constructor
        · unfold harmonic; positivity
        · exact hpos.le
      have hpow : posProb y ^ 0 = 1 := pow_zero _
      rw [hpow]
      linarith
  | succ m ih =>
    by_cases hx : x = 0
    · subst hx
      rw [safeMass_zero_label, ENNReal.toReal_zero]
      have h1 : 0 ≤ harmonic 0 / harmonic y := by
        rw [harmonic]; norm_num
      have h2 : 0 ≤ posProb y ^ (m + 1) := pow_nonneg (posProb_nonneg y) _
      linarith
    · have hx1 : 1 ≤ x := Nat.one_le_iff_ne_zero.mpr hx
      by_cases hxy : y ≤ x
      · calc (safeMass (m + 1) x).toReal ≤ 1 := safeMass_toReal_le_one (m + 1) x
          _ ≤ harmonic x / harmonic y + posProb y ^ (m + 1) := by
              have hpos : 0 < harmonic y := harmonic_pos hy
              have hratio : 1 ≤ harmonic x / harmonic y := by
                rw [one_le_div hpos]
                exact harmonic_mono hxy
              have hpow : 0 ≤ posProb y ^ (m + 1) := pow_nonneg (posProb_nonneg y) _
              linarith
      · have hxlt : x < y := Nat.lt_of_not_ge hxy
        rw [safeMass_succ_toReal m x hx1]
        have h1 := ih (x - 1)
        have h2 := ih x
        have h3 := ih (x + 1)
        have hpx_nonneg : 0 ≤ posProb x / 3 :=
          div_nonneg (posProb_nonneg x) (by norm_num)
        calc posProb x / 3 * ((safeMass m (x - 1)).toReal + (safeMass m x).toReal +
              (safeMass m (x + 1)).toReal)
            ≤ posProb x / 3 * ((harmonic (x - 1) / harmonic y + posProb y ^ m) +
                (harmonic x / harmonic y + posProb y ^ m) +
                (harmonic (x + 1) / harmonic y + posProb y ^ m)) := by
                apply mul_le_mul_of_nonneg_left _ hpx_nonneg
                linarith
          _ = harmonic x / harmonic y + posProb x * posProb y ^ m :=
                safeMass_algebra m x y hy hx1
          _ ≤ harmonic x / harmonic y + posProb y ^ (m + 1) := by
                have hmono : posProb x ≤ posProb y := posProb_mono (le_of_lt hxlt)
                have hpow_nonneg : 0 ≤ posProb y ^ m := pow_nonneg (posProb_nonneg y) m
                have hmul : posProb x * posProb y ^ m ≤ posProb y * posProb y ^ m :=
                  mul_le_mul_of_nonneg_right hmono hpow_nonneg
                have hpow_succ : posProb y ^ (m + 1) = posProb y * posProb y ^ m := by
                  rw [pow_succ']
                linarith

open scoped Classical in
/-- **Killed walk.** A line with `m` steps from the label `x` stays positive together with the
trees before it, with a probability at most the one to reach `y`, plus the one to survive `m` steps
below `y`. -/
theorem tsum_safeLine_le (m x y : ℕ) (hy : 1 ≤ y) :
    ∑' l : List SpineStep,
      (if l.length = m ∧ SafeLine l x then
        (l.map fun a => 3⁻¹ * (a.before.weight * a.after.weight)).prod else 0) ≤
      ENNReal.ofReal (harmonic x / harmonic y + posProb y ^ m) := by
  have hle : safeMass m x ≤ ENNReal.ofReal (harmonic x / harmonic y + posProb y ^ m) := by
    rw [← ENNReal.ofReal_toReal (safeMass_finite m x)]
    exact ENNReal.ofReal_le_ofReal (safeMass_toReal_le_bound y hy m x)
  simpa only [safeMass, lineWeight] using hle

private lemma tsum_subtype_pred {α : Type*} (p : α → Prop) [DecidablePred p]
    (f : α → ℝ≥0∞) :
    ∑' x : {x // p x}, f x.1 = ∑' x : α, if p x then f x else 0 := by
  change ∑' x : ↑{x : α | p x}, f ↑x = ∑' x : α, if p x then f x else 0
  rw [tsum_subtype]
  apply tsum_congr
  intro x
  by_cases h : p x <;> simp [Set.indicator, h]

private lemma lineWeight_append (l₁ l₂ : List SpineStep) :
    lineWeight (l₁ ++ l₂) = lineWeight l₁ * lineWeight l₂ := by
  simp [lineWeight, List.map_append, List.prod_append]

private lemma tsum_lineWeight_length_subtype (N : ℕ) :
    ∑' l : {l : List SpineStep // l.length = N}, lineWeight l.1 = 1 := by
  rw [tsum_subtype_pred (fun l : List SpineStep => l.length = N) lineWeight]
  exact tsum_lineWeight_length N

private lemma tsum_subtype_safeMass (m x : ℕ) :
    (∑' l : {l : List SpineStep // l.length = m},
      (if SafeLine l.1 (x : ℤ) then lineWeight l.1 else 0)) = safeMass m x := by
  rw [tsum_subtype_pred (fun l : List SpineStep => l.length = m)
    (fun l => if SafeLine l (x : ℤ) then lineWeight l else 0)]
  rw [safeMass]
  apply tsum_congr
  intro l
  by_cases h : l.length = m <;> simp [h]

private def listSplitEquiv (a b ℓ : ℕ) (h : a + b ≤ ℓ) :
    {l₁ : List SpineStep // l₁.length = a} ×
      {l₂ : List SpineStep // l₂.length = b} ×
      {l₃ : List SpineStep // l₃.length = ℓ - a - b} ≃
      {l : List SpineStep // l.length = ℓ} where
  toFun p :=
    ⟨p.1.1 ++ p.2.1.1 ++ p.2.2.1, by
      simp only [List.length_append]
      rw [p.1.2, p.2.1.2, p.2.2.2]
      omega⟩
  invFun l :=
    (⟨l.1.take a, by rw [List.length_take, l.2]; omega⟩,
     ⟨(l.1.drop a).take b, by rw [List.length_take, List.length_drop, l.2]; omega⟩,
     ⟨l.1.drop (a + b), by rw [List.length_drop, l.2]; omega⟩)
  left_inv p := by
    rcases p with ⟨⟨l₁, h₁⟩, ⟨l₂, h₂⟩, ⟨l₃, h₃⟩⟩
    apply Prod.ext
    · apply Subtype.ext
      simp only
      have hasso : l₁ ++ l₂ ++ l₃ = l₁ ++ (l₂ ++ l₃) := List.append_assoc l₁ l₂ l₃
      rw [hasso, List.take_left' h₁]
    · apply Prod.ext
      · apply Subtype.ext
        simp only
        have hasso : l₁ ++ l₂ ++ l₃ = l₁ ++ (l₂ ++ l₃) := List.append_assoc l₁ l₂ l₃
        rw [hasso, List.drop_left' h₁, List.take_left' h₂]
      · apply Subtype.ext
        simp only
        have hasso : l₁ ++ l₂ ++ l₃ = l₁ ++ (l₂ ++ l₃) := List.append_assoc l₁ l₂ l₃
        rw [hasso, ← List.drop_drop (i := b) (j := a),
          List.drop_left' h₁, List.drop_left' h₂]
  right_inv l := by
    apply Subtype.ext
    simp only
    rw [List.append_assoc, ← List.drop_drop (i := b) (j := a) (l := l.1),
      List.take_append_drop b (l.1.drop a), List.take_append_drop a l.1]

private lemma sum_safe_segment_le_safeMass (ℓ j k m x : ℕ) (hjk : j * k + m ≤ ℓ) :
    ∑' l : List SpineStep,
      (if l.length = ℓ ∧ SafeLine ((l.drop (j * k)).take m) x then lineWeight l else 0)
    ≤ safeMass m x := by
  set a := j * k
  set b := m
  have hab : a + b ≤ ℓ := hjk
  have h1 : (∑' l : {l : List SpineStep // l.length = ℓ},
      (if SafeLine ((l.1.drop a).take b) x then lineWeight l.1 else 0))
      = ∑' l : List SpineStep,
          (if l.length = ℓ ∧ SafeLine ((l.drop a).take b) x then lineWeight l else 0) := by
    rw [tsum_subtype_pred (fun l : List SpineStep => l.length = ℓ)
      (fun l => if SafeLine ((l.drop a).take b) x then lineWeight l else 0)]
    apply tsum_congr
    intro l
    by_cases h : l.length = ℓ <;> simp [h]
  rw [← h1]
  let e := listSplitEquiv a b ℓ hab
  rw [← e.tsum_eq (fun l : {l : List SpineStep // l.length = ℓ} =>
    (if SafeLine ((l.1.drop a).take b) x then lineWeight l.1 else 0))]
  have happly : ∀ p : {l₁ : List SpineStep // l₁.length = a} ×
      {l₂ : List SpineStep // l₂.length = b} ×
      {l₃ : List SpineStep // l₃.length = ℓ - a - b},
      (e p).1 = p.1.1 ++ p.2.1.1 ++ p.2.2.1 := fun p => rfl
  simp_rw [happly, ENNReal.tsum_prod']
  have hpoint : ∀ (l₁ : {l : List SpineStep // l.length = a})
      (l₂ : {l : List SpineStep // l.length = b})
      (l₃ : {l : List SpineStep // l.length = ℓ - a - b}),
      (if SafeLine (((l₁.1 ++ l₂.1 ++ l₃.1).drop a).take b) x then
          (lineWeight (l₁.1 ++ l₂.1 ++ l₃.1) : ℝ≥0∞) else 0)
      = lineWeight l₁.1 * (if SafeLine l₂.1 (x : ℤ) then lineWeight l₂.1 else 0) *
          lineWeight l₃.1 := by
    intro l₁ l₂ l₃
    have h₁ : l₁.1.length = a := l₁.2
    have h₂ : l₂.1.length = b := l₂.2
    have hasso : l₁.1 ++ l₂.1 ++ l₃.1 = l₁.1 ++ (l₂.1 ++ l₃.1) :=
      List.append_assoc l₁.1 l₂.1 l₃.1
    have hdrop : ((l₁.1 ++ l₂.1 ++ l₃.1).drop a).take b = l₂.1 := by
      rw [hasso, List.drop_left' h₁, List.take_left' h₂]
    have hprod : lineWeight (l₁.1 ++ l₂.1 ++ l₃.1) =
        lineWeight l₁.1 * lineWeight l₂.1 * lineWeight l₃.1 := by
      rw [hasso, lineWeight_append, lineWeight_append, mul_assoc]
    rw [hdrop, hprod]
    by_cases hs : SafeLine l₂.1 (x : ℤ) <;> simp [hs]
  simp_rw [hpoint]
  have hfac : (∑' (l₁ : {l : List SpineStep // l.length = a})
        (l₂ : {l : List SpineStep // l.length = b})
        (l₃ : {l : List SpineStep // l.length = ℓ - a - b}),
        lineWeight l₁.1 * (if SafeLine l₂.1 (x : ℤ) then lineWeight l₂.1 else 0) *
          lineWeight l₃.1)
      = (∑' l₁ : {l : List SpineStep // l.length = a}, lineWeight l₁.1) *
        (∑' l₂ : {l : List SpineStep // l.length = b},
          if SafeLine l₂.1 (x : ℤ) then lineWeight l₂.1 else 0) *
        (∑' l₃ : {l : List SpineStep // l.length = ℓ - a - b}, lineWeight l₃.1) := by
    have hstep3 : ∀ (l₁ : {l : List SpineStep // l.length = a})
        (l₂ : {l : List SpineStep // l.length = b}),
        (∑' l₃ : {l : List SpineStep // l.length = ℓ - a - b},
          lineWeight l₁.1 * (if SafeLine l₂.1 (x : ℤ) then lineWeight l₂.1 else 0) *
            lineWeight l₃.1)
        = (lineWeight l₁.1 * (if SafeLine l₂.1 (x : ℤ) then lineWeight l₂.1 else 0)) *
            (∑' l₃ : {l : List SpineStep // l.length = ℓ - a - b}, lineWeight l₃.1) := by
      intro l₁ l₂
      exact ENNReal.tsum_mul_left
    simp_rw [hstep3]
    set C := ∑' l₃ : {l : List SpineStep // l.length = ℓ - a - b}, lineWeight l₃.1
    set D := ∑' l₂ : {l : List SpineStep // l.length = b},
      if SafeLine l₂.1 (x : ℤ) then lineWeight l₂.1 else 0
    have hinner : ∀ l₁ : {l : List SpineStep // l.length = a},
        (∑' l₂ : {l : List SpineStep // l.length = b},
          (lineWeight l₁.1 * (if SafeLine l₂.1 (x : ℤ) then lineWeight l₂.1 else 0)) * C)
        = lineWeight l₁.1 * D * C := by
      intro l₁
      calc (∑' l₂ : {l : List SpineStep // l.length = b},
            (lineWeight l₁.1 * (if SafeLine l₂.1 (x : ℤ) then lineWeight l₂.1 else 0)) * C)
          = ∑' l₂ : {l : List SpineStep // l.length = b},
              lineWeight l₁.1 * ((if SafeLine l₂.1 (x : ℤ) then lineWeight l₂.1 else 0) * C) := by
                apply tsum_congr; intro l₂; ring
        _ = lineWeight l₁.1 * ∑' l₂ : {l : List SpineStep // l.length = b},
              ((if SafeLine l₂.1 (x : ℤ) then lineWeight l₂.1 else 0) * C) :=
              ENNReal.tsum_mul_left
        _ = lineWeight l₁.1 * D * C := by
              rw [mul_assoc]
              congr 1
              rw [ENNReal.tsum_mul_right]
    simp_rw [hinner]
    calc (∑' l₁ : {l : List SpineStep // l.length = a}, lineWeight l₁.1 * D * C)
        = ∑' l₁ : {l : List SpineStep // l.length = a}, lineWeight l₁.1 * (D * C) := by
            apply tsum_congr; intro l₁; ring
      _ = (∑' l₁ : {l : List SpineStep // l.length = a}, lineWeight l₁.1) * (D * C) :=
            ENNReal.tsum_mul_right
      _ = (∑' l₁ : {l : List SpineStep // l.length = a}, lineWeight l₁.1) * D * C := by ring
  rw [hfac, tsum_lineWeight_length_subtype a, tsum_subtype_safeMass b x,
    tsum_lineWeight_length_subtype (ℓ - a - b)]
  simp

private lemma tsum_finset_sum {α β : Type*} (s : Finset α) (f : α → β → ℝ≥0∞) :
    ∑' b, ∑ a ∈ s, f a b = ∑ a ∈ s, ∑' b, f a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : ∀ b, ∑ x ∈ insert a s, f x b = f a b + ∑ x ∈ s, f x b :=
      fun b => Finset.sum_insert ha
    have h2 : ∑ x ∈ insert a s, ∑' b, f x b =
        (∑' b, f a b) + ∑ x ∈ s, ∑' b, f x b := Finset.sum_insert ha
    simp_rw [h1]
    rw [ENNReal.tsum_add, ih, h2]

private lemma natCast_div_le_div (h k : ℕ) (hk : 1 ≤ k) :
    ((h / k : ℕ) : ℝ) ≤ (h : ℝ) / (k : ℝ) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  rw [le_div_iff₀ hkpos]
  exact_mod_cast Nat.div_mul_le_self h k

private lemma ofReal_card_le (h k : ℕ) (hk : 1 ≤ k) :
    ENNReal.ofReal (((h + 1) * (h / k + 1) : ℕ) : ℝ) ≤
      ENNReal.ofReal (((h : ℝ) + 1) * ((h : ℝ) / (k : ℝ) + 1)) := by
  apply ENNReal.ofReal_le_ofReal
  have hdiv : ((h / k : ℕ) : ℝ) ≤ (h : ℝ) / (k : ℝ) := natCast_div_le_div h k hk
  have h0 : (0 : ℝ) ≤ (h : ℝ) + 1 := by positivity
  push_cast
  exact mul_le_mul_of_nonneg_left (by linarith) h0

private lemma tsum_safeSegment_le (h k m x : ℕ) (hk : 1 ≤ k) :
    ∑' l : List SpineStep,
      (if l.length ≤ h ∧ ∃ j, j * k + m ≤ l.length ∧
          SafeLine ((l.drop (j * k)).take m) x
       then lineWeight l else 0)
    ≤ ENNReal.ofReal (((h : ℝ) + 1) * ((h : ℝ) / (k : ℝ) + 1)) * safeMass m x := by
  let f : ℕ → ℕ → List SpineStep → ℝ≥0∞ := fun ℓ j l =>
    if l.length = ℓ ∧ j * k + m ≤ l.length ∧
        SafeLine ((l.drop (j * k)).take m) x
    then lineWeight l else 0
  have hpoint : ∀ l : List SpineStep,
      (if l.length ≤ h ∧ ∃ j, j * k + m ≤ l.length ∧
          SafeLine ((l.drop (j * k)).take m) x then lineWeight l else 0)
      ≤ ∑ ℓ ∈ Finset.range (h + 1), ∑ j ∈ Finset.range (h / k + 1), f ℓ j l := by
    intro l
    by_cases hE : l.length ≤ h ∧ ∃ j, j * k + m ≤ l.length ∧
        SafeLine ((l.drop (j * k)).take m) x
    · rw [ite_eq_left hE]
      obtain ⟨hlenh, j0, hj0le, hj0safe⟩ := hE
      have hℓmem : l.length ∈ Finset.range (h + 1) := Finset.mem_range.mpr (by omega)
      have hj0lei : j0 * k ≤ h := by omega
      have hj0mem : j0 ∈ Finset.range (h / k + 1) := by
        rw [Finset.mem_range]
        have hle : j0 ≤ h / k := (Nat.le_div_iff_mul_le (by omega : 0 < k)).mpr hj0lei
        omega
      have hfj : f l.length j0 l = lineWeight l := by
        simp [f, hj0le, hj0safe]
      rw [← hfj]
      calc f l.length j0 l
          ≤ ∑ j ∈ Finset.range (h / k + 1), f l.length j l :=
            Finset.single_le_sum (s := Finset.range (h / k + 1))
              (f := fun j => f l.length j l) (fun _ _ => zero_le) hj0mem
        _ ≤ ∑ ℓ ∈ Finset.range (h + 1), ∑ j ∈ Finset.range (h / k + 1), f ℓ j l :=
            Finset.single_le_sum (s := Finset.range (h + 1))
              (f := fun ℓ => ∑ j ∈ Finset.range (h / k + 1), f ℓ j l)
              (fun _ _ => zero_le) hℓmem
    · rw [ite_eq_right hE]
      exact zero_le
  calc (∑' l : List SpineStep,
        (if l.length ≤ h ∧ ∃ j, j * k + m ≤ l.length ∧
            SafeLine ((l.drop (j * k)).take m) x then lineWeight l else 0))
      ≤ ∑' l : List SpineStep,
          ∑ ℓ ∈ Finset.range (h + 1), ∑ j ∈ Finset.range (h / k + 1), f ℓ j l :=
        ENNReal.tsum_le_tsum hpoint
    _ = ∑ ℓ ∈ Finset.range (h + 1), ∑' l : List SpineStep,
          ∑ j ∈ Finset.range (h / k + 1), f ℓ j l :=
        tsum_finset_sum _ _
    _ = ∑ ℓ ∈ Finset.range (h + 1), ∑ j ∈ Finset.range (h / k + 1),
          ∑' l : List SpineStep, f ℓ j l := by
        apply Finset.sum_congr rfl
        intro ℓ _
        exact tsum_finset_sum _ _
    _ ≤ ∑ ℓ ∈ Finset.range (h + 1), ∑ j ∈ Finset.range (h / k + 1),
          safeMass m x := by
        apply Finset.sum_le_sum
        intro ℓ _
        apply Finset.sum_le_sum
        intro j _
        by_cases hjk : j * k + m ≤ ℓ
        · have heq : ∀ l : List SpineStep,
              f ℓ j l = (if l.length = ℓ ∧ SafeLine ((l.drop (j * k)).take m) x
                then lineWeight l else 0) := by
            intro l
            simp only [f]
            by_cases h1 : l.length = ℓ
            · simp [h1, hjk]
            · simp [h1]
          simp_rw [heq]
          exact sum_safe_segment_le_safeMass ℓ j k m x hjk
        · have hzero : (∑' l : List SpineStep, f ℓ j l) = 0 := by
            rw [ENNReal.tsum_eq_zero]
            intro l
            simp only [f]
            have hnot : ¬ (l.length = ℓ ∧ j * k + m ≤ l.length ∧
                SafeLine ((l.drop (j * k)).take m) x) := by
              rintro ⟨h1, h2, _⟩; omega
            exact ite_eq_right hnot
          rw [hzero]
          exact zero_le
    _ = ENNReal.ofReal (((h + 1) * (h / k + 1) : ℕ) : ℝ) * safeMass m x := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← mul_assoc,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg (h + 1)), ← Nat.cast_mul]
    _ ≤ ENNReal.ofReal (((h : ℝ) + 1) * ((h : ℝ) / (k : ℝ) + 1)) * safeMass m x :=
        mul_le_mul_of_nonneg_right (ofReal_card_le h k hk) zero_le

private lemma length_exploredLabels (l : List SpineStep) (x : ℤ) :
    (exploredLabels l x).length = (l.map fun a => 2 * a.before.numNodes + 1).sum := by
  induction l generalizing x with
  | nil => simp [exploredLabels]
  | cons a l ih =>
    simp only [exploredLabels, List.length_append, List.map_cons, List.sum_cons]
    rw [length_contourLabels, ih]

private lemma time_eq_sum_explored (c : Corner) :
    c.time = (c.explored.1.map fun q => 2 * q.1.numNodes + 1).sum +
      2 * c.explored.2.numNodes := by
  rcases c with ⟨l, P, Q⟩
  simp [Corner.time, Corner.explored, List.map_map, Function.comp_def]

private lemma safeLine_map_spineStep (l : List SpineStep) (x : ℤ) :
    SafeLine (l.map fun a => SpineStep.mk a.before a.incr .nil) x ↔ SafeLine l x := by
  induction l generalizing x with
  | nil => simp [SafeLine]
  | cons a l ih =>
    simp only [List.map_cons, SafeLine]
    rw [ih]

private lemma map_explored_spineStep (l : List SpineStep) :
    (l.map fun a => (a.before, a.incr)).map (fun q => SpineStep.mk q.1 q.2 .nil) =
      l.map fun a => SpineStep.mk a.before a.incr .nil := by
  rw [List.map_map]
  rfl

private lemma map_explored_sum (l : List SpineStep) :
    ((l.map fun a => (a.before, a.incr)).map fun q => 2 * q.1.numNodes + 1).sum =
      (l.map fun a => 2 * a.before.numNodes + 1).sum := by
  rw [List.map_map]
  rfl

private lemma safeLine_explored_drop_take (l : List SpineStep) (x : ℤ) (j k m : ℕ) :
    SafeLine ((((l.map fun a => (a.before, a.incr)).map
        fun q => SpineStep.mk q.1 q.2 .nil).drop (j * k)).take m) x ↔
      SafeLine ((l.drop (j * k)).take m) x := by
  rw [map_explored_spineStep, ← List.map_drop, ← List.map_take]
  exact safeLine_map_spineStep _ _

private def SafeEvent (h k m x N : ℕ)
    (p : List (IncrementTree × SignType) × IncrementTree) : Prop :=
  p.2 = .nil ∧ (p.1.map fun q => 2 * q.1.numNodes + 1).sum ≤ N ∧
    p.1.length ≤ h ∧
    ∃ j, j * k + m ≤ p.1.length ∧
      SafeLine (((p.1.map fun q => SpineStep.mk q.1 q.2 .nil).drop (j * k)).take m) x

private lemma safeEvent_explored_iff (h k m x N : ℕ) (c : Corner) :
    SafeEvent h k m x N c.explored ↔
      c.before = .nil ∧ (exploredLabels c.line 0).length ≤ N ∧
        c.line.length ≤ h ∧
        ∃ j, j * k + m ≤ c.line.length ∧
          SafeLine ((c.line.drop (j * k)).take m) x := by
  unfold SafeEvent
  rcases c with ⟨l, P, Q⟩
  simp only [Corner.explored]
  constructor
  · rintro ⟨hP, hN, hlen, j, hj, hsafe⟩
    refine ⟨hP, ?_, ?_, j, by simpa using hj, ?_⟩
    · simpa only [map_explored_sum, ← length_exploredLabels l 0] using hN
    · simpa using hlen
    · rw [safeLine_explored_drop_take] at hsafe
      exact hsafe
  · rintro ⟨hP, hN, hlen, j, hj, hsafe⟩
    refine ⟨hP, ?_, ?_, j, by simpa using hj, ?_⟩
    · simpa only [map_explored_sum, ← length_exploredLabels l 0] using hN
    · simpa using hlen
    · rw [safeLine_explored_drop_take]
      exact hsafe

private lemma safeEvent_nil_iff (h k m x N : ℕ) (l : List SpineStep) :
    SafeEvent h k m x N (l.map fun a => (a.before, a.incr), .nil) ↔
      (exploredLabels l 0).length ≤ N ∧ l.length ≤ h ∧
        ∃ j, j * k + m ≤ l.length ∧ SafeLine ((l.drop (j * k)).take m) x := by
  unfold SafeEvent
  simp only [true_and]
  constructor
  · rintro ⟨hN, hlen, j, hj, hsafe⟩
    refine ⟨?_, ?_, j, by simpa using hj, ?_⟩
    · simpa only [map_explored_sum, ← length_exploredLabels l 0] using hN
    · simpa using hlen
    · rw [safeLine_explored_drop_take] at hsafe
      exact hsafe
  · rintro ⟨hN, hlen, j, hj, hsafe⟩
    refine ⟨?_, ?_, j, by simpa using hj, ?_⟩
    · simpa only [map_explored_sum, ← length_exploredLabels l 0] using hN
    · simpa using hlen
    · rw [safeLine_explored_drop_take]
      exact hsafe

private def pairCornerEquiv : List SpineStep × IncrementTree ≃
    {c : Corner // c.before = .nil} where
  toFun u := ⟨⟨u.1, .nil, u.2⟩, rfl⟩
  invFun c := (c.1.line, c.1.after)
  left_inv u := by rcases u with ⟨l, R⟩; rfl
  right_inv c := by
    rcases c with ⟨⟨l, P, Q⟩, hP⟩
    cases hP
    rfl

private lemma tsum_pair_weight (P : List SpineStep → Prop) [DecidablePred P] :
    ∑' u : List SpineStep × IncrementTree,
      (if P u.1 then (assemble u.1 u.2).weight else 0)
    = ∑' l : List SpineStep, (if P l then lineWeight l else 0) := by
  rw [ENNReal.tsum_prod']
  apply tsum_congr
  intro l
  by_cases hP : P l
  · simp only [hP, ite_true]
    have hw : ∀ R : IncrementTree, (assemble l R).weight = lineWeight l * R.weight := by
      intro R
      rw [weight_assemble]
      rfl
    simp_rw [hw]
    rw [ENNReal.tsum_mul_left, tsum_weight, mul_one]
  · simp [hP]

private lemma master_reindex (n N h k m x : ℕ) :
    (∑' c : Corner,
      (if c.tree.numNodes = n then
        c.tree.weight * (if SafeEvent h k m x N c.explored then 1 else 0) else 0))
    = ∑' u : List SpineStep × IncrementTree,
      (if (assemble u.1 u.2).numNodes = n ∧ (exploredLabels u.1 0).length ≤ N ∧
          u.1.length ≤ h ∧
          ∃ j, j * k + m ≤ u.1.length ∧
            SafeLine ((u.1.drop (j * k)).take m) x
       then (assemble u.1 u.2).weight else 0) := by
  let G : List (IncrementTree × SignType) × IncrementTree → ℝ≥0∞ :=
    fun p => if SafeEvent h k m x N p then 1 else 0
  let F : Corner → ℝ≥0∞ := fun c =>
    if c.tree.numNodes = n then c.tree.weight * G c.explored else 0
  have hsupp : ∀ c : Corner, c.before ≠ .nil → F c = 0 := by
    intro c hne
    have hG0 : G c.explored = 0 := by
      have hEs : ¬ SafeEvent h k m x N c.explored := by
        intro hE
        exact hne ((safeEvent_explored_iff h k m x N c).mp hE).1
      simp [G, hEs]
    simp [F, hG0]
  have hsub : (∑' c : {c : Corner // c.before = .nil}, F c.1) = ∑' c : Corner, F c := by
    rw [tsum_subtype_pred (fun c : Corner => c.before = .nil) F]
    apply tsum_congr
    intro c
    by_cases h : c.before = .nil
    · simp [h]
    · have hF0 : F c = 0 := hsupp c h
      simp [h, hF0]
  change (∑' c : Corner, F c) = _
  rw [← hsub]
  rw [← pairCornerEquiv.tsum_eq (fun c : {c : Corner // c.before = .nil} => F c.1)]
  apply tsum_congr
  intro u
  have hpair : (pairCornerEquiv u).1 = ⟨u.1, .nil, u.2⟩ := rfl
  rw [hpair]
  simp only [F, G]
  have htree : (⟨u.1, .nil, u.2⟩ : Corner).tree = assemble u.1 u.2 := by
    rcases u with ⟨l, R⟩
    simp [Corner.tree, join]
  have hexp : (⟨u.1, .nil, u.2⟩ : Corner).explored =
      (u.1.map fun a => (a.before, a.incr), .nil) := rfl
  rw [htree, hexp, safeEvent_nil_iff]
  by_cases hnum : (assemble u.1 u.2).numNodes = n
  · by_cases hH : (exploredLabels u.1 0).length ≤ N ∧ u.1.length ≤ h ∧
        ∃ j, j * k + m ≤ u.1.length ∧
          SafeLine ((u.1.drop (j * k)).take m) x
    · simp [hnum, hH]
    · have hE2 : ¬ ((assemble u.1 u.2).numNodes = n ∧
          (exploredLabels u.1 0).length ≤ N ∧ u.1.length ≤ h ∧
          ∃ j, j * k + m ≤ u.1.length ∧
            SafeLine ((u.1.drop (j * k)).take m) x) := by
        intro h; exact hH ⟨h.2.1, h.2.2.1, h.2.2.2⟩
      simp [hnum, hH]
  · have hE3 : ¬ ((assemble u.1 u.2).numNodes = n ∧
        (exploredLabels u.1 0).length ≤ N ∧ u.1.length ≤ h ∧
        ∃ j, j * k + m ≤ u.1.length ∧
          SafeLine ((u.1.drop (j * k)).take m) x) := by
      intro h; exact hnum h.1
    simp [hnum]

private lemma master_rhs_reindex (N h k m x : ℕ) :
    (∑' c : Corner,
      c.tree.weight * (if SafeEvent h k m x N c.explored then 1 else 0))
    = ∑' u : List SpineStep × IncrementTree,
      (if (exploredLabels u.1 0).length ≤ N ∧ u.1.length ≤ h ∧
          ∃ j, j * k + m ≤ u.1.length ∧
            SafeLine ((u.1.drop (j * k)).take m) x
       then (assemble u.1 u.2).weight else 0) := by
  let G : List (IncrementTree × SignType) × IncrementTree → ℝ≥0∞ :=
    fun p => if SafeEvent h k m x N p then 1 else 0
  let F : Corner → ℝ≥0∞ := fun c => c.tree.weight * G c.explored
  have hsupp : ∀ c : Corner, c.before ≠ .nil → F c = 0 := by
    intro c hne
    have hG0 : G c.explored = 0 := by
      have hEs : ¬ SafeEvent h k m x N c.explored := by
        intro hE
        exact hne ((safeEvent_explored_iff h k m x N c).mp hE).1
      simp [G, hEs]
    simp [F, hG0]
  have hsub : (∑' c : {c : Corner // c.before = .nil}, F c.1) = ∑' c : Corner, F c := by
    rw [tsum_subtype_pred (fun c : Corner => c.before = .nil) F]
    apply tsum_congr
    intro c
    by_cases h : c.before = .nil
    · simp [h]
    · have hF0 : F c = 0 := hsupp c h
      simp [h, hF0]
  change (∑' c : Corner, F c) = _
  rw [← hsub]
  rw [← pairCornerEquiv.tsum_eq (fun c : {c : Corner // c.before = .nil} => F c.1)]
  apply tsum_congr
  intro u
  have hpair : (pairCornerEquiv u).1 = ⟨u.1, .nil, u.2⟩ := rfl
  rw [hpair]
  simp only [F, G]
  have htree : (⟨u.1, .nil, u.2⟩ : Corner).tree = assemble u.1 u.2 := by
    rcases u with ⟨l, R⟩
    simp [Corner.tree, join]
  have hexp : (⟨u.1, .nil, u.2⟩ : Corner).explored =
      (u.1.map fun a => (a.before, a.incr), .nil) := rfl
  rw [htree, hexp, safeEvent_nil_iff]
  by_cases hH : (exploredLabels u.1 0).length ≤ N ∧ u.1.length ≤ h ∧
      ∃ j, j * k + m ≤ u.1.length ∧
        SafeLine ((u.1.drop (j * k)).take m) x
  · simp [hH]
  · simp [hH]

private lemma drop_time_le (N h k m x : ℕ) :
    (∑' u : List SpineStep × IncrementTree,
      (if (exploredLabels u.1 0).length ≤ N ∧ u.1.length ≤ h ∧
          ∃ j, j * k + m ≤ u.1.length ∧
            SafeLine ((u.1.drop (j * k)).take m) x
       then (assemble u.1 u.2).weight else 0))
    ≤ ∑' u : List SpineStep × IncrementTree,
      (if u.1.length ≤ h ∧
          ∃ j, j * k + m ≤ u.1.length ∧
            SafeLine ((u.1.drop (j * k)).take m) x
       then (assemble u.1 u.2).weight else 0) := by
  apply ENNReal.tsum_le_tsum
  intro u
  by_cases hE : (exploredLabels u.1 0).length ≤ N ∧ u.1.length ≤ h ∧
      ∃ j, j * k + m ≤ u.1.length ∧
        SafeLine ((u.1.drop (j * k)).take m) x
  · rw [ite_eq_left hE, ite_eq_left ⟨hE.2.1, hE.2.2⟩]
  · rw [ite_eq_right hE]; split_ifs <;> simp

private lemma safeMass_le_ofReal (m x y : ℕ) (hy : 1 ≤ y) :
    safeMass m x ≤ ENNReal.ofReal (harmonic x / harmonic y + posProb y ^ m) := by
  simpa only [safeMass, lineWeight] using tsum_safeLine_le m x y hy

private lemma combine_bound (n N h k m x y : ℕ) (hN : N ≤ 2 * n) (hk : 1 ≤ k)
    (hsafe_mass : safeMass m x ≤ ENNReal.ofReal (harmonic x / harmonic y + posProb y ^ m)) :
    ENNReal.ofReal (2 / (2 * n + 1 - N)) *
      (ENNReal.ofReal (((h : ℝ) + 1) * ((h : ℝ) / (k : ℝ) + 1)) * safeMass m x)
    ≤ ENNReal.ofReal (2 / (2 * n + 1 - N) * ((h + 1) * (h / k + 1)) *
        (harmonic x / harmonic y + posProb y ^ m)) := by
  have hB : 0 ≤ ((h : ℝ) + 1) * ((h : ℝ) / (k : ℝ) + 1) := by
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have h1 : 0 ≤ (h : ℝ) / (k : ℝ) := div_nonneg (Nat.cast_nonneg h) hkpos.le
    positivity
  have hA : 0 ≤ 2 / (2 * (n : ℝ) + 1 - (N : ℝ)) := by
    have hden : 0 < 2 * (n : ℝ) + 1 - (N : ℝ) := by
      have hN' : (N : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hN
      linarith
    positivity
  calc ENNReal.ofReal (2 / (2 * n + 1 - N)) *
        (ENNReal.ofReal (((h : ℝ) + 1) * ((h : ℝ) / (k : ℝ) + 1)) * safeMass m x)
      ≤ ENNReal.ofReal (2 / (2 * n + 1 - N)) *
          (ENNReal.ofReal (((h : ℝ) + 1) * ((h : ℝ) / (k : ℝ) + 1)) *
            ENNReal.ofReal (harmonic x / harmonic y + posProb y ^ m)) :=
          mul_le_mul_right (mul_le_mul_right hsafe_mass _) _
    _ = ENNReal.ofReal (2 / (2 * n + 1 - N) * ((h + 1) * (h / k + 1)) *
          (harmonic x / harmonic y + posProb y ^ m)) := by
        rw [← ENNReal.ofReal_mul hB, ← ENNReal.ofReal_mul hA]
        congr 1
        ring

open scoped Classical in
/-- **Vertices below a safe segment.** The sum over the trees with `n` edges and their vertices of
height at most `h`, visited first at a time at most `N`, such that `m` consecutive steps of the
ancestral line, starting at a height that is a multiple of `k`, form a safe line from the relative
label `x`. -/
theorem tsum_numNodes_eq_safeLine_le (n N h k m x y : ℕ) (hN : N ≤ 2 * n) (hk : 1 ≤ k)
    (hy : 1 ≤ y) :
    ∑' u : List SpineStep × IncrementTree,
      (if (assemble u.1 u.2).numNodes = n ∧ (exploredLabels u.1 0).length ≤ N ∧
          u.1.length ≤ h ∧
          ∃ j, j * k + m ≤ u.1.length ∧
            SafeLine ((u.1.drop (j * k)).take m) x
       then (assemble u.1 u.2).weight else 0)
    ≤ ENNReal.ofReal (2 / (2 * n + 1 - N) * ((h + 1) * (h / k + 1)) *
        (harmonic x / harmonic y + posProb y ^ m)) := by
  let G : List (IncrementTree × SignType) × IncrementTree → ℝ≥0∞ :=
    fun p => if SafeEvent h k m x N p then 1 else 0
  have hG : ∀ c : Corner, N < c.time → G c.explored = 0 := by
    intro c hc
    have hnot : ¬ SafeEvent h k m x N c.explored := by
      rintro ⟨hP, hle, _⟩
      have htime := time_eq_sum_explored c
      have hnum : c.explored.2.numNodes = 0 := by
        rw [hP]
        rfl
      omega
    simp [G, hnot]
  have hpref := tsum_corner_numNodes_eq_le n N hN G hG
  dsimp only [G] at hpref
  have hLHS := master_reindex (n := n) (N := N) (h := h) (k := k) (m := m) (x := x)
  have hRHS := master_rhs_reindex (N := N) (h := h) (k := k) (m := m) (x := x)
  rw [hLHS, hRHS] at hpref
  have hdrop := drop_time_le (N := N) (h := h) (k := k) (m := m) (x := x)
  have hpw := tsum_pair_weight (fun l : List SpineStep => l.length ≤ h ∧
      ∃ j, j * k + m ≤ l.length ∧ SafeLine ((l.drop (j * k)).take m) x)
  have hseg := tsum_safeSegment_le h k m x hk
  calc (∑' u : List SpineStep × IncrementTree,
        (if (assemble u.1 u.2).numNodes = n ∧ (exploredLabels u.1 0).length ≤ N ∧
            u.1.length ≤ h ∧
            ∃ j, j * k + m ≤ u.1.length ∧
              SafeLine ((u.1.drop (j * k)).take m) x
         then (assemble u.1 u.2).weight else 0))
      ≤ ENNReal.ofReal (2 / (2 * n + 1 - N)) *
          (∑' u : List SpineStep × IncrementTree,
            (if (exploredLabels u.1 0).length ≤ N ∧ u.1.length ≤ h ∧
                ∃ j, j * k + m ≤ u.1.length ∧
                  SafeLine ((u.1.drop (j * k)).take m) x
             then (assemble u.1 u.2).weight else 0)) := hpref
    _ ≤ ENNReal.ofReal (2 / (2 * n + 1 - N)) *
          (∑' u : List SpineStep × IncrementTree,
            (if u.1.length ≤ h ∧ ∃ j, j * k + m ≤ u.1.length ∧
                SafeLine ((u.1.drop (j * k)).take m) x
             then (assemble u.1 u.2).weight else 0)) :=
        mul_le_mul_right hdrop _
    _ = ENNReal.ofReal (2 / (2 * n + 1 - N)) *
          (∑' l : List SpineStep,
            (if l.length ≤ h ∧ ∃ j, j * k + m ≤ l.length ∧
                SafeLine ((l.drop (j * k)).take m) x
             then lineWeight l else 0)) := by rw [hpw]
    _ ≤ ENNReal.ofReal (2 / (2 * n + 1 - N)) *
          (ENNReal.ofReal (((h : ℝ) + 1) * ((h : ℝ) / (k : ℝ) + 1)) * safeMass m x) :=
        mul_le_mul_right hseg _
    _ ≤ ENNReal.ofReal (2 / (2 * n + 1 - N) * ((h + 1) * (h / k + 1)) *
          (harmonic x / harmonic y + posProb y ^ m)) :=
        combine_bound n N h k m x y hN hk (safeMass_le_ofReal m x y hy)

end BrownianMap.IncrementTree

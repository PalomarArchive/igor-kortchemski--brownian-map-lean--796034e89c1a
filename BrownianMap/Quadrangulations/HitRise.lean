/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Quadrangulations.FreeTree
public import BrownianMap.Quadrangulations.FreeTreeEstimates
public import BrownianMap.Quadrangulations.FirstHit
public import BrownianMap.Quadrangulations.SpineChain
public import BrownianMap.Quadrangulations.DecoratedChain
public import BrownianMap.Quadrangulations.FirstHitLaw
public import BrownianMap.Quadrangulations.PrefixTransfer
public import BrownianMap.Quadrangulations.ForestSize
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Label rises after the first hit of a level

Estimates for labels carried by a decorated spine path and for rises along the contour of a free
increment tree and of the trees with `n` edges.
-/

@[expose] public section

open scoped ENNReal

namespace BrownianMap

namespace SpineChain

open IncrementTree

/-- A tree carried by the decorated path from `0` has a label `y` with `P y`, when the labels of
each tree start from the state that carries it. -/
def ExistsLabel (P : ℤ → Prop) (q : List (IncrementTree × ℕ)) : Prop :=
  ∃ i, ∃ hi : i < q.length, ∃ y ∈ q[i].1.vertexLabels ((0 :: q.map Prod.snd).getD i 0 : ℕ), P y

private def ExistsLabelFrom (a : ℕ) (P : ℤ → Prop) (q : List (IncrementTree × ℕ)) : Prop :=
  ∃ i, ∃ hi : i < q.length, ∃ y ∈ q[i].1.vertexLabels ((a :: q.map Prod.snd).getD i 0 : ℕ), P y

private lemma existsLabelFrom_cons (a : ℕ) (P : ℤ → Prop) (u : IncrementTree × ℕ)
    (q : List (IncrementTree × ℕ)) :
    ExistsLabelFrom a P (u :: q) ↔
      (∃ y ∈ u.1.vertexLabels a, P y) ∨ ExistsLabelFrom u.2 P q := by
  constructor
  · rintro ⟨i, hi, y, hy, hPy⟩
    cases i with
    | zero => exact Or.inl ⟨y, by simpa using hy, hPy⟩
    | succ i =>
      refine Or.inr ⟨i, by simpa using hi, y, ?_, hPy⟩
      simpa using hy
  · rintro (⟨y, hy, hPy⟩ | ⟨i, hi, y, hy, hPy⟩)
    · exact ⟨0, by simp, y, by simpa using hy, hPy⟩
    · refine ⟨i + 1, by simpa using hi, y, ?_, hPy⟩
      simpa using hy

private lemma existsLabelFrom_append {a b : ℕ} (P : ℤ → Prop) (q q' : List (IncrementTree × ℕ))
    (hlast : (q.map Prod.snd).getLast? = some b) :
    ExistsLabelFrom a P (q ++ q') ↔ ExistsLabelFrom a P q ∨ ExistsLabelFrom b P q' := by
  induction q generalizing a with
  | nil => simp at hlast
  | cons u q ih =>
    cases q with
    | nil =>
      simp only [List.map_cons, List.map_nil, List.getLast?_singleton, Option.some.injEq] at hlast
      subst b
      rw [List.singleton_append, existsLabelFrom_cons, existsLabelFrom_cons]
      simp [ExistsLabelFrom]
    | cons v q =>
      rw [List.cons_append, existsLabelFrom_cons, existsLabelFrom_cons]
      have hlast' : ((v :: q).map Prod.snd).getLast? = some b := by
        simpa only [List.map_cons, List.getLast?_cons_cons] using hlast
      rw [ih hlast']
      simp only [or_assoc]

private noncomputable def rawSurvive (lo hi : ℕ) : ℕ → ℕ → ℝ
  | 0, a => if lo ≤ a ∧ a ≤ hi then 1 else 0
  | k + 1, a => if lo ≤ a ∧ a ≤ hi then
      (rawSurvive lo hi k (a - 1) + rawSurvive lo hi k a + rawSurvive lo hi k (a + 1)) / 3
    else 0

private lemma rawSurvive_lower (R r : ℕ) (hr : r ≤ R) (hrR : r < R) (hr1 : 1 ≤ r) (k a : ℕ) :
    1 - (((a : ℝ) - R) ^ 2 + 2 / 3 * k) / r ^ 2 ≤ rawSurvive (R - r) (R + r) k a := by
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hsub : ((R - r : ℕ) : ℝ) = (R : ℝ) - r := Nat.cast_sub hr
  have hsquare (a : ℕ) (ha : ¬(R - r ≤ a ∧ a ≤ R + r)) :
      (r : ℝ) ^ 2 ≤ ((a : ℝ) - R) ^ 2 := by
    have hcase : a < R - r ∨ R + r < a := by omega
    rcases hcase with hlow | hhigh
    · have hx : (a : ℝ) - R ≤ -r := by
        have haR : (a : ℝ) ≤ R - r := by
          rw [← hsub]
          exact_mod_cast Nat.le_of_lt hlow
        linarith
      have hnonneg : 0 ≤ (r - ((a : ℝ) - R)) * (-r - ((a : ℝ) - R)) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith
    · have hx : (r : ℝ) < (a : ℝ) - R := by
        have haR : (R : ℝ) + r < a := by exact_mod_cast hhigh
        linarith
      have hnonneg : 0 ≤ (((a : ℝ) - R) - r) * (((a : ℝ) - R) + r) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith
  have hout (k a : ℕ) (ha : ¬(R - r ≤ a ∧ a ≤ R + r)) :
      1 - (((a : ℝ) - R) ^ 2 + 2 / 3 * k) / r ^ 2 ≤ 0 := by
    have hs := hsquare a ha
    have hk : (0 : ℝ) ≤ 2 / 3 * k := by positivity
    have hdiv : (r : ℝ) ^ 2 / r ^ 2 ≤ (((a : ℝ) - R) ^ 2 + 2 / 3 * k) / r ^ 2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg (r : ℝ))
      nlinarith
    rw [div_self (ne_of_gt (sq_pos_of_pos hrpos))] at hdiv
    linarith
  induction k generalizing a with
  | zero =>
    by_cases ha : R - r ≤ a ∧ a ≤ R + r
    · simp only [rawSurvive, ha, and_self, ite_true]
      simp only [Nat.cast_zero, mul_zero, add_zero]
      have hs : 0 ≤ ((a : ℝ) - R) ^ 2 / r ^ 2 := by positivity
      linarith
    · simp only [rawSurvive, ha, ite_false]
      simpa using hout 0 a ha
  | succ k ih =>
    by_cases ha : R - r ≤ a ∧ a ≤ R + r
    · have ha1 : 1 ≤ a := by omega
      have hcast : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by
        rw [Nat.cast_sub ha1, Nat.cast_one]
      have h1 := ih (a - 1)
      have h2 := ih a
      have h3 := ih (a + 1)
      rw [hcast] at h1
      simp only [rawSurvive, ha, and_self, ite_true]
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 3)]
      push_cast
      have hid : (1 - (((a : ℝ) - R) ^ 2 + 2 / 3 * (k + 1)) / r ^ 2) * 3 =
          (1 - (((a : ℝ) - 1 - R) ^ 2 + 2 / 3 * k) / r ^ 2) +
          (1 - (((a : ℝ) - R) ^ 2 + 2 / 3 * k) / r ^ 2) +
          (1 - ((((a + 1 : ℕ) : ℝ) - R) ^ 2 + 2 / 3 * k) / r ^ 2) := by
        push_cast
        ring
      rw [hid]
      exact add_le_add (add_le_add h1 h2) h3
    · simp only [rawSurvive, ha, ite_false]
      simpa using hout (k + 1) a ha

private def listEquivHitRise : List ℕ ≃ Unit ⊕ ℕ × List ℕ where
  toFun l := match l with
    | [] => Sum.inl ()
    | j :: l => Sum.inr (j, l)
  invFun x := match x with
    | Sum.inl _ => []
    | Sum.inr p => p.1 :: p.2
  left_inv l := by cases l <;> rfl
  right_inv x := by rcases x with _ | ⟨j, l⟩ <;> rfl

private lemma tsum_list_ennreal_hitRise (F : List ℕ → ℝ≥0∞) :
    ∑' l, F l = F [] + ∑' j, ∑' l, F (j :: l) := by
  rw [← listEquivHitRise.symm.tsum_eq F, ENNReal.summable.tsum_sum ENNReal.summable]
  change (∑' _ : Unit, F []) + (∑' p : ℕ × List ℕ, F (p.1 :: p.2)) = _
  rw [ENNReal.tsum_prod (f := fun j l => F (j :: l))]
  simp

private def RawBandPath (lo hi : ℕ) : ℕ → List ℕ → Prop
  | a, [] => lo ≤ a ∧ a ≤ hi
  | a, j :: l => lo ≤ a ∧ a ≤ hi ∧ (j = a - 1 ∨ j = a ∨ j = a + 1) ∧ RawBandPath lo hi j l

open scoped Classical in
private noncomputable def rawBandWeight (lo hi a k : ℕ) (l : List ℕ) : ℝ≥0∞ :=
  if l.length = k ∧ RawBandPath lo hi a l then (1 / 3) ^ k else 0

private lemma rawSurvive_nonneg (lo hi k a : ℕ) : 0 ≤ rawSurvive lo hi k a := by
  induction k generalizing a with
  | zero =>
    simp only [rawSurvive]
    split_ifs <;> norm_num
  | succ k ih =>
    simp only [rawSurvive]
    split_ifs with h
    · exact div_nonneg (add_nonneg (add_nonneg (ih _) (ih _)) (ih _)) (by norm_num)
    · exact le_rfl

private lemma tsum_rawBandWeight (lo hi : ℕ) (hlo : 1 ≤ lo) (a k : ℕ) :
    ∑' l, rawBandWeight lo hi a k l = ENNReal.ofReal (rawSurvive lo hi k a) := by
  induction k generalizing a with
  | zero =>
    rw [tsum_eq_single []]
    · by_cases ha : lo ≤ a ∧ a ≤ hi <;> simp [rawBandWeight, rawSurvive, RawBandPath, ha]
    · intro l hl
      simp [rawBandWeight, List.length_eq_zero_iff, hl]
  | succ k ih =>
    have hcons (j : ℕ) (l : List ℕ) :
        rawBandWeight lo hi a (k + 1) (j :: l) =
          if (lo ≤ a ∧ a ≤ hi) ∧ (j = a - 1 ∨ j = a ∨ j = a + 1) then
            (1 / 3) * rawBandWeight lo hi j k l else 0 := by
      by_cases hj : j = a - 1 ∨ j = a ∨ j = a + 1
      · by_cases hlen : l.length = k
        · by_cases hp : RawBandPath lo hi j l
          · by_cases ha : lo ≤ a ∧ a ≤ hi
            · simp [rawBandWeight, RawBandPath, ha, hj, hlen, hp, pow_succ]
              ring
            · simp only [rawBandWeight, RawBandPath, hlen, hp, hj, and_true, ite_true, ha,
                ite_false]
              split_ifs <;> simp_all
          · simp [rawBandWeight, RawBandPath, hlen, hp]
        · simp [rawBandWeight, hlen]
      · simp [rawBandWeight, RawBandPath, hj]
    rw [tsum_list_ennreal_hitRise]
    rw [show rawBandWeight lo hi a (k + 1) [] = 0 by simp [rawBandWeight], zero_add]
    simp_rw [hcons]
    rw [tsum_eq_sum (s := {a - 1, a, a + 1})]
    · by_cases ha : lo ≤ a ∧ a ≤ hi
      · have ha1 : 1 ≤ a := by omega
        have h1 : a - 1 ∉ ({a, a + 1} : Finset ℕ) := by simp; omega
        have h2 : a ∉ ({a + 1} : Finset ℕ) := by simp
        rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
        simp only [ha, true_and, true_or, ite_true, or_true, ENNReal.tsum_mul_left, ih]
        simp only [rawSurvive, ha, and_self, ite_true]
        rw [show (1 / 3 : ℝ≥0∞) = ENNReal.ofReal (1 / 3) by
          rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 3)]
          norm_num]
        simp_rw [← ENNReal.ofReal_mul (show 0 ≤ (1 / 3 : ℝ) by norm_num)]
        have hn (j : ℕ) : 0 ≤ 1 / 3 * rawSurvive lo hi k j :=
          mul_nonneg (by norm_num) (rawSurvive_nonneg lo hi k j)
        rw [← ENNReal.ofReal_add (hn a), ← ENNReal.ofReal_add (hn (a - 1))]
        all_goals try exact add_nonneg (hn _) (hn _)
        all_goals try exact hn _
        congr 1
        ring
      · simp [rawSurvive, ha]
    · intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      have hstep : ¬(j = a - 1 ∨ j = a ∨ j = a + 1) := by omega
      simp [hstep]

private def pathEnd (a : ℕ) (l : List ℕ) : ℕ := (a :: l).getLast (by simp)

private lemma pathProb_append_end (a : ℕ) (l l' : List ℕ) :
    pathProb a (l ++ l') = pathProb a l * pathProb (pathEnd a l) l' := by
  induction l generalizing a with
  | nil => simp [pathProb, pathEnd]
  | cons j l ih =>
    simp only [List.cons_append, pathProb]
    rw [ih j, mul_assoc]
    have hend : pathEnd a (j :: l) = pathEnd j l := by
      simp [pathEnd]
    rw [hend]

private lemma rawBandPath_chain {lo hi a : ℕ} (hlo : 1 ≤ lo) (l : List ℕ)
    (h : RawBandPath lo hi a l) :
    (a :: l).IsChain fun i j => i ≤ j + 1 ∧ j ≤ i + 1 := by
  induction l generalizing a with
  | nil => simp
  | cons j l ih =>
    have ha : 1 ≤ a := hlo.trans h.1
    have hstep : a ≤ j + 1 ∧ j ≤ a + 1 := by
      rcases h.2.2.1 with hj | hj | hj <;> omega
    exact List.isChain_cons_cons.mpr ⟨hstep, ih h.2.2.2⟩

private lemma rawBandPath_mem {lo hi a : ℕ} (l : List ℕ) (h : RawBandPath lo hi a l) :
    ∀ i ∈ a :: l, lo ≤ i ∧ i ≤ hi := by
  induction l generalizing a with
  | nil => simpa [RawBandPath] using h
  | cons j l ih =>
    intro i hi
    simp only [List.mem_cons] at hi
    rcases hi with rfl | hi
    · exact ⟨h.1, h.2.1⟩
    · exact ih h.2.2.2 i (by simp [hi])

private lemma isFirstVisit_append_band {lo hi a b : ℕ} (hb : hi < b) (l l' : List ℕ)
    (hl : RawBandPath lo hi a l) (hl' : IsFirstVisit b (pathEnd a l) l') :
    IsFirstVisit b a (l ++ l') := by
  induction l generalizing a with
  | nil => simpa [pathEnd] using hl'
  | cons j l ih =>
    have ha := hl.2.1
    simp only [List.cons_append, IsFirstVisit]
    refine ⟨by omega, ?_⟩
    apply ih hl.2.2.2
    simpa [pathEnd, List.getLast_cons_cons] using hl'

private lemma isFirstVisit_of_append_band {lo hi a b : ℕ} (_hb : hi < b) (l l' : List ℕ)
    (hl : RawBandPath lo hi a l) (h : IsFirstVisit b a (l ++ l')) :
    IsFirstVisit b (pathEnd a l) l' := by
  induction l generalizing a with
  | nil => simpa [pathEnd] using h
  | cons j l ih =>
    apply ih hl.2.2.2 h.2

private def HasBandPrefix (lo hi a m : ℕ) (l : List ℕ) : Prop :=
  ∃ r r', l = r ++ r' ∧ r.length = m ∧ RawBandPath lo hi a r

private lemma pathProb_nonneg_hitRise (a : ℕ) (l : List ℕ) : 0 ≤ pathProb a l := by
  induction l generalizing a with
  | nil => simp [pathProb]
  | cons j l ih => exact mul_nonneg (prob_nonneg a j) (ih j)

open scoped Classical in
private lemma tsum_isFirstVisit_bandPrefix (lo hi a b m : ℕ) (hb : hi < b)
    (F : List ℕ → ℝ≥0∞) :
    ∑' l : List ℕ, (if IsFirstVisit b a l ∧ HasBandPrefix lo hi a m l then
        ENNReal.ofReal (pathProb a l) * F l else 0) =
      ∑' r : List ℕ, ∑' r' : List ℕ,
        if r.length = m ∧ RawBandPath lo hi a r ∧ IsFirstVisit b (pathEnd a r) r' then
          ENNReal.ofReal (pathProb a r) * ENNReal.ofReal (pathProb (pathEnd a r) r') *
            F (r ++ r') else 0 := by
  let D : Set (List ℕ × List ℕ) :=
    {p | p.1.length = m ∧ RawBandPath lo hi a p.1 ∧ IsFirstVisit b (pathEnd a p.1) p.2}
  let e : D → List ℕ := fun p => p.1.1 ++ p.1.2
  let W : List ℕ → ℝ≥0∞ := fun l =>
    if IsFirstVisit b a l ∧ HasBandPrefix lo hi a m l then
      ENNReal.ofReal (pathProb a l) * F l else 0
  let G : List ℕ × List ℕ → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (pathProb a p.1) * ENNReal.ofReal (pathProb (pathEnd a p.1) p.2) *
      F (p.1 ++ p.2)
  change (∑' l, W l) = ∑' r, ∑' r', if (r, r') ∈ D then G (r, r') else 0
  have he : Function.Injective e := by
    intro p q hpq
    have hpD := p.2
    have hqD := q.2
    change p.1.1.length = m ∧ RawBandPath lo hi a p.1.1 ∧ _ at hpD
    change q.1.1.length = m ∧ RawBandPath lo hi a q.1.1 ∧ _ at hqD
    change p.1.1 ++ p.1.2 = q.1.1 ++ q.1.2 at hpq
    have h := List.append_inj hpq (hpD.1.trans hqD.1.symm)
    exact Subtype.ext (Prod.ext h.1 h.2)
  have hW (p : D) : W (e p) = G p.1 := by
    have hpD := p.2
    change p.1.1.length = m ∧ RawBandPath lo hi a p.1.1 ∧
      IsFirstVisit b (pathEnd a p.1.1) p.1.2 at hpD
    have hfv := isFirstVisit_append_band hb p.1.1 p.1.2 hpD.2.1 hpD.2.2
    have hpre : HasBandPrefix lo hi a m (p.1.1 ++ p.1.2) :=
      ⟨p.1.1, p.1.2, rfl, hpD.1, hpD.2.1⟩
    simp only [W, e, hfv, hpre, and_self, ite_true, G, pathProb_append_end,
      ENNReal.ofReal_mul (pathProb_nonneg_hitRise a p.1.1)]
  have hsupp : Function.support W ⊆ Set.range e := by
    intro l hl
    change W l ≠ 0 at hl
    have hfv : IsFirstVisit b a l ∧ HasBandPrefix lo hi a m l := by
      by_contra hn
      exact hl (by simp [W, hn])
    obtain ⟨r, r', heq, hlen, hr⟩ := hfv.2
    have hfv' : IsFirstVisit b a (r ++ r') := by simpa [heq] using hfv.1
    have hr' := isFirstVisit_of_append_band hb r r' hr hfv'
    exact ⟨⟨(r, r'), ⟨hlen, hr, hr'⟩⟩, heq.symm⟩
  have hsum : (∑' p : D, W (e p)) = ∑' l, W l := Function.Injective.tsum_eq he hsupp
  calc
    (∑' l, W l) = ∑' p : D, W (e p) := hsum.symm
    _ = ∑' p : D, G p.1 := by apply tsum_congr; intro p; exact hW p
    _ = ∑' p : List ℕ × List ℕ, D.indicator G p := tsum_subtype D G
    _ = ∑' r, ∑' r', if (r, r') ∈ D then G (r, r') else 0 := by
      rw [ENNReal.tsum_prod (f := fun r r' => D.indicator G (r, r'))]
      apply tsum_congr
      intro r
      apply tsum_congr
      intro r'
      simp [Set.indicator]

open scoped Classical in
private lemma tsum_isFirstVisit_bandPrefix_eq (lo hi a b m : ℕ) (hb : hi < b) :
    ∑' l : List ℕ, (if IsFirstVisit b a l ∧ HasBandPrefix lo hi a m l then
        ENNReal.ofReal (pathProb a l) else 0) =
      ∑' r : List ℕ, if r.length = m ∧ RawBandPath lo hi a r then
        ENNReal.ofReal (pathProb a r) else 0 := by
  have h := tsum_isFirstVisit_bandPrefix lo hi a b m hb (fun _ => 1)
  simp only [mul_one] at h
  rw [h]
  apply tsum_congr
  intro r
  by_cases hr : r.length = m ∧ RawBandPath lo hi a r
  · have hend : pathEnd a r ≤ b := by
      have hmem := rawBandPath_mem r hr.2 (pathEnd a r) (by simp [pathEnd])
      exact (hmem.2.trans (Nat.le_of_lt hb))
    simp only [hr, true_and, ↓reduceIte]
    trans ENNReal.ofReal (pathProb a r) *
      ∑' r' : List ℕ, if IsFirstVisit b (pathEnd a r) r' then
        ENNReal.ofReal (pathProb (pathEnd a r) r') else 0
    · rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro r'
      by_cases hfv : IsFirstVisit b (pathEnd a r) r' <;> simp [hfv]
    · rw [tsum_isFirstVisit (pathEnd a r) b hend, mul_one]
  · simp only [hr, ite_false]
    calc
      (∑' r' : List ℕ, if r.length = m ∧ RawBandPath lo hi a r ∧
          IsFirstVisit b (pathEnd a r) r' then
            ENNReal.ofReal (pathProb a r) * ENNReal.ofReal (pathProb (pathEnd a r) r')
          else 0) = ∑' _r' : List ℕ, 0 := by
        apply tsum_congr
        intro r'
        split_ifs with hc
        · exact (hr ⟨hc.1, hc.2.1⟩).elim
        · rfl
      _ = 0 := tsum_zero

private lemma harmonic_le_eight {R e : ℕ} (hR : 1 ≤ R) (he : R ≤ 2 * e) :
    harmonic R ≤ 8 * harmonic e := by
  have hR0 : (0 : ℝ) ≤ R := by positivity
  calc
    harmonic R ≤ harmonic (2 * e) := by
      unfold harmonic
      gcongr
    _ ≤ 8 * harmonic e := by
      simp only [harmonic]
      push_cast
      have he0 : (0 : ℝ) ≤ e := by positivity
      nlinarith [sq_nonneg (e : ℝ), mul_nonneg he0 he0]

private lemma rawBand_le_pathProb {R r m : ℕ} (hR : 1 ≤ R) (hr : 1 ≤ r)
    (hrR : 2 * r ≤ R) (hexp : 2 * (m : ℝ) / r ^ 2 ≤ 1 / 2) (l : List ℕ)
    (hlen : l.length = m) (hraw : RawBandPath (R - r) (R + r) R l) :
    ENNReal.ofReal (1 / 8 * Real.exp (-1 / 2) * (1 / 3) ^ l.length) ≤
      ENNReal.ofReal (pathProb R l) := by
  subst m
  have hrRle : r ≤ R := by omega
  have hlo : 1 ≤ R - r := by omega
  have hle : ∀ i ∈ R :: l, r ≤ i := by
    intro i hi
    have hmem := rawBandPath_mem l hraw i hi
    omega
  have hmain := le_pathProb R r hr l (rawBandPath_chain hlo l hraw) hle
  have hend : R ≤ 2 * pathEnd R l := by
    have hmem := rawBandPath_mem l hraw (pathEnd R l) (by simp [pathEnd])
    omega
  have hharm : 0 < harmonic R := by
    simp only [harmonic]
    have : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
    positivity
  have hratio : 1 / 8 ≤ harmonic (pathEnd R l) / harmonic R := by
    apply (le_div_iff₀ hharm).2
    have h := harmonic_le_eight hR hend
    nlinarith
  have hexp' : Real.exp (-1 / 2) ≤ Real.exp (-(2 * l.length / r ^ 2)) := by
    apply Real.exp_le_exp.mpr
    linarith
  have hnonneg : 0 ≤ (1 / 3 : ℝ) ^ l.length := by positivity
  have hlow : 1 / 8 * Real.exp (-1 / 2) * (1 / 3) ^ l.length ≤
      harmonic (pathEnd R l) / harmonic R * Real.exp (-(2 * l.length / r ^ 2)) *
        (1 / 3) ^ l.length := by
    have h1 : 1 / 8 * Real.exp (-1 / 2) ≤
        harmonic (pathEnd R l) / harmonic R * Real.exp (-(2 * l.length / r ^ 2)) :=
      mul_le_mul hratio hexp' (Real.exp_pos _).le (by positivity)
    exact mul_le_mul_of_nonneg_right h1 hnonneg
  exact ENNReal.ofReal_le_ofReal (hlow.trans hmain)

private lemma band_exp_bound (R : ℕ) (hR : 2 ≤ R) :
    2 * ((R ^ 2 / 64 : ℕ) : ℝ) / (R / 2 : ℕ) ^ 2 ≤ 1 / 2 := by
  have hr : 1 ≤ R / 2 := by omega
  have h4 : R ≤ 4 * (R / 2) := by omega
  have hrpos : (0 : ℝ) < (R / 2 : ℕ) := by exact_mod_cast (by omega : 0 < R / 2)
  have h4R : (R : ℝ) ≤ 4 * (R / 2 : ℕ) := by exact_mod_cast h4
  have hs : (R : ℝ) ^ 2 / 16 ≤ (R / 2 : ℕ) ^ 2 := by
    have hp : 0 ≤ (4 * (R / 2 : ℕ) - R) * (4 * (R / 2 : ℕ) + R) :=
      mul_nonneg (by linarith) (by positivity)
    nlinarith
  have hm : ((R ^ 2 / 64 : ℕ) : ℝ) ≤ (R : ℝ) ^ 2 / 64 := by
    calc
      ((R ^ 2 / 64 : ℕ) : ℝ) ≤ ((R ^ 2 : ℕ) : ℝ) / 64 := Nat.cast_div_le
      _ = (R : ℝ) ^ 2 / 64 := by norm_cast
  apply (div_le_iff₀ (sq_pos_of_pos hrpos)).2
  nlinarith

private lemma rawSurvive_five_sixths (R : ℕ) (hR : 2 ≤ R) :
    5 / 6 ≤ rawSurvive (R - R / 2) (R + R / 2) (R ^ 2 / 64) R := by
  have hr : 1 ≤ R / 2 := by omega
  have hexp := band_exp_bound R hR
  have h := rawSurvive_lower R (R / 2) (by omega) (by omega) hr (R ^ 2 / 64) R
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at h
  have hleft : (5 / 6 : ℝ) ≤
      1 - (2 / 3 * ((R ^ 2 / 64 : ℕ) : ℝ)) / ((R / 2 : ℕ) : ℝ) ^ 2 := by
    have hid : (2 / 3 * ((R ^ 2 / 64 : ℕ) : ℝ)) / ((R / 2 : ℕ) : ℝ) ^ 2 =
        (1 / 3) * (2 * ((R ^ 2 / 64 : ℕ) : ℝ) / ((R / 2 : ℕ) : ℝ) ^ 2) := by ring
    rw [hid]
    linarith
  exact hleft.trans h

private def TreeLow (R s : ℕ) (T : IncrementTree) : Prop :=
  ∃ y ∈ T.vertexLabels s, y ≤ -(R : ℤ)

open scoped Classical in
private lemma tsum_treeLow (R s : ℕ) :
    ∑' T : IncrementTree, (if TreeLow R s T then T.weight else 0) =
      ENNReal.ofReal (2 / ((((s + R : ℕ) : ℝ) + 1) * (((s + R : ℕ) : ℝ) + 2))) := by
  have hcond (T : IncrementTree) : TreeLow R s T ↔ ¬T.AllPos ((s + R : ℕ) : ℤ) := by
    rw [show (((s + R : ℕ) : ℤ)) = (s : ℤ) + R by norm_num, AllPos, vertexLabels_add]
    change (∃ y ∈ T.vertexLabels s, y ≤ -(R : ℤ)) ↔
      ¬∀ y ∈ (T.vertexLabels s).map (· + (R : ℤ)), 0 < y
    constructor
    · rintro ⟨y, hy, hRy⟩ h
      have hpos := h (y + R) (Multiset.mem_map.mpr ⟨y, hy, rfl⟩)
      omega
    · intro hn
      simp only [not_forall, not_lt] at hn
      obtain ⟨y, hy, hny⟩ := hn
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hy
      exact ⟨z, hz, by omega⟩
  rw [← tsum_weight_not_allPos (s + R)]
  apply tsum_congr
  intro T
  by_cases h : TreeLow R s T
  · have hn : ¬T.AllPos ((s + R : ℕ) : ℤ) := (hcond T).1 h
    have hn' : ¬T.AllPos ((s : ℤ) + R) := by simpa using hn
    simp [h, hn']
  · have hp : T.AllPos ((s + R : ℕ) : ℤ) := not_not.mp (fun hn => h ((hcond T).2 hn))
    have hp' : T.AllPos ((s : ℤ) + R) := by simpa using hp
    simp [h, hp']

open scoped Classical in
private lemma one_div_ten_sq_le_treeLow {R s : ℕ} (hR : 1 ≤ R) (hs : s ≤ 2 * R) :
    ENNReal.ofReal (1 / (10 * (R : ℝ) ^ 2)) ≤
      ∑' T : IncrementTree, if TreeLow R s T then T.weight else 0 := by
  rw [tsum_treeLow]
  apply ENNReal.ofReal_le_ofReal
  have hRpos : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hspos : (0 : ℝ) ≤ s := by positivity
  have hsR : (s : ℝ) ≤ 2 * R := by exact_mod_cast hs
  have hA : (0 : ℝ) < 10 * (R : ℝ) ^ 2 := by positivity
  have hB : (0 : ℝ) < (((s + R : ℕ) : ℝ) + 1) * (((s + R : ℕ) : ℝ) + 2) := by
    positivity
  apply (div_le_div_iff₀ hA hB).2
  push_cast
  have hprod : 0 ≤ (2 * (R : ℝ) - s) * (2 * R + s) :=
    mul_nonneg (by linarith) (by positivity)
  have hmul : 0 ≤ (2 * (R : ℝ) - s) * R := mul_nonneg (by linarith) hRpos.le
  have hconst : 0 ≤ ((R : ℝ) - 1) * (11 * R + 2) :=
    mul_nonneg (by linarith) (by positivity)
  nlinarith [sq_nonneg (R : ℝ)]

private lemma tsum_fin_prod (n : ℕ) (f : Fin n → IncrementTree → ℝ≥0∞) :
    ∑' T : Fin n → IncrementTree, ∏ i, f i (T i) = ∏ i, ∑' U, f i U := by
  induction n with
  | zero =>
    rw [tsum_eq_single (fun i : Fin 0 => i.elim0)]
    · simp
    · intro T hT
      exfalso
      apply hT
      funext i
      exact i.elim0
  | succ n ih =>
    let e : (IncrementTree × (Fin n → IncrementTree)) ≃ (Fin (n + 1) → IncrementTree) :=
      Fin.consEquiv (fun _ : Fin (n + 1) => IncrementTree)
    rw [← e.tsum_eq, ENNReal.tsum_prod']
    have hval (p : IncrementTree × (Fin n → IncrementTree)) :
        (∏ i, f i ((e p) i)) = f 0 p.1 * ∏ i, f i.succ (p.2 i) := by
      rcases p with ⟨x, U⟩
      rw [show e (x, U) = Fin.cons x U from rfl, Fin.prod_univ_succ]
      rfl
    simp_rw [hval, ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_mul_right, ih, Fin.prod_univ_succ]

open scoped Classical in
private lemma ofReal_one_sub_le_tsum {α : Type*} (f : α → ℝ≥0∞) (P : α → Prop) (q : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (htotal : ∑' a, f a = 1)
    (hnone : (∑' a, if ¬P a then f a else 0) ≤ ENNReal.ofReal q) :
    ENNReal.ofReal (1 - q) ≤ ∑' a, if P a then f a else 0 := by
  have hsplit : (∑' a, if P a then f a else 0) + (∑' a, if ¬P a then f a else 0) = 1 := by
    rw [← ENNReal.tsum_add, ← htotal]
    apply tsum_congr
    intro a
    by_cases h : P a <;> simp [h]
  have hnone_top : (∑' a, if ¬P a then f a else 0) ≠ ⊤ := by
    apply ne_top_of_le_ne_top ENNReal.one_ne_top
    calc
      (∑' a, if ¬P a then f a else 0) ≤ ENNReal.ofReal q := hnone
      _ ≤ 1 := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq1
  apply ENNReal.le_of_add_le_add_right hnone_top
  rw [hsplit]
  calc
    ENNReal.ofReal (1 - q) + (∑' a, if ¬P a then f a else 0) ≤
        ENNReal.ofReal (1 - q) + ENNReal.ofReal q := add_le_add_right hnone _
    _ = 1 := by
      rw [← ENNReal.ofReal_add (by linarith), sub_add_cancel, ENNReal.ofReal_one]
      exact hq0

private def AnyLowPrefix (R : ℕ) {m : ℕ} (s : Fin m → ℕ) (k : ℕ)
    (T : Fin (m + k) → IncrementTree) : Prop :=
  ∃ i, TreeLow R (s i) (T (Fin.castAdd k i))

open scoped Classical in
private lemma tsum_none_anyLowPrefix (R : ℕ) {m : ℕ} (s : Fin m → ℕ) (k : ℕ) :
    ∑' T : Fin (m + k) → IncrementTree,
      (if ¬AnyLowPrefix R s k T then ∏ i, (T i).weight else 0) =
        ∏ i : Fin m, ∑' U : IncrementTree, if TreeLow R (s i) U then 0 else U.weight := by
  let e := Fin.appendEquiv m k (α := IncrementTree)
  rw [← e.tsum_eq, ENNReal.tsum_prod']
  have hval (U : Fin m → IncrementTree) (V : Fin k → IncrementTree) :
      (if ¬AnyLowPrefix R s k (e (U, V)) then ∏ i, ((e (U, V)) i).weight else 0) =
        if ¬(∃ i, TreeLow R (s i) (U i)) then
          (∏ i, (U i).weight) * (∏ i, (V i).weight) else 0 := by
    rw [Fin.prod_univ_add]
    simp [e, AnyLowPrefix, Fin.append_left, Fin.append_right]
  simp_rw [hval]
  have htotal (U : Fin m → IncrementTree) :
      (∑' V : Fin k → IncrementTree,
        if ¬(∃ i, TreeLow R (s i) (U i)) then
          (∏ i, (U i).weight) * (∏ i, (V i).weight) else 0) =
        if ¬(∃ i, TreeLow R (s i) (U i)) then ∏ i, (U i).weight else 0 := by
    by_cases h : ∃ i, TreeLow R (s i) (U i)
    · simp [h]
    · simp only [h, not_false_eq_true, ite_true]
      rw [ENNReal.tsum_mul_left, tsum_fin_prod k (fun _ U => U.weight)]
      simp [IncrementTree.tsum_weight]
  simp_rw [htotal]
  have hprod (U : Fin m → IncrementTree) :
      (if ¬(∃ i, TreeLow R (s i) (U i)) then ∏ i, (U i).weight else 0) =
        ∏ i, if TreeLow R (s i) (U i) then 0 else (U i).weight := by
    by_cases h : ∃ i, TreeLow R (s i) (U i)
    · obtain ⟨i, hi⟩ := h
      have h' : ∃ i, TreeLow R (s i) (U i) := ⟨i, hi⟩
      simp only [h', not_true_eq_false, ite_false]
      rw [Finset.prod_eq_zero (Finset.mem_univ i)]
      simp [hi]
    · have hi : ∀ i, ¬TreeLow R (s i) (U i) := fun i hlow => h ⟨i, hlow⟩
      simp [hi]
  simp_rw [hprod]
  exact tsum_fin_prod m (fun i U => if TreeLow R (s i) U then 0 else U.weight)

open scoped Classical in
private lemma tsum_not_treeLow_le {R s : ℕ} (hR : 1 ≤ R) (hs : s ≤ 2 * R) :
    (∑' T : IncrementTree, if TreeLow R s T then 0 else T.weight) ≤
      ENNReal.ofReal (1 - 1 / (10 * (R : ℝ) ^ 2)) := by
  have hgood := one_div_ten_sq_le_treeLow hR hs
  have hsplit : (∑' T : IncrementTree, if TreeLow R s T then T.weight else 0) +
      (∑' T : IncrementTree, if TreeLow R s T then 0 else T.weight) = 1 := by
    rw [← ENNReal.tsum_add, ← IncrementTree.tsum_weight]
    apply tsum_congr
    intro T
    by_cases h : TreeLow R s T <;> simp [h]
  have hp0 : (0 : ℝ) ≤ 1 / (10 * (R : ℝ) ^ 2) := by positivity
  have hp1 : 1 / (10 * (R : ℝ) ^ 2) ≤ 1 := by
    have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
    have hRpos : (0 : ℝ) < R := by linarith
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 10 * R ^ 2)).2
    nlinarith [sq_nonneg (R : ℝ)]
  apply ENNReal.le_of_add_le_add_right (a := ENNReal.ofReal (1 / (10 * (R : ℝ) ^ 2)))
    ENNReal.ofReal_ne_top
  calc
    (∑' T : IncrementTree, if TreeLow R s T then 0 else T.weight) +
        ENNReal.ofReal (1 / (10 * (R : ℝ) ^ 2)) ≤
      (∑' T : IncrementTree, if TreeLow R s T then 0 else T.weight) +
        ∑' T : IncrementTree, if TreeLow R s T then T.weight else 0 := add_le_add_right hgood _
    _ = 1 := by rw [add_comm, hsplit]
    _ = ENNReal.ofReal (1 - 1 / (10 * (R : ℝ) ^ 2)) +
        ENNReal.ofReal (1 / (10 * (R : ℝ) ^ 2)) := by
      rw [← ENNReal.ofReal_add (by linarith), sub_add_cancel, ENNReal.ofReal_one]
      exact hp0

open scoped Classical in
private lemma one_sub_pow_le_tsum_anyLowPrefix (R : ℕ) (hR : 1 ≤ R) {m : ℕ}
    (s : Fin m → ℕ) (hs : ∀ i, s i ≤ 2 * R) (k : ℕ) :
    ENNReal.ofReal (1 - (1 - 1 / (10 * (R : ℝ) ^ 2)) ^ m) ≤
      ∑' T : Fin (m + k) → IncrementTree,
        if AnyLowPrefix R s k T then ∏ i, (T i).weight else 0 := by
  have hp0 : (0 : ℝ) ≤ 1 / (10 * (R : ℝ) ^ 2) := by positivity
  have hp1 : 1 / (10 * (R : ℝ) ^ 2) ≤ 1 := by
    have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
    have hRpos : (0 : ℝ) < R := by linarith
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 10 * R ^ 2)).2
    nlinarith [sq_nonneg (R : ℝ)]
  have hq0 : 0 ≤ (1 - 1 / (10 * (R : ℝ) ^ 2)) ^ m := pow_nonneg (by linarith) m
  have hq1 : (1 - 1 / (10 * (R : ℝ) ^ 2)) ^ m ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  apply ofReal_one_sub_le_tsum (fun T : Fin (m + k) → IncrementTree => ∏ i, (T i).weight)
    (AnyLowPrefix R s k) _ hq0 hq1
  · rw [tsum_fin_prod]
    simp [IncrementTree.tsum_weight]
  · rw [tsum_none_anyLowPrefix]
    calc
      (∏ i : Fin m, ∑' U : IncrementTree, if TreeLow R (s i) U then 0 else U.weight) ≤
          ∏ _i : Fin m, ENNReal.ofReal (1 - 1 / (10 * (R : ℝ) ^ 2)) := by
        apply Finset.prod_le_prod
        intro i hi
        exact tsum_not_treeLow_le hR (hs i)
      _ = ENNReal.ofReal ((1 - 1 / (10 * (R : ℝ) ^ 2)) ^ m) := by
        rw [ENNReal.ofReal_pow (by linarith)]
        simp

private def AnyLowLE (R : ℕ) {m n : ℕ} (h : m ≤ n) (s : Fin m → ℕ)
    (T : Fin n → IncrementTree) : Prop :=
  ∃ i, TreeLow R (s i) (T (Fin.castLE h i))

open scoped Classical in
private lemma one_sub_pow_le_tsum_anyLowLE (R : ℕ) (hR : 1 ≤ R) {m n : ℕ}
    (h : m ≤ n) (s : Fin m → ℕ) (hs : ∀ i, s i ≤ 2 * R) :
    ENNReal.ofReal (1 - (1 - 1 / (10 * (R : ℝ) ^ 2)) ^ m) ≤
      ∑' T : Fin n → IncrementTree, if AnyLowLE R h s T then ∏ i, (T i).weight else 0 := by
  let hlen : m + (n - m) = n := Nat.add_sub_of_le h
  let E : (Fin (m + (n - m)) → IncrementTree) ≃ (Fin n → IncrementTree) :=
    Equiv.arrowCongr (finCongr hlen) (Equiv.refl _)
  rw [← E.tsum_eq]
  have hbase := one_sub_pow_le_tsum_anyLowPrefix R hR s hs (n - m)
  apply le_trans hbase
  apply ENNReal.tsum_le_tsum
  intro U
  have hcast (i : Fin m) :
      finCongr hlen.symm (Fin.castLE h i) = Fin.castAdd (n - m) i := by
    apply Fin.ext
    rfl
  have hevent : AnyLowLE R h s (E U) ↔ AnyLowPrefix R s (n - m) U := by
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨i, ?_⟩
      change TreeLow R (s i) (U (finCongr hlen.symm (Fin.castLE h i))) at hi
      rwa [hcast i] at hi
    · rintro ⟨i, hi⟩
      refine ⟨i, ?_⟩
      change TreeLow R (s i) (U (finCongr hlen.symm (Fin.castLE h i)))
      rwa [hcast i]
  by_cases hlow : AnyLowPrefix R s (n - m) U
  · have hle : AnyLowLE R h s (E U) := hevent.2 hlow
    simp only [hlow, hle, ite_true]
    exact (Equiv.prod_comp (finCongr hlen.symm) (fun i => (U i).weight)).ge
  · have hle : ¬AnyLowLE R h s (E U) := fun h' => hlow (hevent.1 h')
    simp [hlow, hle]

private lemma one_sub_mul_pow_le_one (x : ℝ) (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) (m : ℕ) :
    (1 - x) ^ m * (1 + m * x) ≤ 1 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hp : 0 ≤ (1 - x) ^ m := pow_nonneg (by linarith) m
    have hcoef : (1 - x) * (1 + (m + 1) * x) ≤ 1 + m * x := by
      have hx : 0 ≤ (m + 1 : ℝ) * x ^ 2 := by positivity
      nlinarith
    calc
      (1 - x) ^ (m + 1) * (1 + (m + 1 : ℕ) * x) =
          (1 - x) ^ m * ((1 - x) * (1 + (m + 1) * x)) := by push_cast; ring
      _ ≤ (1 - x) ^ m * (1 + m * x) := mul_le_mul_of_nonneg_left hcoef hp
      _ ≤ 1 := ih

private lemma one_div_three_thousand_le_one_sub_pow (R : ℕ) (hR : 16 ≤ R) :
    1 / 3000 ≤ 1 - (1 - 1 / (10 * (R : ℝ) ^ 2)) ^ (R ^ 2 / 64) := by
  have hm : 1 ≤ R ^ 2 / 64 := by
    have : 64 ≤ R ^ 2 := by nlinarith
    exact Nat.le_div_iff_mul_le (by norm_num) |>.2 (by nlinarith)
  have hdiv := Nat.div_add_mod (R ^ 2) 64
  have hmod := Nat.mod_lt (R ^ 2) (by norm_num : 0 < 64)
  have hnat : R ^ 2 ≤ 128 * (R ^ 2 / 64) := by omega
  have hnatR : (R : ℝ) ^ 2 ≤ 128 * (R ^ 2 / 64 : ℕ) := by exact_mod_cast hnat
  have hRpos : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have hp0 : 0 ≤ 1 / (10 * (R : ℝ) ^ 2) := by positivity
  have hp1 : 1 / (10 * (R : ℝ) ^ 2) ≤ 1 := by
    have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast (by omega : 1 ≤ R)
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 10 * R ^ 2)).2
    nlinarith [sq_nonneg (R : ℝ)]
  have hmx : 1 / 1280 ≤ (R ^ 2 / 64 : ℕ) * (1 / (10 * (R : ℝ) ^ 2)) := by
    rw [show (R ^ 2 / 64 : ℕ) * (1 / (10 * (R : ℝ) ^ 2)) =
      (R ^ 2 / 64 : ℕ) / (10 * (R : ℝ) ^ 2) by ring]
    apply (div_le_div_iff₀ (by norm_num) (by positivity : (0 : ℝ) < 10 * R ^ 2)).2
    nlinarith
  have hprod := one_sub_mul_pow_le_one (1 / (10 * (R : ℝ) ^ 2)) hp0 hp1 (R ^ 2 / 64)
  have hden : (0 : ℝ) < 1 + (R ^ 2 / 64 : ℕ) * (1 / (10 * (R : ℝ) ^ 2)) := by positivity
  have hq : (1 - 1 / (10 * (R : ℝ) ^ 2)) ^ (R ^ 2 / 64) ≤
      1 / (1 + (R ^ 2 / 64 : ℕ) * (1 / (10 * (R : ℝ) ^ 2))) :=
    (le_div_iff₀ hden).2 hprod
  have hinv : 1 / (1 + (R ^ 2 / 64 : ℕ) * (1 / (10 * (R : ℝ) ^ 2))) ≤ 1280 / 1281 := by
    apply (div_le_div_iff₀ hden (by norm_num)).2
    nlinarith
  linarith

private lemma one_div_three_thousand_le_tree_prob (R : ℕ) (hR1 : 1 ≤ R) (hR : R < 16) :
    1 / 3000 ≤ 1 / (10 * (R : ℝ) ^ 2) := by
  have hRpos : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have hRle : (R : ℝ) ≤ 15 := by exact_mod_cast (by omega : R ≤ 15)
  apply (div_le_div_iff₀ (by norm_num) (by positivity : (0 : ℝ) < 10 * R ^ 2)).2
  nlinarith [sq_nonneg (R : ℝ)]

private lemma existsLabelFrom_of_anyLowLE {R a m : ℕ} {p : List ℕ} (h : m ≤ p.length)
    (T : Fin p.length → IncrementTree)
    (hlow : AnyLowLE R h (fun i => (a :: p).getD i 0) T) :
    ExistsLabelFrom a (· ≤ -(R : ℤ)) (List.ofFn fun i => (T i, p.get i)) := by
  obtain ⟨i, y, hy, hRy⟩ := hlow
  have hi : i.1 < (List.ofFn fun i => (T i, p.get i)).length := by
    simpa using i.isLt.trans_le h
  refine ⟨i.1, hi, y, ?_, hRy⟩
  have hqmap : (List.ofFn fun i => (T i, p.get i)).map Prod.snd = p := by
    rw [List.map_ofFn]
    simp [Function.comp_def]
  rw [List.getElem_ofFn, hqmap]
  change y ∈ (T (Fin.castLE h i)).vertexLabels ((a :: p).getD i 0)
  exact hy

open scoped Classical in
private lemma one_div_three_thousand_le_inner {R : ℕ} (hR : 1 ≤ R) (p : List ℕ)
    (hp : IsFirstVisit (2 * R) R p)
    (hband : HasBandPrefix (R - R / 2) (R + R / 2) R (R ^ 2 / 64) p) :
    ENNReal.ofReal (1 / 3000) ≤
      ∑' T : Fin p.length → IncrementTree,
        if ExistsLabelFrom R (· ≤ -(R : ℤ)) (List.ofFn fun i => (T i, p.get i)) then
          ∏ i, (T i).weight else 0 := by
  by_cases hlarge : 16 ≤ R
  · obtain ⟨r, r', rfl, hlen, hraw⟩ := hband
    have hm : R ^ 2 / 64 ≤ (r ++ r').length := by simp [hlen]
    have hroots : ∀ i : Fin (R ^ 2 / 64),
        (R :: r ++ r').getD i 0 ≤ 2 * R := by
      intro i
      have hi : i.1 < (R :: r).length := by
        simp only [List.length_cons]
        have := i.isLt
        omega
      have hmem := rawBandPath_mem r hraw ((R :: r)[i.1]) (List.getElem_mem hi)
      have hget : (R :: r ++ r').getD i 0 = (R :: r)[i.1] := by
        have hiAll : i.1 < (R :: r ++ r').length := by simp; omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiAll]
        simp only [Option.getD_some]
        change ((R :: r) ++ r')[i.1] = (R :: r)[i.1]
        rw [List.getElem_append_left hi]
      rw [hget]
      omega
    have hbase := one_sub_pow_le_tsum_anyLowLE R hR hm
      (fun i => (R :: r ++ r').getD i 0) hroots
    have hconst := one_div_three_thousand_le_one_sub_pow R hlarge
    apply le_trans (ENNReal.ofReal_le_ofReal hconst) hbase |>.trans
    apply ENNReal.tsum_le_tsum
    intro T
    by_cases hlow : AnyLowLE R hm (fun i => (R :: r ++ r').getD i 0) T
    · have hex := existsLabelFrom_of_anyLowLE hm T hlow
      simp only [hlow, hex, ite_true]
      exact le_rfl
    · simp only [hlow, ite_false]
      exact zero_le
  · have hne : p ≠ [] := by
      intro hnil
      subst p
      simp only [IsFirstVisit] at hp
      omega
    have hm : 1 ≤ p.length := List.length_pos_iff.mpr hne
    have hbase := one_sub_pow_le_tsum_anyLowLE R hR hm (fun _ : Fin 1 => R)
      (fun _ => by omega)
    have hconst := one_div_three_thousand_le_tree_prob R hR (by omega)
    have hbase' : ENNReal.ofReal (1 / 3000) ≤
        ∑' T : Fin p.length → IncrementTree,
          if AnyLowLE R hm (fun _ : Fin 1 => R) T then ∏ i, (T i).weight else 0 := by
      apply le_trans (ENNReal.ofReal_le_ofReal hconst)
      simpa using hbase
    apply hbase'.trans
    apply ENNReal.tsum_le_tsum
    intro T
    by_cases hlow : AnyLowLE R hm (fun _ : Fin 1 => R) T
    · have hlow' := hlow
      have hroot : (fun i : Fin 1 => (R :: p).getD i 0) = (fun _ : Fin 1 => R) := by
        funext i
        simp
      rw [← hroot] at hlow'
      have hex := existsLabelFrom_of_anyLowLE hm T hlow'
      simp only [hlow, hex, ite_true]
      exact le_rfl
    · simp only [hlow, ite_false]
      exact zero_le

open scoped Classical in
private lemma band_pathProb_mass (R : ℕ) (hR : 2 ≤ R) :
    ENNReal.ofReal (5 / 6 * (1 / 8 * Real.exp (-1 / 2))) ≤
      ∑' p : List ℕ, if IsFirstVisit (2 * R) R p ∧
        HasBandPrefix (R - R / 2) (R + R / 2) R (R ^ 2 / 64) p then
          ENNReal.ofReal (pathProb R p) else 0 := by
  let B : ℝ := 1 / 8 * Real.exp (-1 / 2)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hpow : 0 ≤ (1 / 3 : ℝ) := by norm_num
  have hthird : (1 / 3 : ℝ≥0∞) = ENNReal.ofReal (1 / 3) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 3)]
    norm_num
  rw [tsum_isFirstVisit_bandPrefix_eq (R - R / 2) (R + R / 2) R (2 * R)
    (R ^ 2 / 64) (by omega)]
  calc
    ENNReal.ofReal (5 / 6 * (1 / 8 * Real.exp (-1 / 2))) =
        ENNReal.ofReal B * ENNReal.ofReal (5 / 6) := by
      rw [show 5 / 6 * (1 / 8 * Real.exp (-1 / 2)) = B * (5 / 6) by
        dsimp [B]; ring]
      rw [ENNReal.ofReal_mul hB]
    _ ≤ ENNReal.ofReal B * ENNReal.ofReal
        (rawSurvive (R - R / 2) (R + R / 2) (R ^ 2 / 64) R) := by
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (rawSurvive_five_sixths R hR)) _
    _ = ∑' r : List ℕ, ENNReal.ofReal B * rawBandWeight (R - R / 2) (R + R / 2) R
        (R ^ 2 / 64) r := by
      rw [ENNReal.tsum_mul_left, tsum_rawBandWeight (R - R / 2) (R + R / 2) (by omega)]
    _ ≤ ∑' r : List ℕ, if r.length = R ^ 2 / 64 ∧
        RawBandPath (R - R / 2) (R + R / 2) R r then ENNReal.ofReal (pathProb R r) else 0 := by
      apply ENNReal.tsum_le_tsum
      intro r
      by_cases hr : r.length = R ^ 2 / 64 ∧ RawBandPath (R - R / 2) (R + R / 2) R r
      · have hraw := rawBand_le_pathProb (by omega) (by omega) (by omega)
          (band_exp_bound R hR) r hr.1 hr.2
        rw [hr.1] at hraw
        dsimp [B] at hB hraw ⊢
        rw [ENNReal.ofReal_mul hB, ENNReal.ofReal_pow hpow] at hraw
        simpa only [rawBandWeight, hr, and_self, ite_true, hthird] using hraw
      · simp [rawBandWeight, hr]

open scoped Classical in
private lemma band_pathProb_mass_one :
    (∑' p : List ℕ, if IsFirstVisit (2 * 1) 1 p ∧
      HasBandPrefix (1 - 1 / 2) (1 + 1 / 2) 1 (1 ^ 2 / 64) p then
        ENNReal.ofReal (pathProb 1 p) else 0) = 1 := by
  have hpre (p : List ℕ) : HasBandPrefix (1 - 1 / 2) (1 + 1 / 2) 1 (1 ^ 2 / 64) p := by
    refine ⟨[], p, rfl, by norm_num, ?_⟩
    norm_num [RawBandPath]
  simp_rw [hpre, and_true]
  exact tsum_isFirstVisit 1 2 (by omega)

open scoped Classical in
private lemma oneBlock_good_lower (R : ℕ) (hR : 1 ≤ R) :
    ENNReal.ofReal (1 / 100000) ≤
      ∑' q : List (IncrementTree × ℕ),
        if IsDecVisit (2 * R) R q ∧ ExistsLabelFrom R (· ≤ -(R : ℤ)) q then
          decWeight R q else 0 := by
  let B : ℝ := 1 / 8 * Real.exp (-1 / 2)
  have hband : ENNReal.ofReal (5 / 6 * B) ≤
      ∑' p : List ℕ, if IsFirstVisit (2 * R) R p ∧
        HasBandPrefix (R - R / 2) (R + R / 2) R (R ^ 2 / 64) p then
          ENNReal.ofReal (pathProb R p) else 0 := by
    by_cases hR2 : 2 ≤ R
    · exact band_pathProb_mass R hR2
    · have hR1 : R = 1 := by omega
      subst R
      rw [band_pathProb_mass_one]
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      have hexp : Real.exp (-1 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      dsimp [B]
      norm_num
      linarith
  have hgood : ENNReal.ofReal (1 / 100000) ≤
      ENNReal.ofReal (1 / 3000) * ENNReal.ofReal (5 / 6 * B) := by
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 3000)]
    apply ENNReal.ofReal_le_ofReal
    have hexp : 1 / 2 ≤ Real.exp (-1 / 2) := by
      have h := Real.add_one_le_exp (-1 / 2)
      linarith
    dsimp [B]
    norm_num at *
    linarith
  apply hgood.trans
  apply (mul_le_mul_right hband _).trans
  change ENNReal.ofReal (1 / 3000) *
      (∑' p : List ℕ, if IsFirstVisit (2 * R) R p ∧
        HasBandPrefix (R - R / 2) (R + R / 2) R (R ^ 2 / 64) p then
          ENNReal.ofReal (pathProb R p) else 0) ≤ _
  have hrewrite :
      (∑' q : List (IncrementTree × ℕ),
        if IsDecVisit (2 * R) R q ∧ ExistsLabelFrom R (· ≤ -(R : ℤ)) q then
          decWeight R q else 0) =
        ∑' q : List (IncrementTree × ℕ), if IsDecVisit (2 * R) R q then
          decWeight R q * (if ExistsLabelFrom R (· ≤ -(R : ℤ)) q then 1 else 0) else 0 := by
    apply tsum_congr
    intro q
    by_cases hq : IsDecVisit (2 * R) R q
    · by_cases hex : ExistsLabelFrom R (· ≤ -(R : ℤ)) q <;> simp [hq, hex]
    · simp [hq]
  rw [hrewrite, tsum_decWeight_eq R (2 * R)
    (fun q => if ExistsLabelFrom R (· ≤ -(R : ℤ)) q then 1 else 0)]
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro p
  by_cases hp : IsFirstVisit (2 * R) R p
  · by_cases hbandp : HasBandPrefix (R - R / 2) (R + R / 2) R (R ^ 2 / 64) p
    · have hinner := one_div_three_thousand_le_inner hR p hp hbandp
      simp only [hp, hbandp, and_self, ite_true]
      have hsum : (∑' T : Fin p.length → IncrementTree,
          (∏ i, (T i).weight) * if ExistsLabelFrom R (· ≤ -(R : ℤ))
            (List.ofFn fun i => (T i, p.get i)) then 1 else 0) =
          ∑' T : Fin p.length → IncrementTree,
            if ExistsLabelFrom R (· ≤ -(R : ℤ)) (List.ofFn fun i => (T i, p.get i)) then
              ∏ i, (T i).weight else 0 := by
        apply tsum_congr
        intro T
        split_ifs <;> simp
      rw [hsum]
      simpa only [mul_comm] using mul_le_mul_right hinner (ENNReal.ofReal (pathProb R p))
    · simp [hp, hbandp]
  · simp [hp]

open scoped Classical in
private lemma oneBlock (R : ℕ) (hR : 1 ≤ R) :
    ∑' q : List (IncrementTree × ℕ),
      (if IsDecVisit (2 * R) R q ∧ ¬ExistsLabelFrom R (· ≤ -(R : ℤ)) q then
        decWeight R q else 0) ≤ ENNReal.ofReal (1 - 1 / 100000) := by
  let good : ℝ≥0∞ := ∑' q : List (IncrementTree × ℕ),
    if IsDecVisit (2 * R) R q ∧ ExistsLabelFrom R (· ≤ -(R : ℤ)) q then decWeight R q else 0
  let bad : ℝ≥0∞ := ∑' q : List (IncrementTree × ℕ),
    if IsDecVisit (2 * R) R q ∧ ¬ExistsLabelFrom R (· ≤ -(R : ℤ)) q then decWeight R q else 0
  have hsplit : good + bad = 1 := by
    dsimp [good, bad]
    rw [← ENNReal.tsum_add, ← tsum_isDecVisit R (2 * R) (by omega)]
    apply tsum_congr
    intro q
    by_cases hq : IsDecVisit (2 * R) R q
    · by_cases hex : ExistsLabelFrom R (· ≤ -(R : ℤ)) q <;> simp [hq, hex]
    · simp [hq]
  have hgood : ENNReal.ofReal (1 / 100000) ≤ good := oneBlock_good_lower R hR
  have hgood_top : good ≠ ⊤ := by
    apply ne_top_of_le_ne_top ENNReal.one_ne_top
    rw [← hsplit]
    exact le_add_right le_rfl
  change bad ≤ _
  apply ENNReal.le_of_add_le_add_right hgood_top
  calc
    bad + good = 1 := by rw [add_comm, hsplit]
    _ = ENNReal.ofReal (1 - 1 / 100000) + ENNReal.ofReal (1 / 100000) := by
      rw [← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 - 1 / 100000)]
      all_goals norm_num
    _ ≤ ENNReal.ofReal (1 - 1 / 100000) + good := add_le_add_right hgood _

private lemma getLast_map_of_isDecVisit {a b : ℕ} (hne : a ≠ b) (q : List (IncrementTree × ℕ))
    (hq : IsDecVisit b a q) : (q.map Prod.snd).getLast? = some b := by
  induction q generalizing a with
  | nil => simp [IsDecVisit, IsFirstVisit, hne] at hq
  | cons u q ih =>
    cases q with
    | nil =>
      simp only [IsDecVisit, List.map_cons, List.map_nil, IsFirstVisit] at hq
      simp [hq.2]
    | cons v q =>
      have hu : u.2 ≠ b := by simpa [IsDecVisit, IsFirstVisit] using hq.2.1
      have htail : IsDecVisit b u.2 (v :: q) := by
        simpa [IsDecVisit, IsFirstVisit] using And.intro hu hq.2.2
      simpa only [List.map_cons, List.getLast?_cons_cons] using ih hu htail

open scoped Classical in
private lemma tsum_noLabel_mono (d R b : ℕ) (hR : 1 ≤ R) (hRb : R ≤ b) :
    (∑' q : List (IncrementTree × ℕ),
      if IsDecVisit b 0 q ∧ ¬ExistsLabelFrom 0 (· ≤ -(d : ℤ)) q then decWeight 0 q else 0) ≤
    ∑' q : List (IncrementTree × ℕ),
      if IsDecVisit R 0 q ∧ ¬ExistsLabelFrom 0 (· ≤ -(d : ℤ)) q then decWeight 0 q else 0 := by
  have hrewrite := tsum_isDecVisit_append 0 R b (Nat.zero_le R) hRb
    (fun q => if ¬ExistsLabelFrom 0 (· ≤ -(d : ℤ)) q then 1 else 0)
  have hleft :
      (∑' q : List (IncrementTree × ℕ),
        if IsDecVisit b 0 q ∧ ¬ExistsLabelFrom 0 (· ≤ -(d : ℤ)) q then decWeight 0 q else 0) =
      ∑' q : List (IncrementTree × ℕ), if IsDecVisit b 0 q then
        decWeight 0 q * (if ¬ExistsLabelFrom 0 (· ≤ -(d : ℤ)) q then 1 else 0) else 0 := by
    apply tsum_congr
    intro q
    by_cases hq : IsDecVisit b 0 q
    · by_cases hex : ExistsLabelFrom 0 (· ≤ -(d : ℤ)) q <;> simp [hq, hex]
    · simp [hq]
  rw [hleft, hrewrite]
  apply ENNReal.tsum_le_tsum
  intro q
  by_cases hq : IsDecVisit R 0 q ∧ ¬ExistsLabelFrom 0 (· ≤ -(d : ℤ)) q
  · simp only [hq.1, hq.2, true_and]
    calc
      (∑' q' : List (IncrementTree × ℕ), if IsDecVisit b R q' then
          decWeight 0 q * decWeight R q' *
            (if ¬ExistsLabelFrom 0 (· ≤ -(d : ℤ)) (q ++ q') then 1 else 0) else 0) ≤
          ∑' q' : List (IncrementTree × ℕ), if IsDecVisit b R q' then
            decWeight 0 q * decWeight R q' else 0 := by
        apply ENNReal.tsum_le_tsum
        intro q'
        by_cases hq' : IsDecVisit b R q'
        · by_cases hex : ExistsLabelFrom 0 (· ≤ -(d : ℤ)) (q ++ q') <;>
            simp [hq', hex]
        · simp [hq']
      _ = decWeight 0 q * ∑' q' : List (IncrementTree × ℕ),
          if IsDecVisit b R q' then decWeight R q' else 0 := by
        rw [← ENNReal.tsum_mul_left]
        apply tsum_congr
        intro q'
        by_cases hq' : IsDecVisit b R q' <;> simp [hq']
      _ = decWeight 0 q := by rw [tsum_isDecVisit R b hRb, mul_one]
  · simp only [hq, ite_false]
    by_cases hA : IsDecVisit R 0 q
    · have hex : ExistsLabelFrom 0 (· ≤ -(d : ℤ)) q := not_not.mp (fun hn => hq ⟨hA, hn⟩)
      have hlast := getLast_map_of_isDecVisit (show 0 ≠ R by omega) q hA
      have happ (q' : List (IncrementTree × ℕ)) :
          ExistsLabelFrom 0 (· ≤ -(d : ℤ)) (q ++ q') :=
        (existsLabelFrom_append (· ≤ -(d : ℤ)) q q' hlast).2 (Or.inl hex)
      simp [hA, happ]
    · simp [hA]

private lemma succ_le_of_prob_ne_zero {a j : ℕ} (h : prob a j ≠ 0) : j ≤ a + 1 := by
  by_cases ha : a = 0
  · subst a
    by_cases hj : j = 1
    · omega
    · simp [prob, hj] at h
  · have hchain : a ≤ j + 1 ∧ j ≤ a + 1 := by
      by_contra hc
      apply h
      simp [prob, ha, hc]
    exact hchain.2

private lemma state_le_of_decWeight_ne_zero {b a : ℕ} (hab : a ≤ b) (q : List (IncrementTree × ℕ))
    (hq : IsDecVisit b a q) (hw : decWeight a q ≠ 0) (i : ℕ) (hi : i < q.length) :
    (a :: q.map Prod.snd).getD i 0 ≤ b := by
  induction q generalizing a i with
  | nil => simp at hi
  | cons u q ih =>
    rcases u with ⟨T, j⟩
    have hprob : prob a j ≠ 0 := by
      intro h
      apply hw
      simp [decWeight, h]
    have htail : decWeight j q ≠ 0 := by
      intro h
      apply hw
      simp [decWeight, h]
    have haj : j ≤ a + 1 := succ_le_of_prob_ne_zero hprob
    have hab' : a < b := by
      have : a ≠ b := by simpa [IsDecVisit, IsFirstVisit] using hq.1
      omega
    have hjb : j ≤ b := by omega
    cases i with
    | zero => simpa using hab
    | succ i =>
      have hi' : i < q.length := by simpa using hi
      have hq' : IsDecVisit b j q := by simpa [IsDecVisit, IsFirstVisit] using hq.2
      simpa using ih hjb hq' htail i hi'

private lemma decWeight_le_sum_of_existsLabel {b H : ℕ} (hb : 1 ≤ b) (hH : 2 * b ≤ H)
    (q : List (IncrementTree × ℕ)) (hq : IsDecVisit b 0 q)
    (hex : ExistsLabel ((H : ℤ) ≤ ·) q) :
    decWeight 0 q ≤ decWeight 0 q *
      (q.map fun u => if ∀ y ∈ u.1.vertexLabels 0, y < ((H - b : ℕ) : ℤ) then 0 else 1).sum := by
  by_cases hw : decWeight 0 q = 0
  · simp [hw]
  obtain ⟨i, hi, y, hy, hHy⟩ := hex
  have hs := state_le_of_decWeight_ne_zero (Nat.zero_le b) q hq hw i hi
  have hnot : ¬∀ z ∈ q[i].1.vertexLabels 0, z < ((H - b : ℕ) : ℤ) := by
    intro h
    have hy' := hy
    rw [show (((0 :: q.map Prod.snd).getD i 0 : ℕ) : ℤ) =
      0 + (((0 :: q.map Prod.snd).getD i 0 : ℕ) : ℤ) by simp, vertexLabels_add] at hy'
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hy'
    have hlt := h z hz
    have hcast : ((H - b : ℕ) : ℤ) = (H : ℤ) - b := by omega
    have hs' : (((0 :: q.map Prod.snd).getD i 0 : ℕ) : ℤ) ≤ b := by exact_mod_cast hs
    omega
  have hmem : (1 : ℝ≥0∞) ∈
      q.map (fun u => if ∀ y ∈ u.1.vertexLabels 0, y < ((H - b : ℕ) : ℤ) then 0 else 1) := by
    apply List.mem_map.mpr
    exact ⟨q[i], List.getElem_mem hi, by simp [hnot]⟩
  have hsum := List.le_sum_of_mem hmem
  simpa [mul_comm] using mul_le_mul_left hsum (decWeight 0 q)

private lemma not_existsLabelFrom_mono {a d R : ℕ} (hdR : d ≤ R) (q : List (IncrementTree × ℕ)) :
    ¬ExistsLabelFrom a (· ≤ -(d : ℤ)) q → ¬ExistsLabelFrom a (· ≤ -(R : ℤ)) q := by
  intro hn hex
  apply hn
  obtain ⟨i, hi, y, hy, hRy⟩ := hex
  exact ⟨i, hi, y, hy, hRy.trans (show -(R : ℤ) ≤ -(d : ℤ) by omega)⟩

open scoped Classical in
private lemma dyadic_noLabel_bound (d J : ℕ) (hd : 1 ≤ d) :
    (∑' q : List (IncrementTree × ℕ),
      if IsDecVisit (2 ^ J * d) 0 q ∧ ¬ExistsLabelFrom 0 (· ≤ -(d : ℤ)) q then
        decWeight 0 q else 0) ≤ ENNReal.ofReal ((1 - 1 / 100000) ^ J) := by
  induction J with
  | zero =>
    simp only [pow_zero, one_mul, ENNReal.ofReal_one]
    calc
      (∑' q : List (IncrementTree × ℕ),
        if IsDecVisit d 0 q ∧ ¬ExistsLabelFrom 0 (· ≤ -(d : ℤ)) q then decWeight 0 q else 0) ≤
          ∑' q : List (IncrementTree × ℕ), if IsDecVisit d 0 q then decWeight 0 q else 0 := by
        apply ENNReal.tsum_le_tsum
        intro q
        by_cases hq : IsDecVisit d 0 q
        · by_cases hex : ExistsLabelFrom 0 (· ≤ -(d : ℤ)) q <;> simp [hq, hex]
        · simp [hq]
      _ = 1 := tsum_isDecVisit 0 d (by omega)
  | succ J ih =>
    let R := 2 ^ J * d
    have hR : 1 ≤ R := by
      exact Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (by norm_num)) (by omega))
    have hdR : d ≤ R := by
      dsimp [R]
      calc d = 1 * d := by ring
        _ ≤ 2 ^ J * d := Nat.mul_le_mul_right d (Nat.one_le_pow _ _ (by norm_num))
    have hlevel : 2 ^ (J + 1) * d = 2 * R := by dsimp [R]; ring
    rw [hlevel]
    have hleft :
        (∑' q : List (IncrementTree × ℕ),
          if IsDecVisit (2 * R) 0 q ∧ ¬ExistsLabelFrom 0 (· ≤ -(d : ℤ)) q then
            decWeight 0 q else 0) =
          ∑' q : List (IncrementTree × ℕ), if IsDecVisit (2 * R) 0 q then
            decWeight 0 q * (if ¬ExistsLabelFrom 0 (· ≤ -(d : ℤ)) q then 1 else 0) else 0 := by
      apply tsum_congr
      intro q
      by_cases hq : IsDecVisit (2 * R) 0 q
      · by_cases hex : ExistsLabelFrom 0 (· ≤ -(d : ℤ)) q <;> simp [hq, hex]
      · simp [hq]
    rw [hleft, tsum_isDecVisit_append 0 R (2 * R) (by omega) (by omega)
      (fun q => if ¬ExistsLabelFrom 0 (· ≤ -(d : ℤ)) q then 1 else 0)]
    have htail : (∑' q' : List (IncrementTree × ℕ),
        if IsDecVisit (2 * R) R q' ∧ ¬ExistsLabelFrom R (· ≤ -(d : ℤ)) q' then
          decWeight R q' else 0) ≤ ENNReal.ofReal (1 - 1 / 100000) := by
      calc
        (∑' q' : List (IncrementTree × ℕ),
          if IsDecVisit (2 * R) R q' ∧ ¬ExistsLabelFrom R (· ≤ -(d : ℤ)) q' then
            decWeight R q' else 0) ≤
          ∑' q' : List (IncrementTree × ℕ),
            if IsDecVisit (2 * R) R q' ∧ ¬ExistsLabelFrom R (· ≤ -(R : ℤ)) q' then
              decWeight R q' else 0 := by
          apply ENNReal.tsum_le_tsum
          intro q'
          by_cases hn : ¬ExistsLabelFrom R (· ≤ -(d : ℤ)) q'
          · have hn' := not_existsLabelFrom_mono hdR q' hn
            simp [hn, hn']
          · simp only [hn, and_false, ite_false]
            exact (show (0 : ℝ≥0∞) ≤ _ from bot_le)
        _ ≤ _ := oneBlock R hR
    calc
      (∑' q : List (IncrementTree × ℕ), ∑' q' : List (IncrementTree × ℕ),
        if IsDecVisit R 0 q ∧ IsDecVisit (2 * R) R q' then
          decWeight 0 q * decWeight R q' *
            (if ¬ExistsLabelFrom 0 (· ≤ -(d : ℤ)) (q ++ q') then 1 else 0) else 0) ≤
        ∑' q : List (IncrementTree × ℕ),
          if IsDecVisit R 0 q ∧ ¬ExistsLabelFrom 0 (· ≤ -(d : ℤ)) q then
            decWeight 0 q * ENNReal.ofReal (1 - 1 / 100000) else 0 := by
        apply ENNReal.tsum_le_tsum
        intro q
        by_cases hq : IsDecVisit R 0 q ∧ ¬ExistsLabelFrom 0 (· ≤ -(d : ℤ)) q
        · simp only [hq.1, hq.2, true_and]
          calc
            (∑' q' : List (IncrementTree × ℕ), if IsDecVisit (2 * R) R q' then
                decWeight 0 q * decWeight R q' *
                  (if ¬ExistsLabelFrom 0 (· ≤ -(d : ℤ)) (q ++ q') then 1 else 0) else 0) =
                decWeight 0 q * ∑' q' : List (IncrementTree × ℕ),
                  if IsDecVisit (2 * R) R q' ∧ ¬ExistsLabelFrom R (· ≤ -(d : ℤ)) q' then
                    decWeight R q' else 0 := by
              trans ∑' q' : List (IncrementTree × ℕ), decWeight 0 q *
                (if IsDecVisit (2 * R) R q' ∧ ¬ExistsLabelFrom R (· ≤ -(d : ℤ)) q' then
                  decWeight R q' else 0)
              · apply tsum_congr
                intro q'
                have hlast := getLast_map_of_isDecVisit (show 0 ≠ R by omega) q hq.1
                have happ := existsLabelFrom_append (a := 0) (b := R) (· ≤ -(d : ℤ)) q q' hlast
                by_cases hq' : IsDecVisit (2 * R) R q'
                · by_cases hn : ¬ExistsLabelFrom R (· ≤ -(d : ℤ)) q'
                  · have hn0 : ¬ExistsLabelFrom 0 (· ≤ -(d : ℤ)) (q ++ q') := by
                      rw [happ]
                      exact fun h => h.elim hq.2 hn
                    simp [hq', hn, hn0]
                  · have hex : ExistsLabelFrom R (· ≤ -(d : ℤ)) q' := not_not.mp hn
                    have hex0 : ExistsLabelFrom 0 (· ≤ -(d : ℤ)) (q ++ q') :=
                      happ.mpr (Or.inr hex)
                    simp [hq', hn, hex0]
                · simp [hq']
              · exact ENNReal.tsum_mul_left
            _ ≤ _ := mul_le_mul_right htail _
        · simp only [hq, ite_false]
          by_cases hA : IsDecVisit R 0 q
          · have hex : ExistsLabelFrom 0 (· ≤ -(d : ℤ)) q := not_not.mp (fun hn => hq ⟨hA, hn⟩)
            have hlast := getLast_map_of_isDecVisit (show 0 ≠ R by omega) q hA
            have happ (q' : List (IncrementTree × ℕ)) :
                ExistsLabelFrom 0 (· ≤ -(d : ℤ)) (q ++ q') :=
              (existsLabelFrom_append (· ≤ -(d : ℤ)) q q' hlast).2 (Or.inl hex)
            simp [hA, happ]
          · simp [hA]
      _ = (∑' q : List (IncrementTree × ℕ),
          if IsDecVisit R 0 q ∧ ¬ExistsLabelFrom 0 (· ≤ -(d : ℤ)) q then decWeight 0 q else 0) *
            ENNReal.ofReal (1 - 1 / 100000) := by
        rw [← ENNReal.tsum_mul_right]
        apply tsum_congr
        intro q
        by_cases hq : IsDecVisit R 0 q ∧ ¬ExistsLabelFrom 0 (· ≤ -(d : ℤ)) q <;> simp [hq]
      _ ≤ ENNReal.ofReal ((1 - 1 / 100000) ^ J) * ENNReal.ofReal (1 - 1 / 100000) := by
        exact mul_le_mul_left (by simpa [R] using ih) _
      _ = ENNReal.ofReal ((1 - 1 / 100000) ^ (J + 1)) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← pow_succ]

private lemma dyadic_log_bounds (d b : ℕ) (hd : 1 ≤ d) (hdb : d ≤ b) :
    let J := (b / d).log2
    2 ^ J * d ≤ b ∧ b < 2 ^ (J + 1) * d := by
  dsimp
  have hn : b / d ≠ 0 := (Nat.div_pos hdb (by omega)).ne'
  constructor
  · exact (Nat.le_div_iff_mul_le (by omega)).1 ((Nat.le_log2 hn).1 le_rfl)
  · exact (Nat.div_lt_iff_lt_mul (by omega)).1 ((Nat.log2_lt hn).1 (Nat.lt_succ_self _))

private lemma geometric_le_rpow (d b : ℕ) (hd : 1 ≤ d) (hdb : d ≤ b) :
    (1 - 1 / 100000 : ℝ) ^ (b / d).log2 ≤
      (1 - 1 / 100000 : ℝ)⁻¹ *
        ((d : ℝ) / b) ^ (-Real.log (1 - 1 / 100000) / Real.log 2) := by
  let ρ : ℝ := 1 - 1 / 100000
  let J := (b / d).log2
  let β : ℝ := -Real.log ρ / Real.log 2
  have hρ0 : 0 < ρ := by dsimp [ρ]; norm_num
  have hρ1 : ρ < 1 := by dsimp [ρ]; norm_num
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogρ : Real.log ρ < 0 := Real.log_neg hρ0 hρ1
  have hβ : 0 < β := by exact div_pos (neg_pos.mpr hlogρ) hlog2
  have h2β : (2 : ℝ) ^ (-β) = ρ := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    have hid : Real.log 2 * (-β) = Real.log ρ := by
      dsimp [β]
      field_simp [ne_of_gt hlog2]
    rw [hid, Real.exp_log hρ0]
  have hb : 1 ≤ b := by omega
  have hx0 : 0 < (d : ℝ) / b := by
    apply div_pos
    · exact_mod_cast (by omega : 0 < d)
    · exact_mod_cast (by omega : 0 < b)
  obtain ⟨hleft, hright⟩ := dyadic_log_bounds d b hd hdb
  have hrightR : (b : ℝ) < 2 ^ (J + 1) * d := by exact_mod_cast hright
  have hbR : (0 : ℝ) < b := by positivity
  have hpowR : (0 : ℝ) < (2 : ℝ) ^ (J + 1) := by positivity
  have hrecip : 1 / (2 : ℝ) ^ (J + 1) < (d : ℝ) / b := by
    apply (div_lt_div_iff₀ hpowR hbR).2
    nlinarith
  have hinv : (2 : ℝ) ^ (-(J + 1 : ℕ) : ℝ) = 1 / (2 : ℝ) ^ (J + 1) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]
  have hbase : (2 : ℝ) ^ (-(J + 1 : ℕ) : ℝ) ≤ (d : ℝ) / b := by
    rw [hinv]
    exact hrecip.le
  have hid1 := Real.rpow_mul (show 0 ≤ (2 : ℝ) by norm_num) (-β) (J + 1)
  rw [show ((J : ℝ) + 1) = ((J + 1 : ℕ) : ℝ) by norm_cast,
    Real.rpow_natCast, h2β] at hid1
  have hid2 := Real.rpow_mul (show 0 ≤ (2 : ℝ) by norm_num)
    (-(J + 1 : ℕ) : ℝ) β
  have hid : ρ ^ (J + 1) = ((2 : ℝ) ^ (-(J + 1 : ℕ) : ℝ)) ^ β := by
    calc
      ρ ^ (J + 1) = (2 : ℝ) ^ ((-β) * ((J + 1 : ℕ) : ℝ)) := hid1.symm
      _ = (2 : ℝ) ^ ((-(J + 1 : ℕ) : ℝ) * β) := by congr 1; push_cast; ring
      _ = ((2 : ℝ) ^ (-(J + 1 : ℕ) : ℝ)) ^ β := hid2
  have hpow : ρ ^ (J + 1) ≤ ((d : ℝ) / b) ^ β := by
    rw [hid]
    exact Real.rpow_le_rpow (by positivity) hbase hβ.le
  change ρ ^ J ≤ ρ⁻¹ * ((d : ℝ) / b) ^ β
  calc
    ρ ^ J = ρ⁻¹ * ρ ^ (J + 1) := by rw [pow_succ]; field_simp [ne_of_gt hρ0]
    _ ≤ ρ⁻¹ * ((d : ℝ) / b) ^ β := mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr hρ0.le)

open scoped Classical in
/-- **Dyadic blocks.** The trees carried before the first visit of `b` reach `-d` except with a
probability at most a power of `d / b`. -/
theorem exists_tsum_not_existsLabel_le : ∃ β : ℝ, 0 < β ∧ ∃ C : ℝ, 0 < C ∧ ∀ d b : ℕ,
    1 ≤ d → d ≤ b →
    ∑' q : List (IncrementTree × ℕ),
      (if IsDecVisit b 0 q ∧ ¬ExistsLabel (· ≤ -(d : ℤ)) q then decWeight 0 q else 0) ≤
      ENNReal.ofReal (C * ((d : ℝ) / b) ^ β) := by
  let ρ : ℝ := 1 - 1 / 100000
  let β : ℝ := -Real.log ρ / Real.log 2
  have hρ0 : 0 < ρ := by dsimp [ρ]; norm_num
  have hρ1 : ρ < 1 := by dsimp [ρ]; norm_num
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogρ : Real.log ρ < 0 := Real.log_neg hρ0 hρ1
  have hβ : 0 < β := div_pos (neg_pos.mpr hlogρ) hlog2
  refine ⟨β, hβ, ρ⁻¹, inv_pos.mpr hρ0, ?_⟩
  intro d b hd hdb
  let J := (b / d).log2
  obtain ⟨hleft, hright⟩ := dyadic_log_bounds d b hd hdb
  have hR : 1 ≤ 2 ^ J * d :=
    Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (by norm_num)) (by omega))
  change (∑' q : List (IncrementTree × ℕ),
    if IsDecVisit b 0 q ∧ ¬ExistsLabelFrom 0 (· ≤ -(d : ℤ)) q then decWeight 0 q else 0) ≤ _
  calc
    (∑' q : List (IncrementTree × ℕ),
      if IsDecVisit b 0 q ∧ ¬ExistsLabelFrom 0 (· ≤ -(d : ℤ)) q then decWeight 0 q else 0) ≤
        ∑' q : List (IncrementTree × ℕ),
          if IsDecVisit (2 ^ J * d) 0 q ∧ ¬ExistsLabelFrom 0 (· ≤ -(d : ℤ)) q then
            decWeight 0 q else 0 := tsum_noLabel_mono d (2 ^ J * d) b hR hleft
    _ ≤ ENNReal.ofReal (ρ ^ J) := by simpa [ρ, J] using dyadic_noLabel_bound d J hd
    _ ≤ ENNReal.ofReal (ρ⁻¹ * ((d : ℝ) / b) ^ β) := by
      exact ENNReal.ofReal_le_ofReal (by simpa [ρ, β, J] using geometric_le_rpow d b hd hdb)

open scoped Classical in
/-- The trees carried before the first visit of `b` do not reach `H`, except with a probability of
order at most `(b / H) ^ 2`. -/
theorem exists_tsum_existsLabel_ge_le : ∃ C : ℝ, 0 < C ∧ ∀ b H : ℕ, 1 ≤ b → 2 * b ≤ H →
    ∑' q : List (IncrementTree × ℕ),
      (if IsDecVisit b 0 q ∧ ExistsLabel ((H : ℤ) ≤ ·) q then decWeight 0 q else 0) ≤
      ENNReal.ofReal (C * ((b : ℝ) / H) ^ 2) := by
  refine ⟨12, by norm_num, ?_⟩
  intro b H hb hH
  let φ : IncrementTree → ℝ≥0∞ := fun T =>
    if ∀ y ∈ T.vertexLabels 0, y < ((H - b : ℕ) : ℤ) then 0 else 1
  calc
    (∑' q : List (IncrementTree × ℕ),
        if IsDecVisit b 0 q ∧ ExistsLabel ((H : ℤ) ≤ ·) q then decWeight 0 q else 0) ≤
        ∑' q : List (IncrementTree × ℕ),
          if IsDecVisit b 0 q then decWeight 0 q * (q.map fun u => φ u.1).sum else 0 := by
      apply ENNReal.tsum_le_tsum
      intro q
      by_cases hq : IsDecVisit b 0 q
      · by_cases hex : ExistsLabel ((H : ℤ) ≤ ·) q
        · simpa [hq, hex, φ] using decWeight_le_sum_of_existsLabel hb hH q hq hex
        · simp [hq, hex]
      · simp [hq]
    _ ≤ ENNReal.ofReal (3 / 2 * ((b : ℝ) ^ 2 - (0 : ℕ) ^ 2)) * ∑' T, T.weight * φ T :=
      tsum_isDecVisit_sum_le 0 b (Nat.zero_le b) φ
    _ = ENNReal.ofReal (3 / 2 * ((b : ℝ) ^ 2 - (0 : ℕ) ^ 2)) *
        ENNReal.ofReal (2 / ((((H - b : ℕ) : ℝ) + 1) * (((H - b : ℕ) : ℝ) + 2))) := by
      congr 1
      simpa only [φ, mul_ite, mul_zero, mul_one, Nat.cast_add, Nat.cast_one] using
        tsum_weight_not_lt (H - b)
    _ ≤ ENNReal.ofReal (12 * ((b : ℝ) / H) ^ 2) := by
      have hfac : 0 ≤ 3 / 2 * ((b : ℝ) ^ 2 - (0 : ℕ) ^ 2) := by norm_num
      rw [← ENNReal.ofReal_mul hfac]
      apply ENNReal.ofReal_le_ofReal
      have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb
      have hHR : 2 * (b : ℝ) ≤ H := by exact_mod_cast hH
      have hHb : b ≤ H := by omega
      have hDcast : ((H - b : ℕ) : ℝ) = (H : ℝ) - b := by exact Nat.cast_sub hHb
      have hDhalf : (H : ℝ) / 2 ≤ ((H - b : ℕ) : ℝ) := by rw [hDcast]; linarith
      have hDone : (1 : ℝ) ≤ ((H - b : ℕ) : ℝ) := by
        have : 1 ≤ H - b := by omega
        exact_mod_cast this
      have hHpos : (0 : ℝ) < H := by linarith
      have hdenpos : (0 : ℝ) < (((H - b : ℕ) : ℝ) + 1) * (((H - b : ℕ) : ℝ) + 2) := by
        positivity
      simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        sub_zero]
      field_simp
      have hfactor : 3 * (H : ℝ) ^ 2 ≤
          12 * ((((H - b : ℕ) : ℝ) + 1) * (((H - b : ℕ) : ℝ) + 2)) := by
        nlinarith [sq_nonneg ((H - b : ℕ) : ℝ), sq_nonneg (H : ℝ)]
      nlinarith [mul_le_mul_of_nonneg_left hfactor (sq_nonneg (b : ℝ))]

end SpineChain

namespace IncrementTree

open SpineChain

/-- The list of labels visits a label at most `0`, then a label at least `H` before any label at
most `-d`. -/
def RiseAfterHit (H d : ℕ) (L : List ℤ) : Prop :=
  ∃ i j, i < j ∧ j < L.length ∧ L.getD i 0 ≤ 0 ∧ (H : ℤ) ≤ L.getD j 0 ∧
    ∀ k ≤ j, -(d : ℤ) < L.getD k 0

private def DecContour (a : ℕ) : List (IncrementTree × ℕ) → List ℤ
  | [] => []
  | (T, j) :: q => T.contourLabels a ++ DecContour j q

private def DecState (a : ℕ) (q : List (IncrementTree × ℕ)) : ℕ :=
  (a :: q.map Prod.snd).getLast (by simp)

private lemma decContour_append (a : ℕ) (q q' : List (IncrementTree × ℕ)) :
    DecContour a (q ++ q') = DecContour a q ++ DecContour (DecState a q) q' := by
  induction q generalizing a with
  | nil => simp [DecContour, DecState]
  | cons u q ih =>
    simp only [List.cons_append, DecContour]
    rw [ih]
    simp only [List.append_assoc]
    congr 2

private lemma decState_ascent (l : List SpineStep) (x : ℤ) (R : IncrementTree)
    (h : IsFirstHit l x) : DecState 0 (ascent l x R) = x.toNat := by
  cases l with
  | nil => simp only [IsFirstHit] at h; subst x; rfl
  | cons a l => simp [ascent, DecState]

private lemma decContour_isPrefix (a : ℕ) (q q' : List (IncrementTree × ℕ)) :
    DecContour a q <+: DecContour a (q ++ q') := by
  induction q generalizing a with
  | nil => simp [DecContour]
  | cons u q ih =>
    simp only [List.cons_append, DecContour]
    obtain ⟨t, ht⟩ := ih u.2
    exact ⟨t, by rw [List.append_assoc, ht]⟩

private lemma upTo_isPrefix (b : ℕ) (q : List (IncrementTree × ℕ)) : upTo b q <+: q := by
  induction q with
  | nil => exact ⟨[], rfl⟩
  | cons u q ih =>
    rcases u with ⟨T, j⟩
    by_cases h : j = b
    · subst j
      exact ⟨q, by simp [upTo]⟩
    · obtain ⟨t, ht⟩ := ih
      exact ⟨t, by simp [upTo, h, ht]⟩

private lemma IsFirstHit.nonneg {l : List SpineStep} {x : ℤ} (h : IsFirstHit l x) : 0 ≤ x := by
  cases l with
  | nil => simp only [IsFirstHit] at h; omega
  | cons a l => exact h.1.le

private lemma decContour_ascent (l : List SpineStep) (R : IncrementTree) (x : ℤ)
    (h : IsFirstHit l x) :
    R.contourLabels 0 ++ unexploredLabels l x =
      DecContour 0 (ascent l x R) ++ (headAfter l R).contourLabels x := by
  induction l generalizing x R with
  | nil =>
    simp only [IsFirstHit] at h
    subst x
    simp [unexploredLabels, DecContour, ascent, headAfter]
  | cons a l ih =>
    have hx : 0 < x := h.1
    have htail : IsFirstHit l (x + a.incr) := h.2.2
    have hnonneg : 0 ≤ x + a.incr := htail.nonneg
    rw [unexploredLabels, ← List.append_assoc, ih R (x + a.incr) htail,
      show ascent (a :: l) x R = ascent l (x + a.incr) R ++ [(headAfter l R, x.toNat)] from rfl,
      decContour_append, decState_ascent l (x + a.incr) R htail]
    simp only [DecContour, List.append_nil, List.append_assoc]
    simp [headAfter, Int.toNat_of_nonneg hnonneg]

private lemma mem_decContour_iff (P : ℤ → Prop) (a : ℕ) (q : List (IncrementTree × ℕ)) :
    (∃ y ∈ DecContour a q, P y) ↔ ExistsLabelFrom a P q := by
  induction q generalizing a with
  | nil => simp [DecContour, ExistsLabelFrom]
  | cons u q ih =>
    simp only [DecContour, List.mem_append, mem_contourLabels_iff, ih,
      SpineChain.existsLabelFrom_cons, or_and_right, exists_or]

private lemma getD_append_left_hitRise (A B : List ℤ) (i : ℕ) (hi : i < A.length) :
    (A ++ B).getD i 0 = A.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private lemma getD_append_right_hitRise (A B : List ℤ) (i : ℕ) (hi : A.length ≤ i) :
    (A ++ B).getD i 0 = B.getD (i - A.length) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

private lemma getD_of_prefix {A B : List ℤ} (h : A <+: B) (i : ℕ) (hi : i < A.length) :
    B.getD i 0 = A.getD i 0 := by
  have hiB : i < B.length := hi.trans_le h.length_le
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiB,
    List.getElem?_eq_getElem hi, Option.getD_some, h.getElem hi]

private lemma getD_mem_hitRise (A : List ℤ) (i : ℕ) (hi : i < A.length) : A.getD i 0 ∈ A := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

private lemma mem_prefix_of_no_low {A B : List ℤ} (hpre : A <+: B) {d j k : ℕ}
    (hk : k < A.length) (hlow : A.getD k 0 ≤ -(d : ℤ))
    (hno : ∀ t ≤ j, -(d : ℤ) < B.getD t 0) : B.getD j 0 ∈ A := by
  have hjk : j < k := by
    by_contra hn
    have hgt := hno k (by omega)
    have heq := getD_of_prefix hpre k hk
    rw [heq] at hgt
    omega
  have hjA : j < A.length := by omega
  rw [getD_of_prefix hpre j hjA]
  exact getD_mem_hitRise A j hjA

open scoped Classical in
private lemma not_low_or_high_upTo (l : List SpineStep) (R : IncrementTree) (x : ℤ)
    (H d b : ℕ) (hhit : IsFirstHit l x)
    (hrise : RiseAfterHit H d ((assemble l R).contourLabels x)) :
    ¬ExistsLabelFrom 0 (· ≤ -(d : ℤ)) (upTo b (ascent l x R)) ∨
      ExistsLabelFrom 0 ((H : ℤ) ≤ ·) (upTo b (ascent l x R)) := by
  let E := exploredLabels l x
  let B := R.contourLabels 0 ++ unexploredLabels l x
  let C := DecContour 0 (ascent l x R)
  let A := DecContour 0 (upTo b (ascent l x R))
  have hL : (assemble l R).contourLabels x = E ++ B := by
    rw [contourLabels_assemble, hhit.add_sum_eq_zero]
  have hBC : B = C ++ (headAfter l R).contourLabels x := decContour_ascent l R x hhit
  have hAC : A <+: C := by
    obtain ⟨t, ht⟩ := upTo_isPrefix b (ascent l x R)
    have h := decContour_isPrefix 0 (upTo b (ascent l x R)) t
    rw [ht] at h
    exact h
  have hAB : A <+: B := hAC.trans ⟨(headAfter l R).contourLabels x, hBC.symm⟩
  obtain ⟨i, j, hij, hjlen, hi0, hjH, hno⟩ := hrise
  have hzero : ((assemble l R).contourLabels x).getD E.length 0 = 0 := by
    rw [hL, getD_append_right_hitRise E B E.length le_rfl]
    simp only [Nat.sub_self]
    have hlen : 0 < (R.contourLabels 0).length := by
      cases R <;> simp [contourLabels]
    dsimp [B]
    rw [getD_append_left_hitRise (R.contourLabels 0) _ 0 hlen]
    cases R <;> simp [contourLabels]
  have hpos (k : ℕ) (hk : k < E.length) : 0 < ((assemble l R).contourLabels x).getD k 0 := by
    rw [hL, getD_append_left_hitRise E B k hk]
    exact hhit.pos_of_mem_exploredLabels _ (getD_mem_hitRise E k hk)
  have hni : E.length ≤ i := by
    by_contra hn
    have hp := hpos i (by omega)
    omega
  have hnj : E.length ≤ j := hni.trans hij.le
  have hnoB : ∀ k ≤ j - E.length, -(d : ℤ) < B.getD k 0 := by
    intro k hk
    have hf := hno (E.length + k) (by omega)
    rw [hL, getD_append_right_hitRise E B (E.length + k) (by omega)] at hf
    simpa using hf
  have hhighB : (H : ℤ) ≤ B.getD (j - E.length) 0 := by
    have hh := hjH
    rw [hL, getD_append_right_hitRise E B j hnj] at hh
    exact hh
  by_cases hn : ¬ExistsLabelFrom 0 (· ≤ -(d : ℤ)) (upTo b (ascent l x R))
  · exact Or.inl hn
  · have hex : ExistsLabelFrom 0 (· ≤ -(d : ℤ)) (upTo b (ascent l x R)) := not_not.mp hn
    obtain ⟨y, hy, hRy⟩ := (mem_decContour_iff (· ≤ -(d : ℤ)) 0 _).2 hex
    obtain ⟨k, hk, hkval⟩ := List.getElem_of_mem hy
    have hlow : A.getD k 0 ≤ -(d : ℤ) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
      simpa [hkval] using hRy
    have hmem := mem_prefix_of_no_low hAB hk hlow hnoB
    exact Or.inr ((mem_decContour_iff ((H : ℤ) ≤ ·) 0 _).1
      ⟨B.getD (j - E.length) 0, hmem, hhighB⟩)

private lemma sqrt_dH_properties (d H : ℕ) (hd : 1 ≤ d) (hdH : d ≤ H) :
    let b := (d * H).sqrt
    1 ≤ b ∧ d ≤ b ∧ b ≤ H ∧ (4 * d ≤ H → 2 * b ≤ H) ∧ d * H ≤ 4 * b * b := by
  let b := (d * H).sqrt
  have hb1 : 1 ≤ b := Nat.le_sqrt.2 (by nlinarith)
  have hdb : d ≤ b := Nat.le_sqrt.2 (by nlinarith)
  have hb2 : b * b ≤ d * H := Nat.sqrt_le (d * H)
  have hbH : b ≤ H := by
    apply (sq_le_sq₀ (Nat.zero_le b) (Nat.zero_le H)).1
    nlinarith
  have h2b : 4 * d ≤ H → 2 * b ≤ H := by
    intro h4
    apply (sq_le_sq₀ (Nat.zero_le (2 * b)) (Nat.zero_le H)).1
    nlinarith
  have hnext : d * H < (b + 1) * (b + 1) := (Nat.sqrt_lt).1 (Nat.lt_succ_self b)
  refine ⟨hb1, hdb, hbH, h2b, ?_⟩
  nlinarith

open scoped Classical in
private lemma tsum_rise_le_firstHit (x H d b : ℕ) (hb : 1 ≤ b) (hbx : b ≤ x) :
    (∑' T : IncrementTree, if RiseAfterHit H d (T.contourLabels x) then T.weight else 0) ≤
      ENNReal.ofReal (2 / ((x + 1) * (x + 2))) *
        ((∑' q : List (IncrementTree × ℕ),
          if IsDecVisit b 0 q ∧ ¬ExistsLabel (· ≤ -(d : ℤ)) q then decWeight 0 q else 0) +
        ∑' q : List (IncrementTree × ℕ),
          if IsDecVisit b 0 q ∧ ExistsLabel ((H : ℤ) ≤ ·) q then decWeight 0 q else 0) := by
  let F : List (IncrementTree × ℕ) → ℝ≥0∞ := fun q =>
    (if ¬ExistsLabel (· ≤ -(d : ℤ)) q then 1 else 0) +
      if ExistsLabel ((H : ℤ) ≤ ·) q then 1 else 0
  have hnotAll {T : IncrementTree} (hr : RiseAfterHit H d (T.contourLabels x)) :
      ¬T.AllPos x := by
    intro hpos
    obtain ⟨i, j, hij, hjlen, hi0, hjH, hno⟩ := hr
    have hmem := getD_mem_hitRise (T.contourLabels x) i (by omega)
    have hp := hpos _ ((mem_contourLabels_iff T x _).1 hmem)
    omega
  have hpoint (q : List SpineStep × IncrementTree) (hq : IsFirstHit q.1 x) :
      (if RiseAfterHit H d ((assemble q.1 q.2).contourLabels x) then 1 else 0) ≤
        F (upTo b (ascent q.1 x q.2)) := by
    by_cases hr : RiseAfterHit H d ((assemble q.1 q.2).contourLabels x)
    · rcases not_low_or_high_upTo q.1 q.2 x H d b hq hr with hn | hh
      · have hn' : ¬ExistsLabel (· ≤ -(d : ℤ)) (upTo b (ascent q.1 x q.2)) := hn
        simp [hr, F, hn']
      · have hh' : ExistsLabel ((H : ℤ) ≤ ·) (upTo b (ascent q.1 x q.2)) := hh
        simp [hr, F, hh']
    · simp [hr]
  calc
    (∑' T : IncrementTree, if RiseAfterHit H d (T.contourLabels x) then T.weight else 0) =
        ∑' T : IncrementTree, if T.AllPos x then 0 else
          T.weight * (if RiseAfterHit H d (T.contourLabels x) then 1 else 0) := by
      apply tsum_congr
      intro T
      by_cases hpos : T.AllPos x
      · by_cases hr : RiseAfterHit H d (T.contourLabels x)
        · exact (hnotAll hr hpos).elim
        · simp [hpos, hr]
      · by_cases hr : RiseAfterHit H d (T.contourLabels x) <;> simp [hpos, hr]
    _ = ∑' q : List SpineStep × IncrementTree, if IsFirstHit q.1 x then
        (q.1.map fun a => 3⁻¹ * (a.before.weight * a.after.weight)).prod * q.2.weight *
          (if RiseAfterHit H d ((assemble q.1 q.2).contourLabels x) then 1 else 0) else 0 :=
      tsum_not_allPos_eq x _
    _ ≤ ∑' q : List SpineStep × IncrementTree, if IsFirstHit q.1 x then
        (q.1.map fun a => 3⁻¹ * (a.before.weight * a.after.weight)).prod * q.2.weight *
          F (upTo b (ascent q.1 x q.2)) else 0 := by
      apply ENNReal.tsum_le_tsum
      intro q
      by_cases hq : IsFirstHit q.1 x
      · simp only [hq, ite_true]
        exact mul_le_mul_right (hpoint q hq) _
      · simp [hq]
    _ = ENNReal.ofReal (2 / ((x + 1) * (x + 2))) *
        ∑' q : List (IncrementTree × ℕ), if IsDecVisit b 0 q then decWeight 0 q * F q else 0 :=
      tsum_isFirstHit_upTo_ascent x b hb hbx F
    _ ≤ _ := by
      rw [← ENNReal.tsum_add]
      apply le_of_eq
      congr 1
      apply tsum_congr
      intro q
      by_cases hq : IsDecVisit b 0 q
      · by_cases hn : ¬ExistsLabel (· ≤ -(d : ℤ)) q
        · by_cases hh : ExistsLabel ((H : ℤ) ≤ ·) q <;> simp [F, hq, hn, hh, mul_add]
        · have hex : ExistsLabel (· ≤ -(d : ℤ)) q := not_not.mp hn
          by_cases hh : ExistsLabel ((H : ℤ) ≤ ·) q <;> simp [F, hq, hex, hh]
      · simp [hq]

private lemma weight_factor_le (x : ℕ) (hx : 1 ≤ x) :
    2 / (((x : ℝ) + 1) * (x + 2)) ≤ 2 / (x : ℝ) ^ 2 := by
  have hxR : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hx0 : (0 : ℝ) < x := by linarith
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith

private lemma d_div_sqrt_le (d H : ℕ) (hd : 1 ≤ d) (hdH : d ≤ H) :
    (d : ℝ) / (d * H).sqrt ≤ 2 * √((d : ℝ) / H) := by
  let b := (d * H).sqrt
  obtain ⟨hb1, hdb, hbH, h2b, h4b⟩ := sqrt_dH_properties d H hd hdH
  have hbR : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hHR : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
  have h4bR : (d : ℝ) * H ≤ 4 * b * b := by exact_mod_cast h4b
  have hs : ((d : ℝ) / b) ^ 2 ≤ 4 * ((d : ℝ) / H) := by
    field_simp [ne_of_gt hbR, ne_of_gt hHR]
    nlinarith
  have h := Real.le_sqrt_of_sq_le hs
  change (d : ℝ) / b ≤ _
  calc
    (d : ℝ) / b ≤ √(4 * ((d : ℝ) / H)) := h
    _ = 2 * √((d : ℝ) / H) := by
      rw [show 4 * ((d : ℝ) / H) = 2 ^ 2 * ((d : ℝ) / H) by ring,
        Real.sqrt_mul (sq_nonneg (2 : ℝ)), Real.sqrt_sq_eq_abs]
      norm_num

private lemma sqrt_div_H_sq_le (d H : ℕ) (hd : 1 ≤ d) (hdH : d ≤ H) :
    ((d * H).sqrt : ℝ) / H ≤ √((d : ℝ) / H) := by
  let b := (d * H).sqrt
  obtain ⟨hb1, hdb, hbH, h2b, h4b⟩ := sqrt_dH_properties d H hd hdH
  have hHR : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
  have hb2 : (b : ℝ) * b ≤ d * H := by exact_mod_cast Nat.sqrt_le (d * H)
  have hs : ((b : ℝ) / H) ^ 2 ≤ (d : ℝ) / H := by
    field_simp [ne_of_gt hHR]
    nlinarith
  have h := Real.le_sqrt_of_sq_le hs
  calc
    (b : ℝ) / H ≤ √((d : ℝ) / H) := h

private lemma sqrt_div_H_sq_le_ratio (d H : ℕ) (hd : 1 ≤ d) (hdH : d ≤ H) :
    (((d * H).sqrt : ℝ) / H) ^ 2 ≤ (d : ℝ) / H := by
  let b := (d * H).sqrt
  have hHR : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
  have hb2 : (b : ℝ) * b ≤ d * H := by exact_mod_cast Nat.sqrt_le (d * H)
  field_simp [ne_of_gt hHR]
  nlinarith

private lemma riseAfterHit_not_allPos {x H d : ℕ} {T : IncrementTree}
    (hr : RiseAfterHit H d (T.contourLabels x)) : ¬T.AllPos x := by
  intro hpos
  obtain ⟨i, j, hij, hjlen, hi0, hjH, hno⟩ := hr
  have hmem := getD_mem_hitRise (T.contourLabels x) i (by omega)
  have hp := hpos _ ((mem_contourLabels_iff T x _).1 hmem)
  omega

open scoped Classical in
/-- **Rise after a first hit**, for free trees with root label `x`: the labels reach `0`, then rise
to `H` before they reach `-d`, with weight at most `C / x ^ 2 * (d / H) ^ β`. -/
theorem exists_tsum_riseAfterHit_le : ∃ β : ℝ, 0 < β ∧ ∃ C : ℝ, 0 < C ∧ ∀ x H d : ℕ,
    1 ≤ d → d ≤ H → H ≤ x →
    ∑' T : IncrementTree, (if RiseAfterHit H d (T.contourLabels x) then T.weight else 0) ≤
      ENNReal.ofReal (C / x ^ 2 * ((d : ℝ) / H) ^ β) := by
  obtain ⟨β1, hβ1, C1, hC1, h1⟩ := SpineChain.exists_tsum_not_existsLabel_le
  obtain ⟨C2, hC2, h2⟩ := SpineChain.exists_tsum_existsLabel_ge_le
  let β := min (β1 / 2) 1
  let K := C1 * (2 : ℝ) ^ β1 + C2 + 1
  let C := 2 * K * (4 : ℝ) ^ β
  have hβ : 0 < β := lt_min (half_pos hβ1) zero_lt_one
  have hK : 0 < K := by dsimp [K]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨β, hβ, C, hC, ?_⟩
  intro x H d hd hdH hHx
  let r : ℝ := (d : ℝ) / H
  have hHR : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
  have hr0 : 0 < r := by dsimp [r]; positivity
  have hr1 : r ≤ 1 := by
    apply (div_le_iff₀ hHR).2
    simpa using hdH
  have hW0 : 0 ≤ 2 / (((x : ℝ) + 1) * (x + 2)) := by positivity
  by_cases h4 : 4 * d ≤ H
  · let b := (d * H).sqrt
    obtain ⟨hb1, hdb, hbH, h2b, h4b⟩ := sqrt_dH_properties d H hd hdH
    have h2b' : 2 * b ≤ H := h2b h4
    have hbx : b ≤ x := hbH.trans hHx
    let N : ℝ := C1 * ((d : ℝ) / b) ^ β1
    let G : ℝ := C2 * ((b : ℝ) / H) ^ 2
    have hN0 : 0 ≤ N := by dsimp [N]; positivity
    have hG0 : 0 ≤ G := by dsimp [G]; positivity
    have hN := h1 d b hd hdb
    have hG := h2 b H hb1 h2b'
    have hNreal : N ≤ C1 * ((d : ℝ) / b) ^ β1 := le_rfl
    have hGreal : G ≤ C2 * ((b : ℝ) / H) ^ 2 := le_rfl
    have hdble := d_div_sqrt_le d H hd hdH
    change (d : ℝ) / b ≤ 2 * √r at hdble
    have hp1 : ((d : ℝ) / b) ^ β1 ≤ (2 : ℝ) ^ β1 * r ^ (β1 / 2) := by
      calc
        ((d : ℝ) / b) ^ β1 ≤ (2 * √r) ^ β1 :=
          Real.rpow_le_rpow (by positivity) hdble hβ1.le
        _ = (2 : ℝ) ^ β1 * (√r) ^ β1 := Real.mul_rpow (by norm_num) (Real.sqrt_nonneg r)
        _ = (2 : ℝ) ^ β1 * r ^ (β1 / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hr0.le]
          congr 2
          ring
    have hG2 : ((b : ℝ) / H) ^ 2 ≤ r := sqrt_div_H_sq_le_ratio d H hd hdH
    have hrpow1 : r ^ (β1 / 2) ≤ r ^ β :=
      Real.rpow_le_rpow_of_exponent_ge hr0 hr1 (min_le_left _ _)
    have hrpow2 : r ≤ r ^ β := by
      calc r = r ^ (1 : ℝ) := (Real.rpow_one r).symm
        _ ≤ r ^ β := Real.rpow_le_rpow_of_exponent_ge hr0 hr1 (min_le_right _ _)
    have hsum : N + G ≤ K * r ^ β := by
      calc
        N + G ≤ C1 * ((2 : ℝ) ^ β1 * r ^ (β1 / 2)) + C2 * r := by
          exact add_le_add
            (hNreal.trans (mul_le_mul_of_nonneg_left hp1 hC1.le))
            (hGreal.trans (mul_le_mul_of_nonneg_left hG2 hC2.le))
        _ ≤ C1 * ((2 : ℝ) ^ β1 * r ^ β) + C2 * r ^ β := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hrpow1 (Real.rpow_nonneg (by norm_num) _)) hC1.le
          · exact mul_le_mul_of_nonneg_left hrpow2 hC2.le
        _ ≤ K * r ^ β := by
          have hrp : 0 ≤ r ^ β := Real.rpow_nonneg hr0.le β
          dsimp [K]
          nlinarith
    have hfinal : 2 / (((x : ℝ) + 1) * (x + 2)) * (N + G) ≤ C / x ^ 2 * r ^ β := by
      have hsum0 : 0 ≤ N + G := add_nonneg hN0 hG0
      have hprod := mul_le_mul (weight_factor_le x (by omega)) hsum hsum0 (by positivity)
      have h4one : 1 ≤ (4 : ℝ) ^ β := Real.one_le_rpow (by norm_num) hβ.le
      have hxR : (1 : ℝ) ≤ x := by exact_mod_cast (by omega : 1 ≤ x)
      have hx0 : (0 : ℝ) < x := by linarith
      have hx2 : (0 : ℝ) < (x : ℝ) ^ 2 := by positivity
      calc
        2 / (((x : ℝ) + 1) * (x + 2)) * (N + G) ≤
            (2 / x ^ 2) * (K * r ^ β) := hprod
        _ = (2 * K * r ^ β) / x ^ 2 := by ring
        _ ≤ (2 * K * (4 : ℝ) ^ β * r ^ β) / x ^ 2 := by
          apply div_le_div_of_nonneg_right _ hx2.le
          have hp : 0 ≤ K * r ^ β := by positivity
          have hm : 0 ≤ (K * r ^ β) * ((4 : ℝ) ^ β - 1) :=
            mul_nonneg hp (by linarith)
          nlinarith
        _ = C / x ^ 2 * r ^ β := by dsimp [C]; ring
    calc
      (∑' T : IncrementTree, if RiseAfterHit H d (T.contourLabels x) then T.weight else 0) ≤
          ENNReal.ofReal (2 / (((x : ℝ) + 1) * (x + 2))) *
            ((∑' q : List (IncrementTree × ℕ),
              if IsDecVisit b 0 q ∧ ¬ExistsLabel (· ≤ -(d : ℤ)) q then decWeight 0 q else 0) +
            ∑' q : List (IncrementTree × ℕ),
              if IsDecVisit b 0 q ∧ ExistsLabel ((H : ℤ) ≤ ·) q then decWeight 0 q else 0) :=
        tsum_rise_le_firstHit x H d b hb1 hbx
      _ ≤ ENNReal.ofReal (2 / (((x : ℝ) + 1) * (x + 2))) *
          (ENNReal.ofReal N + ENNReal.ofReal G) :=
        mul_le_mul_right (add_le_add hN hG) _
      _ = ENNReal.ofReal (2 / (((x : ℝ) + 1) * (x + 2)) * (N + G)) := by
        rw [← ENNReal.ofReal_add hN0 hG0, ← ENNReal.ofReal_mul hW0]
      _ ≤ ENNReal.ofReal (C / x ^ 2 * r ^ β) := ENNReal.ofReal_le_ofReal hfinal
  · have hrquarter : 1 / 4 ≤ r := by
      change 1 / 4 ≤ (d : ℝ) / H
      apply (le_div_iff₀ hHR).2
      have hlt : H < 4 * d := by omega
      have hle : (H : ℝ) ≤ 4 * d := by exact_mod_cast hlt.le
      nlinarith
    have hrpowlow : (1 / 4 : ℝ) ^ β ≤ r ^ β :=
      Real.rpow_le_rpow (by norm_num) hrquarter hβ.le
    have h4prod : (4 : ℝ) ^ β * (1 / 4 : ℝ) ^ β = 1 := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]
      norm_num
    have hCr : 2 ≤ C * r ^ β := by
      have hK1 : 1 ≤ K := by
        dsimp [K]
        have hp : 0 ≤ C1 * (2 : ℝ) ^ β1 + C2 := by positivity
        linarith
      calc
        2 ≤ 2 * K := by nlinarith
        _ = 2 * K * ((4 : ℝ) ^ β * (1 / 4 : ℝ) ^ β) := by rw [h4prod]; ring
        _ = (2 * K * (4 : ℝ) ^ β) * (1 / 4 : ℝ) ^ β := by ring
        _ ≤ (2 * K * (4 : ℝ) ^ β) * r ^ β :=
          mul_le_mul_of_nonneg_left hrpowlow (by positivity)
        _ = C * r ^ β := by rfl
    have hfinal : 2 / (((x : ℝ) + 1) * (x + 2)) ≤ C / x ^ 2 * r ^ β := by
      calc
        2 / (((x : ℝ) + 1) * (x + 2)) ≤ 2 / (x : ℝ) ^ 2 := weight_factor_le x (by omega)
        _ ≤ (C * r ^ β) / x ^ 2 := div_le_div_of_nonneg_right hCr (sq_nonneg (x : ℝ))
        _ = C / x ^ 2 * r ^ β := by ring
    calc
      (∑' T : IncrementTree, if RiseAfterHit H d (T.contourLabels x) then T.weight else 0) ≤
          ∑' T : IncrementTree, if T.AllPos x then 0 else T.weight := by
        apply ENNReal.tsum_le_tsum
        intro T
        by_cases hr : RiseAfterHit H d (T.contourLabels x)
        · have hn := riseAfterHit_not_allPos hr
          simp [hr, hn]
        · simp [hr]
      _ = ENNReal.ofReal (2 / (((x : ℝ) + 1) * (x + 2))) := tsum_weight_not_allPos x
      _ ≤ ENNReal.ofReal (C / x ^ 2 * r ^ β) := ENNReal.ofReal_le_ofReal hfinal

private def GoodCorner (H d : ℕ) (x : ℤ) (c : Corner) : Prop :=
  (c.tree.contourLabels x).getD c.time 0 ≤ -(d : ℤ) ∧
    (∀ k < c.time, -(d : ℤ) < (c.tree.contourLabels x).getD k 0) ∧
    ∃ i j, i < j ∧ j < c.time ∧ (c.tree.contourLabels x).getD i 0 ≤ 0 ∧
      (H : ℤ) ≤ (c.tree.contourLabels x).getD j 0 ∧
      ∀ k ≤ j, -(d : ℤ) < (c.tree.contourLabels x).getD k 0

private lemma getD_take_hitRise (L : List ℤ) (N k : ℕ) (hk : k < N) :
    (L.take N).getD k 0 = L.getD k 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hk, ite_true]

private def exploredData (q : List (IncrementTree × SignType)) (x : ℤ) : List ℤ :=
  match q with
  | [] => []
  | (T, e) :: q => T.contourLabels x ++ exploredData q (x + e)

private def dataLabels (p : List (IncrementTree × SignType) × IncrementTree) (x : ℤ) : List ℤ :=
  exploredData p.1 x ++ p.2.contourLabels (x + (p.1.map fun u => (u.2 : ℤ)).sum)

private def dataTime (p : List (IncrementTree × SignType) × IncrementTree) : ℕ :=
  (p.1.map fun u => 2 * u.1.numNodes + 1).sum + 2 * p.2.numNodes

private def DataGood (H d N : ℕ) (x : ℤ)
    (p : List (IncrementTree × SignType) × IncrementTree) : Prop :=
  dataTime p ≤ N ∧ (dataLabels p x).getD (dataTime p) 0 ≤ -(d : ℤ) ∧
    (∀ k < dataTime p, -(d : ℤ) < (dataLabels p x).getD k 0) ∧
    ∃ i j, i < j ∧ j < dataTime p ∧ (dataLabels p x).getD i 0 ≤ 0 ∧
      (H : ℤ) ≤ (dataLabels p x).getD j 0 ∧
      ∀ k ≤ j, -(d : ℤ) < (dataLabels p x).getD k 0

private lemma corner_time_data (c : Corner) : c.time = dataTime c.explored := by
  rcases c with ⟨line, before, after⟩
  simp [Corner.time, Corner.explored, dataTime, List.map_map, Function.comp_def]

private lemma exploredLabels_eq_data (l : List SpineStep) (x : ℤ) :
    exploredLabels l x = exploredData (l.map fun a => (a.before, a.incr)) x := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih => simp [exploredLabels, exploredData, ih]

private lemma corner_take_data (c : Corner) (x : ℤ) :
    (c.tree.contourLabels x).take (c.time + 1) = dataLabels c.explored x := by
  rw [Corner.take_contourLabels, exploredLabels_eq_data]
  rcases c with ⟨line, before, after⟩
  simp [dataLabels, Corner.explored, List.map_map, Function.comp_def]

private lemma data_getD_eq (c : Corner) (x : ℤ) (k : ℕ) (hk : k ≤ c.time) :
    (dataLabels c.explored x).getD k 0 = (c.tree.contourLabels x).getD k 0 := by
  rw [← corner_take_data, getD_take_hitRise _ _ _ (by omega)]

private lemma goodCorner_of_dataGood {H d N : ℕ} {x : ℤ} {c : Corner}
    (hg : DataGood H d N x c.explored) : GoodCorner H d x c := by
  obtain ⟨hN, hlow, hno, i, j, hij, hj, hi0, hjH, hnoRise⟩ := hg
  rw [← corner_time_data c] at hN hj hlow hno
  refine ⟨?_, ?_, i, j, hij, hj, ?_, ?_, ?_⟩
  · rw [← data_getD_eq c x c.time le_rfl]
    exact hlow
  · intro k hk
    rw [← data_getD_eq c x k hk.le]
    exact hno k hk
  · rw [← data_getD_eq c x i (by omega)]
    exact hi0
  · rw [← data_getD_eq c x j hj.le]
    exact hjH
  · intro k hk
    rw [← data_getD_eq c x k (hk.trans hj.le)]
    exact hnoRise k hk

private lemma dataGood_of_goodCorner {H d N : ℕ} {x : ℤ} {c : Corner}
    (hN : c.time ≤ N) (hg : GoodCorner H d x c) : DataGood H d N x c.explored := by
  obtain ⟨hlow, hno, i, j, hij, hj, hi0, hjH, hnoRise⟩ := hg
  unfold DataGood
  rw [← corner_time_data c]
  refine ⟨hN, ?_, ?_, i, j, hij, hj, ?_, ?_, ?_⟩
  · rw [data_getD_eq c x c.time le_rfl]
    exact hlow
  · intro k hk
    rw [data_getD_eq c x k hk.le]
    exact hno k hk
  · rw [data_getD_eq c x i (by omega)]
    exact hi0
  · rw [data_getD_eq c x j (by omega)]
    exact hjH
  · intro k hk
    rw [data_getD_eq c x k (by omega)]
    exact hnoRise k hk

private lemma goodCorner_time_unique {H d : ℕ} {x : ℤ} {c c' : Corner}
    (htree : c.tree = c'.tree) (hg : GoodCorner H d x c) (hg' : GoodCorner H d x c') :
    c.time = c'.time := by
  apply le_antisymm
  · by_contra hn
    have hlt : c'.time < c.time := by omega
    have hp := hg.2.1 c'.time hlt
    have hl := hg'.1
    rw [htree] at hp
    omega
  · by_contra hn
    have hlt : c.time < c'.time := by omega
    have hp := hg'.2.1 c.time hlt
    have hl := hg.1
    rw [← htree] at hp
    omega

private lemma goodCorner_riseAfterHit {H d : ℕ} {x : ℤ} {c : Corner}
    (hg : GoodCorner H d x c) : RiseAfterHit H d (c.tree.contourLabels x) := by
  obtain ⟨hlow, hno, i, j, hij, hj, hi0, hjH, hnoRise⟩ := hg
  refine ⟨i, j, hij, ?_, hi0, hjH, hnoRise⟩
  have htime := Corner.time_le c
  rw [length_contourLabels]
  omega

open scoped Classical in
private lemma exists_dataGood_of_event {n N H d x : ℕ} {T : IncrementTree}
    (hN : N ≤ 2 * n) (hnum : T.numNodes = n) (hrise : RiseAfterHit H d (T.contourLabels x))
    (hearly : ∃ y ∈ (T.contourLabels x).take (N + 1), y ≤ -(d : ℤ)) :
    ∃ c : Corner, c.tree = T ∧ DataGood H d N x c.explored := by
  obtain ⟨y, hy, hRy⟩ := hearly
  obtain ⟨k, hk, hkval⟩ := List.getElem_of_mem hy
  have hkN : k < N + 1 := by
    simp only [List.length_take] at hk
    omega
  have hlow : (T.contourLabels x).getD k 0 ≤ -(d : ℤ) := by
    have ht : ((T.contourLabels x).take (N + 1)).getD k 0 ≤ -(d : ℤ) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
      simpa [hkval] using hRy
    rw [getD_take_hitRise _ _ _ hkN] at ht
    exact ht
  have hex : ∃ k, k ≤ N ∧ (T.contourLabels x).getD k 0 ≤ -(d : ℤ) :=
    ⟨k, by omega, hlow⟩
  let k := Nat.find hex
  have hkN' : k ≤ N := (Nat.find_spec hex).1
  have hklow : (T.contourLabels x).getD k 0 ≤ -(d : ℤ) := (Nat.find_spec hex).2
  have hklt : k < (T.contourLabels x).length := by
    rw [length_contourLabels, hnum]
    omega
  have hno (m : ℕ) (hm : m < k) : -(d : ℤ) < (T.contourLabels x).getD m 0 := by
    have hmin := Nat.find_min hex hm
    have hmN : m ≤ N := by omega
    have hnot : ¬(T.contourLabels x).getD m 0 ≤ -(d : ℤ) := fun h => hmin ⟨hmN, h⟩
    omega
  obtain ⟨i, j, hij, hjlen, hi0, hjH, hnoRise⟩ := hrise
  have hjk : j < k := by
    by_contra hn
    have hgt := hnoRise k (by omega)
    omega
  obtain ⟨c, ⟨hct, hctime⟩, huniq⟩ := existsUnique_corner T k (by rw [hnum]; omega)
  subst T
  have hgood : GoodCorner H d x c := by
    refine ⟨?_, ?_, i, j, hij, ?_, hi0, hjH, hnoRise⟩
    · rw [hctime]
      exact hklow
    · intro m hm
      rw [hctime] at hm
      exact hno m hm
    · rw [hctime]
      exact hjk
  exact ⟨c, rfl, dataGood_of_goodCorner (by rw [hctime]; exact hkN') hgood⟩

open scoped Classical in
/-- **Rise after a first hit**, for trees with `n` edges whose contour reaches `-d` at a time at
most `N`: their weight is at most `C / ((2 n + 1 - N) x ^ 2) * (d / H) ^ β`. -/
theorem exists_tsum_riseAfterHit_numNodes_le : ∃ β : ℝ, 0 < β ∧ ∃ C : ℝ, 0 < C ∧
    ∀ n N x H d : ℕ, N ≤ 2 * n → 1 ≤ d → d ≤ H → H ≤ x →
    ∑' T : IncrementTree, (if T.numNodes = n ∧ RiseAfterHit H d (T.contourLabels x) ∧
        ∃ y ∈ (T.contourLabels x).take (N + 1), y ≤ -(d : ℤ) then T.weight else 0) ≤
      ENNReal.ofReal (C / ((2 * n + 1 - N) * x ^ 2) * ((d : ℝ) / H) ^ β) := by
  obtain ⟨β, hβ, C, hC, hfree⟩ := exists_tsum_riseAfterHit_le
  refine ⟨β, hβ, 2 * C, by positivity, ?_⟩
  intro n N x H d hN hd hdH hHx
  let S : Set (List (IncrementTree × SignType) × IncrementTree) :=
    {p | DataGood H d N x p}
  have hS : ∀ c : Corner, c.explored ∈ S → c.time ≤ N := by
    intro c hc
    calc
      c.time = dataTime c.explored := corner_time_data c
      _ ≤ N := hc.1
  have huniq : ∀ c c' : Corner, c.tree = c'.tree → c.explored ∈ S → c'.explored ∈ S → c = c' := by
    intro c c' htree hc hc'
    have hg := goodCorner_of_dataGood hc
    have hg' := goodCorner_of_dataGood hc'
    have htime := goodCorner_time_unique htree hg hg'
    exact (existsUnique_corner c.tree c.time (Corner.time_le c)).unique
      ⟨rfl, rfl⟩ ⟨htree.symm, htime.symm⟩
  have hsumS : (∑' T : IncrementTree,
      if ∃ c : Corner, c.tree = T ∧ c.explored ∈ S then T.weight else 0) ≤
      ∑' T : IncrementTree, if RiseAfterHit H d (T.contourLabels x) then T.weight else 0 := by
    apply ENNReal.tsum_le_tsum
    intro T
    by_cases hex : ∃ c : Corner, c.tree = T ∧ c.explored ∈ S
    · obtain ⟨c, hct, hc⟩ := hex
      have hr := goodCorner_riseAfterHit (goodCorner_of_dataGood hc)
      rw [hct] at hr
      have hex' : ∃ c : Corner, c.tree = T ∧ c.explored ∈ S := ⟨c, hct, hc⟩
      simp [hex', hr]
    · simp [hex]
  calc
    (∑' T : IncrementTree, if T.numNodes = n ∧ RiseAfterHit H d (T.contourLabels x) ∧
        ∃ y ∈ (T.contourLabels x).take (N + 1), y ≤ -(d : ℤ) then T.weight else 0) ≤
        ∑' T : IncrementTree, if T.numNodes = n ∧
          ∃ c : Corner, c.tree = T ∧ c.explored ∈ S then T.weight else 0 := by
      apply ENNReal.tsum_le_tsum
      intro T
      by_cases hT : T.numNodes = n ∧ RiseAfterHit H d (T.contourLabels x) ∧
        ∃ y ∈ (T.contourLabels x).take (N + 1), y ≤ -(d : ℤ)
      · obtain ⟨c, hct, hc⟩ := exists_dataGood_of_event hN hT.1 hT.2.1 hT.2.2
        have hex' : ∃ c : Corner, c.tree = T ∧ c.explored ∈ S := ⟨c, hct, hc⟩
        simp [hT.1, hT.2.1, hT.2.2, hex']
      · simp [hT]
    _ ≤ ENNReal.ofReal (2 / (2 * n + 1 - N)) *
        ∑' T : IncrementTree, if ∃ c : Corner, c.tree = T ∧ c.explored ∈ S then T.weight else 0 :=
      tsum_exists_corner_le n N hN S hS huniq
    _ ≤ ENNReal.ofReal (2 / (2 * n + 1 - N)) *
        ∑' T : IncrementTree, if RiseAfterHit H d (T.contourLabels x) then T.weight else 0 :=
      mul_le_mul_right hsumS _
    _ ≤ ENNReal.ofReal (2 / (2 * n + 1 - N)) *
        ENNReal.ofReal (C / x ^ 2 * ((d : ℝ) / H) ^ β) :=
      mul_le_mul_right (hfree x H d hd hdH hHx) _
    _ = ENNReal.ofReal (2 * C / ((2 * n + 1 - N) * x ^ 2) * ((d : ℝ) / H) ^ β) := by
      have hden : (0 : ℝ) < 2 * (n : ℝ) + 1 - (N : ℝ) := by
        have hNR : (N : ℝ) ≤ 2 * n := by exact_mod_cast hN
        nlinarith
      have hx0 : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
      rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 / (2 * (n : ℝ) + 1 - (N : ℝ)))]
      congr 1
      field_simp [ne_of_gt hden, ne_of_gt hx0]

end IncrementTree

end BrownianMap

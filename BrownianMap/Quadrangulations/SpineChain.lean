/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Data.List.Chain
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Labels along the ancestral line

Transition probabilities, first-visit identities, and path-weight estimates for the
spine chain.
-/

@[expose] public section

open scoped ENNReal

namespace BrownianMap.SpineChain

/-- The probability that a critical geometric tree with uniform increments and root label `i` has
positive labels. -/
noncomputable def posProb (i : ℕ) : ℝ := i * (i + 3) / ((i + 1) * (i + 2))

/-- The harmonic function of the walk killed with probability `1 - posProb i` at `i`. -/
def harmonic (i : ℕ) : ℝ := i * (i + 3) * (2 * i + 3)

/-- The transition probabilities of the labels along the ancestral line of the first zero, read from
the zero. -/
noncomputable def prob (i j : ℕ) : ℝ :=
  if i = 0 then if j = 1 then 1 else 0
  else if i ≤ j + 1 ∧ j ≤ i + 1 then posProb i * harmonic j / (3 * harmonic i) else 0

/-- Every spine transition weight is nonnegative. -/
theorem prob_nonneg (i j : ℕ) : 0 ≤ prob i j := by
  unfold prob
  split_ifs <;> simp [posProb, harmonic]; positivity

/-- The three neighbouring harmonic weights satisfy the killed-walk identity. -/
theorem posProb_mul_harmonic (i : ℕ) (hi : 1 ≤ i) :
    posProb i * (harmonic (i - 1) + harmonic i + harmonic (i + 1)) = 3 * harmonic i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  simp only [posProb, harmonic, Nat.cast_add, Nat.cast_one]
  push_cast
  field_simp
  ring

/-- The spine transition weights at each state sum to one. -/
theorem tsum_prob (i : ℕ) : ∑' j, ENNReal.ofReal (prob i j) = 1 := by
  by_cases hi : i = 0
  · subst i
    rw [tsum_eq_single 1]
    · simp [prob]
    · intro j hj
      simp [prob, hj]
  · have hi1 : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr hi
    have hsub : i - 1 + 1 = i := Nat.sub_add_cancel hi1
    rw [tsum_eq_sum (s := {i - 1, i, i + 1})]
    · have h₁ : i - 1 ∉ ({i, i + 1} : Finset ℕ) := by simp; omega
      have h₂ : i ∉ ({i + 1} : Finset ℕ) := by simp
      rw [Finset.sum_insert h₁, Finset.sum_insert h₂, Finset.sum_singleton]
      simp [prob, hi, hsub, show i - 1 ≤ i + 1 by omega,
        show i ≤ i + 1 + 1 by omega]
      have hp (j : ℕ) : 0 ≤ posProb i * harmonic j / (3 * harmonic i) := by
        simp [posProb, harmonic]
        positivity
      rw [← ENNReal.ofReal_add (hp _) (hp _),
        ← ENNReal.ofReal_add (hp _) (add_nonneg (hp _) (hp _))]
      apply ENNReal.ofReal_eq_one.mpr
      calc
        posProb i * harmonic (i - 1) / (3 * harmonic i) +
              (posProb i * harmonic i / (3 * harmonic i) +
                posProb i * harmonic (i + 1) / (3 * harmonic i)) =
            posProb i * (harmonic (i - 1) + harmonic i + harmonic (i + 1)) /
              (3 * harmonic i) := by ring
        _ = 1 := by
          rw [posProb_mul_harmonic i hi1]
          exact div_self (by simp [harmonic, hi]; constructor <;> positivity)
    · intro j hj
      simp [prob, hi]
      split_ifs with h
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        omega
      · simp

/-- The probability of the path that starts from `i` and then visits the states of the list. -/
noncomputable def pathProb : ℕ → List ℕ → ℝ
  | _, [] => 1
  | i, j :: l => prob i j * pathProb j l

/-- The path that starts from `i` and then visits the states of the list ends at its first visit of
`b`. -/
def IsFirstVisit (b : ℕ) : ℕ → List ℕ → Prop
  | i, [] => i = b
  | i, j :: l => i ≠ b ∧ IsFirstVisit b j l

instance decidableIsFirstVisit (b : ℕ) : (i : ℕ) → (l : List ℕ) → Decidable (IsFirstVisit b i l)
  | i, [] => inferInstanceAs (Decidable (i = b))
  | i, j :: l => haveI :=
      decidableIsFirstVisit b j l; inferInstanceAs (Decidable (i ≠ b ∧ IsFirstVisit b j l))

private def listEquiv : List ℕ ≃ Unit ⊕ ℕ × List ℕ where
  toFun l := match l with
    | [] => Sum.inl ()
    | j :: l => Sum.inr (j, l)
  invFun x := match x with
    | Sum.inl _ => []
    | Sum.inr p => p.1 :: p.2
  left_inv l := by cases l <;> rfl
  right_inv x := by rcases x with _ | ⟨j, l⟩ <;> rfl

private lemma tsum_list_ennreal (F : List ℕ → ℝ≥0∞) :
    ∑' l, F l = F [] + ∑' j, ∑' l, F (j :: l) := by
  rw [← listEquiv.symm.tsum_eq F, ENNReal.summable.tsum_sum ENNReal.summable]
  change (∑' _ : Unit, F []) + (∑' p : ℕ × List ℕ, F (p.1 :: p.2)) = _
  rw [ENNReal.tsum_prod (f := fun j l => F (j :: l))]
  simp

private lemma prob_eq_zero_of_not_mem {i j : ℕ} (hi : i ≠ 0)
    (hj : j ∉ ({i - 1, i, i + 1} : Finset ℕ)) : prob i j = 0 := by
  simp only [prob, hi, ↓reduceIte]
  split_ifs with h
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    omega
  · rfl

private lemma summable_prob (i : ℕ) : Summable (prob i) := by
  by_cases hi : i = 0
  · subst i
    exact summable_of_ne_finset_zero (s := {1}) (by simp [prob])
  · exact summable_of_ne_finset_zero (s := {i - 1, i, i + 1})
      (fun j hj => prob_eq_zero_of_not_mem hi hj)

private lemma summable_prob_mul (i : ℕ) (f : ℕ → ℝ) :
    Summable (fun j => prob i j * f j) := by
  by_cases hi : i = 0
  · subst i
    exact summable_of_ne_finset_zero (s := {1}) (fun j hj => by
      simp only [Finset.mem_singleton] at hj
      simp [prob, hj])
  · exact summable_of_ne_finset_zero (s := {i - 1, i, i + 1})
      (fun j hj => by rw [prob_eq_zero_of_not_mem hi hj, zero_mul])

private lemma tsum_prob_real (i : ℕ) : ∑' j, prob i j = 1 := by
  have h := congrArg ENNReal.toReal (tsum_prob i)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => prob_nonneg i j) (summable_prob i),
    ENNReal.toReal_ofReal (tsum_nonneg (fun j => prob_nonneg i j))] at h
  simpa using h

private lemma quadratic_drift (a : ℕ) :
    (a : ℝ) ^ 2 + 2 / 3 ≤ ∑' j, prob a j * (j : ℝ) ^ 2 := by
  by_cases ha : a = 0
  · subst a
    rw [tsum_eq_single 1]
    · norm_num [prob]
    · intro j hj
      simp [prob, hj]
  · have ha1 : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr ha
    have hsub : a - 1 + 1 = a := Nat.sub_add_cancel ha1
    rw [tsum_eq_sum (s := {a - 1, a, a + 1})]
    · have h₁ : a - 1 ∉ ({a, a + 1} : Finset ℕ) := by simp; omega
      have h₂ : a ∉ ({a + 1} : Finset ℕ) := by simp
      rw [Finset.sum_insert h₁, Finset.sum_insert h₂, Finset.sum_singleton]
      simp [prob, ha, hsub, show a - 1 ≤ a + 1 by omega,
        show a ≤ a + 1 + 1 by omega, posProb, harmonic]
      have haR : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
      have hcast : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by
        rw [Nat.cast_sub ha1, Nat.cast_one]
      rw [hcast]
      field_simp
      nlinarith
    · intro j hj
      rw [prob_eq_zero_of_not_mem ha hj, zero_mul]

private noncomputable def survive (b : ℕ) : ℕ → ℕ → ℝ
  | 0, a => if a = b then 0 else 1
  | k + 1, a => if a = b then 0 else ∑' j, prob a j * survive b k j

private lemma survive_nonneg (b k a : ℕ) : 0 ≤ survive b k a := by
  induction k generalizing a with
  | zero => simp [survive]; split_ifs <;> norm_num
  | succ k ih =>
      simp only [survive]
      split_ifs
      · exact le_rfl
      · exact tsum_nonneg fun j => mul_nonneg (prob_nonneg _ _) (ih j)

private lemma survive_le_one (b k a : ℕ) : survive b k a ≤ 1 := by
  induction k generalizing a with
  | zero => simp [survive]; split_ifs <;> norm_num
  | succ k ih =>
      simp only [survive]
      split_ifs with h
      · norm_num
      · calc
          (∑' j, prob a j * survive b k j) ≤ ∑' j, prob a j :=
            (summable_prob_mul a _).tsum_le_tsum
              (fun j => by nlinarith [prob_nonneg a j, ih j]) (summable_prob a)
          _ = 1 := tsum_prob_real a

private lemma survive_succ_le (b k a : ℕ) : survive b (k + 1) a ≤ survive b k a := by
  induction k generalizing a with
  | zero =>
      by_cases h : a = b
      · simp [survive, h]
      · simp only [survive, h, ↓reduceIte]
        calc
          (∑' j, prob a j * survive b 0 j) ≤ ∑' j, prob a j :=
            (summable_prob_mul a _).tsum_le_tsum
              (fun j => by nlinarith [prob_nonneg a j, survive_le_one b 0 j]) (summable_prob a)
          _ = 1 := tsum_prob_real a
  | succ k ih =>
      by_cases h : a = b
      · simp [survive, h]
      · simp only [survive, h, ↓reduceIte]
        exact (summable_prob_mul a _).tsum_le_tsum
          (fun j => mul_le_mul_of_nonneg_left (ih j) (prob_nonneg _ _))
          (summable_prob_mul a _)

private lemma survive_antitone (b a : ℕ) : Antitone (fun k => survive b k a) :=
  antitone_nat_of_succ_le fun k => survive_succ_le b k a

private lemma survive_at_target (b k : ℕ) : survive b k b = 0 := by
  cases k <;> simp [survive]

private lemma survive_ne_target (b a : ℕ) (h : a ≠ b) : survive b 0 a = 1 := by
  simp [survive, h]

private lemma survival_sum_bound (b a : ℕ) (hab : a ≤ b) (n : ℕ) :
    (a : ℝ) ^ 2 + 2 / 3 * ∑ k ∈ Finset.range n, survive b k a ≤ (b : ℝ) ^ 2 := by
  induction n generalizing a with
  | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
      exact pow_le_pow_left₀ (Nat.cast_nonneg a) (by exact_mod_cast hab) 2
  | succ n ih =>
      by_cases h : a = b
      · subst a
        simp [survive_at_target]
      · have hlt : a < b := lt_of_le_of_ne hab h
        have hinter :
            (∑' j, ∑ k ∈ Finset.range n, prob a j * survive b k j) =
              ∑ k ∈ Finset.range n, ∑' j, prob a j * survive b k j :=
          Summable.tsum_finsetSum (fun k (_ : k ∈ Finset.range n) => summable_prob_mul a (survive b
              k))
        have hsum :
            (∑ k ∈ Finset.range (n + 1), survive b k a) =
              1 + ∑' j, prob a j * ∑ k ∈ Finset.range n, survive b k j := by
          calc
            (∑ k ∈ Finset.range (n + 1), survive b k a) =
                (∑ k ∈ Finset.range n, ∑' j, prob a j * survive b k j) + 1 := by
              rw [Finset.sum_range_succ']
              simp [survive, h]
            _ = (∑' j, prob a j * ∑ k ∈ Finset.range n, survive b k j) + 1 := by
              apply congrArg (· + 1)
              rw [← hinter]
              apply tsum_congr
              intro j
              rw [Finset.mul_sum]
            _ = 1 + ∑' j, prob a j * ∑ k ∈ Finset.range n, survive b k j := by ring
        have hmajor :
            (∑' j, prob a j * ((j : ℝ) ^ 2 +
                2 / 3 * ∑ k ∈ Finset.range n, survive b k j)) ≤
              ∑' j, prob a j * (b : ℝ) ^ 2 := by
          apply (summable_prob_mul a _).tsum_le_tsum _ (summable_prob_mul a _)
          intro j
          by_cases hjb : j ≤ b
          · exact mul_le_mul_of_nonneg_left (ih j hjb) (prob_nonneg _ _)
          · have hz : prob a j = 0 := by
              by_cases ha0 : a = 0
              · subst a
                simp [prob, show j ≠ 1 by omega]
              · apply prob_eq_zero_of_not_mem ha0
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                omega
            simp [hz]
        have hcombine :
            (∑' j, prob a j * (j : ℝ) ^ 2) +
                2 / 3 * (∑' j, prob a j * ∑ k ∈ Finset.range n, survive b k j) =
              ∑' j, prob a j * ((j : ℝ) ^ 2 +
                2 / 3 * ∑ k ∈ Finset.range n, survive b k j) := by
          rw [← tsum_mul_left, ← (summable_prob_mul a (fun j => (j : ℝ) ^ 2)).tsum_add
            ((summable_prob_mul a (fun j => ∑ k ∈ Finset.range n, survive b k j)).mul_left
              (2 / 3))]
          apply tsum_congr
          intro j
          ring
        calc
          (a : ℝ) ^ 2 + 2 / 3 * ∑ k ∈ Finset.range (n + 1), survive b k a =
              (a : ℝ) ^ 2 + 2 / 3 +
                2 / 3 * (∑' j, prob a j * ∑ k ∈ Finset.range n, survive b k j) := by
                  rw [hsum]
                  ring
          _ ≤ (∑' j, prob a j * (j : ℝ) ^ 2) +
                2 / 3 * (∑' j, prob a j * ∑ k ∈ Finset.range n, survive b k j) :=
                  add_le_add (quadratic_drift a) le_rfl
          _ = ∑' j, prob a j * ((j : ℝ) ^ 2 +
                2 / 3 * ∑ k ∈ Finset.range n, survive b k j) := hcombine
          _ ≤ ∑' j, prob a j * (b : ℝ) ^ 2 := hmajor
          _ = (b : ℝ) ^ 2 := by rw [tsum_mul_right, tsum_prob_real, one_mul]

private lemma survival_partial_sum_le (b a : ℕ) (hab : a ≤ b) (n : ℕ) :
    (∑ k ∈ Finset.range n, survive b k a) ≤
      3 / 2 * ((b : ℝ) ^ 2 - (a : ℝ) ^ 2) := by
  have h := survival_sum_bound b a hab n
  nlinarith

private lemma summable_survive (b a : ℕ) (hab : a ≤ b) :
    Summable (fun k => survive b k a) :=
  summable_of_sum_range_le (fun k => survive_nonneg b k a) (survival_partial_sum_le b a hab)

private lemma survive_sum_le (b a : ℕ) (hab : a ≤ b) :
    (∑' k, survive b k a) ≤ 3 / 2 * ((b : ℝ) ^ 2 - (a : ℝ) ^ 2) :=
  (summable_survive b a hab).tsum_le_of_sum_range_le (survival_partial_sum_le b a hab)

private lemma survive_mul_le (b a : ℕ) (hab : a ≤ b) (n : ℕ) :
    (n : ℝ) * survive b n a ≤ 3 / 2 * ((b : ℝ) ^ 2 - (a : ℝ) ^ 2) := by
  calc
    (n : ℝ) * survive b n a = ∑ _k ∈ Finset.range n, survive b n a := by
      simp [nsmul_eq_mul]
    _ ≤ ∑ k ∈ Finset.range n, survive b k a := by
      apply Finset.sum_le_sum
      intro k hk
      exact survive_antitone b a (Nat.le_of_lt (Finset.mem_range.mp hk))
    _ ≤ 3 / 2 * ((b : ℝ) ^ 2 - (a : ℝ) ^ 2) := survival_partial_sum_le b a hab n

private lemma tendsto_survive (b a : ℕ) (hab : a ≤ b) :
    Filter.Tendsto (fun n => survive b n a) Filter.atTop (nhds 0) := by
  apply squeeze_zero' (Filter.Eventually.of_forall fun n => survive_nonneg b n a) _
    (tendsto_const_div_atTop_nhds_zero_nat
      (3 / 2 * ((b : ℝ) ^ 2 - (a : ℝ) ^ 2)))
  apply Filter.eventually_atTop.2
  refine ⟨1, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  apply (le_div_iff₀ hn0).2
  nlinarith [survive_mul_le b a hab n]

private def IsAvoiding (b : ℕ) : ℕ → List ℕ → Prop
  | i, [] => i ≠ b
  | i, j :: l => i ≠ b ∧ IsAvoiding b j l

private instance decidableIsAvoiding (b : ℕ) :
    (i : ℕ) → (l : List ℕ) → Decidable (IsAvoiding b i l)
  | i, [] => inferInstanceAs (Decidable (i ≠ b))
  | i, j :: l =>
      haveI := decidableIsAvoiding b j l
      inferInstanceAs (Decidable (i ≠ b ∧ IsAvoiding b j l))

private noncomputable def avoidWeight (b a k : ℕ) (l : List ℕ) : ℝ≥0∞ :=
  if l.length = k ∧ IsAvoiding b a l then ENNReal.ofReal (pathProb a l) else 0

private lemma tsum_avoidWeight (b k a : ℕ) :
    ∑' l, avoidWeight b a k l = ENNReal.ofReal (survive b k a) := by
  induction k generalizing a with
  | zero =>
      rw [tsum_eq_single []]
      · simp [avoidWeight, survive, IsAvoiding, pathProb]
        split_ifs <;> simp
      · intro l hl
        simp [avoidWeight, List.length_eq_zero_iff, hl]
  | succ k ih =>
      by_cases h : a = b
      · subst a
        rw [survive_at_target]
        simp only [ENNReal.ofReal_zero]
        rw [tsum_list_ennreal]
        simp [avoidWeight, IsAvoiding]
      · have hcons (j : ℕ) (l : List ℕ) :
            avoidWeight b a (k + 1) (j :: l) =
              ENNReal.ofReal (prob a j) * avoidWeight b j k l := by
          by_cases hlen : l.length = k
          · by_cases hav : IsAvoiding b j l
            · simp [avoidWeight, IsAvoiding, h, hlen, hav, pathProb,
                ENNReal.ofReal_mul (prob_nonneg a j)]
            · simp [avoidWeight, IsAvoiding, h, hlen, hav]
          · simp [avoidWeight, hlen]
        rw [tsum_list_ennreal]
        rw [show avoidWeight b a (k + 1) [] = 0 by simp [avoidWeight], zero_add]
        simp_rw [hcons]
        simp_rw [ENNReal.tsum_mul_left]
        simp_rw [ih]
        simp only [survive, h, ↓reduceIte]
        rw [ENNReal.ofReal_tsum_of_nonneg
          (fun j => mul_nonneg (prob_nonneg a j) (survive_nonneg b k j))
          (summable_prob_mul a (survive b k))]
        apply tsum_congr
        intro j
        exact (ENNReal.ofReal_mul (prob_nonneg a j)).symm

private noncomputable def truncHit (b a n : ℕ) (l : List ℕ) : ℝ≥0∞ :=
  if IsFirstVisit b a l ∧ l.length ≤ n then ENNReal.ofReal (pathProb a l) else 0

private lemma tsum_truncHit_add_survive (b a n : ℕ) :
    (∑' l, truncHit b a n l) + ENNReal.ofReal (survive b n a) = 1 := by
  induction n generalizing a with
  | zero =>
      rw [tsum_eq_single []]
      · by_cases h : a = b <;> simp [truncHit, IsFirstVisit, survive, h, pathProb]
      · intro l hl
        simp [truncHit, List.length_eq_zero_iff, hl]
  | succ n ih =>
      by_cases h : a = b
      · subst a
        rw [survive_at_target]
        simp only [ENNReal.ofReal_zero, add_zero]
        rw [tsum_list_ennreal]
        simp [truncHit, IsFirstVisit, pathProb]
      · have hcons (j : ℕ) (l : List ℕ) :
            truncHit b a (n + 1) (j :: l) =
              ENNReal.ofReal (prob a j) * truncHit b j n l := by
          by_cases hf : IsFirstVisit b j l
          · by_cases hlen : l.length ≤ n
            · simp [truncHit, IsFirstVisit, h, hf, hlen, pathProb,
                ENNReal.ofReal_mul (prob_nonneg a j)]
            · simp [truncHit, IsFirstVisit, h, hf, hlen]
          · simp [truncHit, IsFirstVisit, h, hf]
        rw [tsum_list_ennreal]
        rw [show truncHit b a (n + 1) [] = 0 by simp [truncHit, IsFirstVisit, h], zero_add]
        simp_rw [hcons, ENNReal.tsum_mul_left]
        simp only [survive, h, ↓reduceIte]
        rw [ENNReal.ofReal_tsum_of_nonneg
          (fun j => mul_nonneg (prob_nonneg a j) (survive_nonneg b n j))
          (summable_prob_mul a (survive b n))]
        calc
          (∑' j, ENNReal.ofReal (prob a j) * (∑' l, truncHit b j n l)) +
                ∑' j, ENNReal.ofReal (prob a j * survive b n j) =
              ∑' j, (ENNReal.ofReal (prob a j) * (∑' l, truncHit b j n l) +
                ENNReal.ofReal (prob a j * survive b n j)) := ENNReal.tsum_add.symm
          _ = ∑' j, ENNReal.ofReal (prob a j) *
                ((∑' l, truncHit b j n l) + ENNReal.ofReal (survive b n j)) := by
              apply tsum_congr
              intro j
              rw [ENNReal.ofReal_mul (prob_nonneg a j), mul_add]
          _ = ∑' j, ENNReal.ofReal (prob a j) * 1 := by simp_rw [ih]
          _ = 1 := by rw [ENNReal.tsum_mul_right, tsum_prob a, one_mul]

/-- Every upper level is reached with probability one. -/
theorem tsum_isFirstVisit (a b : ℕ) (hab : a ≤ b) :
    ∑' l : List ℕ, (if IsFirstVisit b a l then ENNReal.ofReal (pathProb a l) else 0) = 1 := by
  let W : List ℕ → ℝ≥0∞ := fun l =>
    if IsFirstVisit b a l then ENNReal.ofReal (pathProb a l) else 0
  change ∑' l, W l = 1
  have htrunc (n : ℕ) : (∑' l, if l.length ≤ n then W l else 0) ≤ 1 := by
    have heq : (fun l : List ℕ => if l.length ≤ n then W l else 0) = truncHit b a n := by
      funext l
      by_cases hf : IsFirstVisit b a l <;> by_cases hl : l.length ≤ n <;>
        simp [truncHit, W, hf, hl]
    rw [heq]
    exact (le_add_right le_rfl).trans_eq (tsum_truncHit_add_survive b a n)
  have hu : (∑' l, W l) ≤ 1 := by
    rw [ENNReal.tsum_eq_iSup_sum]
    apply iSup_le
    intro s
    calc
      (∑ l ∈ s, W l) = ∑ l ∈ s, if l.length ≤ s.sup List.length then W l else 0 := by
        apply Finset.sum_congr rfl
        intro l hl
        simp [Finset.le_sup (f := List.length) hl]
      _ ≤ ∑' l, if l.length ≤ s.sup List.length then W l else 0 := ENNReal.sum_le_tsum s
      _ ≤ 1 := htrunc _
  have htrunc_le (n : ℕ) : (∑' l, truncHit b a n l) ≤ ∑' l, W l := by
    apply ENNReal.tsum_le_tsum
    intro l
    by_cases hf : IsFirstVisit b a l <;> by_cases hl : l.length ≤ n <;>
      simp [truncHit, W, hf, hl]
  have hone (n : ℕ) : 1 ≤ (∑' l, W l) + ENNReal.ofReal (survive b n a) := by
    rw [← tsum_truncHit_add_survive b a n]
    exact add_le_add (htrunc_le n) le_rfl
  have ht : Filter.Tendsto (fun n => (∑' l, W l) + ENNReal.ofReal (survive b n a))
      Filter.atTop (nhds (∑' l, W l)) := by
    simpa using tendsto_const_nhds.add (ENNReal.tendsto_ofReal (tendsto_survive b a hab))
  exact le_antisymm hu (ge_of_tendsto' ht hone)

private noncomputable def truncHitLength (b a n : ℕ) (l : List ℕ) : ℝ≥0∞ :=
  if IsFirstVisit b a l ∧ l.length ≤ n then
    ENNReal.ofReal (pathProb a l) * (l.length : ℝ≥0∞) else 0

private lemma tsum_truncHitLength_add (b a n : ℕ) :
    (∑' l, truncHitLength b a n l) + n * ENNReal.ofReal (survive b n a) =
      ∑ k ∈ Finset.range n, ENNReal.ofReal (survive b k a) := by
  induction n generalizing a with
  | zero =>
      rw [tsum_eq_single []]
      · simp [truncHitLength]
      · intro l hl
        simp [truncHitLength, List.length_eq_zero_iff, hl]
  | succ n ih =>
      by_cases h : a = b
      · subst a
        rw [survive_at_target]
        simp only [ENNReal.ofReal_zero, mul_zero, add_zero]
        rw [tsum_list_ennreal]
        simp [truncHitLength, IsFirstVisit, survive_at_target]
      · have hcons (j : ℕ) (l : List ℕ) :
            truncHitLength b a (n + 1) (j :: l) = ENNReal.ofReal (prob a j) *
              (truncHit b j n l + truncHitLength b j n l) := by
          by_cases hf : IsFirstVisit b j l
          · by_cases hlen : l.length ≤ n
            · simp [truncHitLength, truncHit, IsFirstVisit, h, hf, hlen, pathProb,
                ENNReal.ofReal_mul (prob_nonneg a j), List.length_cons, Nat.cast_add,
                Nat.cast_one, mul_add, mul_assoc, add_comm]
            · simp [truncHitLength, truncHit, IsFirstVisit, h, hf, hlen]
          · simp [truncHitLength, truncHit, IsFirstVisit, h, hf]
        have hinter :
            (∑' j, ∑ k ∈ Finset.range n,
                ENNReal.ofReal (prob a j) * ENNReal.ofReal (survive b k j)) =
              ∑ k ∈ Finset.range n, ∑' j,
                ENNReal.ofReal (prob a j) * ENNReal.ofReal (survive b k j) :=
          Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)
        have hsum :
            (∑ k ∈ Finset.range (n + 1), ENNReal.ofReal (survive b k a)) =
              1 + ∑' j, ENNReal.ofReal (prob a j) *
                ∑ k ∈ Finset.range n, ENNReal.ofReal (survive b k j) := by
          calc
            (∑ k ∈ Finset.range (n + 1), ENNReal.ofReal (survive b k a)) =
                (∑ k ∈ Finset.range n, ∑' j, ENNReal.ofReal (prob a j) *
                  ENNReal.ofReal (survive b k j)) + 1 := by
              rw [Finset.sum_range_succ']
              simp only [survive, h, ↓reduceIte,
                ENNReal.ofReal_one]
              congr 1
              apply Finset.sum_congr rfl
              intro k hk
              rw [ENNReal.ofReal_tsum_of_nonneg
                (fun j => mul_nonneg (prob_nonneg a j) (survive_nonneg b k j))
                (summable_prob_mul a (survive b k))]
              apply tsum_congr
              intro j
              exact ENNReal.ofReal_mul (prob_nonneg a j)
            _ = (∑' j, ∑ k ∈ Finset.range n, ENNReal.ofReal (prob a j) *
                  ENNReal.ofReal (survive b k j)) + 1 := by rw [hinter]
            _ = 1 + ∑' j, ENNReal.ofReal (prob a j) *
                  ∑ k ∈ Finset.range n, ENNReal.ofReal (survive b k j) := by
              rw [add_comm]
              apply congrArg (1 + ·)
              apply tsum_congr
              intro j
              rw [Finset.mul_sum]
        rw [tsum_list_ennreal]
        rw [show truncHitLength b a (n + 1) [] = 0 by
          simp [truncHitLength, IsFirstVisit, h], zero_add]
        simp_rw [hcons, ENNReal.tsum_mul_left]
        simp_rw [ENNReal.tsum_add]
        simp only [survive, h, ↓reduceIte]
        rw [ENNReal.ofReal_tsum_of_nonneg
          (fun j => mul_nonneg (prob_nonneg a j) (survive_nonneg b n j))
          (summable_prob_mul a (survive b n))]
        simp_rw [ENNReal.ofReal_mul (prob_nonneg a _)]
        rw [← ENNReal.tsum_mul_left (a := ((n + 1 : ℕ) : ℝ≥0∞))]
        rw [← ENNReal.tsum_add]
        rw [hsum]
        push_cast
        calc
          (∑' j, (ENNReal.ofReal (prob a j) *
                ((∑' l, truncHit b j n l) + (∑' l, truncHitLength b j n l)) +
              (n + 1) * (ENNReal.ofReal (prob a j) * ENNReal.ofReal (survive b n j)))) =
              ∑' j, ENNReal.ofReal (prob a j) *
                ((∑' l, truncHit b j n l) + (∑' l, truncHitLength b j n l) +
                  (n + 1) * ENNReal.ofReal (survive b n j)) := by
            apply tsum_congr
            intro j
            ring
          _ = ∑' j, ENNReal.ofReal (prob a j) *
                (1 + ∑ k ∈ Finset.range n, ENNReal.ofReal (survive b k j)) := by
            apply tsum_congr
            intro j
            have hi := ih j
            have hc := tsum_truncHit_add_survive b j n
            apply congrArg (ENNReal.ofReal (prob a j) * ·)
            calc
              (∑' l, truncHit b j n l) + (∑' l, truncHitLength b j n l) +
                    (n + 1) * ENNReal.ofReal (survive b n j) =
                  (∑' l, truncHit b j n l) +
                    ((∑' l, truncHitLength b j n l) +
                      n * ENNReal.ofReal (survive b n j)) +
                    ENNReal.ofReal (survive b n j) := by ring
              _ = (∑' l, truncHit b j n l) +
                    (∑ k ∈ Finset.range n, ENNReal.ofReal (survive b k j)) +
                    ENNReal.ofReal (survive b n j) := by rw [hi]
              _ = 1 + ∑ k ∈ Finset.range n, ENNReal.ofReal (survive b k j) := by
                    rw [← hc]
                    ring
          _ = 1 + ∑' j, ENNReal.ofReal (prob a j) *
                ∑ k ∈ Finset.range n, ENNReal.ofReal (survive b k j) := by
            simp_rw [mul_add, mul_one]
            rw [ENNReal.tsum_add, tsum_prob]

/-- The expected number of steps before the first visit of an upper level. -/
theorem tsum_isFirstVisit_length_le (a b : ℕ) (hab : a ≤ b) :
    ∑' l : List ℕ, (if IsFirstVisit b a l then ENNReal.ofReal (pathProb a l) *
        (l.length : ℝ≥0∞) else 0) ≤
      ENNReal.ofReal (3 / 2 * ((b : ℝ) ^ 2 - (a : ℝ) ^ 2)) := by
  let W : List ℕ → ℝ≥0∞ := fun l =>
    if IsFirstVisit b a l then ENNReal.ofReal (pathProb a l) * (l.length : ℝ≥0∞) else 0
  change (∑' l, W l) ≤ _
  have htrunc (n : ℕ) : (∑' l, if l.length ≤ n then W l else 0) ≤
      ENNReal.ofReal (3 / 2 * ((b : ℝ) ^ 2 - (a : ℝ) ^ 2)) := by
    have heq : (fun l : List ℕ => if l.length ≤ n then W l else 0) = truncHitLength b a n := by
      funext l
      by_cases hf : IsFirstVisit b a l <;> by_cases hl : l.length ≤ n <;>
        simp [truncHitLength, W, hf, hl]
    rw [heq]
    calc
      (∑' l, truncHitLength b a n l) ≤
          (∑' l, truncHitLength b a n l) + n * ENNReal.ofReal (survive b n a) :=
        le_add_right le_rfl
      _ = ∑ k ∈ Finset.range n, ENNReal.ofReal (survive b k a) := tsum_truncHitLength_add b a n
      _ = ENNReal.ofReal (∑ k ∈ Finset.range n, survive b k a) :=
        (ENNReal.ofReal_sum_of_nonneg fun k _ => survive_nonneg b k a).symm
      _ ≤ ENNReal.ofReal (3 / 2 * ((b : ℝ) ^ 2 - (a : ℝ) ^ 2)) :=
        ENNReal.ofReal_le_ofReal (survival_partial_sum_le b a hab n)
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro s
  calc
    (∑ l ∈ s, W l) = ∑ l ∈ s, if l.length ≤ s.sup List.length then W l else 0 := by
      apply Finset.sum_congr rfl
      intro l hl
      simp [Finset.le_sup (f := List.length) hl]
    _ ≤ ∑' l, if l.length ≤ s.sup List.length then W l else 0 := ENNReal.sum_le_tsum s
    _ ≤ ENNReal.ofReal (3 / 2 * ((b : ℝ) ^ 2 - (a : ℝ) ^ 2)) := htrunc _

private lemma pathProb_nonneg (a : ℕ) (l : List ℕ) : 0 ≤ pathProb a l := by
  induction l generalizing a with
  | nil => simp [pathProb]
  | cons j l ih => exact mul_nonneg (prob_nonneg a j) (ih j)

private lemma isFirstVisit_append (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c)
    (l l' : List ℕ) (hl : IsFirstVisit b a l) (hl' : IsFirstVisit c b l')
    (hprob : pathProb a l ≠ 0) : IsFirstVisit c a (l ++ l') := by
  induction l generalizing a with
  | nil =>
      simp only [IsFirstVisit] at hl
      subst a
      simpa using hl'
  | cons j l ih =>
      simp only [IsFirstVisit] at hl
      have hp : prob a j ≠ 0 ∧ pathProb j l ≠ 0 := by
        simp only [pathProb] at hprob
        exact mul_ne_zero_iff.mp hprob
      have hstep : a ≤ j + 1 ∧ j ≤ a + 1 := by
        by_cases ha0 : a = 0
        · subst a
          have hj : j = 1 := by
            by_contra hj
            exact hp.1 (by simp [prob, hj])
          omega
        · by_contra hn
          exact hp.1 (by simp [prob, ha0, hn])
      simp only [List.cons_append, IsFirstVisit]
      exact ⟨by omega, ih j (by omega) hl.2 hp.2⟩

private lemma pathProb_append (a b : ℕ) (l l' : List ℕ) (hl : IsFirstVisit b a l) :
    pathProb a (l ++ l') = pathProb a l * pathProb b l' := by
  induction l generalizing a with
  | nil =>
      simp only [IsFirstVisit] at hl
      subst a
      simp [pathProb]
  | cons j l ih =>
      simp only [IsFirstVisit] at hl
      simp only [List.cons_append, pathProb]
      rw [ih j hl.2, mul_assoc]

private lemma append_eq_of_isFirstVisit (a b : ℕ) (l m : List ℕ)
    (hl : IsFirstVisit b a l) (hm : IsFirstVisit b a m) (l' m' : List ℕ)
    (h : l ++ l' = m ++ m') : l = m ∧ l' = m' := by
  induction l generalizing a m with
  | nil =>
      simp only [IsFirstVisit] at hl
      subst a
      cases m with
      | nil => simpa using h
      | cons k m => simp [IsFirstVisit] at hm
  | cons j l ih =>
      cases m with
      | nil =>
          simp only [IsFirstVisit] at hl hm
          exact (hl.1 hm).elim
      | cons k m =>
          simp only [IsFirstVisit] at hl hm
          simp only [List.cons_append, List.cons.injEq] at h
          obtain ⟨rfl, h⟩ := h
          have ht := ih j m hl.2 hm.2 h
          exact ⟨by simp [ht.1], ht.2⟩

private lemma exists_append_of_isFirstVisit (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c)
    (m : List ℕ) (hfv : IsFirstVisit c a m) (hprob : pathProb a m ≠ 0) :
    ∃ l l', m = l ++ l' ∧ IsFirstVisit b a l ∧ IsFirstVisit c b l' := by
  induction m generalizing a with
  | nil =>
      simp only [IsFirstVisit] at hfv
      subst c
      have : a = b := by omega
      subst b
      exact ⟨[], [], rfl, by simp [IsFirstVisit], by simp [IsFirstVisit]⟩
  | cons j m ih =>
      simp only [IsFirstVisit] at hfv
      by_cases hab' : a = b
      · subst b
        exact ⟨[], j :: m, rfl, by simp [IsFirstVisit], hfv⟩
      · have hp : prob a j ≠ 0 ∧ pathProb j m ≠ 0 := by
          simp only [pathProb] at hprob
          exact mul_ne_zero_iff.mp hprob
        have hstep : a ≤ j + 1 ∧ j ≤ a + 1 := by
          by_cases ha0 : a = 0
          · subst a
            have hj : j = 1 := by
              by_contra hj
              exact hp.1 (by simp [prob, hj])
            omega
          · by_contra hn
            exact hp.1 (by simp [prob, ha0, hn])
        have hjb : j ≤ b := by omega
        obtain ⟨l, l', heq, hl, hl'⟩ := ih j hjb hfv.2 hp.2
        exact ⟨j :: l, l', by simp [heq], ⟨hab', hl⟩, hl'⟩

/-- A path that crosses an intermediate level is cut in a unique way at its first visit of this
level. -/
theorem tsum_isFirstVisit_append (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) (F : List ℕ → ℝ≥0∞) :
    ∑' l : List ℕ, (if IsFirstVisit c a l then ENNReal.ofReal (pathProb a l) * F l else 0) =
      ∑' l : List ℕ, ∑' l' : List ℕ, if IsFirstVisit b a l ∧ IsFirstVisit c b l' then
        ENNReal.ofReal (pathProb a l) * ENNReal.ofReal (pathProb b l') * F (l ++ l') else 0 := by
  let D : Set (List ℕ × List ℕ) :=
    {p | IsFirstVisit b a p.1 ∧ IsFirstVisit c b p.2}
  let e : D → List ℕ := fun p => p.1.1 ++ p.1.2
  let W : List ℕ → ℝ≥0∞ := fun l =>
    if IsFirstVisit c a l then ENNReal.ofReal (pathProb a l) * F l else 0
  let G : List ℕ × List ℕ → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (pathProb a p.1) * ENNReal.ofReal (pathProb b p.2) * F (p.1 ++ p.2)
  change (∑' l, W l) = ∑' l, ∑' l', if (l, l') ∈ D then G (l, l') else 0
  have he : Function.Injective e := by
    intro p q hpq
    have hpD := p.2
    have hqD := q.2
    change IsFirstVisit b a p.1.1 ∧ IsFirstVisit c b p.1.2 at hpD
    change IsFirstVisit b a q.1.1 ∧ IsFirstVisit c b q.1.2 at hqD
    change p.1.1 ++ p.1.2 = q.1.1 ++ q.1.2 at hpq
    have h := append_eq_of_isFirstVisit a b p.1.1 q.1.1 hpD.1 hqD.1 p.1.2 q.1.2 hpq
    apply Subtype.ext
    exact Prod.ext h.1 h.2
  have hW (p : D) : W (e p) = G p.1 := by
    have hpD := p.2
    change IsFirstVisit b a p.1.1 ∧ IsFirstVisit c b p.1.2 at hpD
    by_cases hfv : IsFirstVisit c a (p.1.1 ++ p.1.2)
    · simp only [W, e, hfv, ↓reduceIte, G]
      rw [pathProb_append a b p.1.1 p.1.2 hpD.1,
        ENNReal.ofReal_mul (pathProb_nonneg a p.1.1)]
    · have hzero : G p.1 = 0 := by
        by_contra hn
        have hp : pathProb a p.1.1 ≠ 0 := by
          intro hp
          exact hn (by simp [G, hp])
        exact hfv (isFirstVisit_append a b c hab hbc p.1.1 p.1.2 hpD.1 hpD.2 hp)
      simp [W, e, hfv, hzero]
  have hsupp : Function.support W ⊆ Set.range e := by
    intro m hm
    change W m ≠ 0 at hm
    have hfv : IsFirstVisit c a m := by
      by_contra hn
      exact hm (by simp [W, hn])
    have hp : pathProb a m ≠ 0 := by
      by_contra hn
      exact hm (by simp [W, hfv, hn])
    obtain ⟨l, l', heq, hl, hl'⟩ := exists_append_of_isFirstVisit a b c hab hbc m hfv hp
    refine ⟨⟨(l, l'), ⟨hl, hl'⟩⟩, ?_⟩
    exact heq.symm
  have hsum : (∑' p : D, W (e p)) = ∑' m, W m :=
    Function.Injective.tsum_eq he hsupp
  calc
    (∑' l, W l) = ∑' p : D, W (e p) := hsum.symm
    _ = ∑' p : D, G p.1 := by
      apply tsum_congr
      intro p
      exact hW p
    _ = ∑' p : List ℕ × List ℕ, D.indicator G p := tsum_subtype D G
    _ = ∑' l, ∑' l', if (l, l') ∈ D then G (l, l') else 0 := by
      rw [ENNReal.tsum_prod (f := fun l l' => D.indicator G (l, l'))]
      apply tsum_congr
      intro l
      apply tsum_congr
      intro l'
      simp [Set.indicator]

private lemma harmonic_pos {i : ℕ} (hi : 1 ≤ i) : 0 < harmonic i := by
  simp [harmonic]
  positivity

private lemma harmonic_ne_zero {i : ℕ} (hi : 1 ≤ i) : harmonic i ≠ 0 :=
  ne_of_gt (harmonic_pos hi)

/-- The probability of a path in terms of the killed walk. -/
theorem pathProb_eq (a : ℕ) (ha : 1 ≤ a) (l : List ℕ)
    (hl : (a :: l).IsChain fun i j => i ≤ j + 1 ∧ j ≤ i + 1) (hpos : ∀ j ∈ l, 1 ≤ j) :
    pathProb a l = harmonic ((a :: l).getLast (by simp)) / harmonic a *
      ((a :: l).dropLast.map fun i => posProb i / 3).prod := by
  induction l generalizing a with
  | nil =>
      simp only [pathProb, List.getLast_singleton, List.dropLast_singleton, List.map_nil,
        List.prod_nil, mul_one]
      exact (div_self (harmonic_ne_zero ha)).symm
  | cons j l ih =>
      have hchain := List.isChain_cons_cons.mp hl
      have hj : 1 ≤ j := hpos j (by simp)
      have hpos' : ∀ k ∈ l, 1 ≤ k := fun k hk => hpos k (by simp [hk])
      rw [pathProb, ih j hj hchain.2 hpos']
      have ha0 : a ≠ 0 := by omega
      rw [show prob a j = posProb a * harmonic j / (3 * harmonic a) by
        simp [prob, ha0, hchain.1]]
      simp only [List.getLast_cons_cons, List.dropLast_cons_cons, List.map_cons, List.prod_cons]
      field_simp [harmonic_ne_zero ha, harmonic_ne_zero hj]

private lemma exp_neg_le_inv_one_add {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ (1 + x)⁻¹ := by
  rw [Real.exp_neg]
  apply (inv_le_inv₀ (Real.exp_pos x) (by positivity)).2
  simpa [add_comm] using Real.add_one_le_exp x

private lemma posProb_eq_inv_one_add {i : ℕ} (hi : 1 ≤ i) :
    posProb i = (1 + 2 / ((i : ℝ) * (i + 3)))⁻¹ := by
  have hi0 : (i : ℝ) ≠ 0 := by exact_mod_cast (by omega : i ≠ 0)
  simp only [posProb]
  field_simp
  ring

private lemma exp_neg_le_posProb {i m : ℕ} (hm : 1 ≤ m) (hmi : m ≤ i) :
    Real.exp (-(2 / (m : ℝ) ^ 2)) ≤ posProb i := by
  have hi : 1 ≤ i := hm.trans hmi
  have hmi' : (m : ℝ) ≤ (i : ℝ) := by exact_mod_cast hmi
  have hden : (m : ℝ) ^ 2 ≤ (i : ℝ) * (i + 3) := by
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    nlinarith
  have hx : 2 / ((i : ℝ) * (i + 3)) ≤ 2 / (m : ℝ) ^ 2 := by
    apply (div_le_div_iff₀ (by positivity : (0 : ℝ) < (i : ℝ) * (i + 3))
      (by positivity : (0 : ℝ) < (m : ℝ) ^ 2)).2
    nlinarith
  calc
    Real.exp (-(2 / (m : ℝ) ^ 2)) ≤ Real.exp (-(2 / ((i : ℝ) * (i + 3)))) :=
      Real.exp_le_exp.mpr (neg_le_neg hx)
    _ ≤ (1 + 2 / ((i : ℝ) * (i + 3)))⁻¹ := exp_neg_le_inv_one_add (by positivity)
    _ = posProb i := (posProb_eq_inv_one_add hi).symm

private lemma exp_div_three_pow_le_prod (m : ℕ) (hm : 1 ≤ m) (l : List ℕ)
    (hle : ∀ i ∈ l, m ≤ i) :
    (Real.exp (-(2 / (m : ℝ) ^ 2)) / 3) ^ l.length ≤
      (l.map fun i => posProb i / 3).prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
      have hhead : Real.exp (-(2 / (m : ℝ) ^ 2)) / 3 ≤ posProb i / 3 := by
        gcongr
        exact exp_neg_le_posProb hm (hle i (by simp))
      have htail : ∀ j ∈ l, m ≤ j := fun j hj => hle j (by simp [hj])
      simp only [List.length_cons, List.map_cons, List.prod_cons]
      rw [pow_succ' (Real.exp (-(2 / (m : ℝ) ^ 2)) / 3) l.length]
      exact mul_le_mul hhead (ih htail) (by positivity) (by simp [posProb]; positivity)

/-- Comparison with the walk with uniform increments, for a path that stays above `m`. -/
theorem le_pathProb (a m : ℕ) (hm : 1 ≤ m) (l : List ℕ)
    (hl : (a :: l).IsChain fun i j => i ≤ j + 1 ∧ j ≤ i + 1) (hle : ∀ i ∈ a :: l, m ≤ i) :
    harmonic ((a :: l).getLast (by simp)) / harmonic a * Real.exp (-(2 * l.length / m ^ 2)) *
        (1 / 3) ^ l.length ≤
      pathProb a l := by
  have ha : 1 ≤ a := hm.trans (hle a (by simp))
  have hpos : ∀ j ∈ l, 1 ≤ j := fun j hj => hm.trans (hle j (by simp [hj]))
  rw [pathProb_eq a ha l hl hpos]
  let D := (a :: l).dropLast
  have hlast : 1 ≤ (a :: l).getLast (by simp) :=
    hm.trans (hle _ (List.getLast_mem _))
  have hratio : 0 ≤ harmonic ((a :: l).getLast (by simp)) / harmonic a :=
    div_nonneg (harmonic_pos hlast).le (harmonic_pos ha).le
  have hprod := exp_div_three_pow_le_prod m hm D (fun i hi =>
    hle i (List.mem_of_mem_dropLast hi))
  have hlen : D.length = l.length := by simp [D]
  have hexp : Real.exp (-(2 * (l.length : ℝ) / (m : ℝ) ^ 2)) =
      Real.exp (-(2 / (m : ℝ) ^ 2)) ^ l.length := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  calc
    harmonic ((a :: l).getLast (by simp)) / harmonic a *
          Real.exp (-(2 * (l.length : ℝ) / (m : ℝ) ^ 2)) * (1 / 3) ^ l.length =
        harmonic ((a :: l).getLast (by simp)) / harmonic a *
          (Real.exp (-(2 / (m : ℝ) ^ 2)) / 3) ^ l.length := by
            rw [hexp]
            simp only [div_pow, one_pow]
            ring
    _ ≤ harmonic ((a :: l).getLast (by simp)) / harmonic a *
          (D.map fun i => posProb i / 3).prod := by
            apply mul_le_mul_of_nonneg_left _ hratio
            simpa [hlen] using hprod

end BrownianMap.SpineChain
